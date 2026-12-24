"""Collect approved textbook feedback issues into a sanitized static-site snapshot.

Reader text is untrusted data. Only `textbook feedback` issues that carry a
valid, unedited `reader note: public` approval (applied by the trusted
Continuous reader feedback review workflow or a maintainer) and are not pull
requests, synthetic probes, spam/excluded labels, or already resolved by a
merged review record are included in the open list. The resolved map contains
only approved review keys and optional PR numbers, never raw Issue text. All text is plain-text sanitized
here and HTML-escaped again when rendered by Verso.
"""
import argparse
from datetime import datetime, timedelta, timezone
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time
import unicodedata
from urllib.error import URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

from reader_feedback import (
    AUTOMATION_LOGINS,
    REPO,
    api,
    current_source_url,
    human,
    note_content_hash,
    resolve_contributor,
)
from reader_answers import PUBLIC_FIELDS, disposition, validate_question

ROOT = Path(__file__).resolve().parents[1]
REVIEWS_DIR = ROOT / 'feedback/reviews'
DEFAULT_OUTPUT = ROOT / 'feedback/open-notes.json'
FEEDBACK_LABEL = 'textbook feedback'
PUBLIC_NOTE_LABEL = 'reader note: public'
READER_FEEDBACK_WORKFLOW_PATH = '.github/workflows/reader-feedback.lock.yml'
EXCLUDED_LABELS = frozenset({'invalid', 'wontfix', 'duplicate', 'spam', 'off-topic'})
TRUSTED_APPROVAL_BOTS = frozenset(
    {login.lower() for login in AUTOMATION_LOGINS}
    | {login.removesuffix('[bot]').lower() for login in AUTOMATION_LOGINS}
)
APPROVAL_STAMP_RE = re.compile(r'<!-- reader-note-approval: ([0-9a-f]{64}) -->')
ISO_TIMESTAMP_RE = re.compile(
    r'[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?(?:Z|[+-][0-9]{2}:[0-9]{2})',
    re.ASCII,
)
API_FAILURE_ERRORS = (subprocess.CalledProcessError, RuntimeError, OSError, ValueError, KeyError, TypeError)
MAX_TITLE_LENGTH = 120
MAX_EXCERPT_LENGTH = 240
MAX_GRAPHQL_PAGES = 100
MAX_TIMELINE_PAGES = 20
# A different issue event or no-op workflow can reach sync while the matching
# intake artifact is still queued. Pending labels never qualify for display.
APPROVAL_STAMP_GRACE = timedelta(minutes=30)
# Match reader-feedback.md's intake artifact retention window.
INTAKE_ARTIFACT_RETENTION = timedelta(days=3)
APPROVAL_HISTORY_PAGE_SIZE = 50
APPROVAL_HISTORY_PAGES = 4

FEEDBACK_ISSUES_QUERY = '''query($o:String!,$r:String!,$cursor:String,$state:IssueState!,$label:String!){
  repository(owner:$o,name:$r){
    issues(first:100,after:$cursor,states:[$state],labels:[$label]){
      pageInfo{hasNextPage endCursor}
      nodes{
        number
        state
        title
        url
        body
        createdAt
        lastEditedAt
        author{login __typename}
        labels(first:50){nodes{name}}
        comments(last:100){
          pageInfo{hasPreviousPage startCursor}
          nodes{
            databaseId
            body
            createdAt
            updatedAt
            author{login __typename}
          }
        }
        timelineItems(last:100,itemTypes:[LABELED_EVENT,UNLABELED_EVENT,RENAMED_TITLE_EVENT]){
          pageInfo{hasPreviousPage startCursor}
          nodes{
            __typename
            ... on LabeledEvent{
              createdAt
              label{name}
              actor{login __typename}
            }
            ... on UnlabeledEvent{
              createdAt
              label{name}
              actor{login __typename}
            }
            ... on RenamedTitleEvent{
              createdAt
              actor{login __typename}
            }
          }
        }
      }
    }
  }
}'''

PREVIOUS_TIMELINE_QUERY = '''query($o:String!,$r:String!,$n:Int!,$before:String){
  repository(owner:$o,name:$r){
    issue(number:$n){
      timelineItems(last:100,before:$before,itemTypes:[LABELED_EVENT,UNLABELED_EVENT,RENAMED_TITLE_EVENT]){
        pageInfo{hasPreviousPage startCursor}
        nodes{
          __typename
          ... on LabeledEvent{
            createdAt
            label{name}
            actor{login __typename}
          }
          ... on UnlabeledEvent{
            createdAt
            label{name}
            actor{login __typename}
          }
          ... on RenamedTitleEvent{
            createdAt
            actor{login __typename}
          }
        }
      }
    }
  }
}'''

PREVIOUS_COMMENTS_QUERY = '''query($o:String!,$r:String!,$n:Int!,$before:String){
  repository(owner:$o,name:$r){
    issue(number:$n){
      comments(last:100,before:$before){
        pageInfo{hasPreviousPage startCursor}
        nodes{
          databaseId
          body
          createdAt
          updatedAt
          author{login __typename}
        }
      }
    }
  }
}'''

ISSUE_URL = re.compile(r'^https://github\.com/' + re.escape(REPO) + r'/issues/([1-9][0-9]*)$')
ANCHOR_URL = re.compile(
    r'https://maokami\.github\.io/(?:programming-languages|pl-semantics-seminar)/'
    r'(ko/)?(?:chapter-(0[1-9]|[12][0-9]|3[0-8])/#(ch\2(?:-[a-z0-9]+)*)'
    r'|appendix-(a[1-7])/#(app-\4(?:-[a-z0-9]+)*))'
)
TITLE_PREFIX = re.compile(r'^\[(?:Session\s+\d{1,2}|Chapter\s+\d{1,2}|Appendix\s+A\.[1-7])\]\s*', re.I)
METADATA_LINE = re.compile(
    r'^(?:Session|Chapter|Edition|Revision|Passage|Book-Source-Commit|Kind|Credit):', re.I
)
HTML_COMMENT = re.compile(r'<!--.*?-->', re.S)
BOOK_URL_LINE = re.compile(r'^https://maokami\.github\.io/\S+$')
SYNTHETIC = re.compile(r'\[synthetic\]', re.I)


def clean_plain_text(raw, limit):
    if not isinstance(raw, str):
        return ''
    text = re.sub(r'[\r\n\t]+', ' ', raw)
    text = ''.join(ch for ch in text if unicodedata.category(ch) not in ('Cc', 'Cf'))
    text = re.sub(r'\s+', ' ', text).strip()
    if len(text) > limit:
        text = text[: max(1, limit - 1)].rstrip() + '…'
    return text


def extract_anchor(body):
    if not isinstance(body, str) or not body:
        return None
    matches = list(ANCHOR_URL.finditer(body))
    if not matches:
        return None
    # Prefer passage-level anchors (#chNN-...-p-... or #app-aK-...-p-...) over section-only links.
    chosen = next((m for m in matches if '-p-' in (m[3] or m[5])), matches[0])
    edition = 'ko' if chosen[1] else 'en'
    if chosen[2] is not None:
        return int(chosen[2]), edition, chosen[3]
    return chosen[4].upper(), edition, chosen[5]


def extract_excerpt(body):
    if not isinstance(body, str) or not body:
        return ''
    cleaned = HTML_COMMENT.sub('', body)
    kept = []
    for line in cleaned.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith('>') or METADATA_LINE.match(stripped) or BOOK_URL_LINE.match(stripped):
            continue
        kept.append(stripped)
    return clean_plain_text(' '.join(kept), MAX_EXCERPT_LENGTH)


REVIEW_TARGET = re.compile(
    r'(?:ko/)?(?:chapter-(0[1-9]|[12][0-9]|3[0-8])/#(ch[0-9]{2}(?:-[a-z0-9]+)*)'
    r'|appendix-(a[1-7])/#(app-a[1-7](?:-[a-z0-9]+)*))'
)


def review_index_state(reviews_directory=REVIEWS_DIR):
    resolved = set()
    aliases = {}
    directory = Path(reviews_directory)
    if not directory.is_dir():
        return resolved, aliases
    for path in sorted(directory.glob('*.json')):
        record = json.loads(path.read_text(encoding='utf-8'))
        if record.get('smoke_test'):
            continue
        if record.get('disposition') == 'change' or record.get('public_question'):
            url = current_source_url(record.get('source_url') or '')
            match = ISSUE_URL.fullmatch(url)
            if match:
                resolved.add(int(match[1]))
        target = REVIEW_TARGET.fullmatch(record.get('target') or '')
        if target:
            unit = int(target[1]) if target[1] is not None else target[3].upper()
            current_anchor = target[2] if target[1] is not None else target[4]
            for old in record.get('previous_anchors') or ():
                if isinstance(old, str):
                    aliases[(unit, old)] = current_anchor
    return resolved, aliases


def resolved_issue_numbers(reviews_directory=REVIEWS_DIR):
    return review_index_state(reviews_directory)[0]


def issue_labels(issue):
    return {(label.get('name') or '').strip().lower() for label in issue.get('labels', [])}


def parse_timestamp(raw):
    if not isinstance(raw, str) or not raw.strip():
        return None
    try:
        parsed = datetime.fromisoformat(raw.strip().replace('Z', '+00:00'))
    except ValueError:
        return None
    return parsed if parsed.tzinfo is not None else None


def is_bot_actor(actor):
    if not isinstance(actor, dict):
        return False
    login = (actor.get('login') or '').strip()
    kind = actor.get('type', actor.get('__typename'))
    return kind == 'Bot' or login.lower().endswith('[bot]')


def is_trusted_automation_bot(actor):
    if not isinstance(actor, dict):
        return False
    login = (actor.get('login') or '').strip().lower()
    return bool(login) and is_bot_actor(actor) and login in TRUSTED_APPROVAL_BOTS


def trusted_approval_actor(actor):
    """Trust only repo automation bots (never intake bot) or human maintainers who can label issues."""
    if not isinstance(actor, dict):
        return False
    login = (actor.get('login') or '').strip()
    if not login:
        return False
    if is_bot_actor(actor):
        return login.lower() in TRUSTED_APPROVAL_BOTS
    return human({'author': actor})


def approval_state(issue):
    """Return (approved_at, approved_by_bot, last_edit_at, malformed) considering UnlabeledEvent."""
    raw_edited = issue.get('last_edited_at')
    last_edit_at = parse_timestamp(raw_edited)
    if raw_edited is not None and raw_edited != '' and last_edit_at is None:
        return None, False, None, True
    unlabeled_at = None
    trusted_labels = []
    for event in issue.get('timeline_events') or ():
        if not isinstance(event, dict):
            continue
        typename = event.get('__typename')
        created = parse_timestamp(event.get('createdAt'))
        if typename == 'RenamedTitleEvent':
            if created is None:
                return None, False, None, True
            if last_edit_at is None or created > last_edit_at:
                last_edit_at = created
        elif typename == 'UnlabeledEvent':
            label_name = ((event.get('label') or {}).get('name') or '').strip().lower()
            if label_name == PUBLIC_NOTE_LABEL:
                if created is None:
                    return None, False, None, True
                if unlabeled_at is None or created > unlabeled_at:
                    unlabeled_at = created
        elif typename == 'LabeledEvent' and created is not None:
            label_name = ((event.get('label') or {}).get('name') or '').strip().lower()
            actor = event.get('actor')
            if label_name == PUBLIC_NOTE_LABEL and trusted_approval_actor(actor):
                trusted_labels.append((created, is_bot_actor(actor)))
    active_labels = [
        item for item in trusted_labels
        if unlabeled_at is None or item[0] > unlabeled_at
    ]
    if not active_labels:
        return None, False, last_edit_at, False
    approved_at, approved_by_bot = max(active_labels, key=lambda item: item[0])
    return approved_at, approved_by_bot, last_edit_at, False


def has_valid_approval_stamp(issue, approved_at):
    """Verify a trusted automation bot comment binds this approval to the exact current title+body hash."""
    expected_hash = note_content_hash(issue.get('title') or '', issue.get('body') or '')
    for comment in issue.get('comments') or ():
        if not isinstance(comment, dict):
            continue
        author = comment.get('author') or comment.get('user')
        if not is_trusted_automation_bot(author):
            continue
        body = comment.get('body') or ''
        match = APPROVAL_STAMP_RE.search(body)
        if not match or match[1] != expected_hash:
            continue
        stamp_at = parse_timestamp(comment.get('updatedAt') or comment.get('createdAt'))
        if stamp_at is not None and stamp_at >= approved_at:
            return True
    return False


def approval_valid(issue):
    """Allow publication only when an active trusted public-note approval covers the current unedited content."""
    if PUBLIC_NOTE_LABEL not in issue_labels(issue):
        return False
    approved_at, approved_by_bot, last_edit_at, malformed = approval_state(issue)
    if malformed or approved_at is None:
        return False
    if last_edit_at is not None and last_edit_at >= approved_at:
        return False
    if approved_by_bot:
        return has_valid_approval_stamp(issue, approved_at)
    return True


def pending_bot_approval(issue):
    """Return the timestamp of an unstamped bot label that can still be verified."""
    labels = issue_labels(issue)
    if (issue.get('state') != 'open' or 'pull_request' in issue
            or not {FEEDBACK_LABEL, PUBLIC_NOTE_LABEL} <= labels or labels & EXCLUDED_LABELS
            or SYNTHETIC.search(issue.get('title') or '') or approval_valid(issue)):
        return None
    approved_at, bot, edited_at, malformed = approval_state(issue)
    if bot and not malformed and approved_at is not None and (edited_at is None or edited_at < approved_at):
        return approved_at
    return None


def stale_approved_issues(issues):
    """Return open textbook feedback issue numbers carrying an invalidated public-note label."""
    stale = []
    now = datetime.now(timezone.utc)
    for issue in issues:
        if 'pull_request' in issue or issue.get('state') != 'open':
            continue
        labels = issue_labels(issue)
        if FEEDBACK_LABEL not in labels or PUBLIC_NOTE_LABEL not in labels:
            continue
        if SYNTHETIC.search(issue.get('title') or ''):
            continue
        number = issue.get('number')
        if not isinstance(number, int) or number <= 0 or approval_valid(issue):
            continue
        pending_at = pending_bot_approval(issue)
        if pending_at is not None and timedelta(0) <= now - pending_at < APPROVAL_STAMP_GRACE:
            continue
        stale.append(number)
    return sorted(set(stale))


def normalize_iso_timestamp(raw):
    if not isinstance(raw, str):
        return None
    text = raw.strip()
    if not ISO_TIMESTAMP_RE.fullmatch(text):
        return None
    if parse_timestamp(text) is None:
        return None
    return text


def resolution_is_public(issue, note_hash):
    if issue.get('state') not in ('open', 'closed') or 'pull_request' in issue:
        return False
    labels = issue_labels(issue)
    title = issue.get('title') or ''
    return (FEEDBACK_LABEL in labels and not labels & EXCLUDED_LABELS and not SYNTHETIC.search(title)
            and approval_valid(issue) and note_hash == note_content_hash(title, issue.get('body') or ''))


def approved_resolutions(issues, reviews_directory):
    """Bind GitHub visibility to the reviewed title and body, even after closure."""
    by_url = {issue.get('html_url'): issue for issue in issues
              if issue.get('state') in ('open', 'closed') and 'pull_request' not in issue}
    approved = {}
    for path in Path(reviews_directory).glob('*.json'):
        record = json.loads(path.read_text(encoding='utf-8'))
        question = record.get('public_question')
        issue = by_url.get(record.get('source_url'))
        if not question or not issue or record.get('smoke_test'):
            continue
        if not resolution_is_public(issue, question['note_hash']):
            continue
        # The PR number isn't known when the proposal JSON is written. Only
        # trust a unique follow-up marker from repository automation.
        proposals = set()
        for comment in issue.get('comments') or ():
            if is_trusted_automation_bot(comment.get('author')):
                marker = re.match(r'<!-- reader-proposal: ([1-9][0-9]{0,9}) -->', comment.get('body') or '')
                if marker:
                    proposals.add(int(marker[1]))
        approved[path.stem] = question.get('pr') or (proposals.pop() if len(proposals) == 1 else None)
    return approved


def build_open_notes(issues, *, reviews_directory=REVIEWS_DIR, include_resolved=False):
    resolved, aliases = review_index_state(reviews_directory)
    notes = []
    seen = set()
    for issue in issues:
        if 'pull_request' in issue or issue.get('state') != 'open':
            continue
        labels = issue_labels(issue)
        if FEEDBACK_LABEL not in labels or PUBLIC_NOTE_LABEL not in labels or (labels & EXCLUDED_LABELS):
            continue
        if not approval_valid(issue):
            continue
        raw_title = issue.get('title') or ''
        if SYNTHETIC.search(raw_title):
            continue
        number = issue.get('number')
        url = issue.get('html_url') or ''
        if not isinstance(number, int) or number <= 0 or number in resolved or number in seen:
            continue
        url_match = ISSUE_URL.fullmatch(url)
        if not url_match or int(url_match[1]) != number:
            continue
        located = extract_anchor(issue.get('body') or '')
        if located is None:
            continue
        chapter, edition, anchor = located
        anchor = aliases.get((chapter, anchor), anchor)
        title = clean_plain_text(TITLE_PREFIX.sub('', raw_title), MAX_TITLE_LENGTH)
        if not title:
            title = clean_plain_text(raw_title, MAX_TITLE_LENGTH)
        excerpt = extract_excerpt(issue.get('body') or '')
        entry = {
            'number': number,
            'url': url,
            'chapter': chapter,
            'edition': edition,
            'anchor': anchor,
            'contributor': resolve_contributor(issue),
            'title': title,
            'excerpt': excerpt,
            'status': 'under_review',
        }
        created_at = normalize_iso_timestamp(issue.get('created_at'))
        if created_at is not None:
            entry['created_at'] = created_at
        notes.append(entry)
        seen.add(number)
    notes.sort(key=lambda n: (
        (1, int(n['chapter'][1:])) if isinstance(n['chapter'], str) else (0, n['chapter']),
        n['anchor'], n['number'],
    ))
    snapshot = {'schema_version': 1, 'notes': notes}
    if include_resolved:
        snapshot['resolved'] = approved_resolutions(issues, reviews_directory)
    return snapshot


def event_qualifies(event_name, event):
    """Decide whether an Actions event can change the public open-notes snapshot."""
    if event_name in ('workflow_dispatch', 'schedule'):
        return True
    if event_name == 'workflow_run':
        run = event.get('workflow_run') or {}
        return (
            run.get('path') == READER_FEEDBACK_WORKFLOW_PATH
            and run.get('head_branch') == 'main'
            and (run.get('head_repository') or {}).get('full_name') == REPO
            and run.get('conclusion') == 'success'
        )
    if event_name != 'issues':
        return False
    issue = event.get('issue') or {}
    if 'pull_request' in issue:
        return False
    action = event.get('action')
    # Withdrawal events can remove a note published before the title became synthetic.
    if (
        action not in ('edited', 'closed', 'unlabeled', 'deleted', 'transferred')
        and SYNTHETIC.search(issue.get('title') or '')
    ):
        return False
    labels = issue_labels(issue)
    if action in ('labeled', 'unlabeled'):
        changed = ((event.get('label') or {}).get('name') or '').strip().lower()
        if changed == PUBLIC_NOTE_LABEL:
            return True
        return PUBLIC_NOTE_LABEL in labels and (changed == FEEDBACK_LABEL or changed in EXCLUDED_LABELS)
    if FEEDBACK_LABEL not in labels or PUBLIC_NOTE_LABEL not in labels:
        return False
    if action in ('opened', 'closed', 'reopened', 'deleted', 'transferred'):
        return True
    if action == 'edited':
        return bool({'title', 'body'} & set((event.get('changes') or {}).keys()))
    return False


def fetch_published(url):
    request = Request(url, headers={'Cache-Control': 'no-cache', 'User-Agent': 'pl-open-notes-sync'})
    try:
        with urlopen(request, timeout=10) as response:
            if response.status != 200:
                return None
            return json.loads(response.read().decode('utf-8'))
    except (URLError, OSError, ValueError):
        return None


def _has_trusted_public_label_event(events):
    for event in events:
        if not isinstance(event, dict) or event.get('__typename') != 'LabeledEvent':
            continue
        name = ((event.get('label') or {}).get('name') or '').strip().lower()
        if name == PUBLIC_NOTE_LABEL and trusted_approval_actor(event.get('actor')):
            return True
    return False


def _has_trusted_stamp_comment(comments):
    for comment in comments:
        if not isinstance(comment, dict):
            continue
        if is_trusted_automation_bot(comment.get('author') or comment.get('user')):
            if APPROVAL_STAMP_RE.search(comment.get('body') or ''):
                return True
    return False


def _normalize_graphql_issue(owner, repo_name, node):
    labels = (node.get('labels') or {}).get('nodes') or []
    label_names = {(label.get('name') or '').strip().lower() for label in labels}
    timeline = node.get('timelineItems') or {}
    events = list(timeline.get('nodes') or ())
    page_info = timeline.get('pageInfo') or {}
    if PUBLIC_NOTE_LABEL in label_names and not _has_trusted_public_label_event(events):
        pages_loaded = 0
        while page_info.get('hasPreviousPage') and page_info.get('startCursor') and pages_loaded < MAX_TIMELINE_PAGES:
            data = api('graphql', {
                'query': PREVIOUS_TIMELINE_QUERY,
                'variables': {
                    'o': owner,
                    'r': repo_name,
                    'n': node['number'],
                    'before': page_info['startCursor'],
                },
            })
            if data.get('errors'):
                raise RuntimeError(data['errors'])
            prev = ((data.get('data') or {}).get('repository') or {}).get('issue') or {}
            prev_tl = prev.get('timelineItems') or {}
            prev_nodes = list(prev_tl.get('nodes') or ())
            events = prev_nodes + events
            page_info = prev_tl.get('pageInfo') or {}
            pages_loaded += 1
            if _has_trusted_public_label_event(prev_nodes):
                break
    comments_conn = node.get('comments') or {}
    comments = list(comments_conn.get('nodes') or ())
    c_page = comments_conn.get('pageInfo') or {}
    if PUBLIC_NOTE_LABEL in label_names and not _has_trusted_stamp_comment(comments):
        pages_loaded = 0
        while c_page.get('hasPreviousPage') and c_page.get('startCursor') and pages_loaded < MAX_TIMELINE_PAGES:
            data = api('graphql', {
                'query': PREVIOUS_COMMENTS_QUERY,
                'variables': {
                    'o': owner,
                    'r': repo_name,
                    'n': node['number'],
                    'before': c_page['startCursor'],
                },
            })
            if data.get('errors'):
                raise RuntimeError(data['errors'])
            prev = ((data.get('data') or {}).get('repository') or {}).get('issue') or {}
            prev_c = prev.get('comments') or {}
            prev_nodes = list(prev_c.get('nodes') or ())
            comments = prev_nodes + comments
            c_page = prev_c.get('pageInfo') or {}
            pages_loaded += 1
            if _has_trusted_stamp_comment(prev_nodes):
                break
    return {
        'number': node.get('number'),
        'state': (node.get('state') or '').lower(),
        'title': node.get('title') or '',
        'html_url': node.get('url') or '',
        'body': node.get('body') or '',
        'author': node.get('author') or {},
        'labels': labels,
        'created_at': node.get('createdAt'),
        'last_edited_at': node.get('lastEditedAt'),
        'timeline_events': events,
        'comments': comments,
    }


def fetch_open_feedback_issues():
    return fetch_feedback_issues('OPEN', FEEDBACK_LABEL)


def fetch_feedback_issues(state, label):
    owner, repo_name = REPO.split('/', 1)
    issues = []
    cursor = None
    for _ in range(MAX_GRAPHQL_PAGES):
        data = api('graphql', {
            'query': FEEDBACK_ISSUES_QUERY,
            'variables': {'o': owner, 'r': repo_name, 'cursor': cursor, 'state': state, 'label': label},
        })
        if not isinstance(data, dict):
            raise RuntimeError('GitHub did not return a GraphQL response object')
        if data.get('errors'):
            raise RuntimeError(data['errors'])
        payload = data.get('data')
        if not isinstance(payload, dict):
            raise RuntimeError('GitHub did not return GraphQL issue data')
        repository = payload.get('repository')
        if not isinstance(repository, dict):
            raise RuntimeError('GitHub did not return the repository')
        connection = repository.get('issues')
        if not isinstance(connection, dict) or not isinstance(connection.get('nodes'), list):
            raise RuntimeError('GitHub did not return the issues connection')
        page_info = connection.get('pageInfo')
        if not isinstance(page_info, dict) or not isinstance(page_info.get('hasNextPage'), bool):
            raise RuntimeError('GitHub did not return issue pagination metadata')
        for node in connection['nodes']:
            if isinstance(node, dict):
                issues.append(_normalize_graphql_issue(owner, repo_name, node))
        if not page_info['hasNextPage']:
            return issues
        cursor = page_info.get('endCursor')
    raise RuntimeError('GraphQL pagination limit exceeded while collecting open reader notes')


def stamp_public_note_approval(issue, content_hash, run_id):
    """Write or update a trusted bot approval stamp binding the label to content_hash and run_id."""
    body = (
        f'<!-- reader-note-approval: {content_hash} -->\n'
        f'<!-- reader-note-run: {run_id} -->\n\n'
        'AI 검토를 통과해 공개 교재 본문 메모로 표시됩니다. '
        '제목이나 본문이 수정되면 재검토 전까지 자동으로 비공개 처리됩니다.'
    )
    existing = next(
        (
            c for c in reversed(issue.get('comments') or ())
            if isinstance(c, dict)
            and is_trusted_automation_bot(c.get('author') or c.get('user'))
            and APPROVAL_STAMP_RE.search(c.get('body') or '')
            and c.get('databaseId')
        ),
        None,
    )
    if existing:
        res = subprocess.run(
            ['gh', 'api', f'repos/{REPO}/issues/comments/{existing["databaseId"]}', '--method', 'PATCH', '--input', '-'],
            input=json.dumps({'body': body}), text=True, capture_output=True, check=True,
        )
        updated = json.loads(res.stdout) if res.stdout.strip() else {}
        ts = updated.get('updated_at') or updated.get('created_at')
        existing['body'] = body
        if ts:
            existing['updatedAt'] = ts
    else:
        created = api(f'repos/{REPO}/issues/{issue["number"]}/comments', {'body': body}) or {}
        ts = created.get('updated_at') or created.get('created_at')
        issue.setdefault('comments', []).append({
            'databaseId': created.get('id'),
            'body': body,
            'createdAt': created.get('created_at') or ts,
            'updatedAt': ts,
            'author': {'login': 'github-actions', '__typename': 'Bot'},
        })


def reconcile_workflow_run_approvals(issues, workflow_run, intake_snapshot):
    """Bind bot labels applied during a Continuous reader feedback run to its immutable intake snapshot."""
    if not isinstance(workflow_run, dict) or not isinstance(intake_snapshot, dict):
        return set()
    run_id = workflow_run.get('id')
    run_started_at = parse_timestamp(workflow_run.get('run_started_at'))
    if not run_id or run_started_at is None:
        return set()
    snap_run_id = str(intake_snapshot.get('run_id') or '').strip()
    if snap_run_id != str(run_id):
        return set()
    collected_at = parse_timestamp(intake_snapshot.get('collected_at'))
    if collected_at is None:
        return set()
    cutoff = min(run_started_at, collected_at)
    completed_at = parse_timestamp(workflow_run.get('updated_at'))
    reviewed = {}
    for item in intake_snapshot.get('items') or ():
        if (isinstance(item, dict) and item.get('kind') == 'issue'
                and isinstance(item.get('number'), int)
                and isinstance(item.get('note_hash'), str)
                and re.fullmatch(r'[0-9a-f]{64}', item['note_hash'])):
            reviewed[item['number']] = item['note_hash']
    if not reviewed:
        return set()
    unconfirmed = set()
    for issue in issues:
        if 'pull_request' in issue or issue.get('state') != 'open':
            continue
        labels = issue_labels(issue)
        if FEEDBACK_LABEL not in labels or PUBLIC_NOTE_LABEL not in labels or (labels & EXCLUDED_LABELS):
            continue
        if SYNTHETIC.search(issue.get('title') or ''):
            continue
        if approval_valid(issue):
            continue
        approved_at, approved_by_bot, last_edit_at, malformed = approval_state(issue)
        if malformed or not approved_by_bot or approved_at is None:
            continue
        if approved_at < max(run_started_at, collected_at) or (completed_at and approved_at > completed_at):
            continue
        if last_edit_at is not None and (last_edit_at >= cutoff or last_edit_at >= approved_at):
            continue
        number = issue.get('number')
        expected_hash = reviewed.get(number)
        if not expected_hash:
            continue
        current_hash = note_content_hash(issue.get('title') or '', issue.get('body') or '')
        if current_hash != expected_hash:
            continue
        try:
            stamp_public_note_approval(issue, current_hash, run_id)
        except API_FAILURE_ERRORS as exc:
            print(f'::warning::Failed to stamp approval on issue #{number}: {exc}')
        if not approval_valid(issue):
            unconfirmed.add(number)
    return unconfirmed


def recover_workflow_run_approvals(issues, checked_run_id=None):
    """Recover replaced completions and return labels whose recovery must be retried."""
    now = datetime.now(timezone.utc)
    pending = [(issue, approved_at) for issue in issues
               if (approved_at := pending_bot_approval(issue)) is not None
               and timedelta(0) <= now - approved_at < INTAKE_ARTIFACT_RETENTION]
    if not pending:
        return set()
    workflow = Path(READER_FEEDBACK_WORKFLOW_PATH).name
    latest = max(approved_at for _, approved_at in pending)
    created = quote('<=' + latest.isoformat(), safe='')
    endpoint = f'repos/{REPO}/actions/workflows/{workflow}/runs?branch=main&status=success&created={created}'
    unconfirmed = set()
    for page in range(1, APPROVAL_HISTORY_PAGES + 1):
        try:
            result = api(f'{endpoint}&per_page={APPROVAL_HISTORY_PAGE_SIZE}&page={page}', timeout=15)
            runs = result['workflow_runs']
            if not isinstance(runs, list):
                raise ValueError('Expected reader feedback workflow runs')
        except (*API_FAILURE_ERRORS, subprocess.TimeoutExpired) as exc:
            print(f'::warning::Could not look up reader feedback intake runs: {exc}')
            return unconfirmed | {issue['number'] for issue, _ in pending}
        unconfirmed.update(recover_approvals_from_runs(pending, runs, checked_run_id))
        pending = [(issue, approved_at) for issue, approved_at in pending if not approval_valid(issue)]
        if not pending or len(runs) < APPROVAL_HISTORY_PAGE_SIZE:
            return unconfirmed
    # A bounded scan is not proof that an unexpired review is absent.
    return unconfirmed | {issue['number'] for issue, _ in pending}


def recover_approvals_from_runs(pending, runs, checked_run_id):
    unconfirmed = set()
    for run in runs:
        run_id = run.get('id')
        if (type(run_id) is not int or run_id <= 0 or run_id == checked_run_id
                or not event_qualifies('workflow_run', {'workflow_run': run})):
            continue
        start = parse_timestamp(run.get('run_started_at'))
        end = parse_timestamp(run.get('updated_at'))
        if start is None or end is None:
            continue
        candidates = [issue for issue, approved_at in pending
                      if start <= approved_at <= end and not approval_valid(issue)]
        if not candidates:
            continue
        try:
            with TemporaryDirectory() as directory:
                subprocess.run(['gh', 'run', 'download', str(run_id), '--repo', REPO,
                                '--name', 'reader-feedback-intake', '--dir', directory],
                               check=True, capture_output=True, timeout=15)
                snapshot = json.loads((Path(directory) / 'reader-feedback-intake.json').read_text(encoding='utf-8'))
        except (subprocess.SubprocessError, OSError, ValueError):
            unconfirmed.update(issue['number'] for issue in candidates)
            continue
        unconfirmed.update(reconcile_workflow_run_approvals(candidates, run, snapshot))
    return unconfirmed


def revoke_public_note_label(number):
    encoded = quote(PUBLIC_NOTE_LABEL, safe='')
    cmd = ['gh', 'api', f'repos/{REPO}/issues/{number}/labels/{encoded}', '--method', 'DELETE']
    try:
        subprocess.run(cmd, text=True, capture_output=True, check=True)
    except subprocess.CalledProcessError as exc:
        if re.search(r'\bHTTP 404\b', exc.stderr or ''):
            return
        raise


def collect_open_notes(*, reviews_directory=REVIEWS_DIR, attempts=3, sleep=time.sleep,
                       revoke_stale=False, workflow_run=None, intake_snapshot=None, include_resolved=False):
    last_error = None
    issues = None
    for attempt in range(1, max(1, attempts) + 1):
        try:
            fetched = fetch_open_feedback_issues()
            if include_resolved:
                fetched = fetched + fetch_feedback_issues('CLOSED', PUBLIC_NOTE_LABEL)
            issues = fetched
            break
        except API_FAILURE_ERRORS as exc:
            last_error = exc
            if attempt < attempts:
                sleep(2 * attempt)
    if issues is None:
        raise last_error
    unconfirmed = set()
    if workflow_run is not None and intake_snapshot is not None:
        unconfirmed.update(reconcile_workflow_run_approvals(issues, workflow_run, intake_snapshot))
    if revoke_stale:
        unconfirmed.update(recover_workflow_run_approvals(
            issues, workflow_run.get('id') if workflow_run and intake_snapshot else None,
        ))
        for number in stale_approved_issues(issues):
            if number in unconfirmed:
                continue
            try:
                revoke_public_note_label(number)
            except (subprocess.CalledProcessError, OSError) as exc:
                print(f'::warning::Failed to revoke stale "{PUBLIC_NOTE_LABEL}" label on issue #{number}: {exc}')
    return build_open_notes(issues, reviews_directory=reviews_directory, include_resolved=include_resolved)


def validate_new_public_resolutions(base, reviews_directory=REVIEWS_DIR):
    """Require a projection for new resolved records of already public Issues."""
    paths = subprocess.check_output([
        'git', 'diff', '--name-only', '-z', '--diff-filter=A', '--no-renames',
        '--relative', f'{base}...HEAD', '--', '.',
    ], cwd=reviews_directory, text=True)
    for name in paths.split('\0'):
        if not name.endswith('.json'):
            continue
        record = json.loads((reviews_directory / name).read_text(encoding='utf-8'))
        if record.get('smoke_test'):
            continue
        validate_question(record)
        source = re.fullmatch(rf'https://github\.com/{re.escape(REPO)}/issues/([1-9][0-9]*)',
                              record['source_url'])
        if (source and disposition(record) in ('change', 'no-change')
                and not PUBLIC_FIELDS.intersection(record)):
            issue = api(f'repos/{REPO}/issues/{source[1]}')
            validate_question(record, required=PUBLIC_NOTE_LABEL in issue_labels(issue))


def write_github_output(values):
    output_path = os.environ.get('GITHUB_OUTPUT')
    if not output_path:
        return
    with open(output_path, 'a', encoding='utf-8') as out:
        for key, value in values.items():
            out.write(f'{key}={value}\n')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--include-resolved', action='store_true',
                        help='Include live approvals for reviewed public Issue answers')
    parser.add_argument('--output', type=Path, help='Write open-notes JSON to this path')
    parser.add_argument('--check-event', action='store_true',
                        help='Skip API collection when the GitHub event cannot affect open notes')
    parser.add_argument('--check-published', help='Compare against the published open-notes.json URL')
    parser.add_argument('--allow-api-failure', action='store_true',
                        help='Fall back to an empty open-notes snapshot on GitHub API failure so builds proceed')
    parser.add_argument('--revoke-stale-labels', action='store_true',
                        help='Remove stale reader note: public labels on unapproved or post-approval edited issues')
    parser.add_argument('--intake-snapshot', type=Path,
                        help='Path to the immutable reader-feedback intake snapshot artifact JSON for workflow_run')
    parser.add_argument('--validate-new-reviews', metavar='BASE',
                        help='Check newly added review records against current Issue labels')
    args = parser.parse_args(argv)
    if args.validate_new_reviews:
        validate_new_public_resolutions(args.validate_new_reviews)
        return

    event_name = os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch')
    event_path = os.environ.get('GITHUB_EVENT_PATH')
    event = json.loads(Path(event_path).read_text(encoding='utf-8')) if event_path else {}

    eligible = event_qualifies(event_name, event)
    if args.check_event and not eligible:
        # Any issue event can replace a queued sync. A writing sync must
        # reconcile the repository even when this issue alone changed nothing.
        if event_name != 'issues' or not args.revoke_stale_labels:
            write_github_output({'changed': 'false', 'eligible': 'false'})
            print(json.dumps({'eligible': False, 'changed': False}))
            return

    workflow_run = event.get('workflow_run') if event_name == 'workflow_run' and eligible else None
    intake_snapshot = None
    if workflow_run is not None and args.intake_snapshot and args.intake_snapshot.is_file():
        try:
            intake_snapshot = json.loads(args.intake_snapshot.read_text(encoding='utf-8'))
        except (OSError, ValueError):
            intake_snapshot = None

    try:
        snapshot = collect_open_notes(
            include_resolved=args.include_resolved,
            revoke_stale=args.revoke_stale_labels,
            workflow_run=workflow_run,
            intake_snapshot=intake_snapshot,
        )
    except API_FAILURE_ERRORS as exc:
        if not args.allow_api_failure:
            raise
        print(f'::warning::Open reader notes collection failed ({exc}); continuing build with an empty notes list.')
        snapshot = {'schema_version': 1, 'notes': []}
        if args.include_resolved:
            snapshot['resolved'] = {}

    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(snapshot, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')

    changed = True
    if args.check_published:
        published = fetch_published(args.check_published)
        changed = published != snapshot
    write_github_output({'changed': str(changed).lower(), 'eligible': 'true', 'count': str(len(snapshot['notes']))})
    print(json.dumps({'eligible': True, 'changed': changed, 'count': len(snapshot['notes'])}))


if __name__ == '__main__':
    main()
