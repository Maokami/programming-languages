"""Collect AI-approved open textbook feedback issues into a sanitized static-site snapshot.

Reader text is untrusted data. Only open `textbook feedback` issues that carry a
valid, unedited `reader note: public` approval (applied by the trusted
Continuous reader feedback review workflow or a maintainer) and are not pull
requests, synthetic probes, spam/excluded labels, or already resolved by a
merged `change` review record are included. All text is plain-text sanitized
here and HTML-escaped again when rendered by Verso.
"""
import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import re
import subprocess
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
    resolve_contributor,
)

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
MAX_TITLE_LENGTH = 120
MAX_EXCERPT_LENGTH = 240
MAX_GRAPHQL_PAGES = 100
MAX_TIMELINE_PAGES = 20

OPEN_ISSUES_QUERY = '''query($o:String!,$r:String!,$cursor:String){
  repository(owner:$o,name:$r){
    issues(first:100,after:$cursor,states:[OPEN],labels:["textbook feedback"]){
      pageInfo{hasNextPage endCursor}
      nodes{
        number
        state
        title
        url
        body
        lastEditedAt
        author{login __typename}
        labels(first:50){nodes{name}}
        timelineItems(last:100,itemTypes:[LABELED_EVENT,RENAMED_TITLE_EVENT]){
          pageInfo{hasPreviousPage startCursor}
          nodes{
            __typename
            ... on LabeledEvent{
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
      timelineItems(last:100,before:$before,itemTypes:[LABELED_EVENT,RENAMED_TITLE_EVENT]){
        pageInfo{hasPreviousPage startCursor}
        nodes{
          __typename
          ... on LabeledEvent{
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
        if record.get('disposition') == 'change':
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


def trusted_approval_actor(actor):
    """Trust only repo automation bots (never intake bot) or human maintainers who can label issues."""
    if not isinstance(actor, dict):
        return False
    login = (actor.get('login') or '').strip()
    if not login:
        return False
    kind = actor.get('type', actor.get('__typename'))
    if kind == 'Bot' or login.lower().endswith('[bot]'):
        return login.lower() in TRUSTED_APPROVAL_BOTS
    return human({'author': actor})


def approval_timestamps(issue):
    """Return (latest trusted public-label time, latest title/body edit time, malformed_edit_flag)."""
    approved_at = None
    raw_edited = issue.get('last_edited_at')
    last_edit_at = parse_timestamp(raw_edited)
    if raw_edited is not None and raw_edited != '' and last_edit_at is None:
        return None, None, True
    for event in issue.get('timeline_events') or ():
        if not isinstance(event, dict):
            continue
        typename = event.get('__typename')
        created = parse_timestamp(event.get('createdAt'))
        if typename == 'RenamedTitleEvent':
            if created is None:
                return None, None, True
            if last_edit_at is None or created > last_edit_at:
                last_edit_at = created
        elif typename == 'LabeledEvent' and created is not None:
            label_name = ((event.get('label') or {}).get('name') or '').strip().lower()
            if label_name == PUBLIC_NOTE_LABEL and trusted_approval_actor(event.get('actor')):
                if approved_at is None or created > approved_at:
                    approved_at = created
    return approved_at, last_edit_at, False


def approval_valid(issue):
    """Allow publication only when a trusted public-note label post-dates every title/body edit."""
    if PUBLIC_NOTE_LABEL not in issue_labels(issue):
        return False
    approved_at, last_edit_at, malformed = approval_timestamps(issue)
    if malformed or approved_at is None:
        return False
    if last_edit_at is not None and last_edit_at >= approved_at:
        return False
    return True


def stale_approved_issues(issues):
    """Return open textbook feedback issue numbers carrying an invalidated public-note label."""
    stale = []
    for issue in issues:
        if 'pull_request' in issue or issue.get('state') != 'open':
            continue
        labels = issue_labels(issue)
        if FEEDBACK_LABEL not in labels or PUBLIC_NOTE_LABEL not in labels:
            continue
        if SYNTHETIC.search(issue.get('title') or ''):
            continue
        number = issue.get('number')
        if isinstance(number, int) and number > 0 and not approval_valid(issue):
            stale.append(number)
    return sorted(set(stale))


def build_open_notes(issues, *, reviews_directory=REVIEWS_DIR):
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
        notes.append({
            'number': number,
            'url': url,
            'chapter': chapter,
            'edition': edition,
            'anchor': anchor,
            'contributor': resolve_contributor(issue),
            'title': title,
            'excerpt': excerpt,
            'status': 'under_review',
        })
        seen.add(number)
    notes.sort(key=lambda n: (
        (1, int(n['chapter'][1:])) if isinstance(n['chapter'], str) else (0, n['chapter']),
        n['anchor'], n['number'],
    ))
    return {'schema_version': 1, 'notes': notes}


def event_qualifies(event_name, event):
    """Decide whether an Actions event can change the public open-notes snapshot."""
    if event_name == 'workflow_dispatch':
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
    if SYNTHETIC.search(issue.get('title') or ''):
        return False
    action = event.get('action')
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
    return {
        'number': node.get('number'),
        'state': (node.get('state') or '').lower(),
        'title': node.get('title') or '',
        'html_url': node.get('url') or '',
        'body': node.get('body') or '',
        'author': node.get('author') or {},
        'labels': labels,
        'last_edited_at': node.get('lastEditedAt'),
        'timeline_events': events,
    }


def fetch_open_feedback_issues():
    owner, repo_name = REPO.split('/', 1)
    issues = []
    cursor = None
    for _ in range(MAX_GRAPHQL_PAGES):
        data = api('graphql', {
            'query': OPEN_ISSUES_QUERY,
            'variables': {'o': owner, 'r': repo_name, 'cursor': cursor},
        })
        if data.get('errors'):
            raise RuntimeError(data['errors'])
        connection = ((data.get('data') or {}).get('repository') or {}).get('issues') or {}
        for node in connection.get('nodes') or ():
            if isinstance(node, dict):
                issues.append(_normalize_graphql_issue(owner, repo_name, node))
        page_info = connection.get('pageInfo') or {}
        if not page_info.get('hasNextPage'):
            return issues
        cursor = page_info.get('endCursor')
    raise RuntimeError('GraphQL pagination limit exceeded while collecting open reader notes')


def revoke_public_note_label(number):
    encoded = quote(PUBLIC_NOTE_LABEL, safe='')
    cmd = ['gh', 'api', f'repos/{REPO}/issues/{number}/labels/{encoded}', '--method', 'DELETE']
    try:
        subprocess.run(cmd, text=True, capture_output=True, check=True)
    except subprocess.CalledProcessError as exc:
        if re.search(r'\bHTTP 404\b', exc.stderr or ''):
            return
        raise


def collect_open_notes(*, reviews_directory=REVIEWS_DIR, attempts=3, sleep=time.sleep, revoke_stale=False):
    last_error = None
    issues = None
    for attempt in range(1, max(1, attempts) + 1):
        try:
            issues = fetch_open_feedback_issues()
            break
        except (subprocess.CalledProcessError, RuntimeError, OSError) as exc:
            last_error = exc
            if attempt < attempts:
                sleep(2 * attempt)
    if issues is None:
        raise last_error
    if revoke_stale:
        for number in stale_approved_issues(issues):
            try:
                revoke_public_note_label(number)
            except (subprocess.CalledProcessError, OSError) as exc:
                print(f'::warning::Failed to revoke stale "{PUBLIC_NOTE_LABEL}" label on issue #{number}: {exc}')
    return build_open_notes(issues, reviews_directory=reviews_directory)


def write_github_output(values):
    output_path = os.environ.get('GITHUB_OUTPUT')
    if not output_path:
        return
    with open(output_path, 'a', encoding='utf-8') as out:
        for key, value in values.items():
            out.write(f'{key}={value}\n')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Write open-notes JSON to this path')
    parser.add_argument('--check-event', action='store_true',
                        help='Skip API collection when the GitHub event cannot affect open notes')
    parser.add_argument('--check-published', help='Compare against the published open-notes.json URL')
    parser.add_argument('--allow-api-failure', action='store_true',
                        help='Fall back to an empty open-notes snapshot on GitHub API failure so builds proceed')
    parser.add_argument('--revoke-stale-labels', action='store_true',
                        help='Remove stale reader note: public labels on issues edited after approval')
    args = parser.parse_args(argv)

    if args.check_event:
        event_name = os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch')
        event_path = os.environ.get('GITHUB_EVENT_PATH')
        event = json.loads(Path(event_path).read_text(encoding='utf-8')) if event_path else {}
        if not event_qualifies(event_name, event):
            write_github_output({'changed': 'false', 'eligible': 'false'})
            print(json.dumps({'eligible': False, 'changed': False}))
            return

    try:
        snapshot = collect_open_notes(revoke_stale=args.revoke_stale_labels)
    except (subprocess.CalledProcessError, RuntimeError, OSError) as exc:
        if not args.allow_api_failure:
            raise
        print(f'::warning::Open reader notes collection failed ({exc}); continuing build with an empty notes list.')
        snapshot = {'schema_version': 1, 'notes': []}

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
