"""Deterministic, paginated intake for the human-reviewed textbook workflow.

Reader text is data, never executable code. Only trusted automation PR records
suppress a revision; closing a proposal records a decision without deleting input.
"""
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import unicodedata
from approved_feedback import SOURCE as APPROVED_SOURCE, approved_post

REPO = os.environ.get('GITHUB_REPOSITORY', 'Maokami/programming-languages')
LEGACY_URL = 'https://github.com/Maokami/pl-semantics-seminar/'
REPO_URL = f'https://github.com/{REPO}/'


def current_source_url(url):
    # Historical PR blobs keep the original slug. Compare their links with live API URLs.
    if REPO == 'Maokami/programming-languages' and url.startswith(LEGACY_URL):
        return REPO_URL + url[len(LEGACY_URL):]
    return url


MARKER = re.compile(r'<!-- reader-feedback: ([a-f0-9]{64}) -->')
SOURCE = re.compile(r'<!-- reader-source: (issue|discussion):(\d+) -->')
LABEL = 'reader proposal'
AUTOMATION_LOGINS = frozenset({'github-actions[bot]', 'maokami-pl-textbook[bot]'})
READER_INTAKE_APP = 'maokami-pl-reader-intake'
READER_INTAKE_BOT_ID = 365092613
MAX_CREDIT_LENGTH = 40
GITHUB_LOGIN = re.compile(r'^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$', re.ASCII)
CREDIT_LINK = re.compile(
    r'://|\bwww\.|\b(?:mailto|javascript|data):'
    r'|\b[a-z0-9](?:[a-z0-9-]*[a-z0-9])?\.(?:com|org|net|io|dev|kr|edu|gov|co|me|ai|app|gg|xyz|info|biz|tv|cc|uk|jp|de|fr|cn|page|site|link|ly|to|sh|ac|or|re|go|ne)\b',
    re.I | re.ASCII,
)
CREDIT_AUTOLINK = re.compile(r'(?:^|[\s(\[{\'".,:;!?/])#\d+\b', re.ASCII)
CREDIT_MARKDOWN = re.compile(r'[<>[\]`*_~\\|!#]')
INTAKE_CREDIT_TAIL = re.compile(
    r'\n\nKind: (?:question|correction)\n\nCredit: ([^\n]+)\n\n<!-- reader-intake: [\w-]{43} -->\s*$'
)


def sanitize_credit(raw):
    """Sanitize a reader display name, mirroring reader-intake/worker.mjs."""
    if not isinstance(raw, str):
        return None
    if len(raw.strip()) > MAX_CREDIT_LENGTH:
        return None
    if '@' in raw or CREDIT_LINK.search(raw) or CREDIT_AUTOLINK.search(raw):
        return None
    text = re.sub(r'[\r\n\t]+', ' ', raw)
    text = ''.join(ch for ch in text if unicodedata.category(ch) not in ('Cc', 'Cf'))
    text = CREDIT_MARKDOWN.sub('', text)
    text = re.sub(r'\s+', ' ', text).strip()
    if not text or len(text) > MAX_CREDIT_LENGTH:
        return None
    if CREDIT_LINK.search(text) or CREDIT_AUTOLINK.search(text):
        return None
    return text


def extract_credit(body):
    """Extract a sanitized Credit line strictly from the site-intake metadata tail."""
    if not isinstance(body, str) or not body:
        return None
    match = INTAKE_CREDIT_TAIL.search(body)
    if match:
        return sanitize_credit(match[1])
    return None


def resolve_contributor(item):
    """Return @login for direct human GitHub posts, display name for web intake, or None (anonymous)."""
    user = item.get('user') or item.get('author') or {}
    login = user.get('login') or ''
    if human(item) and GITHUB_LOGIN.fullmatch(login):
        return '@' + login
    return extract_credit(item.get('body') or '')


def validate_contributor(value):
    """Validate the optional contributor field in a review record."""
    if value is None:
        return None
    if not isinstance(value, str) or not value:
        raise ValueError('Invalid contributor value')
    if value.startswith('@'):
        if not GITHUB_LOGIN.fullmatch(value[1:]):
            raise ValueError('Invalid contributor login')
        return value
    if sanitize_credit(value) != value:
        raise ValueError('Unsafe contributor display name')
    return value


def automation_author(item):
    return (item.get('user') or {}).get('login') in AUTOMATION_LOGINS


def reader_intake_bot(user):
    return (user.get('type'), user.get('login'), user.get('id')) == (
        'Bot', f'{READER_INTAKE_APP}[bot]', READER_INTAKE_BOT_ID,
    )


def event_qualifies(name, event):
    """Select wake-ups, not instructions. Human text is fetched later as data."""
    if name in ('schedule', 'workflow_dispatch'):
        return True
    sender = event.get('sender', {})
    action = event.get('action')
    issue = event.get('issue', {})
    if sender.get('type') != 'User' or not human({'user': sender}):
        if name != 'issues' or action not in ('opened', 'labeled'):
            return False
        if not reader_intake_bot(sender) or not reader_intake_bot(issue.get('user') or {}):
            return False
        # Installation-token events can have no App metadata on the issue.
        app = issue.get('performed_via_github_app')
        if app is not None and app.get('slug') != READER_INTAKE_APP:
            return False
    if name in ('issues', 'issue_comment'):
        if ('pull_request' in issue or issue.get('state') != 'open'
                or not any(label.get('name') == 'textbook feedback' for label in issue.get('labels', []))):
            return False
        if name == 'issues':
            if action == 'labeled':
                return event.get('label', {}).get('name') == 'textbook feedback'
            return action in ('opened', 'reopened') or (action == 'edited' and bool({'title', 'body'} & event.get('changes', {}).keys()))
    else:
        return False
    return action in ('created', 'edited', 'deleted') and human(event.get('comment', {}))


def api(path, payload=None, *, timeout=None):
    cmd = ['gh', 'api', path]
    if payload is not None:
        cmd += ['--method', 'POST', '--input', '-']
    result = subprocess.run(cmd, input=json.dumps(payload) if payload is not None else None,
                            text=True, capture_output=True, check=True, timeout=timeout)
    return json.loads(result.stdout) if result.stdout.strip() else None


def iter_pages(path):
    sep = '&' if '?' in path else '?'
    for page in range(1, 10001):
        batch = api(f'{path}{sep}per_page=100&page={page}')
        yield from batch
        if len(batch) < 100:
            return
    raise RuntimeError('Pagination limit exceeded; refusing an incomplete intake')


def pages(path):
    return list(iter_pages(path))


def human(post):
    user = post.get('user') or post.get('author') or {}
    return user.get('type', user.get('__typename')) != 'Bot' and not user.get('login', '').endswith('[bot]')


def reader_post(post, kind, number):
    # The default-branch source is the authorization record. Do not admit bot
    # notifications, copied markers, other discussions, or edited bot text.
    return human(post) or (kind == 'discussion' and number == 1 and approved_post(post))


def note_content_hash(title, body):
    """Deterministic SHA-256 fingerprint of an issue's public title and body."""
    payload = {'title': title or '', 'body': body or ''}
    return hashlib.sha256(json.dumps(payload, sort_keys=True, ensure_ascii=False).encode('utf-8')).hexdigest()


def snapshot(kind, item, comments):
    # Do not hash updated_at: automation labels, status changes and notifications
    # must not cause the exact same reader text to be reviewed repeatedly.
    posts = [{'id': p['id'], 'body': p.get('body') or ''} for p in comments if reader_post(p, kind, item['number'])]
    data = {'kind': kind, 'number': item['number'], 'title': item['title'],
            'body': item.get('body') or '', 'comments': sorted(posts, key=lambda p: str(p['id']))}
    key = hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
    return {'key': key, 'kind': kind, 'number': item['number'],
            'url': item['html_url'], 'title': item['title'],
            'contributor': resolve_contributor(item),
            'note_hash': note_content_hash(item['title'], item.get('body') or '')}


def trusted_proposal(pr):
    labeled = any(label['name'] == LABEL for label in pr.get('labels', []))
    if not labeled:
        return False
    if automation_author(pr):
        return True
    # External contributions become authoritative after a maintainer merges them.
    return bool(pr.get('merged_at') or (
        pr.get('author_association') in ('OWNER', 'MEMBER', 'COLLABORATOR')
        and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO))


def blocked_proposals():
    # gh-aw 1.2.2 creates a review issue on PR permission failure even when
    # fallback-as-issue is false. Do not spend money recreating that proposal.
    return [issue for issue in pages(f'repos/{REPO}/issues?state=open&labels=reader%20proposal')
            if 'pull_request' not in issue and trusted_proposal(issue)
            and '<!-- gh-aw-workflow-id: reader-feedback -->' in (issue.get('body') or '')]


def source_contributor(kind, number, source_url):
    """Fetch the authoritative GitHub source post and resolve its expected contributor."""
    if kind == 'issues':
        item = api(f'repos/{REPO}/issues/{number}')
        if not isinstance(item, dict) or 'pull_request' in item:
            raise ValueError(f'Review source issue #{number} is unavailable')
        return resolve_contributor(item)
    if '#discussioncomment-' in source_url:
        posts = discussion_comments(int(number))
        comment = next((p for p in posts if current_source_url(p.get('url') or '') == source_url), None)
        if comment is None:
            raise ValueError(f'Review source discussion comment not found: {source_url}')
        return resolve_contributor(comment)
    discussion = api(f'repos/{REPO}/discussions/{number}')
    if not isinstance(discussion, dict):
        raise ValueError(f'Review source discussion #{number} is unavailable')
    return resolve_contributor(discussion)


def proposal_records(pr):
    """Read bounded JSON blobs as data; never check out or execute PR content."""
    if not trusted_proposal(pr):
        return []
    records: list[dict] = []
    for changed in pages(f'repos/{REPO}/pulls/{pr["number"]}/files'):
        match = re.fullmatch(r'feedback/reviews/([a-f0-9]{64})\.json', changed['filename'])
        if not match or changed['status'] == 'removed':
            continue
        if len(records) >= 8:
            raise ValueError('Too many review records')
        blob = api(f'repos/{REPO}/git/blobs/{changed["sha"]}')
        if blob.get('encoding') != 'base64' or blob['size'] > 262144:
            raise ValueError('Invalid review record encoding or size')
        record = json.loads(base64.b64decode(blob['content']))
        if not isinstance(record, dict) or record.get('key') != match[1]:
            raise ValueError('Review record key does not match its path')
        source_url = current_source_url(record.get('source_url', ''))
        source = re.fullmatch(r'https://github\.com/' + re.escape(REPO)
                              + r'/(issues|discussions)/([1-9][0-9]*)(?:#discussioncomment-[0-9]+)?', source_url)
        if not source:
            raise ValueError('Review source must be an issue/discussion in this repository')
        if 'contributor' in record:
            contributor = validate_contributor(record.get('contributor'))
            expected = source_contributor(source[1], source[2], source_url)
            if contributor != expected:
                raise ValueError('Review record contributor does not match source')
        else:
            try:
                contributor = source_contributor(source[1], source[2], source_url)
            except (subprocess.CalledProcessError, ValueError, RuntimeError):
                contributor = None
        records.append({'key': match[1], 'kind': {'issues': 'issue', 'discussions': 'discussion'}[source[1]],
                        'number': source[2], 'url': source_url, 'disposition': record.get('disposition'),
                        'target': record.get('target'), 'contributor': contributor})
    return records


def pending(candidates, proposals):
    directory = Path(__file__).resolve().parents[1] / 'feedback/reviews'
    seen = {path.stem for path in directory.glob('*.json') if re.fullmatch('[a-f0-9]{64}', path.stem)}
    for pr in proposals:
        if trusted_proposal(pr):
            if automation_author(pr):
                keys = MARKER.findall(pr.get('body') or '')
                if keys:
                    seen.update(keys)
                    continue
            seen.update(record['key'] for record in proposal_records(pr))
    return [item for item in candidates if item['key'] not in seen]


def discussion_comments(number):
    # GraphQL pagination includes replies to older comments, not just root posts.
    query = '''query($o:String!,$r:String!,$n:Int!,$cursor:String){repository(owner:$o,name:$r){discussion(number:$n){comments(first:100,after:$cursor){nodes{id url body author{login __typename} replies(first:100){nodes{id url body author{login __typename}} pageInfo{hasNextPage endCursor}}} pageInfo{hasNextPage endCursor}}}}}'''
    owner, name = REPO.split('/')
    result, cursor = [], None
    while True:
        data = api('graphql', {'query': query, 'variables': {'o': owner, 'r': name, 'n': number, 'cursor': cursor}})
        if data.get('errors'):
            raise RuntimeError(data['errors'])
        connection = data['data']['repository']['discussion']['comments']
        for comment in connection['nodes']:
            result.append(comment)
            replies = comment['replies']
            result.extend(reply | {'parent_id': comment['id']} for reply in replies['nodes'])
            while replies['pageInfo']['hasNextPage']:
                q = '''query($id:ID!,$cursor:String){node(id:$id){... on DiscussionComment{replies(first:100,after:$cursor){nodes{id url body author{login __typename}} pageInfo{hasNextPage endCursor}}}}}'''
                data = api('graphql', {'query': q, 'variables': {'id': comment['id'], 'cursor': replies['pageInfo']['endCursor']}})
                if data.get('errors'):
                    raise RuntimeError(data['errors'])
                replies = data['data']['node']['replies']
                result.extend(reply | {'parent_id': comment['id']} for reply in replies['nodes'])
        if not connection['pageInfo']['hasNextPage']:
            return result
        cursor = connection['pageInfo']['endCursor']


def collect():
    candidates = []
    for issue in pages(f'repos/{REPO}/issues?state=open&labels=textbook%20feedback'):
        if 'pull_request' not in issue:
            candidates.append(snapshot('issue', issue, pages(f'repos/{REPO}/issues/{issue["number"]}/comments')))
    # The approved file is bound to one destination. Other conversations stay
    # in Discussions unless a reader links their comment from a correction issue.
    thread = api(f'repos/{REPO}/discussions/1')
    if thread.get('state', 'open') == 'open':
        for comment in discussion_comments(1):
            if approved_post(comment):
                revision = hashlib.sha256(APPROVED_SOURCE.read_bytes()).hexdigest()
                # Retain the original submission identity across the repository rename.
                key_url = comment['url'].replace(REPO_URL, LEGACY_URL, 1)
                key = hashlib.sha256(f"{key_url}:{revision}".encode()).hexdigest()
                candidates.append({'kind': 'discussion', 'number': 1, 'key': key,
                                   'url': comment['url'], 'title': thread['title'],
                                   'contributor': resolve_contributor(comment),
                                   'approved_file': 'feedback/submissions/chapter01-review.ko.md',
                                   'file_sha256': revision})
    proposals = pages(f'repos/{REPO}/pulls?state=all&sort=created&direction=desc')
    return pending(candidates, proposals)


def main():
    event_name = os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch')
    event_path = os.environ.get('GITHUB_EVENT_PATH')
    event = json.loads(Path(event_path).read_text()) if event_path else {}
    eligible = event_qualifies(event_name, event)
    smoke = os.environ.get('SMOKE_TEST') == 'true'
    # One outstanding proposal keeps review load bounded; input is picked up later.
    proposals = pages(f'repos/{REPO}/pulls?state=open') if eligible else []
    outstanding = any(trusted_proposal(pr) for pr in proposals)
    blocked = [] if not eligible or smoke or outstanding else blocked_proposals()
    items = []
    collected_at = None
    if eligible and not smoke and not outstanding and not blocked:
        if event_name not in ('schedule', 'workflow_dispatch'):
            # Workflow-level concurrency serializes intake through publication.
            # One active run + the latest pending run coalesce bursts; never
            # cancel an active agent or safe-output write because of a comment.
            time.sleep(min(120, max(0, int(os.environ.get('FEEDBACK_DEBOUNCE_SECONDS', '0')))))
        collected_at = datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace('+00:00', 'Z')
        items = collect()[:3]
    run = eligible and (smoke or bool(items))
    if run and os.environ.get('HAS_KEY') == 'false':
        raise RuntimeError('ANTHROPIC_API_KEY is required when feedback is ready')
    snapshot_path = os.environ.get('INTAKE_SNAPSHOT_PATH')
    if snapshot_path and run and not smoke:
        Path(snapshot_path).write_text(json.dumps({
            'run_id': os.environ.get('GITHUB_RUN_ID', ''),
            'collected_at': collected_at,
            'items': items,
        }, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    values = {'run': str(run).lower(), 'items': json.dumps(items, ensure_ascii=False), 'smoke': str(smoke).lower()}
    if os.environ.get('GITHUB_OUTPUT'):
        with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
            for key, value in values.items():
                out.write(f'{key}={value}\n')
    print(json.dumps({'run': run, 'selected': items, 'outstanding_proposal': outstanding,
                      'event': event_name, 'eligible_event': eligible,
                      'blocked_proposal_issues': [i['html_url'] for i in blocked]}, ensure_ascii=False))
    if blocked:
        print('::warning::PR creation is blocked. Resolve and close the linked fallback issue before resuming normal AI reviews.')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--queue', action='store_true', help='Print pending feedback and revision keys using GitHub reads only')
    if parser.parse_args().queue:
        print(json.dumps(collect(), indent=2, ensure_ascii=False))
    else:
        main()
