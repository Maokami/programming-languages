"""Admit explicit owner requests to revise an existing same-repository AI PR."""
import json
import os
import re
from pathlib import Path

from reader_feedback import REPO, api, automation_author, pages

ROOT = f'repos/{REPO}'
BASE = 'main'
COMMAND = re.compile(r'^/revise(?:\s+)(\S[\s\S]*)$')


def owner(user):
    return user.get('type') == 'User' and user.get('login', '').lower() == REPO.split('/')[0].lower()


def supported(pr):
    if (pr.get('state') != 'open' or pr.get('merged_at')
            or not automation_author(pr)
            or pr.get('base', {}).get('ref') != BASE
            or pr.get('head', {}).get('ref') in (None, '', BASE)
            or (pr.get('head', {}).get('repo') or {}).get('full_name') != REPO):
        return False
    # Creation workflows constrain the author/title/labels, not the branch name:
    # gh-aw accepts agent-chosen names or defaults to <workflow-id>-<random-hex>.
    title = pr.get('title', '')
    reader = (title.startswith('[Reader feedback] ')
              and any(x['name'] == 'reader proposal' for x in pr.get('labels', [])))
    translation = title.startswith('[Korean translation] ')
    return reader or translation


def request(name, event):
    if not owner(event.get('sender', {})):
        return None
    if name == 'issue_comment' and event.get('action') == 'created':
        issue, comment = event.get('issue', {}), event.get('comment', {})
        if not issue.get('pull_request') or not owner(comment.get('user', {})):
            return None
        if not COMMAND.fullmatch((comment.get('body') or '').strip()):
            return None
        return issue['number'], 'comment', comment['id']
    if name == 'pull_request_review' and event.get('action') == 'submitted':
        review = event.get('review', {})
        if owner(review.get('user', {})) and review.get('state', '').lower() == 'changes_requested':
            return event['pull_request']['number'], 'review', review['id']
    return None


def claimed(receipt):
    # Issued by the serialized workflow before its first model call. A failed
    # attempt can be retried explicitly with a new owner request.
    result = api(f'{ROOT}/actions/artifacts?name={receipt}')
    for artifact in result['artifacts']:
        run = api(f'{ROOT}/actions/runs/{artifact["workflow_run"]["id"]}')
        if (run['path'] == '.github/workflows/pr-revision.lock.yml'
                and run['head_repository']['full_name'] == REPO):
            return True
    return False


def valid_comment(post, number):
    return (owner(post.get('user', {}))
            and post.get('issue_url') == f'https://api.github.com/{ROOT}/issues/{number}'
            and post.get('created_at') == post.get('updated_at')
            and COMMAND.fullmatch((post.get('body') or '').strip()))


def revision(pr, kind, ident, comments=None):
    number, head = pr['number'], pr['head']['sha']
    if kind == 'comment':
        post = api(f'{ROOT}/issues/comments/{ident}')
        match = valid_comment(post, number)
        if not match:
            return None
        stamp = api(f'{ROOT}/commits/{head}')['commit']['committer']['date']
        if post['created_at'] <= stamp:
            return None
        body, inline = match.group(1), []
    else:
        post = api(f'{ROOT}/pulls/{number}/reviews/{ident}')
        if (not owner(post.get('user', {})) or post.get('state') != 'CHANGES_REQUESTED'
                or post.get('commit_id') != head):
            return None
        body = post.get('body') or ''
        inline = [{'path': p['path'], 'line': p.get('line'), 'body': p.get('body') or '',
                   'url': p['html_url']} for p in pages(f'{ROOT}/pulls/{number}/reviews/{ident}/comments')
                  if owner(p.get('user', {})) and (p.get('body') or '').strip()]
        if not body.strip() and not inline:
            return None
    receipt = f'pr-revision-{number}-{kind}-{ident}-{head}'
    if comments is None:
        comments = pages(f'{ROOT}/issues/{number}/comments')
    if any(automation_author(c) and (post['html_url'] in (c.get('body') or '')
                                    or receipt in (c.get('body') or '')) for c in comments):
        return None
    if claimed(receipt):
        return None
    return {'number': number, 'head': head, 'branch': pr['head']['ref'], 'receipt': receipt,
            'kind': kind, 'url': post['html_url'], 'body': body, 'inline': inline}


def recover(pr):
    number = pr['number']
    comments = pages(f'{ROOT}/issues/{number}/comments')
    reviews = pages(f'{ROOT}/pulls/{number}/reviews')
    requests = [(c['created_at'], 'comment', c['id']) for c in comments if valid_comment(c, number)]
    # GitHub lists reviews chronologically. A newer approval supersedes a
    # change request even when the PR head has not moved.
    for review in reversed(reviews):
        if not owner(review.get('user', {})) or review.get('commit_id') != pr['head']['sha']:
            continue
        if review['state'] == 'APPROVED':
            requests = [r for r in requests if r[0] > review['submitted_at']]
            break
        if review['state'] == 'CHANGES_REQUESTED':
            requests.append((review['submitted_at'], 'review', review['id']))
    for _, kind, ident in sorted(requests, reverse=True):
        if item := revision(pr, kind, ident, comments):
            return item
    return None


def collect(name, event):
    if selected := request(name, event):
        number, kind, ident = selected
        pr = api(f'{ROOT}/pulls/{number}')
        return revision(pr, kind, ident) if supported(pr) else None
    if name not in ('schedule', 'workflow_dispatch'):
        return None
    inputs = event.get('inputs') or {}
    if inputs.get('aw_context') or event.get('ref', BASE) not in (BASE, f'refs/heads/{BASE}'):
        return None
    if name == 'workflow_dispatch' and 'sender' in event and not owner(event['sender']):
        return None
    number = (inputs.get('pr_number') or '').strip()
    if number:
        if not re.fullmatch('[1-9][0-9]*', number):
            raise ValueError('Expected a positive PR number')
        candidates = [api(f'{ROOT}/pulls/{number}')]
    else:
        candidates = pages(f'{ROOT}/pulls?state=open&base={BASE}')
    for pr in candidates:
        if supported(pr) and (item := recover(pr)):
            return item
    return None


def main():
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    item = collect(os.environ['GITHUB_EVENT_NAME'], event)
    with Path(os.environ['GITHUB_OUTPUT']).open('a') as out:
        print('eligible=' + str(item is not None).lower(), file=out)
        if item:
            for field in ('number', 'head', 'branch', 'receipt'):
                print(f'{field}={item[field]}', file=out)
        print('request=' + json.dumps(item, ensure_ascii=True), file=out)
    with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
        if item:
            print(f'PR #{item["number"]}: owner revision request accepted at `{item["head"]}`. '
                  'AI capacity and publication checks still apply.', file=out)
        else:
            print('No eligible owner /revise command or current-head Request changes review. '
                  'Only open same-repository reader-feedback and Korean-translation bot PRs are supported.', file=out)


if __name__ == '__main__':
    main()
