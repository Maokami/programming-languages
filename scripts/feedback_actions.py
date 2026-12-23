"""Trusted-base automation: proposal notifications and checks, never executes PR code."""
import json
import os
import base64
import re
import subprocess
import hashlib
import sys
import time
from collections import defaultdict
from translation_intake import trusted_translation
from reader_feedback import automation_author, api, iter_pages, pages, snapshot, trusted_proposal, blocked_proposals, proposal_records, discussion_comments, SOURCE, REPO
import sync_open_notes
from reader_answers import answer_text, disposition, validate_question

BASE = 'main'
CONTEXT = 'Textbook verification'
QUEUE = 'reader-feedback.lock.yml'
QUEUE_RECEIPT_CONTEXT = 'Reader feedback queue'
CLOSE_LABEL = 'close after publication'
CLOSES_MANAGED = '<!-- reader-closes:managed -->'
CLOSES_START = '<!-- reader-closes:start -->'
CLOSES_END = '<!-- reader-closes:end -->'
CLOSES_BLOCK = re.compile(
    rf'(?:\r?\n\r?\n|\A){CLOSES_MANAGED}\r?\n\r?\n{CLOSES_START}\r?\n'
    rf'(?P<links>.*?)^{CLOSES_END}(?=\r?$)', re.M | re.S,
)
CLOSES_TRACKED = re.compile(r'^<!-- reader-closes:(covered|linked) ([1-9][0-9]*(?: [1-9][0-9]*)*) -->\r?$', re.M)
CLOSES_LINE = re.compile(r'^Closes #([1-9][0-9]*)[ \t]*\r?$', re.M)
CLOSING_KEYWORD = re.compile(
    r'(?<![\w/])(?:close[sd]?|fix(?:es|ed)?|resolve[sd]?):?[ \t]+'
    rf'(?:{re.escape(REPO)})?#([1-9][0-9]*)\b', re.I,
)
# A keyword shown in an HTML comment or a Markdown code example is not a link.
NON_PROSE = re.compile(
    r'<!--.*?-->|^ {0,3}(?P<fence>`{3,}|~{3,})[^\n]*\n.*?^ {0,3}(?P=fence)[^\n]*'
    r'|(?P<ticks>`+)[^`]+(?P=ticks)', re.M | re.S,
)


def closing_refs(pr, records):
    """Return eligible and changed issue numbers, or None for an out-of-scope PR."""
    if (not automation_author(pr) or not trusted_proposal(pr)
            or pr['state'] != 'open' or pr['base']['ref'] != 'main'
            or (pr['head'].get('repo') or {}).get('full_name') != REPO):
        return None
    by_issue = defaultdict(list)
    for record in records:
        if record['kind'] == 'issue':
            by_issue[int(record['number'])].append(record)
    eligible, changed = [], []
    for number in sorted(by_issue):
        reviews = by_issue[number]
        if any(review['disposition'] != 'change' for review in reviews):
            continue
        current = open_feedback_issue_key(number)
        if current is None:
            continue
        if any(review['key'] == current for review in reviews):
            eligible.append(number)
        else:
            changed.append(number)
    return eligible, changed


def open_feedback_issue_key(number):
    path = f'repos/{REPO}/issues/{number}'
    try:
        issue = api(path)
        if (not issue or 'pull_request' in issue or issue.get('state') != 'open'
                or not any(label.get('name') == 'textbook feedback' for label in issue.get('labels', []))):
            return None
        comments = pages(f'{path}/comments')
    except (subprocess.CalledProcessError, ValueError, RuntimeError):
        print(f'Skipping closing link for issue #{number}: issue or comments could not be read.')
        return None
    return snapshot('issue', issue, comments)['key']


def closing_notice(number, prose_linked):
    reason = f'Issue #{number}의 내용이나 댓글이 검토 뒤'
    if prose_linked:
        return (f'{reason} 바뀌었습니다. 본문의 다른 위치에 종료 키워드가 남아 있어 병합하면 이 Issue가 닫힙니다. '
                '원치 않으면 그 줄을 지우세요.')
    return (f'{reason} 바뀌어 자동 연결에서 제외했습니다. '
            '최신 내용을 확인하고 필요하면 PR 보완을 요청하세요.')


def sync_closing_block(pr, numbers, changed):
    body = pr.get('body') or ''
    block = CLOSES_BLOCK.search(body)
    # The marker survives a maintainer removing the block or its closing lines.
    if CLOSES_MANAGED in body and (not block or not block['links'].strip()):
        return
    outside = CLOSES_BLOCK.sub('', body, count=1)
    existing = {int(number) for number in CLOSING_KEYWORD.findall(NON_PROSE.sub(' ', outside))}
    previous_content = block['links'] if block else ''
    tracked = {kind: {int(number) for number in ids.split()}
               for kind, ids in CLOSES_TRACKED.findall(previous_content)}
    visible_links = {int(number) for number in CLOSES_LINE.findall(previous_content)}
    # A tracked link missing from the body was removed by the maintainer. Keep
    # remembering it, but drop links the automation itself no longer selects.
    removed = tracked.get('linked', set()) - visible_links
    covered = tracked.get('covered', set())
    # Remember which links came from prose even if the maintainer deletes their keywords.
    covered.update(existing.intersection(numbers))
    links = set(numbers) - covered - removed
    parts = []
    for kind, ids in (('covered', covered), ('linked', links | removed)):
        if ids:
            parts.append(f'<!-- reader-closes:{kind} ' + ' '.join(map(str, sorted(ids))) + ' -->')
    if links:
        parts.append('\n'.join(f'Closes #{number}' for number in sorted(links)))
    parts.extend(closing_notice(number, number in existing) for number in changed)
    updated = outside
    if parts:
        separator = '\n\n' if outside else ''
        content = '\n\n'.join(parts)
        # Removing a link line can leave blank lines. Preserve that edit when
        # the remaining block already expresses the desired state.
        if [line for line in previous_content.splitlines() if line.strip()] == [
                line for line in content.splitlines() if line.strip()]:
            return
        updated += f'{separator}{CLOSES_MANAGED}\n\n{CLOSES_START}\n{content}\n{CLOSES_END}'
    if updated.replace('\r\n', '\n') == body.replace('\r\n', '\n'):
        return
    path = f'repos/{REPO}/pulls/{pr["number"]}'
    # Review and issue reads can take time. Leave newer PR edits alone.
    current = api(path)
    if ((current.get('body') or '') != body or current['head']['sha'] != pr['head']['sha']
            or closing_refs(current, ()) is None):
        return
    subprocess.run(['gh', 'api', path, '--method', 'PATCH', '--input', '-'],
                   input=json.dumps({'body': updated}), text=True, check=True, capture_output=True)


def published_head():
    for deployment in iter_pages(f'repos/{REPO}/deployments?environment=github-pages'):
        statuses = api(f'repos/{REPO}/deployments/{deployment["id"]}/statuses?per_page=1')
        if statuses and statuses[0]['state'] == 'success':
            return deployment['sha']
    return None


def close_published_issue(pr, number, records):
    """Opt-in completion, only after the caller verified a successful deployment."""
    if not pr.get('merged_at') or not records or any(r.get('disposition') != 'change' for r in records):
        return
    issue = api(f'repos/{REPO}/issues/{number}')
    if (issue.get('state') != 'open' or 'pull_request' in issue
            or CLOSE_LABEL not in {label['name'] for label in issue.get('labels', [])}):
        return
    # A maintainer reopening an issue after this merge overrides this old decision.
    events = pages(f'repos/{REPO}/issues/{number}/events')
    if any(e.get('event') == 'reopened' and e.get('created_at', '') >= pr['merged_at'] for e in events):
        return
    comments = pages(f'repos/{REPO}/issues/{number}/comments')
    current = snapshot('issue', issue, comments)['key']
    if not any(r.get('key') == current for r in records):
        return  # A reader changed the request after the reviewed revision.
    subprocess.run(['gh', 'api', f'repos/{REPO}/issues/{number}', '--method', 'PATCH', '--input', '-'],
                   input=json.dumps({'state': 'closed', 'state_reason': 'completed'}),
                   text=True, check=True, capture_output=True)


def pr_number():
    """The one pull request named by PR activity or a recovery dispatch, if any."""
    value = os.environ.get('PR_NUMBER', '')
    if not value:
        return None
    if not re.fullmatch(r'[1-9][0-9]*', value):
        raise ValueError('PR_NUMBER must be a pull request number')
    return int(value)


def queue_receipt_description(closed_at, run_id=None, *, state='success'):
    if state == 'pending':
        return f'Resuming after {closed_at}'
    if state == 'error':
        return f'Dispatch rejected for {closed_at}'
    base = f'Resumed after {closed_at}'
    return f'{base} (run {run_id})' if run_id is not None else base


def has_queue_receipt(pr):
    """Whether an in-flight or completed dispatch receipt exists for this closing."""
    sha = (pr.get('head') or {}).get('sha')
    closed_at = pr.get('closed_at')
    if not sha or not closed_at:
        return False
    statuses = api(f'repos/{REPO}/commits/{sha}/status').get('statuses') or []
    pending_desc = queue_receipt_description(closed_at, state='pending')
    done_prefix = queue_receipt_description(closed_at, state='success')
    for s in statuses:
        if s.get('context') != QUEUE_RECEIPT_CONTEXT:
            continue
        state = s.get('state')
        desc = s.get('description') or ''
        if state == 'pending' and desc == pending_desc:
            return True
        if state == 'success' and (desc == done_prefix or desc.startswith(done_prefix + ' (')):
            return True
    return False


def record_queue_receipt(pr, details=None, *, state='success'):
    """Record a durable commit status for a queue dispatch attempt of this closing."""
    sha = (pr.get('head') or {}).get('sha')
    if not sha:
        return
    details = details if isinstance(details, dict) else {}
    run_id = details.get('workflow_run_id') if state == 'success' else None
    target_url = details.get('html_url') if state == 'success' else None
    if not target_url and os.environ.get('GITHUB_RUN_ID'):
        target_url = f'https://github.com/{REPO}/actions/runs/{os.environ["GITHUB_RUN_ID"]}'
    payload = {
        'state': state,
        'context': QUEUE_RECEIPT_CONTEXT,
        'description': queue_receipt_description(pr['closed_at'], run_id, state=state),
    }
    if target_url:
        payload['target_url'] = target_url
    api(f'repos/{REPO}/statuses/{sha}', payload)


def definite_dispatch_rejection(exc):
    """True only when GitHub explicitly rejected the dispatch POST (HTTP 4xx)."""
    if not isinstance(exc, subprocess.CalledProcessError):
        return False
    text = f'{exc.stderr or ""}\n{exc.output or ""}'
    return bool(re.search(r'\bHTTP 4\d\d\b', text))


def queue_run_after_close(pr):
    """Whether a queue-eligible Continuous reader feedback run started after the PR closed.

    Unrelated PR issue_comment runs are rejected by reader_feedback intake and do not count;
    only workflow_dispatch and schedule runs on BASE of REPO inspect the full queue.
    """
    for event in ('workflow_dispatch', 'schedule'):
        runs = api(
            f'repos/{REPO}/actions/workflows/{QUEUE}/runs'
            f'?event={event}&created=%3E%3D{pr["closed_at"]}&per_page=10'
        ).get('workflow_runs') or []
        if any(
            r.get('event') == event
            and r.get('head_branch') == BASE
            and (r.get('head_repository') or {}).get('full_name') == REPO
            and (r.get('status') != 'completed' or r.get('conclusion') == 'success')
            for r in runs
        ):
            return True
    return False


def decision_releases_queue(pr):
    """A closed trusted proposal from this repository resumes the feedback queue once.

    The decision comes from the pull request's current state, not from an event
    action: several signals for the same PR resume the queue only until a
    dispatch receipt is recorded for that closing or a queue-eligible Continuous
    reader feedback run (workflow_dispatch or schedule) starts after the PR closed.
    """
    if not (trusted_proposal(pr) and pr.get('state') == 'closed' and pr.get('closed_at')
            and pr.get('base', {}).get('ref') == BASE
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO):
        return False
    if has_queue_receipt(pr):
        return False
    return not queue_run_after_close(pr)


def resume_queue(number, *, sleep=time.sleep, attempts=18):
    """Dispatch Continuous reader feedback once for a closed trusted proposal from this repository.

    Runs in a job serialized per PR (reader-feedback-resume-queue-pr-N): rechecks
    before dispatching, writes a pending commit-status marker before POST so an
    uncertain failure or post-accept receipt write error never causes a second POST,
    clears the marker only on a definite HTTP 4xx dispatch rejection, and promotes
    the marker to success once POST is accepted.
    """
    pr = api(f'repos/{REPO}/pulls/{number}')
    if not decision_releases_queue(pr):
        print(f'PR #{number}: no queue resumption needed for this proposal.')
        return False
    record_queue_receipt(pr, state='pending')
    try:
        details = api(f'repos/{REPO}/actions/workflows/{QUEUE}/dispatches',
                      {'ref': BASE, 'return_run_details': True})
    except Exception as exc:
        if definite_dispatch_rejection(exc):
            record_queue_receipt(pr, state='error')
        raise
    run_id = details.get('workflow_run_id') if isinstance(details, dict) else None
    record_queue_receipt(pr, details, state='success')
    if run_id is not None:
        print(f'PR #{number}: resumed the reader feedback queue (run {run_id}).')
        return True
    for _ in range(attempts):
        sleep(10)
        if queue_run_after_close(pr):
            print(f'PR #{number}: resumed the reader feedback queue.')
            return True
    print(f'PR #{number}: dispatch accepted and receipt recorded; run listing is delayed.')
    return True


def reopened_since_check(pr, existing):
    """Whether the PR was reopened after its last verification status."""
    if not existing or not existing.get('updated_at'):
        return False
    reopened = [event['created_at'] for event in pages(f'repos/{REPO}/issues/{pr["number"]}/events')
                if event.get('event') == 'reopened']
    return bool(reopened) and max(reopened) > existing['updated_at']


def needs_book_check(existing, *, retry=False):
    if not existing:
        return True
    if existing['state'] == 'success':
        return False
    if existing['state'] == 'pending':
        match = re.fullmatch(r'https://github\.com/' + re.escape(REPO)
                             + r'/actions/runs/([0-9]+)', existing.get('target_url') or '')
        if match:
            try:
                run = api(f'repos/{REPO}/actions/runs/{match[1]}')
            except subprocess.CalledProcessError as error:
                if '(HTTP 404)' in (error.stderr or ''):
                    return True
                raise
            if run['status'] != 'completed':
                return False
        return True  # Recover a stale pending status after interruption.
    return retry  # Reader activity must not repeatedly rebuild a failing SHA.


def sources(pr, records=None):
    if records is None:
        records = proposal_records(pr)
    result = {(r['kind'], r['number']) for r in records}
    if automation_author(pr):
        result.update(SOURCE.findall(pr.get('body') or ''))
    return sorted(result)


def notification(pr, published=False, record=None, revision=None):
    record = record or {}
    disposition = record.get('disposition')
    if pr.get('merged_at') and disposition == 'no-change':
        state = '검토 완료 · 현재 원고를 유지합니다.'
    elif pr.get('merged_at') and disposition == 'needs-discussion':
        state = '검토 완료 · 원래 글에서 추가 논의를 기다립니다.'
    elif published:
        state = '교재에 반영되었습니다. GitHub Pages 게시가 완료되었습니다.'
    elif pr.get('merged_at'):
        state = '관리자가 승인했습니다. 교재 게시를 기다립니다.'
    elif pr['state'] == 'closed':
        state = '변경안이 닫혔습니다. 결정 사유는 PR의 대화에서 확인할 수 있습니다.'
    else:
        state = '변경안이 관리자 검토를 기다리고 있습니다.'
    lines = [f'<!-- reader-proposal: {pr["number"]} -->', state, pr['html_url']]
    if published and revision:
        if record.get('reader_answer'):
            lines.insert(1, record['reader_answer'])
        lines.append(f'게시 리비전 [{revision[:7]}](https://github.com/{REPO}/commit/{revision})')
        target = record.get('target') or ''
        if re.fullmatch(r'(?:ko/)?(?:chapter-(?:0[1-9]|[12][0-9]|3[0-8])/#ch[0-9]{2}[-a-z0-9]*|appendix-a[1-7]/#app-a[1-7][-a-z0-9]*)', target):
            lines.append('[교재 문단 보기](https://maokami.github.io/programming-languages/' + target + ')')
        if disposition == 'change' and record.get('kind') == 'issue':
            lines.append('PR의 해결 이슈로 연결된 Issue는 병합할 때 닫힙니다. '
                         '아직 열린 Issue에 `close after publication` 라벨이 있으면 게시 확인 후 종료 조건을 확인합니다. '
                         '추가 검토가 필요하면 닫힌 Issue를 다시 열 수 있습니다.')
    return '\n\n'.join(lines)


class GraphQLError(RuntimeError):
    def __init__(self, errors):
        self.errors = errors
        super().__init__('GitHub GraphQL: ' + '; '.join(str(e.get('message', e.get('type', 'unknown error'))) for e in errors))


def graphql(query, variables):
    try:
        result = api('graphql', {'query': query, 'variables': variables})
    except subprocess.CalledProcessError as exc:
        # gh exits nonzero for GraphQL errors. Preserve the API explanation,
        # not credentials, request bodies or a misleading exit-status-only log.
        try:
            result = json.loads(exc.stdout or '')
        except (ValueError, TypeError):
            raise exc
        if not result.get('errors'):
            raise exc
    if result.get('errors'):
        raise GraphQLError(result['errors'])
    return result['data']


def notice_changed(previous, proposed):
    line = re.compile(r'^게시 리비전 \[.*$', re.M)
    if line.search(previous) and not line.search(proposed):
        return False  # A delayed merge event must not undo a publication.
    return line.sub('', previous) != line.sub('', proposed)


def notify(pr, published=False, revision=None):
    marker = f'<!-- reader-proposal: {pr["number"]} -->'
    records = proposal_records(pr)
    if not published:
        # Reconcile links before the separate notification lookups can fail.
        refs = closing_refs(pr, records)
        if refs is not None:
            sync_closing_block(pr, *refs)
    by_source, deployed_records = {}, []
    issues_by_url = None
    for record in records:
        if published:
            # Read the record from the deployed commit, including later anchor repairs.
            path = f'feedback/reviews/{record["key"]}.json'
            result = api(f'repos/{REPO}/contents/{path}?ref={revision}')
            deployed = json.loads(base64.b64decode(result['content']))
            record = record | {'target': deployed.get('target'), 'disposition': disposition(deployed)}
            if (record['kind'] == 'issue' and deployed.get('source_url') == record['url']
                    and deployed.get('key') == record['key'] and 'public_question' in deployed
                    and not deployed.get('smoke_test')):
                validate_question(deployed)
                if issues_by_url is None:
                    issues = (sync_open_notes.fetch_open_feedback_issues()
                              + sync_open_notes.fetch_feedback_issues('CLOSED', sync_open_notes.PUBLIC_NOTE_LABEL))
                    issues_by_url = {issue['html_url']: issue for issue in issues}
                issue = issues_by_url.get(record['url'])
                if issue and sync_open_notes.resolution_is_public(issue, deployed['public_question']['note_hash']):
                    record['reader_answer'] = answer_text(deployed, record['target'].startswith('ko/'))
        by_source[record['kind'], record['number']] = record
        deployed_records.append(record)
    for kind, number in sources(pr, records):
        body = notification(pr, published, by_source.get((kind, number)), revision)
        if kind == 'issue':
            comments = pages(f'repos/{REPO}/issues/{number}/comments')
            existing = next((c for c in comments if c.get('user', {}).get('login') == 'github-actions[bot]' and marker in c['body']), None)
            if existing:
                if notice_changed(existing['body'], body):
                    # gh api supports explicit PATCH through method override.
                    subprocess.run(['gh', 'api', f'repos/{REPO}/issues/comments/{existing["id"]}', '--method', 'PATCH', '--input', '-'], input=json.dumps({'body': body}), text=True, check=True, capture_output=True)
            else:
                api(f'repos/{REPO}/issues/{number}/comments', {'body': body})
            if published:
                close_published_issue(pr, number, [r for r in deployed_records
                                                 if r['kind'] == 'issue' and r['number'] == number])
        else:
            record = by_source.get((kind, number), {})
            notify_discussion(number, record.get('url', ''), marker, body)


def notify_discussion(number, source_url, marker, body):
    posts = discussion_comments(int(number))
    parent = None
    if '#discussioncomment-' in source_url:
        original = next((post for post in posts if post.get('url') == source_url), None)
        if original is None:
            raise ValueError('Original discussion comment no longer exists: ' + source_url)
        parent = original.get('parent_id') or original['id']
    matching = []
    for post in posts:
        author = post.get('author') or {}
        if (post.get('parent_id') == parent and author.get('__typename') == 'Bot'
                and author.get('login') in ('github-actions', 'github-actions[bot]')
                and marker in post['body']):
            matching.append(post)
    # A fallback reply records a transition. Later unrelated deployments must
    # not append another identical published state just for a new revision SHA.
    state = '\n'.join(line for line in body.splitlines() if not line.startswith('게시 리비전 ['))
    transition = '<!-- reader-notice-version: ' + hashlib.sha256(state.encode()).hexdigest() + ' -->'
    if matching:
        post = matching[-1]
        if '게시 리비전 [' in post['body'] and '게시 리비전 [' not in body:
            return  # Replaying an old merge event cannot undo a published notice.
        if not notice_changed(post['body'], body) or transition in post['body']:
            return
        try:
            graphql('mutation($id:ID!,$body:String!){updateDiscussionComment(input:{commentId:$id,body:$body}){comment{id}}}',
                    {'id': post['id'], 'body': body})
            return
        except GraphQLError as exc:
            if not all(e.get('type') == 'FORBIDDEN' for e in exc.errors):
                raise
            print('Discussion comment update forbidden; recording the new state as a reply')
            body += '\n\n' + transition
    discussion = api(f'repos/{REPO}/discussions/{number}')
    graphql('mutation($id:ID!,$parent:ID,$body:String!){addDiscussionComment(input:{discussionId:$id,replyToId:$parent,body:$body}){comment{id}}}',
            {'id': discussion['node_id'], 'parent': parent, 'body': body})



def trusted_verification_origin(event_name, run):
    """Keep verification eligibility in step with reader-feedback-followup.yml's run-name."""
    if event_name != 'workflow_run' or run.get('path') == '.github/workflows/pr-activity.yml':
        return True
    if run.get('event') in ('push', 'schedule', 'workflow_dispatch'):
        return True
    owner = REPO.split('/')[0].casefold()
    return all(((run.get(field) or {}).get('login') or '').casefold() == owner
               for field in ('actor', 'triggering_actor'))


def main():
    with open(os.environ['GITHUB_EVENT_PATH']) as event_file:
        event = json.load(event_file)
    event_name = os.environ['GITHUB_EVENT_NAME']
    run = event.get('workflow_run', {})
    if run.get('path') == '.github/workflows/reader-feedback.lock.yml':
        blocked = blocked_proposals()
        if blocked:
            raise RuntimeError('PR creation did not complete; resolve and close fallback issues: '
                               + ', '.join(i['html_url'] for i in blocked))
    is_publish = run.get('path') == '.github/workflows/pages.yml'
    revision = run.get('head_sha')
    inputs = event.get('inputs') or {}
    if is_publish and revision != published_head():
        print('A later Pages deployment superseded this notification.')
        return
    if event_name == 'workflow_dispatch' and inputs.get('published_sha'):
        revision = inputs['published_sha']
        if not re.fullmatch('[0-9a-f]{40}', revision) or revision != published_head():
            raise ValueError('Requested revision is not the current successful Pages deployment')
        is_publish = True
    verify = trusted_verification_origin(event_name, run)
    number = pr_number()
    if number is not None:
        proposals = [api(f'repos/{REPO}/pulls/{number}')]
    else:
        proposals = pages(f'repos/{REPO}/pulls?state={"closed" if is_publish else "open"}')
    selected = []
    wake_queue = False
    for pr in proposals:
        translation = trusted_translation(pr)
        if not (trusted_proposal(pr) or translation) or pr['base']['ref'] != 'main':
            continue
        if event_name == 'workflow_dispatch' and inputs.get('pull_request') and pr.get('state') != 'closed':
            continue
        if is_publish:
            if translation or not pr.get('merged_at') or (event_name == 'workflow_run' and (
                    run.get('head_branch') != 'main' or run.get('event') not in ('push', 'workflow_dispatch', 'schedule'))):
                continue
            comparison = api(f'repos/{REPO}/compare/{pr["merge_commit_sha"]}...{revision}')
            if comparison['status'] not in ('ahead', 'identical'):
                continue
            notify(pr, published=True, revision=revision)
            continue
        if not translation:
            notify(pr)
        wake_queue = number is not None and decision_releases_queue(pr)
        if not verify or not automation_author(pr) or pr['state'] != 'open' or (
                pr['head'].get('repo') or {}).get('full_name') != REPO:
            continue
        statuses = api(f'repos/{REPO}/commits/{pr["head"]["sha"]}/status')['statuses']
        existing = next((s for s in statuses if s['context'] == CONTEXT), None)
        retry = ((event_name == 'workflow_dispatch' and inputs.get('retry_failed', 'true') == 'true')
                 or (number is not None and existing is not None and existing['state'] not in ('success', 'pending')
                     and reopened_since_check(pr, existing)))
        if not needs_book_check(existing, retry=retry):
            continue
        selected.append({'number': pr['number'], 'sha': pr['head']['sha'], 'base': pr['base']['sha']})
        api(f'repos/{REPO}/statuses/{pr["head"]["sha"]}', {'state': 'pending', 'context': CONTEXT,
            'description': 'Building the proposed textbook revision',
            'target_url': f'https://github.com/{REPO}/actions/runs/{os.environ["GITHUB_RUN_ID"]}'})
    with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
        out.write('matrix=' + json.dumps({'include': selected}) + '\n')
        out.write('has_prs=' + str(bool(selected)).lower() + '\n')
        out.write(f"number={number if wake_queue else ''}\n")
        out.write('wake_queue=' + str(wake_queue).lower() + '\n')


def cli(argv=None):
    args = sys.argv[1:] if argv is None else list(argv)
    if args == ['--resume-queue']:
        number = pr_number()
        if not number:
            raise ValueError('PR_NUMBER is required for --resume-queue')
        resume_queue(number)
        return
    if args:
        raise ValueError(f'Unknown arguments: {args}')
    main()


if __name__ == '__main__':
    cli()
