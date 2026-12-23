"""Maintain one factual dashboard comment without an AI key or PR checkout."""
import html
import json
import os
import subprocess
from datetime import datetime, timezone
from pathlib import Path

from maintenance_intake import (
    DASHBOARD_TITLE,
    KST,
    digest,
    head_checks,
    korean_time,
    textbook_result,
)
from reader_feedback import LOOKUP_ERRORS as FEEDBACK_LOOKUP_ERRORS
from reader_feedback import (
    REPO,
    api,
    blocked_proposal,
    collect_candidates,
    discussion_comments,
    pages,
    review_proposals,
    select_feedback,
    trusted_proposal,
)
from review_capacity import recent_failure_hold
from translation_intake import (
    LOOKUP_ERRORS,
    assess_facts,
    available_chapters,
    fingerprint,
    pr_hold,
    queue,
    translation_blocker,
    translation_files,
)

DASHBOARD = 27
MARKER = '<!-- maintenance-live-status -->'
WORKFLOWS = ('reader-feedback.lock.yml', 'korean-translation.lock.yml', 'maintenance-triage.lock.yml')
PRODUCER_PATHS = {
    '.github/workflows/pages.yml',
    '.github/workflows/reader-feedback-followup.yml',
    '.github/workflows/feedback-tests.yml',
    '.github/workflows/reader-feedback.lock.yml',
    '.github/workflows/korean-translation.lock.yml',
    '.github/workflows/maintenance-triage.lock.yml',
}
PR_ACTIVITY = '.github/workflows/pr-activity.yml'
HOLD_LABELS = {
    'human-author': '사람이 연 PR',
    'ready': 'Ready 상태',
    'multiple-chapters': '여러 장',
    'human-commit': '사람 커밋',
    'human-review': '사람 리뷰',
    'human-comment': '사람 댓글',
    'human-event': '사람 이벤트(재개·라벨 등)',
    'lookup-error': '조회 실패',
    'supersede-limit': '24시간 교체 상한',
    'pr-changed': 'PR 변경됨',
    'current': '원문·용어 일치',
    'unknown': '지문 확인 필요',
}


def qualifies(name, event):
    if name in ('schedule', 'workflow_dispatch'):
        return True
    if name == 'workflow_run':
        run = event.get('workflow_run', {})
        if run.get('path') == PR_ACTIVITY and run.get('event') == 'pull_request':
            return True  # Fork PRs too: the dashboard only reads the API.
        return (run.get('path') in PRODUCER_PATHS
                and (run.get('head_repository') or {}).get('full_name') == REPO)
    if name in ('issues', 'issue_comment'):
        return event.get('issue', {}).get('number') != DASHBOARD
    return name in ('discussion', 'discussion_comment')


def cell(value):
    # Reader titles are display data, never Markdown links, mentions or HTML.
    return html.escape(str(value)).replace('\n', ' ').replace('\r', ' ').replace('|', '&#124;').replace('@', '&#64;').replace('[', '&#91;').replace(']', '&#93;').replace('`', '&#96;')


def unanswered_questions():
    query = """query($owner:String!,$name:String!,$cursor:String){
      repository(owner:$owner,name:$name){discussions(first:100,after:$cursor){
        nodes{number title category{slug} author{login} answer{id} closed comments{totalCount}}
        pageInfo{hasNextPage endCursor}}}}"""
    owner, name = REPO.split('/')
    cursor = None
    questions = []
    while True:
        result = api('graphql', {'query': query, 'variables': {'owner': owner, 'name': name, 'cursor': cursor}})
        connection = result['data']['repository']['discussions']
        for item in connection['nodes']:
            if item['category']['slug'] != 'q-a' or item['closed'] or item['answer']:
                continue
            author = (item['author'] or {}).get('login')
            if item['comments']['totalCount'] and any(
                    user.get('__typename') == 'User' and user.get('login') != author
                    for post in discussion_comments(item['number']) for user in [post.get('author') or {}]):
                continue
            questions.append({'number': item['number'], 'title': item['title']})
        if not connection['pageInfo']['hasNextPage']:
            return sorted(questions, key=lambda q: q['number'])
        cursor = connection['pageInfo']['endCursor']


def queue_hold_reason(pending, blocker, facts):
    if not pending:
        return '선택할 장 없음'
    if blocker:
        return f'차단 Issue #{blocker}'
    blocked, _ = assess_facts(facts)
    if blocked:
        pr, _, reason = blocked
        if reason in ('supersede-limit', 'lookup-error'):
            return reason
        return f'PR #{pr["number"]} · {HOLD_LABELS.get(reason, reason)}'
    if next(available_chapters(pending), None) is None:
        return '선택할 장 없음'
    # The refresh job has no AI credentials. Share just the run-history gate with C10.
    try:
        head_sha = api(f'repos/{REPO}/commits/main')['sha']
        failure = recent_failure_hold('korean-translation', head_sha, datetime.now(timezone.utc))
    except LOOKUP_ERRORS:
        return '기준 커밋 또는 실행 이력 조회 실패'
    if failure is not None:
        _, expiry = failure
        return f'24시간 실패 보류: {expiry.astimezone(KST):%Y-%m-%d %H:%M:%S} KST 이후 재시도'
    return ''


def feedback_review_mode(open_prs, open_issues, *, waiting=None):
    try:
        if any(blocked_proposal(issue) for issue in open_issues):
            return 'blocked_by_proposal'
        has_feedback = any(label['name'] == 'textbook feedback'
                           for issue in open_issues for label in issue.get('labels', []))
        if has_feedback or any(trusted_proposal(pr) for pr in open_prs):
            mode, _ = select_feedback(collect_candidates(), review_proposals(), waiting=waiting)
            return mode
    except FEEDBACK_LOOKUP_ERRORS:
        return 'incomplete'
    return None


def snapshot():
    issues, prs = [], []
    blocker = None
    open_issues = pages(f'repos/{REPO}/issues?state=open')
    for item in open_issues:
        if translation_blocker(item):
            blocker = item['number']
        if item['number'] == DASHBOARD or 'pull_request' in item:
            continue
        linked, open_prs = {}, []
        for event in pages(f'repos/{REPO}/issues/{item["number"]}/timeline'):
            source = (event.get('source') or {}).get('issue') or {}
            pr = source.get('pull_request') or {}
            # Use API-provided merge evidence, never infer resolution from mentions.
            if not pr or source.get('repository_url') != f'https://api.github.com/repos/{REPO}':
                continue
            if source.get('state') == 'open':
                open_prs.append(source['number'])
            if pr.get('merged_at'):
                linked[source['number']] = source['number']
        issues.append({'number': item['number'], 'title': item['title'], 'merged_prs': sorted(linked), 'open_prs': sorted(set(open_prs)),
                       'close_after_publication': any(label['name'] == 'close after publication' for label in item['labels'])})
    pending = queue()
    facts = []
    open_prs = pages(f'repos/{REPO}/pulls?state=open')
    for pr in open_prs:
        files = translation_files(pr) if pr['base']['ref'] == 'main' else []
        state = fingerprint(files, pr) if files else None
        hold = pr_hold(pr, files, state) if state == 'stale' else None
        if state:
            facts.append((pr, state, hold if state == 'stale' else state))
        prs.append({'number': pr['number'], 'title': pr['title'], 'draft': pr['draft'], 'sha': pr['head']['sha'],
                    'translation': state, 'hold': hold, 'created_at': pr['created_at'],
                    'verification': textbook_result(*head_checks(pr['head']['sha']))})
    if any(row['hold'] == '' for row in prs):
        queue_hold = queue_hold_reason(pending, blocker, facts)
        for row in prs:
            if row['hold'] == '':
                row['hold'] = queue_hold
    recent = api(f'repos/{REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=10')
    merged = [{'number': p['number'], 'title': p['title'], 'merged_at': p['merged_at']}
              for p in recent if p.get('merged_at')]
    runs = []
    for workflow in WORKFLOWS:
        latest = api(f'repos/{REPO}/actions/workflows/{workflow}/runs?branch=main&per_page=1')['workflow_runs']
        if not latest:
            continue
        run = latest[0]
        jobs = api(f'repos/{REPO}/actions/runs/{run["id"]}/jobs?per_page=100')['jobs']
        agent = next((j for j in jobs if j['name'] == 'agent'), None)
        runs.append({'id': run['id'], 'name': run['name'], 'status': run['status'], 'conclusion': run['conclusion'],
                     'agent': (agent.get('conclusion') or agent['status']) if agent else 'not-created'})
    waiting: list[tuple[dict, list[int]]] = []
    mode = feedback_review_mode(open_prs, open_issues, waiting=waiting)
    return {'questions': unanswered_questions(), 'translation_queue': len(pending),
            'feedback_review_mode': mode,
            'feedback_waiting': [(item['number'], blockers) for item, blockers in waiting],
            'issues': sorted(issues, key=lambda i: i['number']),
            'prs': sorted(prs, key=lambda p: p['number']), 'recent_merged': merged, 'runs': runs}


def render(data, now):
    link = f'https://github.com/{REPO}'
    lines = [MARKER, '<!-- maintenance-live-snapshot: ' + digest(data) + ' -->',
             '## 자동 현황 · AI 없이 갱신', f'목록·검사 상태를 확인한 시각 · {now}',
             'GitHub API로 집계한 현재 상태입니다. 본문의 AI 권고는 그 검토 시점의 기록이며, 이 댓글과 시점이 다를 수 있습니다.',
             f'열린 Issue **{len(data["issues"])}개** (#27 제외), 열린 PR **{len(data["prs"])}개**.',
             '| 열린 항목 | 현재 확인된 상태 |', '| --- | --- |']
    for item in data['issues']:
        state = '열림'
        if item['number'] == 6:
            state = 'gh-aw 관리 진단 기록 · 유지'
        if item.get('open_prs'):
            state += ' · 연결된 열린 PR ' + ', '.join(f'[#{n}]({link}/pull/{n})' for n in item['open_prs'])
        if item['merged_prs']:
            refs = ', '.join(f'[#{n}]({link}/pull/{n})' for n in item['merged_prs'])
            state += f' · 연결 PR 병합됨: {refs}. 요청 전체 해결·게시 여부 확인 후 닫기'
        if item['close_after_publication']:
            state += ' · 승인된 교재 수정 게시 후 자동 종료 허용'
        lines.append(f'| [#{item["number"]}]({link}/issues/{item["number"]}) {cell(item["title"])} | {state} |')
    for pr in data['prs']:
        state = '초안' if pr['draft'] else '검토 대기'
        lines.append(f'| [PR #{pr["number"]}]({link}/pull/{pr["number"]}) {cell(pr["title"])} | {state} · `{pr["sha"][:7]}` · [교재 검사 {pr["verification"]}]({link}/pull/{pr["number"]}/checks) |')
    if not data['issues'] and not data['prs']:
        lines.append('| 없음 | 열린 항목 없음 |')
    feedback_mode = data.get('feedback_review_mode')
    feedback_status = {
        'proposal': '충돌 없는 장의 독자 제안 가능',
        'chapter_busy': '같은 장의 열린 PR 대기 · AI 작업 생략',
        'blocked_by_proposal': '기존 제안이 다루는 리비전 또는 PR 생성 복구 대기',
        'noop': '선택할 신규 리비전 없음',
        'incomplete': '대기열 조회 실패',
    }.get(feedback_mode)
    if feedback_status:
        lines += ['', f'독자 의견 대기열 · {feedback_status} (`{feedback_mode}`)']
    for number, blockers in data.get('feedback_waiting', []):
        refs = ', '.join(f'#{pr}' for pr in blockers)
        lines.append(f'- #{number} · 같은 장의 PR {refs} 대기 (`chapter_busy`)')
    lines += ['', f'### 번역 대기열 · {data["translation_queue"]}장']
    for pr in data['prs']:
        if pr['translation']:
            state = {'current': '원문·용어 일치', 'stale': '원문·용어 변경', 'unknown': '지문 확인 필요'}[pr['translation']]
            hold = pr.get('hold')
            if hold:
                state += f' · 자동 교체 보류 ({HOLD_LABELS.get(hold, hold)})'
            elif hold == '':
                state += ' · 다음 번역 실행에서 교체 가능'
            created = korean_time(datetime.fromisoformat(pr['created_at'].replace('Z', '+00:00')))
            lines.append(f'- [PR #{pr["number"]}]({link}/pull/{pr["number"]}) · {state} · {created}부터 대기')
    lines += ['', '### 미답 질문', '| Q&A |', '| --- |']
    for question in data['questions']:
        number = question['number']
        lines.append(f'| [#{number}]({link}/discussions/{number}) {cell(question["title"])} |')
    if not data['questions']:
        lines.append('| 없음 |')
    lines += ['', '### 최근 병합', '최근 갱신된 닫힌 PR 10개 중 병합된 항목입니다. 병합만으로 게시 완료를 뜻하지 않습니다.']
    lines += [f'- [PR #{p["number"]}]({link}/pull/{p["number"]}) {cell(p["title"])} · {korean_time(datetime.fromisoformat(p["merged_at"].replace("Z", "+00:00")))}' for p in data['recent_merged']]
    lines += ['', '### 최근 워크플로 실행', '각 행은 가장 최근에 접수한 실행 한 건의 상태입니다.']
    states = {'pending': '대기 중', 'queued': '대기 중', 'waiting': '대기 중', 'in_progress': '진행 중',
              'success': '성공', 'failure': '실패', 'cancelled': '취소', 'skipped': '생략'}
    for run in data['runs']:
        result = run['conclusion'] or run['status']
        agent = run['agent']
        if agent == 'not-created':
            activity = 'AI 작업 시작 전' if run['status'] != 'completed' else 'AI 작업 미실행'
        else:
            activity = 'AI 작업 ' + states.get(agent, agent)
        lines.append(f'- [{cell(run["name"])}]({link}/actions/runs/{run["id"]}) · 실행 {states.get(result, result)} · {activity}')
    lines += ['', f'[수동 검토·서비스 복구 안내]({link}/blob/main/docs/review-recovery.ko.md)',
              '이 집계는 Issue를 닫거나 PR을 병합하지 않습니다. 관리자 판단·사유는 원래 글의 댓글에 남겨 주세요.']
    return '\n\n'.join(lines[:6]) + '\n\n' + '\n'.join(lines[6:]) + '\n'


def main():
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text()) if os.environ.get('GITHUB_EVENT_PATH') else {}
    if not qualifies(os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch'), event):
        return
    board = api(f'repos/{REPO}/issues/{DASHBOARD}')
    if board['title'] != DASHBOARD_TITLE or 'pull_request' in board:
        raise ValueError('Maintenance dashboard identity does not match')
    if board['state'] != 'open':
        return
    comments = pages(f'repos/{REPO}/issues/{DASHBOARD}/comments')
    existing = next((c for c in comments if c.get('user', {}).get('login') == 'github-actions[bot]'
                     and c.get('body', '').startswith(MARKER)), None)
    data = snapshot()
    marker = '<!-- maintenance-live-snapshot: ' + digest(data) + ' -->'
    if existing and marker in existing['body']:
        print('No state change; preserving the existing factual snapshot')
        return
    body = render(data, korean_time(datetime.now(timezone.utc)))
    if existing:
        subprocess.run(['gh', 'api', f'repos/{REPO}/issues/comments/{existing["id"]}', '--method', 'PATCH', '--input', '-'],
                       input=json.dumps({'body': body}), text=True, capture_output=True, check=True)
    else:
        api(f'repos/{REPO}/issues/{DASHBOARD}/comments', {'body': body})
    print('Updated factual maintenance status')


if __name__ == '__main__':
    main()
