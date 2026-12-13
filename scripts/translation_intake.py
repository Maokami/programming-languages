"""Select at most one chapter across open human and agent translation proposals."""
import base64
import os
import shutil
import subprocess
from datetime import datetime, timedelta, timezone
from tempfile import TemporaryDirectory
from time import monotonic
from pathlib import Path
import re
import sys

from reader_feedback import automation_author, REPO, api, pages
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))
from translation import CHAPTER_RANGE, HEADER, ROOT, chapter_paths, digest, queue, stamps
from translation import state as chapter_state

MANUSCRIPT = re.compile(r'verso/PLBook/Translations/Ch\d{2}\.lean$')
CLOSED_TRANSLATION_BASES = ('main', 'curriculum-v1.2')


def trusted_translation(pr, *, bases=('main',)):
    return (automation_author(pr)
            and (pr.get('head', {}).get('repo') or {}).get('full_name') == REPO
            and pr.get('base', {}).get('ref') in bases
            and pr['title'].startswith('[Korean translation]'))


TERM_FILES = {'verso/PLBook/Glossary.lean', 'verso/term-evidence.json'}


def translation_files(pr):
    files = pages(f'repos/{REPO}/pulls/{pr["number"]}/files')
    chapters = {f['filename'] for f in files if MANUSCRIPT.fullmatch(f['filename'])}
    if not chapters:
        return []
    relevant = chapters | TERM_FILES | {path.replace('/Translations/', '/') for path in chapters}
    return [f for f in files if f['filename'] in relevant]


MAX_INPUT_BYTES = 256 * 1024
STAMP_TIMEOUT = 10


def bounded_content(path, read=None):
    blob = (read or api)(path)
    if blob.get('encoding', 'base64') != 'base64' or blob.get('size', 0) > MAX_INPUT_BYTES:
        raise ValueError('Fingerprint input unavailable or too large')
    encoded = blob['content']
    if len(encoded) > MAX_INPUT_BYTES * 2:
        raise ValueError('Oversize encoded fingerprint input')
    content = base64.b64decode(encoded)
    if len(content) > MAX_INPUT_BYTES:
        raise ValueError('Oversize fingerprint input')
    return content


def merge_ancestor(head):
    base = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    comparison = api(f'repos/{REPO}/compare/{base}...{head}')
    return comparison['merge_base_commit']['sha']


class AddedFileConflict(ValueError):
    pass


def merged_file(path, status, ancestor, head):
    """Read the file that a clean three-way merge would place at this path."""
    endpoint = f'repos/{REPO}/contents/{path}'
    proposed = bounded_content(f'{endpoint}?ref={head}')
    local = ROOT / Path(path).relative_to('verso')
    if status == 'added' and not local.exists():
        return proposed
    if not local.is_file() or local.stat().st_size > MAX_INPUT_BYTES:
        raise ValueError('Missing or oversize base file')
    base = local.read_bytes()
    if base == proposed:
        return proposed
    if status == 'added':
        raise AddedFileConflict(path)
    if status != 'modified':
        raise ValueError('Conflicting or unsupported file change')
    original = bounded_content(f'{endpoint}?ref={ancestor}')
    if base == original:
        return proposed
    if proposed == original:
        return base
    # Use the squash strategy itself. Older supported Git versions cannot
    # select ort's histogram algorithm with merge-file.
    with TemporaryDirectory() as tmp:
        deadline = monotonic() + STAMP_TIMEOUT
        env = {'PATH': os.environ['PATH'], 'GIT_CONFIG_NOSYSTEM': '1', 'GIT_CONFIG_GLOBAL': os.devnull}

        def git(*args):
            subprocess.run(['git', '-c', 'user.name=Fingerprint', '-c', 'user.email=local@invalid', *args],
                           cwd=tmp, env=env, check=True, capture_output=True, timeout=max(0, deadline - monotonic()))

        target = Path(tmp) / 'content'
        git('init', '-q', '--template=', '-b', 'ancestor')
        target.write_bytes(original)
        git('add', 'content')
        git('commit', '-qm', 'ancestor')
        for branch, content in (('proposal', proposed), ('base', base)):
            git('switch', '-qc', branch, 'ancestor')
            target.write_bytes(content)
            git('commit', '-qam', branch)
        git('merge', '--squash', '-s', 'ort', 'proposal')
        merged = target.read_bytes()
    if len(merged) > MAX_INPUT_BYTES:
        raise ValueError('Oversize merged file')
    return merged


def stamps_with_terminology(number, english, term_content):
    # Only the trusted checkout supplies executable Python.
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'PLBook').mkdir()
        shutil.copyfile(ROOT / 'translation.py', root / 'translation.py')
        (root / 'PLBook' / f'Ch{number:02}.lean').write_text(english)
        for path in sorted(TERM_FILES):
            (root / Path(path).relative_to('verso')).write_bytes(term_content(path))
        output = subprocess.check_output([sys.executable, '-I', str(root / 'translation.py'),
                                          '--chapter', str(number)], text=True, timeout=STAMP_TIMEOUT,
                                         stderr=subprocess.PIPE)
        header = HEADER.match(output)
        if not header:
            raise ValueError('Canonical translator returned no fingerprints')
        return header.groups()


def merged_stamps(changed_terms, ancestor, head, number, english):
    def term_content(path):
        if path in changed_terms:
            return merged_file(path, changed_terms[path], ancestor, head)
        local = ROOT / Path(path).relative_to('verso')
        if local.stat().st_size > MAX_INPUT_BYTES:
            raise ValueError('Oversize base terminology')
        return local.read_bytes()

    return stamps_with_terminology(number, english, term_content)


def fingerprint(files, pr=None):
    states = set()
    changed_terms = {f['filename']: f['status'] for f in files if f['filename'] in TERM_FILES}
    chapters = [f for f in files if MANUSCRIPT.fullmatch(f['filename'])]
    if changed_terms and (not pr or not trusted_translation(pr) or len(chapters) != 1):
        return 'unknown'
    changes = {f['filename']: f for f in files}
    for file in chapters:
        number = int(Path(file['filename']).stem[2:])
        source, korean = chapter_paths(number)
        english_path = file['filename'].replace('/Translations/', '/')
        english_file = changes.get(english_path)
        if english_file and not pr:
            states.add('unknown')
            continue
        if not file.get('sha') or file.get('status') == 'removed' or (not source.exists() and not english_file):
            states.add('unknown')
            continue
        added_draft = (pr and pr.get('draft') is True and file['status'] == 'added'
                       and trusted_translation(pr))
        try:
            if pr:
                head = pr['head']['sha']
                ancestor = merge_ancestor(head) if changed_terms or english_file or file['status'] == 'modified' else None
                content = merged_file(file['filename'], file['status'], ancestor, head)
                if added_draft and korean.is_file() and chapter_state(number) == 'current':
                    states.add('stale')
                    continue
            else:
                content = bounded_content(f'repos/{REPO}/git/blobs/{file["sha"]}')
            header = HEADER.match(content.decode().replace('\r\n', '\n').replace('\r', '\n'))
            if english_file:
                raw = merged_file(english_path, english_file['status'], ancestor, head)
                english = raw.decode().replace('\r\n', '\n').replace('\r', '\n')
            else:
                english = source.read_text()
            expected = merged_stamps(changed_terms, ancestor, head, number, english) if changed_terms else stamps(english)
            states.add('unknown' if not header else 'current' if header.groups() == expected else 'stale')
        except AddedFileConflict:
            states.add('stale' if added_draft else 'unknown')
        except (subprocess.SubprocessError, ValueError, KeyError):
            states.add('unknown')
    if 'stale' in states:
        return 'stale'
    return 'current' if states == {'current'} else 'unknown'


def translation_blocker(issue):
    return ('pull_request' not in issue and automation_author(issue)
            and '<!-- gh-aw-workflow-id: korean-translation -->' in (issue.get('body') or ''))


MAX_SUPERSEDES = 3  # 24시간 동안 표식을 단(교체를 시도한) PR 수 상한
SUPERSEDE_WINDOW = timedelta(hours=24)
MARKER = re.compile(r'<!-- translation-superseded: pr=(\d+) -->')
LOOKUP_ERRORS = (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError, RuntimeError)


def human_activity(pr):
    number = pr['number']
    automation = {pr['user']['login'], 'github-actions[bot]'}
    checks = [(f'pulls/{number}/commits', 'author', 'human-commit'),
              (f'pulls/{number}/reviews', 'user', 'human-review'),
              (f'pulls/{number}/comments', 'user', 'human-comment'),
              (f'issues/{number}/comments', 'user', 'human-comment'),
              (f'issues/{number}/events', 'actor', 'human-event')]
    try:
        for path, field, reason in checks:
            rows = pages(f'repos/{REPO}/{path}')
            if field == 'author' and (not rows or len(rows) >= 250):
                return 'lookup-error'
            for row in rows:
                if field == 'actor' and row.get('event') in ('subscribed', 'unsubscribed', 'mentioned'):
                    continue
                if (row.get(field) or {}).get('login') not in automation:
                    return reason
    except LOOKUP_ERRORS:
        return 'lookup-error'
    return ''


def hold_reason(trusted, draft, chapters, state, activity):
    if state != 'stale':
        return state
    if not trusted:
        return 'human-author'
    if not draft:
        return 'ready'
    if chapters != 1:
        return 'multiple-chapters'
    return activity


def pr_hold(pr, files, state):
    if state != 'stale':
        return state
    reason = hold_reason(trusted_translation(pr), pr.get('draft') is True,
                         sum(bool(MANUSCRIPT.fullmatch(f['filename'])) for f in files), state, '')
    return reason or human_activity(pr)


def recent_supersedes(candidates, now):
    since = now - SUPERSEDE_WINDOW
    path = f'repos/{REPO}/issues/comments?since={since.strftime("%Y-%m-%dT%H:%M:%SZ")}'
    numbers = set()
    for comment in pages(path):
        if (comment['user'] or {}).get('login') != 'github-actions[bot]':
            continue
        marker = MARKER.match(comment['body'] or '')
        if marker and comment['issue_url'].endswith('/issues/' + marker[1]):
            created = datetime.fromisoformat(comment['created_at'].replace('Z', '+00:00'))
            if created >= since:
                numbers.add(int(marker[1]))
    return len(numbers.difference(pr['number'] for pr in candidates))


def open_decision(facts, recent):
    """Return the first blocking fact, or the ordered candidates for replacement."""
    for pr, state, reason in facts:
        if reason:
            return (pr, state, reason), []
    candidates = [pr for pr, _, _ in facts]
    if candidates and (recent is None or recent + len(candidates) > MAX_SUPERSEDES):
        reason = 'lookup-error' if recent is None else 'supersede-limit'
        return (candidates[0], 'stale', reason), []
    return None, candidates


def assess_open(opened, read_files, *, cleanup=False):
    facts = []
    for pr in opened:
        files = read_files(pr)
        if not files:
            continue
        try:
            covered = False
            if cleanup:
                chapters = [int(Path(f['filename']).stem[2:])
                            for f in files if MANUSCRIPT.fullmatch(f['filename'])]
                if len(chapters) != 1 or chapters[0] not in CHAPTER_RANGE:
                    continue
                covered = chapter_state(chapters[0]) == 'current'
            state = 'stale' if covered else fingerprint(files, pr)
        except LOOKUP_ERRORS:
            state = 'unknown'
        reason = pr_hold(pr, files, state)
        if cleanup and reason:
            continue
        facts.append((pr, state, reason))
        if reason:
            break
    return assess_facts(facts)


def assess_facts(facts):
    recent: int | None = 0
    if facts and not any(reason for _, _, reason in facts):
        try:
            recent = recent_supersedes([pr for pr, _, _ in facts], datetime.now(timezone.utc))
        except LOOKUP_ERRORS:
            recent = None
    return open_decision(facts, recent)


def supersede(pr, *, replacement=True):
    number = pr['number']
    path = f'repos/{REPO}/issues/{number}/comments'
    marker = f'<!-- translation-superseded: pr={number} -->'
    comments = pages(path)
    if not any((c['user'] or {}).get('login') == 'github-actions[bot]' and
               (c['body'] or '').startswith(marker) for c in comments):
        run = f'https://github.com/{REPO}/actions/runs/{os.environ["GITHUB_RUN_ID"]}'
        reason = ('원문·용어 지문이 달라져 번역 초안 교체를 시도합니다. '
                  '대기열 순서로 다음 장을 선택합니다.' if replacement else
                  '본편 번역이 모두 최신 상태여서 이 초안의 자동 종료를 시도합니다.')
        api(path, {'body': f'{marker}\n{reason} [번역 실행]({run}). 다시 열면 자동 교체를 보류합니다.'})
    # A review can arrive while intake reads history, selects a chapter or posts its receipt.
    try:
        latest = api(f'repos/{REPO}/pulls/{number}')
        if (latest['state'] != 'open' or not trusted_translation(latest)
                or latest['head']['sha'] != pr['head']['sha']):
            return 'pr-changed'
        if latest.get('draft') is not True:
            return 'ready'
        reason = human_activity(latest)
    except LOOKUP_ERRORS:
        return 'lookup-error'
    if reason:
        return reason
    subprocess.run(['gh', 'api', '--method', 'PATCH', f'repos/{REPO}/pulls/{number}', '-f', 'state=closed'],
                   check=True, stdout=subprocess.DEVNULL)


def blocked_message(pr, state, reason):
    hold = '' if reason in ('unknown', 'current') else f' hold={reason}'
    return (f'Translation review in progress: {pr["html_url"]}{hold} '
            f'blocked_by=#{pr["number"]} state={state}')


def open_blocker():
    return next((issue['html_url'] for issue in pages(f'repos/{REPO}/issues?state=open')
                 if translation_blocker(issue)), None)


def decide(pending, blocker, opened, selections):
    if not pending:
        return None, [], 'All chapters are up to date.'
    if blocker:
        return None, [], f'Agent reported a blocker: {blocker}'
    blocked, candidates = opened
    if blocked:
        pr, state, reason = blocked
        return None, [], blocked_message(pr, state, reason)
    selection = next(iter(selections), None)
    if selection is None:
        return None, [], ('Remaining revisions already have closed proposals. '
                          f'A maintainer can reopen one or label it {RETRY_LABEL}.')
    replaced = ', '.join(f'#{pr["number"]}' for pr in candidates)
    prefix = f'Superseded {replaced}. ' if replaced else ''
    return selection, candidates, f'{prefix}Selected chapter {selection[0]:02}.'


CLOSED_PRS_PER_PAGE = 100
ISSUE_EVENTS_PER_PAGE = 100
MAX_CLOSED_PR_PAGES = 10
MAX_DECISION_REQUESTS = 120
DECISION_LOOKUP_SECONDS = 30
RETRY_LABEL = 'translation: retry'
DECISION_MARKER = re.compile(r'<!-- translation: ([0-9a-f]{64}) -->')


class DecisionLookupLimit(Exception):
    pass


def owner_closed(pr, read):
    path = f'repos/{REPO}/issues/{pr["number"]}/events?per_page={ISSUE_EVENTS_PER_PAGE}'
    page = 1
    while True:
        events = read(f'{path}&page={page}')
        for event in reversed(events):
            if event['event'] == 'closed' and event['created_at'] == pr['closed_at']:
                # Supersession comments can survive an aborted close. The actor
                # on the current close distinguishes the owner's decision.
                actor = event.get('actor') or {}
                return actor.get('type') == 'User' and actor.get('login') == REPO.split('/')[0]
        if len(events) < ISSUE_EVENTS_PER_PAGE:
            return False
        page += 1


def proposal_decisions(pr, fingerprints_by_path, read):
    if (pr['merged_at'] or not trusted_translation(pr, bases=CLOSED_TRANSLATION_BASES)
            or any(label['name'] == RETRY_LABEL for label in pr.get('labels', []))
            or not owner_closed(pr, read)):
        return
    legacy_keys = DECISION_MARKER.findall(pr['body'] or '')
    try:
        files = read(f'repos/{REPO}/pulls/{pr["number"]}/files?per_page=100')
    except LOOKUP_ERRORS:
        yield from legacy_keys
        return
    changes_terms = any(file['filename'] in TERM_FILES for file in files)
    if not changes_terms:
        yield from legacy_keys
    base_terms = None
    for file in files:
        filename = file['filename']
        if filename not in fingerprints_by_path or file['status'] == 'removed':
            continue
        english, english_sha, key = fingerprints_by_path[filename]
        head = pr['head']['sha']
        content = bounded_content(f'repos/{REPO}/contents/{filename}?ref={head}', read)
        header = HEADER.match(content.decode().replace('\r\n', '\n'))
        if not header or header[1] != english_sha:
            continue
        proposal_stamps = header.groups()
        if changes_terms:
            # The header confirms the English input, while its vocabulary
            # reflects the proposal. Recover the intake vocabulary at base.sha.
            if base_terms is None:
                base = pr['base'].get('sha')
                if not base:
                    raise ValueError('Missing translation proposal base SHA')
                base_terms = {path: bounded_content(f'repos/{REPO}/contents/{path}?ref={base}', read)
                              for path in sorted(TERM_FILES)}
            number = int(Path(filename).stem[2:])
            proposal_stamps = stamps_with_terminology(number, english, base_terms.__getitem__)
        if digest(':'.join(proposal_stamps)) == key:
            yield key


def closed_translation_decisions(fingerprints_by_path: dict[str, tuple[str, str, str]]) -> set[str]:
    # Search both current and former bases in one recent history and share one lookup budget.
    path = (f'repos/{REPO}/pulls?state=closed&sort=updated&direction=desc'
            f'&per_page={CLOSED_PRS_PER_PAGE}')
    decisions: set[str] = set()
    pending_keys = {key for _, _, key in fingerprints_by_path.values()}
    deadline = monotonic() + DECISION_LOOKUP_SECONDS
    remaining_requests = MAX_DECISION_REQUESTS

    def read(route):
        nonlocal remaining_requests
        if remaining_requests <= 0:
            raise DecisionLookupLimit('request limit')
        remaining_time = deadline - monotonic()
        if remaining_time <= 0:
            raise DecisionLookupLimit('time limit')
        remaining_requests -= 1
        try:
            return api(route, timeout=remaining_time)
        except subprocess.TimeoutExpired as exc:
            raise DecisionLookupLimit('time limit') from exc

    try:
        for page in range(1, MAX_CLOSED_PR_PAGES + 1):
            closed = read(f'{path}&page={page}')
            for pr in closed:
                try:
                    decisions.update(proposal_decisions(pr, fingerprints_by_path, read))
                except LOOKUP_ERRORS:
                    # Preserve decisions verified before an incomplete read.
                    continue
                if pending_keys <= decisions:
                    return decisions
            if len(closed) < CLOSED_PRS_PER_PAGE:
                return decisions
        raise DecisionLookupLimit('page limit')
    except DecisionLookupLimit as exc:
        message = f'Closed translation decision lookup reached its {exc}. Unverified decisions were skipped.'
        print(message, file=sys.stderr)
        if summary := os.environ.get('GITHUB_STEP_SUMMARY'):
            with Path(summary).open('a') as stream:
                print(message, file=stream)
    except LOOKUP_ERRORS:
        pass
    return decisions


def available_chapters(pending):
    chapters = []
    fingerprints_by_path = {}
    for n in pending:
        english_path, korean = chapter_paths(n)
        english = english_path.read_text()
        english_sha, terminology_sha = stamps(english)
        key = digest(f'{english_sha}:{terminology_sha}')
        chapters.append((n, key))
        fingerprints_by_path[korean.relative_to(ROOT.parent).as_posix()] = (english, english_sha, key)
    if not chapters:
        return
    decisions = closed_translation_decisions(fingerprints_by_path)
    for n, key in chapters:
        if key not in decisions:
            yield n, key


def selection_plan():
    pending = queue()
    blocker = open_blocker() if pending else None
    if blocker:
        return decide(pending, blocker, (None, []), ())
    prs = pages(f'repos/{REPO}/pulls?state=open&base=main')
    if pending:
        opened = assess_open(prs, translation_files)
        return decide(pending, None, opened, available_chapters(pending))
    drafts = [pr for pr in prs if trusted_translation(pr) and pr.get('draft') is True]
    blocked, candidates = assess_open(drafts, translation_files, cleanup=True)
    if blocked:
        return None, [], blocked_message(*blocked)
    replaced = ', '.join(f'#{pr["number"]}' for pr in candidates)
    prefix = f'Superseded {replaced}. ' if replaced else ''
    return None, candidates, f'{prefix}All chapters are up to date.'


def select():
    """옛 테스트 호환용이며 운영 경로는 main()."""
    result, _, message = selection_plan()
    return result, message


def main():
    result, candidates, message = selection_plan()
    for pr in candidates:
        reason = supersede(pr, replacement=result is not None)
        if reason:
            result = None
            message = blocked_message(pr, 'stale', reason)
            break
    print(message)
    with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as stream:
        print(message, file=stream)
    if ' blocked_by=' in message:
        with Path(os.environ['GITHUB_OUTPUT']).open('a') as stream:
            for field in message.split()[-2:]:
                print(field, file=stream)
    if result:
        n, key = result
        with Path(os.environ['GITHUB_OUTPUT']).open('a') as stream:
            print(f'chapter={n:02}\nkey={key}', file=stream)


if __name__ == '__main__':
    main()
