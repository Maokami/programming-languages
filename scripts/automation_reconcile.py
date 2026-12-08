"""Recover missing workflow transitions from trusted repository state."""
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from itertools import takewhile
import os
import subprocess
from pathlib import Path

from feedback_actions import needs_book_check, published_head
from merge_translation import owner_approved, owner_review, verified_status
from reader_feedback import AUTOMATION_LOGINS, REPO, api, automation_author, iter_pages, pages, trusted_proposal
from review_capacity import HISTORY_UNAVAILABLE, hold_reason as capacity_hold_reason, infra_start_failure
from translation_intake import (assess_open, available_chapters, decide, open_blocker, queue,
                                translation_blocker, translation_files, trusted_translation)

BASE = 'curriculum-v1.2'
ROOT = f'repos/{REPO}'
TRANSLATE = 'korean-translation.lock.yml'
FOLLOWUP = 'reader-feedback-followup.yml'
PRODUCERS = (TRANSLATE, 'maintenance-triage.lock.yml', 'reader-feedback.lock.yml', 'seminar-brief.lock.yml')
GRACE = timedelta(minutes=10)
MAX_REQUESTS = 3  # 같은 기준 커밋에서 봇이 보내는 dispatch 수 상한
MERGE = 'translation-merge.yml'
RECOVERY_TITLE = 'Recover missing textbook verification'
CLOSED_TITLE = 'Recover PR #{} follow-up'
CLOSED_WINDOW = timedelta(days=7)


class TranslationHistoryUnavailable(Exception):
    """The capacity gate could not verify the translation run history."""


def bot_dispatch(run):
    """Recognize workflow dispatches by github-actions[bot] as receipts."""
    return run.get('event') == 'workflow_dispatch' and (run.get('actor') or {}).get('login') == 'github-actions[bot]'


@contextmanager
def isolate(label, errors):
    try:
        yield
    except TranslationHistoryUnavailable:
        errors.append(label)
        report(f'{label} · Automatic translation held. {HISTORY_UNAVAILABLE}')
    except (subprocess.SubprocessError, ValueError, KeyError, TypeError) as error:
        errors.append(label)
        report(f'{label} · {type(error).__name__}; check API access and retry.')



def merge_wakeup(env=os.environ):
    """Whether this run may request translation merging, directly or through verification recovery.

    Only the hourly schedule and a manual run qualify. Every other wake-up can
    start from a public event: an issue comment or Discussion, PR activity from
    a fork, or a same-repository run that such an event started (triage,
    reader feedback, their follow-ups). A run's own repository does not show
    where its chain began, so those wake-ups never lead to the App-token merge
    job. translation-merge.yml keeps its own direct triggers.
    """
    return env.get('GITHUB_EVENT_NAME') in ('schedule', 'workflow_dispatch')


def timestamp(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def history(workflow, since=None):
    # Keep receipts even when other branches or PR activity fill the first page.
    recent: list[dict] = []
    page = 1
    per_page = 100 if since else 10
    while True:
        runs = api(f'{ROOT}/actions/workflows/{workflow}/runs?per_page={per_page}&page={page}')['workflow_runs']
        recent.extend(run for run in runs if run['head_branch'] == BASE
                      and (run.get('head_repository') or {}).get('full_name') == REPO)
        if len(runs) < per_page or (since and runs[-1]['created_at'] < since) or (not since and recent):
            return recent
        page += 1


def needs_pages(head, runs, now):
    sha = head['sha']
    if now - timestamp(head['commit']['committer']['date']) < GRACE:
        return False
    current = [r for r in runs if r['head_sha'] == sha]
    if any(r['status'] != 'completed' for r in current):
        return False
    receipts = [r for r in current if bot_dispatch(r)]
    if sum(r['conclusion'] != 'success' for r in receipts) >= MAX_REQUESTS:
        return False
    if any(r['conclusion'] == 'success' and now - timestamp(r['updated_at']) < GRACE for r in receipts):
        return False
    deployed = published_head()
    if not deployed or deployed == sha:
        return False
    files = api(f'{ROOT}/compare/{deployed}...{sha}')['files']
    return len(files) >= 300 or any(path.startswith(('verso/', 'feedback/reviews/')) or
                                    path == '.github/workflows/pages.yml' for file in files
                                    for path in (file['filename'], file.get('previous_filename', '')))


def input_fingerprint(sha):
    # Recursive ls-tree records include each path and immutable blob ID. This
    # also handles renames and compares complete trees beyond the API diff cap.
    tree = subprocess.check_output(['git', 'ls-tree', '-r', sha, '--', 'verso/PLBook', 'verso/term-evidence.json'],
                                   text=True).splitlines()
    return [row for row in tree if translation_path(row.split('\t', 1)[1])]


def translation_path(path):
    return (path in ('verso/PLBook/Glossary.lean', 'verso/term-evidence.json')
            or path.startswith('verso/PLBook/Translations/')
            or (path.startswith('verso/PLBook/Ch') and path.endswith('.lean') and path.count('/') == 2))


def replacement_request(candidates, head_sha, runs):
    """Bound recovery for this base tip and the current set of still-open drafts."""
    if not candidates or any(r.get('status', 'completed') != 'completed' for r in runs):
        return False
    since = max(pr['created_at'] for pr in candidates)
    return sum(bot_dispatch(r) and r['head_sha'] == head_sha and r['created_at'] >= since
               for r in runs) < MAX_REQUESTS


def needs_translation(head, opened, runs):
    pending = queue()
    if not pending:
        return False
    assessment = assess_open(opened, translation_files)
    blocked, candidates = assessment
    if blocked:
        return False
    if candidates:
        _, replacements, _ = decide(pending, open_blocker(), assessment, available_chapters(pending))
        if not replacement_request(replacements, head['sha'], runs):
            return False
        # This is a first attempt of a new bot dispatch, so it has no run ID or retry actor.
        dispatch_env = {
            'HAS_KEY': os.environ.get('HAS_KEY', ''),
            'TEXTBOOK_AI_MODE': os.environ.get('TEXTBOOK_AI_MODE', ''),
            'GITHUB_EVENT_NAME': 'workflow_dispatch',
            'GITHUB_ACTOR': 'github-actions[bot]',
            'GITHUB_SHA': head['sha'],
            'GITHUB_RUN_ATTEMPT': '1',
        }
        reason = capacity_hold_reason('korean-translation', dispatch_env, datetime.now(timezone.utc))
        if reason == HISTORY_UNAVAILABLE:
            raise TranslationHistoryUnavailable
        return reason is None
    # Wait for a push run when history is missing or translation inputs changed.
    within_grace = datetime.now(timezone.utc) - timestamp(head['commit']['committer']['date']) < GRACE
    if not runs:
        return not within_grace
    cancelled = takewhile(lambda r: r.get('conclusion') == 'cancelled', runs)
    if sum(r['head_sha'] == head['sha'] and bot_dispatch(r) for r in cancelled) >= MAX_REQUESTS:
        return False
    # A cancellation before admission is not evidence that intake ran.
    latest = next((r for r in runs if r.get('conclusion') != 'cancelled'), None)
    if latest is None:
        return True
    if latest['head_sha'] != head['sha'] and input_fingerprint(latest['head_sha']) != input_fingerprint(head['sha']):
        return not within_grace
    since = latest['created_at']
    issues = iter_pages(f'{ROOT}/issues?state=closed&sort=updated&direction=desc&since={since}')
    if any(translation_blocker(issue) and issue['closed_at'] > since for issue in issues):
        return True
    for pr in iter_pages(f'{ROOT}/pulls?state=closed&base={BASE}&sort=updated&direction=desc'):
        if pr['updated_at'] < since:
            break
        if pr['closed_at'] > since and (trusted_translation(pr) or translation_files(pr)):
            return True
    return False


def needs_followup(opened, runs, now, base_sha, errors=None):
    if any(r['status'] != 'completed' for r in runs):
        return False
    errors = [] if errors is None else errors
    receipts = [r for r in runs if bot_dispatch(r) and r['display_title'] == RECOVERY_TITLE]
    # Recovery runs target the current base tip and verify a batch of PR heads.
    if sum(r['conclusion'] != 'success' and r['head_sha'] == base_sha for r in receipts) >= MAX_REQUESTS:
        return False
    for pr in opened:
        with isolate(f'Followup PR #{pr.get("number", "?")}', errors):
            if (not automation_author(pr) or (pr['head'].get('repo') or {}).get('full_name') != REPO
                    or not (trusted_translation(pr) or trusted_proposal(pr))
                    or now - timestamp(pr['updated_at']) < GRACE):
                continue
            statuses = api(f'{ROOT}/commits/{pr["head"]["sha"]}/status')['statuses']
            existing = next((s for s in statuses if s['context'] == 'Textbook verification'), None)
            if existing:
                if needs_book_check(existing):
                    return True
            elif not any(r['conclusion'] == 'success' and r['created_at'] >= pr['updated_at'] for r in receipts):
                return True
    return False


def closed_followups(now, runs):
    """Closed trusted proposals whose PR activity follow-up may have been missed.

    Each one gets a single successful recovery run after it closed. Notices and
    the queue resume are idempotent, so a recovery after a delivered signal only
    repeats the same decision.
    """
    for pr in pages(f'{ROOT}/pulls?state=closed&base={BASE}&sort=updated&direction=desc'):
        closed = pr.get('closed_at')
        if (not closed or not trusted_proposal(pr) or pr['base']['ref'] != BASE
                or not GRACE <= now - timestamp(closed) <= CLOSED_WINDOW):
            continue
        title = CLOSED_TITLE.format(pr['number'])
        receipts = [r for r in runs if bot_dispatch(r) and r.get('display_title') == title
                    and r['created_at'] >= closed]
        if (any(r['status'] != 'completed' or r['conclusion'] == 'success' for r in receipts)
                or len(receipts) >= MAX_REQUESTS):
            continue
        yield pr


def pr_head(pr):
    """The concurrency key that the PR activity follow-up of this PR uses."""
    repo = (pr['head'].get('repo') or {}).get('full_name')
    return f'{repo}:{pr["head"]["ref"]}' if repo else f'#{pr["number"]}'


def needs_merge(pr, head, runs, now):
    # Reuse the owner decision. The dispatched merger independently checks
    # chapter scope, live fingerprints, current verification and both revisions.
    sha = pr['head']['sha']
    statuses = pages(f'{ROOT}/commits/{sha}/statuses')
    status = verified_status(statuses)
    if not status:
        return False
    reviews = pages(f'{ROOT}/pulls/{pr["number"]}/reviews')
    if not owner_approved(reviews, sha):
        return False
    approvals = (r['submitted_at'] for r in reviews if r['state'] == 'APPROVED'
                 and r['commit_id'] == sha and owner_review(r))
    since = max(status['created_at'], max(approvals))
    receipts = [r for r in runs if bot_dispatch(r) and r['head_sha'] == head and r['created_at'] >= since]
    return (len(receipts) < MAX_REQUESTS and not any(r['status'] != 'completed' for r in runs)
            and not any(now - timestamp(r['created_at']) < GRACE for r in receipts))


def plan(errors=None):
    errors = [] if errors is None else errors
    head = api(f'{ROOT}/commits/{BASE}')
    now = datetime.now(timezone.utc)
    since = head['commit']['committer']['date']
    with isolate('Pages', errors):
        if needs_pages(head, history('pages.yml', since), now):
            yield 'pages.yml', {}
    opened = None
    with isolate('Open PRs', errors):
        opened = pages(f'{ROOT}/pulls?state=open&base={BASE}')
    translations = None
    request_translation = False
    with isolate('Translation queue', errors):
        translations = history(TRANSLATE, since)
        if opened is not None:
            request_translation = needs_translation(head, opened, translations)
            if request_translation:
                yield TRANSLATE, {}
    bots = []
    candidates = []
    start = since
    for pr in opened or []:
        with isolate(f'Open PR #{pr.get("number", "?")}', errors):
            if not automation_author(pr):
                continue
            start = min(start, pr['updated_at'])
            bots.append(pr)
            if not pr.get('draft', True) and trusted_translation(pr):
                candidates.append(pr)
    with isolate('Closed PR follow-up', errors):
        since_closed = (now - CLOSED_WINDOW).strftime('%Y-%m-%dT%H:%M:%SZ')
        for pr in list(closed_followups(now, history(FOLLOWUP, since_closed))):
            yield FOLLOWUP, {'pull_request': str(pr['number']), 'retry_failed': 'false', 'pr_head': pr_head(pr)}
    if bots and merge_wakeup():
        with isolate('Verification history', errors):
            if needs_followup(bots, history(FOLLOWUP, start), now, head['sha'], errors):
                yield FOLLOWUP, {'retry_failed': 'false'}
        if candidates:
            with isolate('Merge history', errors):
                runs = history(MERGE, start)
                for pr in candidates:
                    with isolate(f'Merge PR #{pr.get("number", "?")}', errors):
                        if needs_merge(pr, head['sha'], runs, now):
                            yield MERGE, {}
                            break
    if (os.environ.get('TEXTBOOK_AI_MODE') or 'auto') != 'auto':
        return
    for workflow in PRODUCERS:
        if workflow == TRANSLATE and request_translation:
            continue
        with isolate(workflow, errors):
            recent = translations if workflow == TRANSLATE else history(workflow)
            if not recent:
                continue
            run = recent[0]
            event = run.get('event')
            automated = event in ('push', 'schedule', 'issues', 'issue_comment', 'workflow_run') or (
                event == 'workflow_dispatch' and (run.get('actor') or {}).get('login') in AUTOMATION_LOGINS)
            if (automated and run['head_sha'] == head['sha'] and run['status'] == 'completed'
                    and run['conclusion'] == 'failure' and run['run_attempt'] == 1
                    and now - timestamp(run['created_at']) <= timedelta(hours=6)
                    and infra_start_failure(run['id'])):
                yield 'rerun', int(run['id'])


def execute(action, value):
    if action == 'rerun':
        api(f'{ROOT}/actions/runs/{value}/rerun', {})
    else:
        api(f'{ROOT}/actions/workflows/{action}/dispatches', {'ref': BASE, 'inputs': value})


def main():
    dry = os.environ.get('RECONCILE_DRY_RUN', '').lower() == 'true'
    errors: list[str] = []
    actions = list(plan(errors))
    if not actions and not errors:
        report('Dry run · No action.' if dry else 'No action.')
    for action, value in actions:
        with isolate(action, errors):
            if not dry:
                execute(action, value)
            report(f'{"Dry run" if dry else "Requested"} · {action} {value}')
    if errors:
        raise RuntimeError('Incomplete reconciliation: ' + ', '.join(errors))


def report(message):
    print(message, flush=True)
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as out:
            print(message, file=out)


if __name__ == '__main__':
    main()
