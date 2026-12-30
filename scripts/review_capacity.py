"""Choose automated or manual review before starting a metered agent."""
import json
import os
import re
import subprocess
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

from reader_feedback import (
    LOOKUP_ERRORS,
    REPO,
    api,
    collect,
    event_qualifies,
    reader_post,
    snapshot,
)

GUIDE = f'https://github.com/{REPO}/blob/main/docs/review-recovery.ko.md'
FAILURE_HOLD_WINDOW = timedelta(hours=24)
DAILY_AUTOMATIC_RUN_LIMITS = {
    'korean-translation': 6,
    'reader-feedback': 6,
    'maintenance-triage': 12,
}
DAILY_HISTORY_REQUEST_LIMIT = 32
DAILY_HISTORY_LOOKBACK = timedelta(days=1)
CLAUDE_EXECUTION_STEP = 'Execute Claude Code CLI'
HISTORY_UNAVAILABLE = ('Actions run history is unavailable. '
                       'Check GitHub status, API rate limits and actions:read access.')
ANTHROPIC_MODELS_URL = 'https://api.anthropic.com/v1/models?limit=1'
ANTHROPIC_KEY_REJECTED = (
    'Anthropic API key rejected (HTTP 401/403). Rotate ANTHROPIC_API_KEY in repository secrets.'
)
REVIEWS_DIR = Path(__file__).resolve().parents[1] / 'feedback/reviews'
RUN_ISSUE_RE = re.compile(r'(?:^|\s)#([1-9][0-9]*)\b')
AGENT_CHECKS = """query($ids: [ID!]!) {
  nodes(ids: $ids) {
    ... on CheckSuite {
      id
      status
      checkRuns(first: 1, filterBy: {checkName: "agent"}) {
        nodes { conclusion }
      }
    }
  }
}"""


def actions_timestamp(value: str) -> datetime:
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def validate_anthropic_api_key(raw_key: str) -> str | None:
    """Preflight ANTHROPIC_API_KEY without ever printing or echoing secret characters."""
    if not raw_key or not raw_key.strip():
        return 'Anthropic API key is empty or whitespace-only. Rotate ANTHROPIC_API_KEY in repository secrets.'
    if (not raw_key.isascii()
            or any(ch.isspace() or ord(ch) < 32 or ord(ch) == 127 for ch in raw_key)):
        return ('Anthropic API key contains whitespace or non-ASCII characters. '
                'Rotate ANTHROPIC_API_KEY in repository secrets.')
    if raw_key.startswith('sk-ant-oat'):
        return ('ANTHROPIC_API_KEY contains a Claude OAuth token (sk-ant-oat...) instead of '
                'an API key (sk-ant-api...). Rotate ANTHROPIC_API_KEY in repository secrets.')
    req = urllib.request.Request(
        ANTHROPIC_MODELS_URL,
        headers={
            'x-api-key': raw_key,
            'anthropic-version': '2023-06-01',
            'Accept': 'application/json',
            'User-Agent': 'pl-textbook-capacity-preflight/1.0',
        },
        method='GET',
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            status = int(getattr(resp, 'status', 200))
            if status in (401, 403):
                return ANTHROPIC_KEY_REJECTED
            if 200 <= status < 300:
                return None
            return f'Anthropic API preflight returned unexpected HTTP {status}.'
    except urllib.error.HTTPError as exc:
        code = int(exc.code)
        try:
            exc.close()
        except Exception:
            pass
        if code in (401, 403):
            return ANTHROPIC_KEY_REJECTED
        if code == 400:
            return ('Anthropic API preflight rejected request (HTTP 400). '
                    'Check Anthropic Console billing and API key status.')
        return f'Anthropic API preflight unavailable (HTTP {code}). Automatic review will retry on the next run.'
    except (urllib.error.URLError, TimeoutError, OSError):
        return ('Anthropic API preflight unavailable (network timeout or connection error). '
                'Automatic review will retry on the next run.')


def infra_start_failure(run_id, *, read=None):
    read = api if read is None else read
    jobs = read(f'repos/{REPO}/actions/runs/{int(run_id)}/jobs?per_page=100')['jobs']
    failures = [(j['name'], s['name']) for j in jobs if j['conclusion'] == 'failure'
                for s in j.get('steps', []) if s['conclusion'] == 'failure']
    startup = {('agent', 'Download container images'), ('agent', 'Set up job')}
    return (any(failure in startup for failure in failures)
            and all(f in startup or f == ('conclusion', 'Handle agent failure') for f in failures)
            and all(j['name'] in ('agent', 'conclusion') for j in jobs if j['conclusion'] == 'failure'))


def recent_failure_hold(workflow: str, head_sha: str, now: datetime, *, read=None) -> tuple[dict, datetime] | None:
    """Return the failed run and hold expiry for this revision, or None."""
    read = api if read is None else read
    # A skipped/noop success must not mask a failed model run.
    since = now - FAILURE_HOLD_WINDOW
    page = 1
    while True:
        runs = read(f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=50&page={page}')['workflow_runs']
        for run in runs:
            created = actions_timestamp(run['created_at'])
            if created < since:
                return None
            if (run['conclusion'] == 'failure' and run['head_sha'] == head_sha
                    and not infra_start_failure(run['id'], read=read)):
                return run, created + FAILURE_HOLD_WINDOW
        if len(runs) < 50:
            return None
        page += 1


def _read_issue_pages(path: str, read) -> list[dict]:
    sep = '&' if '?' in path else '?'
    items: list[dict] = []
    page = 1
    while True:
        batch = read(f'{path}{sep}per_page=100&page={page}')
        if not isinstance(batch, list):
            raise ValueError('Expected GitHub API list response')
        items.extend(batch)
        if len(batch) < 100:
            return items
        page += 1


def _failed_run_issue_number(failed_run: dict) -> int | None:
    explicit = failed_run.get('issue_number')
    if isinstance(explicit, int) and explicit > 0:
        return explicit
    match = RUN_ISSUE_RE.search(failed_run.get('display_title') or '')
    return int(match[1]) if match else None


def reader_feedback_unblocks_hold(failed_run: dict, env, read) -> bool:
    """Allow new or updated reader feedback to proceed without retrying an identical failed snapshot."""
    event_name = env.get('GITHUB_EVENT_NAME')
    if event_name not in ('issues', 'issue_comment', 'schedule'):
        return False
    failed_at = actions_timestamp(failed_run['created_at'])
    event_path = env.get('GITHUB_EVENT_PATH')
    if event_name in ('issues', 'issue_comment') and event_path:
        path = Path(event_path)
        if path.is_file():
            event = json.loads(path.read_text(encoding='utf-8'))
            if not event_qualifies(event_name, event):
                return False
            issue = event.get('issue') or {}
            current_number = issue.get('number')
            prior_number = _failed_run_issue_number(failed_run)
            if (isinstance(current_number, int) and prior_number is not None
                    and current_number != prior_number):
                return True
            if event_name == 'issue_comment':
                comment = event.get('comment') or {}
                activity_raw = comment.get('updated_at') or comment.get('created_at')
            elif event.get('action') == 'opened':
                activity_raw = issue.get('created_at')
            else:
                activity_raw = issue.get('updated_at') or issue.get('created_at')
            if activity_raw and actions_timestamp(activity_raw) > failed_at:
                return True

    reviewed = (
        {p.stem for p in REVIEWS_DIR.glob('*.json') if re.fullmatch(r'[0-9a-f]{64}', p.stem)}
        if REVIEWS_DIR.is_dir() else set()
    )
    since_iso = failed_at.astimezone(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    open_issues = _read_issue_pages(
        f'repos/{REPO}/issues?state=open&labels=textbook%20feedback&since={since_iso}',
        read,
    )
    for issue in open_issues:
        if 'pull_request' in issue or issue.get('state', 'open') != 'open':
            continue
        created_raw = issue.get('created_at')
        created_after = bool(created_raw) and actions_timestamp(created_raw) > failed_at
        comment_count = int(issue.get('comments') or 0)
        if not created_after and comment_count == 0:
            continue
        comments = (
            _read_issue_pages(f'repos/{REPO}/issues/{int(issue["number"])}/comments', read)
            if comment_count > 0 else []
        )
        newer_comment = any(
            reader_post(c, 'issue', issue['number'])
            and bool(c.get('updated_at') or c.get('created_at'))
            and actions_timestamp(c.get('updated_at') or c['created_at']) > failed_at
            for c in comments
        )
        if (created_after or newer_comment) and snapshot('issue', issue, comments)['key'] not in reviewed:
            return True
    return False


def human_dispatch(event: str | None, actor: str) -> bool:
    return event == 'workflow_dispatch' and human_actor(actor)


def human_actor(actor: str) -> bool:
    return bool(actor) and not actor.endswith('[bot]')


def automatic_agent_attempts(run, midnight, read):
    """Yield attempts that reached Claude today, including failed model steps."""
    run_path = f'repos/{REPO}/actions/runs/{int(run["id"])}'
    last_attempt = int(run['run_attempt'])
    # Whole-workflow concurrency keeps an in-progress attempt from racing this gate.
    # Earlier attempts of a re-run may still contain today's model step.
    completed_attempts = last_attempt if run['status'] == 'completed' else last_attempt - 1
    for attempt in range(1, completed_attempts + 1):
        attempt_path = f'{run_path}/attempts/{attempt}'
        if attempt == 1:
            if human_dispatch(run['event'], run['actor']['login']):
                continue
        else:
            record = read(attempt_path)
            actor = record['triggering_actor']['login']
            if human_actor(actor):
                continue
        jobs = read(f'{attempt_path}/jobs?per_page=100')['jobs']
        if any(step['name'] == CLAUDE_EXECUTION_STEP
               and step['conclusion'] != 'skipped'
               and step['started_at']
               and actions_timestamp(step['started_at']) >= midnight
               for job in jobs if job['name'] == 'agent' for step in job['steps']):
            yield attempt


def runs_with_possible_agent(runs, read):
    # A completed single-attempt suite can rule out pending-run cancellations
    # and skipped agents in one request. Re-runs still need per-attempt jobs.
    suites = {run['check_suite_node_id'] for run in runs
              if run['run_attempt'] == 1 and run['status'] == 'completed'
              and run.get('check_suite_node_id')}
    without_agent = set()
    if suites:
        result = read('graphql', {'query': AGENT_CHECKS, 'variables': {'ids': sorted(suites)}})
        if not isinstance(result, dict) or result.get('errors'):
            raise ValueError('Cannot read Actions check suites')
        for suite in result['data']['nodes']:
            if suite and suite['status'] == 'COMPLETED':
                checks = suite['checkRuns']['nodes']
                if not checks or checks[0]['conclusion'] == 'SKIPPED':
                    without_agent.add(suite['id'])
    for run in runs:
        if run.get('check_suite_node_id') not in without_agent:
            yield run


def bounded_daily_history():
    remaining = DAILY_HISTORY_REQUEST_LIMIT

    def read(path, payload=None):
        nonlocal remaining
        if remaining == 0:
            raise ValueError('Daily history request limit reached')
        remaining -= 1
        return api(path) if payload is None else api(path, payload)

    return read


def daily_limit_reached(workflow, midnight, limit, read):
    # Include yesterday's queued runs and the reconciler's cross-midnight
    # retries (it only requests retries of runs created within six hours).
    oldest = midnight - DAILY_HISTORY_LOOKBACK
    count = 0
    page = 1
    seen_runs = set()
    while True:
        # The unfiltered list avoids the search index delay for recent runs.
        path = f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=100&page={page}'
        runs = read(path)['workflow_runs']
        candidates = []
        reached_oldest = False
        for run in runs:
            if actions_timestamp(run['created_at']) < oldest:
                reached_oldest = True
                break
            if actions_timestamp(run['updated_at']) < midnight:
                continue
            # New queued runs may shift an already-read run onto the next page.
            if run['id'] in seen_runs:
                continue
            seen_runs.add(run['id'])
            candidates.append(run)
        for run in runs_with_possible_agent(candidates, read):
            for _ in automatic_agent_attempts(run, midnight, read):
                count += 1
                if count >= limit:
                    return True
        if reached_oldest or len(runs) < 100:
            return False
        page += 1


def hold_reason(workflow, env, now):
    mode = env.get('TEXTBOOK_AI_MODE', '') or 'auto'
    if mode != 'auto':
        return f'TEXTBOOK_AI_MODE={mode}. Use the manual review queue.'
    raw_key = env.get('ANTHROPIC_PREFLIGHT_KEY')
    if not raw_key:
        raw_key = env.get('ANTHROPIC_API_KEY')
    if env.get('HAS_KEY') != 'true' and not raw_key:
        return 'No Claude API credential is configured.'
    if raw_key:
        key_reason = validate_anthropic_api_key(raw_key)
        if key_reason is not None:
            return key_reason
    if workflow == 'pr-revision':
        return None  # Each admitted request is an explicit owner retry, not a timer.
    limit = DAILY_AUTOMATIC_RUN_LIMITS.get(workflow)
    automatic_retry = limit and int(env.get('GITHUB_RUN_ATTEMPT', '1')) > 1
    if automatic_retry:
        actor = env.get('GITHUB_TRIGGERING_ACTOR', '')
        if human_actor(actor):
            return None
    elif human_dispatch(env.get('GITHUB_EVENT_NAME'), env.get('GITHUB_ACTOR', '')):
        return None
    read = bounded_daily_history() if limit else api
    try:
        failure = recent_failure_hold(workflow, env['GITHUB_SHA'], now, read=read)
        if failure is not None:
            run, _ = failure
            if not (workflow == 'reader-feedback'
                    and reader_feedback_unblocks_hold(run, env, read)):
                return f'This workflow failed on this revision during the past 24 hours ({run["html_url"]}).'
        if limit:
            midnight = now.astimezone(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
            if automatic_retry:
                original = read(f'repos/{REPO}/actions/runs/{int(env["GITHUB_RUN_ID"])}')
                if actions_timestamp(original['created_at']) < midnight - DAILY_HISTORY_LOOKBACK:
                    return 'The original run is outside the automatic history window. Use a manual dispatch.'
            if daily_limit_reached(workflow, midnight, limit, read):
                return f'UTC daily automatic run limit ({limit}) reached. Automatic review can resume after 00:00 UTC.'
    except subprocess.CalledProcessError:
        return HISTORY_UNAVAILABLE
    except (KeyError, TypeError, ValueError, OSError):
        if limit is None:
            raise
        return HISTORY_UNAVAILABLE
    return None


def manual_queue(workflow):
    repo = 'https://github.com/' + REPO
    if workflow == 'reader-feedback':
        try:
            items = collect()
        except LOOKUP_ERRORS:
            return f'Queue lookup unavailable. [Open corrections on GitHub]({repo}/issues?q=is%3Aopen+label%3A%22textbook+feedback%22).'
        links = [f'- [{item["kind"]} #{item["number"]}]({item["url"]}) · revision `{item["key"][:12]}`' for item in items]
        return (f'Pending feedback ({len(items)})'
                ' · Human classification and reply drafting are available while a proposal is open.'
                + ('\n\n' + '\n'.join(links) if links else ''))
    if workflow == 'korean-translation':
        return f'[Translation queue and offline commands]({repo}/blob/main/docs/korean-translation.ko.md)'
    if workflow == 'maintenance-triage':
        return f'[Maintainer dashboard]({repo}/issues/27) · [Open proposals]({repo}/pulls)'
    if workflow == 'seminar-brief':
        return f'[Approved reader notes]({repo}/issues?q=is%3Aopen+label%3A%22reader+note%3A+public%22) · [Seminar briefs]({repo}/issues?q=label%3A%22seminar+agenda%22)'
    return f'[Open corrections]({repo}/issues?q=is%3Aopen+label%3A%22textbook+feedback%22)'


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workflow', choices=['reader-feedback', 'reader-correction', 'maintenance-triage', 'seminar-brief', 'korean-translation', 'pr-revision'])
    workflow = parser.parse_args().workflow
    reason = hold_reason(workflow, os.environ, datetime.now(timezone.utc))
    with Path(os.environ['GITHUB_OUTPUT']).open('a') as out:
        print('ready=' + str(reason is None).lower(), file=out)
    if reason:
        if workflow in DAILY_AUTOMATIC_RUN_LIMITS:
            print(reason)
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as summary:
            print(f'**Manual review available** · {reason}\n\n{manual_queue(workflow)}\n\n'
                  f'[Open the queue and recovery options]({GUIDE}). Feedback remains on GitHub.', file=summary)


if __name__ == '__main__':
    main()
