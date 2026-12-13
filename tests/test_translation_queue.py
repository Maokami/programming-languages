from contextlib import ExitStack, redirect_stdout
from datetime import datetime, timedelta, timezone
from io import StringIO
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import automation_reconcile as reconcile
import maintenance_status as status
from reader_feedback import AUTOMATION_LOGINS
import review_capacity as capacity
import translation_intake as intake

BOT = {'login': 'github-actions[bot]'}
APP_LOGIN, = AUTOMATION_LOGINS - {BOT['login']}
APP = {'login': APP_LOGIN}
HUMAN = {'login': 'Maokami'}


class QueueTests(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        directory = Path(stack.enter_context(TemporaryDirectory()))
        self.output = directory / 'output'
        self.summary = directory / 'summary'
        self.output.touch()
        stack.enter_context(patch.dict(os.environ, HAS_KEY='true', TEXTBOOK_AI_MODE='auto', GITHUB_OUTPUT=str(self.output),
                                      GITHUB_STEP_SUMMARY=str(self.summary), GITHUB_RUN_ID='1234'))
        stack.enter_context(redirect_stdout(StringIO()))
        self.pr = {'number': 75, 'draft': True, 'user': BOT, 'html_url': 'pr/75',
                   'head': {'sha': '10c8387', 'repo': {'full_name': intake.REPO}},
                   'base': {'ref': 'main'}, 'title': '[Korean translation] chapter 2',
                   'merged_at': None, 'body': '', 'state': 'open', 'created_at': '2026-12-03T01:00:00Z'}
        self.key = intake.digest(':'.join(intake.stamps(intake.chapter_paths(1)[0].read_text())))
        self.open = [self.pr]
        self.issues = []
        self.closed = []
        self.history = []
        self.data = {'pulls/75/files': [{'filename': 'verso/PLBook/Translations/Ch02.lean'}],
                     'pulls/75/commits': [{'author': BOT, 'committer': {'login': 'web-flow'}}],
                     'pulls/75/reviews': [], 'pulls/75/comments': [], 'issues/75/comments': [],
                     'issues/75/events': [{'actor': HUMAN, 'event': 'mentioned'}]}
        self.writes = []
        self.fail_close = False
        self.queue = stack.enter_context(patch.object(intake, 'queue', return_value=[1, 2, 3]))
        stack.enter_context(patch.object(capacity, 'api', return_value={'workflow_runs': []}))
        self.fp = stack.enter_context(patch.object(intake, 'fingerprint', return_value='stale'))
        stack.enter_context(patch.object(intake, 'pages', side_effect=self.pages))
        stack.enter_context(patch.object(reconcile, 'translation_files', side_effect=intake.translation_files))
        stack.enter_context(patch.object(intake, 'api', side_effect=self.post))
        stack.enter_context(patch.object(intake.subprocess, 'run', side_effect=self.close))

    def pages(self, path):
        route = path.split(f'repos/{intake.REPO}/')[1]
        if route == 'issues?state=open':
            return self.issues
        if route.startswith('pulls?state=open'):
            return self.open
        if route.startswith('issues/comments?since='):
            return self.history
        value = self.data[route]
        if isinstance(value, Exception):
            raise value
        return value

    def post(self, path, payload=None, *, timeout=None):
        if payload is None:
            if path.startswith(f'repos/{intake.REPO}/pulls?state=closed'):
                return self.closed
            route = path.removeprefix(f'repos/{intake.REPO}/').split('?per_page=100')[0]
            if route in self.data:
                return self.data[route]
            self.assertEqual(path, f'repos/{intake.REPO}/pulls/75')
            return self.pr
        self.assertEqual(path, f'repos/{intake.REPO}/issues/75/comments')
        self.data['issues/75/comments'].append(dict(payload, user=BOT))
        self.writes.append('comment')

    def close(self, cmd, **kwargs):
        self.assertIn('PATCH', cmd)
        self.assertIn(f'repos/{intake.REPO}/pulls/75', cmd)
        self.assertIn('state=closed', cmd)
        if self.fail_close:
            raise subprocess.CalledProcessError(1, cmd)
        pr = self.open.pop()
        self.closed.append(dict(pr, state='closed', closed_at='2026-12-03T04:33:09Z'))
        self.data['issues/75/events'].append({'actor': dict(BOT, type='Bot'), 'event': 'closed',
                                            'created_at': self.closed[-1]['closed_at']})
        self.writes.append('close')

    def test_pr75_stale_bot_pr_is_superseded(self):
        self.assert_replaced()
        self.assertIn('<!-- translation-superseded: pr=75 -->', self.data['issues/75/comments'][0]['body'])

    def assert_waits(self, hold=None):
        intake.main()
        self.assertEqual(self.writes, [])
        self.assertIn(f'blocked_by=#{self.pr["number"]}\nstate={self.fp.return_value}\n', self.output.read_text())
        if hold:
            self.assertIn(f'hold={hold} ', self.summary.read_text().splitlines()[-1])

    def test_current_bot_pr_still_waits(self):
        self.fp.return_value = 'current'
        self.pr['number'] = 77
        self.data['pulls/77/files'] = self.data['pulls/75/files']
        self.assert_waits()

    def test_unknown_fingerprint_waits(self):
        self.fp.return_value = 'unknown'
        self.assert_waits()

    def app_draft(self):
        self.pr['user'] = APP
        self.data['pulls/75/commits'] = [{'author': APP}]
        self.data['issues/75/events'] = [{'actor': APP, 'event': 'labeled'}]

    def assert_replaced(self):
        intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])
        self.assertEqual(self.output.read_text(), f'chapter=01\nkey={self.key}\n')

    def test_stale_app_draft_with_app_activity_is_replaced(self):
        self.app_draft()
        self.assert_replaced()

    def test_actions_revision_on_app_draft_is_replaced(self):
        self.app_draft()
        self.data['pulls/75/commits'].append({'author': BOT})
        self.assert_replaced()

    def test_human_activity_protects_app_draft(self):
        self.app_draft()
        for route, rows, reason in [
                ('issues/75/comments', [{'user': HUMAN, 'body': 'Please keep this draft.'}], 'human-comment'),
                ('pulls/75/commits', [{'author': APP}, {'author': HUMAN}], 'human-commit')]:
            with self.subTest(reason=reason), patch.dict(self.data, {route: rows}):
                self.assert_waits(reason)

    def test_app_label_protects_actions_draft(self):
        self.data['issues/75/events'] = [{'actor': APP, 'event': 'labeled'}]
        self.assert_waits('human-event')

    def test_human_protection_cases(self):
        for route, item, hold in [
                ('pulls/75/commits', {'author': author}, 'human-commit') for author in (HUMAN, None)
        ] + [('pulls/75/reviews', {'user': HUMAN, 'state': state}, 'human-review')
             for state in ('APPROVED', 'COMMENTED')] + [
                ('issues/75/comments', {'user': HUMAN, 'body': '/revise'}, 'human-comment'),
                ('pulls/75/comments', {'user': HUMAN}, 'human-comment')
        ] + [('issues/75/events', {'actor': HUMAN, 'event': event}, 'human-event')
             for event in ('reopened', 'ready_for_review', 'labeled')]:
            with self.subTest(route=route, item=item), patch.dict(self.data, {route: [item]}):
                self.assert_waits(hold)
        for route in self.data:
            if route.endswith('/files'):
                continue
            with self.subTest(failure=route), patch.dict(self.data, {route: ValueError()}):
                self.assert_waits('lookup-error')
        with patch.dict(self.pr, user=HUMAN):
            self.assert_waits('human-author')
        with patch.dict(self.pr, draft=False):
            self.assert_waits('ready')
        with patch.dict(self.data, {'pulls/75/commits': [{'author': BOT}] * 250}):
            self.assert_waits('lookup-error')

    def test_supersede_is_idempotent(self):
        self.fail_close = True
        with self.assertRaises(subprocess.CalledProcessError):
            intake.main()
        self.assertEqual(self.output.read_text(), '')
        self.fail_close = False
        intake.main()
        intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])

    def marker(self, n, age=0, user=BOT):
        return {'user': user, 'body': f'<!-- translation-superseded: pr={n} -->',
                'issue_url': f'https://api.github.com/repos/{intake.REPO}/issues/{n}',
                'created_at': (datetime.now(timezone.utc) - timedelta(hours=age)).isoformat()}

    def test_bound_supersede_limit(self):
        self.history = [self.marker(n) for n in (70, 71, 72)]
        self.assert_waits('supersede-limit')
        self.history.pop()
        self.history.extend([self.marker(70), self.marker(75), self.marker(69, age=25), self.marker(68, user=HUMAN)])
        intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])

    def test_recent_supersedes_counts_only_automation_markers(self):
        self.history = [self.marker(n) for n in (69, 69, 70, 71, 75)]
        self.history.extend([self.marker(1, user=HUMAN), self.marker(2, age=25),
                             dict(self.marker(3), body='ordinary automation comment'),
                             dict(self.marker(4), issue_url='https://api.github.com/issues/5')])
        self.assertEqual(intake.recent_supersedes([self.pr], datetime.now(timezone.utc)), 3)

    def test_empty_queue_closes_superseded_draft_without_selecting_a_chapter(self):
        self.queue.return_value = []
        with patch.object(intake, 'chapter_state', return_value='stale'):
            intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])
        self.assertEqual(self.output.read_text(), '')
        self.assertIn('Superseded #75. All chapters are up to date.', self.summary.read_text())
        self.assertNotIn('대기열 순서로 다음 장을 선택합니다', self.data['issues/75/comments'][0]['body'])

    def test_empty_queue_closes_current_bot_draft(self):
        self.queue.return_value = []
        self.fp.return_value = 'current'
        intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])
        self.assertEqual(self.output.read_text(), '')

    def test_empty_queue_preserves_protected_drafts(self):
        self.queue.return_value = []
        self.fp.return_value = 'current'
        for change in ('ready', 'human activity'):
            with self.subTest(change=change):
                self.pr['draft'] = change != 'ready'
                self.data['pulls/75/reviews'] = [{'user': HUMAN}] if change == 'human activity' else []
                intake.main()
                self.assertEqual(self.writes, [])
                self.assertEqual(self.output.read_text(), '')

    def test_no_close_without_replacement_for_pending_queue(self):
        self.queue.return_value = [1]
        self.record_closed_decision()
        intake.main()
        self.assertEqual(self.output.read_text(), '')
        self.assertEqual(self.writes, [])

    def record_closed_decision(self):
        closed_at = '2026-12-03T04:33:09Z'
        self.closed.append(dict(self.pr, number=74, state='closed', closed_at=closed_at,
                                body=f'<!-- translation: {self.key} -->'))
        self.data['issues/74/events'] = [{'actor': dict(HUMAN, type='User'), 'event': 'closed',
                                        'created_at': closed_at}]
        self.data['pulls/74/files'] = []

    def test_r2_agrees_with_intake(self):
        with patch.object(reconcile, 'queue', return_value=[1]), patch.object(
                reconcile, 'input_fingerprint', side_effect=lambda sha: [sha]):
            for state, author, expected in [('stale', BOT, True), ('current', BOT, False), ('stale', HUMAN, False)]:
                with self.subTest(state=state, author=author), patch.dict(self.pr, user=author):
                    self.fp.return_value = state
                    self.assertEqual(reconcile.needs_translation({'sha': 'new'}, self.open, [{'head_sha': 'old'}]), expected)
            self.fp.return_value = 'stale'
            self.record_closed_decision()
            self.assertFalse(reconcile.needs_translation({'sha': 'new'}, self.open, []))

    def test_released_hold_requests_translation(self):
        run = {'head_sha': 'H', 'status': 'completed', 'created_at': '2026-12-03T02:00:00Z'}
        receipt = dict(run, event='workflow_dispatch', actor=BOT, conclusion='success')
        with patch.object(reconcile, 'queue', return_value=[1]), patch.object(reconcile, 'iter_pages', return_value=[]):
            for age, receipts, expected in [(25, 0, True), (1, 0, False), (25, 2, True), (25, 3, False)]:
                self.history = [self.marker(n, age=age) for n in (70, 71, 72)]
                runs = [receipt] * receipts + [dict(run, conclusion='success')]
                with self.subTest(age=age, receipts=receipts):
                    self.assertEqual(reconcile.needs_translation({'sha': 'H'}, self.open, runs), expected)
            self.history = []
            self.record_closed_decision()
            self.assertFalse(reconcile.needs_translation({'sha': 'H'}, self.open, []))

        with patch.object(reconcile, 'queue', return_value=[]):
            self.assertFalse(reconcile.needs_translation({'sha': 'H'}, self.open, []))

    def test_failed_run_recovers_at_first_capacity_eligible_event(self):
        start = datetime(2026, 12, 3, 2, tzinfo=timezone.utc)
        dispatch = {'event': 'workflow_dispatch', 'actor': BOT, 'head_sha': 'H', 'status': 'completed'}
        dispatch_env = {'GITHUB_SHA': 'H', 'GITHUB_ACTOR': BOT['login'], 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                        'HAS_KEY': 'true', 'TEXTBOOK_AI_MODE': 'auto'}

        for event in ('workflow_dispatch', 'push'):
            failure = dict(dispatch, event=event, id=75, html_url='run/75', conclusion='failure',
                           created_at=start.isoformat(), updated_at=start.isoformat())
            history = [failure]
            opened = [self.pr]
            requests, admitted = [], []

            def actions(path):
                if '/actions/workflows/korean-translation.lock.yml/runs?' in path:
                    return {'workflow_runs': history}
                self.assertIn('/actions/runs/75/jobs?', path)
                return {'jobs': [{'name': 'pre_activation', 'conclusion': 'failure',
                                  'steps': [{'name': 'Select a chapter', 'conclusion': 'failure'}]}]}

            with self.subTest(event=event), patch.object(capacity, 'api', side_effect=actions), patch.object(
                    reconcile, 'datetime', wraps=datetime) as clock, patch.object(reconcile, 'queue', return_value=[1]), patch.dict(
                    os.environ, GITHUB_ACTOR='maintainer', GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_SHA='dashboard'), patch.object(
                    intake, 'stamps', return_value=('english', 'terms')):
                for hour in (1, 2, 3, 23, 24, 25):
                    now = start + timedelta(hours=hour)
                    clock.now.return_value = now
                    requested = reconcile.needs_translation({'sha': 'H'}, opened, history)
                    requests.append(requested)
                    if requested:
                        hold = capacity.hold_reason('korean-translation', dispatch_env, now)
                        history.insert(0, dict(dispatch, created_at=now.isoformat(), conclusion='success'))
                        if hold is None:
                            admitted.append(hour)
                            opened.clear()
                self.assertEqual(requests, [False] * 5 + [True])
                self.assertEqual(admitted, [25])

    def test_released_hold_requests_replacement_during_base_grace(self):
        now = datetime(2026, 12, 3, 2, tzinfo=timezone.utc)
        head = {'sha': 'H', 'commit': {'committer': {'date': (now - timedelta(minutes=2)).isoformat()}}}
        self.history = [self.marker(n, age=25) for n in (70, 71, 72)]
        with patch.object(reconcile, 'datetime', wraps=datetime) as clock, patch.object(
                reconcile, 'queue', return_value=[1]):
            clock.now.return_value = now
            self.assertTrue(reconcile.needs_translation(head, self.open, []))

    def test_owner_rerun_checks_the_automatic_translation_dispatch(self):
        now = datetime(2026, 12, 3, 2, tzinfo=timezone.utc)
        for failure_hold in (True, False):
            with self.subTest(failure_hold=failure_hold), patch.dict(
                    os.environ, GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR=HUMAN['login']), patch.object(
                    reconcile, 'queue', return_value=[1]), patch.object(
                    reconcile, 'datetime', wraps=datetime) as clock, patch.object(
                    capacity, 'recent_failure_hold', return_value=(
                        {'html_url': 'run/75'}, now) if failure_hold else None) as recent, patch.object(
                    capacity, 'daily_limit_reached', return_value=True) as daily:
                clock.now.return_value = now
                self.assertFalse(reconcile.needs_translation({'sha': 'H'}, self.open, []))
                recent.assert_called_once()
                self.assertEqual(daily.call_count, int(not failure_hold))

    def test_capacity_unavailable_withholds_replacement_request(self):
        for history in (subprocess.CalledProcessError(1, 'gh api'), {}, {'workflow_runs': []}):
            with self.subTest(history=history):
                errors = []
                self.summary.write_text('')
                with (
                    patch.object(reconcile, 'queue', return_value=[1]),
                    patch.object(capacity, 'api', side_effect=[history]),
                    patch.object(capacity, 'DAILY_HISTORY_REQUEST_LIMIT', 1),
                    reconcile.isolate('Translation queue', errors),
                ):
                    reconcile.needs_translation({'sha': 'H'}, self.open, [])
                    self.fail('The history error should reach the reconciler error handler')
                self.assertEqual(errors, ['Translation queue'])
                self.assertIn(f'Automatic translation held. {capacity.HISTORY_UNAVAILABLE}', self.summary.read_text())

    def test_reconcile_uses_translation_capacity_configuration(self):
        workflow = ROOT / '.github/workflows'
        translation, dashboard = [yaml.safe_load((workflow / name).read_text())
                                  for name in ('korean-translation.lock.yml', 'maintenance-status.yml')]
        producer_env = next(step['env'] for step in translation['jobs']['pre_activation']['steps']
                            if step.get('id') == 'capacity')
        recovery_env = dashboard['jobs']['reconcile']['steps'][-1]['env']
        for key in ('HAS_KEY', 'TEXTBOOK_AI_MODE'):
            self.assertEqual(recovery_env[key], producer_env[key])
        with patch.object(reconcile, 'queue', return_value=[1]):
            for env in ({'HAS_KEY': 'false'}, {'TEXTBOOK_AI_MODE': 'manual'}):
                with self.subTest(env=env), patch.dict(os.environ, env):
                    self.assertFalse(reconcile.needs_translation({'sha': 'H'}, self.open, []))

    def test_recheck_closed_retargeted_or_untrusted_pr(self):
        for change in ({'state': 'closed'}, {'base': {'ref': 'other'}}, {'title': 'Human review requested'}):
            def read_or_post(path, payload=None, *, timeout=None):
                if path == f'repos/{intake.REPO}/pulls/75':
                    return dict(self.pr, **change)
                return self.post(path, payload)

            with self.subTest(change=change), patch.object(intake, 'api', side_effect=read_or_post):
                intake.main()
                self.assertEqual(self.writes, ['comment'])
                self.assertNotIn('chapter=', self.output.read_text())
                self.assertIn('hold=pr-changed', self.summary.read_text().splitlines()[-1])

    def test_retry_budget_uses_candidate_creation_and_base(self):
        run = {'head_sha': 'H', 'status': 'completed', 'event': 'workflow_dispatch', 'actor': BOT,
               'created_at': '2026-12-03T00:00:00Z'}
        with patch.object(reconcile, 'queue', return_value=[1]):
            old = [run, dict(run, head_sha='old', created_at='2026-12-03T02:00:00Z')] * 3
            self.assertTrue(reconcile.needs_translation({'sha': 'H'}, self.open, old))
            self.assertFalse(reconcile.needs_translation({'sha': 'H'}, self.open, [dict(run, status='queued')]))
            self.issues.append({'user': BOT, 'body': '<!-- gh-aw-workflow-id: korean-translation -->', 'html_url': 'issue/6'})
            self.assertFalse(reconcile.needs_translation({'sha': 'H'}, self.open, old))

    def test_recheck_fails_closed_on_changed_head_or_unreadable_pr(self):
        for latest, reason in [(dict(self.pr, head=dict(self.pr['head'], sha='changed')), 'pr-changed'),
                               (ValueError(), 'lookup-error')]:
            def read_or_post(path, payload=None, *, timeout=None):
                if path != f'repos/{intake.REPO}/pulls/75':
                    return self.post(path, payload)
                if isinstance(latest, Exception):
                    raise latest
                return latest

            with self.subTest(reason=reason), patch.object(intake, 'api', side_effect=read_or_post):
                intake.main()
                self.assertNotIn('close', self.writes)
                self.assertIn('hold=' + reason, self.summary.read_text().splitlines()[-1])
                self.assertNotIn('chapter=', self.output.read_text())

    def test_single_chapter_with_terminology(self):
        self.data['pulls/75/files'].extend({'filename': path} for path in intake.TERM_FILES)
        intake.main()
        self.assertEqual(self.writes, ['comment', 'close'])

    def test_other_app_and_missing_actors_hold(self):
        other = {'login': 'chatgpt-codex-connector[bot]'}
        for route, field, reason, actor in (
                ('issues/75/comments', 'user', 'human-comment', other),
                ('pulls/75/reviews', 'user', 'human-review', other),
                ('pulls/75/reviews', 'user', 'human-review', None),
                ('issues/75/events', 'actor', 'human-event', None)):
            with self.subTest(route=route, actor=actor), patch.dict(self.data, {route: [{field: actor}]}):
                self.assert_waits(reason)

    def test_late_revise_keeps_marker_and_stops_selection(self):
        def post_then_revise(path, payload=None, *, timeout=None):
            result = self.post(path, payload)
            if payload:
                self.data['issues/75/comments'].append({'user': HUMAN, 'body': '/revise wording'})
            return result

        with patch.object(intake, 'api', side_effect=post_then_revise):
            intake.main()
            self.assertNotIn('chapter=', self.output.read_text())
            self.assertIn('hold=human-comment', self.summary.read_text())
            intake.main()
        self.assertEqual(self.writes, ['comment'])

    def test_ready_at_close_recheck(self):
        def read_or_post(path, payload=None, *, timeout=None):
            if path == f'repos/{intake.REPO}/pulls/75':
                return dict(self.pr, draft=False)
            return self.post(path, payload)

        with patch.object(intake, 'api', side_effect=read_or_post):
            intake.main()
        self.assertNotIn('close', self.writes)
        self.assertNotIn('chapter=', self.output.read_text())
        self.assertIn('hold=ready', self.summary.read_text())

    def test_lock_write_permissions(self):
        lock = yaml.safe_load((ROOT / '.github/workflows/korean-translation.lock.yml').read_text())
        writers = {job for job, spec in lock['jobs'].items() if spec.get('permissions', {}).get('pull-requests') == 'write'}
        self.assertEqual(writers, {'pre_activation', 'safe_outputs', 'conclusion'})
        self.assertNotEqual(lock.get('permissions', {}).get('pull-requests'), 'write')

    def test_dashboard_marks_hold(self):
        pr = dict(self.pr, created_at='2026-12-03T00:00:00Z')
        with patch.object(status, 'pages', side_effect=lambda route: [pr] if '/pulls?' in route else []), patch.object(
                status, 'api', side_effect=self.dashboard_api), patch.object(status, 'WORKFLOWS', ()), patch.object(
                status, 'head_checks', return_value=([], [])), patch.object(status, 'unanswered_questions', return_value=[]), patch.object(
                status, 'queue', return_value=[1]), patch.object(status, 'fingerprint', return_value='stale'):
            for user, phrase in [(BOT, '다음 번역 실행에서 교체'), (HUMAN, '자동 교체 보류 (사람이 연 PR)')]:
                with self.subTest(user=user), patch.dict(pr, user=user):
                    self.assertIn(phrase, status.render(status.snapshot(), 'now'))

            self.history = [self.marker(n) for n in (70, 71, 72)]
            self.assertIn('자동 교체 보류 (24시간 교체 상한)', status.render(status.snapshot(), 'now'))
            self.history.clear()
            self.record_closed_decision()
            self.assertIn('선택할 장 없음', status.render(status.snapshot(), 'now'))
            self.closed.clear()
            with patch.object(status, 'queue', return_value=[]):
                self.assertIn('선택할 장 없음', status.render(status.snapshot(), 'now'))
            blocker = {'number': 6, 'labels': [], 'title': 'blocked', 'user': BOT,
                       'body': '<!-- gh-aw-workflow-id: korean-translation -->'}

            def with_issue(route):
                if route.endswith('issues?state=open'):
                    return [blocker]
                return [pr] if route.endswith('pulls?state=open') else []

            with patch.object(status, 'pages', side_effect=with_issue):
                self.assertIn('차단 Issue #6', status.render(status.snapshot(), 'now'))
            human_pr = dict(pr, number=76, user=HUMAN)
            self.data['pulls/76/files'] = self.data['pulls/75/files']
            unrelated = dict(pr, number=80, base={'ref': 'other'})
            with patch.object(status, 'pages', side_effect=lambda route: [human_pr, pr, unrelated] if '/pulls?' in route else []):
                display = status.render(status.snapshot(), 'now')
                line = next(line for line in display.splitlines() if line.startswith('- [PR #75]'))
                self.assertIn('자동 교체 보류 (PR #76 · 사람이 연 PR)', line)
                self.assertNotIn('교체 가능', display)
                for state, label in (('current', '원문·용어 일치'), ('unknown', '지문 확인 필요')):
                    with self.subTest(state=state), patch.object(
                            status, 'fingerprint', side_effect=[state, 'stale']):
                        display = status.render(status.snapshot(), 'now')
                        self.assertIn(f'자동 교체 보류 (PR #76 · {label})', display)

    def dashboard_api(self, path):
        if path == f'repos/{status.REPO}/commits/main':
            return {'sha': 'H'}
        self.assertIn('/pulls?state=closed', path)
        return []

    def test_dashboard_displays_hold_labels_and_unknown_code(self):
        for code, label in (
                ('ready', 'Ready 상태'), ('multiple-chapters', '여러 장'),
                ('human-commit', '사람 커밋'), ('human-review', '사람 리뷰'),
                ('human-comment', '사람 댓글'), ('human-event', '사람 이벤트(재개·라벨 등)'),
                ('lookup-error', '조회 실패'), ('pr-changed', 'PR 변경됨'),
                ('future-reason', 'future-reason')):
            with self.subTest(code=code), patch.object(status, 'pr_hold', return_value=code), patch.object(
                    status, 'pages', side_effect=self.pages), patch.object(status, 'api', return_value=[]), patch.object(
                    status, 'WORKFLOWS', ()), patch.object(status, 'head_checks', return_value=([], [])), patch.object(
                    status, 'unanswered_questions', return_value=[]), patch.object(status, 'queue', return_value=[1]), patch.object(
                    status, 'fingerprint', return_value='stale'):
                self.assertIn(f'자동 교체 보류 ({label})', status.render(status.snapshot(), 'now'))

    def test_dashboard_and_reconcile_share_failure_hold(self):
        now = datetime(2026, 12, 4, 3, tzinfo=timezone.utc)
        available = '다음 번역 실행에서 교체 가능'
        unavailable = '실행 이력 조회 실패'
        failed_job = {'name': 'pre_activation', 'conclusion': 'failure', 'steps': [
            {'name': 'Select a chapter', 'conclusion': 'failure'}]}
        infra_job = {'name': 'agent', 'conclusion': 'failure', 'steps': [
            {'name': 'Download container images', 'conclusion': 'failure'}]}
        for hours, sha, job, outage, expected, requested in (
                (1, 'H', failed_job, None, '24시간 실패 보류: 2026-12-05 11:00:00 KST 이후 재시도', False),
                (24, 'H', failed_job, None, '24시간 실패 보류: 2026-12-04 12:00:00 KST 이후 재시도', False),
                (25, 'H', failed_job, None, available, True),
                (1, 'old', failed_job, None, available, True),
                (1, 'H', infra_job, None, available, True),
                (1, 'H', failed_job, 'runs', unavailable, False),
                (1, 'H', failed_job, 'jobs', unavailable, False)):
            run = {'created_at': (now - timedelta(hours=hours)).isoformat(), 'head_sha': sha,
                   'id': 75, 'html_url': 'run/75', 'event': 'push', 'actor': HUMAN,
                   'status': 'completed', 'conclusion': 'failure', 'run_attempt': 1,
                   'updated_at': (now - timedelta(hours=hours)).isoformat()}

            def actions(path, run=run, job=job, outage=outage):
                if '/actions/workflows/korean-translation.lock.yml/runs?' in path:
                    if outage == 'runs':
                        raise subprocess.CalledProcessError(1, 'gh api')
                    return {'workflow_runs': [run]}
                self.assertTrue('/actions/runs/75/jobs?' in path
                                or '/actions/runs/75/attempts/1/jobs?' in path, path)
                if outage == 'jobs':
                    raise subprocess.CalledProcessError(1, 'gh api')
                return {'jobs': [job]}

            with self.subTest(hours=hours, sha=sha, job=job['name'], outage=outage), patch.object(
                    status, 'pages', side_effect=self.pages), patch.object(status, 'api', side_effect=self.dashboard_api), patch.object(
                    status, 'WORKFLOWS', ()), patch.object(status, 'head_checks', return_value=([], [])), patch.object(
                    status, 'unanswered_questions', return_value=[]), patch.object(status, 'queue', return_value=[1]), patch.object(
                    status, 'fingerprint', return_value='stale'), patch.object(reconcile, 'queue', return_value=[1]), patch.object(
                    status, 'datetime', wraps=datetime) as board_clock, patch.object(
                    reconcile, 'datetime', wraps=datetime) as reconcile_clock, patch.object(capacity, 'api', side_effect=actions), patch.dict(
                    os.environ, GITHUB_ACTOR='maintainer', GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_SHA='dashboard'):
                board_clock.now.return_value = reconcile_clock.now.return_value = now
                display = status.render(status.snapshot(), 'now')
                admitted = False
                errors = []
                with reconcile.isolate('Translation queue', errors):
                    admitted = reconcile.needs_translation({'sha': 'H'}, self.open, [run])
                self.assertEqual(admitted, requested)
                self.assertEqual(errors, ['Translation queue'] if outage else [])
                self.assertIn(expected, display)
                self.assertEqual(available in display, requested)

    def test_dashboard_withholds_replacement_when_base_lookup_fails(self):
        with patch.object(status, 'api', side_effect=[subprocess.CalledProcessError(1, 'gh api'), []]), patch.object(
                status, 'pages', side_effect=self.pages), patch.object(status, 'WORKFLOWS', ()), patch.object(
                status, 'head_checks', return_value=([], [])), patch.object(status, 'unanswered_questions', return_value=[]), patch.object(
                status, 'queue', return_value=[1]), patch.object(status, 'fingerprint', return_value='stale'):
            display = status.render(status.snapshot(), 'now')
            self.assertIn('기준 커밋 또는 실행 이력 조회 실패', display)
            self.assertNotIn('교체 가능', display)

    def test_errors_hold_queue(self):
        self.fp.side_effect = OSError()
        self.fp.return_value = 'unknown'
        self.assert_waits()
        self.fp.side_effect = None
        self.fp.return_value = 'stale'
        with patch.object(intake, 'recent_supersedes', side_effect=ValueError()):
            self.assert_waits('lookup-error')

    def test_unrelated_pr_does_not_block(self):
        self.data['pulls/75/files'] = []
        intake.main()
        self.assertEqual(self.output.read_text(), f'chapter=01\nkey={self.key}\n')
        self.assertEqual(self.writes, [])


class AddedDraftTests(unittest.TestCase):
    def test_added_translation_that_conflicts_with_main_is_stale(self):
        source, korean = intake.chapter_paths(6)
        files = [{'filename': korean.relative_to(intake.ROOT.parent).as_posix(),
                  'sha': 'blob', 'status': 'added'}]
        pr = {'head': {'sha': 'head', 'repo': {'full_name': intake.REPO}}, 'user': APP,
              'base': {'ref': 'main'}, 'draft': True, 'title': '[Korean translation] chapter 6'}
        for content in (b'Old translation', korean.read_bytes()):
            with self.subTest(identical=content == korean.read_bytes()), patch.object(
                    intake, 'bounded_content', return_value=content):
                self.assertTrue(source.is_file() and korean.is_file())
                self.assertEqual(intake.fingerprint(files, pr), 'stale')
                self.assertEqual(intake.fingerprint(files, dict(pr, draft=False)),
                                 'current' if content == korean.read_bytes() else 'unknown')


class DecisionLaws(unittest.TestCase):
    def test_decide_matches_reference_exhaustive(self):
        # The oracle classifies the raw inputs independently of production hold reasons.
        raw = list(product((False, True), (False, True), (1, 2), ('current', 'stale', 'unknown'),
                           ('', 'human-review', 'lookup-error')))
        receipts = [{'event': 'workflow_dispatch', 'actor': BOT, 'head_sha': 'H',
                     'created_at': '2026-12-02T13:00:00Z'}] * reconcile.MAX_REQUESTS
        for size in range(3):
            for rows in product(raw, repeat=size):
                prs = [dict(number=i, html_url=str(i), created_at='2026-12-02T12:00:00Z') for i in range(size)]
                facts = [(pr, state, intake.hold_reason(bot, draft, chapters, state, activity))
                         for pr, (bot, draft, chapters, state, activity) in zip(prs, rows)]
                protected = [pr for pr, row in zip(prs, rows) if row != (True, True, 1, 'stale', '')]
                for count in range(4):
                    opened = intake.open_decision(facts, count)
                    blocked = protected or (prs if size + count > 3 else [])
                    for pending, blocker, declined in product(([], [1, 2]), (None, 'issue'), ([], [1], [1, 2])):
                        available = [(n, str(n)) for n in pending if n not in declined]
                        selection, close, message = intake.decide(pending, blocker, opened, available)
                        expected = available[0] if available and not blocker and not blocked else None
                        self.assertEqual(selection, expected)
                        self.assertEqual(close, prs if expected else [])
                        self.assertEqual(reconcile.replacement_request(close, 'H', []), bool(expected and prs))
                        self.assertFalse(reconcile.replacement_request(close, 'H', receipts))
                        if blocked and pending and not blocker:
                            first = blocked[0]['number']
                            self.assertIn(f'blocked_by=#{first} state={rows[first][3]}', message)

    def test_close_only_supersedable(self):
        for protected in ('current', 'unknown', 'human-event', 'lookup-error'):
            facts = [({}, 'stale', ''), ({}, 'stale', protected)]
            self.assertEqual(intake.open_decision(facts, 0)[1], [])

    def test_close_implies_select(self):
        pr = {'number': 75}
        for available in ([], [(2, 'key')]):
            selected, close, _ = intake.decide([2], None, (None, [pr]), available)
            self.assertEqual(bool(close), bool(selected))

    def test_compat_with_old_select(self):
        for state in ('current', 'unknown', 'stale'):
            pr = {'number': 77, 'html_url': 'pr/77'}
            selected, close, msg = intake.decide([1], None, ((pr, state, 'human-author'), []), [(1, 'key')])
            self.assertEqual((selected, close), (None, []))
            self.assertTrue(msg.endswith(f'blocked_by=#77 state={state}'))
