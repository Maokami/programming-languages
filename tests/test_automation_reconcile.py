import os
import sys
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import automation_reconcile as reconcile
from review_capacity import infra_start_failure


class ReconcileTests(unittest.TestCase):
    def setUp(self):
        # The hourly schedule may request merge recovery; see MergeWakeupTests.
        wakeup = patch.dict(os.environ, GITHUB_EVENT_NAME='schedule')
        wakeup.start()
        self.addCleanup(wakeup.stop)

    def test_lost_pages_push(self):
        head = {'sha': '8c44c25', 'commit': {'committer': {'date': '2026-12-02T17:00:56Z'}}}
        now = datetime(2026, 12, 2, 17, 11, tzinfo=timezone.utc)
        run = {'head_sha': head['sha'], 'status': 'queued', 'event': 'push', 'head_branch': reconcile.BASE}
        with patch.object(reconcile, 'published_head', return_value='0f1b2ca'), patch.object(
                reconcile, 'api', return_value={'files': [{'filename': 'verso/PLBook/Ch01.lean'}]}) as api:
            for deployment in (None, head['sha']):
                with patch.object(reconcile, 'published_head', return_value=deployment):
                    self.assertFalse(reconcile.needs_pages(head, [], now))
            self.assertTrue(reconcile.needs_pages(head, [], now))
            self.assertFalse(reconcile.needs_pages(head, [], now.replace(minute=10)))
            self.assertFalse(reconcile.needs_pages(head, [run], now))
            api.return_value = {'files': [{'filename': 'docs/readme.md'}]}
            self.assertFalse(reconcile.needs_pages(head, [], now))

    def test_run_46928217536(self):
        jobs = [{'name': 'agent', 'conclusion': 'failure', 'steps': [
            {'name': 'Download container images', 'conclusion': 'failure'}]},
            {'name': 'conclusion', 'conclusion': 'failure', 'steps': [
                {'name': 'Handle agent failure', 'conclusion': 'failure'}]}]
        with patch('review_capacity.api', return_value={'jobs': jobs}):
            self.assertTrue(infra_start_failure(46928217536))
            jobs.append({'name': 'safe_outputs', 'conclusion': 'failure', 'steps': []})
            self.assertFalse(infra_start_failure(46928217536))
            jobs.pop()
            jobs[0]['steps'].append({'name': 'Execute agent', 'conclusion': 'failure'})
            self.assertFalse(infra_start_failure(46928217536))
            jobs[0]['steps'].pop()
            jobs[0]['steps'][0]['name'] = 'Execute agent'
            self.assertFalse(infra_start_failure(46928217536))

    def test_public_wakeup_cannot_supply_arguments(self):
        with patch.dict(os.environ, {'GITHUB_EVENT_PATH': '/unreadable', 'RECONCILE_DRY_RUN': 'false'}), patch.object(
                reconcile, 'plan', return_value=[('reader-feedback-followup.yml', {'retry_failed': 'false'})]), patch.object(reconcile, 'api') as api:
            reconcile.main()
            self.assertEqual(api.call_args.args, (f'repos/{reconcile.REPO}/actions/workflows/reader-feedback-followup.yml/dispatches',
                             {'ref': 'main', 'inputs': {'retry_failed': 'false'}}))

    def test_translation_waits_for_new_state_after_dispatch(self):
        head = {'sha': '8c44c25', 'commit': {'committer': {'date': '2026-12-02T17:00:56Z'}}}
        closed = {'number': 49, 'closed_at': '2026-12-02T17:20:44Z', 'updated_at': '2026-12-02T17:20:44Z'}
        with patch.object(reconcile, 'queue', return_value=[3]), patch.object(
                reconcile, 'translation_files', return_value=['Ch03']), patch.object(reconcile, 'iter_pages', return_value=[dict(closed, closed_at='2026-12-01T00:00:00Z'), closed, {'updated_at': '2026-12-01T00:00:00Z'}]):
            run = {'head_sha': head['sha'], 'created_at': '2026-12-02T17:01:00Z'}
            self.assertTrue(reconcile.needs_translation(head, [], [run]))
            self.assertFalse(reconcile.needs_translation(head, [closed], []))
            self.assertFalse(reconcile.needs_translation(head, [], [dict(run, created_at=closed['closed_at'])]))

    def test_translation_recovery_waits_for_push_after_base_changes(self):
        committed = datetime(2026, 12, 2, 17, tzinfo=timezone.utc)
        head = {'sha': 'new', 'commit': {'committer': {'date': committed.isoformat()}}}
        old_run = {'head_sha': 'old', 'status': 'completed', 'conclusion': 'success',
                   'created_at': (committed - timedelta(hours=1)).isoformat()}
        with patch.object(reconcile, 'datetime', wraps=datetime) as clock, patch.object(
                reconcile, 'api', return_value=head), patch.object(reconcile, 'pages', return_value=[]), patch.object(
                reconcile, 'history') as history, patch.object(reconcile, 'published_head', return_value=head['sha']), patch.object(
                reconcile, 'queue', return_value=[3]), patch.object(
                reconcile, 'input_fingerprint', side_effect=lambda sha: [sha]), patch.dict(os.environ, TEXTBOOK_AI_MODE='auto'):
            for runs in ([old_run], []):
                history.side_effect = lambda name, *args, runs=runs: runs if name == reconcile.TRANSLATE else []
                for age, expected in ((2, []), (10, [(reconcile.TRANSLATE, {})]), (11, [(reconcile.TRANSLATE, {})])):
                    with self.subTest(runs=runs, age=age):
                        clock.now.return_value = committed + timedelta(minutes=age)
                        self.assertEqual(list(reconcile.plan()), expected)

    def test_translation_recovery_responds_to_closure_without_a_translation_push(self):
        committed = datetime(2026, 12, 2, 17, tzinfo=timezone.utc)
        head = {'sha': 'new', 'commit': {'committer': {'date': committed.isoformat()}}}
        old_run = {'head_sha': 'old', 'created_at': (committed - timedelta(hours=1)).isoformat()}
        closed_at = committed.isoformat()
        bot = {'login': 'github-actions[bot]'}
        issue = {'user': bot, 'closed_at': closed_at, 'body': '<!-- gh-aw-workflow-id: korean-translation -->'}
        pr = {'user': bot, 'closed_at': closed_at, 'updated_at': closed_at, 'title': '[Korean translation] chapter 3',
              'base': {'ref': reconcile.BASE}, 'head': {'repo': {'full_name': reconcile.REPO}}}
        with patch.object(reconcile, 'datetime', wraps=datetime) as clock, patch.object(
                reconcile, 'queue', return_value=[3]), patch.object(reconcile, 'iter_pages') as pages, patch.object(
                reconcile, 'input_fingerprint') as fingerprint:
            for route, record in (('/issues?', issue), ('/pulls?', pr)):
                pages.side_effect = lambda path, route=route, record=record: [record] if route in path else []
                for changed, age, expected in ((False, 2, True), (True, 2, False), (True, 11, True)):
                    with self.subTest(route=route, changed=changed, age=age):
                        clock.now.return_value = committed + timedelta(minutes=age)
                        fingerprint.side_effect = lambda sha, changed=changed: [sha] if changed else ['same']
                        self.assertEqual(reconcile.needs_translation(head, [], [old_run]), expected)

    def test_pr70_status_and_followup_receipt(self):
        now = datetime(2026, 12, 2, 18, tzinfo=timezone.utc)
        pr = {'number': 70, 'title': '[Korean translation] chapter 2', 'user': {'login': 'github-actions[bot]'},
              'base': {'ref': reconcile.BASE, 'sha':'8c44c25'}, 'head': {'sha': '15d3bed', 'repo': {'full_name': reconcile.REPO}},
              'updated_at': '2026-12-02T17:32:44Z'}
        receipt = {'head_sha':'8c44c25', 'actor':{'login':'github-actions[bot]'}, 'status': 'completed', 'conclusion': 'success', 'event': 'workflow_dispatch', 'display_title': 'Recover missing textbook verification', 'created_at': '2026-12-02T17:45:00Z'}
        with patch.object(reconcile, 'api') as api:
            for state in (None, 'pending', 'success', 'failure'):
                api.return_value = {'statuses': [{'context': 'Textbook verification', 'state': state}] if state else []}
                self.assertEqual(reconcile.needs_followup([pr], [], now, '8c44c25'), state in (None, 'pending'))
            api.reset_mock()
            api.return_value = {'statuses': []}
            for run in (receipt, dict(receipt, status='queued')):
                self.assertFalse(reconcile.needs_followup([pr], [run], now, '8c44c25'))
            api.assert_called_once()
            api.reset_mock()
            self.assertTrue(reconcile.needs_followup([pr], [dict(receipt, conclusion='failure')], now, '8c44c25'))
            api.reset_mock()
            self.assertFalse(reconcile.needs_followup([dict(pr, user={'login': 'reader'})], [], now, '8c44c25'))
            api.assert_not_called()

    def test_deployment_receipt_and_forged_publication(self):
        import feedback_actions
        from tempfile import NamedTemporaryFile
        import json

        with patch.object(feedback_actions, 'iter_pages', return_value=[{'id': 8216858837, 'sha': '0f1b2ca'}]), patch.object(
                feedback_actions, 'api', return_value=[{'state': 'success'}]) as api:
            self.assertEqual(reconcile.published_head(), '0f1b2ca')
            api.return_value = [{'state': 'failure'}]
            self.assertIsNone(reconcile.published_head())
        with NamedTemporaryFile(mode='w') as event, patch.object(feedback_actions, 'published_head', return_value='1'*40), patch.object(
                feedback_actions, 'pages') as pulls, patch.dict(os.environ, {'GITHUB_EVENT_PATH': event.name, 'GITHUB_EVENT_NAME': 'workflow_dispatch'}):
            json.dump({'inputs': {'published_sha': '2'*40}}, event)
            event.flush()
            with self.assertRaisesRegex(ValueError, 'successful Pages deployment'):
                feedback_actions.main()
            pulls.assert_not_called()

    def test_first_attempt_only_and_newer_success_supersedes(self):
        created = datetime.now(timezone.utc).isoformat()
        run = {'id': 46928217536, 'event': 'workflow_dispatch', 'actor': {'login': 'github-actions[bot]'}, 'head_sha': 'head', 'status': 'completed', 'conclusion': 'failure', 'run_attempt': 1, 'created_at': created}
        with patch.object(reconcile, 'needs_pages', return_value=False), patch.object(reconcile, 'needs_translation', return_value=False), patch.object(
                reconcile, 'needs_followup', return_value=False), patch.object(reconcile, 'pages', return_value=[]), patch.object(
                reconcile, 'api', return_value={'sha': 'head', 'commit': {'committer': {'date': created}}}), patch.object(reconcile, 'history') as history, patch.object(reconcile, 'infra_start_failure', return_value=True):
            for records, expected in (([run], [('rerun', run['id'])]), ([dict(run, run_attempt=2)], []),
                                      ([dict(run, conclusion='success'), run], [])):
                history.side_effect = lambda workflow, *args: records if workflow == 'maintenance-triage.lock.yml' else []
                self.assertEqual(list(reconcile.plan()), expected)

    def test_public_payload_and_dry_run_through_real_planner(self):
        import json
        from tempfile import TemporaryDirectory

        head = {'sha': '8c44c25', 'commit': {'committer': {'date': '2026-12-02T17:00:56Z'}}}
        receipt = {'head_sha': head['sha'], 'head_branch': reconcile.BASE, 'head_repository': {'full_name': reconcile.REPO},
                   'event': 'workflow_dispatch', 'actor': {'login': 'github-actions[bot]'}, 'status': 'completed',
                   'conclusion': 'success', 'created_at': '2026-12-02T17:20:56Z', 'updated_at':'2026-12-02T17:58:00Z'}
        runs, writes = {}, []
        def api(path, payload=None):
            if path.endswith('/dispatches'):
                writes.append((path, payload))
                workflow = path.split('/')[-2]
                runs[workflow] = [receipt]
            elif 'actions/workflows/' in path:
                self.assertNotRegex(path, r'(head_sha|status|created)=')
                return {'workflow_runs': runs.get(path.split('/')[-2], [])}
            elif '/commits/' in path:
                return head
            elif '/compare/0f1b2ca...8c44c25' in path:
                return {'files': [{'filename': 'verso/PLBook/Ch03.lean'}]}
            else:
                self.fail(path)
        with TemporaryDirectory() as tmp, patch.object(reconcile, 'datetime', wraps=datetime) as clock, patch.object(reconcile, 'queue', return_value=[3]), patch.object(reconcile, 'pages', return_value=[]), patch.object(
                reconcile, 'published_head', return_value='0f1b2ca'), patch.object(reconcile, 'api', side_effect=api):
            lazy = patch.object(reconcile, 'iter_pages', return_value=[])
            lazy.start()
            self.addCleanup(lazy.stop)
            clock.now.return_value = datetime(2026, 12, 2, 18, tzinfo=timezone.utc)
            event = Path(tmp) / 'event'
            summary = Path(tmp) / 'summary'
            event.write_text(json.dumps({'workflow': 'pr-revision.lock.yml', 'inputs': {'ref': 'outsider'},
                                         'comment': {'body': 'retry_failed=true'}}))
            env = {'GITHUB_EVENT_PATH': str(event), 'GITHUB_EVENT_NAME': 'issue_comment', 'GITHUB_STEP_SUMMARY': str(summary)}
            with patch.dict(os.environ, env | {'RECONCILE_DRY_RUN': 'true'}):
                reconcile.main()
                self.assertFalse(writes)
                self.assertIn('pages.yml', summary.read_text())
            with patch.dict(os.environ, env | {'RECONCILE_DRY_RUN': 'false'}):
                reconcile.main()
                reconcile.main()
            self.assertEqual(writes, [(f'{reconcile.ROOT}/actions/workflows/{workflow}/dispatches',
                                      {'ref': reconcile.BASE, 'inputs': {}}) for workflow in ('pages.yml', reconcile.TRANSLATE)])

    def test_retry_false_and_publication_through_planner(self):
        import feedback_actions
        import json
        from tempfile import TemporaryDirectory

        sha = '1' * 40
        pr = {'number': 70, 'state': 'open', 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
              'title': 'Feedback', 'base': {'ref': reconcile.BASE, 'sha': 'base'},
              'head': {'sha': sha, 'repo': {'full_name': reconcile.REPO}}}
        with TemporaryDirectory() as tmp, patch.object(feedback_actions, 'pages', return_value=[pr]), patch.object(
                feedback_actions, 'published_head', return_value=sha), patch.object(feedback_actions, 'notify') as notify, patch.object(
                feedback_actions, 'api', return_value={'statuses': [{'context': 'Textbook verification', 'state': 'failure'}]}) as api:
            event = Path(tmp) / 'event'
            output = Path(tmp) / 'output'
            with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_EVENT_PATH': str(event), 'GITHUB_OUTPUT': str(output)}):
                event.write_text(json.dumps({'inputs': {'retry_failed': 'false'}}))
                feedback_actions.main()
                self.assertIn('has_prs=false', output.read_text())
                self.assertEqual(api.call_count, 1)
                event.write_text(json.dumps({'inputs': {'published_sha': sha}}))
                pr.update(state='closed', merged_at='today', merge_commit_sha=sha)
                api.return_value = {'status': 'identical'}
                feedback_actions.main()
                notify.assert_called_with(pr, published=True, revision=sha)
                with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run'}):
                    for trigger in ('schedule', 'pull_request'):
                        event.write_text(json.dumps({'workflow_run': {
                            'name': 'Deployment run title', 'path': '.github/workflows/pages.yml', 'event': trigger,
                            'head_branch': reconcile.BASE, 'head_sha': sha,
                        }}))
                        notify.reset_mock()
                        feedback_actions.main()
                        self.assertEqual(notify.called, trigger == 'schedule')

    def test_history_reads_past_unrelated_runs(self):
        run = {'head_branch': reconcile.BASE, 'head_repository': {'full_name': reconcile.REPO}, 'created_at': '2026-12-02T17:28:00Z'}
        unrelated = dict(run, head_repository={'full_name': 'reader/fork'})
        with patch.object(reconcile, 'api', side_effect=[{'workflow_runs': [unrelated] * 100}, {'workflow_runs': [run]}]) as api:
            self.assertEqual(reconcile.history('pages.yml', '2026-12-02T17:00:00Z'), [run])
            self.assertIn('page=2', api.call_args.args[0])

    def test_followup_and_rerun_use_only_fixed_api_operations(self):
        now = datetime.now(timezone.utc).isoformat()
        head = {'sha': 'head', 'commit': {'committer': {'date': now}}}
        pr = {'user': {'login': 'github-actions[bot]'}, 'updated_at': now}
        failure = {'id': 46928217536, 'event': 'workflow_dispatch', 'actor': {'login': 'github-actions[bot]'}, 'head_sha': 'head', 'status': 'completed', 'conclusion': 'failure', 'run_attempt': 1, 'created_at': now}
        with patch.dict(os.environ, {'RECONCILE_DRY_RUN': 'false'}), patch.object(reconcile, 'api', return_value=head) as api, patch.object(
                reconcile, 'pages', return_value=[pr]), patch.object(reconcile, 'needs_pages', return_value=False), patch.object(
                reconcile, 'needs_translation', return_value=False), patch.object(reconcile, 'needs_followup', return_value=True), patch.object(
                reconcile, 'history', side_effect=lambda workflow, *args: [failure] if workflow == reconcile.TRANSLATE else []), patch.object(
                reconcile, 'infra_start_failure', return_value=True):
            reconcile.main()
            writes = [c.args for c in api.call_args_list if len(c.args) > 1]
            self.assertEqual(writes, [(f'{reconcile.ROOT}/actions/workflows/{reconcile.FOLLOWUP}/dispatches',
                                      {'ref': reconcile.BASE, 'inputs': {'retry_failed': 'false'}}),
                                      (f'{reconcile.ROOT}/actions/runs/46928217536/rerun', {})])

    def closed_pr(self, number, closed, **change):
        stamp = closed.strftime('%Y-%m-%dT%H:%M:%SZ')
        return {'number': number, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
                'state': 'closed', 'closed_at': stamp, 'updated_at': stamp, 'merged_at': None,
                'base': {'ref': reconcile.BASE}, 'head': {'ref': f'proposal-{number}', 'repo': {'full_name': reconcile.REPO}}} | change

    def test_closed_pr_recovery_sweep(self):
        now = datetime(2026, 12, 8, 12, tzinfo=timezone.utc)
        hour_ago = now - timedelta(hours=1)
        fork = {'ref': 'fix', 'repo': {'full_name': 'reader/fork'}}
        prs = [
            self.closed_pr(1, hour_ago),  # same repository, closed without merging
            self.closed_pr(2, hour_ago, merged_at='2026-12-08T11:00:00Z'),  # same repository, merged
            self.closed_pr(3, hour_ago, user={'login': 'reader'}, head=fork, merged_at='2026-12-08T11:00:00Z'),  # fork, merged
            self.closed_pr(4, hour_ago, user={'login': 'reader'}, head=fork),  # untrusted: unmerged fork
            self.closed_pr(5, now - timedelta(minutes=5)),  # within GRACE
            self.closed_pr(6, now - timedelta(days=8)),  # older than seven days
            self.closed_pr(7, hour_ago, labels=[]),  # not a reader proposal
            self.closed_pr(8, hour_ago),  # recovered already
            self.closed_pr(9, hour_ago),  # three failed recoveries
            self.closed_pr(10, hour_ago),  # recovery running
            self.closed_pr(11, hour_ago),  # recovery before a reopen and a new close
            self.closed_pr(12, hour_ago, base={'ref': 'other'}),
        ]
        def receipt(number, conclusion='success', status='completed', created=now - timedelta(minutes=30)):
            return {'event': 'workflow_dispatch', 'actor': {'login': 'github-actions[bot]'}, 'status': status,
                    'conclusion': conclusion, 'display_title': f'Recover PR #{number} follow-up',
                    'created_at': created.strftime('%Y-%m-%dT%H:%M:%SZ')}
        runs = [receipt(8), *[receipt(9, 'failure')] * 3, receipt(10, None, 'in_progress'),
                receipt(11, created=now - timedelta(hours=2)), *[receipt(1, 'failure')] * 2,
                dict(receipt(2), actor={'login': 'Maokami'})]
        with patch.object(reconcile, 'pages', return_value=prs) as pages:
            self.assertEqual([pr['number'] for pr in reconcile.closed_followups(now, runs)], [1, 2, 3, 11])
            pages.assert_called_once_with(f'{reconcile.ROOT}/pulls?state=closed&base={reconcile.BASE}&sort=updated&direction=desc')

    def test_closed_pr_recovery_dispatches_one_followup_per_pr(self):
        now = datetime.now(timezone.utc)
        head = {'sha': 'head', 'commit': {'committer': {'date': now.isoformat()}}}
        closed = self.closed_pr(42, now - timedelta(hours=1))
        def pages(path):
            return [closed] if 'state=closed' in path else []
        with patch.dict(os.environ, {'RECONCILE_DRY_RUN': 'false', 'TEXTBOOK_AI_MODE': 'off'}), patch.object(
                reconcile, 'api', return_value=head) as api, patch.object(reconcile, 'pages', side_effect=pages), patch.object(
                reconcile, 'needs_pages', return_value=False), patch.object(reconcile, 'needs_translation', return_value=False), patch.object(
                reconcile, 'history', return_value=[]) as history:
            reconcile.main()
            writes = [c.args for c in api.call_args_list if len(c.args) > 1]
            self.assertEqual(writes, [(f'{reconcile.ROOT}/actions/workflows/{reconcile.FOLLOWUP}/dispatches',
                                      {'ref': reconcile.BASE, 'inputs': {'pull_request': '42', 'retry_failed': 'false',
                                                                        'pr_head': f'{reconcile.REPO}:proposal-42'}})])
            since = [c.args[1] for c in history.call_args_list if c.args[0] == reconcile.FOLLOWUP][0]
            self.assertEqual(since, (now - reconcile.CLOSED_WINDOW).strftime('%Y-%m-%dT%H:%M:%SZ'))

    def test_followup_run_names_match_reconcile_titles(self):
        import yaml
        root = Path(__file__).resolve().parents[1]
        follow = yaml.load((root / '.github/workflows' / reconcile.FOLLOWUP).read_text(), Loader=yaml.BaseLoader)
        self.assertIn("format('Recover PR #{0} follow-up', github.event.inputs.pull_request)", follow['run-name'])
        self.assertEqual(reconcile.CLOSED_TITLE.format(7), 'Recover PR #7 follow-up')
        self.assertIn(reconcile.RECOVERY_TITLE, follow['run-name'])
        self.assertEqual(follow['on']['workflow_dispatch']['inputs']['pull_request']['type'], 'string')

    def test_recovery_concurrency_key(self):
        now = datetime.now(timezone.utc)
        for pr, key in [(self.closed_pr(9, now), f'{reconcile.REPO}:proposal-9'),
                        (self.closed_pr(10, now, head={'ref': 'fix', 'repo': {'full_name': 'reader/fork'}}), 'reader/fork:fix'),
                        (self.closed_pr(11, now, head={'ref': 'gone', 'repo': None}), '#11')]:
            self.assertEqual(reconcile.pr_head(pr), key)


class MergeWakeupTests(unittest.TestCase):
    """Review of DT #74: a fork must not reach translation-merge through the reconcile."""

    def wakeup(self, name, run=None):
        import json
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as tmp:
            event = Path(tmp) / 'event'
            event.write_text(json.dumps({'workflow_run': run} if run is not None else {}))
            return reconcile.merge_wakeup({'GITHUB_EVENT_NAME': name, 'GITHUB_EVENT_PATH': str(event)})

    def producer(self, **change):
        value = {'name': 'Continuous Korean translation', 'path': '.github/workflows/korean-translation.lock.yml',
                 'event': 'schedule', 'conclusion': 'success', 'head_repository': {'full_name': reconcile.REPO},
                 'display_title': 'Continuous Korean translation'}
        value.update(change)
        return value

    def test_trusted_wakeups(self):
        for name in ('schedule', 'workflow_dispatch'):
            with self.subTest(name):
                self.assertTrue(self.wakeup(name))

    def test_untrusted_wakeups(self):
        fork = {'full_name': 'reader/book'}
        activity = '.github/workflows/pr-activity.yml'
        followup = {'name': 'Reader feedback checks and decisions', 'event': 'workflow_run',
                    'path': '.github/workflows/reader-feedback-followup.yml'}
        triage = {'name': 'Continuous issue and PR triage', 'path': '.github/workflows/maintenance-triage.lock.yml'}
        for label, name, run in [
            # Review of DT 66abf2d: a public comment or a fork's PR state change starts triage on
            # the base branch; its successful same-repository completion must not wake merge recovery.
            ('triage from an issue comment', 'workflow_run', self.producer(**triage, event='issue_comment')),
            ('triage dispatched for a fork PR', 'workflow_run', self.producer(**triage, event='workflow_dispatch')),
            ('reader feedback from an issue', 'workflow_run', self.producer(
                name='Continuous reader feedback', path='.github/workflows/reader-feedback.lock.yml', event='issues')),
            ('AI completion', 'workflow_run', self.producer()),
            ('default follow-up', 'workflow_run', self.producer(**followup, display_title='Reader feedback checks and decisions')),
            ('verification recovery', 'workflow_run', self.producer(**followup, display_title='Recover missing textbook verification')),
            ('same-repo PR activity follow-up', 'workflow_run',
             self.producer(**followup, display_title=f'PR activity ({reconcile.REPO}) - Translate 2')),
            ('same-repo PR tests', 'workflow_run', self.producer(name='Feedback automation tests', event='pull_request')),
            ('fork PR activity', 'workflow_run', self.producer(name='PR activity', path=activity,
                                                               event='pull_request', head_repository=fork)),
            ('same-repo PR activity', 'workflow_run', self.producer(name='PR activity', path=activity, event='pull_request')),
            ('fork PR tests', 'workflow_run', self.producer(name='Feedback automation tests', event='pull_request',
                                                            head_repository=fork)),
            ('fork PR activity follow-up', 'workflow_run',
             self.producer(**followup, display_title='PR activity (reader/book) - Translate 2')),
            ('closed PR recovery', 'workflow_run', self.producer(**followup, display_title='Recover PR #9 follow-up')),
            ('issue comment', 'issue_comment', None), ('issue', 'issues', None),
            ('discussion', 'discussion', None), ('missing', '', None),
        ]:
            with self.subTest(label):
                self.assertFalse(self.wakeup(name, run))

    def test_fork_wakeup_keeps_closed_recovery_but_not_merge(self):
        now = datetime.now(timezone.utc)
        stamp = (now - timedelta(hours=1)).strftime('%Y-%m-%dT%H:%M:%SZ')
        head = {'sha': 'base', 'commit': {'committer': {'date': '2020-01-01T00:00:00Z'}}}
        bot = {'draft': False, 'number': 70, 'title': '[Korean translation] 2', 'updated_at': '2020-01-01T00:00:00Z',
               'user': {'login': 'github-actions[bot]'}, 'head': {'sha': 'chapter', 'repo': {'full_name': reconcile.REPO}},
               'base': {'sha': 'base', 'ref': reconcile.BASE}}
        closed = {'number': 9, 'state': 'closed', 'closed_at': stamp, 'updated_at': stamp, 'merged_at': stamp,
                  'user': {'login': 'reader'}, 'labels': [{'name': 'reader proposal'}], 'base': {'ref': reconcile.BASE},
                  'head': {'ref': 'p', 'repo': {'full_name': 'reader/book'}}}
        def pages(path):
            return [closed] if 'state=closed' in path else [bot]
        with patch.object(reconcile, 'api', return_value=head), patch.object(reconcile, 'pages', side_effect=pages), patch.object(
                reconcile, 'history', return_value=[]), patch.object(reconcile, 'needs_pages', return_value=False), patch.object(
                reconcile, 'needs_translation', return_value=False), patch.object(
                reconcile, 'needs_followup', return_value=True), patch.object(reconcile, 'needs_merge', return_value=True), patch.object(
                reconcile, 'trusted_translation', return_value=True):
            recovery = (reconcile.FOLLOWUP, {'pull_request': '9', 'retry_failed': 'false', 'pr_head': 'reader/book:p'})
            trusted = [recovery, (reconcile.FOLLOWUP, {'retry_failed': 'false'}), (reconcile.MERGE, {})]
            # The real wake-up names, as the reconcile job sees them in GITHUB_EVENT_NAME.
            for event, expected in [('workflow_run', [recovery]), ('issue_comment', [recovery]),
                                    ('discussion', [recovery]), ('schedule', trusted), ('workflow_dispatch', trusted)]:
                with self.subTest(event=event), patch.dict(os.environ, TEXTBOOK_AI_MODE='off', GITHUB_EVENT_NAME=event):
                    self.assertEqual(list(reconcile.plan()), expected)
        fork_activity = self.producer(name='PR activity', path='.github/workflows/pr-activity.yml', event='pull_request',
                                      head_repository={'full_name': 'reader/book'})
        self.assertFalse(self.wakeup('workflow_run', fork_activity))
