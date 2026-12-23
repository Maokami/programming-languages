import json
import sys
import unittest
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import reader_feedback as f
import feedback_actions as actions


class FeedbackEventTests(unittest.TestCase):
    # GitHub IssuesEvent records for #156 and #157 projected into Actions event shape.
    intake_events = json.loads(Path(__file__).with_name('fixtures').joinpath(
        'reader-intake-issue-events.json').read_text())

    def issue(self, action='opened'):
        return {'action': action, 'sender': {'login': 'reader', 'type': 'User'},
                'issue': {'state': 'open', 'labels': [{'name': 'textbook feedback'}]},
                'comment': {'user': {'login': 'reader', 'type': 'User'}}}

    def decision(self):
        return {'workflow_run': {'name': 'Reader feedback checks and decisions',
                'path': '.github/workflows/reader-feedback-followup.yml',
                'event': 'workflow_run', 'display_title': 'PR activity (owner/repo) - Proposal',
                'conclusion': 'success',
                'repository': {'full_name': f.REPO}, 'head_repository': {'full_name': f.REPO},
                'head_sha': 'a' * 40}}

    def test_issue_lifecycle_and_feedback_label_only(self):
        for action in ('opened', 'reopened'):
            self.assertTrue(f.event_qualifies('issues', self.issue(action)))
        e = self.issue('labeled')
        e['label'] = {'name': 'textbook feedback'}
        self.assertTrue(f.event_qualifies('issues', e))
        e['label']['name'] = 'unrelated'
        self.assertFalse(f.event_qualifies('issues', e))
        e = self.issue('edited')
        e['changes'] = {'body': {'from': 'old'}}
        self.assertTrue(f.event_qualifies('issues', e))
        e['changes'] = {'milestone': {}}
        self.assertFalse(f.event_qualifies('issues', e))

    def test_unrelated_closed_and_pr_issues_are_ignored(self):
        for change in ({'labels': []}, {'state': 'closed'}, {'pull_request': {}}):
            e = self.issue('created')
            e['issue'].update(change)
            self.assertFalse(f.event_qualifies('issue_comment', e))

    def test_comments_and_replies_include_edits_and_deletions(self):
        for action in ('created', 'edited', 'deleted'):
            e = self.issue(action)
            self.assertTrue(f.event_qualifies('issue_comment', e))
            e['discussion'] = {'title': 'Session 01 · Arithmetic Expressions', 'state': 'open'}
            e['comment']['reply_to_id'] = 123
            self.assertFalse(f.event_qualifies('discussion_comment', e))
        e['discussion']['title'] = 'Unrelated discussion'
        self.assertFalse(f.event_qualifies('discussion_comment', e))

    def test_bot_sender_and_bot_notifications_never_trigger(self):
        for login in ('chatgpt-codex-connector[bot]', 'github-actions[bot]', 'maokami-pl-textbook[bot]'):
            with self.subTest(login=login):
                bot = {'login': login, 'type': 'Bot'}
                e = self.issue('created')
                e['sender'] = bot
                self.assertFalse(f.event_qualifies('issue_comment', e))
                e['sender'] = {'login': 'maintainer', 'type': 'User'}
                e['comment']['user'] = bot
                self.assertFalse(f.event_qualifies('issue_comment', e))
        self.assertTrue(f.event_qualifies('schedule', {}))
        self.assertTrue(f.event_qualifies('workflow_dispatch', {}))

    def test_reader_intake_app_opened_and_labeled_events_reach_collection(self):
        for event in self.intake_events:
            with self.subTest(number=event['issue']['number'], action=event['action']), \
                 TemporaryDirectory() as tmp:
                path = Path(tmp, 'event.json')
                path.write_text(json.dumps(event))
                with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issues', 'GITHUB_EVENT_PATH': str(path),
                                                'GITHUB_OUTPUT': '', 'SMOKE_TEST': 'false', 'HAS_KEY': 'true',
                                                'FEEDBACK_DEBOUNCE_SECONDS': '0'}, clear=True), \
                     patch.object(f, 'pages', return_value=[]), \
                     patch.object(f, 'blocked_proposals', return_value=[]), \
                     patch.object(f, 'collect_candidates', return_value=[{'key': 'pending'}]) as collect, \
                     patch('builtins.print') as output:
                    f.main()
                result = json.loads(output.call_args.args[0])
                self.assertTrue(result['eligible_event'])
                self.assertTrue(result['run'])
                collect.assert_called_once_with(include_text=True)

    def test_reader_intake_app_event_scope(self):
        sample = self.intake_events[-1]
        for name, field, change in (
            ('issues', 'sender', {'login': 'maokami-pl-textbook[bot]'}),
            ('issues', 'sender', {'login': 'github-actions[bot]'}),
            ('issues', 'sender', {'login': 'codex[bot]'}),
            ('issues', 'sender', {'id': 999}),
            ('issues', 'sender', {'type': 'User'}),
            ('issues', 'sender', {'type': 'Organization'}),
            ('issues', 'label', {'name': 'reader proposal'}),
            ('issues', 'issue', {'user': {'type': 'User', 'login': 'reader'}}),
            ('issues', 'issue', {'performed_via_github_app': {'slug': 'other-app'}}),
            ('issues', 'issue', {'labels': [{'name': 'reader proposal'}]}),
            ('issues', 'issue', {'state': 'closed'}),
            ('issues', 'issue', {'pull_request': {}}),
            ('issue_comment', 'event', {'action': 'created', 'comment': {'user': sample['sender']}}),
            ('issues', 'event', {'action': 'reopened'}),
            ('issues', 'event', {'action': 'edited', 'changes': {'body': {'from': 'old'}}}),
        ):
            with self.subTest(name=name, field=field, change=change):
                event = deepcopy(sample)
                (event if field == 'event' else event[field]).update(change)
                self.assertFalse(f.event_qualifies(name, event))

        event = deepcopy(sample)
        del event['issue']['performed_via_github_app']
        self.assertTrue(f.event_qualifies('issues', event))
        event['issue']['performed_via_github_app'] = {'slug': 'maokami-pl-reader-intake'}
        self.assertTrue(f.event_qualifies('issues', event))

    def test_discussion_edits_stay_in_discussions(self):
        e = self.issue('edited')
        e['discussion'] = {'title': '[Session 02] Question'}
        for key in ('body', 'title'):
            e['changes'] = {key: {'from': 'old'}}
            self.assertFalse(f.event_qualifies('discussion', e))

    def closed_proposal(self, number=42, closed_at='2026-12-08T10:00:00Z', **changes):
        return {'number': number, 'title': 'Reader proposal', 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}],
                'state': 'closed', 'closed_at': closed_at, 'base': {'ref': 'main', 'sha': 'b' * 40},
                'head': {'sha': 'a' * 40, 'ref': f'proposal-{number}', 'repo': {'full_name': f.REPO}}} | changes

    def test_decision_wakeup_cannot_form_a_workflow_loop(self):
        pr = self.closed_proposal()
        eligible_run = {'event': 'workflow_dispatch', 'status': 'completed', 'conclusion': 'success',
                         'head_branch': 'main', 'head_repository': {'full_name': f.REPO}}
        for runs, expected in (
            ([], True),
            ([dict(eligible_run, event='issue_comment')], True),
            ([dict(eligible_run, head_branch='topic')], True),
            ([dict(eligible_run, conclusion='failure')], True),
            ([eligible_run], False),
        ):
            def fake_api(path, payload=None, _runs=runs):
                if path.endswith('/status'):
                    return {'statuses': []}
                return {'workflow_runs': list(_runs)}
            with self.subTest(runs=runs), patch.object(actions, 'api', side_effect=fake_api):
                self.assertEqual(actions.decision_releases_queue(pr), expected)
        self.assertFalse(f.event_qualifies('workflow_run', self.decision()))

    def test_decision_wakeup_requires_same_repo_closed_trusted_proposal(self):
        pr = self.closed_proposal()
        def empty_api(path, payload=None):
            return {'statuses': []} if path.endswith('/status') else {'workflow_runs': []}
        with patch.object(actions, 'api', side_effect=empty_api) as api:
            reader = {'login': 'reader'}
            for proposal in (pr, dict(pr, user=reader, author_association='MEMBER'),
                             dict(pr, user=reader, merged_at=pr['closed_at'])):
                with self.subTest(proposal=proposal):
                    self.assertTrue(actions.decision_releases_queue(proposal))
            api.reset_mock()
            for change in ({'state': 'open'}, {'closed_at': None}, {'user': {'login': 'reader'}},
                           {'labels': []},
                           {'user': reader, 'merged_at': pr['closed_at'], 'head': {'repo': {'full_name': 'other/fork'}}},
                           {'head': {'repo': {'full_name': 'other/fork'}}}, {'base': {'ref': 'other'}}):
                bad = dict(pr, **change)
                self.assertFalse(actions.decision_releases_queue(bad))
            api.assert_not_called()

    def test_resume_queue_records_receipt_so_delayed_listing_posts_once(self):
        # DT #75: first POST accepted, run list stays empty when second serialized job checks.
        for dispatch_result in (None, {'workflow_run_id': 99001, 'html_url': f'https://github.com/{f.REPO}/actions/runs/99001'}):
            with self.subTest(dispatch_result=type(dispatch_result).__name__):
                pr = self.closed_proposal()
                statuses, posts = [], []
                def fake_api(path, payload=None, _result=dispatch_result):
                    if path == f'repos/{f.REPO}/pulls/42':
                        return pr
                    if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                        return {'statuses': list(statuses)}
                    if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                        statuses[:] = [s for s in statuses if s.get('context') != payload['context']] + [dict(payload)]
                        return payload
                    if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                        return {'workflow_runs': []}
                    if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                        posts.append(dict(payload))
                        return _result
                    raise AssertionError(f'unexpected call: {path} {payload}')
                with patch.object(actions, 'api', side_effect=fake_api), patch.dict(actions.os.environ, {'GITHUB_RUN_ID': '777'}):
                    self.assertTrue(actions.resume_queue('42', sleep=lambda _: None, attempts=2))
                    self.assertFalse(actions.resume_queue('42', sleep=lambda _: None, attempts=2))
                    self.assertEqual(len(posts), 1)
                    # Reopen + later closing gets a new closed_at and can resume once more.
                    pr['closed_at'] = '2026-12-08T12:00:00Z'
                    self.assertTrue(actions.resume_queue('42', sleep=lambda _: None, attempts=2))
                    self.assertEqual(len(posts), 2)

    def test_resume_queue_pending_marker_blocks_double_post_on_receipt_error(self):
        import subprocess
        # Post accepted then success-receipt write fails: pending marker prevents a second POST.
        pr = self.closed_proposal()
        statuses, posts = [], []
        def status_fails_after_post(path, payload=None):
            if path == f'repos/{f.REPO}/pulls/42':
                return pr
            if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                return {'statuses': list(statuses)}
            if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                if payload.get('state') == 'success':
                    raise subprocess.CalledProcessError(1, 'gh', stderr='HTTP 500')
                statuses[:] = [s for s in statuses if s.get('context') != payload['context']] + [dict(payload)]
                return payload
            if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                return {'workflow_runs': []}
            if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                posts.append(dict(payload))
                return {'workflow_run_id': 99004}
            raise AssertionError(f'unexpected call: {path} {payload}')
        with patch.object(actions, 'api', side_effect=status_fails_after_post), patch.dict(actions.os.environ, {'GITHUB_RUN_ID': '778'}):
            with self.assertRaises(subprocess.CalledProcessError):
                actions.resume_queue('42', sleep=lambda _: None, attempts=1)
            self.assertFalse(actions.resume_queue('42', sleep=lambda _: None, attempts=1))
            self.assertEqual(len(posts), 1)

    def test_resume_queue_retries_only_definite_dispatch_rejections(self):
        import subprocess
        pr = self.closed_proposal()
        def reject_once(path, payload=None):
            if path == f'repos/{f.REPO}/pulls/42':
                return pr
            if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                return {'statuses': list(statuses)}
            if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                statuses[:] = [s for s in statuses if s.get('context') != payload['context']] + [dict(payload)]
                return payload
            if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                return {'workflow_runs': []}
            if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                posts.append(dict(payload))
                if len(posts) == 1:
                    raise subprocess.CalledProcessError(1, 'gh', stderr=f'HTTP {code}')
                return {'workflow_run_id': 99005}
            raise AssertionError(f'unexpected call: {path} {payload}')
        for code, receipt, retry in ((422, 'error', True), (503, 'pending', False)):
            statuses, posts = [], []
            with self.subTest(code=code), patch.object(actions, 'api', side_effect=reject_once):
                with self.assertRaises(subprocess.CalledProcessError):
                    actions.resume_queue('42')
                self.assertEqual([s['state'] for s in statuses], [receipt])
                self.assertEqual(actions.resume_queue('42'), retry)
                self.assertEqual(len(posts), 2 if retry else 1)

    def test_closed_pr_recovery_plan_to_resume_queue_end_to_end(self):
        import json
        import tempfile
        pr = self.closed_proposal(number=42, user={'login': 'reader'}, author_association='MEMBER')
        statuses, posts, reads = [], [], []
        def fake_api(path, payload=None):
            reads.append((path, payload is not None))
            if path == f'repos/{f.REPO}/pulls/42':
                return pr
            if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                return {'statuses': list(statuses)}
            if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                statuses[:] = [s for s in statuses if s.get('context') != payload['context']] + [dict(payload)]
                return payload
            if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                return {'workflow_runs': []}
            if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                posts.append(dict(payload))
                return {'workflow_run_id': 99002}
            raise AssertionError(f'unexpected call: {path} {payload}')
        with tempfile.TemporaryDirectory() as tmp:
            event = Path(tmp) / 'event.json'
            out = Path(tmp) / 'output.txt'
            event.write_text(json.dumps({'inputs': {'pull_request': '42', 'retry_failed': 'false', 'pr_head': f'{f.REPO}:proposal-42'}}))
            out.write_text('')
            env = {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_EVENT_PATH': str(event),
                    'GITHUB_OUTPUT': str(out), 'GITHUB_RUN_ID': '888', 'PR_NUMBER': '42'}
            with patch.object(actions, 'api', side_effect=fake_api), \
                    patch.object(actions, 'pages', side_effect=AssertionError('must not list open PRs')), \
                    patch.object(actions, 'notify'), patch.dict(actions.os.environ, env):
                actions.main()
                parsed = dict(line.split('=', 1) for line in out.read_text().splitlines() if '=' in line)
                self.assertEqual(parsed['wake_queue'], 'true')
                self.assertEqual(parsed['number'], '42')
                with patch.dict(actions.os.environ, {'PR_NUMBER': parsed['number']}):
                    actions.cli(['--resume-queue'])
                self.assertEqual(len(posts), 1)
                # Reopened PR during closed-PR recovery must never be queued for verification.
                pr['state'] = 'open'
                pr['closed_at'] = None
                out.write_text('')
                actions.main()
                reopened_out = dict(line.split('=', 1) for line in out.read_text().splitlines() if '=' in line)
                self.assertEqual(reopened_out['has_prs'], 'false')
                self.assertEqual(reopened_out['wake_queue'], 'false')

    def test_pr_number_must_be_a_pull_request_number(self):
        for value, expected in (('', None), ('12', 12)):
            with patch.dict(actions.os.environ, {'PR_NUMBER': value}):
                self.assertEqual(actions.pr_number(), expected)
        for value in ('0', '012', '1;2', '-3', ' 4', 'x'):
            with patch.dict(actions.os.environ, {'PR_NUMBER': value}), self.assertRaises(ValueError):
                actions.pr_number()

    def test_reopened_retries_only_after_the_last_failed_check(self):
        pr = {'number': 7}
        failed = {'context': actions.CONTEXT, 'state': 'failure', 'updated_at': '2026-12-08T02:00:00Z'}
        def events(times, kind='reopened'):
            return [{'event': kind, 'created_at': t} for t in times]
        cases = [
            (events(['2026-12-08T03:00:00Z']), True),
            (events(['2026-12-08T01:00:00Z']), False),  # Status already reflects that reopen.
            (events(['2026-12-08T01:00:00Z', '2026-12-08T03:00:00Z']), True),
            (events(['2026-12-08T03:00:00Z'], 'labeled'), False),
            ([], False),
        ]
        for history, expected in cases:
            with self.subTest(history=history), patch.object(actions, 'pages', return_value=history) as pages:
                self.assertEqual(actions.reopened_since_check(pr, failed), expected)
                pages.assert_called_once_with(f'repos/{f.REPO}/issues/7/events')
        with patch.object(actions, 'pages') as pages:
            self.assertFalse(actions.reopened_since_check(pr, None))
            pages.assert_not_called()

    def run_single_pr(self, pr, statuses=(), events=(), reader_runs=0):
        """Run feedback_actions.main for PR activity naming one PR; return outputs and status writes."""
        writes = []
        def api(path, data=None):
            route = path.removeprefix(f'repos/{f.REPO}/')
            if data is not None:
                writes.append((route, data))
                return {}
            if route == f'pulls/{pr["number"]}':
                return pr
            if route.startswith('actions/workflows/reader-feedback.lock.yml/runs?'):
                return {'workflow_runs': [{'event': 'workflow_dispatch', 'head_branch': 'main',
                                           'head_repository': {'full_name': f.REPO}}] * reader_runs}
            if route == f'commits/{pr["head"]["sha"]}/status':
                return {'statuses': list(statuses)}
            self.fail(f'Unexpected API request: {path}')
        with TemporaryDirectory() as tmp:
            event, out = Path(tmp, 'event'), Path(tmp, 'out')
            event.write_text(json.dumps({'workflow_run': {'name': 'PR activity', 'event': 'pull_request',
                                                          'path': '.github/workflows/pr-activity.yml'}}))
            with patch.dict(actions.os.environ, {'GITHUB_EVENT_NAME': 'workflow_run', 'GITHUB_EVENT_PATH': str(event),
                                                 'GITHUB_OUTPUT': str(out), 'GITHUB_RUN_ID': '5', 'PR_NUMBER': str(pr['number'])}), \
                    patch.object(actions, 'api', side_effect=api), patch.object(actions, 'notify') as notify, \
                    patch.object(actions, 'pages', return_value=list(events)) as pages:
                actions.main()
            result = dict(line.split('=', 1) for line in out.read_text().splitlines())
        return result, writes, notify, pages

    def test_pr_activity_reads_one_pr_and_resumes_queue_from_state(self):
        pr = self.closed_proposal(head={'repo': {'full_name': f.REPO}, 'sha': 'h'})
        result, writes, notify, pages = self.run_single_pr(pr)
        self.assertEqual(result['wake_queue'], 'true')
        notify.assert_called_once_with(pr)
        pages.assert_not_called()  # No open-PR listing in single-PR mode.
        self.assertEqual(writes, [])
        result, *_ = self.run_single_pr(pr, reader_runs=1)
        self.assertEqual(result['wake_queue'], 'false')

    def test_pr_activity_retries_failed_check_only_after_reopen(self):
        pr = self.closed_proposal(state='open', closed_at=None, head={'repo': {'full_name': f.REPO}, 'sha': 'h'},
                                  base={'ref': 'main', 'sha': 'b'})
        failed = {'context': actions.CONTEXT, 'state': 'failure', 'updated_at': '2026-12-08T02:00:00Z'}
        for events, retried in (([{'event': 'reopened', 'created_at': '2026-12-08T03:00:00Z'}], True),
                                ([{'event': 'labeled', 'created_at': '2026-12-08T03:00:00Z'}], False)):
            with self.subTest(events=events):
                result, writes, *_ = self.run_single_pr(pr, [failed], events)
                self.assertEqual(result['has_prs'], str(retried).lower())
                self.assertEqual([route for route, _ in writes], ['statuses/h'] if retried else [])

    def test_irrelevant_event_exits_before_any_api_or_ai(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issue_comment', 'GITHUB_EVENT_PATH': 'event.json', 'GITHUB_OUTPUT': ''}, clear=True), \
             patch.object(f.Path, 'read_text', return_value=json.dumps({'sender': {'type': 'Bot'}})), \
             patch.object(f, 'pages') as pages, patch.object(f, 'collect_candidates') as collect, patch('builtins.print') as output:
            f.main()
            pages.assert_not_called()
            collect.assert_not_called()
            self.assertFalse(json.loads(output.call_args.args[0])['run'])

    def test_relevant_event_batches_then_collects_latest_snapshot(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issues', 'GITHUB_EVENT_PATH': 'event.json',
                                     'GITHUB_OUTPUT': '', 'SMOKE_TEST': 'false', 'HAS_KEY': 'true',
                                     'FEEDBACK_DEBOUNCE_SECONDS': '60'}, clear=True), \
             patch.object(f.Path, 'read_text', return_value=json.dumps(self.issue())), \
             patch.object(f, 'pages', return_value=[]), patch.object(f, 'blocked_proposals', return_value=[]), \
             patch.object(f.time, 'sleep') as sleep, patch.object(f, 'collect_candidates', return_value=[{'key': 'latest'}]) as collect, \
             patch('builtins.print') as output:
            f.main()
            sleep.assert_called_once_with(60)
            collect.assert_called_once_with(include_text=True)
            self.assertTrue(json.loads(output.call_args.args[0])['run'])

    def test_duplicate_builds_and_automatic_failure_retries_are_avoided(self):
        self.assertTrue(actions.needs_book_check(None))
        self.assertFalse(actions.needs_book_check({'state': 'success'}))
        self.assertFalse(actions.needs_book_check({'state': 'failure'}))
        self.assertTrue(actions.needs_book_check({'state': 'failure'}, retry=True))
        status = {'state': 'pending', 'target_url': f'https://github.com/{f.REPO}/actions/runs/123'}
        with patch.object(actions, 'api', return_value={'status': 'in_progress'}):
            self.assertFalse(actions.needs_book_check(status, retry=True))
        with patch.object(actions, 'api', return_value={'status': 'completed'}):
            self.assertTrue(actions.needs_book_check(status))


if __name__ == '__main__':
    unittest.main()
