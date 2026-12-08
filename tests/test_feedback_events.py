import json
import sys
from pathlib import Path
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import reader_feedback as f
import feedback_actions as actions


class FeedbackEventTests(unittest.TestCase):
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
        e = self.issue('created')
        e['sender'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertFalse(f.event_qualifies('issue_comment', e))
        e['sender'] = {'login': 'maintainer', 'type': 'User'}
        e['comment']['user'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertFalse(f.event_qualifies('issue_comment', e))

    def test_discussion_edits_stay_in_discussions(self):
        e = self.issue('edited')
        e['discussion'] = {'title': '[Session 02] Question'}
        for key in ('body', 'title'):
            e['changes'] = {key: {'from': 'old'}}
            self.assertFalse(f.event_qualifies('discussion', e))

    def closed_proposal(self, **change):
        return {'number': 7, 'title': 'Reader proposal', 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}],
                'state': 'closed', 'closed_at': '2026-12-08T01:00:00Z', 'merged_at': None,
                'base': {'ref': 'curriculum-v1.2'}, 'head': {'repo': {'full_name': f.REPO}}} | change

    def test_decision_wakeup_resumes_queue_once_per_closed_proposal(self):
        reader_runs = []
        def api(path):
            self.assertEqual(path, f'repos/{f.REPO}/actions/workflows/reader-feedback.lock.yml/runs'
                             '?created=%3E%3D2026-12-08T01%3A00%3A00Z&per_page=1')
            return {'total_count': len(reader_runs)}
        with patch.object(actions, 'api', side_effect=api):
            # Merged or closed without merging, the first signal resumes the queue.
            for pr in (self.closed_proposal(), self.closed_proposal(merged_at='2026-12-08T01:00:00Z')):
                self.assertTrue(actions.decision_releases_queue(pr))
            # The resumed reader-feedback run makes later signals for this PR no-ops.
            reader_runs.append({'id': 1})
            self.assertFalse(actions.decision_releases_queue(self.closed_proposal()))
        self.assertFalse(f.event_qualifies('workflow_run', self.decision()))

    def test_decision_wakeup_requires_same_repo_closed_bot_proposal(self):
        for change in ({'state': 'open'}, {'closed_at': None}, {'user': {'login': 'reader'}},
                       {'head': {'repo': {'full_name': 'other/fork'}}}, {'base': {'ref': 'other'}}):
            with patch.object(actions, 'api') as api:
                self.assertFalse(actions.decision_releases_queue(self.closed_proposal(**change)))
                api.assert_not_called()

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
                return {'total_count': reader_runs}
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
                                  base={'ref': 'curriculum-v1.2', 'sha': 'b'})
        failed = {'context': actions.CONTEXT, 'state': 'failure', 'updated_at': '2026-12-08T02:00:00Z'}
        for events, retried in (([{'event': 'reopened', 'created_at': '2026-12-08T03:00:00Z'}], True),
                                ([{'event': 'labeled', 'created_at': '2026-12-08T03:00:00Z'}], False)):
            with self.subTest(events=events):
                result, writes, *_ = self.run_single_pr(pr, [failed], events)
                self.assertEqual(result['has_prs'], str(retried).lower())
                self.assertEqual([route for route, _ in writes], ['statuses/h'] if retried else [])

    def test_irrelevant_event_exits_before_any_api_or_ai(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issue_comment', 'GITHUB_EVENT_PATH': 'event.json', 'GITHUB_OUTPUT': ''}), \
             patch.object(f.Path, 'read_text', return_value=json.dumps({'sender': {'type': 'Bot'}})), \
             patch.object(f, 'pages') as pages, patch.object(f, 'collect') as collect, patch('builtins.print') as output:
            f.main()
            pages.assert_not_called()
            collect.assert_not_called()
            self.assertFalse(json.loads(output.call_args.args[0])['run'])

    def test_relevant_event_batches_then_collects_latest_snapshot(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issues', 'GITHUB_EVENT_PATH': 'event.json',
                                     'GITHUB_OUTPUT': '', 'SMOKE_TEST': 'false', 'HAS_KEY': 'true',
                                     'FEEDBACK_DEBOUNCE_SECONDS': '60'}), \
             patch.object(f.Path, 'read_text', return_value=json.dumps(self.issue())), \
             patch.object(f, 'pages', return_value=[]), patch.object(f, 'blocked_proposals', return_value=[]), \
             patch.object(f.time, 'sleep') as sleep, patch.object(f, 'collect', return_value=[{'key': 'latest'}]) as collect, \
             patch('builtins.print') as output:
            f.main()
            sleep.assert_called_once_with(60)
            collect.assert_called_once()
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
