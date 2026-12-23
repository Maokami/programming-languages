import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import maintenance_status as status
import feedback_actions as actions


class MaintenanceStatusTests(unittest.TestCase):
    def test_dashboard_and_own_run_do_not_trigger_a_loop(self):
        self.assertFalse(status.qualifies('issue_comment', {'issue': {'number': 27}}))
        self.assertTrue(status.qualifies('issues', {'issue': {'number': 13}}))
        for name in ('discussion', 'discussion_comment'):
            self.assertTrue(status.qualifies(name, {}))
        run = {'name': 'Refresh repository status', 'head_repository': {'full_name': status.REPO}}
        self.assertFalse(status.qualifies('workflow_run', {'workflow_run': run}))
        run['name'] = 'Publish textbook'
        self.assertFalse(status.qualifies('workflow_run', {'workflow_run': run}))
        run.update(name='Pages deployment title', path='.github/workflows/pages.yml')
        self.assertTrue(status.qualifies('workflow_run', {'workflow_run': run}))
        run['head_repository']['full_name'] = 'outsider/fork'
        self.assertFalse(status.qualifies('workflow_run', {'workflow_run': run}))
        # A PR activity producer refreshes the dashboard even for a fork PR,
        # because the dashboard only reads the API.
        producer = {'name': 'PR activity', 'path': '.github/workflows/pr-activity.yml', 'event': 'pull_request',
                    'head_repository': {'full_name': 'outsider/fork'}}
        self.assertTrue(status.qualifies('workflow_run', {'workflow_run': producer}))
        for change in ({'event': 'push'}, {'path': '.github/workflows/other.yml'}):
            self.assertFalse(status.qualifies('workflow_run', {'workflow_run': producer | change}))
        self.assertFalse(status.qualifies('pull_request_target', {}))

    def test_snapshot_identifies_merged_links_without_claiming_resolution(self):
        issue = {'number': 13, 'title': '<script>@user | [link]</script>', 'labels': []}
        def pages(path):
            if path.endswith('issues?state=open'):
                return [issue, {'number': 27}, {'number': 90, 'pull_request': {}}]
            if path.endswith('/timeline'):
                return [{'source': {'issue': {'number': 24, 'repository_url': f'https://api.github.com/repos/{status.REPO}',
                                             'pull_request': {'merged_at': 'today'}}}}]
            if path.endswith('pulls?state=open'):
                return [{'number': 70, 'title': '번역', 'draft': True, 'created_at': '2026-12-02T17:26:00Z',
                         'head': {'sha': '15d3bed'}, 'base': {'ref': 'main'}}]
            return []
        def api(path):
            if '/runs?' in path:
                return {'workflow_runs': [{'id': 10, 'name': 'Review', 'status': 'completed', 'conclusion': 'success'}]}
            if '/jobs?' in path:
                return {'jobs': [{'name': 'agent', 'status': 'completed', 'conclusion': 'skipped'}]}
            return []
        with patch.object(status, 'unanswered_questions', return_value=[]), patch.object(status, 'translation_files', return_value=['Ch02']), patch.object(
                status, 'fingerprint', side_effect=lambda files, pr: 'current' if pr['head']['sha'] == '15d3bed' else 'unknown'), patch.object(status, 'head_checks', return_value=([], [])), patch.object(
                status, 'pages', side_effect=pages), patch.object(status, 'api', side_effect=api):
            data = status.snapshot()
        self.assertEqual(data['issues'][0]['merged_prs'], [24])
        text = status.render(data, 'now')
        self.assertIn('요청 전체 해결·게시 여부 확인 후 닫기', text)
        self.assertIn('AI 작업 생략', text)
        self.assertIn('원문·용어 일치 · 2026-12-03 02:26 KST부터 대기', text)
        self.assertNotIn('<script>', text)
        self.assertNotIn('@user', text)

    def test_dashboard_reports_chapter_and_proposal_blocks(self):
        proposal = {'number': 194, 'title': '[Session 04]', 'state': 'open', 'user': {'login': 'github-actions[bot]'},
                    'labels': [{'name': 'reader proposal'}],
                    'body': '<!-- reader-feedback: ' + '9' * 64 + ' -->'}
        data = {'questions': [], 'translation_queue': 0, 'issues': [], 'prs': [],
                'recent_merged': [], 'runs': []}
        for keys, expected in [(['9'], 'blocked_by_proposal'), (['9', '8'], 'chapter_busy')]:
            with self.subTest(mode=expected), patch('reader_feedback.pages', return_value=[]), \
                    patch.object(status, 'review_proposals', return_value=[proposal]), \
                    patch.object(status, 'collect_candidates', return_value=[{'key': k * 64} for k in keys]):
                mode = status.feedback_review_mode([proposal], [])
                self.assertEqual(mode, expected)
                self.assertIn(expected, status.render(data | {'feedback_review_mode': mode}, 'now'))
        waiting = []
        with patch('reader_feedback.pages', return_value=[{'filename': 'verso/PLBook/Ch04.lean'}]), \
                patch.object(status, 'review_proposals', return_value=[proposal | {'labels': []}]), \
                patch.object(status, 'collect_candidates', return_value=[
                    {'number': 193, 'unit': '04', 'key': 'a'}, {'number': 198, 'unit': '01', 'key': 'b'}]):
            issues = [{'labels': [{'name': 'textbook feedback'}]}]
            self.assertEqual(status.feedback_review_mode([], issues, waiting=waiting), 'proposal')
        self.assertEqual(waiting[0][1], [194])
        rendered = status.render(data | {'feedback_review_mode': 'proposal', 'feedback_waiting': [(193, [194])]}, 'now')
        self.assertIn('#193 · 같은 장의 PR #194 대기', rendered)
        fallback = dict(proposal, body='<!-- gh-aw-workflow-id: reader-feedback -->')
        self.assertEqual(status.feedback_review_mode([], [fallback]), 'blocked_by_proposal')
        with patch.object(status, 'collect_candidates', side_effect=RuntimeError('read failed')):
            self.assertEqual(status.feedback_review_mode([proposal], []), 'incomplete')

    def test_unanswered_questions_include_self_replies_and_escape_reader_titles(self):
        question = {'number': 67, 'title': '<Q|A>', 'answer': None, 'closed': False,
                    'category': {'slug': 'q-a'}, 'author': {'login': 'reader'}, 'comments': {'totalCount': 0}}
        nodes = [question, dict(question, number=68, comments={'totalCount': 1}),
                 dict(question, number=69, answer={'id': 'answer'})]
        connection = {'nodes': nodes, 'pageInfo': {'hasNextPage': False}}
        with patch.object(status, 'api', return_value={'data': {'repository': {'discussions': connection}}}), patch.object(
                status, 'discussion_comments', return_value=[{'author': {'__typename': 'User', 'login': 'reader'}}]) as replies:
            questions = status.unanswered_questions()
            self.assertEqual([q['number'] for q in questions], [67, 68])
            first = {'nodes': [], 'pageInfo': {'hasNextPage': True, 'endCursor': 'next'}}
            with patch.object(status, 'api', side_effect=[{'data': {'repository': {'discussions': page}}}
                                                        for page in (first, connection)]) as api:
                self.assertEqual(status.unanswered_questions(), questions)
                self.assertEqual(api.call_args.args[1]['variables']['cursor'], 'next')
            replies.return_value = [{'author': {'__typename': 'User', 'login': 'editor'}}]
            self.assertEqual([q['number'] for q in status.unanswered_questions()], [67])
            text = status.render({'questions': questions, 'translation_queue': 37, 'issues': [], 'prs': [],
                                  'recent_merged': [], 'runs': []}, 'now')
            self.assertIn('/discussions/68)', text)
            self.assertIn('&lt;Q&#124;A&gt;', text)

    def test_identical_snapshot_is_not_posted_again(self):
        data = {'questions': [], 'translation_queue': 0, 'issues': [], 'prs': [], 'recent_merged': [], 'runs': []}
        comment = {'id': 5, 'user': {'login': 'github-actions[bot]'}, 'body': status.render(data, 'old')}
        with patch.dict(status.os.environ, {'GITHUB_EVENT_PATH': '', 'GITHUB_EVENT_NAME': 'workflow_dispatch'}), \
                patch.object(status, 'api', return_value={'title': status.DASHBOARD_TITLE, 'state': 'open'}) as api, \
                patch.object(status, 'pages', return_value=[comment]), patch.object(status, 'snapshot', return_value=data), \
                patch.object(status.subprocess, 'run') as write:
            status.main()
            self.assertEqual(api.call_count, 1)
            write.assert_not_called()

    def test_notice_keeps_first_publication_and_accepts_a_repaired_target(self):
        previous = 'Posted\n게시 리비전 [abc](commit-a)\n[문단](old-link)'
        replay = previous.replace('[abc](commit-a)', '[def](commit-b)')
        self.assertFalse(actions.notice_changed(previous, replay))
        self.assertFalse(actions.notice_changed(previous, 'Waiting for Pages'))
        self.assertTrue(actions.notice_changed(previous, replay.replace('old-link', 'new-link')))

    def test_closure_requires_opt_in_change_and_respects_reopening(self):
        pr = {'merged_at': '2026-11-28T00:00:00Z'}
        issue = {'state': 'open', 'number': 13, 'html_url': 'https://example.org', 'title': 'Correction', 'labels': [{'name': actions.CLOSE_LABEL}]}
        reviewed = {'disposition': 'change', 'key': actions.snapshot('issue', issue, [])['key']}
        with patch.object(actions, 'api', return_value=issue) as read, \
                patch.object(actions, 'pages', return_value=[]) as events, \
                patch.object(actions.subprocess, 'run') as write:
            for records in ([], [{'disposition': 'no-change'}], [{'disposition': 'needs-discussion'}],
                            [{'disposition': 'change'}, {'disposition': 'needs-discussion'}]):
                actions.close_published_issue(pr, '13', records)
            read.assert_not_called()
            actions.close_published_issue({}, '13', [{'disposition': 'change'}])
            read.assert_not_called()
            issue['labels'] = []
            actions.close_published_issue(pr, '13', [{'disposition': 'change'}])
            events.assert_not_called()
            issue['labels'] = [{'name': actions.CLOSE_LABEL}]
            events.return_value = [{'event': 'reopened', 'created_at': '2026-11-28T00:01:00Z'}]
            actions.close_published_issue(pr, '13', [{'disposition': 'change'}])
            write.assert_not_called()
            events.return_value = []
            actions.close_published_issue(pr, '13', [{'disposition': 'change', 'key': 'outdated'}])
            write.assert_not_called()
            actions.close_published_issue(pr, '13', [reviewed])
            self.assertEqual(json.loads(write.call_args.kwargs['input']), {'state': 'closed', 'state_reason': 'completed'})
            issue['state'] = 'closed'
            actions.close_published_issue(pr, '13', [{'disposition': 'change'}])
            self.assertEqual(write.call_count, 1)


if __name__ == '__main__':
    unittest.main()
