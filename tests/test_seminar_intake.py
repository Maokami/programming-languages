import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))


class SeminarIntakeTests(unittest.TestCase):
    def test_seminar_terminal_paths_for_approved_app_issue(self):
        import seminar_intake as seminar

        source = json.loads((Path(__file__).parent / 'fixtures/reader-intake-app-issue.json').read_text())
        issue = dict(source, number=999, html_url=f'https://github.com/{seminar.REPO}/issues/999')
        issue['body'] = '평가 판단은 무엇인가요? ![tracking](https://outside.example/image) <b>설명</b>\n\n' + issue['body']
        stamp = '2026-12-20T09:00:00Z'
        public = {'name': 'reader note: public'}
        issue['labels'] = source['labels'] + [public]
        issue['timeline_events'] = [{'__typename': 'LabeledEvent', 'createdAt': stamp,
                                     'label': public, 'actor': {'login': 'Maokami', 'type': 'User'}}]
        rejected = [
            dict(issue, labels=source['labels']),
            dict(issue, last_edited_at=stamp),
            dict(issue, labels=issue['labels'] + [{'name': 'spam'}]),
            dict(issue, title='[Synthetic] probe'),
        ]
        prior = {'title': '[Seminar brief] Session 01', 'user': {'login': 'github-actions[bot]'},
                 'body': f"[원문]({issue['html_url'].lower()})"}
        for cases, previous, mode in [
            (rejected, [], 'noop'),
            (subprocess.CalledProcessError(1, 'gh api'), [], 'incomplete'),
            ([issue], [prior], 'noop'),
            ([issue, issue], [dict(prior, user={'login': 'reader'})], 'brief'),
        ]:
            with self.subTest(mode=mode), TemporaryDirectory() as tmp:
                out = Path(tmp) / 'output'
                summary = Path(tmp) / 'summary'
                issue_fetch = {'side_effect': cases} if isinstance(cases, Exception) else {'return_value': cases}
                with patch.dict(seminar.os.environ, {'GITHUB_OUTPUT': str(out), 'GITHUB_STEP_SUMMARY': str(summary),
                                                   'GITHUB_EVENT_NAME': 'workflow_dispatch'}), \
                        patch.object(seminar, 'fetch_open_feedback_issues', **issue_fetch), \
                        patch.object(seminar, 'pages', return_value=previous):
                    seminar.main()
                outputs = dict(line.split('=', 1) for line in out.read_text().splitlines())
                self.assertEqual(outputs['mode'], mode)
                self.assertIn(mode, summary.read_text())
                items = json.loads(outputs['items'])
                if mode == 'brief':
                    self.assertEqual(len(items), 1)
                    self.assertEqual(items[0]['url'], issue['html_url'])
                    self.assertEqual(items[0]['chapter'], 1)
                    self.assertIn('평가 판단은 무엇인가요?', items[0]['excerpt'])
                    for excluded in ('outside.example', '<b>', 'Credit:', 'reader-intake:', 'Revision:', 'contributor'):
                        self.assertNotIn(excluded, str(items))
                else:
                    self.assertEqual(items, [])

    def test_null_graphql_response_is_incomplete(self):
        import seminar_intake as seminar
        import sync_open_notes

        for repository in (None, {'issues': None}, {'issues': {'nodes': None}}):
            with self.subTest(repository=repository), patch.object(sync_open_notes, 'api', return_value={
                'data': {'repository': repository},
            }), patch.object(seminar, 'write_github_output') as write, patch.dict(
                    seminar.os.environ, {'GITHUB_STEP_SUMMARY': ''}):
                seminar.main()
            self.assertEqual(write.call_args.args[0]['mode'], 'incomplete')

    def test_scheduled_intake_uses_recent_approval_or_creation(self):
        from datetime import datetime, timezone
        import seminar_intake as seminar

        cutoff = datetime(2026, 12, 13, tzinfo=timezone.utc)
        approval = {'__typename': 'LabeledEvent', 'createdAt': '2026-12-19T00:00:00Z',
                    'label': {'name': 'reader note: public'}, 'actor': {'login': 'Maokami'}}
        recent = {'created_at': '2026-12-20T00:00:00Z'}
        old = {'created_at': '2026-12-01T00:00:00Z'}
        self.assertTrue(seminar.recent_question(recent, cutoff))
        self.assertTrue(seminar.recent_question(old | {'timeline_events': [approval]}, cutoff))
        self.assertFalse(seminar.recent_question(old, cutoff))
        with patch.object(seminar, 'fetch_open_feedback_issues', return_value=[old, recent]), \
                patch.object(seminar, 'build_open_notes', return_value={'notes': []}) as notes:
            self.assertEqual(seminar.collect(cutoff), [])
        notes.assert_called_once_with([recent])
