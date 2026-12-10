from pathlib import Path
import sys
import unittest
from unittest.mock import patch
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import merge_translation as merge


class TranslationMergeTests(unittest.TestCase):
    def test_owner_decision_on_exact_head(self):
        good = {'state': 'APPROVED', 'commit_id': 'head',
                'user': {'type': 'User', 'login': 'Maokami'}}
        self.assertTrue(merge.owner_approved([good, dict(good, state='COMMENTED')], 'head'))
        self.assertFalse(merge.owner_approved([good], 'new-head'))
        self.assertFalse(merge.owner_approved([dict(good, user=None)], 'head'))
        self.assertTrue(merge.owner_approved([good, dict(good, user=None)], 'head'))
        for state in ('CHANGES_REQUESTED', 'DISMISSED'):
            self.assertFalse(merge.owner_approved([good, dict(good, state=state)], 'head'))
        for user in ({'type': 'Bot', 'login': 'Maokami'}, {'type': 'User', 'login': 'reader'}):
            self.assertFalse(merge.owner_approved([dict(good, user=user)], 'head'))

    def test_token_only_for_merge(self):
        pr = {'draft': False, 'number': 4, 'title': '[Korean translation] Ch03',
              'user': {'login': 'github-actions[bot]'}, 'base': {'ref': 'main'},
              'head': {'sha': 'head', 'repo': {'full_name': merge.REPO}}}
        def api(path):
            self.assertEqual(merge.os.environ['GH_TOKEN'], 'read')
            return {'object': {'sha': 'base'}}
        for token, source in [('write', 'app'), ('', 'github_actions')]:
            with TemporaryDirectory() as tmp:
                output = Path(tmp) / 'output'
                with patch.dict(merge.os.environ, GH_TOKEN='read', MERGE_GH_TOKEN=token, GITHUB_OUTPUT=str(output),
                                GITHUB_STEP_SUMMARY=str(output.with_name('summary'))), patch.object(
                        merge, 'pages', side_effect=[[pr], [], [], []]), patch.object(merge, 'owner_approved', return_value=True), patch.object(
                        merge, 'chapter_only', return_value=True), patch.object(merge, 'verified_status', return_value=True), patch.object(
                        merge, 'fingerprint', return_value='current'), patch.object(merge, 'api', side_effect=api), patch.object(
                        merge.subprocess, 'check_output', return_value='base'), patch.object(merge.subprocess, 'run') as run:
                    merge.main()
                    self.assertIn('PUT', run.call_args.args[0])
                    self.assertEqual(run.call_args.kwargs['env']['GH_TOKEN'], token or 'read')
                self.assertEqual(output.with_name('summary').read_text().strip(), f'token_source={source}')
                self.assertEqual(output.read_text().splitlines(), ['merged=true', f'token_source={source}'])

    def test_no_merge_summary_without_a_merge(self):
        with TemporaryDirectory() as tmp, patch.object(merge, 'pages', return_value=[]):
            output, summary = Path(tmp)/'outputs', Path(tmp)/'summary'
            with patch.dict(merge.os.environ, GITHUB_OUTPUT=str(output), GITHUB_STEP_SUMMARY=str(summary)):
                merge.main()
            self.assertIn('merged=false', output.read_text())
            self.assertFalse(summary.exists())

    def test_merge_only_one_chapter(self):
        chapter = {'filename': 'verso/PLBook/Translations/Ch03.lean', 'status': 'added'}
        self.assertTrue(merge.chapter_only([chapter, {'filename': 'verso/term-evidence.json', 'status': 'modified'}]))
        for extra in (dict(chapter, filename='verso/PLBook/Ch03.lean'),
                      dict(chapter, filename='verso/PLBook/Translations/Ch04.lean')):
            self.assertFalse(merge.chapter_only([chapter, extra]))
        self.assertFalse(merge.chapter_only([dict(chapter, status='renamed')]))

    def test_pending_failure_or_untrusted_status_cannot_merge(self):
        pr = {'draft': False, 'number': 4, 'title': '[Korean translation] Ch03',
              'user': {'login': 'github-actions[bot]'}, 'base': {'ref': 'main'},
              'head': {'sha': 'head', 'repo': {'full_name': merge.REPO}}}
        good = {'context': 'Textbook verification', 'state': 'success', 'creator': {'login': 'github-actions[bot]'}}
        for latest in (good, dict(good, state='pending'), dict(good, state='failure'),
                       dict(good, creator={'login': 'other'}), dict(good, creator=None)):
            with patch.object(merge, 'pages', side_effect=[[pr], [], [], [latest, good]]), \
                 patch.object(merge, 'owner_approved', return_value=True), \
                 patch.object(merge, 'api', return_value={'object': {'sha': 'base'}}), \
                 patch.object(merge.subprocess, 'check_output', return_value='base'), \
                 patch.object(merge, 'fingerprint', return_value='current'), \
                 patch.object(merge, 'chapter_only', return_value=True), \
                 patch.object(merge.subprocess, 'run') as run:
                self.assertEqual(merge.merge_one(), latest == good)
                if latest == good:
                    self.assertIn('sha=head', run.call_args.args[0])
                else:
                    run.assert_not_called()

    def test_fingerprint_must_match_even_after_approval_and_success(self):
        pr = {'draft': False, 'number': 49, 'title': '[Korean translation] Ch03',
              'user': {'login': 'github-actions[bot]'}, 'base': {'ref': 'main'},
              'head': {'sha': '4d98a02', 'repo': {'full_name': merge.REPO}}}
        good = {'context': 'Textbook verification', 'state': 'success', 'creator': {'login': 'github-actions[bot]'}}
        files = [{'filename': 'verso/PLBook/Translations/Ch03.lean', 'status': 'added'}]
        for state in ('stale', 'unknown', 'current'):
            with TemporaryDirectory() as tmp, patch.dict(merge.os.environ, {'GITHUB_STEP_SUMMARY': str(Path(tmp) / 'summary')}), patch.object(merge, 'pages', side_effect=[[pr], [], files, [good]]), patch.object(
                    merge, 'owner_approved', return_value=True), patch.object(merge, 'fingerprint', return_value=state), patch.object(
                    merge.subprocess, 'check_output', return_value='old base'), patch.object(
                    merge, 'api', return_value={'object': {'sha': 'new base'}}), patch.object(merge.subprocess, 'run') as run:
                self.assertFalse(merge.merge_one())
                run.assert_not_called()
        with patch.object(merge, 'pages', side_effect=[[pr], []]), patch.object(merge.subprocess, 'run') as run:
            self.assertFalse(merge.merge_one())
            run.assert_not_called()
        with patch.object(merge, 'pages', side_effect=[[pr], [], []]), patch.object(
                merge, 'owner_approved', return_value=True), patch.object(merge.subprocess, 'run') as run:
            self.assertFalse(merge.merge_one())
            run.assert_not_called()
