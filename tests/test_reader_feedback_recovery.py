"""Regression cases from the December reader queue and the dropped review on #194."""
import json
import os
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'scripts'), str(ROOT / 'verso')]
import pr_revision as revision
import reader_feedback as feedback
import review_index

OWNER = {'type': 'User', 'login': 'Maokami'}
HEAD = '741bb553402e24bc8732159581f636e4971c3379'
PR = {'number': 194, 'state': 'open', 'base': {'ref': 'main'},
      'head': {'sha': HEAD, 'ref': 'reader-feedback-194', 'repo': {'full_name': feedback.REPO}},
      'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': feedback.LABEL}],
      'title': '[Reader feedback] [Session 04] Improve proof strategy', 'mergeable': False}
REVIEW = {'id': 6460520415, 'user': OWNER, 'state': 'CHANGES_REQUESTED', 'commit_id': HEAD,
          'body': '가독성을 개선해 주세요.', 'submitted_at': '2026-12-22T13:12:46Z',
          'html_url': f'{feedback.REPO_URL}pull/194#pullrequestreview-6460520415'}
OLD = 'ch04-progress-p-8638d2fe8c40'
NEW = 'ch04-progress-p-05c80339c595'


class QueueTests(unittest.TestCase):
    def setUp(self):
        self.issues = [{'number': n, 'title': f'[Session {unit}] Question',
                        'body': f'Question\n\nSession: {unit}\n\nEdition: ko',
                        'html_url': f'{feedback.REPO_URL}issues/{n}'}
                       for n, unit in [(192, '04'), (193, '04'), (198, '01'), (199, '01')]]
        self.pr = PR | {'body': self.marker(self.issues[0])}
        self.files = {194: ['Ch04.lean'], 214: ['Translations/Ch01.lean']}
        self.human = {'number': 214, 'state': 'open', 'user': OWNER}

    def marker(self, issue):
        key = feedback.snapshot('issue', issue, [])['key']
        return f'<!-- reader-feedback: {key} -->'

    def intake(self, prs):
        def pages(path):
            if 'pulls?state=all' in path:
                return prs
            if 'labels=textbook' in path:
                return self.issues
            if path.endswith('/files'):
                return [{'filename': 'verso/PLBook/' + name} for name in self.files[int(path.split('/')[-2])]]
            return []

        with TemporaryDirectory() as tmp:
            output, summary = Path(tmp) / 'output', Path(tmp) / 'summary'
            with patch.dict(os.environ, {'GITHUB_OUTPUT': str(output), 'GITHUB_STEP_SUMMARY': str(summary),
                                         'GITHUB_EVENT_NAME': 'schedule'}, clear=True), \
                    patch.object(feedback, 'pages', side_effect=pages), \
                    patch.object(feedback, 'api', return_value={'state': 'closed'}):
                feedback.main()
            result = dict(line.split('=', 1) for line in output.read_text().splitlines())
            return result['mode'], result['run'], [i['number'] for i in json.loads(result['items'])], summary.read_text()

    def test_other_chapter_can_propose_both_questions_while_194_is_open(self):
        mode, run, selected, summary = self.intake([self.pr])
        self.assertEqual((mode, run, selected), ('proposal', 'true', [198, 199]))
        self.assertIn('chapter_busy', summary)
        self.assertIn('#193', summary)
        self.assertIn('#194', summary)

    def test_english_korean_renames_and_appendix_are_independent(self):
        for body, title, expected in [
            ('Session: 01\nSession: 04', '', '04'),
            ('https://example.org/ko/appendix-a3/#app-a3-p-old', '', 'A3'),
            ('', '[Session 07] query', '07'),
            ('', '', None),
        ]:
            self.assertEqual(feedback.feedback_unit({'body': body, 'title': title}), expected)
        files = [{'filename': 'verso/PLBook/Translations/AppA3.lean',
                  'previous_filename': 'verso/PLBook/Ch07.lean'}, {'filename': 'docs/guide.md'}]
        with patch.object(feedback, 'pages', return_value=files):
            self.assertEqual(feedback.busy_units([self.human]), {'A3': {214}, '07': {214}})
            self.assertFalse(feedback.busy_units([self.human | {'base': {'ref': 'other'}}]))
        with patch.object(feedback, 'pages', return_value=files * 1500):
            with self.assertRaisesRegex(ValueError, 'truncated'):
                feedback.busy_units([self.human])

    def test_all_four_occupancy_combinations(self):
        for bot in [False, True]:
            for human in [False, True]:
                prs = [self.pr | {'state': 'open' if bot else 'closed'}]
                if human:
                    prs.append(self.human)
                expected = [193] if not bot else ([] if human else [198, 199])
                self.assertEqual(self.intake(prs)[2], expected)

    def test_no_paid_retry_until_human_and_bot_blockers_clear(self):
        for _ in range(2):
            self.assertEqual(self.intake([self.pr, self.human])[:3], ('chapter_busy', 'false', []))
        closed = self.pr | {'state': 'closed'}
        self.assertEqual(self.intake([closed, self.human])[:3], ('proposal', 'true', [193]))
        closed['body'] += self.marker(self.issues[1])
        self.assertEqual(self.intake([closed, self.human])[:3], ('chapter_busy', 'false', []))
        self.issues[1]['body'] += '\nMore context'
        self.assertEqual(self.intake([closed, self.human])[:3], ('proposal', 'true', [193]))


class RecoveryTests(unittest.TestCase):
    def collect(self, name='schedule', event=None, *, pr=PR, reviews=(REVIEW,), comments=(), claimed=False):
        def api(path):
            if '/actions/artifacts?' in path:
                return {'artifacts': [{'workflow_run': {'id': 1}}] if claimed else []}
            if '/actions/runs/' in path:
                return {'path': '.github/workflows/pr-revision.lock.yml', 'head_repository': {'full_name': feedback.REPO}}
            if path.endswith('/pulls/194'):
                return pr
            if '/reviews/' in path:
                return reviews[0]
            if '/issues/comments/' in path:
                return comments[0]
            if '/commits/' in path:
                return {'commit': {'committer': {'date': '2026-12-22T06:28:51Z'}}}
            raise AssertionError(path)

        def pages(path):
            if 'pulls?state=open' in path:
                return [pr]
            if path.endswith('/reviews'):
                return list(reviews)
            if path.endswith('/issues/194/comments'):
                return list(comments)
            if path.endswith('/comments'):
                return []
            raise AssertionError(path)

        with patch.object(revision, 'api', side_effect=api), patch.object(revision, 'pages', side_effect=pages):
            return revision.collect(name, event or {})

    def test_dropped_review_and_submitted_event_share_receipt(self):
        for name, event in [('schedule', {}), ('workflow_dispatch', {'inputs': {'pr_number': '194'}}),
                            ('pull_request_review', {'sender': OWNER, 'action': 'submitted',
                                                     'pull_request': PR, 'review': REVIEW})]:
            with self.subTest(name=name):
                item = self.collect(name, event)
                self.assertIsNotNone(item)
                self.assertEqual(item['receipt'], f'pr-revision-194-review-6460520415-{HEAD}')
                self.assertIsNone(self.collect(name, event, claimed=True))
                response = {'user': PR['user'], 'body': f"Done {REVIEW['html_url']}"}
                self.assertIsNone(self.collect(name, event, comments=[response]))

    def test_dispatch_never_overrides_the_validated_pr(self):
        for event in [{'ref': 'other'}, {'sender': PR['user']}, {'inputs': {'aw_context': 'untrusted'}}]:
            self.assertIsNone(self.collect('workflow_dispatch', event))
        with self.assertRaises(ValueError):
            self.collect('workflow_dispatch', {'inputs': {'pr_number': '../1'}})
        self.assertEqual(self.collect('workflow_dispatch', {'ref': 'refs/heads/main', 'sender': OWNER})['number'], 194)
        self.assertEqual(self.collect(pr=PR | {'mergeable': True})['number'], 194)
        self.assertEqual(self.collect(comments=[{'user': OWNER, 'body': REVIEW['html_url']}])['number'], 194)

    def test_receipt_requires_revision_workflow_in_this_repository(self):
        for run in [{'path': 'other', 'head_repository': {'full_name': feedback.REPO}},
                    {'path': '.github/workflows/pr-revision.lock.yml', 'head_repository': {'full_name': 'other'}}]:
            with patch.object(revision, 'api', side_effect=[
                    {'artifacts': [{'workflow_run': {'id': 42}}]}, run]):
                self.assertFalse(revision.claimed('receipt'))

    def test_outputs_are_bound_to_one_validated_head(self):
        with TemporaryDirectory() as tmp:
            event, output, summary = (Path(tmp) / name for name in ['event', 'output', 'summary'])
            event.write_text('{}')
            for item in [self.collect(), None]:
                output.write_text('')
                with patch.dict(os.environ, {'GITHUB_EVENT_PATH': str(event), 'GITHUB_EVENT_NAME': 'schedule',
                                             'GITHUB_OUTPUT': str(output), 'GITHUB_STEP_SUMMARY': str(summary)}), \
                        patch.object(revision, 'collect', return_value=item):
                    revision.main()
                values = dict(line.split('=', 1) for line in output.read_text().splitlines())
                self.assertEqual(values['eligible'], str(bool(item)).lower())
                self.assertEqual(json.loads(values['request']), item)
                if item:
                    for key in ['receipt', 'number', 'branch', 'head']:
                        self.assertEqual(values[key], str(item[key]))

    def test_no_stale_foreign_or_superseded_requests(self):
        for edit in [{'commit_id': 'b' * 40}, {'user': OWNER | {'login': 'reader'}},
                     {'state': 'APPROVED'}, {'state': 'COMMENTED'}, {'body': ''}]:
            self.assertIsNone(self.collect(reviews=[REVIEW | edit]))
        self.assertIsNone(self.collect(reviews=[REVIEW, REVIEW | {'id': 91, 'state': 'APPROVED'}]))
        stale_approval = REVIEW | {'id': 91, 'state': 'APPROVED', 'commit_id': 'b' * 40}
        self.assertIsNotNone(self.collect(reviews=[REVIEW, stale_approval]))
        self.assertIsNone(self.collect(pr=PR | {'head': PR['head'] | {'repo': None}}))

    def test_unedited_owner_comment_after_current_head_only(self):
        stamp = '2026-12-22T13:00:00Z'
        comment = {'user': OWNER, 'body': '/revise simpler', 'id': 4,
                   'issue_url': f'https://api.github.com/repos/{feedback.REPO}/issues/194',
                   'html_url': f'{feedback.REPO_URL}pull/194#issuecomment-4',
                   'created_at': stamp, 'updated_at': stamp}
        self.assertEqual(self.collect(reviews=[], comments=[comment])['kind'], 'comment')
        for edit in [{'updated_at': stamp.replace('13:', '14:')}, {'body': '/revise'},
                     {'created_at': '2026-12-21', 'updated_at': '2026-12-21'}, {'user': PR['user']}]:
            self.assertIsNone(self.collect(reviews=[], comments=[comment | edit]))


class WorkflowTests(unittest.TestCase):
    def test_recovery_binds_safe_outputs_and_claims_after_checkout(self):
        directory = ROOT / '.github/workflows'
        workflow = yaml.load((directory / 'pr-revision.lock.yml').read_text(), Loader=yaml.BaseLoader)
        self.assertIn('schedule', workflow['on'])
        self.assertIn('pr_number', workflow['on']['workflow_dispatch']['inputs'])
        self.assertEqual(workflow['concurrency']['group'], 'pr-revision')
        jobs = workflow['jobs']
        for job in ['agent', 'safe_outputs']:
            self.assertIn('revision-policy', jobs[job]['needs'])
        steps = jobs['agent']['steps']
        names = [step.get('name') for step in steps]
        claim = names.index('Record revision attempt before paid work')
        self.assertLess(names.index('Checkout PR branch'), claim)
        self.assertLess(names.index('Verify revision baseline'), claim)
        self.assertLess(claim, next(i for i, step in enumerate(steps) if step.get('id') == 'agentic_execution'))
        self.assertEqual(steps[claim]['with']['name'], '${{ needs.revision-policy.outputs.receipt }}')
        config, = (json.loads(step['env']['GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG'])
                   for step in jobs['safe_outputs']['steps']
                   if 'GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG' in step.get('env', {}))
        for action in ['push_to_pull_request_branch', 'add_comment']:
            self.assertEqual(config[action]['target'], '${{ needs.revision-policy.outputs.number }}')
            self.assertEqual(config[action]['max'], 1)
        self.assertNotIn('verso/passages.py', config['push_to_pull_request_branch']['allowed_files'])
        for name in ['pr-revision', 'reader-feedback']:
            source = (directory / f'{name}.md').read_text()
            self.assertIn('max-ai-credits: 160', source)
            self.assertNotIn('pull_request_target', source)
            self.assertNotIn('verso/passages.py', source.split('\n---\n')[0])


class LinkTests(unittest.TestCase):
    def test_render_only_changed_reader_units_and_include_historical_aliases(self):
        review_index.baseline_passages.cache_clear()
        self.addCleanup(review_index.baseline_passages.cache_clear)
        files = ['feedback/reviews/new.json', 'verso/PLBook/Ch04.lean']
        for path in files:
            with patch.object(review_index.subprocess, 'check_output', side_effect=['ancestor', path]):
                self.assertEqual(review_index.baseline_passages(path), {})

        def render(command, **kwargs):
            self.assertTrue(kwargs['check'])
            if '--run' in command:
                target = command[-1] / 'html-multi/chapter-04'
                target.mkdir(parents=True)
                (target / 'index.html').write_text(f'<p id="{OLD}" data-passage>Before</p>')

        git_results = ['ancestor', '\n'.join(files), '/build', 'before',
                       'feedback/reviews/old.json\nfeedback/reviews/other.json\nfeedback/reviews/README',
                       json.dumps({'target': f'ko/chapter-04/#{OLD}', 'previous_anchors': ['ch04-s1-p-old']}),
                       json.dumps({'target': 'chapter-01/#ch01-s1'})]
        with TemporaryDirectory() as tmp, patch.dict(os.environ, {'TRANSLATION_BASE': 'main'}), \
                patch.object(review_index, 'VERSO', Path(tmp)), \
                patch.object(review_index.subprocess, 'check_output', side_effect=git_results), \
                patch.object(review_index.subprocess, 'run', side_effect=render), \
                patch.object(review_index, 'update_pages') as update:
            (Path(tmp) / '.lake/build/lib/lean/PLBook').mkdir(parents=True)
            self.assertEqual(review_index.published_passages(4, review_index.DIRECTORY), {OLD, 'ch04-s1-p-old'})
            self.assertEqual(review_index.published_passages(1, review_index.DIRECTORY), set())
            update.assert_called_once()

    def test_old_address_must_survive_once_on_the_new_paragraph(self):
        page = f'<h2 id="ch04-progress">Progress</h2><p id="{NEW}" data-passage>New text</p>'
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            record = {'key': 'a' * 64, 'source_url': f'{feedback.REPO_URL}issues/192',
                      'target': f'ko/chapter-04/#{NEW}', 'disposition': 'change', 'contributor': None}
            for old in [[], ['ch04-progress'], [OLD, OLD], OLD, [OLD]]:
                (directory / (record['key'] + '.json')).write_text(json.dumps(record | {'previous_anchors': old}))
                for ko in [False, True]:
                    with patch.object(review_index, 'published_passages', create=True, return_value={OLD}):
                        if old != [OLD]:
                            with self.assertRaises(ValueError):
                                review_index.chapter_reviews(page, 4, ko, directory=directory)
                        else:
                            result, _ = review_index.chapter_reviews(page, 4, ko, directory=directory)
                            self.assertEqual(result.count(f'id="{OLD}" data-current-passage="{NEW}"'), 1)
