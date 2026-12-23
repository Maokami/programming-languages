"""Regression cases from the December reader queue and the dropped review on #194."""
import hashlib
import json
import os
import subprocess
import sys
import tarfile
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from urllib.request import urlopen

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
            ('Session: 01\nSession: 04', '', None),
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

    def test_only_site_metadata_can_override_other_units(self):
        bot = {'type': 'Bot', 'login': 'maokami-pl-reader-intake[bot]', 'id': 365092613}
        issue = self.issues[1] | {'title': ''}
        self.issues = [issue]
        for body in ['/chapter-01/ /chapter-04/', 'Session: 01\n/chapter-04/',
                     'Session: 04\nSession: 01', '/appendix-a3/ /chapter-04/']:
            with self.subTest(body=body):
                issue['body'] = body
                self.assertEqual(self.intake([self.pr])[:3], ('chapter_busy', 'false', []))
        issue.update(body='Session: 04\nSession: 01', user=bot)
        self.assertEqual(self.intake([self.pr])[2], [193])
        self.assertIsNone(feedback.feedback_unit({'title': '[Session 01]', 'body': '/chapter-04/'}))
        self.assertEqual(feedback.feedback_unit({'body': 'Session: a3\n/appendix-A3/'}), 'A3')

    def test_unknown_units_are_individual_proposals(self):
        self.issues = [issue | {'title': 'Question', 'body': 'Unknown'} for issue in self.issues]
        self.assertEqual(self.intake([])[2], [192])

    def test_approved_discussion_file_is_chapter_one(self):
        post = {'url': feedback.REPO_URL + 'discussions/1#discussioncomment-1'}
        with patch.object(feedback, 'pages', return_value=[]), \
                patch.object(feedback, 'api', return_value={'title': 'Chapter one'}), \
                patch.object(feedback, 'discussion_comments', return_value=[post]), \
                patch.object(feedback, 'approved_post', return_value=True):
            item, = feedback.collect_candidates()
            self.assertEqual(item['unit'], '01')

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
                self.assertIsNone(self.collect(name, event, comments=[response | {'body': item['receipt']}]))
                self.assertIsNotNone(self.collect(name, event, comments=[response | {'body': item['receipt'] + '0'}]))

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

    def test_direct_and_recovery_skip_requests_superseded_by_approval(self):
        stamp = '2026-12-22T13:00:00Z'
        comment = {'user': OWNER, 'body': '/revise simpler', 'id': 4,
                   'issue_url': f'https://api.github.com/repos/{feedback.REPO}/issues/194',
                   'html_url': f'{feedback.REPO_URL}pull/194#issuecomment-4',
                   'created_at': stamp, 'updated_at': stamp}
        approval = REVIEW | {'id': 91, 'state': 'APPROVED', 'submitted_at': '2026-12-22T13:15:00Z'}
        for name, event, reviews, comments in [
            ('pull_request_review', {'sender': OWNER, 'action': 'submitted', 'pull_request': PR,
                                     'review': REVIEW}, [REVIEW], []),
            ('issue_comment', {'sender': OWNER, 'action': 'created', 'comment': comment,
                               'issue': {'number': 194, 'pull_request': PR}}, [], [comment]),
        ]:
            for trigger in [name, 'schedule']:
                for edit, accepted in [({}, False), ({'commit_id': 'b' * 40}, True),
                                       ({'submitted_at': '2026-12-22T12:59:00Z'}, True),
                                       ({'user': {'type': 'User', 'login': 'other'}}, True)]:
                    with self.subTest(trigger=trigger, edit=edit, name=name):
                        item = self.collect(trigger, event, reviews=reviews + [approval | edit], comments=comments)
                        self.assertEqual(item is not None, accepted)

    def test_unedited_owner_comment_after_current_head_only(self):
        stamp = '2026-12-22T13:00:00Z'
        comment = {'user': OWNER, 'body': '/revise simpler', 'id': 4,
                   'issue_url': f'https://api.github.com/repos/{feedback.REPO}/issues/194',
                   'html_url': f'{feedback.REPO_URL}pull/194#issuecomment-4',
                   'created_at': stamp, 'updated_at': stamp}
        self.assertEqual(self.collect(reviews=[], comments=[comment])['kind'], 'comment')
        for suffix, accepted in [('5', True), (')', False), ('', False)]:
            reply = {'user': PR['user'], 'body': 'Done ' + comment['html_url'] + suffix}
            self.assertEqual(self.collect(reviews=[], comments=[comment, reply]) is not None, accepted)
        for edit in [{'updated_at': stamp.replace('13:', '14:')}, {'body': '/revise'},
                     {'created_at': '2026-12-21', 'updated_at': '2026-12-21'}, {'user': PR['user']}]:
            self.assertIsNone(self.collect(reviews=[], comments=[comment | edit]))


class WorkflowTests(unittest.TestCase):
    def test_recovery_binds_safe_outputs_and_claims_after_checkout(self):
        directory = ROOT / '.github/workflows'
        workflow = yaml.load((directory / 'pr-revision.lock.yml').read_text(), Loader=yaml.BaseLoader)
        self.assertIn('schedule', workflow['on'])
        self.assertIn('pr_number', workflow['on']['workflow_dispatch']['inputs'])
        self.assertIn("&& 'pr-revision' || format('pr-revision-ignored-{0}', github.run_id)",
                      workflow['concurrency']['group'])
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
            self.assertEqual(config[action]['target'], '${{ needs.revision-policy.outputs.pr_number }}')
            self.assertEqual(config[action]['max'], 1)
        publisher = config['push_to_pull_request_branch']
        self.assertNotIn('verso/passages.py', publisher['allowed_files'])
        self.assertEqual(publisher['patch_format'], 'bundle')
        self.assertIs(publisher['signed_commits'], False)
        names = [step.get('name') for step in jobs['safe_outputs']['steps']]
        self.assertLess(names.index('Checkout repository (gh-aw default)'), names.index('Bind revision push to the approved PR head'))
        self.assertLess(names.index('Bind revision push to the approved PR head'), names.index('Process Safe Outputs'))
        for name in ['pr-revision', 'reader-feedback']:
            source = (directory / f'{name}.md').read_text()
            self.assertIn('max-ai-credits: 240', source)
            self.assertNotIn('pull_request_target', source)
            self.assertNotIn('verso/passages.py', source.split('\n---\n')[0])


class PinnedActionsTests(unittest.TestCase):
    """Run the actual gh-aw v1.2.2 handlers, optionally from an offline tarball."""
    @classmethod
    def setUpClass(cls):
        sha = '53d0749e19424a918acd82b4d140264ce48f2f14'
        lock = (ROOT / '.github/workflows/pr-revision.lock.yml').read_text()
        if f'github/gh-aw-actions/setup@{sha}' not in lock:
            raise AssertionError('Refresh the gh-aw integration fixture with the workflow pin')
        cls.jobs = yaml.load(lock, Loader=yaml.BaseLoader)['jobs']
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        archive = Path(os.environ.get('GH_AW_ACTIONS_ARCHIVE', Path(tmp.name) / 'actions.tar.gz'))
        if not archive.exists():
            with urlopen(f'https://codeload.github.com/github/gh-aw-actions/tar.gz/{sha}', timeout=30) as response:
                archive.write_bytes(response.read())
        checksum = '4eca40d6cc9c6ea7e1651cc8f0bc06dae27a7a55f5790f366e4e7c20904b546d'
        if hashlib.sha256(archive.read_bytes()).hexdigest() != checksum:
            raise AssertionError('Unexpected gh-aw-actions archive')
        cls.setup = Path(tmp.name) / f'gh-aw-actions-{sha}/setup'
        with tarfile.open(archive) as tar:
            tar.extractall(tmp.name, members=(m for m in tar if m.isfile() and '/setup/' in m.name), filter='data')

    def test_comment_record_and_destination_on_recovery(self):
        def config(job, name):
            value, = (s['env'][name] for s in self.jobs[job]['steps'] if name in s.get('env', {}))
            return value.replace('${{ needs.revision-policy.outputs.pr_number }}', '194')

        script = """
            require('./shim.cjs');
            const assert = require('node:assert/strict');
            const server = {debug(){}, debugError(){}};
            const {config} = require('./safe_outputs_config.cjs').loadConfig(server);
            const {createHandlers} = require('./safe_outputs_handlers.cjs');
            const {resolveTarget, assertTargetAuthorizationInvariant} = require('./safe_output_helpers.cjs');
            const targetConfig = JSON.parse(process.env.GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG).add_comment.target;
            for (const item_number of [194, 195]) {
                const rows = [];
                const handlers = createHandlers(server, item => rows.push(item), config);
                const result = handlers.addCommentHandler({item_number, body: '본문 충돌로 수정을 중단했습니다.'});
                assert.deepEqual(rows.map(item => item.type), ['add_comment'], JSON.stringify(result));
                // A numeric policy overrides any agent-supplied destination at publication.
                const route = resolveTarget({targetConfig, item: rows[0], context: global.context,
                                             itemType: 'comment', supportsPR: true});
                assert.equal(route.success, true);
                assert.equal(route.number, 194);
                const gate = assertTargetAuthorizationInvariant({targetConfig, resolvedNumber: item_number,
                                                                 authorizedNumber: route.number, itemType: 'comment'});
                assert.equal(gate.success, item_number === 194);
            }
        """
        for name, event in [('schedule', {}), ('workflow_dispatch', {'inputs': {'pr_number': '194'}})]:
            with self.subTest(event=name), TemporaryDirectory() as tmp:
                path, data = Path(tmp) / 'config.json', Path(tmp) / 'event.json'
                path.write_text(config('agent', 'GH_AW_SAFE_OUTPUTS_CONFIG'))
                data.write_text(json.dumps(event))
                env = {'HOME': tmp, 'PATH': os.environ['PATH'], 'RUNNER_TEMP': tmp, 'GITHUB_WORKSPACE': tmp,
                       'GITHUB_REPOSITORY': feedback.REPO, 'GITHUB_EVENT_NAME': name, 'GITHUB_EVENT_PATH': str(data),
                       'GH_AW_SAFE_OUTPUTS_CONFIG_PATH': str(path),
                       'GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG': config('safe_outputs', 'GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG')}
                result = subprocess.run(['node', '-e', script], cwd=self.setup / 'js', env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_checkout_restore_merge_and_verify(self):
        steps = {s.get('name'): s.get('run') for s in self.jobs['agent']['steps']}
        for case in ['clean', 'conflict', 'added-tool', 'changed-tool', 'workflow', 'current']:
            conflict = case == 'conflict'
            with self.subTest(case=case), TemporaryDirectory() as tmp:
                repo = Path(tmp) / 'repo'
                repo.mkdir()
                env = os.environ | {'HOME': tmp, 'RUNNER_TEMP': tmp, 'GITHUB_WORKSPACE': str(repo),
                                    'GITHUB_REPOSITORY': feedback.REPO, 'GITHUB_ENV': tmp + '/env',
                                    'PR_NUMBER': '194', 'BRANCH': 'reader-194',
                                    'GH_AW_AGENT_FOLDERS': '.agents .claude .github',
                                    'GH_AW_AGENT_FILES': 'AGENTS.md CLAUDE.md'}

                def run(*args):
                    result = subprocess.run(args, env=env, cwd=repo, capture_output=True, text=True)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    return result.stdout.strip()

                actions = Path(tmp) / 'gh-aw/actions'
                actions.mkdir(parents=True)
                for op in ['save', 'restore']:
                    script = f'{op}_base_github_folders.sh'
                    source = (self.setup / 'sh' / script).read_text()
                    (actions / script).write_text(source.replace('/tmp/gh-aw/base', tmp + '/base'))
                run('git', 'init', '-b', 'main')
                run('git', 'config', 'user.name', 'Test')
                run('git', 'config', 'user.email', 'test@example.org')
                tools = ['scripts/verify.py', 'verso/review_index.py']
                chapter = 'verso/PLBook/Ch04.lean'
                for path in tools + [chapter, '.github/workflows/revision.yml', 'AGENTS.md']:
                    (repo / path).parent.mkdir(parents=True, exist_ok=True)
                    (repo / path).write_text('old\n')
                run('git', 'add', '.')
                run('git', 'commit', '-m', 'base')
                run('git', 'checkout', '-b', 'reader-194')
                (repo / chapter).write_text('requested\n')
                if case == 'added-tool':
                    (repo / 'scripts/shadow.py').write_text('raise SystemExit(17)\\n')
                    run('git', 'add', 'scripts/shadow.py')
                if case == 'changed-tool':
                    (repo / tools[1]).write_text('raise SystemExit(17)\\n')
                if case == 'workflow':
                    # A PR-side workflow edit is invalid even if it converges to main.
                    (repo / '.github/workflows/revision.yml').write_text('print("trusted")\n')
                run('git', 'commit', '-am', 'reader proposal')
                env['HEAD_SHA'] = run('git', 'rev-parse', 'HEAD')
                run('git', 'update-ref', 'refs/remotes/origin/reader-194', 'HEAD')
                run('git', 'checkout', 'main')
                if case == 'current':
                    run('git', 'update-ref', 'refs/remotes/origin/main', 'HEAD')
                for path in tools + ['.github/workflows/revision.yml', 'AGENTS.md']:
                    (repo / path).write_text('print("trusted")\n')
                if conflict:
                    (repo / chapter).write_text('main\n')
                run('git', 'commit', '-am', 'new main')
                if case != 'current':
                    run('git', 'update-ref', 'refs/remotes/origin/main', 'HEAD')
                run('bash', str(actions / 'save_base_github_folders.sh'))
                run('bash', '-eo', 'pipefail', '-c', steps['Pin recovery checkout to the validated PR head'])
                self.assertNotEqual(run('git', 'status', '--porcelain'), '')
                verify = ['bash', '-eo', 'pipefail', '-c', steps['Verify revision baseline']]
                if case in ['added-tool', 'changed-tool', 'workflow']:
                    result = subprocess.run(verify, cwd=repo, env=env, text=True, capture_output=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse((Path(tmp) / 'revision-head').exists())
                    continue
                run(*verify)
                if case == 'current':
                    self.assertEqual(run('git', 'status', '--porcelain'), '')
                    continue
                self.assertEqual(run('git', 'rev-parse', 'HEAD'), env['HEAD_SHA'])
                for path in tools:
                    self.assertEqual((repo / path).read_text(), 'print("trusted")\n')
                    self.assertEqual(run(sys.executable, path), 'trusted')
                self.assertEqual(run('git', 'rev-parse', 'MERGE_HEAD'), run('git', 'rev-parse', 'origin/main'))
                self.assertEqual(run('git', 'diff', '--name-only', '--diff-filter=U'), chapter if conflict else '')
                if not conflict:
                    run('git', 'commit', '-m', 'sync main')
                    self.assertEqual(run('git', 'diff', '--name-only', 'origin/main'), chapter)
                    self.assertEqual((repo / chapter).read_text(), 'requested\n')

    def test_bundle_protection_and_exact_head_lease(self):
        handler = next(step for step in self.jobs['safe_outputs']['steps'] if step.get('id') == 'process_safe_outputs')
        config = json.loads(handler['env']['GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG'])['push_to_pull_request_branch']
        guard = next(step['run'] for step in self.jobs['safe_outputs']['steps']
                     if step.get('name') == 'Bind revision push to the approved PR head')
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo, remote = root / 'repo', root / 'remote.git'
            repo.mkdir()
            def git(*args, **kwargs):
                return subprocess.check_output(['git', *args], cwd=repo, text=True, **kwargs).strip()

            git('init', '-q', '-b', 'main')
            git('config', 'user.name', 'Test')
            git('config', 'user.email', 'test@example.org')
            chapter = repo / 'verso/PLBook/Ch04.lean'
            chapter.parent.mkdir(parents=True)
            chapter.write_text('common\n')
            git('add', '.')
            git('commit', '-qm', 'common')
            git('switch', '-qc', 'reader-194')
            chapter.write_text('proposal\n')
            git('commit', '-qam', 'proposal')
            old = git('rev-parse', 'HEAD')
            git('switch', '-q', 'main')
            workflow = repo / '.github/workflows/build-pdfs.yml'
            workflow.parent.mkdir(parents=True)
            workflow.write_text('name: From main\n')
            for number in range(87):
                (repo / f'trusted-{number}.txt').write_text('main change\n')
            chapter.write_text('main\n')
            git('add', '.')
            git('commit', '-qm', 'main integration')
            git('init', '-q', '--bare', str(remote))
            git('remote', 'add', 'origin', str(remote))
            git('push', '-q', 'origin', 'main', 'reader-194')
            git('switch', '-q', 'reader-194')
            with self.assertRaises(subprocess.CalledProcessError):
                git('merge', '--no-commit', '--no-ff', 'main')
            chapter.write_text('resolved revision\n')
            git('commit', '-qam', 'preserve the reviewed branch and main parents')
            candidate = git('rev-parse', 'HEAD')
            bundle = root / 'revision.bundle'
            git('bundle', 'create', str(bundle), 'reader-194', '^'+old, '^main')
            git('reset', '--hard', old)
            git('fetch', '-q', str(bundle), 'refs/heads/reader-194:refs/bundles/revision')
            git('reset', '--hard', 'refs/bundles/revision')
            self.assertEqual(git('rev-parse', 'HEAD'), candidate)

            # Invoke the v1.2.2 validation functions against real Git objects.
            # This is the same pre-apply patch and file-history policy as bundle publication.
            check = """
                require('./shim.cjs');
                const assert = require('node:assert/strict');
                const {spawnSync} = require('node:child_process');
                const {resolveTrustedBaseTip, resolveBundleTrustedBase, getBundlePreApplyFiles,
                       getBundleValidationBase} = require('./push_to_pull_request_branch.cjs');
                const {checkFileProtection, checkFileProtectionPostApply} = require('./manifest_file_helpers.cjs');
                const config = JSON.parse(process.env.POLICY);
                const old = process.env.REVISION_HEAD;
                function git(args, opts = {}) {
                  return spawnSync('git', args, {cwd: process.env.TEST_REPO, encoding: 'utf8',
                    env: {...process.env, ...opts.env}});
                }
                const exec = {
                  execGitSyncResult: async (args, opts) => git(args, opts),
                  getExecOutput: async (_, args, opts) => git(args, opts)
                };
                async function validate() {
                  const tip = await resolveTrustedBaseTip(exec, {}, 'main');
                  assert.equal(tip, git(['rev-parse', 'main']).stdout.trim());
                  const base = await resolveBundleTrustedBase(exec, {}, old, 'HEAD', tip, {}, {}, false);
                  assert.equal(base, tip);
                  const {ref, conflictedFiles} = await getBundleValidationBase(exec, {}, old, 'HEAD', base);
                  const files = await getBundlePreApplyFiles(exec, {}, ref, 'HEAD', conflictedFiles);
                  const patch = git(['log', '--format=', '--patch', '--binary', '--no-ext-diff',
                    '--no-textconv', '--diff-merges=remerge', 'HEAD', '--not', old, tip]).stdout;
                  const history = git(['log', '--format=', '--name-only', '--no-renames',
                    '--diff-merges=remerge', '-z', 'HEAD', '--not', old, tip]).stdout.split('\\0').filter(Boolean);
                  const raw = git(['format-patch', '--stdout', old + '..HEAD']).stdout;
                  assert.equal(checkFileProtection(raw, config).action, 'deny');
                  assert.equal(checkFileProtection(patch, config).action, process.env.EXPECT);
                  assert.equal(checkFileProtectionPostApply([...files, ...history], config).action, process.env.EXPECT);
                  if (process.env.EXPECT === 'allow') assert.deepEqual(files, ['verso/PLBook/Ch04.lean']);
                }
                validate().catch(error => { console.error(error); process.exitCode = 1; });
            """
            response = root / 'pr.json'
            response.write_text(json.dumps({'state': 'open', 'base': {'ref': 'main'},
                                            'head': {'sha': old, 'ref': 'reader-194',
                                                     'repo': {'full_name': feedback.REPO}}}))
            gh = root / 'gh'
            gh.write_text('#!/bin/sh\ncat "$PR_RESPONSE"\n')
            gh.chmod(0o755)
            env = os.environ | {'PATH': tmp + os.pathsep + os.environ['PATH'], 'PR_RESPONSE': str(response),
                                'GITHUB_ENV': str(root / 'env'), 'RUNNER_TEMP': tmp, 'GITHUB_REPOSITORY': feedback.REPO,
                                'REVISION_HEAD': old, 'REVISION_BRANCH': 'reader-194', 'PR_NUMBER': '194',
                                'TEST_REPO': str(repo), 'POLICY': json.dumps(config)}
            subprocess.run(['node', '-e', check], cwd=self.setup / 'js', env=env | {'EXPECT': 'allow'}, check=True)
            workflow.write_text('name: Unapproved revision\n')
            git('commit', '-qam', 'workflow edit from candidate')
            subprocess.run(['node', '-e', check], cwd=self.setup / 'js', env=env | {'EXPECT': 'deny'}, check=True)
            git('reset', '--hard', candidate)
            subprocess.run(['bash', '-ec', guard], cwd=repo, env=env, check=True)
            push = """
                require('./shim.cjs');
                const {spawnSync} = require('node:child_process');
                global.exec = {getExecOutput: async (name, args, opts) => {
                  const ret = spawnSync(name, args, {...opts, encoding: 'utf8'});
                  return {exitCode: ret.status, stdout: ret.stdout, stderr: ret.stderr};
                }};
                require('./push_signed_commits.cjs').pushSignedCommits({
                  branch: 'reader-194', cwd: process.env.TEST_REPO, currentRepo: process.env.GITHUB_REPOSITORY,
                  signedCommits: false, requireExistingBranch: true
                }).catch(error => { console.error(error); process.exitCode = 1; });
            """
            subprocess.run(['node', '-e', push], cwd=self.setup / 'js', env=env, check=True)
            chapter.write_text('another edit\n')
            git('commit', '-qam', 'would fast-forward the advanced PR')
            stale = subprocess.run(['node', '-e', push], cwd=self.setup / 'js', env=env, capture_output=True)
            self.assertNotEqual(stale.returncode, 0)
            self.assertEqual(git('ls-remote', 'origin', 'refs/heads/reader-194').split()[0], candidate)


class LinkTests(unittest.TestCase):
    def test_english_only_edit_still_checks_published_ids_and_historical_aliases(self):
        review_index.baseline_passages.cache_clear()
        self.addCleanup(review_index.baseline_passages.cache_clear)
        files = ['feedback/reviews/new.json', 'verso/PLBook/Ch04.lean']
        with patch.object(review_index.subprocess, 'check_output', side_effect=['ancestor', files[0]]):
            self.assertEqual(review_index.baseline_passages('records-only'), {})

        def render(command, **kwargs):
            self.assertTrue(kwargs['check'])
            if '--run' in command:
                target = command[-1] / 'html-multi/chapter-04'
                target.mkdir(parents=True)
                (target / 'index.html').write_text(f'<p id="{OLD}" data-passage>Before</p>')

        git_results = ['ancestor', files[1], '/build', 'before',
                       f"raise AssertionError()\nPUBLISHED_ALIASES = {{'{OLD}': ('ch04-prior',)}}",
                       'feedback/reviews/old.json\nfeedback/reviews/other.json\nfeedback/reviews/README',
                       json.dumps({'target': f'ko/chapter-04/#{OLD}', 'previous_anchors': ['ch04-s1-p-old']}),
                       json.dumps({'target': 'chapter-01/#ch01-s1'})]
        with TemporaryDirectory() as tmp, patch.dict(os.environ, {'TRANSLATION_BASE': 'main'}), \
                patch.object(review_index, 'VERSO', Path(tmp)), \
                patch.object(review_index.subprocess, 'check_output', side_effect=git_results), \
                patch.object(review_index.subprocess, 'run', side_effect=render), \
                patch.object(review_index, 'update_pages') as update:
            (Path(tmp) / '.lake/build/lib/lean/PLBook').mkdir(parents=True)
            self.assertEqual(review_index.published_passages(4, review_index.DIRECTORY), {OLD, 'ch04-s1-p-old', 'ch04-prior'})
            self.assertEqual(review_index.published_passages(1, review_index.DIRECTORY), set())
            update.assert_called_once()
            with patch.object(review_index, 'load_records', return_value=[]):
                for ko in [False, True]:
                    for count in [0, 1, 2]:
                        page = (f'<p id="{NEW}" data-passage>After</p>'
                                f'<span id="ch04-prior" data-current-passage="{NEW}"></span>'
                                f'<span id="ch04-s1-p-old" data-current-passage="{NEW}"></span>'
                                + f'<span id="{OLD}" data-current-passage="{NEW}"></span>' * count)
                        if count == 1:
                            review_index.chapter_reviews(page, 4, ko)
                        else:
                            with self.assertRaisesRegex(ValueError, OLD):
                                review_index.chapter_reviews(page, 4, ko)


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
