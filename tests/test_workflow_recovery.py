"""Contracts at the Actions and Python boundaries for recovery."""
import base64
from fnmatch import fnmatchcase
import json
import os
import re
import shutil
from datetime import datetime, timedelta, timezone
from pathlib import Path
import subprocess
import sys
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import automation_reconcile as reconcile
import feedback_actions as feedback
import reader_feedback as reader
import pr_revision
import merge_translation as merge
import review_capacity as capacity
import translation_intake as intake


def workflow(name):
    return yaml.load((ROOT / '.github/workflows' / name).read_text(), Loader=yaml.BaseLoader)


class OptimizationWorkflowTests(unittest.TestCase):
    def test_generated_checkout_gates_precede_capacity_and_isolate_ignored_runs(self):
        for name, required in (
            ('reader-feedback', ('365092613', 'maokami-pl-reader-intake[bot]', "comment.user.type == 'User'")),
            ('pr-revision', ("review.state == 'changes_requested'", "contains(github.event.comment.body, '/revise')")),
        ):
            with self.subTest(name=name):
                compiled = workflow(f'{name}.lock.yml')
                steps = compiled['jobs']['pre_activation']['steps']
                checkout = next(step for step in steps if step.get('id') == 'source')
                self.assertIn("github.event_name == 'schedule'", checkout['if'])
                self.assertIn("github.event_name == 'workflow_dispatch'", checkout['if'])
                for fragment in required:
                    self.assertIn(fragment, checkout['if'])
                    self.assertIn(fragment, compiled['concurrency']['group'])
                self.assertIn(f'{name}-ignored-', compiled['concurrency']['group'])
                guarded = 'capacity' if name == 'reader-feedback' else 'request'
                step = next(step for step in steps if step.get('id') == guarded)
                self.assertEqual(step['if'], "steps.source.outcome == 'success'")

    def test_pdf_only_builds_from_path_filtered_sources_or_explicit_dispatch(self):
        pdf = workflow('build-pdfs.yml')
        self.assertEqual(set(pdf['on']), {'pull_request', 'push', 'workflow_dispatch'})
        paths = pdf['on']['pull_request']['paths']
        self.assertEqual(paths, pdf['on']['push']['paths'])
        print_entrypoint = 'verso/print_book.py'
        self.assertTrue((ROOT / print_entrypoint).is_file())
        for event in ('pull_request', 'push'):
            cfg = pdf['on'][event]
            self.assertIn('main', cfg['branches'])
            self.assertTrue(any(fnmatchcase(print_entrypoint, pattern) for pattern in cfg['paths']))
            self.assertFalse(any(fnmatchcase('scripts/print_book.py', pattern) for pattern in cfg['paths']))
        self.assertIn('.github/workflows/build-pdfs.yml', paths)
        self.assertTrue({'docs/**', '.github/**', 'scripts/reader_feedback.py'}.isdisjoint(paths))
        self.assertIn("github.event_name == 'pull_request'", pdf['concurrency']['cancel-in-progress'])
        self.assertIn("github.event_name != 'pull_request'", pdf['jobs']['release']['if'])

    def test_feedback_verification_shares_pages_cache_without_saving_from_prs(self):
        def cache_steps(file, job):
            return [s for s in workflow(file)['jobs'][job]['steps'] if 'actions/cache/restore@' in s.get('uses', '')]

        feedback = cache_steps('feedback-tests.yml', 'test')
        pages = cache_steps('pages.yml', 'book')
        self.assertEqual(len(feedback), 2)
        for test, publish in zip(feedback, pages):
            self.assertEqual(test['with']['path'], publish['with']['path'])
            self.assertEqual(test['with'].get('restore-keys'), publish['with'].get('restore-keys'))
        steps = workflow('feedback-tests.yml')['jobs']['test']['steps']
        self.assertFalse(any('actions/cache/save@' in s.get('uses', '') for s in steps))


class DetectionModelTests(unittest.TestCase):
    def test_ai_workflows_use_haiku_for_threat_detection(self):
        for name in ('korean-translation', 'maintenance-triage', 'pr-revision',
                     'reader-correction', 'reader-feedback', 'seminar-brief'):
            with self.subTest(workflow=name):
                steps = workflow(f'{name}.lock.yml')['jobs']['detection']['steps']
                execute, = (step for step in steps if step.get('id') == 'detection_agentic_execution')
                self.assertEqual(execute['env']['ANTHROPIC_MODEL'], 'haiku')


class IntakeTerminalTests(unittest.TestCase):
    def test_publication_handlers_use_trusted_intake_mode(self):
        cases = (
            ('reader-feedback', 'proposal-policy', 'proposal_allowed', 'create_pull_request',
             "${{ needs.proposal-policy.outputs.allowed != 'true' }}", 'scripts/reader_feedback.py'),
            ('seminar-brief', 'seminar-policy', 'mode', 'create_issue',
             "${{ needs.seminar-policy.outputs.mode != 'brief' }}", 'scripts/seminar_intake.py'),
        )
        for name, policy, output, handler, staged, script in cases:
            with self.subTest(workflow=name):
                jobs = workflow(f'{name}.lock.yml')['jobs']
                self.assertIn(policy, jobs['agent']['needs'])
                self.assertIn(policy, jobs['safe_outputs']['needs'])
                self.assertIn(f'needs.pre_activation.outputs.{output}', str(jobs[policy]['outputs']))
                self.assertTrue(any(script in step.get('run', '') for step in jobs['pre_activation']['steps']))
                config, = (json.loads(step['env']['GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG'])
                           for step in jobs['safe_outputs']['steps']
                           if 'GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG' in step.get('env', {}))
                self.assertEqual(config[handler]['staged'], staged)
                self.assertIn('noop', config)
                self.assertIn('report_incomplete', config)

    def test_reader_snapshot_upload_requires_selected_revisions(self):
        jobs = workflow('reader-feedback.lock.yml')['jobs']
        upload, = (step for step in jobs['pre_activation']['steps']
                   if step.get('name') == 'Upload feedback intake snapshot')
        self.assertEqual(upload['if'], "steps.intake.outputs.mode == 'proposal'")
        self.assertEqual(upload['with']['if-no-files-found'], 'error')

    def test_reader_label_writes_depend_on_trusted_mode(self):
        jobs = workflow('reader-feedback.lock.yml')['jobs']
        config, = (json.loads(step['env']['GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG'])
                   for step in jobs['safe_outputs']['steps']
                   if 'GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG' in step.get('env', {}))
        for op in ('add_labels', 'remove_labels'):
            self.assertEqual(config[op]['staged'], "${{ needs.proposal-policy.outputs.mode != 'proposal' }}")

    def test_policy_and_downstream_jobs_skip_when_intake_does_not_run(self):
        cases = (
            ('reader-feedback', 'proposal-policy', "needs.pre_activation.outputs.eligible == 'true'"),
            ('seminar-brief', 'seminar-policy', "needs.pre_activation.outputs.mode == 'brief' || "
             "needs.pre_activation.outputs.mode == 'incomplete'"),
        )
        for name, policy, condition in cases:
            with self.subTest(workflow=name):
                jobs = workflow(f'{name}.lock.yml')['jobs']
                self.assertEqual(jobs[policy]['needs'], 'pre_activation')
                self.assertEqual(jobs[policy]['if'].strip(), condition)
                self.assertIn(policy, jobs['activation']['needs'])
                self.assertIn(f'({condition})', jobs['activation']['if'])
                self.assertIn('activation', jobs['agent']['needs'])
                self.assertEqual(jobs['agent']['if'], "needs.activation.outputs.daily_ai_credits_exceeded != 'true'")
                self.assertIn('agent', jobs['safe_outputs']['needs'])
                self.assertEqual(jobs['safe_outputs']['if'],
                                 "(!cancelled()) && needs.agent.result != 'skipped' && needs.detection.result == 'success'")
                self.assertIn('agent', jobs['conclusion']['needs'])
                self.assertIn('activation', jobs['conclusion']['needs'])
                self.assertEqual(jobs['conclusion']['if'].strip(), (
                    "always() && (needs.agent.result != 'skipped' || needs.activation.result == 'failure' || "
                    "needs.activation.outputs.lockdown_check_failed == 'true' || "
                    "needs.activation.outputs.oauth_token_check_failed == 'true' || "
                    "needs.activation.outputs.stale_lock_file_failed == 'true' || "
                    "needs.activation.outputs.secret_verification_result == 'failed' || "
                    "needs.activation.outputs.daily_ai_credits_exceeded == 'true' || "
                    "needs.activation.outputs.daily_ai_credits_guardrail_status == 'structural_error' || "
                    "needs.activation.outputs.daily_ai_credits_guardrail_status == 'transient_error')"
                ))

    def test_seminar_agent_has_no_reader_issue_or_discussion_tools(self):
        source = workflow_frontmatter('seminar-brief')
        self.assertEqual(source['tools']['github']['min-integrity'], 'approved')
        self.assertEqual(source['tools']['github']['toolsets'], ['repos'])
        self.assertEqual(source['permissions'], {'contents': 'read'})


def workflow_frontmatter(name):
    text = (ROOT / '.github/workflows' / f'{name}.md').read_text()
    return yaml.load(text.split('---', 2)[1], Loader=yaml.BaseLoader)


APP = 'maokami-pl-textbook[bot]'
ACTIONS = 'github-actions[bot]'
PIN = 'actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510'


def reads_app_private_key(node):
    if isinstance(node, dict):
        return node.get('secrets') == 'inherit' or any(reads_app_private_key(value) for value in node.values())
    if isinstance(node, list):
        return any(reads_app_private_key(value) for value in node)
    return bool(re.search(
        r"""\bsecrets\s*(?:\.\s*TEXTBOOK_APP_PRIVATE_KEY\b|\[\s*['"]TEXTBOOK_APP_PRIVATE_KEY['"]\s*\])"""
        r"|\btoJSON\s*\(\s*secrets\s*\)", node, re.IGNORECASE))


class AppTokenTests(unittest.TestCase):
    def setUp(self):
        # The hourly schedule may request merge recovery (test_automation_reconcile.MergeWakeupTests).
        wakeup = patch.dict(os.environ, GITHUB_EVENT_NAME='schedule')
        wakeup.start()
        self.addCleanup(wakeup.stop)

    def test_app_identity_before_write(self):
        for file, name in [('translation-merge.yml', 'merge'), ('maintenance-dispatch.yml', 'dispatch')]:
            with self.subTest(workflow=file):
                steps = workflow(file)['jobs'][name]['steps']
                mint = next(i for i, step in enumerate(steps) if step.get('id') == 'app')
                self.assertEqual(len(steps[mint + 1:]), 2, 'expected identity check before the write')
                guard, write = steps[mint + 1:]
                self.assertEqual(guard['if'], "steps.app.outcome == 'success'")
                self.assertNotIn('continue-on-error', guard)
                self.assertNotIn('if', write)  # A failed guard skips the write via implicit success().
                self.assertEqual(guard['env']['APP_SLUG'], '${{ steps.app.outputs.app-slug }}')
                trusted, = reader.AUTOMATION_LOGINS - {ACTIONS}
                for slug in (trusted.removesuffix('[bot]'), 'maokami-pl-book', ''):
                    result = subprocess.run(['bash', '-ec', guard['run']], env={'APP_SLUG': slug},
                                            capture_output=True, text=True)
                    self.assertEqual(result.returncode == 0, slug + '[bot]' == trusted)

    def test_app_cannot_issue_recovery_receipts_or_verification_status(self):
        self.assertFalse(reconcile.bot_dispatch({'event': 'workflow_dispatch', 'actor': {'login': APP}}))
        status = {'context': 'Textbook verification', 'state': 'success', 'creator': {'login': APP}}
        self.assertIsNone(merge.verified_status([status]))

    def proposal(self, login):
        return {'number': 9, 'state': 'open', 'user': {'login': login}, 'updated_at': '2025-01-01T00:00:00Z',
                'title': '[Korean translation] Test', 'labels': [{'name': reader.LABEL}],
                'head': {'ref': 'chapter', 'sha': 'head', 'repo': {'full_name': reader.REPO}},
                'base': {'ref': reconcile.BASE, 'sha': 'base'}}

    def test_author_boundaries(self):
        key = 'e' * 64
        for login in (APP, ACTIONS, 'x[bot]'):
            with self.subTest(login=login):
                trusted = login in (APP, ACTIONS)
                pr = self.proposal(login)
                pr['body'] = f'<!-- reader-feedback: {key} --> <!-- reader-source: issue:9 -->'
                self.assertEqual(reader.trusted_proposal(pr), trusted)
                self.assertEqual(intake.trusted_translation(pr), trusted)
                self.assertEqual(pr_revision.supported(pr), trusted)
                issue = dict(pr, body='<!-- gh-aw-workflow-id: korean-translation -->')
                self.assertEqual(intake.translation_blocker(issue), trusted)
                self.assertEqual(feedback.sources(pr, []), [('issue', '9')] if trusted else [])
                # Human trust can admit this PR independently of the automation-only marker gate.
                with patch.object(reader, 'proposal_records', return_value=[]):
                    self.assertEqual(reader.pending([{'key': key}], [dict(pr, merged_at='today')]),
                                     [] if trusted else [{'key': key}])
                with patch.object(reconcile, 'api', return_value={'statuses': []}):
                    self.assertEqual(reconcile.needs_followup([dict(pr, merged_at='today')], [],
                                     datetime.now(timezone.utc), 'base'), trusted)

    def test_opened_translation_verification(self):
        for login in (APP, ACTIONS, 'x[bot]'):
            for running in (False, True):
                pr = self.proposal(login)
                pr['author_association'] = 'COLLABORATOR'
                pending = {'context': 'Textbook verification', 'state': 'pending',
                           'target_url': f'https://github.com/{reader.REPO}/actions/runs/123'}
                selected = login != 'x[bot]' and not running
                def api(path, data=None):
                    if path.endswith('/pulls/9'):
                        return pr
                    if path.endswith('/status'):
                        return {'statuses': [pending] if running else []}
                    if path.endswith('/runs/123'):
                        return {'status': 'in_progress'}
                    self.assertTrue(path.endswith('/statuses/head'))
                    self.assertEqual(data['state'], 'pending')
                with self.subTest(login=login, running=running), TemporaryDirectory() as tmp:
                    event, out = Path(tmp)/'event', Path(tmp)/'out'
                    # PR activity: pr_event names the PR; the event payload is the producer run.
                    event.write_text(json.dumps({'workflow_run': {'name': 'PR activity', 'path': '.github/workflows/pr-activity.yml',
                                                                  'event': 'pull_request', 'head_sha': 'head'}}))
                    with patch.object(feedback, 'notify'), patch.dict(os.environ, GITHUB_EVENT_NAME='workflow_run', GITHUB_EVENT_PATH=str(event),
                                    GITHUB_OUTPUT=str(out), GITHUB_RUN_ID='123', PR_NUMBER='9'), patch.object(feedback, 'api', side_effect=api) as calls:
                        feedback.main()
                    matrix = json.loads(out.read_text().splitlines()[0].removeprefix('matrix='))['include']
                    self.assertEqual(matrix, [{'number': 9, 'sha': 'head', 'base': 'base'}] if selected else [])
                    self.assertEqual(sum(len(c.args) == 2 for c in calls.call_args_list), int(selected))

    def test_recovery_scans_only_automation_heads(self):
        head = {'sha': 'base', 'commit': {'committer': {'date': '2025-01-01T00:00:00Z'}}}
        prs = [self.proposal(login) for login in (APP, ACTIONS, 'x[bot]')]
        with patch.object(reconcile, 'api', return_value=head), patch.object(reconcile, 'pages', return_value=prs), patch.object(
                reconcile, 'history', return_value=[]), patch.object(reconcile, 'needs_pages', return_value=False), patch.object(
                reconcile, 'needs_translation', return_value=False), patch.object(reconcile, 'needs_followup', return_value=False) as follow, patch.dict(
                os.environ, TEXTBOOK_AI_MODE='off'):
            list(reconcile.plan())
        self.assertEqual(follow.call_args.args[0], prs[:2])

    def test_indirect_key_access(self):
        for expr in ("secrets['TEXTBOOK_APP_PRIVATE_KEY']", 'secrets["TEXTBOOK_APP_PRIVATE_KEY"]', 'toJSON(secrets)'):
            with self.subTest(expression=expr):
                self.assertTrue(reads_app_private_key({'steps': [{'env': {'VALUE': '${{ ' + expr + ' }}'}}]}))
        self.assertTrue(reads_app_private_key({'secrets': 'inherit'}))
        self.assertFalse(reads_app_private_key({'secrets': {'other': '${{ secrets.OTHER }}'}}))

    def test_token_scope(self):
        allowed = {('reader-feedback.lock.yml', 'safe_outputs'), (reconcile.TRANSLATE, 'safe_outputs'),
                   ('translation-merge.yml', 'merge'), ('maintenance-dispatch.yml', 'dispatch')}
        found = set()
        for path in (ROOT / '.github/workflows').glob('*.yml'):
            document = workflow(path.name)
            jobs = document.pop('jobs')
            self.assertFalse(reads_app_private_key(document), path.name)
            for name, job in jobs.items():
                if reads_app_private_key(job):
                    self.assertIn((path.name, name), allowed)
                    found.add((path.name, name))
                    for step in job['steps']:
                        if 'actions/checkout@' in step.get('uses', ''):
                            ref = step.get('with', {}).get('ref', '')
                            self.assertNotRegex(ref, 'matrix|pull_request.*head')
        self.assertEqual(found, allowed)

    def test_workflow_tokens(self):
        for file, name, permission in [('translation-merge.yml', 'merge', 'contents'),
                                      ('maintenance-dispatch.yml', 'dispatch', 'actions')]:
            job = workflow(file)['jobs'][name]
            step = next(s for s in job['steps'] if s.get('id') == 'app')
            config = next(s for s in job['steps'] if s.get('id') == 'app_config')
            self.assertEqual(config['env']['CONFIGURED'],
                             "${{ vars.TEXTBOOK_APP_CLIENT_ID != '' && secrets.TEXTBOOK_APP_PRIVATE_KEY != '' }}")
            self.assertEqual(step['uses'], PIN)
            self.assertNotIn('continue-on-error', step)
            self.assertEqual(step['with'], {'client-id': '${{ vars.TEXTBOOK_APP_CLIENT_ID }}',
                'private-key': '${{ secrets.TEXTBOOK_APP_PRIVATE_KEY }}', 'owner': '${{ github.repository_owner }}',
                'repositories': '${{ github.event.repository.name }}', f'permission-{permission}': 'write'})
            self.assertEqual(step['if'], "steps.app_config.outputs.configured == 'true'")
        jobs = workflow('translation-merge.yml')['jobs']
        self.assertEqual(jobs['follow_up']['if'], "!cancelled() && needs.merge.result == 'success' && "
                         "needs.merge.outputs.merged == 'true' && needs.merge.outputs.token_source != 'app'")
        self.assertEqual(jobs['merge']['outputs']['token_source'], '${{ steps.merge.outputs.token_source }}')
        self.assertEqual(jobs['merge']['steps'][-1]['env'], {'GH_TOKEN': '${{ github.token }}',
                         'MERGE_GH_TOKEN': '${{ steps.app.outputs.token }}'})
        self.assertEqual(workflow('maintenance-dispatch.yml')['jobs']['dispatch']['steps'][-1]['env']['GH_TOKEN'],
                         '${{ steps.app.outputs.token || github.token }}')

    def test_app_login_and_handlers(self):
        self.assertEqual(reader.AUTOMATION_LOGINS, {APP, ACTIONS})
        directory = ROOT / '.github/workflows'
        frontmatter = (directory / 'korean-translation.md').read_text().split('---', 2)[1]
        self.assertEqual(yaml.load(frontmatter, Loader=yaml.BaseLoader)['on']['bots'], [ACTIONS, APP])
        self.assertIn(f'authored by {ACTIONS} or {APP}', (directory / 'pr-revision.md').read_text())
        self.assertIn(f'`{APP}`', (ROOT / 'docs/feedback-maintenance.ko.md').read_text())
        expr = workflow('translation-review.yml')['jobs']['notify']['if']
        self.assertIn(f"(github.event.pull_request.user.login == '{ACTIONS}' || github.event.pull_request.user.login == '{APP}')", expr)
        # Privileged PR follow-ups read no pull_request payload. The scripts re-read
        # the author from the API (trusted_translation, merge_translation.py).
        for file, job in [('translation-merge.yml', 'merge'), (reconcile.FOLLOWUP, 'plan')]:
            self.assertNotIn('github.event.pull_request', workflow(file)['jobs'][job]['if'])
        for file in (reconcile.TRANSLATE, 'reader-feedback.lock.yml'):
            jobs = workflow(file)['jobs']
            steps = jobs['safe_outputs']['steps']
            self.assertFalse(any(s.get('id') == 'safe-outputs-app-token' for s in steps))
            self.assertFalse(any(PIN in str(s) for s in jobs['conclusion']['steps']))
            handler = next(s for s in steps if s.get('id') == 'process_safe_outputs')
            config = json.loads(handler['env']['GH_AW_SAFE_OUTPUTS_HANDLER_CONFIG'])
            self.assertEqual(config['create_pull_request']['github-token'],
                             '${{ steps.create-pull-request-app-token.outputs.token }}')
            mint = next(s for s in steps if s.get('id') == 'create-pull-request-app-token')
            self.assertEqual(mint['uses'], PIN)
            self.assertEqual({k: v for k, v in mint['with'].items() if k.startswith('permission-')},
                             {'permission-contents': 'write', 'permission-pull-requests': 'write'})
            self.assertNotIn('continue-on-error', mint)
            self.assertEqual(mint['if'], "${{ vars.TEXTBOOK_APP_CLIENT_ID != '' && env.GH_AW_IGNORE_IF_MISSING_PRIVATE_KEY != '' }}")



class WorkflowRecoveryTests(unittest.TestCase):
    def setUp(self):
        # The hourly schedule may request merge recovery (test_automation_reconcile.MergeWakeupTests).
        wakeup = patch.dict(os.environ, GITHUB_EVENT_NAME='schedule')
        wakeup.start()
        self.addCleanup(wakeup.stop)

    def test_malformed_translation_history_holds_automatic_review(self):
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'head', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
               'GITHUB_ACTOR': 'github-actions[bot]'}
        with patch.object(capacity, 'api', return_value={}):
            self.assertEqual(capacity.hold_reason('korean-translation', env, datetime.now(timezone.utc)),
                             capacity.HISTORY_UNAVAILABLE)

    def test_merge_uses_proposed_terminology_and_current_base_chapter(self):
        # Independent base, ancestor and proposal. A real manuscript can add
        # or remove any glossary row without changing this oracle.
        table = ':::table +header\n*\n  * English\n  * Korean\n  * Meaning\n  * Source\n'
        ancestor = table + ':::\n'
        row = '*\n  * premise\n  * 전제\n  * Premise.\n  * Session 1\n'
        proposal = table + row + ':::\n'
        glossary = 'verso/PLBook/Glossary.lean'
        chapter = 'verso/PLBook/Translations/Ch03.lean'
        pr = {'draft': False, 'number': 49, 'title': '[Korean translation] Ch03', 'user': {'login': 'github-actions[bot]'},
              'head': {'repo': {'full_name': merge.REPO}, 'sha': 'prhead'}, 'base': {'ref': reconcile.BASE}}
        files = [{'filename': chapter, 'status': 'added', 'sha': 'chapter'},
                 {'filename': glossary, 'status': 'modified', 'sha': 'terms'}]
        status = {'context': 'Textbook verification', 'state': 'success', 'creator': {'login': 'github-actions[bot]'}}
        with TemporaryDirectory() as tmp:
            data = Path(tmp)
            (data / 'PLBook').mkdir()
            shutil.copy(ROOT / 'verso/translation.py', data / 'translation.py')
            source = data / 'PLBook/Ch03.lean'
            source.write_text('A premise.')
            (data / 'term-evidence.json').write_text('{}')
            vocab = data / 'PLBook/Glossary.lean'
            vocab.write_text(proposal)
            header = subprocess.check_output([sys.executable, str(data / 'translation.py'), '--chapter', '3'], text=True)
            sha = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
            def response(path):
                if '/git/ref/' in path:
                    return {'object': {'sha': sha}}
                if '/compare/' in path:
                    self.assertTrue(path.endswith(f'{sha}...prhead'))
                    return {'merge_base_commit': {'sha': 'ancestor'}}
                if '/commits/' in path:  # The stale GitHub merge ref must be irrelevant.
                    return {'sha': 'stale', 'parents': [{'sha': 'previous-base'}, {'sha': 'prhead'}]}
                if '/contents/' + glossary in path:
                    content = {'prhead': proposed_data, 'ancestor': ancestor}[path.split('?ref=')[1]]
                elif '/Translations/Ch03.lean' in path or path.endswith('/git/blobs/chapter'):
                    content = revision
                else:
                    self.fail(path)
                return {'content': base64.b64encode(content.encode()).decode(), 'size': len(content.encode()),
                        'encoding': 'base64'}
            runner = subprocess.run
            writes = []
            def capture(cmd, *args, **kwargs):
                if cmd[:2] == ['gh', 'api']:
                    writes.append(cmd)
                    return
                return runner(cmd, *args, **kwargs)
            for label, base_terms, english, revision, proposed_data, expected in (
                    ('old merge ref', ancestor, 'A premise.', header, proposal, True),
                    ('independent base glossary edit', 'Base note.\n' + ancestor, 'A premise.', header, proposal, True),
                    ('CRLF', ancestor, 'A premise.', header.replace('\n', '\r\n'), proposal, True),
                    ('base English changed', ancestor, 'New premise.', header, proposal, False),
                    ('base terminology changed', ancestor, 'A premise.', header, proposal, False),
                    ('term header changed', ancestor, 'A premise.', header.replace(header.splitlines()[1],
                     '-- Terminology SHA-256: ' + '0'*64), proposal, False),
                    ('oversize', ancestor, 'A premise.', header, proposal + ' '*300000, False),
                    ('conflicting glossary', proposal.replace('전제', '충돌'), 'A premise.', header, proposal, False)):
                vocab.write_text(base_terms)
                source.write_text(english)
                (data / 'term-evidence.json').write_text('{"premise":{"forbidden":["x"]}}' if label == 'base terminology changed' else '{}')
                writes.clear()
                with self.subTest(case=label), patch.object(intake, 'ROOT', data), patch.object(intake, 'chapter_paths', return_value=(source, None)), patch.object(
                        merge, 'pages', side_effect=[[pr], [], files, [status]]), patch.object(merge, 'owner_approved', return_value=True), patch.object(
                        intake, 'api', side_effect=response), patch.object(merge, 'api', side_effect=response), patch.object(subprocess, 'run', side_effect=capture):
                    self.assertEqual(merge.merge_one(), expected)
                    self.assertEqual(bool(writes), expected)

    def test_record_step_outputs_verified_only_for_a_successful_build(self):
        job = workflow('reader-feedback-followup.yml')['jobs']['status']
        self.assertEqual(job['outputs']['verified'], '${{ steps.record.outputs.verified }}')
        script = next(step['run'] for step in job['steps'] if step.get('id') == 'record')
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            gh = root / 'gh'
            gh.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > gh-args\n')
            gh.chmod(0o755)
            output = root / 'output'
            result = root / 'result' / 'book-result.txt'
            result.parent.mkdir()
            for artifact, state, verified in ((None, 'failure', ''), ('failure', 'failure', ''),
                                               ('success', 'success', 'verified=true\n')):
                with self.subTest(artifact=artifact):
                    if artifact is not None:
                        result.write_text(artifact)
                    output.write_text('')
                    subprocess.run(['bash', '-ec', script], cwd=root, check=True, env=dict(
                        os.environ, PATH=tmp + os.pathsep + os.environ['PATH'], GITHUB_OUTPUT=str(output),
                        HEAD_SHA='a' * 40, GITHUB_REPOSITORY=merge.REPO, GITHUB_RUN_ID='42'))
                    self.assertIn(f'state={state}', (root / 'gh-args').read_text().splitlines())
                    self.assertEqual(output.read_text(), verified)

    def test_bot_verification_wakes_merge_after_status(self):
        job = workflow('reader-feedback-followup.yml')['jobs'].get('wake_merge', {})
        self.assertEqual(job.get('needs'), 'status')
        self.assertIn("github.actor == 'github-actions[bot]'", job['if'])
        self.assertEqual(job['permissions'], {'actions': 'write'})
        self.assertIn('!cancelled()', job['if'])
        self.assertIn("needs.status.outputs.verified == 'true'", job['if'])
        self.assertIn('!github.event.inputs.pull_request', job['if'])
        self.assertIn("needs.status.result == 'success'", job['if'])
        self.assertIn('workflow_dispatch', workflow('translation-merge.yml')['on'])
        with TemporaryDirectory() as tmp:
            gh = Path(tmp, 'gh')
            gh.write_text('#!/bin/sh\nprintf "%s\n" "$@" > "$SAVED_ARGS"\n')
            gh.chmod(0o755)
            args = Path(tmp, 'args')
            subprocess.run(['bash', '-ec', job['steps'][0]['run']], check=True, env=dict(
                os.environ, PATH=tmp + os.pathsep + os.environ['PATH'], SAVED_ARGS=str(args), GITHUB_REPOSITORY=merge.REPO))
            self.assertEqual(args.read_text().splitlines(), ['workflow', 'run', 'translation-merge.yml', '--repo', merge.REPO, '--ref', reconcile.BASE])

    def test_privileged_workflow_configuration(self):
        refresh = workflow('maintenance-status.yml')
        job = refresh['jobs']['reconcile']
        self.assertIn('TEXTBOOK_AI_MODE', job['steps'][-1]['env'])
        self.assertEqual(job['permissions'], {'actions': 'write', 'contents': 'read', 'issues': 'read', 'deployments': 'read',
                                              'pull-requests': 'read', 'statuses': 'read'})
        self.assertEqual(job['steps'][0]['with']['ref'], reconcile.BASE)
        self.assertEqual(job['steps'][0]['with']['fetch-depth'], '0')
        self.assertEqual(job['steps'][0]['with']['persist-credentials'], 'false')
        self.assertIn('vars.RECONCILE_DRY_RUN', job['steps'][-1]['env']['RECONCILE_DRY_RUN'])
        self.assertIn('inputs.dry_run', job['steps'][-1]['env']['RECONCILE_DRY_RUN'])
        self.assertEqual(job['steps'][-1]['run'], 'python3 scripts/automation_reconcile.py')
        self.assertEqual(refresh['on']['discussion_comment']['types'], ['created', 'edited', 'deleted'])
        self.assertIn('category_changed', refresh['on']['discussion']['types'])
        self.assertIn('deleted', refresh['on']['discussion']['types'])
        self.assertIn("github.event.workflow_run.conclusion != 'cancelled'", refresh['jobs']['refresh']['if'])
        self.assertEqual(job['if'], "github.event_name == 'schedule' || github.event_name == 'workflow_dispatch'")
        self.assertEqual(refresh['jobs']['refresh']['permissions']['discussions'], 'read')
        self.assertEqual(refresh['on']['workflow_dispatch']['inputs']['dry_run']['default'], 'true')
        pages = workflow('pages.yml')
        self.assertEqual(pages['concurrency'], {'group': 'pages-publish-${{ github.ref }}', 'cancel-in-progress': 'false'})
        self.assertEqual(pages['jobs']['chain']['needs'], 'verify')
        self.assertEqual(
            pages['jobs']['chain']['if'],
            "success() && github.actor == 'github-actions[bot]'",
        )
        self.assertEqual(pages['jobs']['chain']['permissions'], {'actions': 'write'})
        self.assertIn('published_sha=', pages['jobs']['chain']['steps'][0]['run'])
        follow = workflow(reconcile.FOLLOWUP)
        inputs = follow['on']['workflow_dispatch']['inputs']
        self.assertEqual(inputs['retry_failed']['default'], 'true')
        self.assertEqual(inputs['published_sha']['type'], 'string')
        self.assertIn('Recover missing textbook verification', follow['run-name'])
        matrix = workflow('translation-merge.yml')['jobs']['follow_up']['strategy']['matrix']['workflow']
        self.assertEqual(set(matrix), {'pages.yml', 'build-pdfs.yml', 'korean-translation.lock.yml', 'maintenance-triage.lock.yml'})
        self.assertEqual(follow['jobs']['plan']['permissions']['deployments'], 'read')

    def test_seminar_completion_wakes_maintenance_status(self):
        seminar = workflow('seminar-brief.lock.yml')['name']
        self.assertEqual(workflow('maintenance-status.yml')['on'], {
            'discussion': {'types': ['created', 'edited', 'answered', 'unanswered', 'category_changed', 'deleted']},
            'discussion_comment': {'types': ['created', 'edited', 'deleted']},
            'issues': {'types': ['opened', 'edited', 'reopened', 'closed', 'labeled', 'unlabeled']},
            'issue_comment': {'types': ['created', 'edited', 'deleted']},
            'workflow_run': {
                'workflows': ['PR activity', 'Publish textbook', 'Reader feedback checks and decisions', 'Feedback automation tests',
                              'Continuous issue and PR triage',
                              seminar],
                'types': ['completed'],
            },
            'schedule': [{'cron': '43 * * * *'}],
            'workflow_dispatch': {'inputs': {'dry_run': {
                'description': 'Preview reconciliation decisions', 'type': 'boolean', 'default': 'true',
            }}},
        })

    def test_r4_checks_latest_run_and_repeats_intake(self):
        now = datetime.now(timezone.utc).isoformat()
        run = {'id': 46928217536, 'head_sha': 'head', 'status': 'completed', 'conclusion': 'failure', 'created_at': now,
               'run_attempt': 1, 'actor': {'login': 'github-actions[bot]'}, 'event': 'workflow_dispatch'}
        model = dict(run, id=1234)
        workflow_name = 'maintenance-triage.lock.yml'
        def jobs(path):
            step = 'Execute agent' if '/1234/' in path else 'Download container images'
            return {'jobs': [{'name': 'agent', 'conclusion': 'failure', 'steps': [{'name': step, 'conclusion': 'failure'}]}]}
        for mode, recent, expected in [('manual', [run], []), ('auto', [model, run], []), ('auto', [dict(run, head_sha='old')], []),
                                      ('auto', [dict(run, actor={'login': 'editor'})], []), ('auto', [dict(run, event='pull_request')], []),
                                      ('auto', [dict(run, actor={'login': 'renovate[bot]'})], []),
                                      ('auto', [dict(run, actor={'login': APP}, event='pull_request')], []),
                                      ('auto', [dict(run, actor={'login': APP}, run_attempt=2)], []),
                                      ('auto', [dict(run, actor={'login': APP})], [('rerun', run['id'])]),
                                      ('auto', [dict(run, created_at='2000-01-01T00:00:00Z')], []),
                                      ('auto', [dict(run, status='queued', conclusion=None), run], []),
                                      ('auto', [run, dict(run, id=88)], [('rerun', run['id'])])]:
            with self.subTest(mode=mode, recent=recent), patch.dict(reconcile.os.environ, {'TEXTBOOK_AI_MODE': mode}), patch.object(
                    reconcile, 'api', return_value={'sha': 'head', 'commit': {'committer': {'date': now}}}), patch.object(
                    reconcile, 'pages', return_value=[]), patch.object(reconcile, 'needs_pages', return_value=False), patch.object(
                    reconcile, 'needs_translation', return_value=False), patch.object(capacity, 'api', side_effect=jobs), patch.object(
                    reconcile, 'history', side_effect=lambda name, *a: recent if name == workflow_name else []):
                self.assertEqual(list(reconcile.plan()), expected)

    def test_terminal_pages_failure_is_not_publication(self):
        now = datetime.now(timezone.utc)
        head = {'sha': 'head', 'commit': {'committer': {'date': '2020-01-01T00:00:00Z'}}}
        run = {'status': 'completed', 'head_sha': 'head', 'event': 'workflow_dispatch', 'actor': {'login': 'github-actions[bot]'}}
        with patch.object(reconcile, 'published_head', return_value='old'), patch.object(reconcile, 'api', return_value={'files': [{'filename': 'verso/Main.lean'}]}):
            for conclusion in ('cancelled', 'failure'):
                self.assertTrue(reconcile.needs_pages(head, [dict(run, conclusion=conclusion)], now))

    def test_r2_ignores_document_only_commit(self):
        with TemporaryDirectory() as tmp:
            def git(*args):
                return subprocess.check_output(['git', '-C', tmp, '-c', 'user.name=CI', '-c', 'user.email=ci@example.org', *args], text=True).strip()
            git('init', '-q')
            path = Path(tmp, 'verso/PLBook/Ch03.lean')
            path.parent.mkdir(parents=True)
            path.write_text('chapter')
            git('add', '.')
            git('commit', '-qm', 'chapter')
            previous = git('rev-parse', 'HEAD')
            run = {'head_sha': previous, 'created_at': '2026-12-02T17:00:00Z', 'status': 'completed'}
            cwd = os.getcwd()
            try:
                os.chdir(tmp)
                with patch.object(reconcile, 'queue', return_value=[3]), patch.object(reconcile, 'iter_pages', return_value=[]):
                    for file, expected in ((Path(tmp, 'README.md'), False), (path, True)):
                        file.write_text('changed')
                        git('add', '.')
                        git('commit', '-qm', 'change')
                        head = {'sha': git('rev-parse', 'HEAD'), 'commit': {'committer': {'date': '2026-12-02T18:00:00Z'}}}
                        self.assertEqual(reconcile.needs_translation(head, [], [run]), expected)
            finally:
                os.chdir(cwd)

    def test_hold_reads_second_page_inside_window(self):
        now = datetime.now(timezone.utc)
        run = {'head_sha': 'head', 'created_at': now.isoformat(), 'conclusion': 'success'}
        failed = dict(run, conclusion='failure', id=123, html_url='failed-run')
        def history(path):
            page = int(path.split('&page=')[1])
            self.assertIn(page, (1, 2))
            return {'workflow_runs': [run] * 50 if page == 1 else [failed]}
        with patch.object(capacity, 'api', side_effect=history), patch.object(
                capacity, 'infra_start_failure', return_value=False):
            self.assertIn('failed-run', capacity.hold_reason('maintenance-triage', {'HAS_KEY': 'true', 'GITHUB_SHA': 'head'}, now) or '')

    def test_closed_translation_blocker_releases_only_newer_receipt(self):
        head = {'sha': 'same', 'commit': {'committer': {'date': '2026-12-02T16:00:00Z'}}}
        run = {'head_sha': 'same', 'created_at': '2026-12-02T17:00:00Z'}
        issue = {'user': {'login': 'github-actions[bot]'}, 'closed_at': '2026-12-02T17:05:00Z',
                 'body': '<!-- gh-aw-workflow-id: korean-translation -->'}
        for item, expected in ((issue, True), (dict(issue, closed_at=run['created_at']), False),
                               (dict(issue, user={'login': 'reader'}), False)):
            with patch.object(reconcile, 'queue', return_value=[3]), patch.object(
                    reconcile, 'iter_pages', side_effect=lambda path: [item] if '/issues?' in path else []):
                self.assertEqual(reconcile.needs_translation(head, [], [run]), expected)

    def test_followup_history_keeps_only_base_branch_runs(self):
        # PR activity follow-ups are workflow_run events on the base branch.
        pr_activity = {'head_branch': reconcile.BASE, 'head_repository': {'full_name': reconcile.REPO}, 'event': 'workflow_run'}
        pr_branch = dict(pr_activity, head_branch='proposal', event='pull_request')
        fork = dict(pr_activity, head_repository={'full_name': 'other/fork'})
        for workflow_name in (reconcile.FOLLOWUP, reconcile.TRANSLATE):
            with patch.object(reconcile, 'api', return_value={'workflow_runs': [pr_activity, pr_branch, fork]}):
                self.assertEqual(reconcile.history(workflow_name), [pr_activity])

    def test_delayed_publish_event_cannot_replace_current_notification(self):
        with TemporaryDirectory() as tmp, patch.object(feedback, 'published_head', return_value='deployed'), patch.object(feedback, 'pages') as reads:
            event = Path(tmp, 'event')
            event.write_text(json.dumps({'workflow_run': {'name': 'Deployment run title',
                                                              'path': '.github/workflows/pages.yml',
                                                              'head_sha': 'superseded'}}))
            with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run', 'GITHUB_EVENT_PATH': str(event)}):
                feedback.main()
                reads.assert_not_called()

    def test_verified_open_notes_rebuild_updates_merged_proposal_notification(self):
        revision = 'a' * 40
        proposal = {'base': {'ref': 'main'}, 'state': 'closed', 'merged_at': '2026-12-24T01:46:00Z',
                    'merge_commit_sha': 'b' * 40}
        with TemporaryDirectory() as tmp:
            event = Path(tmp, 'event')
            event.write_text(json.dumps({'inputs': {'published_sha': revision}}))
            env = {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_EVENT_PATH': str(event),
                   'GITHUB_OUTPUT': str(Path(tmp, 'output')), 'PR_NUMBER': ''}
            with patch.dict(os.environ, env), \
                    patch.object(feedback, 'published_head', return_value=revision), \
                    patch.object(feedback, 'pages', return_value=[proposal]), \
                    patch.object(feedback, 'trusted_proposal', return_value=True), \
                    patch.object(feedback, 'trusted_translation', return_value=False), \
                    patch.object(feedback, 'api', return_value={'status': 'ahead'}), \
                    patch.object(feedback, 'notify') as notify:
                feedback.main()
                notify.assert_called_once_with(proposal, published=True, revision=revision)

    def test_intake_skips_unrelated_files_and_holds_open_blocker(self):
        issue = {'user': {'login': 'github-actions[bot]'}, 'html_url': 'issue/6',
                 'body': '<!-- gh-aw-workflow-id: korean-translation -->'}
        with patch.object(intake, 'queue', return_value=[3]), patch.object(intake, 'pages', return_value=[{}, issue]):
            self.assertEqual(intake.select(), (None, 'Agent reported a blocker: issue/6'))
        with patch.object(intake, 'pages', return_value=[{'filename': 'verso/PLBook/Glossary.lean'}]):
            self.assertEqual(intake.translation_files({'number': 71}), [])

    def test_translation_bot_is_explicitly_admitted_without_relaxing_roles(self):
        lock = workflow(reconcile.TRANSLATE)
        membership = next(s for s in lock['jobs']['pre_activation']['steps'] if s.get('id') == 'check_membership')
        bot_lists = [step['env']['GH_AW_ALLOWED_BOTS'] for job in lock['jobs'].values() for step in job['steps']
                     if 'GH_AW_ALLOWED_BOTS' in step.get('env', {})]
        self.assertEqual(bot_lists, [f'{ACTIONS},{APP}'] * 2)
        self.assertEqual(membership['env']['GH_AW_REQUIRED_ROLES'], 'admin,maintainer,write')
        self.assertIn('is_team_member', lock['jobs']['pre_activation']['outputs']['activated'])

    def test_recovery_attempts_are_bounded(self):
        now = datetime.now(timezone.utc)
        old = '2020-01-01T00:00:00Z'
        head = {'sha': 'base', 'commit': {'committer': {'date': old}}}
        run = {'head_sha': 'base', 'conclusion': 'failure', 'status': 'completed', 'event': 'workflow_dispatch',
               'actor': {'login': 'github-actions[bot]'}, 'display_title': 'Recover missing textbook verification', 'created_at': old}
        pr = {'number': 70, 'title': '[Korean translation] 2', 'updated_at': old, 'user': run['actor'],
              'head': {'sha': 'chapter', 'repo': {'full_name': merge.REPO}}, 'base': {'ref': reconcile.BASE, 'sha': 'base'}}
        with patch.object(reconcile, 'api', return_value={'files': [{'filename': 'verso/test'}], 'statuses': []}), patch.object(
                reconcile, 'published_head', return_value='previous'):
            for count in range(5):
                self.assertEqual(reconcile.needs_pages(head, [run]*count, now), count < 3)
                self.assertEqual(reconcile.needs_followup([pr], [run]*count, now, 'base'), count < 3)

    def test_missing_pending_run_and_unrelated_api_outage(self):
        pending = {'state': 'pending', 'target_url': f'https://github.com/{merge.REPO}/actions/runs/123'}
        missing = subprocess.CalledProcessError(1, 'gh', stderr='gh: Not Found (HTTP 404)')
        with patch.object(feedback, 'api', side_effect=missing):
            self.assertTrue(feedback.needs_book_check(pending))
        head = {'sha': 'head', 'commit': {'committer': {'date': '2020-01-01T00:00:00Z'}}}
        with patch.object(reconcile, 'api', return_value=head), patch.object(reconcile, 'pages', return_value=[]), patch.object(
                reconcile, 'history', return_value=[]), patch.object(reconcile, 'needs_translation', side_effect=missing), patch.object(
                reconcile, 'needs_pages', return_value=True), patch.object(reconcile, 'execute') as execute:
            with self.assertRaises((RuntimeError, subprocess.CalledProcessError)):
                reconcile.main()
            execute.assert_called_once_with('pages.yml', {})

    def test_approved_verified_translation_recovers_missing_merge(self):
        # GET both endpoints at PR #70 head. The combined status omits creator.
        fixture = json.loads((ROOT / 'tests/fixtures/pr70-425ef237-status.json').read_text())
        combined, statuses = fixture['combined'], fixture['statuses']
        self.assertNotIn('creator', combined['statuses'][0])
        sha = combined['sha']
        success, pending = statuses
        updated = success['created_at']
        pr = {'draft': False, 'number': 70, 'title': '[Korean translation] 2', 'updated_at': updated,
              'user': {'login': 'github-actions[bot]'}, 'head': {'sha': sha, 'repo': {'full_name': merge.REPO}},
              'base': {'sha': 'pr-base', 'ref': reconcile.BASE}}
        head = {'sha': 'base', 'commit': {'committer': {'date': updated}}}
        review = {'user': {'type': 'User', 'login': 'Maokami'}, 'state': 'APPROVED', 'commit_id': sha, 'submitted_at': updated}
        receipt = {'event': 'workflow_dispatch', 'actor': pr['user'], 'head_sha': 'base', 'status': 'completed', 'created_at': updated}
        now = datetime.fromisoformat(updated.replace('Z', '+00:00')) + timedelta(hours=1)
        cases = [
            ('app author', dict(pr, user={'login': APP}), statuses, [review], [], True),
            ('other bot author', dict(pr, user={'login': 'x[bot]'}), statuses, [review], [], False),
            ('real list', pr, statuses, [review], [], True),
            ('latest pending', pr, [pending, success], [review], [], False),
            ('missing', pr, [], [review], [], False),
            ('untrusted', pr, [dict(success, creator={'login': 'reader'})], [review], [], False),
            ('null PR author', dict(pr, user=None), statuses, [review], [], False),
            ('null status author', pr, [dict(success, creator=None)], [review], [], False),
            ('null review author', pr, statuses, [dict(review, user=None)], [], False),
            ('other null review', pr, statuses, [dict(review, user=None), review], [], True),
            ('old approval', pr, statuses, [dict(review, commit_id='old')], [], False),
            ('draft', dict(pr, draft=True), statuses, [review], [], False),
            ('other bot PR', dict(pr, title='[Reader feedback]'), statuses, [review], [], False),
            ('three requests', pr, statuses, [review], [receipt] * 3, False),
            ('human dispatches', pr, statuses, [review], [dict(receipt, actor={'login': 'Maokami'})] * 3, True),
            ('previous base', pr, statuses, [review], [dict(receipt, head_sha='old')] * 3, True),
            ('before approval', pr, statuses, [dict(review, submitted_at='2026-12-02T20:00:00Z')], [receipt] * 3, True),
            ('before status', pr, statuses, [dict(review, submitted_at=pending['created_at'])],
             [dict(receipt, created_at=pending['created_at'])] * 3, True),
            ('in progress', pr, statuses, [review], [dict(receipt, status='in_progress')], False),
            ('recent request', pr, statuses, [review], [dict(receipt, created_at=now.isoformat())], False),
        ]
        def api(path):
            if path.endswith('/status'):
                return combined
            self.assertTrue(path.endswith('/commits/' + reconcile.BASE))
            return head
        def pages(path):
            if path.endswith('/unreadable/statuses'):
                return None
            if path.endswith('/statuses'):
                self.assertTrue(path.endswith(f'/commits/{sha}/statuses'))
                return listed
            if path.endswith('/reviews'):
                return reviews
            self.assertIn('/pulls?', path)
            return [opened]
        for label, opened, listed, reviews, runs, expected in cases:
            with self.subTest(case=label), patch.object(reconcile, 'api', side_effect=api), patch.object(
                    reconcile, 'pages', side_effect=pages), patch.object(reconcile, 'datetime', wraps=datetime) as clock, patch.object(
                    reconcile, 'history', side_effect=lambda wf, *args: runs if wf == reconcile.MERGE else []), patch.object(
                    reconcile, 'needs_pages', return_value=True), patch.object(reconcile, 'needs_translation', return_value=False), patch.object(
                    reconcile, 'execute') as execute, patch.dict(os.environ, {'RECONCILE_DRY_RUN': 'false'}):
                clock.now.return_value = now
                reconcile.main()
                self.assertEqual([call.args for call in execute.call_args_list],
                                 [('pages.yml', {})] + ([(reconcile.MERGE, {})] if expected else []))

        listed, reviews = statuses, [review]
        for broken, label in [(dict(pr, number=71, head=dict(pr['head'], sha='unreadable')), 'Merge PR #71'),
                              (dict(pr, number=71, updated_at=None), 'Open PR #71')]:
            def mixed_pages(path):
                return [broken, pr] if '/pulls?' in path else pages(path)
            with self.subTest(error=label), patch.object(reconcile, 'pages', side_effect=mixed_pages), patch.object(
                    reconcile, 'api', side_effect=api), patch.object(reconcile, 'needs_pages', return_value=True), patch.object(
                    reconcile, 'needs_translation', return_value=False), patch.object(reconcile, 'history', return_value=[]), patch.object(
                    reconcile, 'execute') as execute, patch.dict(os.environ, {'RECONCILE_DRY_RUN': 'false'}):
                with self.assertRaisesRegex(RuntimeError, label):
                    reconcile.main()
                self.assertEqual([call.args for call in execute.call_args_list], [('pages.yml', {}), (reconcile.MERGE, {})])

    def test_followup_cap_uses_current_tip_after_base_advances(self):
        old = '2020-01-01T00:00:00Z'
        head = {'sha': 'tip', 'commit': {'committer': {'date': old}}}
        pr = {'draft': True, 'number': 70, 'title': '[Korean translation] 2', 'updated_at': old,
              'user': {'login': 'github-actions[bot]'}, 'head': {'sha': 'chapter', 'repo': {'full_name': merge.REPO}},
              'base': {'ref': reconcile.BASE, 'sha': 'previous'}}
        receipt = {'event': 'workflow_dispatch', 'actor': pr['user'], 'status': 'completed', 'conclusion': 'failure',
                   'display_title': reconcile.RECOVERY_TITLE, 'created_at': old}
        for sha, expected in [('tip', []), ('previous', [(reconcile.FOLLOWUP, {'retry_failed': 'false'})])]:
            with self.subTest(sha=sha), patch.object(reconcile, 'api', side_effect=lambda path: {
                    'statuses': []} if path.endswith('/status') else head), patch.object(reconcile, 'pages', return_value=[pr]), patch.object(
                    reconcile, 'history', side_effect=lambda wf, *args: [dict(receipt, head_sha=sha)]*3 if wf == reconcile.FOLLOWUP else []), patch.object(
                    reconcile, 'needs_pages', return_value=False), patch.object(reconcile, 'needs_translation', return_value=False):
                self.assertEqual(list(reconcile.plan()), expected)

    def test_untrusted_or_multi_chapter_term_pr_skips_calculation(self):
        files = [{'filename': 'verso/PLBook/Translations/Ch01.lean', 'sha': 'chapter', 'status': 'modified'},
                 {'filename': 'verso/term-evidence.json', 'status': 'modified'}]
        pr = {'number': 70, 'title': '[Korean translation] 1', 'user': {'login': 'github-actions[bot]'},
              'head': {'sha': 'head', 'repo': {'full_name': merge.REPO}}, 'base': {'ref': reconcile.BASE}}
        for candidate, changes in [(dict(pr, user={'login':'reader'}), files), (pr, files + [
                dict(files[0], filename='verso/PLBook/Translations/Ch02.lean')])]:
            with patch.object(intake, 'api') as read, patch.object(subprocess, 'run') as run:
                self.assertEqual(intake.fingerprint(changes, candidate), 'unknown')
                read.assert_not_called()
                run.assert_not_called()

    def test_term_budget_rejects_oversize_and_bounds_calculator_time(self):
        chapter = {'filename': 'verso/PLBook/Translations/Ch03.lean', 'sha': 'chapter', 'status': 'added'}
        files = [chapter, {'filename': 'verso/PLBook/Glossary.lean', 'status': 'modified', 'sha': 'terms'}]
        pr = {'number': 49, 'title': '[Korean translation] Test', 'user': {'login': 'github-actions[bot]'}, 'base': {'ref': reconcile.BASE},
              'head': {'sha': 'prhead', 'repo': {'full_name': merge.REPO}}}
        h = '-- English SHA-256: ' + '0'*64 + '\n-- Terminology SHA-256: ' + '1'*64 + '\n'
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / 'PLBook').mkdir()
        (root / 'translation.py').touch()
        (root / 'PLBook/Glossary.lean').write_text('terms')
        (root / 'PLBook/Ch03.lean').write_text('English')
        (root / 'term-evidence.json').write_text('{}')
        def response(path):
            if '/commits/' in path:
                return {'sha': 'preview', 'parents': [{'sha': 'base'}, {'sha': 'prhead'}]}
            if '/compare/' in path:
                return {'merge_base_commit': {'sha': 'ancestor'}}
            raw = h if 'chapter' in path or 'Translations/' in path else (
                (root / 'term-evidence.json').read_text() if 'term-evidence.json' in path else (root / 'PLBook/Glossary.lean').read_text())
            size = reported if 'Glossary.lean' in path else len(raw.encode())
            return {'content': base64.b64encode(raw.encode()).decode(), 'encoding': 'base64', 'size': size}
        for reported in (2**20, 56000):
            calls = []
            def run(cmd, **kw):
                if cmd[0] == 'git':
                    return 'base' if 'rev-parse' in cmd else ''
                calls.append(kw.get('timeout'))
                raise subprocess.TimeoutExpired(cmd, 10)
            with self.subTest(size=reported), patch.object(intake, 'ROOT', root), patch.object(
                    intake, 'chapter_paths', return_value=(root / 'PLBook/Ch03.lean', None)), patch.object(
                    intake, 'api', side_effect=response), patch.object(subprocess, 'check_output', side_effect=run):
                self.assertEqual(intake.fingerprint(files, pr), 'unknown')
                self.assertEqual(calls, [] if reported == 2**20 else [10])

    def test_rollback_is_visible_and_cancelled_intake_does_not_count_as_work(self):
        now = datetime.now(timezone.utc)
        old = '2020-01-01T00:00:00Z'
        head = {'sha': 'base', 'commit': {'committer': {'date': old}}}
        receipt = {'head_sha': 'base', 'actor': {'login': 'github-actions[bot]'}, 'event': 'workflow_dispatch',
                   'status': 'completed', 'conclusion': 'success', 'updated_at': old, 'created_at': old}
        with patch.object(reconcile, 'api', return_value={'files': [{'filename': 'verso/chapter'}]}), patch.object(
                reconcile, 'published_head', return_value='rolled-back'):
            self.assertTrue(reconcile.needs_pages(head, [receipt], now))
        with patch.object(reconcile, 'queue', return_value=[2]), patch.object(reconcile, 'iter_pages', return_value=[]):
            cancelled = dict(receipt, conclusion='cancelled')
            self.assertTrue(reconcile.needs_translation(head, [], [cancelled]))
            self.assertFalse(reconcile.needs_translation(head, [], [cancelled]*3))

    def test_publish_only_dispatch_cannot_issue_verification_receipt(self):
        title = workflow(reconcile.FOLLOWUP)['run-name']
        self.assertIn("github.actor == 'github-actions[bot]'", title)
        self.assertIn("!github.event.inputs.published_sha", title)
        self.assertIn("github.event.inputs.retry_failed == 'false'", title)

    def test_reader_dispatch_with_null_inputs_and_no_open_prs(self):
        with TemporaryDirectory() as tmp:
            event, output = Path(tmp)/'event', Path(tmp)/'out'
            event.write_text(json.dumps({'inputs': None}))
            with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_EVENT_PATH': str(event), 'GITHUB_OUTPUT': str(output)}), patch.object(
                    feedback, 'pages', return_value=[]):
                feedback.main()
                self.assertIn('has_prs=false', output.read_text())

    def test_failure_reading_one_head_does_not_hide_second_pr(self):
        now = datetime.now(timezone.utc)
        updated = (now - timedelta(hours=1)).isoformat()
        first = {'number': 71, 'title': '[Korean translation] A', 'updated_at': updated, 'user': {'login': 'github-actions[bot]'},
                 'base': {'ref': reconcile.BASE, 'sha': 'base'}, 'head': {'sha': 'first', 'repo': {'full_name': merge.REPO}}}
        second = dict(first, number=72, head=dict(first['head'], sha='second'))
        errors = []
        failure = subprocess.CalledProcessError(1, 'gh', stderr='HTTP 403')
        with patch.object(reconcile, 'api', side_effect=[failure, {'statuses': []}]):
            self.assertTrue(reconcile.needs_followup([first, second], [], now, 'base', errors))
            self.assertEqual(errors, ['Followup PR #71'])
