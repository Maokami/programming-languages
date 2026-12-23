"""Exercise the verification planner and the merge gate on the same producer events."""
import json
import os
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from test_pr_activity_gates import evaluate, workflow
import feedback_actions as feedback
import maintenance_intake

REPO = feedback.REPO
OWNER = REPO.split('/')[0]
DEFAULT = 'Reader feedback checks and decisions'
PUBLIC = 'Reader feedback notices (public event)'
FOLLOWUP = '.github/workflows/reader-feedback-followup.yml'


def producer(event, actor, *, name='Continuous reader feedback', triggering=None, path=None):
    return {'name': name, 'event': event, 'conclusion': 'success', 'head_branch': feedback.BASE,
            'path': path or '.github/workflows/reader-feedback.lock.yml',
            'head_repository': {'full_name': REPO}, 'actor': {'login': actor},
            'triggering_actor': {'login': triggering or actor}, 'display_title': 'run'}


PUBLIC_RUNS = {
    'reader issue': producer('issues', 'reader'),
    'missing triggering actor': producer('issues', OWNER) | {'triggering_actor': None},
    'reader comment': producer('issue_comment', 'reader'),
    'owner rerun of a reader comment': producer('issue_comment', 'reader', triggering=OWNER),
    'reader rerun of owner comment': producer('issue_comment', OWNER, triggering='reader'),
    'non-owner revision request': producer('issue_comment', 'reader', name='Continuous PR revision',
                                           path='.github/workflows/pr-revision.lock.yml'),
}
TRUSTED_RUNS = {
    'schedule': producer('schedule', OWNER),
    'manual dispatch': producer('workflow_dispatch', 'collaborator'),
    'owner comment': producer('issue_comment', OWNER),
    'translation push': producer('push', 'github-actions[bot]', name='Continuous Korean translation',
                                 path='.github/workflows/korean-translation.lock.yml'),
}


class PublicOriginWorkflowTests(unittest.TestCase):
    def title(self, run):
        context = {'github': {'event_name': 'workflow_run', 'repository_owner': OWNER, 'repository': REPO,
                              'actor': 'github-actions[bot]', 'event': {'workflow_run': run}}}
        followup = workflow('reader-feedback-followup.yml')
        if run['path'] != '.github/workflows/pr-activity.yml':
            self.assertTrue(evaluate(followup['jobs']['plan']['if'], context))
        return evaluate(followup['run-name'], context)

    def merge_gate(self, title, **overrides):
        # A completed run's workflow_run.name carries its run-name, like display_title
        # (DT run 49091911774); only path names the workflow file.
        followup = {'name': title, 'path': FOLLOWUP, 'event': 'workflow_run',
                    'conclusion': 'success', 'head_repository': {'full_name': REPO}, 'display_title': title}
        followup.update(overrides)
        context = {'github': {'event_name': 'workflow_run', 'ref': f'refs/heads/{feedback.BASE}', 'repository': REPO,
                              'event': {'workflow_run': followup}}, 'needs': {}}
        return evaluate(workflow('translation-merge.yml')['jobs']['merge']['if'], context)

    def test_only_allowed_paths_can_wake_merge(self):
        self.assertTrue(self.merge_gate('Custom verification title', path='.github/workflows/feedback-tests.yml',
                                        event='pull_request'))
        self.assertTrue(self.merge_gate('Custom review title', path='.github/workflows/translation-review.yml'))
        self.assertFalse(self.merge_gate('Custom verification title', path='.github/workflows/feedback-tests.yml',
                                         event='push'))
        self.assertFalse(self.merge_gate(DEFAULT, path='.github/workflows/unrelated.yml'))
        self.assertFalse(self.merge_gate(DEFAULT, path=None))

    def test_ai_followup_conclusions_and_origins(self):
        plan = workflow('reader-feedback-followup.yml')['jobs']['plan']['if']
        for path, event, actor in (
            ('.github/workflows/reader-feedback.lock.yml', 'issue_comment',
             {'type': 'Bot', 'login': 'chatgpt-codex-connector[bot]'}),
            ('.github/workflows/pr-revision.lock.yml', 'pull_request_review',
             {'type': 'Bot', 'login': 'github-actions[bot]'}),
            ('.github/workflows/reader-feedback.lock.yml', 'issues',
             {'type': 'Bot', 'login': 'maokami-pl-reader-intake[bot]', 'id': 365092613}),
            ('.github/workflows/pr-revision.lock.yml', 'issue_comment',
             {'type': 'User', 'login': OWNER}),
        ):
            for conclusion in ('success', 'failure', 'cancelled', 'skipped'):
                run = producer(event, actor['login'], path=path) | {'actor': actor, 'conclusion': conclusion}
                context = {'github': {'event_name': 'workflow_run', 'repository': REPO,
                                      'event': {'workflow_run': run}}}
                expected = conclusion == 'failure' or (conclusion == 'success' and
                                                       (event == 'issues' or actor['type'] == 'User'))
                with self.subTest(path=path, event=event, actor=actor['login'], conclusion=conclusion):
                    self.assertEqual(bool(evaluate(plan, context)), expected)

    def test_failed_revision_followup_uses_its_path(self):
        run = producer('issue_comment', 'reader', name='Revision run title',
                       path='.github/workflows/pr-revision.lock.yml')
        run.update(conclusion='failure', head_branch='proposal')
        self.assertEqual(self.title(run), PUBLIC)

    def test_recovery_and_pr_activity_titles_keep_their_merge_eligibility(self):
        context = {'github': {'event_name': 'workflow_dispatch', 'actor': 'github-actions[bot]',
                              'event': {'inputs': {'pull_request': '9', 'retry_failed': 'false'}}}}
        run_name = workflow('reader-feedback-followup.yml')['run-name']
        self.assertEqual(evaluate(run_name, context), 'Recover PR #9 follow-up')
        context['github']['event']['inputs'] = {'retry_failed': 'false'}
        self.assertEqual(evaluate(run_name, context), 'Recover missing textbook verification')
        pr = producer('pull_request', 'reader', name='PR activity', path='.github/workflows/pr-activity.yml')
        pr['head_repository'] = {'full_name': 'reader/fork'}
        self.assertEqual(self.title(pr), 'PR activity (reader/fork) - run')
        self.assertFalse(self.merge_gate('PR activity (reader/fork) - run'))
        self.assertTrue(self.merge_gate(f'PR activity ({REPO}) - run'))
        self.assertTrue(self.merge_gate('Recover missing textbook verification'))
        # A closed-PR recovery may stem from a fork; its title must not pass either.
        self.assertFalse(self.merge_gate('Recover PR #9 follow-up'))

    def test_public_producer_gets_a_title_that_cannot_wake_merging(self):
        for label, run in PUBLIC_RUNS.items():
            with self.subTest(label):
                self.assertEqual(self.title(run), PUBLIC)
                self.assertFalse(self.merge_gate(self.title(run)))

    def test_public_notice_completion_leaves_pending_triage_dispatch_alone(self):
        group = workflow('maintenance-triage.lock.yml')['concurrency']['group']
        for name in (PUBLIC, DEFAULT):
            run = {'path': FOLLOWUP, 'name': name, 'display_title': PUBLIC, 'conclusion': 'success',
                   'head_branch': feedback.BASE, 'head_repository': {'full_name': REPO}}
            event = {'workflow_run': run}
            context = {'github': {'repository': REPO, 'run_id': '42', 'event_name': 'workflow_run', 'event': event}}
            with self.subTest(name=name):
                self.assertEqual(evaluate(group, context), 'maintenance-triage-ignored-42')
                self.assertFalse(maintenance_intake.qualifies('workflow_run', event, 27))

    def test_trusted_producer_keeps_the_default_title_and_merge_gate(self):
        for label, run in TRUSTED_RUNS.items():
            with self.subTest(label):
                self.assertEqual(self.title(run), DEFAULT)
                self.assertTrue(self.merge_gate(DEFAULT))


class PublicOriginPlanTests(unittest.TestCase):
    def translation(self, number, statuses):
        return {'number': number, 'state': 'open', 'user': {'login': 'github-actions[bot]'},
                'title': '[Korean translation] Chapter 1', 'labels': [], 'updated_at': '2026-12-01T00:00:00Z',
                'head': {'ref': f'translation-{number}', 'sha': f'head{number}', 'repo': {'full_name': REPO}},
                'base': {'ref': feedback.BASE, 'sha': 'base'}, '_statuses': statuses}

    def plan(self, run):
        stale = {'context': feedback.CONTEXT, 'state': 'pending', 'target_url': f'https://github.com/{REPO}/actions/runs/1'}
        proposal = {'number': 7, 'state': 'open', 'user': {'login': 'reader'}, 'author_association': 'MEMBER',
                    'labels': [{'name': 'reader proposal'}], 'base': {'ref': feedback.BASE},
                    'head': {'repo': {'full_name': REPO}}}
        prs = [self.translation(41, []), self.translation(42, [stale]), proposal]
        writes = []

        def api(path, data=None):
            if data is not None:
                writes.append(path)
                return {}
            if path.endswith('/status'):
                sha = path.split('/commits/')[1].split('/')[0]
                return {'statuses': next(pr['_statuses'] for pr in prs if pr['head'].get('sha') == sha)}
            if path.endswith('/actions/runs/1'):
                return {'status': 'completed'}
            raise AssertionError(path)

        with TemporaryDirectory() as tmp:
            event, out = Path(tmp) / 'event', Path(tmp) / 'out'
            event.write_text(json.dumps({'workflow_run': run}))
            env = {'GITHUB_EVENT_NAME': 'workflow_run', 'GITHUB_EVENT_PATH': str(event), 'GITHUB_OUTPUT': str(out),
                   'GITHUB_RUN_ID': '500', 'PR_NUMBER': ''}
            with patch.dict(os.environ, env), patch.object(feedback, 'api', side_effect=api), \
                    patch.object(feedback, 'pages', return_value=prs), \
                    patch.object(feedback, 'blocked_proposals', return_value=[]), patch.object(feedback, 'notify') as notify:
                feedback.main()
                notify.assert_called_once_with(proposal)
            outputs = dict(line.split('=', 1) for line in out.read_text().splitlines())
        return json.loads(outputs['matrix'])['include'], writes

    def test_public_producer_starts_no_verification(self):
        for label, run in PUBLIC_RUNS.items():
            with self.subTest(label):
                self.assertEqual(self.plan(run), ([], []))

    def test_trusted_producer_still_recovers_missing_and_stale_verification(self):
        for label, run in TRUSTED_RUNS.items():
            with self.subTest(label):
                matrix, writes = self.plan(run)
                self.assertEqual([m['number'] for m in matrix], [41, 42])
                self.assertEqual(writes, [f'repos/{REPO}/statuses/head41', f'repos/{REPO}/statuses/head42'])
