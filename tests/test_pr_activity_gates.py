"""Evaluate the PR activity gates of the checked-in workflows on concrete events.

The evaluator covers only the expression subset these gates use: context
lookups, string literals, ==, !=, !, &&, || (which return an operand, as in
GitHub), parentheses, format(), startsWith() and endsWith().
"""
import re
import sys
from pathlib import Path
import unittest

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import automation_reconcile as reconcile

ROOT = Path(__file__).resolve().parents[1]
REPO = 'Maokami/programming-languages'
TOKEN = re.compile(r"\s+|'(?:[^']|'')*'|&&|\|\||==|!=|!|\(|\)|,|[A-Za-z_][\w.-]*")


def workflow(name):
    return yaml.load((ROOT / '.github/workflows' / name).read_text(), Loader=yaml.BaseLoader)


def evaluate(expression, context):
    expression = expression.strip()
    if expression.startswith('${{') and expression.endswith('}}'):
        expression = expression[3:-2]
    pieces = TOKEN.findall(expression)
    if ''.join(pieces) != expression:
        raise ValueError(f'unsupported expression: {expression}')
    tokens = [t for t in pieces if not t.isspace()]
    position = 0

    def peek():
        return tokens[position] if position < len(tokens) else None

    def take(expected=None):
        nonlocal position
        token = tokens[position]
        if expected and token != expected:
            raise ValueError(f'expected {expected}, found {token}')
        position += 1
        return token

    def lookup(path):
        value = context
        for part in path.split('.'):
            value = value.get(part, '') if isinstance(value, dict) else ''
        return value

    def primary():
        token = take()
        if token == '(':
            value = disjunction()
            take(')')
            return value
        if token == '!':
            return not primary()
        if token.startswith("'"):
            return token[1:-1].replace("''", "'")
        if token == 'cancelled':
            take('(')
            take(')')
            return False  # Test contexts represent active runs.
        if token in ('format', 'startsWith', 'endsWith'):
            take('(')
            args = [disjunction()]
            while peek() == ',':
                take(',')
                args.append(disjunction())
            take(')')
            if token == 'startsWith':
                return args[0].lower().startswith(args[1].lower())
            if token == 'endsWith':
                return args[0].lower().endswith(args[1].lower())
            return re.sub(r'\{(\d+)\}', lambda m: str(args[1 + int(m[1])]), args[0])
        return lookup(token)

    def comparison():
        value = primary()
        while peek() in ('==', '!='):
            operator, other = take(), primary()
            value = (value == other) if operator == '==' else (value != other)
        return value

    def conjunction():
        value = comparison()
        while peek() == '&&':
            take()
            other = comparison()
            value = value and other
        return value

    def disjunction():
        value = conjunction()
        while peek() == '||':
            take()
            other = conjunction()
            value = value or other
        return value

    result = disjunction()
    if position != len(tokens):
        raise ValueError(f'trailing tokens in {expression}')
    return result


def github(event_name, event, **extra):
    return {'github': {'event_name': event_name, 'event': event, 'repository': REPO, 'run_id': '99', **extra}}


def pr_activity(head_repository, branch='proposal'):
    return {'workflow_run': {'id': '7', 'name': 'PR activity', 'path': '.github/workflows/pr-activity.yml',
                             'event': 'pull_request', 'head_branch': branch,
                             'head_repository': {'full_name': head_repository}}}


class FollowupConcurrencyTests(unittest.TestCase):
    """Review of DT #74: a closed-PR recovery queues behind the direct follow-up of the same PR."""

    def group(self, context):
        return evaluate(workflow(reconcile.FOLLOWUP)['concurrency']['group'].removeprefix('reader-feedback-followup-'),
                        context)

    def test_recovery_shares_the_direct_follow_up_group(self):
        for head_repo, branch in ((REPO, 'proposal-12'), ('reader/fork', 'fix/typo')):
            with self.subTest(head=head_repo):
                pr = {'number': 12, 'head': {'ref': branch, 'repo': {'full_name': head_repo}}}
                direct = self.group(github('workflow_run', pr_activity(head_repo, branch)))
                inputs = {'pull_request': '12', 'retry_failed': 'false', 'pr_head': reconcile.pr_head(pr)}
                recovery = self.group(github('workflow_dispatch', {'inputs': inputs}))
                self.assertEqual(direct, f'pr-{head_repo}:{branch}')
                self.assertEqual(recovery, direct)

    def test_recovery_for_a_deleted_head_uses_the_number(self):
        pr = {'number': 12, 'head': {'ref': 'gone', 'repo': None}}
        inputs = {'pull_request': '12', 'pr_head': reconcile.pr_head(pr)}
        self.assertEqual(self.group(github('workflow_dispatch', {'inputs': inputs})), 'pr-#12')

    def test_queue_dispatch_uses_the_verified_pr_number(self):
        job = workflow(reconcile.FOLLOWUP)['jobs']['resume_queue']
        self.assertEqual(job['concurrency']['group'], 'reader-feedback-resume-queue-pr-${{ needs.plan.outputs.number }}')
        self.assertEqual(job['concurrency']['cancel-in-progress'], 'false')
        step = job['steps'][-1]
        self.assertEqual(step['env']['PR_NUMBER'], '${{ needs.plan.outputs.number }}')
        self.assertEqual(step['run'], 'python3 scripts/feedback_actions.py --resume-queue')

    def test_activity_followup_cannot_replace_pending_triage_dispatch(self):
        group = workflow('maintenance-triage.lock.yml')['concurrency']['group']
        # Completed run 47999265203 has its run-name in both name and display_title.
        title = f'PR activity ({REPO}) - [Smoke test] PR activity follow-up chain (do not merge)'
        followup = {'conclusion': 'success', 'head_repository': {'full_name': REPO},
                    'head_branch': 'main', 'path': '.github/workflows/reader-feedback-followup.yml', 'name': title, 'display_title': title}
        ordinary = dict(followup, name='Reader feedback checks and decisions',
                        display_title='Reader feedback checks and decisions')
        normal, ignored = 'maintenance-triage', 'maintenance-triage-ignored-99'
        for run, expected in (
            (followup, ignored),
            (ordinary, normal),
            (dict(ordinary, path='.github/workflows/pages.yml'), normal),
            (dict(ordinary, path='.github/workflows/unrelated.yml'), ignored),
            (dict(ordinary, path=None), ignored),
            (dict(ordinary, head_branch='other'), ignored),
            (dict(ordinary, conclusion='failure'), ignored),
            (dict(ordinary, head_repository={'full_name': 'reader/fork'}), ignored),
        ):
            with self.subTest(run=run):
                self.assertEqual(evaluate(group, github('workflow_run', {'workflow_run': run})), expected)
        for name, event, expected in (
            ('workflow_dispatch', {}, normal),
            ('issue_comment', {'sender': {'type': 'Bot'}}, ignored),
            ('issues', {'sender': {'type': 'Bot'}}, ignored),
            ('issues', {'sender': {'type': 'User'}}, normal),
        ):
            with self.subTest(name=name, event=event):
                self.assertEqual(evaluate(group, github(name, event)), expected)

    def test_other_wakeups_keep_their_groups(self):
        self.assertEqual(self.group(github('workflow_dispatch', {'inputs': {'pull_request': '12'}})), 'pr-12')
        self.assertEqual(self.group(github('workflow_dispatch', {'inputs': {}})), '99')
        publish = {'workflow_run': {'id': '5', 'name': 'Publish textbook', 'path': '.github/workflows/pages.yml'}}
        self.assertEqual(self.group(github('workflow_run', publish)), '5')
        publish['workflow_run'].update(head_branch='main', conclusion='success', event='workflow_dispatch')
        followup = {'inputs': {'published_sha': 'a' * 40}}
        self.assertEqual(self.group(github('workflow_run', publish)), 'pages')
        self.assertEqual(self.group(github('workflow_dispatch', followup)), 'pages')


class EvaluatorTests(unittest.TestCase):
    def test_operators_follow_github_semantics(self):
        context = github('push', {'a': 'x'})
        self.assertEqual(evaluate("github.event.a && 'y' || 'z'", context), 'y')
        self.assertEqual(evaluate("github.event.b && 'y' || 'z'", context), 'z')
        self.assertTrue(evaluate("!(github.event.a == 'q')", context))
        self.assertEqual(evaluate("format('{0}-{1}', github.event.a, 'b')", context), 'x-b')
        with self.assertRaises(ValueError):
            evaluate("unknown(github.event.a)", context)


if __name__ == '__main__':
    unittest.main()
