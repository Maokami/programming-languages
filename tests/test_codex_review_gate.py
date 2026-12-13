"""Exercise the Python entry points embedded in the deployed workflow."""

import unittest
from pathlib import Path
from unittest.mock import Mock, patch
from urllib.error import HTTPError

import yaml

WORKFLOW = Path(__file__).resolve().parents[1] / '.github/workflows/codex-review-gate.yml'
HEAD = 'a' * 40
CODEX = 'chatgpt-codex-connector[bot]'
CODEX_ACTOR = {'login': 'chatgpt-codex-connector', '__typename': 'Bot'}
READER_ACTOR = {'login': 'reader', '__typename': 'User'}


def summary(sha=HEAD, status='completed', findings='false', *, login=CODEX, time='1', any_findings=None):
    extra = '' if any_findings is None else f',"has_any_findings":{any_findings}'
    return {
        'author': CODEX_ACTOR if login == CODEX else {'login': login, '__typename': 'User'},
        'updatedAt': time, 'lastEditedAt': None, 'editor': None,
        'body': ('<!-- codex-review-state:v1 {"code_review":{'
                 f'"commit_sha":"{sha}","status":"{status}","has_unresolved_findings":{findings}'
                 + extra + '}} -->'),
    }


def thread(*, resolved=False, outdated=False, authors=(CODEX_ACTOR,), cursor=None):
    return {'id': 'thread-id', 'isResolved': resolved, 'isOutdated': outdated,
            'comments': {'nodes': [{'author': actor} for actor in authors],
                         'pageInfo': {'endCursor': cursor, 'hasNextPage': cursor is not None}}}


def connection(nodes, cursor=None):
    return {'nodes': nodes, 'pageInfo': {'endCursor': cursor, 'hasNextPage': cursor is not None}}


class CodexGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        workflow = yaml.safe_load(WORKFLOW.read_text())
        run = workflow['jobs']['publish']['steps'][0]['run']
        source = run.split('\n', 1)[1].removesuffix('PY\n')
        cls.gate = {'__name__': 'codex_review_gate'}
        exec(compile(source, str(WORKFLOW), 'exec'), cls.gate)  # noqa: S102

    def test_policy(self):
        decide = self.gate['decide']
        cases = [
            ('draft', True, 'reader', [summary(findings='true')], [], True, 'pending'),
            ('missing', False, 'reader', [], [], False, 'pending'),
            ('old SHA', False, 'reader', [summary(sha='b' * 40)], [], False, 'pending'),
            ('in progress', False, 'reader', [summary(status='in_progress')], [], False, 'pending'),
            ('unresolved marker', False, 'reader', [summary(findings='true')], [], False, 'failure'),
            ('unresolved thread', False, 'reader', [summary()], [], True, 'failure'),
            ('clean', False, 'reader', [summary()], [], False, 'success'),
            ('unknown flag', False, 'reader', [summary(findings='null')], [], False, 'pending'),
            ('untrusted marker', False, 'reader', [summary(login='reader')], [], False, 'pending'),
            ('latest update', False, 'reader', [summary(time='2'), summary(findings='true')], [], False, 'success'),
            ('malformed update', False, 'reader', [summary(), dict(summary(time='2'), body='<!-- codex-review-state:v1 {broken} -->')],
             [], False, 'pending'),
            ('Actions bot', False, 'github-actions[bot]', [], [], False, 'success'),
            ('textbook bot', False, 'maokami-pl-textbook[bot]', [], [], False, 'success'),
            ('other app', False, 'other-textbook[bot]', [], [], False, 'pending'),
            ('bot with review', False, 'github-actions[bot]', [], [{'user': {'login': CODEX}}], False, 'pending'),
            ('bot with comment', False, 'github-actions[bot]', [dict(summary(), body='Starting review')], [], False, 'pending'),
        ]
        for label, draft, author, comments, reviews, unresolved, expected in cases:
            with self.subTest(label=label):
                pr = {'draft': draft, 'user': {'login': author}, 'head': {'sha': HEAD}}
                self.assertEqual(decide(pr, comments, reviews, unresolved, unresolved)[0], expected)

    def test_rejects_user_edited_latest_marker_without_restoring_old_success(self):
        decide = self.gate['decide']
        pr = {'draft': False, 'user': {'login': 'reader'}, 'head': {'sha': HEAD}}
        older = summary()
        for editor, expected in ((READER_ACTOR, 'pending'), (CODEX_ACTOR, 'success'), (None, 'success'),
                                 (dict(CODEX_ACTOR, __typename='User'), 'pending')):
            with self.subTest(editor=editor):
                latest = dict(summary(time='2'), editor=editor, lastEditedAt='2')
                self.assertEqual(decide(pr, [older, latest], [], False, False)[0], expected)

    def test_issue_comment_pages_include_editor_and_edit_times(self):
        rows = [summary(), dict(summary(time='2'), editor=READER_ACTOR, lastEditedAt='2')]
        requests = []

        def query(document, **variables):
            self.assertIn('author { __typename login } editor { __typename login }', document)
            self.assertIn('updatedAt lastEditedAt body', document)
            requests.append(variables)
            cursor = variables['cursor']
            nodes = connection([rows[1]]) if cursor else connection([rows[0]], 'next')
            return {'repository': {'pullRequest': {'comments': nodes}}}

        with patch.dict(self.gate, graphql=query):
            self.assertEqual(list(self.gate['issue_comments']('owner/book', 128)), rows)
        self.assertEqual([call['cursor'] for call in requests], [None, 'next'])

    def test_thread_and_comment_pagination(self):
        requests = []

        def query(document, **variables):
            requests.append(variables)
            if 'thread' in variables:
                self.assertEqual(variables, {'thread': 'thread-id', 'cursor': 'reply'})
                return {'node': {'comments': connection([{'author': CODEX_ACTOR}])}}
            if variables['cursor'] is None:
                return {'repository': {'pullRequest': {'reviewThreads': connection(
                    [thread(resolved=True), thread(outdated=True)], 'later')}}}
            self.assertEqual(variables['cursor'], 'later')
            return {'repository': {'pullRequest': {'reviewThreads': connection(
                [thread(authors=(READER_ACTOR,), cursor='reply')])}}}

        with patch.dict(self.gate, graphql=query):
            activity, unresolved = self.gate['thread_activity']('owner/book', 128)
        self.assertTrue(activity)
        self.assertEqual([row['id'] for row in unresolved], ['thread-id'])
        self.assertEqual(len(requests), 3)

    def test_only_active_codex_threads_count_as_findings(self):
        nodes = [thread(resolved=True), thread(outdated=True), thread(authors=(READER_ACTOR,)),
                 thread(authors=(dict(CODEX_ACTOR, __typename='User'),))]
        with patch.dict(self.gate, graphql=lambda *a, **kw: {
                'repository': {'pullRequest': {'reviewThreads': connection(nodes)}}}):
            self.assertEqual(self.gate['thread_activity']('owner/book', 128), (True, []))

    def test_pr_number_from_each_event(self):
        number = self.gate['pull_number']
        for event in (
            {'pull_request': {'number': 128}},
            {'issue': {'number': 128, 'pull_request': {'url': 'pr'}}},
            {'inputs': {'pr_number': '128'}},
        ):
            self.assertEqual(number(event), 128)
        for event in ({'issue': {'number': 128}}, {'inputs': {'pr_number': '128.5'}}, {}):
            self.assertIsNone(number(event))

    def test_publication_rechecks_current_head_and_fails_closed_on_missing_evidence(self):
        repo = 'owner/book'
        path = f'/repos/{repo}/pulls/128'
        current = {'state': 'open', 'draft': False, 'head': {'sha': HEAD, 'repo': {'full_name': repo}},
                   'user': {'login': 'reader'}}
        for scenario in ('clean', 'head moved', 'converted to draft', 'draft', 'closed', 'read failed'):
            with self.subTest(scenario=scenario):
                initial = dict(current, draft=scenario == 'draft')
                latest = initial
                if scenario == 'head moved':
                    latest = dict(initial, head={'sha': 'b' * 40})
                if scenario == 'converted to draft':
                    latest = dict(initial, draft=True)
                if scenario == 'closed':
                    initial = dict(initial, state='closed')
                responses = iter([initial, latest])
                writes = []

                def api(route, payload=None, *, writes=writes, responses=responses):
                    if payload:
                        writes.append((route, payload['context'], payload['state']))
                        return {}
                    self.assertEqual(route, path)
                    return next(responses)

                def pages(route, *, scenario=scenario):
                    if scenario == 'read failed':
                        raise OSError('review endpoint unavailable')
                    self.assertTrue(route.endswith('/reviews'))
                    return []

                with patch.dict(self.gate, api=api, pages=pages, issue_comments=lambda *args: [summary()],
                                thread_activity=lambda *args: (False, [])):
                    if scenario == 'read failed':
                        with self.assertRaises(OSError):
                            self.gate['publish'](repo, 128)
                    else:
                        self.gate['publish'](repo, 128)
                expected = {'clean': 'success', 'draft': 'pending', 'read failed': 'pending'}.get(scenario)
                self.assertEqual(writes, [(f'/repos/{repo}/statuses/{HEAD}', 'Codex review', expected)] if expected else [])

    def test_rest_pagination(self):
        first = [{'id': n} for n in range(100)]
        second = [{'id': 101}]
        calls = []

        def api(route):
            calls.append(route)
            return first if len(calls) == 1 else second

        with patch.dict(self.gate, api=api):
            self.assertEqual(list(self.gate['pages']('/comments')), first + second)
        self.assertEqual(calls, ['/comments?per_page=100&page=1', '/comments?per_page=100&page=2'])

    def test_graphql_partial_errors_are_not_treated_as_clean_review(self):
        with (
            patch.dict(self.gate, api=lambda *args: {'data': {}, 'errors': [{}]}),
            self.assertRaises(RuntimeError),
        ):
            self.gate['graphql']('query')

    def test_fork_token_permission_notice_does_not_mask_same_repo_error(self):
        repo = 'owner/book'
        for fork in (False, True):
            with self.subTest(fork=fork):
                head_repo = 'reader/book' if fork else repo
                pr = {'state': 'open', 'draft': True, 'head': {'sha': HEAD, 'repo': {'full_name': head_repo}},
                      'user': {'login': 'reader'}}

                def api(route, payload=None, *, pr=pr):
                    if payload:
                        raise HTTPError(route, 403, 'Forbidden', {}, None)
                    return pr

                with patch.dict(self.gate, api=api):
                    if fork:
                        self.gate['publish'](repo, 128)
                    else:
                        with self.assertRaises(HTTPError):
                            self.gate['publish'](repo, 128)

    def test_workflow_schedules_reconciliation_every_thirty_minutes(self):
        triggers = yaml.load(WORKFLOW.read_text(), Loader=yaml.BaseLoader)['on']
        self.assertEqual(triggers.get('schedule'), [{'cron': '*/30 * * * *'}])

    def test_scheduled_publication_uses_latest_codex_status_after_thread_resolution(self):
        repo = 'owner/book'
        pr = {'state': 'open', 'draft': False, 'head': {'sha': HEAD}, 'user': {'login': 'reader'}}
        path = f'/repos/{repo}/pulls/128'
        status_path = f'/repos/{repo}/commits/{HEAD}/statuses'
        old = {'context': 'Codex review', 'state': 'failure', 'description': 'Unresolved Codex review findings'}
        clean = dict(old, state='success', description='Codex review completed on current HEAD')
        for resolved, current, expected in (
            (False, [old], []),
            (True, [old, clean], [clean]),
            (True, [clean, old], []),
            (True, [], [clean]),
            (True, [dict(clean, description='Old wording')], [clean]),
        ):
            evidence = {'repository': {'pullRequest': {
                'reviewThreads': connection([thread(resolved=resolved)]),
            }}}
            api = Mock(return_value=pr)
            pages = Mock(side_effect=[[], [dict(old, context='Other check'), *current]])
            with (
                self.subTest(resolved=resolved, current=current),
                patch.dict('os.environ', GITHUB_EVENT_NAME='schedule'),
                patch.dict(self.gate, issue_comments=Mock(return_value=[summary()]),
                           graphql=Mock(return_value=evidence), api=api, pages=pages),
            ):
                self.gate['publish'](repo, 128)
                writes = [call.args[1] for call in api.call_args_list if len(call.args) == 2]
                self.assertEqual(writes, expected)
                pages.assert_any_call(status_path)
                api.assert_any_call(path)

    def test_schedule_routes_each_matrix_number_without_an_event_pr(self):
        publish = Mock()
        with patch.dict(self.gate, publish=publish):
            for number in (128, 152):
                with patch.dict('os.environ', {'GITHUB_EVENT_NAME': 'schedule',
                                                'GITHUB_REPOSITORY': 'owner/book',
                                                'SCHEDULED_PR': str(number)}, clear=True):
                    self.gate['main']()
        self.assertEqual([call.args for call in publish.call_args_list], [('owner/book', 128), ('owner/book', 152)])

    def test_publish_auto_resolves_only_eligible_prior_codex_threads(self):
        repo = 'owner/book'
        head = HEAD
        prior = 'b' * 40
        reviewed_at = '2026-12-14T01:05:00Z'
        clean = summary(time=reviewed_at, any_findings='false')
        root = {'author': CODEX_ACTOR, 'createdAt': '2026-12-14T01:00:00Z', 'originalCommit': {'oid': prior}}
        pr = {'state': 'open', 'draft': False, 'head': {'sha': head, 'repo': {'full_name': repo}},
              'user': {'login': 'reader'}}

        def review_thread(*comments, cursor=None, total=None, **flags):
            result = thread(authors=(), **flags)
            result['comments'] = dict(connection(list(comments), cursor),
                                      totalCount=len(comments) if total is None else total)
            return result

        eligible = review_thread(root)
        current = dict(review_thread(dict(root, originalCommit={'oid': head})), id='thread-current')
        human_reply = review_thread(root, {'author': READER_ACTOR})
        stale_summary = summary(sha=prior, time=reviewed_at, any_findings='false')
        def status(value):
            return f'/repos/{repo}/statuses/{head}', value

        for label, snapshot, comment, threads, fresh, mutation, expected in (
            ('old Codex thread', pr, clean, [eligible], eligible, True, (['thread-id'], status('success'))),
            ('bot replies only', pr, clean, [review_thread(root, root)], review_thread(root, root), True,
             (['thread-id'], status('success'))),
            ('current head finding', pr, clean, [current], current, True, ([], status('failure'))),
            ('human reply', pr, clean, [human_reply], human_reply, True, ([], status('failure'))),
            ('human reply just arrived', pr, clean, [eligible], human_reply, True, ([], status('failure'))),
            ('thread already resolved', pr, clean, [eligible], review_thread(root, resolved=True), True,
             ([], status('success'))),
            ('partial thread', pr, clean, [review_thread(root, cursor='next', total=2)], eligible, True,
             ([], status('failure'))),
            ('count mismatch', pr, clean, [review_thread(root, total=2)], eligible, True, ([], status('failure'))),
            ('human started thread', pr, clean, [review_thread({'author': READER_ACTOR}, root)], eligible, True,
             ([], status('failure'))),
            ('missing SHA', pr, clean, [review_thread(dict(root, originalCommit=None))], eligible, True,
             ([], status('failure'))),
            ('raises at equal time', pr, clean, [review_thread(dict(root, createdAt=reviewed_at))], eligible, True,
             ([], status('failure'))),
            ('old summary', pr, stale_summary, [eligible], eligible, True, ([], status('failure'))),
            ('incomplete current summary', pr, summary(time=reviewed_at, any_findings='false', status='in_progress'),
             [eligible], eligible, True, ([], status('failure'))),
            ('unresolved marker', pr, summary(time=reviewed_at, findings='true', any_findings='false'), [eligible],
             eligible, True, ([], status('failure'))),
            ('any findings', pr, summary(time=reviewed_at, any_findings='true'), [eligible], eligible, True,
             ([], status('failure'))),
            ('missing any flag', pr, summary(time=reviewed_at), [eligible], eligible, True, ([], status('failure'))),
            ('user edited summary', pr, dict(clean, editor=READER_ACTOR), [eligible], eligible, True,
             ([], status('failure'))),
            ('draft', dict(pr, draft=True), clean, [eligible], eligible, True, ([], status('pending'))),
            ('outdated', pr, clean, [review_thread(root, outdated=True)], eligible, True, ([], status('success'))),
            ('resolved', pr, clean, [review_thread(root, resolved=True)], eligible, True, ([], status('success'))),
            ('403', pr, clean, [eligible], eligible, HTTPError('api', 403, 'Forbidden', {}, None),
             (['thread-id'], status('failure'))),
            ('GraphQL error', pr, clean, [eligible], eligible, RuntimeError('GitHub API error'),
             (['thread-id'], status('failure'))),
            ('unconfirmed success', pr, clean, [eligible], eligible, False, (['thread-id'], status('failure'))),
            ('protected thread still active', pr, clean, [eligible, current], eligible, True,
             (['thread-id'], status('failure'))),
        ):
            with self.subTest(label=label):
                mutations = []
                receipts = []

                def query(document, *, threads=threads, fresh=fresh, mutation=mutation, mutations=mutations, **variables):
                    if 'resolveReviewThread' in document:
                        mutations.append(variables['id'])
                        if isinstance(mutation, Exception):
                            raise mutation
                        return {'resolveReviewThread': {'thread': {'isResolved': mutation}}}
                    self.assertIn('createdAt originalCommit { oid }', document)
                    self.assertIn('totalCount pageInfo', document)
                    if 'reviewThreads' in document:
                        return {'repository': {'pullRequest': {'reviewThreads': connection(threads)}}}
                    return {'node': fresh}

                def api(path, payload=None, *, snapshot=snapshot, receipts=receipts):
                    if payload is not None:
                        receipts.append((path, payload['state']))
                        return {}
                    return snapshot

                with patch.dict(self.gate, api=api, graphql=query, pages=Mock(return_value=[]),
                                issue_comments=Mock(return_value=[comment])):
                    self.gate['publish'](repo, 128)
                self.assertEqual((mutations, receipts[0]), expected)

    def test_revalidates_head_before_mutation(self):
        reviewed_at = '2026-12-14T01:05:00Z'
        repo = 'owner/book'
        pr = {'state': 'open', 'draft': False, 'head': {'sha': HEAD}, 'user': {'login': 'reader'}}
        updated = dict(pr, head={'sha': 'c' * 40})
        earlier = thread()
        earlier['comments']['totalCount'] = 1
        earlier['comments']['nodes'][0].update(createdAt='2026-12-14T01:00:00Z', originalCommit={'oid': 'b' * 40})
        api = Mock(side_effect=[pr, updated, updated])
        gql = Mock(side_effect=[{'repository': {'pullRequest': {'reviewThreads': connection([earlier])}}},
                                {'node': earlier}])
        with patch.dict(self.gate, api=api, graphql=gql, pages=Mock(return_value=[]),
                        issue_comments=Mock(return_value=[summary(time=reviewed_at, any_findings='false')])):
            self.gate['publish'](repo, 128)
        self.assertEqual(gql.call_count, 2)
        self.assertTrue(all(len(call.args) == 1 for call in api.call_args_list))
