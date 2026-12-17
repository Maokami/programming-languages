import sys
from pathlib import Path
import unittest
from unittest.mock import patch
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import reader_feedback as f
import feedback_actions as actions


class IntakeTests(unittest.TestCase):
    def item(self):
        return {'number': 1, 'title': 'Session 01', 'body': 'Question', 'html_url': 'https://github.com/Maokami/programming-languages/discussions/1'}

    def test_bot_reply_does_not_requeue_and_human_edit_does(self):
        item = self.item()
        comment = {'id': 1, 'body': 'Why?', 'user': {'login': 'reader', 'type': 'User'}}
        before = f.snapshot('discussion', item, [comment])
        bot = {'id': 2, 'body': 'Proposal ready', 'user': {'login': 'github-actions[bot]', 'type': 'Bot'}}
        self.assertEqual(before, f.snapshot('discussion', item, [comment, bot]))
        comment['body'] = 'Why? Here is a counterexample.'
        self.assertNotEqual(before['key'], f.snapshot('discussion', item, [comment])['key'])

    def test_web_intake_issue_is_collected_without_trusting_its_bot(self):
        bot = {'login': 'pl-reader-intake[bot]', 'type': 'Bot'}
        issue = dict(self.item(), user=bot, state='open', labels=[{'name': 'textbook feedback'}],
                     html_url=f'{f.REPO_URL}issues/1')
        event = {'action': 'opened', 'sender': bot, 'issue': issue}
        self.assertFalse(f.event_qualifies('issues', event))
        self.assertFalse(f.automation_author(issue))
        self.assertTrue(f.event_qualifies('schedule', {}))
        with patch.object(f, 'pages', side_effect=[[issue], [], []]), \
                patch.object(f, 'api', return_value={'state': 'closed'}):
            self.assertEqual(f.collect(), [f.snapshot('issue', issue, [])])

    def test_closed_proposals_deduplicate_but_forged_markers_do_not(self):
        item = f.snapshot('issue', self.item(), [])
        pr = {'body': '<!-- reader-feedback: ' + item['key'] + ' -->', 'state': 'closed',
              'user': {'login': 'reader'}, 'labels': [{'name': f.LABEL}]}
        self.assertEqual(f.pending([item], [pr]), [item])
        pr['user']['login'] = 'github-actions[bot]'
        self.assertEqual(f.pending([item], [pr]), [])

    def test_paginated_rest(self):
        with patch.object(f, 'api', side_effect=[list(range(100)), [101]]) as call:
            self.assertEqual(len(f.pages('repos/a/b/issues?state=open')), 101)
            self.assertIn('&per_page=100&page=2', call.call_args.args[0])

    def test_only_trusted_workflow_fallback_issues_block(self):
        issue = {'html_url': 'https://example.com/17',
                 'user': {'login': 'github-actions[bot]'},
                 'labels': [{'name': f.LABEL}],
                 'body': '<!-- gh-aw-workflow-id: reader-feedback -->'}
        forged = dict(issue, user={'login': 'reader'})
        pr = dict(issue, pull_request={})
        unrelated = dict(issue, body='Other workflow')
        with patch.object(f, 'pages', return_value=[issue, forged, pr, unrelated]):
            self.assertEqual(f.blocked_proposals(), [issue])

    def test_blocked_intake_does_not_collect_or_run_ai(self):
        with patch.dict(f.os.environ, {'SMOKE_TEST': 'false', 'GITHUB_OUTPUT': ''}), \
                patch.object(f, 'blocked_proposals', return_value=[{'html_url': 'https://example.com/17'}]), \
                patch.object(f, 'collect') as collect, \
                patch.object(f, 'pages', return_value=[]), patch('builtins.print') as output:
            f.main()
            collect.assert_not_called()
            self.assertFalse(f.json.loads(output.call_args_list[0].args[0])['run'])

    def test_graphql_paginates_replies_and_root_comments(self):
        def conn(nodes, more=False, cursor=None):
            return {'nodes': nodes, 'pageInfo': {'hasNextPage': more, 'endCursor': cursor}}
        first = {'id': 'root1', 'body': 'question', 'author': {'login': 'reader'},
                 'replies': conn([{'id': 'reply1', 'body': 'first'}], True, 'r1')}
        responses = [
            {'data': {'repository': {'discussion': {'comments': conn([first], True, 'c1')}}}},
            {'data': {'node': {'replies': conn([{'id': 'reply2', 'body': 'later'}])}}},
            {'data': {'repository': {'discussion': {'comments': conn([])}}}},
        ]
        with patch.object(f, 'api', side_effect=responses) as call:
            posts = f.discussion_comments(1)
        self.assertEqual([p['id'] for p in posts], ['root1', 'reply1', 'reply2'])
        self.assertEqual(call.call_args_list[1].args[1]['variables']['cursor'], 'r1')
        self.assertEqual(call.call_args_list[2].args[1]['variables']['cursor'], 'c1')

    def test_graphql_errors_fail_closed(self):
        with patch.object(f, 'api', return_value={'errors': [{'message': 'rate limit'}]}):
            with self.assertRaises(RuntimeError):
                f.discussion_comments(1)

    def test_graphql_bot_identity_is_excluded(self):
        self.assertFalse(f.human({'author': {'login': 'robot', '__typename': 'Bot'}}))

    def test_source_markers_are_restricted_and_unique(self):
        self.assertEqual(actions.sources({'user': {'login': 'github-actions[bot]'}, 'body': '<!-- reader-source: issue:42 -->\n<!-- reader-source: issue:42 -->\n<!-- reader-source: other:4 -->'}), [('issue', '42')])

    def test_publication_is_not_claimed_on_merge(self):
        pr = {'number': 5, 'state': 'closed', 'merged_at': 'date', 'html_url': 'https://example.com/5'}
        self.assertNotIn('게시가 완료', actions.notification(pr))
        self.assertIn('게시가 완료', actions.notification(pr, published=True))

    def test_review_records_recover_omitted_markers_for_dedup_and_notification(self):
        item = f.snapshot('issue', self.item(), [])
        pr = {'number': 24, 'body': 'No machine-readable markers',
              'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        changed = {'filename': f'feedback/reviews/{item["key"]}.json', 'status': 'added', 'sha': 'blob-sha'}
        record = {'key': item['key'], 'source_url': f'https://github.com/{f.REPO}/issues/13'}
        blob = {'encoding': 'base64', 'size': 300,
                'content': f.base64.b64encode(f.json.dumps(record).encode()).decode()}
        with patch.object(f, 'pages', return_value=[changed]), patch.object(f, 'api', return_value=blob):
            self.assertEqual(f.pending([item], [pr]), [])
            self.assertEqual(actions.sources(pr), [('issue', '13')])
            record['source_url'] = f.LEGACY_URL + 'issues/13'
            blob['content'] = f.base64.b64encode(f.json.dumps(record).encode()).decode()
            self.assertEqual(f.proposal_records(pr)[0]['url'], f.REPO_URL + 'issues/13')
            record['source_url'] = 'https://github.com/someone/else/issues/13'
            blob['content'] = f.base64.b64encode(f.json.dumps(record).encode()).decode()
            with self.assertRaises(ValueError):
                f.proposal_records(pr)
            record['source_url'] = f'https://github.com/{f.REPO}/issues/13'
            record['key'] = '0' * 64
            blob['content'] = f.base64.b64encode(f.json.dumps(record).encode()).decode()
            with self.assertRaises(ValueError):
                f.proposal_records(pr)

    def test_smoke_record_is_not_a_reader_source(self):
        pr = {'number': 21, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        with patch.object(f, 'pages', return_value=[{'filename': 'feedback/reviews/smoke-123.json', 'status': 'added'}]), \
                patch.object(f, 'api') as api:
            self.assertEqual(f.proposal_records(pr), [])
            api.assert_not_called()

    def test_resolve_contributor_for_human_and_intake_bot(self):
        human_issue = dict(self.item(), user={'login': 'Maokami', 'type': 'User'},
                           body='Issue text\n\nCredit: Fake Name')
        self.assertEqual(f.resolve_contributor(human_issue), '@Maokami')
        self.assertEqual(f.snapshot('issue', human_issue, [])['contributor'], '@Maokami')

        marker = '<!-- reader-intake: ' + ('a' * 43) + ' -->'
        bot = {'login': 'maokami-pl-reader-intake[bot]', 'type': 'Bot', 'id': f.READER_INTAKE_BOT_ID}
        named = dict(self.item(), user=bot, state='open', labels=[{'name': 'textbook feedback'}],
                     body=f'질문 내용\n\nSession: 01\n\nEdition: ko\n\nRevision: {"a" * 40}\n\nKind: question\n\nCredit: 홍길동 (KAIST)\n\n{marker}')
        self.assertTrue(f.event_qualifies('issues', {'action': 'opened', 'sender': bot, 'issue': named}))
        self.assertEqual(f.resolve_contributor(named), '홍길동 (KAIST)')
        self.assertEqual(f.snapshot('issue', named, [])['contributor'], '홍길동 (KAIST)')

        anon = dict(self.item(), user=bot, state='open', labels=[{'name': 'textbook feedback'}],
                    body=f'질문 내용\n\nSession: 01\n\nEdition: ko\n\nRevision: {"a" * 40}\n\nKind: question\n\n{marker}')
        self.assertTrue(f.event_qualifies('issues', {'action': 'opened', 'sender': bot, 'issue': anon}))
        self.assertIsNone(f.resolve_contributor(anon))
        self.assertIsNone(f.snapshot('issue', anon, [])['contributor'])

        # Quoted Credit line inside reader quote must not be mistaken for Credit metadata.
        quoted = dict(self.item(), user=bot, body='> Credit: Fake\n\nReal question')
        self.assertIsNone(f.resolve_contributor(quoted))

        # Unsafe Credit line (mention/link/overlong/obfuscated) is ignored -> anonymous.
        for bad in ('@someone', 'https://evil.com', 'evil.org', 'a' * 41, '#12',
                    'evil\u200b.com', 'evil**.io', 'http\u200b://x'):
            unsafe = dict(self.item(), user=bot, body=f'Q\n\nCredit: {bad}\n\n{marker}')
            self.assertIsNone(f.resolve_contributor(unsafe), bad)

    def test_snapshot_key_is_unchanged_by_user_field(self):
        base = self.item()
        with_user = dict(base, user={'login': 'alice', 'type': 'User'})
        self.assertEqual(f.snapshot('issue', base, [])['key'], f.snapshot('issue', with_user, [])['key'])

    def test_proposal_records_validates_contributor_field(self):
        key = 'a' * 64
        pr = {'number': 25, 'body': '', 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        changed = {'filename': f'feedback/reviews/{key}.json', 'status': 'added', 'sha': 'blob-sha'}

        def run(record):
            blob = {'encoding': 'base64', 'size': 300,
                    'content': f.base64.b64encode(f.json.dumps(record).encode()).decode()}
            with patch.object(f, 'pages', return_value=[changed]), patch.object(f, 'api', return_value=blob):
                return f.proposal_records(pr)

        base = {'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/13'}
        for value in (None, '@Maokami', '홍길동 (KAIST)'):
            rec = dict(base, contributor=value)
            self.assertEqual(run(rec)[0]['contributor'], value)
        self.assertIsNone(run(base)[0]['contributor'])

        for bad in ('@bad user', '<b>html</b>', 'https://evil.com', 'a' * 41, '', 123):
            with self.assertRaises(ValueError, msg=repr(bad)):
                run(dict(base, contributor=bad))

    def test_sanitize_credit_invariants_and_idempotence(self):
        samples = [
            '홍길동', 'Alice Kim', 'Kim (KAIST)', '<b>Alice</b>', '**bold** `code` ~x~',
            'a\nb\tc\u202ed', '***<>***', '   ', '가' * 40, '가' * 41, '@alice',
            'https://example.com', 'www.example.com', 'evil.io', 'see #12', 'a_b-c. d',
        ]
        for raw in samples:
            cleaned = f.sanitize_credit(raw)
            if cleaned is not None:
                self.assertLessEqual(len(cleaned), f.MAX_CREDIT_LENGTH)
                self.assertEqual(cleaned, f.sanitize_credit(cleaned))
                self.assertEqual(f.validate_contributor(cleaned), cleaned)
                self.assertNotIn('@', cleaned)
                self.assertNotRegex(cleaned, r'[\r\n\t<>[\]`*_~\\|!#]')
                self.assertIsNone(f.CREDIT_LINK.search(cleaned))
                self.assertIsNone(f.CREDIT_AUTOLINK.search(cleaned))


try:
    from hypothesis import given, seed, settings, strategies as st
except ImportError:  # System CI runs stdlib unittest without hypothesis.
    given = None

if given is not None:
    class CreditPropertyTests(unittest.TestCase):
        @seed(20261217)
        @settings(max_examples=250, deadline=None)
        @given(st.text(max_size=60))
        def test_sanitize_credit_output_satisfies_invariants(self, raw):
            cleaned = f.sanitize_credit(raw)
            if cleaned is None:
                return
            self.assertTrue(1 <= len(cleaned) <= f.MAX_CREDIT_LENGTH)
            self.assertEqual(f.sanitize_credit(cleaned), cleaned)
            self.assertEqual(f.validate_contributor(cleaned), cleaned)
            self.assertNotIn('@', cleaned)
            self.assertNotRegex(cleaned, r'[\r\n\t<>[\]`*_~\\|!#]')
            self.assertIsNone(f.CREDIT_LINK.search(cleaned))
            self.assertIsNone(f.CREDIT_AUTOLINK.search(cleaned))


if __name__ == '__main__':
    unittest.main()
