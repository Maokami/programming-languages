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
        pr = {'number': 24, 'state': 'closed', 'body': 'No machine-readable markers',
              'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        changed = {'filename': f'feedback/reviews/{item["key"]}.json', 'status': 'added', 'sha': 'blob-sha'}
        record = {'key': item['key'], 'source_url': f'https://github.com/{f.REPO}/issues/13'}
        blob = {'encoding': 'base64', 'size': 300,
                'content': f.base64.b64encode(f.json.dumps(record).encode()).decode()}
        source_issue = {'number': 13, 'user': {'login': 'Maokami', 'type': 'User'}, 'body': 'Fix'}

        def fake_api(path, payload=None):
            if path.endswith('/git/blobs/blob-sha'):
                return blob
            if path == f'repos/{f.REPO}/issues/13':
                return source_issue
            raise AssertionError(f'Unexpected api call: {path}')

        with patch.object(f, 'pages', return_value=[changed]), patch.object(f, 'api', side_effect=fake_api):
            self.assertEqual(f.pending([item], [pr]), [])
            self.assertEqual(actions.sources(pr), [('issue', '13')])
            record['source_url'] = f.LEGACY_URL + 'issues/13'
            blob['content'] = f.base64.b64encode(f.json.dumps(record).encode()).decode()
            recovered = f.proposal_records(pr)[0]
            self.assertEqual(recovered['url'], f.REPO_URL + 'issues/13')
            # F3: closed legacy record omitting contributor resolves it from source issue instead of None.
            self.assertEqual(recovered['contributor'], '@Maokami')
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

        # S3: body text Credit: line must not assign a name when intake tail omits Credit,
        # and intake tail takes precedence when both appear.
        body_spoof = dict(
            self.item(), user=bot,
            body=f'Credit: Terence Tao\n\nSession: 01\n\nEdition: ko\n\nRevision: {"a" * 40}\n\nKind: question\n\n{marker}',
        )
        self.assertIsNone(f.resolve_contributor(body_spoof))
        tail_wins = dict(
            self.item(), user=bot,
            body=f'Credit: Terence Tao\n\nSession: 01\n\nEdition: ko\n\nRevision: {"a" * 40}\n\nKind: question\n\nCredit: 홍길동\n\n{marker}',
        )
        self.assertEqual(f.resolve_contributor(tail_wins), '홍길동')

        # GraphQL bot without [bot] suffix must not be credited as @login.
        gql_bot = {'author': {'login': 'github-actions', '__typename': 'Bot'}, 'body': 'Approved review'}
        self.assertIsNone(f.resolve_contributor(gql_bot))

        # Unsafe Credit line (mention/link/overlong/obfuscated) is ignored -> anonymous.
        for bad in ('@someone', 'https://evil.com', 'evil.org', 'a' * 41, '#12',
                    'evil\u200b.com', 'evil**.io', 'http\u200b://x'):
            unsafe = dict(
                self.item(), user=bot,
                body=f'Q\n\nKind: question\n\nCredit: {bad}\n\n{marker}',
            )
            self.assertIsNone(f.resolve_contributor(unsafe), bad)

    def test_snapshot_key_is_unchanged_by_user_field(self):
        base = self.item()
        with_user = dict(base, user={'login': 'alice', 'type': 'User'})
        self.assertEqual(f.snapshot('issue', base, [])['key'], f.snapshot('issue', with_user, [])['key'])
        self.assertEqual(f.snapshot('issue', base, [])['note_hash'], f.note_content_hash(base['title'], base['body']))
        # Comment changes alter snapshot key without changing title/body note_hash.
        comment = {'id': 1, 'body': 'Follow-up', 'user': {'login': 'alice', 'type': 'User'}}
        self.assertEqual(f.snapshot('issue', base, [])['note_hash'], f.snapshot('issue', base, [comment])['note_hash'])
        self.assertNotEqual(f.note_content_hash('Title', 'Old'), f.note_content_hash('Title', 'New'))

    def test_intake_snapshot_file_written_for_non_smoke_run(self):
        from tempfile import TemporaryDirectory
        item = f.snapshot('issue', self.item(), [])
        with TemporaryDirectory() as tmp:
            snap_path = Path(tmp) / 'intake.json'
            with patch.dict(f.os.environ, {
                'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_EVENT_PATH': '',
                'GITHUB_OUTPUT': '', 'GITHUB_RUN_ID': '555', 'SMOKE_TEST': 'false',
                'HAS_KEY': 'true', 'INTAKE_SNAPSHOT_PATH': str(snap_path),
            }), patch.object(f, 'pages', return_value=[]), \
                    patch.object(f, 'blocked_proposals', return_value=[]), \
                    patch.object(f, 'collect', return_value=[item]), \
                    patch('builtins.print'):
                f.main()
            payload = f.json.loads(snap_path.read_text(encoding='utf-8'))
            self.assertEqual(payload['run_id'], '555')
            self.assertTrue(payload['collected_at'].endswith('Z'))
            self.assertEqual(payload['items'], [item])

    def test_proposal_records_validates_contributor_field(self):
        key = 'a' * 64
        pr = {'number': 25, 'body': '', 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}]}
        changed = {'filename': f'feedback/reviews/{key}.json', 'status': 'added', 'sha': 'blob-sha'}
        marker = '<!-- reader-intake: ' + ('a' * 43) + ' -->'
        bot = {'login': 'maokami-pl-reader-intake[bot]', 'type': 'Bot', 'id': f.READER_INTAKE_BOT_ID}
        sources = {
            f'repos/{f.REPO}/issues/13': {'number': 13, 'user': {'login': 'Maokami', 'type': 'User'}, 'body': 'Fix typo'},
            f'repos/{f.REPO}/issues/14': {
                'number': 14, 'user': bot,
                'body': f'Q\n\nKind: question\n\nCredit: 홍길동 (KAIST)\n\n{marker}',
            },
            f'repos/{f.REPO}/issues/15': {
                'number': 15, 'user': bot,
                'body': f'Q\n\nKind: question\n\n{marker}',
            },
        }

        def run(record):
            blob = {'encoding': 'base64', 'size': 300,
                    'content': f.base64.b64encode(f.json.dumps(record).encode()).decode()}

            def fake_api(path, payload=None):
                if path == 'repos/' + f.REPO + '/git/blobs/blob-sha':
                    return blob
                if path in sources:
                    return sources[path]
                raise AssertionError(f'Unexpected api call: {path}')

            with patch.object(f, 'pages', return_value=[changed]), patch.object(f, 'api', side_effect=fake_api):
                return f.proposal_records(pr)

        # Matching source contributors succeed.
        self.assertEqual(run({'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/13', 'contributor': '@Maokami'})[0]['contributor'], '@Maokami')
        self.assertEqual(run({'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/14', 'contributor': '홍길동 (KAIST)'})[0]['contributor'], '홍길동 (KAIST)')
        self.assertIsNone(run({'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/15', 'contributor': None})[0]['contributor'])
        # F3: record omitting contributor fills it from the authoritative source post via resolve_contributor
        # instead of silently anonymizing direct GitHub issues as None.
        self.assertEqual(run({'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/13'})[0]['contributor'], '@Maokami')
        self.assertEqual(run({'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/14'})[0]['contributor'], '홍길동 (KAIST)')
        self.assertIsNone(run({'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/15'})[0]['contributor'])

        # Forged or mismatched contributor against the source issue is rejected (S4).
        for issue_num, forged in (
            (13, '@SomeoneElse'),
            (13, None),
            (14, 'Terence Tao'),
            (15, '@Maokami'),
            (15, 'Terence Tao'),
        ):
            with self.assertRaises(ValueError, msg=(issue_num, forged)):
                run({'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/{issue_num}', 'contributor': forged})

        # Syntactically unsafe contributor values are rejected before/during validation.
        base = {'key': key, 'source_url': f'https://github.com/{f.REPO}/issues/13'}
        for bad in ('@bad user', '<b>html</b>', 'https://evil.com', 'a' * 41, '', 123):
            with self.assertRaises(ValueError, msg=repr(bad)):
                run(dict(base, contributor=bad))

        # Discussion comment source verification (S4): bot comment resolves to None, forged @login fails.
        comment_url = f'https://github.com/{f.REPO}/discussions/1#discussioncomment-99'
        with patch.object(f, 'discussion_comments', return_value=[
            {'url': comment_url, 'author': {'login': 'github-actions', '__typename': 'Bot'}, 'body': 'Approved'},
        ]):
            self.assertIsNone(run({'key': key, 'source_url': comment_url, 'contributor': None})[0]['contributor'])
            with self.assertRaises(ValueError):
                run({'key': key, 'source_url': comment_url, 'contributor': '@Maokami'})

    def test_sanitize_credit_matches_worker_js_including_unicode_case_folding(self):
        import json as _json
        import subprocess
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))
        import review_index

        samples = [
            '홍길동', 'Alice Kim', 'Kim (KAIST)', 'Alice & Bob', '<b>Alice</b>',
            '**bold** `code` ~x~', 'a\nb\tc\u202ed', '***<>***', '   ',
            '가' * 40, '가' * 41, '@alice', 'https://example.com', 'www.example.com',
            'evil.io', 'see #12', 'evil\u200b.com', 'evil**.io',
            # F1: Python re.IGNORECASE non-ASCII fold characters must match JS /i (ASCII only).
            'x.ſh', 'x.Kr', 'x.İo', 'x.ıo', 'x.sh', 'x.kr', 'x.io',
        ]
        script = (
            "import { sanitizeCredit } from './reader-intake/worker.mjs';"
            "const samples = JSON.parse(process.argv[1]);"
            "console.log(JSON.stringify(samples.map(s => { const r = sanitizeCredit(s); return r ? r : null; })));"
        )
        raw_out = subprocess.check_output(
            ['node', '--input-type=module', '-e', script, _json.dumps(samples, ensure_ascii=False)],
            cwd=str(Path(__file__).resolve().parents[1]), text=True,
        )
        js_results = _json.loads(raw_out)
        for sample, js_value in zip(samples, js_results):
            py_value = f.sanitize_credit(sample)
            self.assertEqual(py_value, js_value, f'JS/Python mismatch for {sample!r}: js={js_value!r} py={py_value!r}')
            if py_value is not None:
                self.assertEqual(review_index.validate_contributor(py_value), py_value, sample)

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
