from datetime import datetime, timedelta, timezone
from itertools import product
from pathlib import Path
import sys
import json
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import feedback_actions as actions
import reader_feedback as reader
import review_capacity as capacity


class RecoveryTests(unittest.TestCase):
    def test_graphql_errors_survive_gh_nonzero_exit(self):
        errors = [{'type': 'FORBIDDEN', 'message': 'Resource not accessible by integration'}]
        failure = actions.subprocess.CalledProcessError(1, ['gh', 'api'], output=json.dumps({'errors': errors}))
        with patch.object(actions, 'api', side_effect=failure):
            with self.assertRaises(actions.GraphQLError) as caught:
                actions.graphql('mutation', {})
            self.assertEqual(caught.exception.errors, errors)

    def test_forbidden_update_adds_one_reply_per_transition(self):
        post = {'id': 'old', 'body': 'marker\nold state', 'author': {'login': 'github-actions', '__typename': 'Bot'}}
        denied = actions.GraphQLError([{'type': 'FORBIDDEN', 'message': 'denied'}])
        body = 'marker\nPublished\n게시 리비전 [abc](commit/abc)'
        with patch.object(actions, 'discussion_comments', return_value=[post]) as posts, \
                patch.object(actions, 'api', return_value={'node_id': 'thread'}), \
                patch.object(actions, 'graphql', side_effect=[denied, {}]) as graphql:
            actions.notify_discussion('1', '', 'marker', body)
            self.assertIn('addDiscussionComment', graphql.call_args.args[0])
            reply = post | {'id': 'new', 'body': graphql.call_args.args[1]['body']}
            posts.return_value = [post, reply]
            graphql.reset_mock()
            actions.notify_discussion('1', '', 'marker', body.replace('abc', 'def'))
            graphql.assert_not_called()
            # A new phase (including reopening) must not be suppressed by an old notice.
            posts.return_value = [post, reply | {'body': 'marker\n변경안이 닫혔습니다.'}]
            graphql.side_effect = [denied, {}]
            actions.notify_discussion('1', '', 'marker', 'marker\nold state')
            self.assertEqual(graphql.call_args_list[0].args[1]['id'], 'new')
            self.assertIn('addDiscussionComment', graphql.call_args.args[0])

    def test_non_permission_graphql_failure_does_not_post_a_reply(self):
        post = {'id': 'old', 'body': 'marker\nold', 'author': {'login': 'github-actions', '__typename': 'Bot'}}
        with patch.object(actions, 'discussion_comments', return_value=[post]), \
                patch.object(actions, 'graphql', side_effect=actions.GraphQLError([{'type': 'RATE_LIMITED'}])) as graphql:
            with self.assertRaises(actions.GraphQLError):
                actions.notify_discussion('1', '', 'marker', 'marker\nnew')
            self.assertEqual(graphql.call_count, 1)

    def test_replayed_merge_event_cannot_downgrade_publication(self):
        post = {'id': 'published', 'body': 'marker\n게시 리비전 [abc](commit/abc)',
                'author': {'login': 'github-actions', '__typename': 'Bot'}}
        with patch.object(actions, 'discussion_comments', return_value=[post]), patch.object(actions, 'graphql') as graphql:
            actions.notify_discussion('1', '', 'marker', 'marker\n관리자가 승인했습니다. 교재 게시를 기다립니다.')
            graphql.assert_not_called()

    def test_missing_key_and_manual_mode_never_probe_or_buy_capacity(self):
        now = datetime.now(timezone.utc)
        with patch.object(capacity, 'api') as api:
            self.assertTrue(capacity.hold_reason('reader-feedback', {}, now))
            self.assertTrue(capacity.hold_reason('reader-feedback', {'HAS_KEY': 'true', 'TEXTBOOK_AI_MODE': 'manual'}, now))
            api.assert_not_called()

    def test_failure_holds_automatic_retries_and_human_dispatch_can_resume(self):
        now = datetime.now(timezone.utc)
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'a' * 40, 'GITHUB_EVENT_NAME': 'workflow_dispatch'}
        with patch.object(capacity, 'api', return_value={'workflow_runs': [{'html_url': 'run-1', 'conclusion': 'failure', 'id': 1, 'created_at': now.isoformat(), 'head_sha': env['GITHUB_SHA']}]}) as api, patch.object(capacity, 'infra_start_failure', return_value=False, create=True):
            self.assertIn('run-1', capacity.hold_reason('reader-feedback', env | {'GITHUB_ACTOR': 'github-actions[bot]'}, now))
            self.assertNotIn('head_sha=', api.call_args.args[0])
            self.assertIsNone(capacity.hold_reason('reader-feedback', env | {'GITHUB_ACTOR': 'maintainer'}, now))
            self.assertEqual(api.call_count, 1)

    def test_only_recent_model_failure_at_the_same_revision_holds(self):
        now = datetime(2026, 12, 2, 18, tzinfo=timezone.utc)
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'head'}
        for same, hours, failure, startup in product((True, False), (23, 24, 25), (True, False), (True, False)):
            run = {'id': 46928217536, 'head_sha': 'head' if same else 'other', 'html_url': 'run',
                   'created_at': (now - timedelta(hours=hours)).isoformat(),
                   'updated_at': now.isoformat(), 'event': 'schedule', 'actor': {'login': 'maintainer'},
                   'status': 'completed', 'run_attempt': 1,
                   'conclusion': 'failure' if failure else 'success'}
            def api(path, run=run):
                return {'jobs': []} if '/jobs?' in path else {'workflow_runs': [run]}
            with self.subTest(run=run, startup=startup), patch.object(capacity, 'api', side_effect=api), patch.object(
                    capacity, 'infra_start_failure', return_value=startup):
                self.assertEqual(bool(capacity.hold_reason('reader-feedback', env, now)), same and hours <= 24 and failure and not startup)

    def test_actions_api_failure_falls_back_without_model_activation(self):
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'a'*40}
        with patch.object(capacity, 'api', side_effect=capacity.subprocess.CalledProcessError(1, 'gh')):
            self.assertIn('unavailable', capacity.hold_reason('reader-feedback', env, datetime.now(timezone.utc)))

    def test_manual_summary_preserves_input_after_api_outage(self):
        item = {'kind': 'issue', 'number': 12, 'url': 'issue-12', 'key': 'a'*64}
        with patch.object(capacity, 'collect', return_value=[item]):
            self.assertIn('[issue #12](issue-12)', capacity.manual_queue('reader-feedback'))
        with patch.object(capacity, 'collect', side_effect=capacity.subprocess.CalledProcessError(1, 'gh')):
            self.assertIn('Open corrections on GitHub', capacity.manual_queue('reader-feedback'))

    def test_same_record_for_human_and_agent(self):
        pr = {'user': {'login': 'editor'}, 'labels': [{'name': reader.LABEL}], 'author_association': 'COLLABORATOR',
              'head': {'repo': {'full_name': reader.REPO}}, 'body': '<!-- reader-feedback: ' + 'f'*64 + ' -->'}
        with patch.object(reader, 'proposal_records', return_value=[{'key': 'f'*64}]):
            self.assertEqual(reader.pending([{'key': 'f'*64}], [pr]), [])
        fork = pr | {'head': {'repo': {'full_name': 'reader/fork'}}}
        self.assertFalse(reader.trusted_proposal(fork))
        self.assertTrue(reader.trusted_proposal(fork | {'merged_at': 'today'}))

    def test_no_change_is_distinct_from_published_manuscript(self):
        pr = {'number': 42, 'html_url': 'pr-42', 'merged_at': 'today'}
        for disposition in ('needs-discussion', 'no-change'):
            self.assertNotIn('교재에 반영되었습니다', actions.notification(pr, True, {'disposition': disposition}, 'a'*40))
        body = actions.notification(pr, True, {'disposition': 'change', 'target': 'chapter-01/#ch01-s4'}, 'b'*40)
        self.assertIn('chapter-01/#ch01-s4', body)
        self.assertIn('/commit/'+'b'*40, body)
        self.assertNotIn('Merge', body)

    def test_graphql_bot_comment_is_updated_in_place(self):
        pr = {'number': 24, 'html_url': 'pr-24', 'state': 'open', 'user': {'login': 'github-actions[bot]'}, 'body': '<!-- reader-source: discussion:1 -->'}
        old = {'id': 'comment', 'author': {'login': 'github-actions', '__typename': 'Bot'}, 'body': '<!-- reader-proposal: 24 -->'}
        with patch.object(actions, 'proposal_records', return_value=[]), patch.object(actions, 'discussion_comments',
                return_value=[old]), patch.object(actions, 'graphql') as graphql:
            actions.notify(pr)
            self.assertIn('updateDiscussionComment', graphql.call_args.args[0])
            self.assertEqual(graphql.call_args.args[1]['id'], 'comment')

    def test_approved_comment_gets_a_reply_on_the_original_thread(self):
        source = 'https://github.com/' + reader.REPO + '/discussions/1#discussioncomment-123'
        with patch.object(actions, 'discussion_comments', return_value=[{'id': 'root', 'url': source}]), \
                patch.object(actions, 'api', return_value={'node_id': 'thread'}), patch.object(actions, 'graphql') as graphql:
            actions.notify_discussion('1', source, 'marker', 'decision')
            self.assertEqual(graphql.call_args.args[1], {'id': 'thread', 'parent': 'root', 'body': 'decision'})

    def test_anthropic_api_key_preflight_blocks_bad_keys_without_leaking_secrets(self):
        import io
        from tempfile import TemporaryDirectory
        import urllib.error

        now = datetime(2026, 12, 29, 13, 30, tzinfo=timezone.utc)
        oauth_secret = 'sk-ant-' + 'oat01-' + ('S' * 16)
        invalid_secret = 'sk-ant-' + 'api03-' + ('K' * 16)
        valid_secret = 'sk-ant-' + 'api03-' + ('V' * 16)

        with patch.object(capacity.urllib.request, 'urlopen') as urlopen, \
                patch.object(capacity, 'api') as gh_api:
            # 1. Claude OAuth token pasted into ANTHROPIC_API_KEY fails fast with zero network calls.
            reason = capacity.hold_reason(
                'reader-feedback',
                {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': oauth_secret, 'GITHUB_SHA': 'head'},
                now,
            )
            self.assertIn('Claude OAuth token', reason or '')
            self.assertNotIn(oauth_secret, reason or '')
            self.assertNotIn('SSSS', reason or '')
            urlopen.assert_not_called()
            gh_api.assert_not_called()

            # 2. Whitespace-only, leading/trailing ASCII or Unicode whitespace, or non-ASCII corrupted
            #    secrets fail fast BEFORE .strip() with zero network calls and zero secret leakage.
            for bad in (
                '   ',
                '\u2003',
                'bad\ntokenval123',
                '키-non-ascii',
                f' {valid_secret}',
                f'{valid_secret} ',
                f'{valid_secret}\n',
                f'\u2003{valid_secret}',
                f'{valid_secret}\u2003',
                f'\ufeff{valid_secret}',
            ):
                with self.subTest(bad_len=len(bad)):
                    msg = capacity.hold_reason(
                        'reader-feedback',
                        {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': bad, 'GITHUB_SHA': 'head'},
                        now,
                    )
                    self.assertTrue(msg)
                    self.assertNotIn('tokenval123', msg)
                    self.assertNotIn('키', msg)
                    self.assertNotIn(valid_secret, msg)
                    self.assertNotIn('VVVV', msg)
            urlopen.assert_not_called()

            # 3. HTTP 401 and 403 from GET /v1/models return ready=false with clear rotation message.
            for code in (401, 403):
                err = urllib.error.HTTPError(
                    capacity.ANTHROPIC_MODELS_URL,
                    code,
                    f'Unauthorized {invalid_secret}',
                    {},
                    io.BytesIO(b'{"type":"error","error":{"type":"authentication_error","message":"invalid x-api-key"}}'),
                )
                urlopen.side_effect = err
                reason = capacity.hold_reason(
                    'reader-feedback',
                    {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': invalid_secret, 'GITHUB_SHA': 'head'},
                    now,
                )
                self.assertEqual(
                    reason,
                    'Anthropic API key rejected (HTTP 401/403). Rotate ANTHROPIC_API_KEY in repository secrets.',
                )
                self.assertNotIn(invalid_secret, reason)
                self.assertNotIn('KKKK', reason)

            # 4. Transient network error holds gently without crashing or leaking secrets.
            urlopen.side_effect = urllib.error.URLError('DNS timeout')
            transient = capacity.hold_reason(
                'reader-feedback',
                {'HAS_KEY': 'true', 'ANTHROPIC_PREFLIGHT_KEY': invalid_secret, 'GITHUB_SHA': 'head'},
                now,
            )
            self.assertIn('preflight unavailable', transient or '')
            self.assertNotIn('KKKK', transient or '')

            # 5. Valid key (HTTP 200) passes preflight and proceeds to normal capacity checks.
            class OkResponse:
                status = 200
                def __enter__(self):
                    return self
                def __exit__(self, *args):
                    return False

            urlopen.side_effect = None
            urlopen.return_value = OkResponse()
            gh_api.return_value = {'workflow_runs': []}
            self.assertIsNone(capacity.hold_reason(
                'reader-feedback',
                {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': valid_secret, 'GITHUB_SHA': 'head'},
                now,
            ))
            req = urlopen.call_args.args[0]
            self.assertEqual(req.full_url, capacity.ANTHROPIC_MODELS_URL)
            self.assertEqual(req.get_header('X-api-key'), valid_secret)

            # 6. CLI entry point writes ready=false on HTTP 401 without crashing.
            with TemporaryDirectory() as tmp:
                out_path = Path(tmp) / 'out'
                sum_path = Path(tmp) / 'summary'
                urlopen.side_effect = urllib.error.HTTPError(
                    capacity.ANTHROPIC_MODELS_URL, 401, 'Unauthorized', {}, io.BytesIO(b'{}')
                )
                with patch.dict('os.environ', {
                    'HAS_KEY': 'true',
                    'ANTHROPIC_API_KEY': invalid_secret,
                    'GITHUB_SHA': 'head',
                    'GITHUB_OUTPUT': str(out_path),
                    'GITHUB_STEP_SUMMARY': str(sum_path),
                }, clear=True), patch.object(capacity, 'collect', return_value=[]), \
                        patch.object(sys, 'argv', ['review_capacity.py', 'reader-feedback']):
                    capacity.main()
                self.assertEqual(out_path.read_text(), 'ready=false\n')
                self.assertIn('Anthropic API key rejected (HTTP 401/403)', sum_path.read_text())
                self.assertNotIn('KKKK', sum_path.read_text())

    def test_new_reader_feedback_issues_are_not_blocked_by_prior_failed_run(self):
        from tempfile import TemporaryDirectory

        failed_at = datetime(2026, 12, 29, 13, 19, 58, tzinfo=timezone.utc)
        now = datetime(2026, 12, 29, 13, 30, 0, tzinfo=timezone.utc)
        failed_run = {
            'id': 52529323946,
            'head_sha': 'head',
            'html_url': 'https://github.com/Maokami/programming-languages/actions/runs/52529323946',
            'created_at': '2026-12-29T13:19:58Z',
            'updated_at': '2026-12-29T13:26:22Z',
            'event': 'issues',
            'actor': {'login': 'maokami-pl-reader-intake[bot]'},
            'status': 'completed',
            'run_attempt': 1,
            'conclusion': 'failure',
            'display_title': 'Continuous reader feedback',
        }
        intake_bot = {
            'type': 'Bot',
            'login': 'maokami-pl-reader-intake[bot]',
            'id': reader.READER_INTAKE_BOT_ID,
        }
        issue_251 = {
            'number': 251,
            'state': 'open',
            'title': '[Session 01] 평가 판단과 평가는 어떻게 관계가 있는거죠?',
            'body': '? 너무 궁금해요\n\nSession: 01',
            'html_url': f'{reader.REPO_URL}issues/251',
            'user': intake_bot,
            'labels': [{'name': 'textbook feedback'}],
            'created_at': '2026-12-29T13:19:54Z',
            'updated_at': '2026-12-29T13:26:30Z',
            'comments': 0,
        }
        issue_253 = {
            **issue_251,
            'number': 253,
            'title': '[Session 01] 뿌리 판단은 뭐죠?',
            'html_url': f'{reader.REPO_URL}issues/253',
            'created_at': '2026-12-29T13:28:22Z',
            'updated_at': '2026-12-29T13:28:22Z',
        }

        with TemporaryDirectory() as tmp:
            event_file = Path(tmp) / 'event.json'

            # 1. Newly opened issue #253 after #251's failed run is NOT blocked for 24h.
            event_file.write_text(json.dumps({
                'action': 'opened',
                'sender': intake_bot,
                'issue': issue_253,
            }))

            def api_new_issue(path, payload=None):
                if 'per_page=50' in path:
                    return {'workflow_runs': [failed_run]}
                if 'per_page=100' in path and '/workflows/' in path:
                    return {'workflow_runs': []}
                if '/jobs?' in path:
                    return {'jobs': [{'name': 'agent', 'conclusion': 'failure',
                                      'steps': [{'name': 'Execute Claude Code CLI', 'conclusion': 'failure'}]}]}
                raise AssertionError(f'Unexpected API call: {path}')

            with patch.object(capacity, 'api', side_effect=api_new_issue):
                reason = capacity.hold_reason(
                    'reader-feedback',
                    {
                        'HAS_KEY': 'true',
                        'GITHUB_SHA': 'head',
                        'GITHUB_EVENT_NAME': 'issues',
                        'GITHUB_EVENT_PATH': str(event_file),
                    },
                    now,
                )
                self.assertIsNone(reason)

            # 2. Same broken issue #251 (created BEFORE failed_run, with only bot status updates)
            #    STILL holds on schedule and on same-snapshot retries so it never infinite-loops.
            bot_comment = {
                'id': 900,
                'body': 'Automated failure notice',
                'user': {'login': 'github-actions[bot]', 'type': 'Bot'},
                'created_at': '2026-12-29T13:26:30Z',
                'updated_at': '2026-12-29T13:26:30Z',
            }
            issue_251_with_bot = {**issue_251, 'comments': 1}

            def api_same_snapshot(path, payload=None):
                if 'per_page=50' in path:
                    return {'workflow_runs': [failed_run]}
                if '/jobs?' in path:
                    return {'jobs': [{'name': 'agent', 'conclusion': 'failure',
                                      'steps': [{'name': 'Execute Claude Code CLI', 'conclusion': 'failure'}]}]}
                if 'issues?state=open&labels=textbook%20feedback' in path:
                    return [issue_251_with_bot]
                if '/issues/251/comments' in path:
                    return [bot_comment]
                raise AssertionError(f'Unexpected API call: {path}')

            with patch.object(capacity, 'api', side_effect=api_same_snapshot):
                held = capacity.hold_reason(
                    'reader-feedback',
                    {'HAS_KEY': 'true', 'GITHUB_SHA': 'head', 'GITHUB_EVENT_NAME': 'schedule'},
                    now,
                )
                self.assertIn('52529323946', held or '')

            # 3. Once newer unreviewed issue #253 exists, scheduled daily recovery also unblocks!
            def api_schedule_with_253(path, payload=None):
                if 'per_page=50' in path:
                    return {'workflow_runs': [failed_run]}
                if 'per_page=100' in path and '/workflows/' in path:
                    return {'workflow_runs': []}
                if '/jobs?' in path:
                    return {'jobs': [{'name': 'agent', 'conclusion': 'failure',
                                      'steps': [{'name': 'Execute Claude Code CLI', 'conclusion': 'failure'}]}]}
                if 'issues?state=open&labels=textbook%20feedback' in path:
                    return [issue_253, issue_251_with_bot]
                if '/issues/251/comments' in path:
                    return [bot_comment]
                raise AssertionError(f'Unexpected API call: {path}')

            with patch.object(capacity, 'api', side_effect=api_schedule_with_253):
                self.assertIsNone(capacity.hold_reason(
                    'reader-feedback',
                    {'HAS_KEY': 'true', 'GITHUB_SHA': 'head', 'GITHUB_EVENT_NAME': 'schedule'},
                    now,
                ))

            # 4. A new human comment on #251 after failed_at also unblocks via issue_comment.
            human_user = {'type': 'User', 'login': 'reader-alice'}
            human_comment = {
                'id': 901,
                'body': '추가 질문입니다.',
                'user': human_user,
                'created_at': (failed_at + timedelta(minutes=15)).isoformat(),
                'updated_at': (failed_at + timedelta(minutes=15)).isoformat(),
            }
            event_file.write_text(json.dumps({
                'action': 'created',
                'sender': human_user,
                'issue': issue_251,
                'comment': human_comment,
            }))
            with patch.object(capacity, 'api', side_effect=api_new_issue):
                self.assertIsNone(capacity.hold_reason(
                    'reader-feedback',
                    {
                        'HAS_KEY': 'true',
                        'GITHUB_SHA': 'head',
                        'GITHUB_EVENT_NAME': 'issue_comment',
                        'GITHUB_EVENT_PATH': str(event_file),
                    },
                    now,
                ))
