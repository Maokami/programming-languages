import base64
import json
import os
import subprocess
import sys
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import feedback_actions as actions
import reader_feedback as feedback
import sync_open_notes as notes


MANAGED = '<!-- reader-closes:managed -->'
START = '<!-- reader-closes:start -->'
END = '<!-- reader-closes:end -->'


class ClosingIssuesTests(unittest.TestCase):
    def setUp(self):
        fixtures = Path(__file__).parent / 'fixtures'
        fixture = json.loads((fixtures / 'reader-feedback-pr-85.json').read_text())
        self.snapshots = json.loads((fixtures / 'reader-feedback-closing-snapshots.json').read_text())
        self.pr = self.retarget(fixture['pull'])
        self.files = fixture['files']
        self.record = fixture['record']
        self.blobs = {self.files[0]['sha']: self.record}
        self.original = self.pr['body'].removeprefix('Closes #82\n\n')
        self.pr['body'] = self.original
        self.api_root = f'repos/{feedback.REPO}'
        self.patches = []
        self.current_pull = None
        sample = self.snapshots['85']
        # Replay the open state from before #85 was merged.
        self.issues = {82: sample['issue'] | {'state': 'open'}}
        self.comments = {82: sample['comments']}
        self.failed_routes = set()
        stack = ExitStack()
        self.addCleanup(stack.close)
        directory = Path(stack.enter_context(TemporaryDirectory()))
        self.event = directory / 'event.json'
        stack.enter_context(patch.dict(os.environ, {
            'GITHUB_EVENT_PATH': str(self.event), 'GITHUB_OUTPUT': str(directory / 'output'),
        }))
        stack.enter_context(patch.object(feedback, 'api', side_effect=self.api))
        stack.enter_context(patch.object(actions, 'api', side_effect=self.api))
        stack.enter_context(patch.object(actions, 'notify_discussion'))
        stack.enter_context(patch.object(actions.subprocess, 'run', side_effect=self.patch_pr))

    @staticmethod
    def retarget(pr):
        # Replay the historical payload through the current production base filter.
        return dict(pr, base=dict(pr['base'], ref='main'))

    def api(self, path):
        self.assertTrue(path.startswith(self.api_root + '/'), path)
        route = path.removeprefix(self.api_root + '/').split('?')[0]
        if route in self.failed_routes:
            raise subprocess.CalledProcessError(1, ['gh', 'api', path], stderr='HTTP 404')
        if route == 'pulls':
            return [dict(self.pr)]
        if route == f'pulls/{self.pr["number"]}':
            return dict(self.current_pull or self.pr)
        if route == f'pulls/{self.pr["number"]}/files':
            return self.files
        if route.startswith('git/blobs/'):
            content = json.dumps(self.blobs[route.split('/')[-1]]).encode()
            return {'encoding': 'base64', 'size': len(content), 'content': base64.b64encode(content)}
        if route == 'issues':
            return []  # No failed creation fallback from gh-aw.
        if route.startswith('issues/') and route.endswith('/comments'):
            number = int(route.split('/')[1])
            record = next(r for r in self.blobs.values() if r['source_url'].endswith(f'/issues/{number}'))
            body = actions.notification(self.pr, record=record)
            return [*self.comments.get(number, []),
                    {'id': 1, 'user': {'login': 'github-actions[bot]', 'type': 'Bot'}, 'body': body}]
        if route.startswith('issues/') and route.endswith('/events'):
            return []
        if route.startswith('issues/'):
            number = int(route.split('/')[1])
            return self.issues.get(number, {'number': number, 'user': {'login': 'Maokami', 'type': 'User'}, 'body': ''})
        if route.startswith('discussions/'):
            number = int(route.split('/')[1])
            return {'number': number, 'user': {'login': 'Maokami', 'type': 'User'}, 'body': ''}
        if route == f'commits/{self.pr["head"]["sha"]}/status':
            return {'statuses': [{'context': actions.CONTEXT, 'state': 'success'}]}
        self.fail(f'Unexpected API request: {path}')

    def patch_pr(self, command, *, input, text, check, capture_output):
        self.assertEqual(command, [
            'gh', 'api', self.api_root + f'/pulls/{self.pr["number"]}', '--method', 'PATCH', '--input', '-',
        ])
        body = json.loads(input)['body']
        self.patches.append(body)
        self.pr['body'] = body  # Replay the new body on the next API read.
        return subprocess.CompletedProcess(command, 0)

    def run_plan(self, *, pr_activity=False):
        # PR activity names one PR through pr_event; other wake-ups list open PRs.
        run = ({'name': 'PR activity', 'path': '.github/workflows/pr-activity.yml', 'event': 'pull_request'}
               if pr_activity else {'path': '.github/workflows/reader-feedback.lock.yml'})
        self.event.write_text(json.dumps({'workflow_run': run}))
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_run',
                                     'PR_NUMBER': str(self.pr['number']) if pr_activity else ''}):
            actions.main()

    def add_record(self, kind, number, disposition, *, key=None):
        if kind == 'issues':
            issue = self.issues.setdefault(number, {
                'number': number, 'title': 'Reader comment', 'body': 'Revise this passage',
                'html_url': f'https://github.com/{feedback.REPO}/issues/{number}',
                'state': 'open', 'labels': [{'name': 'textbook feedback'}],
            })
            key = key or feedback.snapshot('issue', issue, self.comments.get(number, []))['key']
        key = key or f'{number:064x}'
        self.files.append({'filename': f'feedback/reviews/{key}.json', 'status': 'added', 'sha': key})
        self.blobs[key] = {
            'key': key, 'source_url': f'https://github.com/{feedback.REPO}/{kind}/{number}',
            'disposition': disposition,
        }
        return self.blobs[key]

    def expected_body(self, *numbers, covered=(), changed=()):
        parts = []
        if covered:
            parts.append('<!-- reader-closes:covered ' + ' '.join(map(str, covered)) + ' -->')
        if numbers:
            parts.append('<!-- reader-closes:linked ' + ' '.join(map(str, numbers)) + ' -->')
            parts.append('\n'.join(f'Closes #{number}' for number in numbers))
        parts.extend(f'Issue #{number}의 내용이나 댓글이 검토 뒤 바뀌어 자동 연결에서 제외했습니다. '
                     '최신 내용을 확인하고 필요하면 PR 보완을 요청하세요.' for number in changed)
        content = '\n\n'.join(parts)
        return f'{self.original}\n\n{MANAGED}\n\n{START}\n{content}\n{END}'

    def test_creates_one_block_for_pr_85_and_replay_is_idempotent(self):
        self.run_plan()
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_only_unique_change_issues_are_sorted_for_app_pr(self):
        self.pr['user']['login'] = 'maokami-pl-textbook[bot]'
        self.add_record('issues', 9, 'change')
        self.add_record('issues', 83, 'needs-discussion')
        self.add_record('issues', 84, 'no-change')
        self.add_record('discussions', 1, 'change')
        self.add_record('issues', 82, 'change', key='f' * 64)
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(9, 82)])

    def test_pr_activity_updates_then_removes_block_when_records_change(self):
        other = self.add_record('issues', 9, 'change')
        self.run_plan()
        self.record['disposition'] = 'no-change'
        self.run_plan(pr_activity=True)
        other['disposition'] = 'no-change'
        self.run_plan(pr_activity=True)
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(9, 82), self.expected_body(9), self.original])
        self.record['disposition'] = 'change'
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches[-1], self.expected_body(82))

    def test_does_not_duplicate_existing_keyword_in_original_pr_body(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        self.run_plan()
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,))])
        self.pr['body'] = self.pr['body'].removeprefix(prefix)
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,))])

    def test_does_not_duplicate_case_insensitive_qualified_keyword_in_prose(self):
        prefix = f'This FIXES: {feedback.REPO}#82.\n\n'
        self.pr['body'] = prefix + self.original
        self.run_plan()
        self.run_plan()
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,))])

    def test_new_eligible_issue_is_linked_even_after_owner_removes_prose_keyword(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        other = self.add_record('issues', 9, 'no-change')
        self.run_plan()
        self.pr['body'] = self.pr['body'].removeprefix(prefix)
        other['disposition'] = 'change'
        self.run_plan(pr_activity=True)
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,)),
                                        self.expected_body(9, covered=(82,))])

    def test_new_eligible_issue_is_linked_alongside_existing_prose_keyword(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        self.run_plan()
        self.add_record('issues', 9, 'change')
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [prefix + self.expected_body(covered=(82,)),
                                        prefix + self.expected_body(9, covered=(82,))])

    def test_removing_the_whole_block_still_opts_out_with_prose_keyword_present(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        self.add_record('issues', 9, 'change')
        self.run_plan()
        self.assertEqual(self.patches, [prefix + self.expected_body(9, covered=(82,))])
        self.pr['body'] = f'{prefix}{self.original}\n\n{MANAGED}'
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [prefix + self.expected_body(9, covered=(82,))])

    def test_owner_can_delete_managed_link_leaving_covered_marker(self):
        self.pr['body'] = 'Closes #82\n\n' + self.original
        self.add_record('issues', 9, 'change')
        self.run_plan()
        self.pr['body'] = self.pr['body'].replace('Closes #9\n', '')
        self.run_plan(pr_activity=True)
        self.assertEqual(len(self.patches), 1)

        self.add_record('issues', 12, 'change')
        self.run_plan(pr_activity=True)
        self.run_plan(pr_activity=True)
        self.assertEqual(len(self.patches), 2)
        self.assertIn('Closes #12', self.patches[-1])
        self.assertNotIn('Closes #9', self.patches[-1])

    def test_owner_can_delete_managed_link_leaving_snapshot_notice(self):
        self.add_record('issues', 9, 'change')
        self.issues[82]['body'] += '\nMore details from the reader.'
        self.run_plan()
        self.assertIn('자동 연결에서 제외했습니다', self.pr['body'])
        self.pr['body'] = self.pr['body'].replace('Closes #9\n', '')
        self.run_plan(pr_activity=True)
        self.assertEqual(len(self.patches), 1)

    def test_changed_issue_with_prose_keyword_warns_that_merge_still_closes_it(self):
        prefix = 'Closes #82\n\n'
        self.pr['body'] = prefix + self.original
        self.run_plan()
        self.issues[82]['body'] += '\nMore details from the reader.'
        self.run_plan(pr_activity=True)
        self.run_plan(pr_activity=True)
        self.assertEqual(len(self.patches), 2)
        self.assertTrue(self.pr['body'].startswith(prefix))
        self.assertIn('본문의 다른 위치에 종료 키워드가 남아 있어 병합하면 이 Issue가 닫힙니다.', self.pr['body'])
        self.assertIn('원치 않으면 그 줄을 지우세요.', self.pr['body'])
        self.assertNotIn('자동 연결에서 제외했습니다', self.pr['body'])

    def test_matches_current_snapshot_of_actual_app_pr(self):
        sample = self.snapshots['91']
        self.pr, self.files, self.blobs = self.retarget(sample['pull']), sample['files'], sample['records']
        self.issues[87] = sample['issue']
        self.comments[87] = sample['comments']
        live_body = self.pr['body']
        self.original, separator, _ = live_body.rpartition('\n\n' + MANAGED)
        self.assertTrue(separator)
        self.pr['body'] = self.original
        self.run_plan()
        self.run_plan(pr_activity=True)
        expected = live_body.replace(f'{START}\nCloses #87',
                                     f'{START}\n<!-- reader-closes:linked 87 -->\n\nCloses #87')
        self.assertEqual(self.patches, [expected])

    def test_excludes_an_issue_without_textbook_feedback_label(self):
        self.add_record('issues', 12, 'change')
        self.issues[12]['labels'] = []
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_excludes_pull_request_at_an_issues_url(self):
        self.add_record('issues', 89, 'change')
        self.issues[89]['pull_request'] = {}
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_excludes_closed_issue(self):
        self.issues[82]['state'] = 'closed'
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_removes_existing_link_after_reader_edits_issue(self):
        self.run_plan()
        self.issues[82]['body'] += '\nMore details from the reader.'
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(82), self.expected_body(changed=(82,))])
        # The existing opt-in publication path still checks the deployed record.
        self.issues[82]['labels'].append({'name': actions.CLOSE_LABEL})
        actions.close_published_issue({'merged_at': '2026-12-03'}, 82, [self.record])
        self.assertEqual(self.patches, [self.expected_body(82), self.expected_body(changed=(82,))])

    def test_human_comment_replaces_link_with_one_stable_notice(self):
        self.add_record('issues', 9, 'change')
        self.run_plan()
        self.comments[82].append({
            'id': 42, 'user': {'login': 'Maokami', 'type': 'User'}, 'body': 'PR 확인 중입니다.',
        })
        self.run_plan(pr_activity=True)
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(9, 82), self.expected_body(9, changed=(82,))])
        self.comments[82].pop()
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches[-1], self.expected_body(9, 82))

    def test_skips_issue_when_lookup_fails(self):
        self.add_record('issues', 12, 'change')
        self.failed_routes.add('issues/12')
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])
        self.failed_routes.clear()
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(82), self.expected_body(12, 82)])

    def test_excludes_issue_when_comment_lookup_fails(self):
        self.run_plan()
        self.failed_routes.add('issues/82/comments')
        # The notification still reports its API failure, after the link is removed.
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(82), self.original])

    def test_excludes_issue_when_a_review_record_has_a_different_disposition(self):
        for disposition in ('needs-discussion', 'no-change'):
            with self.subTest(disposition=disposition):
                self.add_record('issues', 82, disposition, key='f' * 64)
                self.run_plan()
                self.assertEqual(self.patches, [])
                self.files.pop()

    def test_does_not_patch_when_only_line_endings_changed(self):
        self.run_plan()
        self.pr['body'] = self.pr['body'].replace('\n', '\r\n')
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_keyword_examples_in_comments_and_code_do_not_prevent_linking(self):
        self.original = '\n'.join([
            '<!-- Closes #82 -->', '`Closes #82`', '```text', 'Closes #82', '```', '',
        ])
        self.pr['body'] = self.original
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_creates_block_in_empty_body(self):
        self.pr['body'] = None
        self.run_plan()
        self.assertEqual(self.patches, [f'{MANAGED}\n\n{START}\n<!-- reader-closes:linked 82 -->\n\nCloses #82\n{END}'])

    def test_does_not_overwrite_a_newer_body_or_use_records_from_an_old_head(self):
        for changes in ({'body': 'new text'}, {'head': {**self.pr['head'], 'sha': 'later'}},
                        {'state': 'closed'}, {'base': {**self.pr['base'], 'ref': 'elsewhere'}},
                        {'labels': []}):
            with self.subTest(changes=changes):
                self.current_pull = self.pr | changes
                self.run_plan()
                self.assertEqual(self.patches, [])

    def test_owner_can_remove_block_and_keep_the_management_marker(self):
        self.run_plan()
        self.assertEqual(self.patches, [self.expected_body(82)])
        self.pr['body'] = f'{self.original}\n\n{MANAGED}'
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_owner_can_remove_all_closing_lines_in_the_block(self):
        self.run_plan()
        self.pr['body'] = f'{self.original}\n\n{MANAGED}\n\n{START}\n{END}'
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [self.expected_body(82)])

    def test_human_pr_is_not_edited(self):
        self.pr.update(user={'login': 'Maokami'}, author_association='OWNER')
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_other_base_is_not_edited(self):
        self.pr['base']['ref'] = 'another-branch'
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_fork_pr_is_not_edited(self):
        self.pr['head']['repo']['full_name'] = 'reader/fork'
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_unlabeled_pr_is_not_edited(self):
        self.pr['labels'] = []
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_closed_pr_is_not_edited(self):
        self.pr['state'] = 'closed'
        self.run_plan(pr_activity=True)
        self.assertEqual(self.patches, [])

    def test_smoke_pr_without_review_records_is_not_edited(self):
        self.pr['title'] = '[Smoke test] verify PR creation'
        self.files = [{'filename': 'feedback/reviews/smoke-47044629798.json', 'status': 'added', 'sha': 'smoke'}]
        self.run_plan()
        self.assertEqual(self.patches, [])

    def test_already_closed_issue_stays_closed_after_publication(self):
        self.issues[82]['state'] = 'closed'
        self.issues[82]['labels'].append({'name': actions.CLOSE_LABEL})
        actions.close_published_issue({'merged_at': '2026-12-03'}, 82, [self.record])
        self.assertEqual(self.patches, [])
        text = actions.notification(self.pr, published=True,
                                    record={'kind': 'issue', 'disposition': 'change'}, revision='a' * 40)
        self.assertIn('병합할 때 닫힙니다', text)
        self.assertIn('아직 열린 Issue', text)

    def test_published_notification_keeps_the_existing_opt_in_path(self):
        deployed = {'target': self.record['target'], 'disposition': 'change'}
        content = base64.b64encode(json.dumps(deployed).encode())
        with patch.object(actions, 'api', return_value={'content': content}), \
                patch.object(actions, 'notice_changed', return_value=False), \
                patch.object(actions, 'close_published_issue') as close:
            actions.notify(self.pr, published=True, revision='a' * 40)
        close.assert_called_once()
        self.assertEqual(close.call_args.args[1], '82')
        self.assertEqual(self.patches, [])

    def test_publish_reads_public_answer_from_deployed_record(self):
        title, issue_body = 'Question', 'Why?'
        label = {'name': notes.PUBLIC_NOTE_LABEL}
        issue = dict(html_url=self.record['source_url'], state='closed', title=title, body=issue_body,
                     labels=[label, {'name': notes.FEEDBACK_LABEL}], timeline_events=[{
                         '__typename': 'LabeledEvent', 'createdAt': '2026-12-01T01:00:00Z',
                         'actor': {'login': 'Maokami', '__typename': 'User'}, 'label': label,
                     }])
        pr = dict(self.pr, merged_at='2026-12-03')
        for decision in ('change', 'no-change', 'no_change'):
            deployed = dict(self.record, disposition=decision, target='ko/appendix-a7/#app-a7-p-new',
                            public_question=dict(note_hash=feedback.note_content_hash(title, issue_body),
                                                 title=title, excerpt='요지'),
                            answer_ko='예를 들어 x는 3입니다. 그러면 x+4는 7입니다.',
                            answer_en='Take x = 3. Then x+4 is 7.', reason_ko='내부 기록')
            content = base64.b64encode(json.dumps(deployed).encode())
            for current, approved in ((issue, True), (dict(issue, labels=[]), False),
                                      (dict(issue, title='New'), False), (dict(issue, body='New'), False),
                                      (dict(issue, timeline_events=[]), False)):
                with self.subTest(decision=decision, current=current), \
                        patch.object(notes, 'fetch_open_feedback_issues', return_value=[]), \
                        patch.object(notes, 'fetch_feedback_issues', return_value=[current]), \
                        patch.object(actions, 'api', return_value={'content': content}), \
                        patch.object(actions, 'close_published_issue'), \
                        patch.object(actions.subprocess, 'run') as write:
                    actions.notify(pr, published=True, revision='a' * 40)
                    write.assert_called_once()
                    command = write.call_args.args[0]
                    self.assertEqual(command[2:], [self.api_root + '/issues/comments/7369176709',
                                                   '--method', 'PATCH', '--input', '-'])
                    body = json.loads(write.call_args.kwargs['input'])['body']
                    self.assertEqual(deployed['answer_ko'] in body, approved)
                    self.assertNotIn(deployed['reason_ko'], body)
                    self.assertIn(deployed['target'], body)
                    self.assertIn(pr['html_url'], body)
                    with patch.object(actions, 'pages', return_value=[
                        {'id': 1, 'user': {'login': 'github-actions[bot]'}, 'body': body},
                    ]):
                        actions.notify(pr, published=True, revision='a' * 40)
                    write.assert_called_once()
