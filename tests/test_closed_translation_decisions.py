import base64
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import maintenance_status as status
import translation_intake as intake

# REST responses projected onto the fields intake reads, with only the file headers.
REPLAY = json.loads((ROOT / 'tests/fixtures/closed-translation-prs.json').read_text())
PR75_STAMPS = ('79cee8f2a3791a56d0bb140b9c7fcc123a9858622a31c9d49023b99965ceaeca',
               'c44dd512a02e2a93f15463fc315cfe6de1a24fca9d6721bdf69206f476d97686')
PR75_KEY = '146081b751d9b8824de3963571bb78c8b38cf5125b3c392cd350f5b83a0d1dc5'
PR70_STAMPS = ('779b417beeba5ffd206d466e4eda6d4fd18852cef88bf6c2f454c908b692a402',
               PR75_STAMPS[1])
TERM_PROPOSAL_BASE = 'a' * 40
BASE_GLOSSARY = (':::table +header\n*\n  * English\n  * Korean\n  * Meaning\n  * First use\n'
                 '*\n  * guard\n  * 가드\n  * A Boolean expression.\n  * Session 2\n:::\n')


class ClosedDecisionTests(unittest.TestCase):
    def setUp(self):
        self.replay = deepcopy(REPLAY)
        for replay in self.replay.values():
            replay['pr']['base']['ref'] = 'main'
        self.closed = [replay['pr'] for replay in self.replay.values()]
        self.opened = []
        self.fail_route = None
        self.calls = []
        self.timeouts = []
        self.base_contents = {}
        self.chapter2 = intake.chapter_paths(2)[0].read_text()
        self.stamps = PR75_STAMPS
        self.original_stamps = intake.stamps
        for name, kwargs in [
            ('api', {'side_effect': self.api}),
            ('pages', {'side_effect': self.pages}),
            ('queue', {'return_value': [2, 3]}),
            ('stamps', {'side_effect': self.stamp_source}),
        ]:
            patcher = patch.object(intake, name, **kwargs)
            patcher.start()
            self.addCleanup(patcher.stop)

    def stamp_source(self, source):
        return self.stamps if source == self.chapter2 else self.original_stamps(source)

    def pages(self, path):
        if 'state=open' in path:
            if '/pulls?' not in path:
                return []
            self.assertEqual(parse_qs(urlsplit(path).query)['base'], ['main'])
            return self.opened
        return self.api(path)

    def api(self, path, *, timeout=None):
        route = path.removeprefix(f'repos/{intake.REPO}/')
        self.calls.append(route)
        self.timeouts.append(timeout)
        if self.fail_route and route.startswith(self.fail_route):
            raise subprocess.CalledProcessError(1, ['gh', 'api', path])
        if route.startswith('pulls?state=closed'):
            query = parse_qs(urlsplit(route).query)
            size = int(query['per_page'][0])
            page = int(query.get('page', ['1'])[0])
            return self.closed[(page - 1) * size:page * size]
        if route in self.base_contents:
            return {'content': base64.b64encode(self.base_contents[route].encode()).decode()}
        for n, replay in self.replay.items():
            if route.startswith(f'issues/{n}/events?'):
                page = int(parse_qs(urlsplit(route).query).get('page', ['1'])[0])
                return replay['events'][(page - 1) * 100:page * 100]
            if route in (f'pulls/{n}/files', f'pulls/{n}/files?per_page=100'):
                return replay['files']
            filename = 'verso/PLBook/Translations/Ch02.lean'
            head = replay['pr']['head']['sha']
            if route == f'contents/{filename}?ref={head}':
                return replay['content']
        self.fail(f'unexpected API route: {route}')

    def selected(self):
        return intake.select()[0]

    def unrelated_closed(self, count):
        return [dict(self.closed[0], number=1000 + index, user={'login': 'reader'})
                for index in range(count)]

    def test_owner_decision_survives_busier_closed_history(self):
        for count in (40, 140):
            with self.subTest(count=count):
                self.closed = self.unrelated_closed(count) + [self.replay['75']['pr']]
                self.assertEqual(self.selected()[0], 3)

    def test_page_limit_reports_when_an_older_decision_could_not_be_read(self):
        self.closed = self.unrelated_closed(1000) + [self.replay['75']['pr']]
        with TemporaryDirectory() as directory:
            summary = Path(directory) / 'summary'
            summary.touch()
            with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(summary)):
                self.assertEqual(self.selected(), (2, PR75_KEY))
            self.assertIn('page limit', summary.read_text())
        listing = [route for route in self.calls if route.startswith('pulls?state=closed')]
        self.assertEqual(len(listing), 10)

    def test_request_limit_keeps_already_verified_decisions(self):
        self.closed.append(dict(self.replay['75']['pr'], number=1234))
        with TemporaryDirectory() as directory:
            summary = Path(directory) / 'summary'
            with (patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(summary)),
                  patch.object(intake, 'MAX_DECISION_REQUESTS', 4)):
                self.assertEqual(self.selected()[0], 3)
            self.assertIn('request limit', summary.read_text())
        self.assertEqual(len(self.calls), 4)
        self.assertTrue(all(0 < timeout <= 30 for timeout in self.timeouts))

    def test_time_limit_stops_reads_and_reports_the_cutoff(self):
        for api_timeout in (False, True):
            with self.subTest(api_timeout=api_timeout), TemporaryDirectory() as directory:
                summary = Path(directory) / 'summary'
                clock = [0, 1] if api_timeout else [0, 31]
                with (patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(summary)),
                      patch.object(intake, 'monotonic', side_effect=clock),
                      patch.object(intake, 'api', side_effect=subprocess.TimeoutExpired('gh', 29)) as read):
                    self.assertEqual(self.selected(), (2, PR75_KEY))
                self.assertIn('time limit', summary.read_text())
                if api_timeout:
                    self.assertEqual(read.call_args.kwargs['timeout'], 29)
                else:
                    read.assert_not_called()

    def test_current_close_matches_the_listed_timestamp_across_reopen(self):
        pr = self.replay['75']['pr']
        owner_close, = self.replay['75']['events']
        earlier = '2026-12-03T04:31:00Z'
        bot_close = dict(owner_close, created_at=earlier,
                         actor={'login': 'github-actions[bot]', 'type': 'Bot'})
        reopened = dict(owner_close, event='reopened', created_at='2026-12-03T04:32:00Z')
        self.replay['75']['events'][:] = [bot_close, reopened, owner_close]
        self.assertEqual(self.selected()[0], 3)
        # The PR can close again between the listing and the event request.
        pr['closed_at'] = earlier
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_owner_close_on_event_101(self):
        events = self.replay['75']['events']
        events[:0] = [dict(events[0], event='labeled')] * 100
        self.assertEqual(self.selected()[0], 3)
        self.assertIn('issues/75/events?per_page=100&page=2', self.calls)

    def test_legacy_base_owner_decision_uses_the_original_fixture(self):
        pr = self.replay['75']['pr']
        pr['base'] = deepcopy(REPLAY['75']['pr']['base'])
        self.assertEqual(pr['base']['ref'], 'curriculum-v1.2')
        self.assertFalse(intake.trusted_translation(pr))
        self.assertEqual(self.selected()[0], 3)
        self.assertTrue(any(route.startswith('issues/75/events?') for route in self.calls))
        pr['base']['ref'] = 'unrelated'
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_retry_label_releases_the_chapter_even_when_the_legacy_key_matches(self):
        pr = self.replay['75']['pr']
        pr['body'] += f'\n<!-- translation: {PR75_KEY} -->'
        pr['labels'] = [{'name': 'translation: retry'}]
        self.assertEqual(self.selected(), (2, PR75_KEY))
        self.assertFalse(any(route.startswith('issues/75/events?') for route in self.calls))
        pr['labels'].clear()
        self.assertEqual(self.selected()[0], 3)

    def proposal_with_new_glossary_terms(self):
        replay = self.replay['75']
        replay['pr']['base']['sha'] = TERM_PROPOSAL_BASE
        replay['files'].append({'filename': 'verso/PLBook/Glossary.lean', 'status': 'modified'})
        self.base_contents = {
            f'contents/verso/PLBook/Glossary.lean?ref={TERM_PROPOSAL_BASE}': BASE_GLOSSARY,
            f'contents/verso/term-evidence.json?ref={TERM_PROPOSAL_BASE}': '{}',
        }
        english = intake.digest(self.chapter2)
        header = f'-- English SHA-256: {english}\n-- Terminology SHA-256: {"1" * 64}\n'
        replay['content']['content'] = base64.b64encode(header.encode()).decode()
        self.set_current_glossary_term('가드')

    def set_current_glossary_term(self, korean):
        vocabulary = [('guard', korean, [], False, [])]
        self.stamps = intake.digest(self.chapter2), intake.digest(json.dumps(vocabulary, ensure_ascii=False))

    def test_proposal_with_new_terms_skips_chapter_at_its_original_base(self):
        self.proposal_with_new_glossary_terms()
        self.assertEqual(self.selected()[0], 3)
        self.assertCountEqual([route for route in self.calls if f'ref={TERM_PROPOSAL_BASE}' in route],
                              self.base_contents)

    def test_owner_glossary_change_releases_a_proposal_that_added_terms(self):
        self.proposal_with_new_glossary_terms()
        self.set_current_glossary_term('조건식')
        self.assertEqual(self.selected(), (2, intake.digest(':'.join(self.stamps))))

    def test_unavailable_base_terminology_cannot_block_the_queue(self):
        self.proposal_with_new_glossary_terms()
        current_key = intake.digest(':'.join(self.stamps))
        self.replay['75']['pr']['body'] = f'<!-- translation: {current_key} -->'
        self.fail_route = 'contents/verso/term-evidence.json'
        self.assertEqual(self.selected(), (2, current_key))
        self.fail_route = None
        del self.replay['75']['pr']['base']['sha']
        self.assertEqual(self.selected(), (2, current_key))

    def test_owner_closed_real_bot_proposal_is_not_regenerated(self):
        self.replay['75']['events'].append({
            'event': 'labeled', 'created_at': '2026-12-03T04:34:00Z',
            'actor': {'login': 'github-actions[bot]', 'type': 'Bot'},
        })
        self.assertEqual(self.selected()[0], 3)
        self.assertEqual(status.queue_hold_reason([2], None, []), '선택할 장 없음')

    def test_automation_closed_proposal_does_not_block_even_if_key_matches(self):
        events = self.replay['75']['events']
        events.insert(0, dict(events[0], created_at='2026-12-03T04:32:00Z'))
        events[-1]['actor'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_missing_actor_or_close_by_another_user_is_not_an_owner_decision(self):
        for actor in [None, {'login': 'another-reviewer', 'type': 'User'}]:
            with self.subTest(actor=actor):
                self.replay['75']['events'][0]['actor'] = actor
                self.assertEqual(self.selected(), (2, PR75_KEY))
        self.replay['75']['events'].clear()
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_merged_proposal_does_not_block_even_if_owner_closed_it(self):
        self.replay['70']['events'][-1]['actor'] = self.replay['75']['events'][0]['actor']
        self.stamps = PR70_STAMPS
        self.assertEqual(self.selected()[0], 2)

    def test_reopened_proposal_has_no_closed_decision_and_holds_as_an_open_pr(self):
        pr = self.replay['75']['pr']
        self.closed.remove(pr)
        pr.update(state='open', closed_at=None)
        self.opened.append(pr)
        self.assertEqual(next(intake.available_chapters([2])), (2, PR75_KEY))
        with patch.object(intake, 'fingerprint', return_value='current'):
            self.assertIsNone(self.selected())

    def test_closed_human_proposal_does_not_make_a_translation_decision(self):
        self.replay['75']['pr']['user'] = self.replay['75']['events'][0]['actor']
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_source_or_terminology_change_allows_a_new_proposal(self):
        for stamps in [(PR70_STAMPS[0], PR75_STAMPS[1]), (PR75_STAMPS[0], '0' * 64)]:
            with self.subTest(stamps=stamps):
                self.stamps = stamps
                self.assertEqual(self.selected()[0], 2)

    def test_lookup_failures_leave_the_chapter_available(self):
        for route in ('pulls?state=closed', 'issues/75/events', 'pulls/75/files', 'contents/'):
            with self.subTest(route=route):
                self.fail_route = route
                self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_legacy_marker_still_counts_if_the_file_cannot_be_read(self):
        self.replay['75']['pr']['body'] += f'\n<!-- translation: {PR75_KEY} -->'
        self.fail_route = 'pulls/75/files'
        self.assertEqual(self.selected()[0], 3)
        self.fail_route = None
        self.assertEqual(self.selected()[0], 3)

    def test_missing_header_is_not_a_decision(self):
        self.replay['75']['content']['content'] = base64.b64encode(b'import PLBook.Disclosure\n').decode()
        self.assertEqual(self.selected(), (2, PR75_KEY))

    def test_non_chapter_and_removed_files_are_not_read(self):
        files = self.replay['75']['files']
        files[0]['status'] = 'removed'
        files.append(dict(files[0], filename='verso/PLBook/Glossary.lean', status='modified'))
        self.assertEqual(self.selected(), (2, PR75_KEY))
        self.assertFalse(any(route.startswith('contents/') for route in self.calls))

    def test_empty_queue_does_not_read_closed_history(self):
        self.assertEqual(list(intake.available_chapters([])), [])
        self.assertEqual(self.calls, [])
