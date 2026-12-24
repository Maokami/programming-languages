import json
import sys
import unittest
from html import escape
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))

import review_index
from review_index import chapter_open_notes
from study import chapter_tools, ReaderLocations
from html.parser import HTMLParser


class IssueLinks(HTMLParser):
    def __init__(self, page):
        super().__init__()
        self.links = {}
        self.feed(page)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'a' and '/issues/new?' in attrs.get('href', ''):
            query = parse_qs(urlsplit(attrs['href']).query)
            self.links[query['template'][0]] = query


class ReaderQATests(unittest.TestCase):
    def test_both_issue_destinations_are_available_in_each_chapter_mode(self):
        for unit, intake in ((1, None), (1, ('https://example.com', 'sitekey')), ('A1', None)):
            for ko in (False, True):
                with self.subTest(unit=unit, intake=intake, ko=ko):
                    page = chapter_tools(unit, 'Chapter', 'a' * 40, '', ko, intake)
                    links = IssueLinks(page).links
                    self.assertEqual(set(links), {'question.md', 'correction.md'})
                    self.assertIn('Kind: question', links['question.md']['body'][0])
                    self.assertIn('Kind: correction', links['correction.md']['body'][0])
                    self.assertNotIn('/discussions/new', page)

    def test_legacy_fragment_keeps_public_questions_without_giscus(self):
        for ko in (False, True):
            with self.subTest(ko=ko):
                panel = chapter_tools(1, 'Syntax', 'a' * 40, '', ko, None)
                page = chapter_open_notes(panel, 1, ko=ko)
                self.assertEqual(page.count('id="chapter-discussion"'), 1)
                fragment = page.split('id="chapter-discussion"', 1)[1]
                self.assertNotIn('class="discussion-panel"', page)
                self.assertNotIn('class="giscus"', page)
                if ko:
                    self.assertIn('class="chapter-questions"', fragment)
                    for number in (67, 68):
                        self.assertIn(f'href="https://github.com/Maokami/programming-languages/discussions/{number}"',
                                      fragment)
                self.assertIn('class="saved"', page)
                self.assertIn('class="feedback-progress"', page)

    def test_approved_legacy_questions_use_passages_and_static_index(self):
        page = '<main><p id="ch01-s1-p-14b00bae71aa" data-passage>Text</p><h2 id="ch01-s2">Section</h2><!-- approved-reader-questions --></main>'
        with TemporaryDirectory() as reviews:
            built = chapter_open_notes(page, 1, ko=True, reviews_directory=reviews)
        locations = ReaderLocations()
        locations.feed(built)
        self.assertIn('ch01-s1-p-14b00bae71aa', locations.anchors)
        self.assertIn('data-notes-for="ch01-s1-p-14b00bae71aa"', built)
        self.assertNotIn('data-notes-for="ch01-s2-p-4c593034b40f"', built)
        self.assertNotIn('data-notes-for="ch01-s2"', built)
        self.assertIn('discussioncomment-20096245', built)
        self.assertIn('discussioncomment-20096246', built)
        self.assertIn('답변 완료', built)
        self.assertIn('구조적 귀납법', built)
        self.assertIn('eval(x+4, σ)', built)
        self.assertIn('href="#reader-note-discussions-67"', built)
        self.assertNotIn('discussioncomment-', chapter_open_notes(page, 1))

    def test_approval_removal_answer_withdrawal_and_badge_precedence(self):
        manifest = json.loads(review_index.DISCUSSION_NOTES.read_text())
        discussion = manifest['discussions'][0]
        answer = discussion['verifiedAnswer']
        page = '<main><!-- approved-reader-questions --></main>'
        with TemporaryDirectory() as temp:
            root = Path(temp)
            reviews = root / 'reviews'
            reviews.mkdir()
            issues_path = root / 'open-notes.json'
            discussions_path = root / 'discussions.json'
            # Same number, different source kinds. The v1 issue must remain a separate note.
            issue = dict(number=67, url=review_index.REPO + '/issues/67', chapter=1,
                         edition='ko', anchor=discussion['anchor'], title='보존할 이슈')
            issues_path.write_text(json.dumps({'schema_version': 1, 'notes': [issue]}))

            def render(rows):
                discussions_path.write_text(json.dumps(dict(manifest, discussions=rows)))
                return chapter_open_notes(page, 1, ko=True, notes_path=issues_path,
                                          discussions_path=discussions_path, reviews_directory=reviews)

            unsafe = '<img src="https://example.com/pixel">\n![image](https://example.com/image)'
            edited_answer = dict(answer, text=unsafe)
            answered = render([dict(discussion, verifiedAnswer=edited_answer)])
            self.assertIn('이 장의 공개 질문 2', answered)
            self.assertEqual(answered.count('id="reader-note-discussions-67"'), 1)
            self.assertEqual(answered.count('id="reader-note-issues-67"'), 1)
            self.assertIn('답변 완료', answered)
            self.assertIn('&lt;img src=&quot;https://example.com/pixel&quot;&gt;', answered)
            self.assertNotIn('<img', answered)
            self.assertNotIn('href="https://example.com', answered)

            # A reviewed comment uses its full canonical identity, separate from the issue.
            key = 'a' * 64
            review = dict(key=key, source_url=answer['url'], contributor='@Maokami',
                          disposition='change', target='ko/chapter-01/#' + discussion['anchor'])
            review_path = reviews / (key + '.json')
            review_path.write_text(json.dumps(review))
            applied = render([discussion])
            self.assertIn('본문 반영됨', applied)
            self.assertIn('채택 답변', applied)
            self.assertNotIn('답변 완료', applied)
            self.assertIn('id="reader-note-issues-67"', applied)
            review_path.unlink()

            for answer_without_approval in (None, dict(answer, url=issue['url']),
                                            dict(answer, sourceCommentId=answer['sourceCommentId'] + 1)):
                with self.subTest(answer=answer_without_approval):
                    withdrawn = render([dict(discussion, verifiedAnswer=answer_without_approval)])
                    self.assertNotIn('채택 답변', withdrawn)
                    self.assertNotIn('답변 완료', withdrawn)
                    self.assertIn('검토 중', withdrawn)

            for rows in ([], [dict(discussion, url=issue['url'])]):
                removed = render(rows)
                self.assertNotIn('reader-note-discussions-67', removed)
                self.assertIn('id="reader-note-issues-67"', removed)
                self.assertIn('이 장의 공개 질문 1', removed)

            with self.assertRaisesRegex(ValueError, 'Duplicate Discussion #67'):
                render([discussion, discussion])

    def test_discussion_manifest_triggers_pages_and_book_verification(self):
        import shlex
        import yaml

        workflows = review_index.DISCUSSION_NOTES.parent.parent / '.github/workflows'
        path = 'feedback/discussion-notes.json'
        pages = yaml.load((workflows / 'pages.yml').read_text(), Loader=yaml.BaseLoader)
        self.assertIn(path, pages['on']['push']['paths'])
        tests = yaml.safe_load((workflows / 'feedback-tests.yml').read_text())
        scope = next(step for job in tests['jobs'].values() for step in job['steps']
                     if step.get('id') == 'scope')
        diff = next(line for line in scope['run'].splitlines() if line.strip().startswith('if git diff '))
        self.assertIn(path, shlex.split(diff.split(' -- ', 1)[1].split(';', 1)[0]))

    def test_discussion_boundaries_and_escaped_quote(self):
        manifest = json.loads(review_index.DISCUSSION_NOTES.read_text())
        question = manifest['discussions'][0]
        answer = question['verifiedAnswer']
        with TemporaryDirectory() as temp:
            fixture = Path(temp) / 'discussion-notes.json'

            def load(row):
                fixture.write_text(json.dumps(dict(manifest, discussions=[row])))
                return review_index.load_discussion_notes(fixture)

            for invalid in (dict(revision='a' * 39), dict(revision='g' * 40), dict(anchor='ch02-s1')):
                with self.subTest(invalid=invalid):
                    self.assertEqual(load(dict(question, **invalid)), [])
            for length in (8000, 8001):
                with self.subTest(length=length):
                    text = 'a' * length
                    notes = load(dict(question, verifiedAnswer=dict(answer, text=text)))
                    verified = notes[0]['verifiedAnswer']
                    self.assertEqual(verified['text'] if verified else None, text if length == 8000 else None)
            notes = load(dict(question, quote='<img src="https://example.com/quote">',
                              verifiedAnswer=dict(answer, text='a\u0007\u202eb\nc')))
            self.assertEqual(notes[0]['verifiedAnswer']['text'], 'ab\nc')
            notes[0]['status'] = 'answered'
            rendered = review_index.render_note_item(notes[0], ko=True)
            self.assertIn('&lt;img src=&quot;https://example.com/quote&quot;&gt;', rendered)
            self.assertNotIn('<img', rendered)

    def test_reader_notes_snapshot_contract(self):
        with TemporaryDirectory() as temp:
            with patch.dict('os.environ', {'OPEN_NOTES_PATH': str(Path(temp) / 'absent.json')}):
                review_index.write_reader_notes_snapshot(temp)
            snapshot = json.loads((Path(temp) / 'reader-notes.json').read_text())
            self.assertEqual(snapshot['schema_version'], 1)
            self.assertEqual(snapshot['repository'], 'Maokami/programming-languages')
            self.assertEqual([(note['kind'], note['number'], note['verifiedAnswer']['sourceCommentId'])
                              for note in snapshot['notes'] if note['kind'] == 'discussions'],
                             [('discussions', 67, 20096245), ('discussions', 68, 20096246)])

            resolved = {n['number']: n for n in snapshot['notes'] if n['status'] == 'resolved'}
            self.assertTrue({157, 183, 192} <= resolved.keys())
            chapter_one = {
                198: ('ch01-s2-p-73f11eb68b23', 220),
                199: ('ch01-s2-p-007063e3efd0', 220),
                238: ('ch01-s2-p-73f11eb68b23', 243),
                239: ('ch01-s2-p-8d290af44f09', 243),
                240: ('ch01-s2-p-007063e3efd0', 243),
            }
            for number, (anchor, pr) in chapter_one.items():
                note = resolved[number]
                self.assertEqual(note['anchor'], anchor)
                self.assertEqual(note['pr'], pr)
                self.assertNotIn('reason_ko', note)
                for ko in (True, False):
                    card = review_index.render_note_item(note, ko)
                    self.assertIn('완료됨' if ko else 'Resolved', card)
                    self.assertIn(escape(note['answer_ko' if ko else 'answer_en']), card)
