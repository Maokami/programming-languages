import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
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
                    page = chapter_tools(unit, 'Chapter', 'a' * 40, '', ko, 'Chapter', intake)
                    links = IssueLinks(page).links
                    self.assertEqual(set(links), {'question.md', 'correction.md'})
                    self.assertIn('Kind: question', links['question.md']['body'][0])
                    self.assertIn('Kind: correction', links['correction.md']['body'][0])
                    self.assertNotIn('/discussions/new', page)

    def test_approved_legacy_questions_use_passages_and_static_index(self):
        page = '<main><p id="ch01-s1-p-14b00bae71aa" data-passage>Text</p><!-- approved-reader-questions --></main>'
        built = chapter_open_notes(page, 1, ko=True)
        locations = ReaderLocations()
        locations.feed(built)
        self.assertIn('ch01-s1-p-14b00bae71aa', locations.anchors)
        self.assertIn('data-notes-for="ch01-s1-p-14b00bae71aa"', built)
        self.assertNotIn('data-notes-for="ch01-s2-p-4c593034b40f"', built)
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
            self.assertIn('공개 독자 질문 (2)', answered)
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
                self.assertIn('공개 독자 질문 (1)', removed)

            with self.assertRaisesRegex(ValueError, 'Duplicate Discussion #67'):
                render([discussion, discussion])
