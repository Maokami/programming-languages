import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import review_index


def sample_chapter(number=1, ko=False):
    heading = "1. 산술식" if ko else "1. Arithmetic Expressions"
    s1 = "1.1. 문법" if ko else "1.1. Syntax"
    s2 = "1.2. 평가" if ko else "1.2. Evaluation"
    alt = f'chapter-{number:02}/index.html' if ko else f'ko/chapter-{number:02}/index.html'
    return (
        f'<!doctype html><html lang="{"ko" if ko else "en"}"><head><base href="{"../../" if ko else "./../"}">'
        f'<title>{heading}</title></head><body><main><section>'
        f'<h1 id="ch{number:02}">{heading}<span class="permalink-widget"><a>#</a></span></h1>'
        f'<nav class="edition-switch"><a class="edition-link" href="{alt}">Alt</a></nav>'
        f'<h2 id="ch{number:02}-s1">{s1}<span class="permalink-widget"><a>#</a></span></h2>'
        f'<p id="ch{number:02}-s1-p-definition-1-1" data-passage>First paragraph.</p>'
        f'<h2 id="ch{number:02}-s2">{s2}<span class="permalink-widget"><a>#</a></span></h2>'
        f'<p id="ch{number:02}-s2-p-abc123456789" data-passage>Second paragraph.</p>'
        f'</section></main></body></html>'
    )


def sample_glossary():
    return (
        '<!doctype html><html lang="en"><head><base href="./../"><title>Glossary</title></head>'
        '<body><header><h1>Programming Languages</h1></header>'
        '<nav id="toc"><div class="split-toc book"><div class="course-toc">OLD</div></div></nav>'
        '<main><section><h1 id="glossary">Glossary</h1><p>Terms</p></section></main></body></html>'
    )


def write_record(directory, key, **fields):
    record = {
        "key": key,
        "source_url": "https://github.com/Maokami/programming-languages/issues/61",
        "contributor": "@Maokami",
        "disposition": "change",
        "reason_ko": "설명 보강",
        "target": "ko/chapter-01/#ch01-s1-p-definition-1-1",
        "sections": ["Session 01 §1.1"],
        "validation": ["checked"],
        **fields,
    }
    (directory / f"{key}.json").write_text(json.dumps(record, ensure_ascii=False), encoding="utf-8")


class ReviewIndexCreditTests(unittest.TestCase):
    def test_inline_credit_placed_after_paragraph_and_excludes_non_changes(self):
        with TemporaryDirectory() as tmp:
            reviews = Path(tmp)
            write_record(reviews, "a" * 64, contributor="@Maokami",
                         source_url="https://github.com/Maokami/programming-languages/issues/51",
                         target="ko/chapter-01/#ch01-s1-p-definition-1-1")
            write_record(reviews, "b" * 64, contributor="홍길동 (KAIST)",
                         source_url="https://github.com/Maokami/programming-languages/issues/65",
                         target="ko/chapter-01/#ch01-s2")
            write_record(reviews, "c" * 64, contributor=None,
                         source_url="https://github.com/Maokami/programming-languages/issues/87",
                         target="ko/chapter-01/#ch01-s2")
            write_record(reviews, "d" * 64, disposition="no-change", contributor="@Reader",
                         source_url="https://github.com/Maokami/programming-languages/issues/83",
                         target="ko/chapter-01/#ch01-s2-p-abc123456789")

            ko_page, ko_list = review_index.chapter_reviews(sample_chapter(1, ko=True), 1, ko=True, directory=reviews)
            en_page, en_list = review_index.chapter_reviews(sample_chapter(1, ko=False), 1, ko=False, directory=reviews)

            # Paragraph credit sits immediately after </p>, not inside <p>.
            self.assertIn(
                '<p id="ch01-s1-p-definition-1-1" data-passage>First paragraph.</p>'
                '<div class="reader-credit" role="note" data-credit-for="ch01-s1-p-definition-1-1">',
                ko_page,
            )
            self.assertIn("@Maokami", ko_page)
            self.assertIn("이슈 #51", ko_page)
            self.assertIn("Issue #51", en_page)

            # Two changes on #ch01-s2 are grouped into one credit block with display name + anonymous label.
            self.assertEqual(ko_page.count('data-credit-for="ch01-s2"'), 1)
            self.assertIn("홍길동 (KAIST)", ko_page)
            self.assertIn("익명 독자", ko_page)
            self.assertIn("Anonymous reader", en_page)

            # no-change record has no inline credit block, while still appearing in published-reviews.
            self.assertNotIn('data-credit-for="ch01-s2-p-abc123456789"', ko_page)
            self.assertIn('data-review-source="issues/83"', ko_list)
            self.assertIn('data-review-source="issues/83"', en_list)

    def test_h1_target_preserves_edition_switch_immediately_after_h1(self):
        with TemporaryDirectory() as tmp:
            reviews = Path(tmp)
            write_record(reviews, "e" * 64, contributor=None,
                         source_url="https://github.com/Maokami/programming-languages/issues/99",
                         target="chapter-01/#ch01")
            page, _ = review_index.chapter_reviews(sample_chapter(1, ko=False), 1, ko=False, directory=reviews)
            self.assertIn('</h1><nav class="edition-switch">', page)
            self.assertIn('</nav><div class="reader-credit" role="note" data-credit-for="ch01">', page)

    def test_write_contributions_builds_bilingual_pages_with_resolved_sections(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            site = root / "site"
            reviews = root / "reviews"
            reviews.mkdir()
            (site / "glossary").mkdir(parents=True)
            (site / "chapter-01").mkdir(parents=True)
            (site / "ko" / "chapter-01").mkdir(parents=True)
            (site / "glossary" / "index.html").write_text(sample_glossary(), encoding="utf-8")
            (site / "chapter-01" / "index.html").write_text(sample_chapter(1, ko=False), encoding="utf-8")
            (site / "ko" / "chapter-01" / "index.html").write_text(sample_chapter(1, ko=True), encoding="utf-8")

            write_record(reviews, "1" * 64, contributor="@Maokami",
                         source_url="https://github.com/Maokami/programming-languages/issues/51",
                         target="ko/chapter-01/#ch01-s1-p-definition-1-1")
            write_record(reviews, "2" * 64, contributor=None,
                         source_url="https://github.com/Maokami/programming-languages/discussions/1#discussioncomment-19947525",
                         target="chapter-01/#ch01-s1")
            write_record(reviews, "3" * 64, disposition="no-change", contributor="@Ignored",
                         source_url="https://github.com/Maokami/programming-languages/issues/83",
                         target="ko/chapter-01/#ch01-s2")

            en_names = {n: f"Chapter {n}" for n in range(1, 38)}
            en_names[1] = "Arithmetic Expressions"
            for i in range(1, 8):
                en_names[f"A{i}"] = f"Appendix A.{i}"
            ko_names = dict(en_names)
            ko_names[1] = "산술식"
            ko_rows = {n: (f"chapter-{n:02}/index.html", "en", f"Chapter {n}", "번역 대기") for n in range(1, 38)}
            ko_rows[1] = ("ko/chapter-01/index.html", "ko", "산술식", "")
            for i in range(1, 8):
                ko_rows[f"A{i}"] = (f"appendix-a{i}/index.html", "en", f"Appendix A.{i}", "번역 대기")

            review_index.write_contributions(
                site, en_names, ko_names, ko_rows, available={1}, directory=reviews
            )

            en_html = (site / "contributions" / "index.html").read_text(encoding="utf-8")
            ko_html = (site / "ko" / "contributions" / "index.html").read_text(encoding="utf-8")

            self.assertIn("Reader contributions", en_html)
            self.assertIn("@Maokami", en_html)
            self.assertIn("Anonymous reader", en_html)
            self.assertIn("1.1. Syntax", en_html)
            self.assertIn('href="chapter-01/index.html#ch01-s1-p-definition-1-1"', en_html)
            self.assertIn('href="ko/contributions/index.html"', en_html)
            self.assertNotIn("@Ignored", en_html)

            self.assertIn("독자 기여", ko_html)
            self.assertIn('<html lang="ko">', ko_html)
            self.assertIn('<base href="../../">', ko_html)
            self.assertIn("@Maokami", ko_html)
            self.assertIn("익명 독자", ko_html)
            self.assertIn("1.1. 문법", ko_html)
            self.assertIn('href="ko/chapter-01/index.html#ch01-s1-p-definition-1-1"', ko_html)
            self.assertIn('href="contributions/index.html"', ko_html)
            self.assertNotIn("@Ignored", ko_html)

    def test_empty_contributions_and_invalid_contributor_rejected(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            site = root / "site"
            reviews = root / "reviews"
            reviews.mkdir()
            (site / "glossary").mkdir(parents=True)
            (site / "glossary" / "index.html").write_text(sample_glossary(), encoding="utf-8")
            en_names = {n: f"Chapter {n}" for n in range(1, 38)}
            for i in range(1, 8):
                en_names[f"A{i}"] = f"Appendix A.{i}"
            ko_rows = {n: (f"chapter-{n:02}/index.html", "en", f"Chapter {n}", "번역 대기") for n in range(1, 38)}
            for i in range(1, 8):
                ko_rows[f"A{i}"] = (f"appendix-a{i}/index.html", "en", f"Appendix A.{i}", "번역 대기")
            review_index.write_contributions(site, en_names, en_names, ko_rows, available=set(), directory=reviews)
            self.assertIn("No published reader contributions yet.", (site / "contributions/index.html").read_text())
            self.assertIn("아직 반영된 독자 기여가 없습니다.", (site / "ko/contributions/index.html").read_text())

            for bad in ("<script>", "@bad login", "https://evil.com", "a" * 41, ""):
                write_record(reviews, "f" * 64, contributor=bad)
                with self.assertRaises(ValueError, msg=repr(bad)):
                    review_index.load_records(reviews)

            # F3: omitting the contributor key completely must also fail review record loading.
            missing_key = {
                "key": "f" * 64,
                "source_url": "https://github.com/Maokami/programming-languages/issues/13",
                "disposition": "change",
                "target": "chapter-01/#ch01-s1-p-definition-1-1",
                "reason_ko": "테스트",
                "sections": ["1.1"],
                "validation": ["unittest"],
            }
            (reviews / ("f" * 64 + ".json")).write_text(json.dumps(missing_key), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing contributor"):
                review_index.load_records(reviews)

    def test_open_note_on_previous_anchor_alias_or_non_addressable_id_never_fails(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reviews = root / "reviews"
            reviews.mkdir()
            notes_path = root / "open-notes.json"
            write_record(
                reviews, "9" * 64,
                contributor="Alice & Bob",
                source_url="https://github.com/Maokami/programming-languages/issues/13",
                target="chapter-01/#ch01-s1-p-definition-1-1",
                previous_anchors=["ch01-s1-p-oldalias1234"],
            )
            page, _ = review_index.chapter_reviews(sample_chapter(1, ko=False), 1, ko=False, directory=reviews)
            # Add a non-addressable div inside s2 and a span-only id for a missing section.
            page = page.replace(
                '<p id="ch01-s2-p-abc123456789" data-passage>Second paragraph.</p>',
                '<p id="ch01-s2-p-abc123456789" data-passage>Second paragraph.</p>'
                '<div id="ch01-s2-p-nonblock">not a p/pre/h</div>'
                '<span id="ch01-s99-p-orphan"></span>',
            )
            notes_path.write_text(json.dumps({
                "schema_version": 1,
                "notes": [
                    {
                        "number": 201,
                        "url": "https://github.com/Maokami/programming-languages/issues/201",
                        "chapter": 1,
                        "edition": "ko",
                        "anchor": "ch01-s1-p-oldalias1234",
                        "contributor": "Kim & Lee",
                        "title": "Question on historical alias",
                        "excerpt": "Should relocate to current paragraph without crashing.",
                        "status": "under_review",
                    },
                    {
                        "number": 202,
                        "url": "https://github.com/Maokami/programming-languages/issues/202",
                        "chapter": 1,
                        "edition": "en",
                        "anchor": "ch01-s2-p-nonblock",
                        "contributor": None,
                        "title": "Question on non-addressable div",
                        "excerpt": "Should fall back to section heading ch01-s2.",
                        "status": "under_review",
                    },
                    {
                        "number": 203,
                        "url": "https://github.com/Maokami/programming-languages/issues/203",
                        "chapter": 1,
                        "edition": "en",
                        "anchor": "ch01-s99-p-orphan",
                        "contributor": None,
                        "title": "Orphan note",
                        "excerpt": "Neither passage nor section is addressable; skip cleanly.",
                        "status": "under_review",
                    },
                ],
            }), encoding="utf-8")

            rendered = review_index.chapter_open_notes(
                page, 1, ko=False, notes_path=notes_path, reviews_directory=reviews
            )
            # Alias note relocates to current paragraph anchor without raising ValueError.
            self.assertIn('data-notes-for="ch01-s1-p-definition-1-1"', rendered)
            self.assertIn('data-issue="201"', rendered)
            # Non-addressable div falls back to section heading ch01-s2.
            self.assertIn('data-notes-for="ch01-s2"', rendered)
            self.assertIn('data-issue="202"', rendered)
            # Completely non-addressable orphan is skipped without raising.
            self.assertNotIn('data-issue="203"', rendered)
            # Ampersands in contributor names are HTML-escaped in both credit and note blocks.
            self.assertIn("Alice &amp; Bob", rendered)
            self.assertIn("Kim &amp; Lee", rendered)


if __name__ == "__main__":
    unittest.main()
