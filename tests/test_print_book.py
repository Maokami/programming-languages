import json
import os
import sys
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))

from editions import chapter_link, units
from print_book import (
    EXTRACT,
    PUBLIC_SITE,
    VOLUMES,
    Article,
    Source,
    print_link,
    publication_groups,
    render_volume,
)


class PublicationUnitsTest(unittest.TestCase):
    def test_korean_and_english_share_all_publication_units(self):
        expected = [*range(1, 38), *(f"A{i}" for i in range(1, 8))]
        for ko in (False, True):
            with self.subTest(ko=ko):
                self.assertEqual([n for *_, members in units(ko) for n in members], expected)

    def test_korean_chapter_links_follow_the_published_slugs(self):
        self.assertEqual(chapter_link(4, True), "chapter-04/index.html")
        self.assertEqual(chapter_link(37, True), "chapter-37/index.html")
        self.assertEqual(chapter_link("A7", True), "appendix-a7/index.html")


class PrintLinkTest(unittest.TestCase):
    def test_pdf_links_resolve_against_the_selected_edition_and_parts(self):
        item = Article(Source("/ko/chapter-02/index.html", "chapter-02"), "",
                       "", {"ch02-s1": "section-2"}, [], [], [])
        glossary = Article(Source("/ko/glossary/index.html", "glossary"), "",
                           "", {"term-guard": "term-1"}, [], [], [])
        articles = {article.source.path: article for article in (item, glossary)}
        base = "http://127.0.0.1:12345"
        examples = {
            "/ko/chapter-02/": "#print-chapter-02",
            "/ko/chapter-02/index.html#ch02-s1": "#section-2",
            "/ko/glossary/index.html#term-%67uard": "#term-1",
            "/find/?domain=Verso.Genre.Manual.section&name=ch02-s1": "#section-2",
            "/find/?domain=other&name=ch02-s1": PUBLIC_SITE + "/find/?domain=other&name=ch02-s1",
            "/ko/chapter-02/?foo=1#ch02-s1": PUBLIC_SITE + "/ko/chapter-02/?foo=1#ch02-s1",
            "/ko/chapter-02/#missing": PUBLIC_SITE + "/ko/chapter-02/#missing",
            "/chapter-02/#ch02-s1": PUBLIC_SITE + "/chapter-02/#ch02-s1",
            "/ko/chapter-03/#ch03": PUBLIC_SITE + "/ko/chapter-03/#ch03",
            "/ko/glossary/index.html#outside": PUBLIC_SITE + "/ko/glossary/index.html#outside",
        }
        for href, expected in examples.items():
            with self.subTest(href=href):
                self.assertEqual(print_link(base + href, base, articles), expected)
        self.assertEqual(print_link(PUBLIC_SITE + "/ko/chapter-02/#ch02-s1", base, articles),
                         "#section-2")
        self.assertEqual(print_link("https://maokami.github.io/another-project/", base, articles),
                         "https://maokami.github.io/another-project/")
        self.assertEqual(print_link("https://example.org/#test", base, articles),
                         "https://example.org/#test")


class VolumeTest(unittest.TestCase):
    def test_all_part_boundaries_and_supplements(self):
        parts = (
            ["part-1", *(f"chapter-{n:02}" for n in range(1, 14)), "imp-card"],
            ["part-2", *(f"chapter-{n:02}" for n in range(14, 30)), "lambda-card"],
            ["part-3", *(f"chapter-{n:02}" for n in range(30, 38))],
            [*(f"appendix-a{n}" for n in range(1, 8)), "machine-card"],
        )
        for ko in (False, True):
            for volume, expected in zip(VOLUMES[1:], parts):
                with self.subTest(volume=volume, ko=ko):
                    [(_, sources)] = publication_groups(volume, ko)
                    prefix = "/ko" if ko else ""
                    self.assertEqual([item.path for item in sources],
                                     [f"{prefix}/{slug}/index.html" for slug in expected])
            full = [source.key for _, sources in publication_groups("full", ko) for source in sources]
            self.assertEqual(full, parts[0][:-1] + parts[1][:-1] + parts[2] + parts[3][:-1] +
                             ["imp-card", "machine-card", "lambda-card", "glossary"])
            for chapter in range(1, 38):
                [(_, [source])] = publication_groups("full", ko, smoke=chapter)
                self.assertEqual(source.key, f"chapter-{chapter:02}")


@unittest.skipUnless(os.environ.get("PRINT_BOOK_BROWSER_TESTS") == "1",
                     "set PRINT_BOOK_BROWSER_TESTS=1 with Chromium and PDF dependencies")
class ChromiumTest(unittest.TestCase):
    def test_paginated_contents_links_and_three_level_outline(self):
        from playwright.sync_api import sync_playwright
        from pypdf import PdfReader

        with TemporaryDirectory() as folder, sync_playwright() as api:
            site = Path(folder)
            browser = api.chromium.launch(executable_path=os.environ.get("CHROME_BIN"))
            page = browser.new_page()
            page.emulate_media(media="print")
            page.set_content("""
              <main><section><h1>Chapter 1</h1>
              <h2 id="target">Section One</h2>
              <div class="key-terms"><dfn class="term-ref">invariant</dfn> <span>preserved span</span></div>
              <div class="annotated-formula"><span>formula explanation</span></div>
              <button>body button</button><button class="chapter-print-actions">UI button</button>
              <a href="chapter-02/index.html#target">Jump</a>
              <figure class="pl-figure"><svg width="100" height="100" aria-labelledby="title">
                <title id="title">Diagram</title>
                <defs><marker id="arrow"></marker></defs>
                <path d="M 0 0 L 5 5" marker-end="url(#arrow)"/>
              </svg></figure></section></main>
            """.replace('href="chapter-', 'href="http://127.0.0.1:9999/chapter-'))
            base = "http://127.0.0.1:9999"
            articles = []
            # A forced break every 20 TOC rows exercises a measured three-page contents.
            stylesheet = base + "/synthetic.css"
            page.route(stylesheet, lambda route: route.fulfill(
                content_type="text/css",
                body=".contents li:nth-child(20n + 21) { break-before: page; }",
            ))
            for n in range(1, 43):
                key = f"chapter-{n:02}"
                result = page.evaluate(EXTRACT, {"key": key, "label": "", "cover": False})
                result["title"] = f"Chapter {n}"
                result["styles"] = [stylesheet]
                articles.append(Article(Source(f"/{key}/index.html", key), **result))
            self.assertIn('<dfn class="term-ref">invariant</dfn>', articles[0].markup)
            self.assertIn('<span>preserved span</span>', articles[0].markup)
            self.assertIn("body button", articles[0].markup)
            self.assertNotIn("UI button", articles[0].markup)
            for article in articles[:2]:
                self.assertIn(f'url(#{article.ids["arrow"]})', article.markup)
                self.assertIn(f'aria-labelledby="{article.ids["title"]}"', article.markup)
            self.assertNotEqual(articles[0].ids["arrow"], articles[1].ids["arrow"])

            pdf = site / "test.pdf"
            # A local URL supplies the origin for same-document PDF links and styles.
            page.route(base + "/", lambda route: route.fulfill(body="fixture"))
            page.goto(base + "/")
            render_volume(page, base, [("Part 1", articles)], None, False, "Test book", pdf)
            reader = PdfReader(pdf)
            part, chapters = reader.outline
            chapter, sections = chapters[:2]
            self.assertEqual((part.title, chapter.title, sections[0].title),
                             ("Part 1", "Chapter 1", "Section One"))
            self.assertEqual(reader.get_destination_page_number(chapter), 3)
            self.assertEqual(reader.get_destination_page_number(sections[0]), 3)
            toc = " ".join(reader.pages[0].extract_text().split())
            self.assertRegex(toc, r"Chapter 1 4\b")
            self.assertRegex(toc, r"Chapter 14 17\b")
            self.assertIn("invariant preserved span", reader.pages[3].extract_text())
            self.assertIn("formula explanation", reader.pages[3].extract_text())
            links = [annotation.get_object().get("/Dest") for annotation in reader.pages[3]["/Annots"]]
            target = "/" + articles[1].ids["target"]
            self.assertIn(target, links)
            self.assertEqual(reader.get_destination_page_number(reader.named_destinations[target]), 4)
            browser.close()


def verify_smoke(folder=None):
    from pypdf import PdfReader

    folder = Path(folder or Path(os.environ["RUNNER_TEMP"]) / "pdf-smoke")
    for edition, phrase in (("en", "Big-Step Semantics of Commands"), ("ko", "명령의 큰걸음 의미론")):
        reader = PdfReader(folder / f"pl-chapter-02-{edition}.pdf")
        text = " ".join(" ".join(page.extract_text().split()) for page in reader.pages)
        assert len(reader.pages) > 2 and phrase in text, edition
        assert "σ" in text and "⇓" in text and "\ufffd" not in text, edition
        assert len(reader.outline[1][1]) >= 2, edition
        print(f"Ch02 {edition}: {len(reader.pages)} pages; title, formula and section bookmarks verified")


def verify_release(folder=None, source_commit=None):
    from pypdf import PdfReader

    folder = Path(folder or Path(os.environ["RUNNER_TEMP"]) / "pdf-release")
    manifest = json.loads((folder / "manifest.json").read_text())
    assert manifest["source_commit"] == (source_commit or os.environ["GITHUB_SHA"])
    expected = {f"pl-{part}-{edition}.pdf" for part in ("book", *VOLUMES[1:]) for edition in ("en", "ko")}
    assert set(manifest["files"]) == expected
    for name, metadata in manifest["files"].items():
        path = folder / name
        assert path.stat().st_size == metadata["bytes"], name
        assert sha256(path.read_bytes()).hexdigest() == metadata["sha256"], name
        reader = PdfReader(path)
        assert len(reader.pages) == metadata["pages"] and reader.outline, name
