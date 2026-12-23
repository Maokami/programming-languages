import json
import os
import shutil
import subprocess
import sys
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import dedent

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))

from editions import chapter_link, units
from print_book import (
    EXTRACT,
    PUBLIC_SITE,
    TRANSLATION_NOTICE,
    VOLUMES,
    Article,
    Source,
    generate,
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


@unittest.skipUnless(shutil.which("jq") and shutil.which("bash"), "requires jq and Bash")
class ReleaseWorkflowTest(unittest.TestCase):
    def test_manifest_is_published_only_after_remote_pdfs_match(self):
        workflow = Path(__file__).resolve().parents[1] / ".github/workflows/build-pdfs.yml"
        step = workflow.read_text().split("      - name: Update the rolling PDF release\n", 1)[1]
        shell = dedent(step.split("        run: |\n", 1)[1])
        for scenario in ("retry", "first", "pdf-size", "pdf-digest", "manifest-digest"):
            with self.subTest(scenario=scenario), TemporaryDirectory() as folder:
                root = Path(folder)
                artifacts = root / "pdf-release"
                artifacts.mkdir()
                files = {}
                for n in range(10):
                    data = f"PDF {n}".encode()
                    name = f"asset-{n}.pdf"
                    (artifacts / name).write_bytes(data)
                    files[name] = {"bytes": len(data), "sha256": sha256(data).hexdigest()}
                (artifacts / "manifest.json").write_text(json.dumps({
                    "source_commit": "fixture", "files": files,
                }))
                (root / "gh").write_text(f"#!{sys.executable}\n" + dedent(r"""
                    import hashlib
                    import json
                    import os
                    import sys
                    from pathlib import Path

                    scenario = os.environ["SCENARIO"]
                    args = sys.argv[1:]
                    state_file = Path("state.json")
                    existing = state_file.exists()
                    state = json.loads(state_file.read_text()) if existing else {
                        "assets": [{"name": "manifest.json", "digest": "sha256:old", "size": 3}],
                        "isDraft": False,
                    }
                    with Path("calls").open("a") as calls:
                        print(" ".join(args), file=calls)
                    if args[:2] == ["release", "view"]:
                        if scenario == "first" and not existing:
                            sys.exit(1)
                        print(json.dumps(state))
                    elif args[:2] == ["release", "create"]:
                        state = {"assets": [], "isDraft": True}
                    elif args[:2] == ["release", "delete-asset"]:
                        state["assets"] = [a for a in state["assets"] if a["name"] != args[3]]
                    elif args[:2] == ["release", "upload"]:
                        asset = Path(args[3])
                        if scenario == "retry" and asset.name == "asset-0.pdf" and not Path("failed").exists():
                            Path("failed").touch()
                            sys.exit(1)
                        data = asset.read_bytes()
                        digest = "sha256:" + hashlib.sha256(data).hexdigest()
                        if (scenario == "pdf-digest" and asset.name == "asset-9.pdf"
                                or scenario == "manifest-digest" and asset.name == "manifest.json"):
                            digest = "sha256:wrong"
                        size = len(data) + (scenario == "pdf-size" and asset.name == "asset-9.pdf")
                        state["assets"] = [a for a in state["assets"] if a["name"] != asset.name]
                        state["assets"].append({"name": asset.name, "size": size, "digest": digest})
                    elif args[:2] == ["release", "edit"] or args[0] == "api":
                        state["isDraft"] = False
                    else:
                        sys.exit(2)
                    state_file.write_text(json.dumps(state))
                """).lstrip())
                (root / "sleep").write_text("#!/bin/sh\nexit 0\n")
                for executable in ("gh", "sleep"):
                    (root / executable).chmod(0o755)
                env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", SCENARIO=scenario,
                           SOURCE_COMMIT="fixture", GITHUB_REPOSITORY="test/book")
                result = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", shell],
                                        check=False, cwd=root, env=env, capture_output=True, text=True)
                calls = (root / "calls").read_text().splitlines()
                uploads = [line.split()[3] for line in calls if line.startswith("release upload")]
                manifest = "pdf-release/manifest.json"
                state = json.loads((root / "state.json").read_text())
                has_manifest = any(a["name"] == "manifest.json" for a in state["assets"])
                if scenario in ("first", "retry"):
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(set(uploads[:-1]), {f"pdf-release/{name}" for name in files})
                    self.assertEqual(uploads[-1], manifest)
                    self.assertTrue(has_manifest)
                    self.assertIn("release view pdf-latest --json assets --repo test/book", calls[-2])
                    self.assertTrue(calls[-1].startswith("release edit" if scenario == "first" else "api"))
                    if scenario == "retry":
                        self.assertEqual(uploads.count("pdf-release/asset-0.pdf"), 2)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(has_manifest)
                    self.assertFalse(any(line.startswith(("api", "release edit")) for line in calls))
                    self.assertEqual(manifest in uploads, scenario == "manifest-digest")


@unittest.skipUnless(os.environ.get("PRINT_BOOK_BROWSER_TESTS") == "1",
                     "set PRINT_BOOK_BROWSER_TESTS=1 with Chromium and PDF dependencies")
class ChromiumTest(unittest.TestCase):
    def test_korean_volume_falls_back_for_waiting_and_unpublished_chapters(self):
        from pypdf import PdfReader

        with TemporaryDirectory() as folder:
            site = Path(folder)
            for slug in ["part-1", "imp-card", *(f"chapter-{n:02}" for n in range(1, 14))]:
                for prefix in ("", "ko/"):
                    target = site / prefix / slug / "index.html"
                    target.parent.mkdir(parents=True)
                    target.write_text(
                        f'<main><section><h1>{slug}</h1><h2 id="body">Section</h2>'
                        f'<p>{"Korean" if prefix else "English"} manuscript {slug}</p>'
                        '<a href="#body">Jump</a></section></main>',
                    )
            waiting = site / "ko/chapter-02/index.html"
            waiting.write_text(
                '<!doctype html><html lang="ko"><meta charset="utf-8">'
                '<meta name="viewport" content="width=device-width, initial-scale=1">'
                '<title>번역 갱신 대기</title><h1>번역 갱신 대기</h1>'
                '<p>원문 또는 용어가 바뀌어 이 장의 번역을 다시 대조하고 있습니다.</p>'
                '<a id="original" href="../../chapter-02/index.html">같은 위치의 영어 원문</a> · '
                '<a href="../index.html">한국어판 목차</a>'
                '<script>document.querySelector("#original").hash=location.hash;</script></html>'
            )
            (site / "ko/chapter-03/index.html").unlink()
            (site / "release.json").write_text('{"source_commit":"fixture"}')
            output = site / "out"
            chrome = os.environ.get("CHROME_BIN")
            generate(site, output, chrome, ("ko",), ("part1",), None)

            manifest = json.loads((output / "manifest.json").read_text())
            self.assertEqual(manifest["fallback_units"], ["chapter-02", "chapter-03"])
            pdf = PdfReader(output / "pl-part1-ko.pdf")
            text = "".join(page.extract_text() for page in pdf.pages)
            self.assertIn("English manuscript chapter-02", text)
            self.assertIn("English manuscript chapter-03", text)
            self.assertIn("Korean manuscript chapter-04", text)
            self.assertIn("최신영문본문을수록합니다.", "".join(text.split()))
            self.assertIn("/print-chapter-02-id-0", pdf.named_destinations)
            waiting.write_text("<h1>Unexpected malformed Korean page</h1>")
            with self.assertRaisesRegex(Exception, "Missing printable body"):
                generate(site, output, chrome, ("ko",), ("part1",), None)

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
        if edition == "ko" and "".join(TRANSLATION_NOTICE.split()) in "".join(text.split()):
            phrase = "Big-Step Semantics of Commands"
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
