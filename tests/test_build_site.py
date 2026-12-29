import contextlib
import io
import json
import re
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from urllib.parse import unquote

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import build_site


# Fixed independently of build_site: the default branch README and its license heading.
README_LICENSE = ("https://github.com/Maokami/programming-languages/blob/main/"
                  "README.md#%EB%9D%BC%EC%9D%B4%EC%84%A0%EC%8A%A4")


class BuildSiteReleaseTests(unittest.TestCase):
    def test_release_metadata(self):
        run = subprocess.run

        def run_with_fixture(command, **kwargs):
            if command[0] != "lake":
                return run(command, **kwargs)
            if "--output" in command:
                stage = Path(command[-1]) / "html-multi"
                stage.mkdir()
                (stage / "index.html").write_text(
                    '<html><head><base href="./"></head><body><main><p>Book</p></main>'
                    "</body></html>"
                )
                (stage / "static").mkdir()
                (stage / "static" / "workbook.html").write_text(
                    '<!doctype html><html lang="en"><head><title>Lean workbook</title></head>'
                    '<body class="workbook-fullscreen"><main data-workbook-fullscreen></main></body></html>'
                )

        def publish_korean(stage, _work):
            chapter = stage / "ko" / "chapter-01"
            chapter.mkdir(parents=True)
            (chapter / "index.html").write_text(
                '<html><head><base href="../../"></head><body><main>'
                '<div class="content-wrapper"><p>장</p><nav class="prev-next-buttons chapter-pager"></nav>'
                + ('</div>' if has_wrapper else '') + '</main></body></html>'
            )
            (chapter / "waiting.html").write_text(
                '<!doctype html><html lang="ko"><meta charset="utf-8"><title>Waiting</title>'
                '<h1>Waiting</h1></html>'
            )

        def lean_pages(stage):
            (stage / "lean").mkdir()
            (stage / "lean/Language.html").write_text(
                "<html><head></head><body><main><pre>def aeval</pre></main></body></html>"
            )

        for has_commit, has_wrapper in ((True, True), (False, True), (True, False)):
            with self.subTest(has_commit=has_commit, has_wrapper=has_wrapper), TemporaryDirectory() as directory:
                root = Path(directory)
                expected = "unknown"
                if has_commit:
                    subprocess.run(["git", "init", "-q", str(root)], check=True)
                    subprocess.run(
                        ["git", "-C", str(root), "-c", "user.name=Test",
                         "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false",
                         "commit", "-qm", "manuscript", "--allow-empty"],
                        check=True,
                    )
                    expected = subprocess.check_output(
                        ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
                    ).strip()

                warnings = io.StringIO()
                with (
                    patch.object(build_site, "ROOT", root),
                    patch.object(build_site.subprocess, "run", side_effect=run_with_fixture),
                    patch.object(build_site, "update_pages"),
                    patch.object(build_site, "publish", side_effect=publish_korean),
                    patch.object(build_site, "titles"),
                    patch.object(build_site, "finish_chapters"),
                    patch.object(build_site, "write_lean_sources", side_effect=lean_pages),
                    contextlib.redirect_stderr(warnings),
                ):
                    if not has_wrapper:
                        with self.assertRaisesRegex(ValueError, r'Missing chapter content wrapper: .*ko/chapter-01/index.html'):
                            build_site.build()
                        continue
                    build_site.build()

                site = root / "site" / "html-multi"
                self.assertEqual(json.loads((site / "release.json").read_text()),
                                 {"source_commit": expected})
                for page in (site / "index.html", site / "ko/chapter-01/index.html",
                             site / "ko/chapter-01/waiting.html", site / "lean/Language.html",
                             site / "static/workbook.html"):
                    self.assertIn('data-book-id="programming-languages"', page.read_text())
                for page in (site / "index.html", site / "ko/chapter-01/index.html"):
                    self.assertIn(
                        f'<meta name="book-source-commit" content="{expected}"></head>',
                        page.read_text(),
                    )
                self.assertIn(
                    f'<meta charset="utf-8"><meta name="book-source-commit" content="{expected}">'
                    '<title>Waiting</title>',
                    (site / "ko/chapter-01/waiting.html").read_text(),
                )
                english = (site / "index.html").read_text()
                korean = (site / "ko/chapter-01/index.html").read_text()
                lgpl = (site / "lean/Language.html").read_text()
                self.assertIn('<p>Book</p><footer class="license-notice" lang="en">', english)
                self.assertIn("CC BY 4.0 · Code: Apache-2.0", english)
                self.assertIn("By submitting a contribution (a pull request, a correction issue, or a message"
                              " from the site's feedback form), you agree", english)
                self.assertIn('<nav class="prev-next-buttons chapter-pager"></nav><footer class="license-notice" lang="ko">', korean)
                self.assertTrue(korean.endswith("</footer></div></main></body></html>"))
                self.assertIn("코드: Apache-2.0", korean)
                self.assertIn("기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건", korean)
                self.assertIn("Code on this page: LGPL-2.1", lgpl)
                self.assertNotIn("Code: Apache-2.0", lgpl)
                links = {
                    "index.html": ["static/THIRD-PARTY-NOTICES.txt"],
                    "ko/chapter-01/index.html": ["static/THIRD-PARTY-NOTICES.txt"],
                    "lean/Language.html": ["LICENSE.txt", "../static/THIRD-PARTY-NOTICES.txt"],
                }
                for name, relative in links.items():
                    page = (site / name).read_text()
                    if name != "ko/chapter-01/index.html":
                        self.assertTrue(page.endswith("</footer></main></body></html>"))
                    footer = page[page.index('<footer class="license-notice"'):]
                    self.assertEqual(
                        re.findall(r'href="([^"]+)"', footer),
                        relative + [README_LICENSE],
                    )
                self.assertNotIn("license-notice",
                                 (site / "ko/chapter-01/waiting.html").read_text())
                workbook_shell = (site / "static/workbook.html").read_text()
                self.assertIn(f'<meta name="book-source-commit" content="{expected}"></head>', workbook_shell)
                self.assertNotIn("license-notice", workbook_shell)
                if has_commit:
                    self.assertEqual(warnings.getvalue(), "")
                else:
                    self.assertIn("unknown", warnings.getvalue())


class LicenseAnchorTests(unittest.TestCase):
    def test_readme_has_the_linked_heading(self):
        readme = (Path(__file__).resolve().parents[1] / "README.md").read_text()
        anchor = unquote(README_LICENSE.split("#", 1)[1])
        self.assertIn(f"\n## {anchor}\n", readme)

    def test_verify_typescript_and_appendix_intake(self):
        import study

        repo_root = Path(__file__).resolve().parents[1]
        build_site.verify_typescript(repo_root, strict=True)

        intake = ("https://pl-reader-intake.example.workers.dev/submit", "0x4AAAAAAA_test_sitekey")
        for unit in (1, 37, "A1", "A7"):
            for ko in (False, True):
                panel = study.chapter_tools(unit, "Test Title", "a" * 40, "<p>none</p>", ko, intake)
                self.assertIn(f'data-intake-endpoint="{intake[0]}"', panel)
                self.assertIn(f'data-intake-sitekey="{intake[1]}"', panel)
