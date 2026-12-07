import contextlib
import io
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import build_site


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
                    "<html><head></head><body><main><p>Book</p></main></body></html>"
                )

        def publish_korean(stage, _work):
            chapter = stage / "ko" / "chapter-01"
            chapter.mkdir(parents=True)
            (chapter / "index.html").write_text(
                "<html><head></head><body><main><p>장</p></main></body></html>"
            )
            (chapter / "waiting.html").write_text(
                '<!doctype html><html lang="ko"><meta charset="utf-8"><title>Waiting</title>'
                '<h1>Waiting</h1></html>'
            )

        for has_commit in (True, False):
            with self.subTest(has_commit=has_commit), TemporaryDirectory() as directory:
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
                    patch.object(build_site, "write_lean_sources"),
                    contextlib.redirect_stderr(warnings),
                ):
                    build_site.build()

                site = root / "site" / "html-multi"
                self.assertEqual(json.loads((site / "release.json").read_text()),
                                 {"source_commit": expected})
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
                self.assertIn('<p>Book</p><footer class="license-notice" lang="en">', english)
                self.assertIn("CC BY 4.0 · Code: Apache-2.0", english)
                self.assertIn('<p>장</p><footer class="license-notice" lang="ko">', korean)
                self.assertIn("코드: Apache-2.0", korean)
                for page in (english, korean):
                    self.assertTrue(page.endswith("</footer></main></body></html>"))
                    self.assertIn(build_site.LICENSE_URL, page)
                self.assertNotIn("license-notice",
                                 (site / "ko/chapter-01/waiting.html").read_text())
                if has_commit:
                    self.assertEqual(warnings.getvalue(), "")
                else:
                    self.assertIn("unknown", warnings.getvalue())
