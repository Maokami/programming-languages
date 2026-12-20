"""Regression tests for cross-reference section numbers and legacy session wording."""

from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import check_section_refs as checker


class SectionRefsTests(unittest.TestCase):
    def test_source_detects_off_by_one_and_subanchors(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            book = root / "verso" / "PLBook"
            ko = book / "Translations"
            ko.mkdir(parents=True)

            (book / "Ch17.lean").write_text(
                '#doc (Manual) "Sample" =>\n'
                "# Motivation\n%%%\ntag := \"ch17-mot\"\n%%%\n\n"
                "# First\n%%%\ntag := \"ch17-s1\"\n%%%\n\n"
                "# Second\n%%%\ntag := \"ch17-s2\"\n%%%\n\n"
                "## Inversion\n%%%\ntag := \"ch17-s2-inv\"\n%%%\n\n"
                "# Exercises\n%%%\ntag := \"ch17-ex\"\nnumber := false\n%%%\n\n"
                "Good: [§17.3](chapter-17/index.html#ch17-s2) and [§17.3](chapter-17/index.html#ch17-s2-inv).\n"
                "Bad1: [§17.2](chapter-17/index.html#ch17-s2).\n"
                "Bad2: [Section 17.2](chapter-17/index.html#ch17-s2-inv).\n"
                "Bad3: [§17.4](chapter-17/index.html#ch17-ex).\n",
                encoding="utf-8",
            )
            (ko / "Ch17.lean").write_text(
                "좋음: [17장 §17.3](chapter-17/index.html#ch17-s2) 및 [17.3절](chapter-17/index.html#ch17-s2-inv).\n"
                "나쁨: [17.2절](chapter-17/index.html#ch17-s2).\n",
                encoding="utf-8",
            )
            (book / "AppA1.lean").write_text(
                "# A.1.2 Two functions\n%%%\ntag := \"app-a1-s2\"\nnumber := false\n%%%\n\n"
                "Good: [§A.1.2](appendix-a1/index.html#app-a1-s2).\n"
                "Bad4: [§A.1.1](appendix-a1/index.html#app-a1-s2).\n",
                encoding="utf-8",
            )

            errors = checker.check_source_refs(root)
            self.assertEqual(len(errors), 5, errors)
            self.assertTrue(any("cites §17.2, but #ch17-s2 renders as §17.3" in e for e in errors))
            self.assertTrue(any("cites §17.2, but #ch17-s2-inv renders as §17.3" in e for e in errors))
            self.assertTrue(any("#ch17-ex is in an unnumbered section" in e for e in errors))
            self.assertTrue(any("Translations/Ch17.lean" in e and "§17.2" in e for e in errors))
            self.assertTrue(any("cites §A.1.1, but #app-a1-s2 renders as §A.1.2" in e for e in errors))

    def test_legacy_session_prose_detection(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            book = root / "verso" / "PLBook"
            book.mkdir(parents=True)

            (book / "Ch28.lean").write_text(
                "Valid PL term: session channels and a self-study session.\n",
                encoding="utf-8",
            )
            (book / "AppA1.lean").write_text(
                "Bad1: see Session 3 for details.\n"
                "Bad2: In this session we prove the theorem.\n",
                encoding="utf-8",
            )

            errors = checker.check_legacy_session_prose(root)
            self.assertEqual(len(errors), 2, errors)
            self.assertTrue(all("AppA1.lean" in e for e in errors))

    def test_html_refs_checks_en_and_ko_rendered_numbers(self):
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            (site / "chapter-17").mkdir()
            (site / "ko" / "chapter-17").mkdir(parents=True)
            (site / "glossary").mkdir()

            (site / "chapter-17" / "index.html").write_text(
                '<!doctype html><html><head><base href="../"></head><body><main>'
                '<section><h2 id="ch17-s2">17.3 Typing<span class="permalink-widget"><a href="#ch17-s2">¶</a></span></h2>'
                '<p id="ch17-s2-p-1">See <a href="chapter-17/index.html#ch17-s2">§17.3</a>.</p>'
                "</section></main></body></html>",
                encoding="utf-8",
            )
            (site / "ko" / "chapter-17" / "index.html").write_text(
                '<!doctype html><html lang="ko"><head><base href="../../"></head><body><main>'
                '<section><h2 id="ch17-s2">17.3 타입<span class="permalink-widget"><a href="#ch17-s2">¶</a></span></h2>'
                '<p id="ch17-s2-p-1">참조: <a href="ko/chapter-17/index.html#ch17-s2-p-1">17.3절</a>, '
                '오류: <a href="ko/chapter-17/index.html#ch17-s2">17.2절</a>.</p>'
                "</section></main></body></html>",
                encoding="utf-8",
            )
            (site / "glossary" / "index.html").write_text(
                '<!doctype html><html><head><base href="../"></head><body><main>'
                '<p><a href="chapter-17/index.html#ch17-s2">§17.2</a></p>'
                "</main></body></html>",
                encoding="utf-8",
            )

            errors = checker.check_html_refs(site)
            self.assertEqual(len(errors), 2, errors)
            self.assertTrue(any("ko/chapter-17/index.html" in e and "17.2절" in e for e in errors))
            self.assertTrue(any("glossary/index.html" in e and "§17.2" in e for e in errors))

    def test_repository_manuscript_has_no_section_ref_or_session_drift(self):
        self.assertEqual(checker.check_source_refs(REPO_ROOT), [])
        self.assertEqual(checker.check_legacy_session_prose(REPO_ROOT), [])


if __name__ == "__main__":
    unittest.main()
