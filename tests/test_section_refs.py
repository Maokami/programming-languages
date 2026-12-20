"""Regression tests for cross-reference section numbers and legacy session wording."""

import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = REPO_ROOT / "scripts" / "check_section_refs.py"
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

    def _run_cli(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(SCRIPT_PATH), *args],
            capture_output=True,
            text=True,
            check=False,
        )

    def _call_main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = checker.main(list(args))
        return code, out.getvalue(), err.getvalue()

    def _write_clean_source_fixture(self, root: Path) -> Path:
        book = root / "verso" / "PLBook"
        ko = book / "Translations"
        ko.mkdir(parents=True)
        (book / "Ch17.lean").write_text(
            '#doc (Manual) "Sample" =>\n'
            "# Motivation\n%%%\ntag := \"ch17-mot\"\n%%%\n\n"
            "# First\n%%%\ntag := \"ch17-s1\"\n%%%\n\n"
            "# Second\n%%%\ntag := \"ch17-s2\"\n%%%\n\n"
            "Valid link: [§17.3](chapter-17/index.html#ch17-s2).\n"
            "Valid unlinked: See §17.3 and §§17.1–17.3.\n"
            "Valid external literature: TAPL §8.3, Pierce §12.1, Winskel §2.3, TAPL §17.99.\n"
            "Valid external link: [§17.2](https://example.org/chapter-17/index.html#ch17-s2).\n"
            "Valid session type term: This session channel can be used exactly once.\n"
            "Valid metadata: Session: 17 and session-17.lean.\n",
            encoding="utf-8",
        )
        (ko / "Ch17.lean").write_text(
            "유효한 링크: [17.3절](chapter-17/index.html#ch17-s2).\n"
            "유효한 비링크: 17.3절을 보라. TAPL §8.3도 참고하라.\n",
            encoding="utf-8",
        )
        (book / "AppA1.lean").write_text(
            "# A.1.2 Two functions\n%%%\ntag := \"app-a1-s2\"\nnumber := false\n%%%\n\n"
            "Valid appendix unlinked: See §A.1.2.\n",
            encoding="utf-8",
        )
        return book

    def _write_clean_html_fixture(self, site: Path) -> None:
        (site / "chapter-17").mkdir(parents=True)
        (site / "ko" / "chapter-17").mkdir(parents=True)
        (site / "appendix-a1").mkdir(parents=True)
        (site / "chapter-17" / "index.html").write_text(
            '<!doctype html><html><head><base href="../"></head><body><main>'
            '<section><h2 id="ch17-mot">17.1 Motivation</h2></section>'
            '<section><h2 id="ch17-s1">17.2 Values</h2></section>'
            '<section><h2 id="ch17-s2">17.3 Typing<span class="permalink-widget"><a href="#ch17-s2">¶</a></span></h2>'
            '<p>See <a href="chapter-17/index.html#ch17-s2">§17.3</a>, §17.3, TAPL §8.3, '
            '<em>Concrete Semantics</em>, §17.99, and '
            '<a href="https://example.org/chapter-17/index.html#ch17-s2">§17.2</a>.</p>'
            '<script>const ignored = "§17.99";</script>'
            '<style>/* §17.99 */</style>'
            "</section>"
            '<section><h2 id="ch17-ex">Exercises</h2><p>Practice.</p></section>'
            "</main></body></html>",
            encoding="utf-8",
        )
        (site / "ko" / "chapter-17" / "index.html").write_text(
            '<!doctype html><html lang="ko"><head><base href="../../"></head><body><main>'
            '<section><h2 id="ch17-mot">17.1 동기</h2></section>'
            '<section><h2 id="ch17-s1">17.2 값</h2></section>'
            '<section><h2 id="ch17-s2">17.3 타입</h2>'
            '<p>참조: <a href="ko/chapter-17/index.html#ch17-s2">17.3절</a>, 17.3절, TAPL §8.3.</p>'
            "</section></main></body></html>",
            encoding="utf-8",
        )
        (site / "appendix-a1" / "index.html").write_text(
            '<!doctype html><html><head><base href="../"></head><body><main>'
            '<section><h2 id="app-a1-s2">A.1.2 Two functions</h2>'
            "<p>See §A.1.2.</p>"
            "</section></main></body></html>",
            encoding="utf-8",
        )

    def test_unlinked_same_chapter_refs_and_external_literature_exclusions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            site = Path(tmp) / "site"
            book = self._write_clean_source_fixture(root)
            self._write_clean_html_fixture(site)

            # Verify helper API compatibility
            self.assertEqual(checker.parse_source_sections(root)[("chapter-17", "ch17-s2")], "17.3")
            self.assertIsNone(checker._slug_to_prefix("glossary"))

            # Clean fixture passes via CLI and main()
            res = self._run_cli("--root", str(root), "--html-root", str(site))
            self.assertEqual(res.returncode, 0, res.stderr)
            code, stdout, stderr = self._call_main("--root", str(root), "--html-root", str(site))
            self.assertEqual(code, 0, stderr)
            self.assertIn("passed", stdout)

            # Broken unlinked EN, KO & appendix refs in source fail; external refs remain allowed
            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write(
                    "Broken EN unlinked: See §17.99.\n"
                    "Broken range end: See §§17.2–17.98.\n"
                    "Allowed external same-chapter: Pierce §17.97 and Winskel (§17.96).\n"
                    "Allowed linked external source: [Concrete Semantics](https://example.org/), §17.95.\n"
                )
            with (book / "Translations" / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write("잘못된 비링크: 17.99절을 보라.\n")
            with (book / "AppA1.lean").open("a", encoding="utf-8") as fh:
                fh.write("Broken appendix unlinked: See §A.1.9.\n")

            src_errors = checker.check_source_refs(root)
            self.assertEqual(len(src_errors), 4, src_errors)
            self.assertTrue(any("17.99" in e and "Ch17.lean" in e and "Translations" not in e for e in src_errors))
            self.assertTrue(any("17.98" in e and "Ch17.lean" in e for e in src_errors))
            self.assertTrue(any("17.99" in e and "Translations/Ch17.lean" in e for e in src_errors))
            self.assertTrue(any("A.1.9" in e and "AppA1.lean" in e for e in src_errors))
            self.assertFalse(any("17.97" in e or "17.96" in e or "17.95" in e or "8.3" in e for e in src_errors))

            # CLI fails on broken source unlinked refs
            res_bad_src = self._run_cli("--root", str(root))
            self.assertEqual(res_bad_src.returncode, 1)
            self.assertIn("17.99", res_bad_src.stderr)

            # Broken unlinked EN, KO, appendix refs & unnumbered HTML anchor fail via CLI (--skip-source)
            en_html = site / "chapter-17" / "index.html"
            en_html.write_text(
                en_html.read_text(encoding="utf-8").replace(
                    "<p>Practice.</p>",
                    '<p>See §17.99 and §&nbsp;17.98 and TAPL §8.3 and Pierce §17.97 and '
                    '<a href="chapter-17/index.html#ch17-ex">§17.4</a>.</p>',
                ),
                encoding="utf-8",
            )
            ko_html = site / "ko" / "chapter-17" / "index.html"
            ko_html.write_text(
                ko_html.read_text(encoding="utf-8").replace(
                    "</section></main>",
                    "<p>17.99절을 보라.</p></section></main>",
                ),
                encoding="utf-8",
            )
            app_html = site / "appendix-a1" / "index.html"
            app_html.write_text(
                app_html.read_text(encoding="utf-8").replace(
                    "</section></main>",
                    "<p>See §A.1.9.</p></section></main>",
                ),
                encoding="utf-8",
            )
            html_errors = checker.check_html_refs(site)
            self.assertEqual(len(html_errors), 5, html_errors)
            self.assertTrue(any("chapter-17/index.html" in e and "17.99" in e for e in html_errors))
            self.assertTrue(any("chapter-17/index.html" in e and "17.98" in e for e in html_errors))
            self.assertTrue(any("#ch17-ex" in e and "unnumbered" in e for e in html_errors))
            self.assertTrue(any("ko/chapter-17/index.html" in e and "17.99" in e for e in html_errors))
            self.assertTrue(any("appendix-a1/index.html" in e and "A.1.9" in e for e in html_errors))
            self.assertFalse(any("17.97" in e or "8.3" in e for e in html_errors))

            res_bad_html = self._run_cli("--skip-source", "--html-root", str(site))
            self.assertEqual(res_bad_html.returncode, 1)
            self.assertIn("17.99", res_bad_html.stderr)

    def test_spaced_and_nbsp_section_citations_detected(self):
        self.assertEqual(checker.cited_sections("§17.2"), ["17.2"])
        self.assertEqual(checker.cited_sections("§ 17.2"), ["17.2"])
        self.assertEqual(checker.cited_sections("§\u00a017.2"), ["17.2"])
        self.assertEqual(checker.cited_sections("§&nbsp;17.2"), ["17.2"])
        self.assertEqual(checker.cited_sections("§§17.2–17.5"), [])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            site = Path(tmp) / "site"
            book = self._write_clean_source_fixture(root)
            self._write_clean_html_fixture(site)

            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write(
                    "Spaced bad: [§ 17.2](chapter-17/index.html#ch17-s2).\n"
                    "NBSP entity bad: [§&nbsp;17.2](chapter-17/index.html#ch17-s2).\n"
                )
            en_html = site / "chapter-17" / "index.html"
            en_html.write_text(
                en_html.read_text(encoding="utf-8").replace(
                    "</section></main>",
                    '<p><a href="chapter-17/index.html#ch17-s2">§&nbsp;17.2</a> '
                    '<a href="chapter-17/index.html#ch17-s2">§ 17.2</a></p></section></main>',
                ),
                encoding="utf-8",
            )

            src_errors = checker.check_source_refs(root)
            self.assertEqual(len(src_errors), 2, src_errors)
            html_errors = checker.check_html_refs(site)
            self.assertEqual(len(html_errors), 2, html_errors)

            res = self._run_cli("--root", str(root), "--html-root", str(site))
            self.assertEqual(res.returncode, 1)

    def test_external_urls_skipped_in_source_and_html(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            book = self._write_clean_source_fixture(root)
            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write(
                    "External http: [§17.2](http://example.org/chapter-17/index.html#ch17-s2).\n"
                    "External proto-rel: [§17.2](//example.org/chapter-17/index.html#ch17-s2).\n"
                )
            self.assertEqual(checker.check_source_refs(root), [])

            # Relative internal link to the same path MUST fail
            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write("Internal bad: [§17.2](chapter-17/index.html#ch17-s2).\n")
            errors = checker.check_source_refs(root)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("renders as §17.3", errors[0])

    def test_session_type_terms_allowed_while_legacy_session_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            book = self._write_clean_source_fixture(root)
            (book / "Ch28.lean").write_text(
                "This session channel can be used exactly once.\n"
                "This session type enforces duality.\n"
                "This session-typed endpoint terminates.\n"
                "Session: 17 and session-17.lean are valid.\n",
                encoding="utf-8",
            )
            self.assertEqual(checker.check_legacy_session_prose(root), [])

            with (book / "Ch28.lean").open("a", encoding="utf-8") as fh:
                fh.write("In this session we prove type preservation.\n")
            errors = checker.check_legacy_session_prose(root)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("this session", errors[0].lower())

            res = self._run_cli("--root", str(root))
            self.assertEqual(res.returncode, 1)

    def test_cli_fails_on_missing_or_empty_html_root_and_wires_html_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            self._write_clean_source_fixture(root)

            # Non-existent --html-root fails with exit code 1
            missing = Path(tmp) / "does-not-exist"
            res_missing = self._run_cli("--skip-source", "--html-root", str(missing))
            self.assertEqual(res_missing.returncode, 1)
            self.assertIn("does not exist", res_missing.stderr)
            code, _, err = self._call_main("--skip-source", "--html-root", str(missing))
            self.assertEqual(code, 1)
            self.assertIn("does not exist", err)

            # Existing directory with 0 valid HTML pages (only slides / no <main>) fails
            empty_site = Path(tmp) / "empty-site"
            (empty_site / "slides" / "ch17").mkdir(parents=True)
            (empty_site / "slides" / "ch17" / "index.html").write_text(
                "<html><body><main><p>slide</p></main></body></html>",
                encoding="utf-8",
            )
            (empty_site / "index.html").write_text(
                "<html><body><div>no main tag</div></body></html>",
                encoding="utf-8",
            )
            res_empty = self._run_cli("--skip-source", "--html-root", str(empty_site))
            self.assertEqual(res_empty.returncode, 1)
            self.assertIn("No rendered HTML pages", res_empty.stderr)
            code, _, err = self._call_main("--skip-source", "--html-root", str(empty_site))
            self.assertEqual(code, 1)
            self.assertIn("No rendered HTML pages", err)

            # Clean source + broken HTML MUST fail via CLI (guards main() HTML check wiring)
            bad_site = Path(tmp) / "bad-site"
            self._write_clean_html_fixture(bad_site)
            en_html = bad_site / "chapter-17" / "index.html"
            en_html.write_text(
                en_html.read_text(encoding="utf-8").replace(
                    '<a href="chapter-17/index.html#ch17-s2">§17.3</a>',
                    '<a href="chapter-17/index.html#ch17-s2">§17.2</a>',
                ),
                encoding="utf-8",
            )
            res_wired = self._run_cli("--root", str(root), "--html-root", str(bad_site))
            self.assertEqual(res_wired.returncode, 1)
            self.assertIn("renders as §17.3", res_wired.stderr)
            code, _, err = self._call_main("--root", str(root), "--html-root", str(bad_site))
            self.assertEqual(code, 1)
            self.assertIn("renders as §17.3", err)

    def test_lowercase_chapter_does_not_bypass_internal_unlinked_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            book = self._write_clean_source_fixture(root)

            # Explicit external source + chapter qualifier is allowed
            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write(
                    "External with chapter: Winskel, chapter 17, §17.99.\n"
                    "External full cite: John C. Reynolds, "
                    "[_Theories of Programming Languages_](https://example.org/) "
                    "(Cambridge University Press, 1998), chapter 17, §17.98.\n"
                )
            res_ok = self._run_cli("--root", str(root))
            self.assertEqual(res_ok.returncode, 0, res_ok.stderr)

            # Lowercase "chapter 17," without an external source MUST fail
            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write("In this chapter 17, §17.99 explains the result.\n")
            res_bad = self._run_cli("--root", str(root))
            self.assertEqual(res_bad.returncode, 1)
            self.assertIn("17.99", res_bad.stderr)

    def test_external_citation_with_year_and_chapter_allowed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            book = self._write_clean_source_fixture(root)
            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write(
                    "See Winskel (1993), §17.99.\n"
                    "See Winskel (1993, ch. 5), §17.98.\n"
                    "See Winskel (1993), chapter 17, §17.97.\n"
                    "See Nipkow and Klein, [_Concrete Semantics with Isabelle/HOL_]"
                    "(https://concrete-semantics.org/), chapter 17, §17.96.\n"
                )
            res_ok = self._run_cli("--root", str(root))
            self.assertEqual(res_ok.returncode, 0, res_ok.stderr)

            # Sentence boundary after external year citation MUST NOT hide broken internal ref
            with (book / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write("See Winskel (1993). Then §17.95 proves the lemma.\n")
            res_bad = self._run_cli("--root", str(root))
            self.assertEqual(res_bad.returncode, 1)
            self.assertIn("17.95", res_bad.stderr)

    def test_korean_legacy_session_detected_in_translations(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            book = self._write_clean_source_fixture(root)
            (book / "Translations" / "Ch28.lean").write_text(
                "* 반드시 닫아야 하는 핸들, 세션 채널과 세션 타입\n",
                encoding="utf-8",
            )
            res_ok = self._run_cli("--root", str(root))
            self.assertEqual(res_ok.returncode, 0, res_ok.stderr)

            with (book / "Translations" / "Ch17.lean").open("a", encoding="utf-8") as fh:
                fh.write("세션 7을 보라.\n")
            errors = checker.check_legacy_session_prose(root)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("Translations/Ch17.lean", errors[0])
            self.assertIn("세션 7", errors[0])

            res_bad = self._run_cli("--root", str(root))
            self.assertEqual(res_bad.returncode, 1)
            self.assertIn("Translations/Ch17.lean", res_bad.stderr)
            self.assertIn("세션 7", res_bad.stderr)

    def test_html_root_without_chapter_or_appendix_pages_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            home_only = Path(tmp) / "home-only"
            (home_only / "glossary").mkdir(parents=True)
            (home_only / "index.html").write_text(
                "<!doctype html><html><body><main><p>Home</p></main></body></html>",
                encoding="utf-8",
            )
            (home_only / "glossary" / "index.html").write_text(
                "<!doctype html><html><body><main><p>Glossary</p></main></body></html>",
                encoding="utf-8",
            )
            res_fail = self._run_cli("--skip-source", "--html-root", str(home_only))
            self.assertEqual(res_fail.returncode, 1)
            self.assertIn("No rendered chapter or appendix", res_fail.stderr)
            code, _, err = self._call_main("--skip-source", "--html-root", str(home_only))
            self.assertEqual(code, 1)
            self.assertIn("No rendered chapter or appendix", err)

            # Adding an actual chapter page makes the tree pass
            (home_only / "chapter-17").mkdir()
            (home_only / "chapter-17" / "index.html").write_text(
                '<!doctype html><html><head><base href="../"></head><body><main>'
                '<section><h2 id="ch17-mot">17.1 Motivation</h2><p>See §17.1.</p></section>'
                "</main></body></html>",
                encoding="utf-8",
            )
            res_ok = self._run_cli("--skip-source", "--html-root", str(home_only))
            self.assertEqual(res_ok.returncode, 0, res_ok.stderr)


if __name__ == "__main__":
    unittest.main()
