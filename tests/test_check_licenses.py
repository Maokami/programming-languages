import shutil
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))
import check_licenses


class StaticTreeTests(unittest.TestCase):
    """The repository's verso/static, published as static/, without a Lean build."""

    def setUp(self):
        self.directory = TemporaryDirectory()
        self.site = Path(self.directory.name)
        shutil.copytree(ROOT / "verso" / "static", self.site / "static")

    def tearDown(self):
        self.directory.cleanup()

    def notices(self):
        return self.site / check_licenses.NOTICES

    def test_every_static_file_has_a_rule_and_its_notice(self):
        self.assertEqual(check_licenses.check(self.site), [])

    def test_a_new_vendored_file_needs_a_rule(self):
        (self.site / "static/slides/lib/new-library.min.js").write_text("/* MIT */")
        self.assertEqual(check_licenses.check(self.site),
                         ["static/slides/lib/new-library.min.js: no license rule"])

    def test_a_missing_copyright_line_fails(self):
        text = self.notices().read_text().replace("Copyright (c) 2006, Ivan Sagalaev.", "")
        self.notices().write_text(text)
        self.assertIn("notices [highlightjs]: missing 'Copyright (c) 2006, Ivan Sagalaev.'",
                      check_licenses.check(self.site))

    def test_font_records_must_match_the_notice(self):
        text = self.notices().read_text().replace("Design Science, Inc.", "Someone Else")
        self.notices().write_text(text)
        errors = check_licenses.check(self.site)
        self.assertTrue(any(e.startswith("KaTeX_Main-Regular.ttf: font copyright") for e in errors))

    def test_companion_license_files_must_ship(self):
        (self.site / "static/slides/lib/reveal.js/dist/theme/fonts/source-sans-pro/LICENSE").unlink()
        self.assertIn(
            "source-sans: missing static/slides/lib/reveal.js/dist/theme/fonts/source-sans-pro/LICENSE",
            check_licenses.check(self.site))

    def test_workbook_starters_and_descriptors_have_license_rules(self):
        (self.site / "workbooks").mkdir()
        (self.site / "workbooks/session-01.lean").write_text("-- starter\n")
        (self.site / "workbooks/session-01-en.json").write_text("{}\n")
        self.assertIn("leroy-imp: missing lean/LICENSE.txt", check_licenses.check(self.site))
        (self.site / "lean").mkdir()
        (self.site / "lean/LICENSE.txt").write_text("LGPL-2.1\n")
        self.assertEqual(check_licenses.check(self.site), [])

    def test_book_workbook_starters_use_the_repository_license(self):
        (self.site / "workbooks").mkdir()
        (self.site / "workbooks/chapter-07.lean").write_text("import PLBook.IMP.Denotation\n")
        self.assertEqual(check_licenses.check(self.site), [])


class FooterTests(unittest.TestCase):
    def check_page(self, name, footer, base=""):
        with TemporaryDirectory() as directory:
            site = Path(directory)
            shutil.copytree(ROOT / "verso" / "static", site / "static")
            page = site / name
            page.parent.mkdir(parents=True, exist_ok=True)
            head = f'<base href="{base}">' if base else ""
            page.write_text(f"<html><head>{head}</head><body><main>x{footer}</main></body></html>")
            return check_licenses.check(site)

    def footer(self, notices, readme=check_licenses.LICENSE_URL):
        return (f'<footer class="license-notice"><p><a href="{notices}">n</a>'
                f' <a href="{readme}">d</a></p></footer>')

    def test_links_resolve_against_the_base(self):
        good = self.footer("static/THIRD-PARTY-NOTICES.txt")
        self.assertEqual(self.check_page("chapter-01/index.html", good, base="./../"), [])
        self.assertEqual(
            self.check_page("chapter-01/index.html", good),
            ["chapter-01/index.html: footer link does not resolve: static/THIRD-PARTY-NOTICES.txt"])

    def test_wrong_readme_link_fails(self):
        bad = self.footer("static/THIRD-PARTY-NOTICES.txt", "https://example.invalid/wrong")
        self.assertEqual(self.check_page("index.html", bad),
                         ["index.html: footer does not link the README license section"])

    def test_missing_footer_fails(self):
        self.assertEqual(self.check_page("index.html", ""),
                         ["index.html: expected one license footer, found 0"])


if __name__ == "__main__":
    unittest.main()
