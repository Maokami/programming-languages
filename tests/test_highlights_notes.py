"""Run against a built site with python tests/test_highlights_notes.py."""
import json
import os
import re
import unittest
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread

SITE = Path(__file__).resolve().parents[1] / "verso/site/html-multi"
KEY = "pl-reader:annotations:v1"
MARK = "mark.pl-user-highlight"
TOOL = ".pl-highlight-toolbar"
DRAWER = ".pl-annotation-drawer"
EDITOR = ".pl-note-editor"


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


@unittest.skipUnless(__name__ == "__main__" or os.getenv("PL_ANNOTATION_BROWSER_TESTS"),
                     "Run explicitly after building the site with Playwright installed")
class HighlightsNotesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from playwright.sync_api import sync_playwright

        assert (SITE / "chapter-01/index.html").is_file(), "Run verso/build_site.py first"
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=SITE))
        cls.addClassCleanup(cls.server.server_close)
        Thread(target=cls.server.serve_forever, daemon=True).start()
        cls.addClassCleanup(cls.server.shutdown)
        cls.url = f"http://127.0.0.1:{cls.server.server_port}"
        cls.playwright = sync_playwright().start()
        cls.addClassCleanup(cls.playwright.stop)
        cls.browser = cls.playwright.chromium.launch()
        cls.addClassCleanup(cls.browser.close)

    def setUp(self):
        self.context = self.browser.new_context(viewport={"width": 1440, "height": 900})
        self.addCleanup(self.context.close)
        self.page = self.context.new_page()
        self.page.set_default_timeout(5000)
        self.page.route(re.compile(r"^https?://(?!127\.0\.0\.1:)"), lambda route: route.abort())
        self.page_errors = []
        self.page.on("pageerror", lambda error: self.page_errors.append(str(error)))

    def tearDown(self):
        self.assertEqual(self.page_errors, [])

    def chapter(self, number=1, ko=False):
        self.page.goto(f"{self.url}/{'ko/' if ko else ''}chapter-{number:02d}/index.html")
        self.page.locator(".pl-annotations-launch").wait_for()

    def prose(self):
        return self.page.locator("section p[data-passage]").filter(has_text=re.compile(r".{45}")).first

    def select(self, block, whole=False):
        block.scroll_into_view_if_needed()
        block.evaluate("""(block, whole) => {
            const range = document.createRange();
            if (whole) range.selectNodeContents(block);
            else {
                const node = [...block.childNodes].find(node => node.nodeType === 3 && node.length > 20);
                range.setStart(node, 4);
                range.setEnd(node, 16);
            }
            getSelection().removeAllRanges();
            getSelection().addRange(range);
        }""", whole)
        self.page.locator(TOOL).wait_for()

    def records(self):
        return self.page.evaluate("(key) => JSON.parse(localStorage.getItem(key)).items", KEY)

    def edit_note(self, text):
        self.page.locator(EDITOR).get_by_role("textbox").fill(text)
        self.page.locator(EDITOR).get_by_role("button", name=re.compile(r"^(Save|저장)$")).click()

    def drawer(self):
        self.page.locator(".pl-annotations-launch").click()
        return self.page.locator(DRAWER)

    def test_all_units_include_reader_tools(self):
        slugs = [f"chapter-{n:02}" for n in range(1, 38)]
        slugs.extend(f"appendix-a{n}" for n in range(1, 8))
        for slug in slugs:
            for prefix in ("", "ko"):
                with self.subTest(slug=slug, edition=prefix or "en"):
                    html = (SITE / prefix / slug / "index.html").read_text(encoding="utf-8")
                    self.assertEqual(html.count('src="static/ui-next.js"'), 1)
                    self.assertIn(f'data-slug="{slug}"', html)
                    self.assertIn("data-passage", html)
        for prefix in ("", "/ko"):
            self.page.goto(f"{self.url}{prefix}/appendix-a7/index.html")
            self.page.locator(".pl-annotations-launch").wait_for()

    def test_highlight_formula_term_recolor_delete_and_contrast(self):
        self.chapter(3)
        block = self.prose()
        self.select(block)
        self.page.locator(TOOL).get_by_role("button", name="Amber").click()
        mark = self.page.locator(MARK).first
        quote = mark.inner_text()
        self.page.reload()
        self.assertEqual(mark.inner_text(), quote)
        mark.click()
        self.page.locator(TOOL).get_by_role("button", name="Mint").click()
        self.assertEqual(mark.get_attribute("data-hl-color"), "mint")
        mark.click()
        self.page.locator(TOOL).get_by_role("button", name="Delete").click()
        self.assertEqual(self.page.locator(MARK).count(), 0)

        for selector, color in ((".katex", "Sky"), ("dfn.term-ref", "Rose")):
            address = self.page.locator("p[data-passage]").filter(
                has=self.page.locator(selector)).first
            address.wait_for()
            before = address.locator(selector).first.evaluate("(el) => { el.dataset.intact = 'yes'; return el.innerHTML; }")
            self.select(address, whole=True)
            self.page.locator(TOOL).get_by_role("button", name=color).click()
            inline = address.locator(selector).first
            self.assertEqual(inline.get_attribute("data-intact"), "yes")
            if selector == ".katex":
                self.assertEqual(inline.inner_html(), before)
            else:
                inline.click()
                self.page.locator(".term-popover").wait_for()
                self.page.keyboard.press("Escape")
        self.page.reload()
        self.assertGreater(self.page.locator(f'{MARK}[data-hl-color="sky"] .katex').count(), 0)
        self.assertGreater(self.page.locator(f'dfn.term-ref {MARK}[data-hl-color="rose"]').count(), 0)
        block = self.prose()
        self.select(block)
        for dark in (False, True):
            ratios = self.page.locator(f"{TOOL} [data-hl-color]").evaluate_all(r"""(buttons, dark) => {
              document.documentElement.toggleAttribute('data-textbook-dark', dark);
              const luminance = rgb => rgb.match(/\d+/g).map(Number)
                .map(x => x / 255)
                .map(x => x <= .04045 ? x / 12.92 : ((x + .055) / 1.055) ** 2.4)
                .reduce((sum, x, i) => sum + x * [.2126, .7152, .0722][i], 0);
              return buttons.map(el => {
                const css = getComputedStyle(el);
                const values = [luminance(css.color), luminance(css.backgroundColor)].sort((a,b) => b-a);
                return (values[0] + .05) / (values[1] + .05);
              });
            }""", dark)
            self.assertEqual(len(ratios), 4)
            self.assertGreaterEqual(min(ratios), 4.5)
        self.page.emulate_media(forced_colors="active")
        self.assertEqual(self.page.locator(MARK).first.evaluate(
            "(mark) => getComputedStyle(mark).outlineStyle"), "solid")
        self.page.emulate_media(media="print", forced_colors="none")
        self.assertFalse(self.page.locator(TOOL).is_visible())
        self.assertGreater(self.page.locator(f"{MARK}:visible").count(), 0)

    def test_paragraph_note_rail_mobile_and_storage_event(self):
        self.chapter(1, ko=True)
        self.assertIn("하이라이트·메모", self.page.locator(".pl-annotations-launch").inner_text())
        block = self.prose()
        block.scroll_into_view_if_needed()
        width = block.bounding_box()["width"]
        block.hover()
        self.page.locator(".passage-note").click()
        self.edit_note("타입 규칙 복습")
        self.page.locator(".context-lane .pl-note-card").get_by_text("타입 규칙 복습").wait_for()
        self.assertEqual(block.bounding_box()["width"], width)

        secondary = self.context.new_page()
        secondary.goto(self.page.url)
        secondary.locator(".pl-annotations-launch").get_by_text("(1)", exact=False).wait_for()
        self.page.set_viewport_size({"width": 390, "height": 844})
        badge = self.page.locator(".pl-note-badge")
        badge.click()
        self.page.locator(EDITOR).wait_for()
        self.assertEqual(self.page.evaluate("document.documentElement.scrollWidth"), 390)
        self.assertFalse(self.page.locator(".context-lane").is_visible())
        self.edit_note("수정한 메모")
        secondary.reload()
        secondary.locator(".pl-annotations-launch").click()
        secondary.locator(DRAWER).get_by_text("수정한 메모").wait_for()
        self.page.locator(".pl-note-badge").click()
        self.page.locator(EDITOR).get_by_role("button", name="삭제").click()
        secondary.locator(DRAWER).get_by_text("수정한 메모").wait_for(state="detached")

    def test_offsets_alias_and_changed_source(self):
        self.chapter()
        block = self.prose()
        self.select(block)
        self.page.locator(TOOL).get_by_role("button", name="Note").click()
        self.edit_note("Keep this even if the source changes")
        row, = self.records()

        def revise(route):
            response = route.fetch()
            source = response.text()
            start = source.index(">", source.index(f'id="{row["passageId"]}"')) + 1
            end = source.index("</p>", start)
            alias = f'<span id="{row["passageId"]}" data-current-passage="revised"></span>'
            content = ("Editorial introduction. " + source[start:end]
                       if mode != "changed" else "The old paragraph is gone.")
            source = (source[:start].replace(f'id="{row["passageId"]}"', 'id="revised"')
                      + (alias if mode != "no-alias" else "") + content + source[end:])
            route.fulfill(response=response, body=source)

        mode = "moved"
        self.page.route("**/chapter-01/index.html", revise)
        self.page.reload()
        self.assertEqual(self.page.locator(f"#revised {MARK}").inner_text(), row["exactQuote"])
        mode = "no-alias"
        self.page.reload()
        self.assertEqual(self.page.locator(f"#revised {MARK}").inner_text(), row["exactQuote"])
        mode = "changed"
        self.page.reload()
        drawer = self.drawer()
        self.assertEqual(drawer.locator(".pl-source-changed").inner_text(), "Source changed")
        drawer.get_by_text(row["exactQuote"], exact=True).click()
        self.assertTrue(self.page.url.endswith("#revised"))

    def test_drawer_palette_cross_chapter_and_backup(self):
        self.chapter()
        self.select(self.prose())
        self.page.locator(TOOL).get_by_role("button", name="Note").click()
        self.edit_note("A cross chapter study note")
        note, = self.records()
        self.chapter(2)
        self.select(self.prose())
        self.page.locator(TOOL).get_by_role("button", name="Sky").click()
        drawer = self.drawer()
        self.assertEqual(drawer.locator("li").count(), 1)
        drawer.get_by_role("button", name="Whole book").click()
        self.assertEqual(drawer.locator("li").count(), 2)
        drawer.get_by_role("combobox", name="Filter by color").select_option("amber")
        drawer.get_by_role("combobox", name="Filter by note").select_option("yes")
        drawer.get_by_role("searchbox").fill("study")
        self.assertEqual(drawer.locator("li").count(), 1)
        with self.page.expect_download() as event:
            drawer.get_by_role("button", name="Export Markdown").click()
        markdown = Path(event.value.path()).read_text()
        self.assertIn(note["note"], markdown)
        self.assertIn(f'chapter-01/index.html#{note["passageId"]}', markdown)
        self.assertLess(markdown.index("## chapter-01"), markdown.index("## chapter-02"))
        with self.page.expect_download() as event:
            drawer.get_by_role("button", name="Export JSON").click()
        backup = json.loads(Path(event.value.path()).read_text())
        backup["items"][0].update(note="Updated cross chapter study note", updatedAt="2099-01-01T00:00:00Z")
        drawer.locator('input[type="file"]').set_input_files({
            "name": "backup.json", "mimeType": "application/json",
            "buffer": json.dumps(backup).encode(),
        })
        drawer.get_by_text("Backup imported.").wait_for()
        self.assertEqual(len(self.records()), 2)
        drawer.get_by_role("button", name="Close").click()

        self.page.keyboard.press("Control+k")
        palette = self.page.locator(".command-palette")
        palette.get_by_role("option", name="Open my highlights & notes").click()
        drawer.get_by_role("button", name="Close").click()
        self.page.keyboard.press("Control+k")
        palette.get_by_role("combobox").fill("updated cross chapter")
        palette.get_by_role("option", name=re.compile("Updated cross chapter")).click()
        self.page.wait_for_url(f"**/chapter-01/index.html#{note['passageId']}")
        self.page.locator(f"{MARK}.pl-annotation-flash").wait_for()


if __name__ == "__main__":
    unittest.main()
