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
        controls = self.page.locator(f"{TOOL} [data-hl-color], .study-selection a:first-child")
        for dark in (False, True):
            ratios = controls.evaluate_all(r"""(buttons, dark) => {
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
            self.assertEqual(len(ratios), 5)
            self.assertGreaterEqual(min(ratios), 4.5)
        self.page.emulate_media(forced_colors="active")
        self.assertEqual(self.page.locator(MARK).first.evaluate(
            "(mark) => getComputedStyle(mark).outlineStyle"), "solid")
        self.page.emulate_media(media="print", forced_colors="none")
        self.assertFalse(self.page.locator(TOOL).is_visible())
        self.assertGreater(self.page.locator(f"{MARK}:visible").count(), 0)

    def test_wide_prose_and_math_actions(self):
        self.chapter(1, ko=True)
        block = self.page.locator("p[data-passage]").filter(has_text="리터럴에는 리터럴 공리").first
        action = self.page.locator(".passage-actions")
        lane = self.page.locator(".context-lane")
        for width, low, high in [(1920, 840, 900), (1440, 760, 820), (390, 359, 361)]:
            with self.subTest(width=width):
                self.page.set_viewport_size({"width": width, "height": 900})
                block.evaluate("p => p.scrollIntoView({block: 'center'})")
                before = block.bounding_box()
                block.hover()
                action.wait_for()
                self.assertEqual(block.bounding_box()["width"], before["width"])
                self.assertTrue(block.evaluate("""p => {
                    const bar = document.querySelector('.passage-actions').getBoundingClientRect();
                    const math = p.previousElementSibling.querySelector('.math.display').getBoundingClientRect();
                    return (bar.left >= math.right || bar.top >= math.bottom) &&
                        !['dotted', 'dashed'].includes(getComputedStyle(p).outlineStyle);
                }"""))
                self.assertTrue(low <= before["width"] <= high, before)
                rect = action.bounding_box()
                if width > 390:
                    self.assertGreaterEqual(rect["x"], before["x"] + before["width"])
                    self.assertLessEqual(rect["x"] + rect["width"], lane.bounding_box()["x"])
                else:
                    self.assertGreaterEqual(rect["y"], before["y"] + before["height"])
                self.assertEqual(self.page.evaluate("document.documentElement.scrollWidth"), width)
                self.page.keyboard.press("Escape")
                self.page.mouse.move(0, 0)

    def test_long_inline_math_and_print_tables(self):
        for chapter in (11, 13):
            self.page.emulate_media(media="screen")
            self.page.set_viewport_size({"width": 1024, "height": 768})
            self.chapter(chapter)
            self.page.evaluate("document.querySelectorAll('main details').forEach(d => d.open = true)")
            self.page.evaluate("document.fonts.ready")
            self.assertEqual(self.page.evaluate("document.documentElement.scrollWidth"), 1024)
            self.page.set_viewport_size({"width": 390, "height": 844})
            self.page.emulate_media(media="print")
            self.page.evaluate("window.dispatchEvent(new Event('beforeprint'))")
            self.assertEqual(self.page.evaluate("document.documentElement.scrollWidth"), 390)
            self.assertTrue(self.page.evaluate("""() => [...document.querySelectorAll(
                '.math.inline > .katex, .table-scroll > table'
            )].every(e => e.getBoundingClientRect().width <= e.parentElement.clientWidth + 1)"""))
            self.page.evaluate("window.dispatchEvent(new Event('afterprint'))")

    def test_slow_pointer_reaches_margin_actions(self):
        actions = self.page.locator(".passage-actions")
        center = """e => {
            const rect = e.getBoundingClientRect();
            return [rect.x + rect.width / 2, rect.y + rect.height / 2];
        }"""

        def approach(block):
            self.page.mouse.move(0, 0)
            start_x, start_y = block.evaluate("""e => {
                const rect = e.getBoundingClientRect();
                return [rect.right - 2, rect.top + Math.min(12, rect.height / 2)];
            }""")
            self.page.mouse.move(start_x, start_y)
            actions.wait_for()
            end_x, end_y = actions.get_by_role("button").first.evaluate(center)
            for step in range(1, 9):
                self.page.mouse.move(start_x + (end_x - start_x) * step / 8,
                                     start_y + (end_y - start_y) * step / 8)
                self.page.wait_for_timeout(60)
            self.assertTrue(self.page.evaluate("""([x, y]) =>
                !!document.elementFromPoint(x, y)?.closest('.passage-actions button')
            """, [end_x, end_y]), "Passage actions vanished during the pointer crossing")
            return end_x, end_y


        for ko in (False, True):
            for width, height in ((1440, 900), (1920, 1080)):
                with self.subTest(ko=ko, width=width):
                    self.page.set_viewport_size({"width": width, "height": height})
                    self.chapter(1, ko=ko)
                    block = self.page.locator("#ch01-p-84c821b70b69")
                    block.evaluate("p => p.scrollIntoView({block: 'center'})")
                    block.hover()
                    actions.locator(".passage-note").click()
                    self.edit_note("A note in the right margin")
                    self.page.evaluate("document.activeElement.blur()")
                    note = self.page.locator(".context-lane .pl-note-card button")
                    note.wait_for()

                    self.page.mouse.click(*approach(block))
                    selection = self.page.locator(".study-selection")
                    selection.wait_for()
                    self.assertIn(block.get_attribute("id"), selection.locator("a").first.get_attribute("href"))
                    self.page.keyboard.press("Escape")
                    selection.wait_for(state="hidden")
                    approach(block)
                    note_point = note.evaluate(center)
                    self.assertTrue(note.evaluate("""(e, [x, y]) =>
                        e.contains(document.elementFromPoint(x, y))
                    """, note_point))
                    self.page.mouse.move(*note_point)
                    actions.wait_for(state="hidden")
                    self.page.mouse.click(*note_point)
                    self.page.locator(EDITOR).wait_for()

    def test_passage_action_keyboard_at_gutter_breakpoint(self):
        self.chapter()
        actions = self.page.locator(".passage-actions")
        for width, in_gutter in ((927, False), (928, True)):
            with self.subTest(width=width):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.page.locator(".passage-launch").click()
                self.assertEqual(actions.evaluate("e => e.classList.contains('in-gutter')"), in_gutter)
                controls = actions.get_by_role("button").all()
                self.assertEqual(len(controls), 4)
                for index, control in enumerate(controls):
                    if index:
                        self.page.keyboard.press("Tab")
                    self.assertTrue(control.evaluate("e => e === document.activeElement"))
                self.page.keyboard.press("Escape")
                self.assertFalse(actions.is_visible())
                self.assertTrue(self.page.evaluate("document.activeElement.matches('[data-passage]')"))

    def test_standalone_workbook_fits_with_saved_preview_and_reader_theme(self):
        self.page.emulate_media(color_scheme="dark")
        self.chapter(1, ko=True)
        link = self.page.get_by_role("link", name="새 탭에서 실습 ↗")
        workbook_url = link.evaluate("a => a.href")
        source = "-- Saved solution\n" * 40
        self.page.evaluate("""async ([url, source]) => {
            const descriptorURL = new URL(new URL(url).searchParams.get('exercise'), location.origin);
            const desc = await (await fetch(descriptorURL)).json();
            const starter = await (await fetch(new URL(desc.starter, descriptorURL))).text();
            const bytes = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(starter));
            const hash = Array.from(new Uint8Array(bytes), byte => byte.toString(16).padStart(2, '0')).join('');
            const { openDrafts } = await import('/static/workbook-drafts.mjs');
            const storage = await openDrafts();
            const exercise = [desc.book, desc.edition, desc.chapter, desc.exercise];
            for (let i = 0; i < 12; i++) {
                await storage.write([...exercise, 'earlier-' + i], null, hash, source);
            }
            await storage.write([...exercise, desc.revision], null, hash, source);
        }""", [workbook_url, source])
        theme = self.page.locator(".reader-theme")
        theme.click()  # System dark -> explicit light before opening the new tab.
        workbook = self.context.new_page()
        workbook.set_default_timeout(5000)
        workbook.emulate_media(color_scheme="dark")
        workbook.route(re.compile(r"^https?://(?!127\.0\.0\.1:)"), lambda route: route.abort())
        workbook.on("pageerror", lambda error: self.page_errors.append(str(error)))
        frame = workbook.locator("iframe.workbook-frame")
        history = workbook.get_by_text("저장한 풀이 및 이전 revision", exact=True)
        preview = workbook.get_by_role("textbox", name="저장한 풀이 미리보기")

        def assert_editor_fits(width, height, mode):
            workbook.wait_for_function(
                "mode => getComputedStyle(document.body).backgroundColor === mode",
                arg="rgb(255, 255, 255)" if mode == "light" else "rgb(32, 42, 50)")
            bottom, editor_height, document_width = frame.evaluate("""e => {
                const rect = e.getBoundingClientRect();
                return [rect.bottom, rect.height, document.documentElement.scrollWidth];
            }""")
            self.assertLessEqual(bottom, height + 1)
            self.assertGreaterEqual(editor_height, 220)
            self.assertEqual(document_width, width)

        for width, height in ((390, 844), (1440, 900), (1920, 1080)):
            with self.subTest(width=width):
                workbook.set_viewport_size({"width": width, "height": height})
                workbook.goto(workbook_url)
                frame.wait_for()
                self.assertIn("편집기에 연결하는 중", workbook.get_by_role("status").inner_text())
                assert_editor_fits(width, height, "light")
                if width > 390:
                    self.assertTrue(workbook.locator("[data-workbook-fullscreen]").evaluate("""root => {
                        const controls = root.querySelectorAll('strong, [role=status], section > a, summary');
                        const rows = [...controls].map(e => e.getBoundingClientRect());
                        return rows.length === 4 && Math.max(...rows.map(r => r.top)) <
                            Math.min(...rows.map(r => r.bottom));
                    }"""), "The desktop app bar should fit on one row")
                history.click()
                show_preview = workbook.get_by_role("button", name="미리보기", exact=True).first
                show_preview.wait_for()
                assert_editor_fits(width, height, "light")
                self.assertTrue(workbook.locator("details > div").evaluate("""e =>
                    e.scrollHeight > e.clientHeight && getComputedStyle(e).overflowY === 'auto'
                """))
                show_preview.click()
                self.assertEqual(preview.input_value(), source)
                self.assertTrue(preview.evaluate("e => e.scrollHeight > e.clientHeight"))
                assert_editor_fits(width, height, "light")
                theme.click()  # Explicit dark propagated via the browser's storage event.
                assert_editor_fits(width, height, "dark")
                theme.click()  # System dark, then the OS switches to light.
                workbook.wait_for_function("document.documentElement.style.colorScheme === ''")
                assert_editor_fits(width, height, "dark")
                workbook.emulate_media(color_scheme="light")
                assert_editor_fits(width, height, "light")
                workbook.emulate_media(color_scheme="dark")
                theme.click()  # Restore explicit light before the next viewport.
                assert_editor_fits(width, height, "light")

    def test_workbook_layout_and_print(self):
        self.page.emulate_media(color_scheme="dark")
        self.page.set_viewport_size({"width": 1920, "height": 1080})
        self.chapter(1, ko=True)
        self.page.locator(".workbook-launch button").click()
        frame = self.page.locator(".workbook-frame")
        frame.wait_for()
        self.assertGreaterEqual(frame.bounding_box()["width"], 960)
        self.assertGreaterEqual(frame.bounding_box()["height"], 780)
        lab = self.page.locator(".lean-lab")
        self.assertLessEqual(lab.bounding_box()["x"] + lab.bounding_box()["width"],
                             self.page.locator(".context-lane").bounding_box()["x"])
        self.assertNotEqual(lab.locator(".workbook-actions button").first.evaluate(
            "e => getComputedStyle(e).backgroundColor"), "rgb(255, 255, 255)")
        self.assertEqual(lab.locator("section > a").evaluate("e => getComputedStyle(e).textDecorationLine"), "none")
        self.assertNotEqual(lab.locator("details").evaluate("e => getComputedStyle(e).borderStyle"), "none")
        self.page.set_viewport_size({"width": 390, "height": 844})
        self.assertEqual(self.page.evaluate("document.documentElement.scrollWidth"), 390)
        self.page.emulate_media(media="print")
        self.assertFalse(frame.is_visible())
        self.assertFalse(lab.locator(".workbook-launch").is_visible())
        self.assertTrue(lab.locator("h3").is_visible())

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

    def test_deleted_note_cannot_be_saved_from_another_tab(self):
        self.chapter()
        self.select(self.prose())
        self.page.locator(TOOL).get_by_role("button", name="Note").click()
        self.edit_note("Saved before opening both editors")
        secondary = self.context.new_page()
        secondary.goto(self.page.url)
        self.page.locator(MARK).first.click()
        secondary.locator(MARK).first.click()
        for page in (self.page, secondary):
            page.locator(TOOL).get_by_role("button", name="Note").click()
        secondary.locator(EDITOR).get_by_role("button", name="Delete").click()
        self.page.locator(".pl-annotations-count").get_by_text("(0)", exact=True).wait_for()
        self.edit_note("Stale edit")
        self.assertEqual(self.records(), [])
        self.page.locator(EDITOR).get_by_text("This annotation was deleted in another tab.").wait_for()
        self.page.locator(EDITOR).get_by_role("button", name="Close").click()
        self.select(self.prose())
        self.page.locator(TOOL).get_by_role("button", name="Note").click()
        self.edit_note("A new draft still saves")
        self.assertEqual([row["note"] for row in self.records()], ["A new draft still saves"])

    def fixture_passages(self, html):
        def revise(route):
            response = route.fetch()
            source = response.text()
            start = source.index(">", source.index("<main")) + 1
            route.fulfill(response=response, body=source[:start] + html() + source[start:])

        self.page.route("**/chapter-01/index.html", revise)

    def test_revised_quote_requires_length_context_and_unique_best_match(self):
        quote = "distinctive inference rule"
        prefix = "Read the original "
        suffix = " before the next step."
        mode = "original"

        def render():
            if mode == "original":
                return f'<p id="old-passage" data-passage>{prefix}{quote}{suffix}</p>'
            old = (f'<span id="old-passage" data-current-passage="alias-passage"></span>'
                   f'<p id="alias-passage" data-passage>Unrelated [{quote}]!</p>'
                   if mode == "alias" else
                   f'<p id="old-passage" data-passage>Unrelated [{quote}]!</p>')
            if mode == "no-context":
                return old + f'<p id="moved-passage" data-passage>Different [{quote}]?</p>'
            if mode == "weak-context":
                return old + f'<p id="moved-passage" data-passage>Different {quote}?</p>'
            matching = f'{prefix}{quote}{suffix}'
            if mode == "tie":
                old = old.replace(f'Unrelated [{quote}]!', matching + " An addition.")
                matching = "Added: " + matching
            return old + f'<p id="moved-passage" data-passage>{matching}</p>'

        self.fixture_passages(render)
        self.chapter()
        self.select_offsets(self.page.locator("#old-passage"), len(prefix), len(prefix) + len(quote))
        self.page.locator(TOOL).get_by_role("button", name="Note").click()
        self.edit_note("Preserve my original note")
        original, = self.records()

        for mode in ("moved", "alias", "short", "no-context", "weak-context", "tie"):
            with self.subTest(revision=mode):
                row = dict(original)
                if mode == "short":
                    # A unique occurrence with strong context, so only the length guard rejects it.
                    row.update(exactQuote="rule", startOffset=original["endOffset"] - 4,
                               prefix=prefix + quote[:-4])
                if mode == "tie":
                    # Both full contexts match, but neither matches the recorded offset.
                    row.update(startOffset=row["startOffset"] + 2, endOffset=row["endOffset"] + 2)
                self.page.evaluate("([key, row]) => localStorage.setItem(key, JSON.stringify({version: 1, items: [row]}))",
                                   [KEY, row])
                self.page.reload()
                if mode in ("moved", "alias"):
                    self.assertEqual(self.page.locator(MARK).all_text_contents(), [quote])
                    self.assertEqual(self.page.locator(f"#moved-passage {MARK}").count(), 1)
                else:
                    self.assertEqual(self.page.locator(MARK).count(), 0)
                    drawer = self.drawer()
                    self.assertEqual(drawer.locator(".pl-source-changed").inner_text(), "Source changed")
                    self.assertTrue(drawer.get_by_text(row["exactQuote"], exact=True).is_visible())
                    self.assertTrue(drawer.get_by_text(original["note"], exact=True).is_visible())
                self.assertEqual(self.records(), [row])

    def select_offsets(self, block, start, end):
        block.scroll_into_view_if_needed()
        block.evaluate("""(block, [start, end]) => {
            const walker = document.createTreeWalker(block, NodeFilter.SHOW_TEXT);
            const range = document.createRange();
            let offset = 0;
            while (walker.nextNode()) {
                const node = walker.currentNode;
                const next = offset + node.length;
                if (offset <= start && start < next) range.setStart(node, start - offset);
                if (offset < end && end <= next) {
                    range.setEnd(node, end - offset);
                    break;
                }
                offset = next;
            }
            getSelection().removeAllRanges();
            getSelection().addRange(range);
        }""", [start, end])
        self.page.locator(TOOL).wait_for()

    def test_same_range_updates_note_and_color_without_merging_partial_overlap(self):
        source = "One two three four five six seven eight nine ten."
        self.fixture_passages(lambda: f'<p id="repeat-passage" data-passage>{source}</p>')
        self.chapter()
        block = self.page.locator("#repeat-passage")
        self.select_offsets(block, 4, 18)
        self.page.locator(TOOL).get_by_role("button", name="Note").click()
        self.edit_note("Existing note")
        existing, = self.records()

        self.select_offsets(block, 4, 18)
        self.page.locator(TOOL).get_by_role("button", name="Mint").click()
        recolored, = self.records()
        self.assertEqual((recolored["id"], recolored["color"], recolored["note"]),
                         (existing["id"], "mint", "Existing note"))
        self.assertEqual(block.locator(MARK).count(), 1)
        self.select_offsets(block, 4, 18)
        self.page.locator(TOOL).get_by_role("button", name="Note").click()
        self.assertEqual(self.page.locator(EDITOR).get_by_role("textbox").input_value(), "Existing note")
        self.edit_note("Updated note")
        self.assertEqual([(row["id"], row["color"], row["note"]) for row in self.records()],
                         [(existing["id"], "mint", "Updated note")])

        self.select_offsets(block, 12, 25)
        self.page.locator(TOOL).get_by_role("button", name="Sky").click()
        self.page.reload()
        self.assertEqual(block.text_content(), source)
        self.assertEqual({row["color"]: (row["startOffset"], row["endOffset"]) for row in self.records()},
                         {"mint": (4, 18), "sky": (12, 25)})
        # Click the unshared part of the Sky annotation.
        block.locator(f'{MARK}[data-hl-color="sky"]').last.click()
        self.page.locator(TOOL).get_by_role("button", name="Delete").click()
        remaining, = self.records()
        self.assertEqual(remaining["id"], existing["id"])
        self.assertEqual(block.locator(MARK).all_text_contents(), [source[4:18]])
        self.assertEqual(block.text_content(), source)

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
