"""Playwright Chromium regression tests for TOC / context-lane separation and cover resume chip.

Run against a built site with:
  PLAYWRIGHT_BROWSERS_PATH=/root/.cache-jaeho/ms-playwright \
    /root/orca/tools/qa-venv/bin/python tests/test_toc_context_lane.py
"""
import json
import os
import re
import unittest
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread

SITE = Path(__file__).resolve().parents[1] / "verso/site/html-multi"


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


@unittest.skipUnless(
    __name__ == "__main__" or os.getenv("PL_TOC_BROWSER_TESTS"),
    "Run explicitly after building the site with Playwright installed",
)
class TocContextLaneTest(unittest.TestCase):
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

    def open(self, path, width=1440, height=900):
        self.page.set_viewport_size({"width": width, "height": height})
        self.page.goto(f"{self.url}/{path.lstrip('/')}")
        self.page.locator(".reader-tools").wait_for()

    def test_desktop_deduplication_and_sidebar_polish(self):
        pages = [
            ("chapter-01/index.html", "On this page"),
            ("ko/chapter-01/index.html", "이 장의 절"),
            ("appendix-a1/index.html", "On this page"),
            ("ko/appendix-a1/index.html", "이 장의 절"),
            ("ko/chapter-13/index.html", "이 장의 절"),
        ]
        for path, expected_label in pages:
            for width, height in ((1440, 900), (1920, 1080)):
                with self.subTest(path=path, width=width):
                    self.open(path, width=width, height=height)
                    self.assertTrue(
                        self.page.evaluate("document.documentElement.hasAttribute('data-context-lane-visible')")
                    )
                    lane = self.page.locator(".context-lane")
                    self.assertTrue(lane.is_visible())
                    self.assertIn(expected_label, lane.locator("strong").inner_text())

                    # Duplicate left section outline must be hidden; book TOC must sit cleanly at top.
                    left_sections = self.page.locator("#toc .split-toc:not(.book)")
                    left_book = self.page.locator("#toc .split-toc.book")
                    self.assertEqual(left_sections.count(), 1)
                    self.assertFalse(left_sections.is_visible())
                    self.assertTrue(left_book.is_visible())

                    book_metrics = self.page.evaluate("""() => {
                        const toc = document.getElementById('toc');
                        const book = toc.querySelector('.split-toc.book');
                        const bookStyle = getComputedStyle(book);
                        const tocRect = toc.getBoundingClientRect();
                        const bookRect = book.getBoundingClientRect();
                        const active = book.querySelector('[aria-current="page"]');
                        const activeRect = active ? active.getBoundingClientRect() : null;
                        return {
                            borderTopWidth: parseFloat(bookStyle.borderTopWidth),
                            topGap: bookRect.top - tocRect.top,
                            hasActive: Boolean(active),
                            activeInTocView: Boolean(
                                activeRect &&
                                activeRect.top >= tocRect.top - 1 &&
                                activeRect.bottom <= tocRect.bottom + 1
                            ),
                        };
                    }""")
                    self.assertEqual(book_metrics["borderTopWidth"], 0)
                    self.assertLessEqual(book_metrics["topGap"], 32)
                    self.assertTrue(book_metrics["hasActive"])
                    self.assertTrue(book_metrics["activeInTocView"], book_metrics)

                    # Light & dark mode active-chapter emphasis must stay distinct, theme-matched, and >= 4.5:1 contrast.
                    for dark in (False, True):
                        colors = self.page.evaluate("""(dark) => {
                            document.documentElement.toggleAttribute('data-textbook-dark', dark);
                            const luminance = rgb => rgb.match(/\\d+/g).slice(0, 3).map(Number)
                                .map(x => x / 255)
                                .map(x => x <= .04045 ? x / 12.92 : ((x + .055) / 1.055) ** 2.4)
                                .reduce((sum, x, i) => sum + x * [.2126, .7152, .0722][i], 0);
                            const toc = document.getElementById('toc');
                            const active = toc.querySelector('.split-toc.book [aria-current="page"]');
                            const cs = getComputedStyle(active);
                            const bgLum = luminance(cs.backgroundColor);
                            const fgLum = luminance(cs.color);
                            const hi = Math.max(bgLum, fgLum), lo = Math.min(bgLum, fgLum);
                            return {
                                tocBg: getComputedStyle(toc).backgroundColor,
                                activeBg: cs.backgroundColor,
                                bgLum,
                                contrast: (hi + 0.05) / (lo + 0.05),
                                borderLeftWidth: parseFloat(cs.borderInlineStartWidth),
                            };
                        }""", dark)
                        self.assertNotEqual(colors["activeBg"], colors["tocBg"], (path, dark, colors))
                        self.assertGreater(colors["borderLeftWidth"], 0, (path, dark, colors))
                        self.assertGreaterEqual(colors["contrast"], 4.5, (path, dark, colors))
                        if dark:
                            self.assertLess(colors["bgLum"], 0.2, (path, dark, colors))
                        else:
                            self.assertGreater(colors["bgLum"], 0.5, (path, dark, colors))
                    self.page.evaluate("document.documentElement.removeAttribute('data-textbook-dark')")

        # Check scrollspy and top-of-chapter return link in .context-lane.
        self.open("ko/chapter-01/index.html", width=1440, height=900)
        headings = self.page.locator("main h2[id]")
        second_id = headings.nth(1).get_attribute("id")
        headings.nth(1).evaluate("h => h.scrollIntoView({block: 'start'})")
        self.page.wait_for_function(
            "(id) => document.querySelector('.context-lane a[aria-current=\"location\"]')?.hash === '#' + id",
            arg=second_id,
        )
        top_link = self.page.locator(".context-lane a.context-lane-top")
        self.assertTrue(top_link.is_visible())
        h1_id = self.page.locator("main h1[id]").first.get_attribute("id")
        self.assertEqual(top_link.evaluate("a => a.hash"), "#" + h1_id)
        top_link.click()
        self.page.wait_for_function("() => window.scrollY < 160")

    def test_narrow_viewports_and_toc_resize_zero_dead_zone(self):
        # 1. Mobile 390px: drawer opens and shows left section outline.
        for path in ("chapter-01/index.html", "ko/chapter-01/index.html"):
            with self.subTest(mode="mobile-390", path=path):
                self.open(path, width=390, height=844)
                self.assertFalse(
                    self.page.evaluate("document.documentElement.hasAttribute('data-context-lane-visible')")
                )
                self.assertFalse(self.page.locator(".context-lane").is_visible())
                self.page.locator("#toggle-toc-click").click()
                left_sections = self.page.locator("#toc .split-toc:not(.book)")
                self.assertTrue(left_sections.is_visible())
                sec_link = left_sections.locator("table a").nth(1)
                expected_hash = sec_link.evaluate("a => a.hash")
                sec_link.click()
                self.page.wait_for_load_state("load")
                self.page.locator(".reader-tools").wait_for()
                self.assertEqual(self.page.evaluate("location.hash"), expected_hash)

        # 2. Narrow desktop 900px: main < 60rem -> context-lane hidden, left section outline restored.
        for path in ("chapter-01/index.html", "ko/chapter-01/index.html"):
            with self.subTest(mode="narrow-900", path=path):
                self.open(path, width=900, height=900)
                self.assertFalse(
                    self.page.evaluate("document.documentElement.hasAttribute('data-context-lane-visible')")
                )
                self.assertFalse(self.page.locator(".context-lane").is_visible())
                left_sections = self.page.locator("#toc .split-toc:not(.book)")
                self.assertTrue(left_sections.is_visible())
                sec_link = left_sections.locator("table a").nth(2)
                expected_hash = sec_link.evaluate("a => a.hash")
                sec_link.click()
                self.page.wait_for_load_state("load")
                self.page.locator(".reader-tools").wait_for()
                self.assertEqual(self.page.evaluate("location.hash"), expected_hash)

        # 3. Desktop 1440px + left TOC resize across the 60rem (960px) main-width boundary.
        self.open("ko/chapter-01/index.html", width=1440, height=900)
        self.assertTrue(self.page.locator(".context-lane").is_visible())
        self.assertFalse(self.page.locator("#toc .split-toc:not(.book)").is_visible())

        # Widen #toc to 520px => main width = 920px < 60rem (960px) WITHOUT changing window width.
        self.page.evaluate("document.documentElement.style.setProperty('--verso-toc-user-width', '520px')")
        self.page.wait_for_function(
            "() => !document.documentElement.hasAttribute('data-context-lane-visible')"
        )
        self.assertFalse(self.page.locator(".context-lane").is_visible())
        left_sections = self.page.locator("#toc .split-toc:not(.book)")
        self.assertTrue(left_sections.is_visible())

        # Click restored left section link and verify navigation works.
        sec_link = left_sections.locator("table a").nth(1)
        expected_hash = sec_link.evaluate("a => a.hash")
        sec_link.click()
        self.page.wait_for_load_state("load")
        self.page.locator(".reader-tools").wait_for()
        self.assertEqual(self.page.evaluate("location.hash"), expected_hash)
        # Re-apply wide TOC after directory-index navigation so the boundary sweep starts from a clean state.
        self.page.evaluate("document.documentElement.style.setProperty('--verso-toc-user-width', '520px')")
        self.page.wait_for_function(
            "() => !document.documentElement.hasAttribute('data-context-lane-visible')"
        )

        # Sweep 1px across the exact 60rem (960px) transition (TOC width 470..490 at 1440px viewport):
        # zero dead zone (never both hidden) and zero duplication (never both visible).
        states = []
        for toc_w in range(470, 491):
            self.page.evaluate(
                "(w) => document.documentElement.style.setProperty('--verso-toc-user-width', w + 'px')",
                toc_w,
            )
            state = self.page.evaluate("""() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(() => {
                const lane = document.querySelector('.context-lane');
                const left = document.querySelector('#toc .split-toc:not(.book)');
                const laneVisible = getComputedStyle(lane).display !== 'none';
                const leftVisible = getComputedStyle(left).display !== 'none';
                resolve({
                    laneVisible,
                    leftVisible,
                    attr: document.documentElement.hasAttribute('data-context-lane-visible'),
                });
            })))""")
            self.assertNotEqual(
                state["laneVisible"],
                state["leftVisible"],
                f"Dead zone or duplication at toc_w={toc_w}: {state}",
            )
            self.assertEqual(state["laneVisible"], state["attr"], f"Attr mismatch at toc_w={toc_w}: {state}")
            states.append(state["laneVisible"])
        # Confirm both sides of the boundary were actually exercised.
        self.assertTrue(any(states) and not all(states), f"Sweep did not cross boundary: {states}")

        # Narrow #toc back => context-lane reappears and left section outline hides again.
        self.page.evaluate("document.documentElement.style.removeProperty('--verso-toc-user-width')")
        self.page.wait_for_function(
            "() => document.documentElement.hasAttribute('data-context-lane-visible')"
        )
        self.assertTrue(self.page.locator(".context-lane").is_visible())
        self.assertFalse(self.page.locator("#toc .split-toc:not(.book)").is_visible())

        # 4. Preloaded wide TOC via toc-resize.js localStorage + reload (zero flicker/dead zone on load)
        self.page.evaluate("localStorage.setItem('verso-toc-width', '520')")
        self.open("ko/chapter-01/index.html", width=1440, height=900)
        self.assertFalse(
            self.page.evaluate("document.documentElement.hasAttribute('data-context-lane-visible')")
        )
        self.assertFalse(self.page.locator(".context-lane").is_visible())
        self.assertTrue(self.page.locator("#toc .split-toc:not(.book)").is_visible())
        # Keyboard resize via .toc-resize-handle Home restores narrow TOC -> context-lane reappears.
        handle = self.page.locator(".toc-resize-handle")
        handle.focus()
        self.page.keyboard.press("Home")
        self.page.wait_for_function(
            "() => document.documentElement.hasAttribute('data-context-lane-visible')"
        )
        self.assertTrue(self.page.locator(".context-lane").is_visible())
        self.assertFalse(self.page.locator("#toc .split-toc:not(.book)").is_visible())
        self.page.evaluate("localStorage.removeItem('verso-toc-width')")

        # 5. Print media emulation clears data-context-lane-visible and restores on screen.
        self.page.emulate_media(media="print")
        self.page.wait_for_function(
            "() => !document.documentElement.hasAttribute('data-context-lane-visible')"
        )
        self.page.emulate_media(media="screen")
        self.page.wait_for_function(
            "() => document.documentElement.hasAttribute('data-context-lane-visible')"
        )

        # 6. No-JS environment preserves left section outline (no dead zone without JS).
        nojs_ctx = self.browser.new_context(viewport={"width": 1440, "height": 900}, java_script_enabled=False)
        try:
            nojs_page = nojs_ctx.new_page()
            nojs_page.goto(f"{self.url}/ko/chapter-01/index.html")
            self.assertFalse(nojs_page.locator(".context-lane").count())
            self.assertTrue(nojs_page.locator("#toc .split-toc:not(.book)").is_visible())
            self.assertTrue(nojs_page.locator("#toc .split-toc.book").is_visible())
        finally:
            nojs_ctx.close()

    def test_pages_without_context_lane_keep_left_toc(self):
        # Cover pages (no .split-toc:not(.book), book TOC intact)
        for path in ("index.html", "ko/index.html"):
            with self.subTest(path=path):
                self.open(path, width=1440, height=900)
                self.assertEqual(self.page.locator(".context-lane").count(), 0)
                self.assertFalse(
                    self.page.evaluate("document.documentElement.hasAttribute('data-context-lane-visible')")
                )
                self.assertTrue(self.page.locator("#toc .split-toc.book").is_visible())

        # Part intros and glossary (no .context-lane -> left section outline must remain visible!)
        for path in ("part-1/index.html", "ko/part-1/index.html", "glossary/index.html", "ko/glossary/index.html"):
            with self.subTest(path=path):
                self.open(path, width=1440, height=900)
                self.assertEqual(self.page.locator(".context-lane").count(), 0)
                self.assertFalse(
                    self.page.evaluate("document.documentElement.hasAttribute('data-context-lane-visible')")
                )
                self.assertTrue(self.page.locator("#toc .split-toc:not(.book)").is_visible())
                self.assertTrue(self.page.locator("#toc .split-toc.book").is_visible())

    def test_reader_resume_cover_only_natural_format_and_dismiss(self):
        cases = [
            (
                "ko",
                "ko/index.html",
                "ko/chapter-01/index.html",
                {"edition": "ko", "unit": "chapter-01", "sectionId": "ch01-s2", "title": "1.2.\u00a0평가"},
                "이어 읽기: 1장 · 1.2. 평가 →",
                "ko/chapter-01/index.html#ch01-s2",
            ),
            (
                "ko",
                "ko/index.html",
                "ko/chapter-01/index.html",
                {"edition": "ko", "unit": "chapter-01", "sectionId": "ch01-s7", "title": "연습문제"},
                "이어 읽기: 1장 · 연습문제 →",
                "ko/chapter-01/index.html#ch01-s7",
            ),
            (
                "ko",
                "ko/index.html",
                "ko/appendix-a1/index.html",
                {
                    "edition": "ko",
                    "unit": "appendix-a1",
                    "sectionId": "app-a1-s1",
                    "title": "A.1.1 스택에 대한 함수로서의 코드",
                },
                "이어 읽기: 부록 A.1 · A.1.1 스택에 대한 함수로서의 코드 →",
                "ko/appendix-a1/index.html#app-a1-s1",
            ),
            (
                "en",
                "index.html",
                "chapter-01/index.html",
                {"edition": "en", "unit": "chapter-01", "sectionId": "ch01-s2", "title": "1.2.\u00a0Evaluation"},
                "Continue reading: Session 1 · 1.2. Evaluation →",
                "chapter-01/index.html#ch01-s2",
            ),
            (
                "en",
                "index.html",
                "chapter-01/index.html",
                {"edition": "en", "unit": "chapter-01", "sectionId": "ch01-s7", "title": "Exercises"},
                "Continue reading: Session 1 · Exercises →",
                "chapter-01/index.html#ch01-s7",
            ),
        ]
        for lang, cover_path, chapter_path, payload, expected_text, expected_suffix in cases:
            with self.subTest(lang=lang, section=payload["sectionId"]):
                self.open(cover_path, width=1440, height=900)
                self.page.evaluate(
                    "([k, v]) => localStorage.setItem(k, JSON.stringify(v))",
                    [f"pl-reader:recent:{lang}", payload],
                )

                # 1. Individual chapter page MUST NOT show .reader-resume.
                self.open(chapter_path, width=1440, height=900)
                self.assertEqual(self.page.locator(".reader-resume").count(), 0)

                # 2. Cover page shows styled chip with natural label (no awkward '§') and close button.
                self.open(cover_path, width=1440, height=900)
                resume = self.page.locator(".reader-resume")
                self.assertEqual(resume.count(), 1)
                self.assertTrue(resume.is_visible())
                link = resume.locator("a.reader-resume-link")
                self.assertEqual(link.inner_text().strip(), expected_text)
                self.assertNotIn("§", link.inner_text())
                self.assertTrue(link.evaluate("a => a.href").endswith(expected_suffix))

                # Verify chip styling (border + background) in light and dark mode.
                for dark in (False, True):
                    chip_style = self.page.evaluate("""(dark) => {
                        document.documentElement.toggleAttribute('data-textbook-dark', dark);
                        const el = document.querySelector('.reader-resume');
                        const cs = getComputedStyle(el);
                        return {
                            display: cs.display,
                            borderStyle: cs.borderTopStyle,
                            bg: cs.backgroundColor,
                        };
                    }""", dark)
                    self.assertEqual(chip_style["display"], "flex")
                    self.assertEqual(chip_style["borderStyle"], "solid")
                    self.assertNotEqual(chip_style["bg"], "rgba(0, 0, 0, 0)")
                self.page.evaluate("document.documentElement.removeAttribute('data-textbook-dark')")

                # 3. Dismiss button removes chip, restores focus when keyboard-activated, and persists.
                dismiss = resume.locator("button.reader-resume-dismiss")
                self.assertTrue(dismiss.is_visible())
                dismiss.focus()
                self.page.keyboard.press("Enter")
                self.assertEqual(self.page.locator(".reader-resume").count(), 0)
                self.assertTrue(
                    self.page.evaluate("Boolean(document.activeElement?.closest('.reader-tools'))")
                )
                self.assertIsNone(
                    self.page.evaluate("(k) => localStorage.getItem(k)", f"pl-reader:recent:{lang}")
                )
                self.page.reload()
                self.page.locator(".reader-tools").wait_for()
                self.assertEqual(self.page.locator(".reader-resume").count(), 0)

        # 4. Legacy '§' prefix stripped, empty title falls back cleanly, and link navigates.
        self.open("ko/index.html", width=1440, height=900)
        self.page.evaluate(
            "localStorage.setItem('pl-reader:recent:ko', JSON.stringify({edition:'ko', unit:'chapter-02', sectionId:'ch02-s1', title:''}))"
        )
        self.page.reload()
        self.page.locator(".reader-tools").wait_for()
        self.assertEqual(
            self.page.locator(".reader-resume-link").inner_text().strip(),
            "이어 읽기: 2장 →",
        )
        self.page.evaluate(
            "localStorage.setItem('pl-reader:recent:ko', JSON.stringify({edition:'ko', unit:'chapter-01', sectionId:'ch01-s2', title:'§1.2. 평가'}))"
        )
        self.page.reload()
        self.page.locator(".reader-tools").wait_for()
        link = self.page.locator(".reader-resume-link")
        self.assertEqual(link.inner_text().strip(), "이어 읽기: 1장 · 1.2. 평가 →")
        link.click()
        self.page.wait_for_load_state("load")
        self.page.locator(".reader-tools").wait_for()
        self.assertTrue(self.page.url.endswith("ko/chapter-01/index.html#ch01-s2"))
        self.assertEqual(self.page.locator(".reader-resume").count(), 0)


if __name__ == "__main__":
    unittest.main()
