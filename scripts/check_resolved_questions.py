"""Run after verify.sh with Playwright and Chromium installed."""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread

from playwright.sync_api import sync_playwright

SITE = Path(__file__).resolve().parents[1] / 'verso/site/html-multi'
ANCHOR = 'ch01-s2-p-26be39c8c312'
CASES = {
    1: [(198, ANCHOR, 220, '합성성', 'x+0'), (199, ANCHOR, 220, 'eval', 'eval(e, σ)')],
    2: [(183, 'ch02-s1-p-748909535305', 184, 'c1;c2', 'y:=x+1')],
    3: [(157, 'ch03-inversion-p-af3b4c1804d4', 160, 'lean4', 'sequenceExecution')],
    4: [(192, 'ch04-progress-p-eec35696d674', 194, '증명 전략', 'x := 1')],
}


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def check_width(page, width, ko):
    actual, expected, overflow = page.evaluate("""measure => {
        const p = document.querySelector('main section > p[data-passage]:not(.lean-meta)');
        const ref = document.createElement('span');
        ref.style.cssText = 'position:absolute;visibility:hidden;left:0';
        ref.style.font = getComputedStyle(p).font;
        ref.style.width = measure;
        document.body.append(ref);
        const expected = ref.getBoundingClientRect().width;
        ref.remove();
        return [p.getBoundingClientRect().width, expected, document.documentElement.scrollWidth - innerWidth];
    }""", '38em' if ko else '68ch')
    assert abs(actual - (360 if width == 390 else expected)) < 1 and overflow <= 0, (actual, expected, overflow)
    return actual


def check_page(page, url, width, ko, chapter):
    page.goto(url, wait_until='domcontentloaded')
    page.wait_for_selector('main[data-reader-notes-ready]')
    page.evaluate('document.fonts.ready')
    actual = check_width(page, width, ko)
    if chapter == 1:
        assert page.locator('#ch01-s2-p-33e537c2a754').get_attribute('data-current-passage') == ANCHOR
        if ko:
            legacy = page.locator('#reader-note-discussions-68')
            assert legacy.locator('.reader-note-badge').text_content() == '답변 완료'
            assert legacy.locator('.reader-note-answer a[href*="/discussions/68#discussioncomment-"]').count() == 1
    for number, anchor, pr, title, example in CASES[chapter]:
        block = page.locator(f'.reader-notes[data-notes-for="{anchor}"]')
        block.locator('.reader-note-marker').click()
        item = block.locator(f'#reader-note-issues-{number}')
        assert item.is_visible()
        assert item.locator('.reader-note-badge').inner_text() == ('완료됨' if ko else 'Resolved')
        assert title in item.locator('.reader-note-summary').inner_text()
        assert item.locator('.reader-note-quote').inner_text()
        assert item.locator('.reader-note-answer strong').inner_text() == ('답변' if ko else 'Answer')
        assert example in item.locator('.reader-note-answer').inner_text()
        assert item.locator(f'a[href$="/issues/{number}"]').count() == 1
        assert item.locator(f'a[href$="/pull/{pr}"]').count() == 1
        assert block.locator('.reader-note-card').evaluate('el => el.scrollWidth <= el.clientWidth')
        assert check_width(page, width, ko) == actual
        block.locator('.reader-note-close').click()
    print(url, width, actual, 'overflow=0', flush=True)


def main():
    with ThreadingHTTPServer(('127.0.0.1', 0), partial(Handler, directory=SITE)) as server, sync_playwright() as pw:
        Thread(target=server.serve_forever, daemon=True).start()
        browser = pw.chromium.launch()
        for width in (390, 1440):
            page = browser.new_page(viewport=dict(width=width, height=900))
            page.set_default_timeout(6000)
            for prefix in ('ko/', ''):
                for chapter in CASES:
                    url = f'http://127.0.0.1:{server.server_port}/{prefix}chapter-{chapter:02}/#{CASES[chapter][0][1]}'
                    check_page(page, url, width, bool(prefix), chapter)
            page.close()
        browser.close()
        server.shutdown()


if __name__ == '__main__':
    main()
