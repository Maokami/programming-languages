"""Run after verify.sh with Playwright and Chromium installed."""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread

from playwright.sync_api import sync_playwright

SITE = Path(__file__).resolve().parents[1] / 'verso/site/html-multi'
MEANING = 'ch01-s2-p-007063e3efd0'
CASES = {
    1: [
        (198, 'ch01-s2-p-73f11eb68b23', 220, '합성성', 'x+0'),
        (199, MEANING, 220, 'eval', 'eval(e, σ)'),
        (224, 'ch01-s1-p-caecf6d924db', 236, '가장 바깥쪽 생성자', '(x + 4) − 1'),
        (225, 'ch01-s1-p-0c4d9a506f15', 236, '귀납적 정의', 'x + 4'),
        (226, 'ch01-s1-p-71590f5c5d15', 236, '잎에서 뿌리', '(x + 4) − 1'),
        (228, 'ch01-s1-p-986a45737407', 231, '네 경우', 'P(e₁) ∧ P(e₂)'),
        (229, 'ch01-s2-p-definition-1-3', 231, '정의 1.3의 eval', 'eval(x + 4, σ) = 7'),
        (251, 'ch01-s4-p-definition-1-5', None, '평가 판단과 평가', 'σ ⊢ x + 4 ⇓ 7'),
        (253, 'ch01-s4-p-46dcd06e152f', None, '뿌리 판단', 'σ ⊢ x + 4 ⇓ 7'),
        (254, 'ch01-s4-p-18148d203d08', None, '판단과 추론', 'σ ⊢ x + 4 ⇓ 7'),
    ],
    2: [(183, 'ch02-s1-p-748909535305', 184, 'c1;c2', 'y:=x+1')],
    3: [(157, 'ch03-inversion-p-af3b4c1804d4', 160, 'lean4', 'sequenceExecution')],
    4: [(192, 'ch04-progress-p-eec35696d674', 194, '증명 전략', 'x := 1')],
}


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def check_width(page, width):
    actual, overflow = page.evaluate("""() => {
        const p = document.querySelector('main section > p[data-passage]:not(.lean-meta)');
        const root = document.documentElement;
        return [p.getBoundingClientRect().width, root.scrollWidth - root.clientWidth];
    }""")
    low, high = (359, 361) if width == 390 else (760, 820)
    assert low <= actual <= high and overflow == 0, (actual, overflow)
    return actual


def check_page(page, url, width, ko, chapter):
    page.goto(url, wait_until='domcontentloaded')
    page.wait_for_selector('main[data-reader-notes-ready]')
    page.evaluate('document.fonts.ready')
    actual = check_width(page, width)
    if chapter == 1:
        for alias in ('ch01-s2-p-33e537c2a754', 'ch01-s2-p-26be39c8c312'):
            assert page.locator(f'#{alias}').get_attribute('data-current-passage') == MEANING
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
        if pr is not None:
            assert item.locator(f'a[href$="/pull/{pr}"]').count() == 1
        assert block.locator('.reader-note-card').evaluate('el => el.scrollWidth <= el.clientWidth')
        assert check_width(page, width) == actual
        block.locator('.reader-note-close').click()
    print(url, width, actual, 'overflow=0', flush=True)


def main():
    with ThreadingHTTPServer(('127.0.0.1', 0), partial(Handler, directory=SITE)) as server, sync_playwright() as pw:
        Thread(target=server.serve_forever, daemon=True).start()
        browser = pw.chromium.launch()
        for width in (390, 1440):
            page = browser.new_page(viewport={'width': width, 'height': 900})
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
