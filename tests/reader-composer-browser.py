"""Run the composer on a controlled chapter in Playwright Chromium."""
from itertools import product
from pathlib import Path

from playwright.sync_api import expect, sync_playwright

STATIC = Path.cwd() / 'verso/static'
ROOT = 'https://github.com/Maokami/programming-languages'


def run(page, language, scheme):
    server_note = False

    def serve(route):
        path = route.request.url.rsplit('/', 1)[-1]
        if path in {'composer.js', 'reader.js', 'composer.css', 'reader.css'}:
            mime = 'text/javascript' if path.endswith('.js') else 'text/css'
            return route.fulfill(content_type=mime, body=(STATIC / path).read_text())
        note = '<div class="reader-notes"><li class="reader-note-item" data-issue="901">Published answer</li></div>' if server_note else ''
        return route.fulfill(content_type='text/html', body=f"""
            <html lang="{language}"><meta charset="utf-8">
            <link rel="stylesheet" href="/composer.css"><link rel="stylesheet" href="/reader.css">
            <main><h1 id="chapter">Chapter</h1><p id="current" data-passage>Passage
            <span id="previous" data-current-passage="current"></span></p>{note}
            <aside class="study" data-session="01" data-revision="test"
                   data-intake-endpoint="/intake" data-intake-sitekey="mock">
            <button data-compose="question">Compose</button></aside></main>
            <script>
              window.studyMath = {{render: () => [], typeset: () => {{}}}};
              window.turnstile = {{render: (_, options) => (window.challenge = options, 1),
                                  reset: () => {{}}}};
            </script><script defer src="/reader.js"></script><script defer src="/composer.js"></script>
        """)

    if scheme == "dark":
        page.add_init_script("document.addEventListener('DOMContentLoaded', () => document.documentElement.setAttribute('data-textbook-dark', ''))")
    requests = []
    page.context.route('http://localhost/**', serve)
    page.route('http://localhost/intake', lambda route: requests.append(route))
    page.goto('http://localhost/chapter')
    page.evaluate("""document.querySelector('.study').dispatchEvent(new CustomEvent('compose', {
      detail: {mode:'question', selected:{id:'chapter', passage:'previous', quote:'A quotation'}}
    }))""")
    dialog = page.locator('.reader-composer')
    dialog.locator('[name=subject]').fill('Test title')
    dialog.locator('textarea').fill('Test question')
    progress = dialog.get_by_role('progressbar')
    submit = dialog.locator('[type=submit]')
    expect(progress).to_be_visible(timeout=1500)
    expect(submit).to_be_disabled()
    expect(dialog.locator('.composer-hint')).to_contain_text('동의' if language == 'ko' else 'Agree')
    page.emulate_media(reduced_motion='reduce', forced_colors='active')
    assert progress.evaluate("element => getComputedStyle(element, '::before').animationName") == 'none'
    page.emulate_media(reduced_motion='no-preference', forced_colors='none')
    dialog.locator('.cancel').click()
    expect(dialog.locator('.composer-close-guard')).to_be_visible()
    expect(submit).to_be_hidden()
    dialog.locator('.continue-draft').click()
    page.keyboard.press('Escape')
    expect(dialog.locator('.composer-close-guard')).to_be_visible()
    dialog.locator('.save-draft').click()
    other_tab = page.context.new_page()
    other_tab.goto('http://localhost/chapter')
    expect(other_tab.locator('.reader-draft-resume button')).to_be_visible()
    other_tab.close()
    page.reload()
    page.locator('.reader-draft-resume button').click()
    expect(dialog.locator('textarea')).to_have_value('Test question')
    dialog.locator('[name=consent]').check()
    expect(dialog.locator('.composer-hint')).to_contain_text('자동 등록 방지' if language == 'ko' else 'verification')
    page.evaluate("window.challenge.callback('mock-token')")
    submit.click()
    expect(progress).to_be_visible()
    box = progress.bounding_box()
    assert 0 <= box['y'] < box['y'] + box['height'] <= page.viewport_size['height']
    dialog.locator('.dismiss').click()
    expect(dialog.locator('.composer-busy-close')).to_be_visible()
    page.keyboard.press('Escape')
    expect(dialog).to_be_visible()
    assert len(requests) == 1
    requests[0].fulfill(json={'status': 'received', 'number': 901, 'url': ROOT + '/issues/901'})
    expect(dialog.locator('.composer-receipt')).to_be_visible()
    dialog.locator('.new-question').click()
    expect(dialog.locator('textarea')).to_have_value('')
    dialog.locator('textarea').fill('Throw away')
    dialog.locator('.dismiss').click()
    dialog.locator('.discard-draft').click()
    expect(page.locator('.reader-draft-resume button')).to_have_count(0)
    receipt = page.locator('#current + .reader-notes .reader-local-receipt')
    expect(receipt).to_be_visible()
    expect(receipt).to_contain_text('#901')
    page.reload()
    expect(receipt).to_be_visible()
    server_note = True
    page.reload()
    expect(page.locator('.reader-local-receipt')).to_have_count(0)
    assert page.evaluate("Object.keys(localStorage).every(key => !key.startsWith('pl-receipt:'))")


with sync_playwright() as playwright:
    browser = playwright.chromium.launch()
    for width, lang, scheme in product((390, 1440), ('en', 'ko'), ('light', 'dark')):
        context = browser.new_context(viewport={'width': width, 'height': 844}, color_scheme=scheme)
        run(context.new_page(), lang, scheme)
        context.close()
        print(f'{width} {lang} {scheme}: passed')
