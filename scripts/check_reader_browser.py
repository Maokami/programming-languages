"""Serve the built chapter and run its DOM regression checks in the runner's Chrome."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from queue import Empty, Queue
from select import select
from tempfile import TemporaryDirectory, TemporaryFile
from threading import Thread
from time import monotonic, sleep
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / 'verso/site/html-multi'
CHAPTER = '/chapter-01/index.html'
GLOSSARY_PAGES = ('/glossary/index.html', '/ko/glossary/index.html')
NO_WORKBOOK_CHAPTER = '/ko/chapter-13/index.html'
BOOK_WORKBOOK_NUMBERS = (7, 10, 16, 24)
BOOK_WORKBOOK_CHAPTERS = tuple(f'/ko/chapter-{n:02}/index.html' for n in BOOK_WORKBOOK_NUMBERS)
DRAFT_CHAPTERS = ('/ko' + CHAPTER, *BOOK_WORKBOOK_CHAPTERS)
DRAFT_DESCRIPTORS = {
    '/workbooks/session-01-ko.json',
    *(f'/workbooks/chapter-{n:02}-ko.json' for n in BOOK_WORKBOOK_NUMBERS),
}
UI_CHAPTERS = tuple(f'{prefix}/chapter-{n:02}/index.html'
                    for prefix in ('', '/ko') for n in (2, 3, 4, 16))
PDF_CHAPTERS = ('/chapter-02/index.html', '/chapter-20/index.html', '/appendix-a2/index.html')
SIDE_NOTES_CHAPTER = '/chapter-03/index.html'
SIDE_NOTES_ANCHOR = 'ch03-inversion-p-31b8013042be'
TABLE_NOTE_ANCHOR = 'ch03-bridge-p-e300c57fcadb'
sys.path.insert(0, str(ROOT / 'verso'))
import review_index

SMOKE_OPEN_NOTES = [
    {
        'number': 990001,
        'url': 'https://github.com/Maokami/programming-languages/issues/990001',
        'contributor': None,
        'title': 'Concrete vs. abstract syntax',
        'excerpt': 'Could we add a brief comparison between concrete text and AST nodes?',
        'created_at': '2026-12-17T00:34:40Z',
        'status': 'under_review',
    },
    {
        'number': 990002,
        'url': 'https://github.com/Maokami/programming-languages/issues/990002',
        'contributor': '@alice',
        'title': 'Operator precedence note',
        'excerpt': 'Does Definition 1.1 assume precedence is resolved before parsing?',
        'created_at': '2026-12-17T03:15:00Z',
        'status': 'under_review',
    },
]
SIDE_NOTES_VARIANTS = ('one-note', 'multiple-notes', 'no-js', 'popover-fallback', 'table-note', 'unplaced-note')
RECEIPT_EDITIONS = ('receipt-alias', 'receipt-published')

# Stand in for lean4web so the workbook smoke can drive the real parent protocol offline.
MOCK_WORKBOOK_EDITOR = """<!doctype html><meta charset="utf-8"><textarea></textarea><script>
const editor = document.querySelector('textarea');
const params = new URLSearchParams(location.search);
const origin = params.get('workbookParent');
const project = new URLSearchParams(location.hash.slice(1)).get('project');
const envelope = {workbook: 1, token: params.get('workbookToken'), instance: crypto.randomUUID()};
const send = (type, payload) => parent.postMessage({...envelope, type, ...payload}, origin);
addEventListener('message', ({origin: sender, source, data}) => {
  if (sender !== origin || source !== parent || data.instance !== envelope.instance) return;
  if (data.type === 'init' || data.type === 'replace') {
    editor.value = data.source;
    send('applied', {operation: data.operation, sequence: data.sequence});
  } else if (data.type === 'ack') {
    editor.dataset.savedSequence = data.sequence;
  }
});
let sequence = 0;
editor.oninput = () => send('dirty', {sequence: ++sequence});
window.flushDraft = () => send('draft', {sequence, source: editor.value});
send('ready', {project});
</script>"""


def add_note_fixture(page, query, ko):
    count = 2 if query == 'multiple-notes' else 1
    edition = 'ko' if ko else 'en'
    anchor = {
        'table-note': TABLE_NOTE_ANCHOR,
        'unplaced-note': 'ch03-smoke-missing',
    }.get(query, SIDE_NOTES_ANCHOR)
    if query == 'unplaced-note':
        # Exercise localization with no passage markers, even when the real
        # chapter now contains approved answers.
        page = re.sub(r'<div class="reader-notes" .*?class="reader-note-return">.*?</button></div></div>',
                      '', page, flags=re.S)
        index = '<div id="chapter-discussion" tabindex="-1">'
        page = page.replace(index, index + '<!-- approved-reader-questions -->', 1)
    notes = [dict(note, chapter=3, edition=edition, anchor=anchor)
             for note in SMOKE_OPEN_NOTES[:count]]
    with TemporaryDirectory() as tmp:
        tmp_root = Path(tmp)
        notes_file = tmp_root / 'open-notes.json'
        empty_reviews = tmp_root / 'reviews'
        empty_reviews.mkdir()
        notes_file.write_text(json.dumps({'schema_version': 1, 'notes': notes}), encoding='utf-8')
        return review_index.chapter_open_notes(
            page, 3, ko=ko, notes_path=notes_file, reviews_directory=empty_reviews,
        )



class ChapterHandler(SimpleHTTPRequestHandler):
    def __init__(self, *args, results, **kwargs):
        self.results = results
        super().__init__(*args, **kwargs)

    def do_GET(self):
        url = urlsplit(self.path)
        if url.query in RECEIPT_EDITIONS and url.path in (CHAPTER, '/ko' + CHAPTER):
            language = 'ko' if url.path.startswith('/ko/') else 'en'
            review = ('<li data-review-source="issues/990091">Published correction</li>'
                      if url.query == 'receipt-published' else '')
            page = f'''<!doctype html><html lang="{language}"><meta charset="utf-8">
<main><p id="new-passage">Revised passage <span id="ch01-s4-p-example-1-2-equation-1"
data-current-passage="new-passage"></span></p>{review}
<aside class="study" data-session="01"></aside></main><script defer src="/static/reader.js"></script>'''
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.end_headers()
            self.wfile.write(page.encode())
            return
        if url.path == '/__mock-workbook-editor/':
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.end_headers()
            self.wfile.write(MOCK_WORKBOOK_EDITOR.encode())
            return
        if url.path in DRAFT_DESCRIPTORS:
            descriptor = json.loads((SITE / url.path.lstrip('/')).read_text(encoding='utf-8'))
            descriptor['editor'] = f'http://127.0.0.1:{self.server.server_port}/__mock-workbook-editor/'
            self.send_response(200)
            self.send_header('Content-Type', 'application/json')
            self.end_headers()
            self.wfile.write(json.dumps(descriptor).encode())
            return
        if url.path in (*UI_CHAPTERS, *PDF_CHAPTERS, CHAPTER, '/ko' + CHAPTER, SIDE_NOTES_CHAPTER, '/ko' + SIDE_NOTES_CHAPTER, NO_WORKBOOK_CHAPTER, *BOOK_WORKBOOK_CHAPTERS, *GLOSSARY_PAGES):
            script = (ROOT / 'tests/reader-smoke.js').read_text()
            page = (SITE / url.path.lstrip('/')).read_text()
            page = page.replace('</head>', '<link rel="icon" href="data:,"></head>')
            side_notes = url.query in SIDE_NOTES_VARIANTS
            if url.query.startswith('terms') and url.path.endswith(SIDE_NOTES_CHAPTER):
                page = add_note_fixture(page, 'one-note', ko=url.path.startswith('/ko/'))
            if side_notes:
                page = add_note_fixture(page, url.query, ko=url.path.startswith('/ko/'))
            if url.query == 'ui' or url.query == 'inline' or (side_notes and url.query != 'no-js'):
                page = re.sub(r' data-intake-(?:endpoint|sitekey)="[^"]*"', '', page)
                page = page.replace('class="study"', 'class="study" data-intake-endpoint="/mock-intake" data-intake-sitekey="mock-sitekey"')
                mock = """<script>window.turnstile = {
                  render(container, options) {
                    if (options.action !== 'reader-feedback') throw new Error('Missing verification action');
                    window.readerChallenge = options;
                    options.callback('challenge-token');
                    return 'widget';
                  },
                  reset() { window.readerChallenge.callback('fresh-token'); }
                };</script>"""
                if url.query == 'inline':
                    mock = mock.replace("options.callback('challenge-token');", "")
                page = page.replace('</head>', f'{mock}</head>')
            if url.query == 'popover-fallback':
                page = page.replace('</head>', '<script>delete HTMLElement.prototype.showPopover;</script></head>')
            if url.query not in ('control', 'no-js'):
                page = page.replace('</body>', f'<script>{script}</script></body>')
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.send_header('Content-Security-Policy', "default-src 'self' data:; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'")
            self.end_headers()
            self.wfile.write(page.encode())
        else:
            super().do_GET()

    def do_POST(self):
        if self.path != '/__reader-smoke-result':
            self.send_error(404)
            return
        length = int(self.headers.get('Content-Length', '0'))
        if not 0 < length <= 4096:
            self.send_error(400)
            return
        result = self.rfile.read(length).decode()
        self.send_response(204)
        self.end_headers()
        self.results.put(result)

    def log_message(self, *args):
        pass


class DevToolsTimeout(RuntimeError):
    """Chrome did not answer a CDP command before its deadline."""


class DevToolsPipe:
    """Send null-delimited CDP messages over Chrome's anonymous pipe."""

    def __init__(self, browser):
        self.browser = browser
        self.pending = b''
        self.command_id = 0

    def request(self, method, params=None, session_id=None):
        self.command_id += 1
        request = {'id': self.command_id, 'method': method, 'params': params or {}}
        if session_id:
            request['sessionId'] = session_id
        self.browser.stdin.write(json.dumps(request).encode() + b'\0')
        self.browser.stdin.flush()

        deadline = monotonic() + 15
        output = self.browser.stdout.fileno()
        while True:
            while b'\0' in self.pending:
                payload, self.pending = self.pending.split(b'\0', 1)
                response = json.loads(payload)
                if response.get('id') == self.command_id:
                    if 'error' in response:
                        raise RuntimeError(f'{method}: {response["error"]}')
                    return response['result']
            if not select([output], [], [], max(0, deadline - monotonic()))[0]:
                raise DevToolsTimeout(f'Chrome did not respond to {method}')
            chunk = os.read(output, 4096)
            if not chunk:
                raise RuntimeError(f'Chrome closed the DevTools pipe during {method}')
            self.pending += chunk

    def open_page(self, url, width, height):
        try:
            target = self.request('Target.createTarget', {'url': 'about:blank'})
        except DevToolsTimeout as error:
            # A late reply has the old command ID. Only the new target navigates,
            # and the per-check browser exits with any unused blank tab.
            print(f'{error}. Retrying once.', file=sys.stderr)
            sleep(0.5)
            target = self.request('Target.createTarget', {'url': 'about:blank'})
        session_id = self.request('Target.attachToTarget', {**target, 'flatten': True})['sessionId']
        # Override the viewport before navigation. Headless Chrome can clamp window bounds.
        self.request('Emulation.setDeviceMetricsOverride', {
            'width': width, 'height': height, 'deviceScaleFactor': 1, 'mobile': False,
        }, session_id)
        if url.endswith(('?terms-print', '?ui-print', '?column-print')):
            self.request('Emulation.setEmulatedMedia', {'media': 'print'}, session_id)
        navigation = self.request('Page.navigate', {'url': url}, session_id)
        if navigation.get('errorText'):
            raise RuntimeError(navigation['errorText'])
        return session_id


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--serve', action='store_true', help='Open the printed URL in the local cmux browser')
    args = parser.parse_args()
    results = Queue()
    handler = partial(ChapterHandler, directory=SITE, results=results)
    with ThreadingHTTPServer(('127.0.0.1', 0), handler) as server:
        url = f'http://127.0.0.1:{server.server_port}{CHAPTER}#ch01-s4-p-example-1-2-equation-1'
        if args.serve:
            print(url, flush=True)
            server.serve_forever()
            return
        Thread(target=server.serve_forever, daemon=True).start()
        with TemporaryDirectory() as profile:
            chrome = shutil.which('google-chrome') or shutil.which('chromium')
            if not chrome:
                raise SystemExit('Chrome is required. On macOS use --serve and cmux browser.')
            pages = [url]
            alternate = SITE / 'ko' / CHAPTER.lstrip('/')
            if alternate.is_file() and 'class="study"' in alternate.read_text():
                pages.append(url.replace(CHAPTER, '/ko' + CHAPTER))
            checks = [(page, '1280,900') for page in pages]
            checks.append((f'http://127.0.0.1:{server.server_port}{CHAPTER}?annotations', '1440,900'))
            checks[:0] = [(f'http://127.0.0.1:{server.server_port}{prefix}{SIDE_NOTES_CHAPTER}?{mode}', width)
                          for prefix in ('', '/ko') for mode, width in (
                              ('terms', '1280,900'), ('terms-dark', '390,844'), ('terms-print', '1280,900'))]
            checks += [(page.replace('#', '?inline#'), width) for page in pages for width in ('390,844', '1280,900')]
            checks[:0] = [(page.split('#', 1)[0] + '?chapter-bottom', f'{width},900')
                          for page in pages for width in (320, 390, 1440)]
            checks.insert(0, (f'http://127.0.0.1:{server.server_port}{NO_WORKBOOK_CHAPTER}?chapter-bottom',
                              '1440,900'))
            for path in DRAFT_CHAPTERS:
                checks.append((f'http://127.0.0.1:{server.server_port}{path}?workbook-draft', '390,900'))
            checks.append((f'http://127.0.0.1:{server.server_port}{BOOK_WORKBOOK_CHAPTERS[0]}?chapter-bottom',
                           '390,900'))
            for prefix in ('/ko', ''):
                if not (SITE / (prefix + SIDE_NOTES_CHAPTER).lstrip('/')).is_file():
                    raise SystemExit(f'Build both editions before running the reader smoke: {prefix + SIDE_NOTES_CHAPTER}')
                for width in (390, 768, 1024, 1120, 1280, 1440, 1920):
                    for variant in ('one-note', 'multiple-notes'):
                        checks.append((f'http://127.0.0.1:{server.server_port}{prefix}{SIDE_NOTES_CHAPTER}?{variant}',
                                       f'{width},900'))
                checks.append((f'http://127.0.0.1:{server.server_port}{prefix}{SIDE_NOTES_CHAPTER}?popover-fallback',
                               '1440,900'))
            checks.append((f'http://127.0.0.1:{server.server_port}/ko{SIDE_NOTES_CHAPTER}?table-note', '1440,900'))
            checks.append((f'http://127.0.0.1:{server.server_port}/ko{SIDE_NOTES_CHAPTER}?unplaced-note', '1440,900'))
            checks += [(f'http://127.0.0.1:{server.server_port}{path}?margin-markers', f'{width},900')
                       for path in (CHAPTER, '/ko' + CHAPTER, '/ko/chapter-02/index.html')
                       for width in (1680, 1920, 2560)]
            checks += [(f'http://127.0.0.1:{server.server_port}{prefix}/chapter-{number:02}/index.html?{mode}',
                        f'{width},900')
                       for prefix in ('', '/ko') for number in (1, 2, 16)
                       for mode, width in [('column', width) for width in (390, 900, 1440, 1920)]
                       + [('column-print', 658)]]
            checks += [(page.split('#', 1)[0] + '#chapter-discussion', '1280,900') for page in pages]
            legacy = f'http://127.0.0.1:{server.server_port}/ko{CHAPTER}?question='
            checks += [(legacy + '67#chapter-discussion', f'{width},900')
                       for width in (390, 768, 1024, 1120, 1280, 1440, 1920)]
            checks.append((legacy + '68#chapter-discussion', '1440,900'))
            checks[:0] = [
                (f'http://127.0.0.1:{server.server_port}{path}?glossary-fragment#glossary-part-2',
                 '1280,900')
                for path in GLOSSARY_PAGES
            ]
            checks.append((f'http://127.0.0.1:{server.server_port}/ko/chapter-10/index.html?terms-glossary',
                           '1280,900'))
            checks[:0] = [
                (f'http://127.0.0.1:{server.server_port}{path}?{mode}', width)
                for path in UI_CHAPTERS
                for mode, width in (('ui', '1440,900'), ('ui', '390,844'), ('ui-print', '1440,900'))
            ]
            checks += [(f'http://127.0.0.1:{server.server_port}{path}?ui-pdf', '1440,900')
                       for path in PDF_CHAPTERS]
            for i, (page, width) in enumerate(checks):
                viewport = [int(size) for size in width.split(',')]
                with TemporaryFile() as errors, subprocess.Popen(
                    # Chrome reads CDP on fd 3 and writes it on fd 4. Keep stdout logs off that pipe.
                    ['sh', '-c', 'exec 3<&0 4>&1 1>&2; exec "$@"', 'chrome-pipe', chrome,
                     '--headless', '--disable-gpu', '--disable-dev-shm-usage', '--hide-scrollbars',
                     '--disable-popup-blocking',
                     '--remote-debugging-pipe', f'--user-data-dir={profile}/{i}', 'about:blank'],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors,
                ) as browser:
                    try:
                        pipe = DevToolsPipe(browser)
                        session = pipe.open_page(page, *viewport)
                        report = json.loads(results.get(timeout=45))
                        if report['result'] == 'print-ready':
                            pdf = pipe.request('Page.printToPDF', {
                                'preferCSSPageSize': True, 'transferMode': 'ReturnAsStream',
                            }, session)
                            pipe.request('IO.close', {'handle': pdf['stream']}, session)
                            report = json.loads(results.get(timeout=45))
                    except (Empty, OSError, RuntimeError) as error:
                        errors.seek(0, 2)
                        errors.seek(max(0, errors.tell() - 3000))
                        raise SystemExit(f'Reader smoke could not run: {width} {page}: {error}\n'
                                         f'{errors.read().decode(errors="replace")}')
                    finally:
                        browser.terminate()
                        try:
                            browser.wait(timeout=5)
                        except subprocess.TimeoutExpired:
                            browser.kill()
                    if [report['viewport'], report['viewportHeight']] != viewport:
                        raise SystemExit(f'Reader smoke viewport mismatch: {width} {page}: {report}')
                    if report['result'] != 'passed':
                        raise SystemExit(f'Reader smoke failed: {width} {page}: {report["result"]}')
                print('Reader smoke passed:', width, page, json.dumps(report), flush=True)
        server.shutdown()


if __name__ == '__main__':
    main()
