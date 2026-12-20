"""Add chapter discussions to the rendered textbook."""
import html
import json
import os
import re
import shutil
import subprocess
from html.parser import HTMLParser
from editions import is_appendix, unit_label_en, unit_module, unit_session, unit_slug, unit_tag
from lean_playground import validate_playground_url
from polish import polish_page
from review_index import chapter_credits, chapter_open_notes, chapter_reviews
from pathlib import Path
from urllib.parse import urlencode

ROOT = Path(__file__).resolve().parent
THREADS = json.loads((ROOT / "static/study-threads.json").read_text())
LAB_REVISION = "d435b67527d49b5f9afb01ea7a48eca454ed5b4b"
LAB_MAX_SESSION = 6
LAB_REPO = "https://github.com/Maokami/pl-semantics-labs"
REPO = "https://github.com/Maokami/programming-languages"
WORKBOOK_BOOK = "programming-languages"
WORKBOOK_EXERCISE = "workbook"
WORKBOOK_EDITOR = "https://plbook-lean.duckdns.org/"
WORKBOOK_PROJECT = "PLBook"
WORKBOOK_FALLBACK_PROJECT = "lean-v4.35.0"
WORKBOOK_SOURCE_DIR = ROOT / "workbooks"


def reader_intake_config():
    endpoint = os.environ.get('READER_INTAKE_ENDPOINT', '')
    sitekey = os.environ.get('READER_INTAKE_SITEKEY', '')
    if not endpoint or not sitekey:
        return None
    if not re.fullmatch(r'https://pl-reader-intake\.[a-z0-9-]+\.workers\.dev/submit', endpoint):
        raise ValueError('Invalid reader intake Worker URL')
    if not re.fullmatch(r'[A-Za-z0-9_-]{10,100}', sitekey):
        raise ValueError('Invalid reader intake Turnstile site key')
    return endpoint, sitekey


class ReaderLocations(HTMLParser):
    def __init__(self):
        super().__init__()
        self.anchors = []

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if attrs.get('id') and (tag in ('h1', 'h2', 'h3') or 'data-passage' in attrs):
            self.anchors.append(attrs['id'])


def unit_discussion_tag(unit):
    return unit_label_en(unit) if is_appendix(unit) else f'Session {unit:02}'


def has_lab_workbook(unit):
    return not is_appendix(unit) and 1 <= unit <= LAB_MAX_SESSION


def workbook_descriptor(number, ko, *, editor=None, project=None):
    if not has_lab_workbook(number):
        raise ValueError(f'Workbook descriptor requested for non-lab unit: {number!r}')
    raw_editor = editor if editor is not None else os.environ.get('LEAN_PLAYGROUND_URL', '')
    normalized_editor = validate_playground_url(raw_editor) if (raw_editor and raw_editor.strip()) else validate_playground_url(WORKBOOK_EDITOR)
    raw_project = project if project is not None else os.environ.get('LEAN_PLAYGROUND_PROJECT', '')
    resolved_project = raw_project.strip() if (raw_project and raw_project.strip()) else WORKBOOK_PROJECT
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,127}', resolved_project):
        raise ValueError(f'Invalid workbook project name: {resolved_project!r}')
    session = f'{number:02}'
    return {
        'book': WORKBOOK_BOOK,
        'edition': 'ko' if ko else 'en',
        'chapter': f'session-{session}',
        'exercise': WORKBOOK_EXERCISE,
        'revision': LAB_REVISION,
        'starter': f'./session-{session}.lean',
        'editor': normalized_editor + '/',
        'project': resolved_project,
        'fallbackProject': WORKBOOK_FALLBACK_PROJECT,
    }


def write_workbooks(site, *, source_dir=None, editor=None, project=None):
    src = Path(source_dir) if source_dir is not None else WORKBOOK_SOURCE_DIR
    dest = Path(site) / 'workbooks'
    dest.mkdir(parents=True, exist_ok=True)
    for number in range(1, LAB_MAX_SESSION + 1):
        session = f'{number:02}'
        starter_name = f'session-{session}.lean'
        starter_src = src / starter_name
        if not starter_src.is_file():
            raise FileNotFoundError(f'Missing workbook starter file: {starter_src}')
        shutil.copyfile(starter_src, dest / starter_name)
        for ko in (False, True):
            edition = 'ko' if ko else 'en'
            descriptor = workbook_descriptor(number, ko, editor=editor, project=project)
            (dest / f'session-{session}-{edition}.json').write_text(
                json.dumps(descriptor, indent=2) + '\n', encoding='utf-8'
            )


def practice(number, ko):
    if not has_lab_workbook(number):
        return ''
    session = f'{number:02}'
    edition = 'ko' if ko else 'en'
    prefix = '../../' if ko else '../'
    descriptor = f'{prefix}workbooks/session-{session}-{edition}.json'
    sheet = f'Exercises/Session{session}.lean'
    return f"""<div class="lean-lab" data-session="{session}" data-revision="{LAB_REVISION}">
<h3>{'Lean 실습' if ko else 'Lean workbook'}</h3>
<div data-workbook-descriptor="{descriptor}"></div>
<p class="lab-source-link"><a class="lab-source" href="{LAB_REPO}/blob/{LAB_REVISION}/{sheet}" target="_blank" rel="noopener noreferrer">{'실습 원본 ↗' if ko else 'Workbook source ↗'}</a></p></div>"""


def reading_materials(page, number, ko):
    # Verso's four unnumbered chapter sections are siblings. Keep their tags and
    # passage IDs intact when pairing an exercise with its solutions.
    labels = (('연습문제', '해답과 더 읽을거리', '세미나 읽기', '출처와 형식화') if ko else
              ('Exercises', 'Solutions and Further Reading', 'Reading for the Seminar', 'Sources and Formalization'))
    kinds = dict(zip(labels, ('exercises', 'solutions', 'seminar', 'sources')))
    pattern = r'<section>\s*(<h2 id="[^"]+">\s*(' + '|'.join(map(re.escape, labels)) + r')<span class="permalink-widget.*?</h2>)(.*?)</section>'
    sections = list(re.finditer(pattern, page, re.S))
    if len(sections) != 4 or any(page[a.end():b.start()].strip() for a, b in zip(sections, sections[1:])):
        raise ValueError(f'Unexpected supplementary sections in chapter {number}')
    rendered = {}
    tag = unit_discussion_tag(number)
    for match in sections:
        heading, label, body = match.groups()
        kind = kinds[label]
        if kind == 'exercises':
            body += practice(number, ko)
        elif kind == 'seminar':
            query = urlencode({'discussions_q': f'category:"Q&A" is:unanswered "{tag}"'})
            briefs = urlencode({'q': f'is:issue label:"seminar agenda" "{tag}"'})
            body += (f'<p class="seminar-links"><a href="{REPO}/discussions?{query}">'
                     f'{"답변을 기다리는 질문" if ko else "Unanswered questions"}</a> · '
                     f'<a href="{REPO}/issues?{briefs}">{"모임 안건" if ko else "Meeting briefs"}</a></p>')
        opened = ' open' if kind == 'exercises' else ''
        rendered[label] = (f'<section><details class="chapter-appendix" data-kind="{kind}"{opened}>'
                           f'<summary>{heading}</summary>{body}</details></section>')
    page = page[:sections[0].start()] + '\n'.join(rendered[label] for label in labels) + page[sections[-1].end():]
    # The chapter sidebar lists the same four rows.
    rows = re.compile(r'<tr class="unnumbered">(?:(?!</tr>).)*?>(%s)</a></td></tr>' % '|'.join(map(re.escape, labels)), re.S)
    matches = list(rows.finditer(page))
    if len(matches) == 4 and not any(page[a.end():b.start()].strip() for a, b in zip(matches, matches[1:])):
        by_label = {m[1]: m[0] for m in matches}
        page = page[:matches[0].start()] + ''.join(by_label[label] for label in labels) + page[matches[-1].end():]
    return page


def chapter_tools(number, title, revision, reviews, ko, thread_title, intake):
    def label(en, kr):
        return kr if ko else en

    session = unit_session(number)
    slug = unit_slug(number)
    tag = unit_discussion_tag(number)
    thread = THREADS.get(str(number))
    # The deployed reader-intake Worker currently validates numeric chapters (01-38) only.
    unit_intake = None if is_appendix(number) else intake

    def url(path, **fields):
        return html.escape(f'{REPO}/{path}?' + urlencode(fields), quote=True)

    discussion = f'{REPO}/discussions/{thread}' if thread else url('discussions', discussions_q=tag)
    ask = url('discussions/new', category='q-a', title=f'[{tag}] ')
    questions = url('discussions', discussions_q=f'category:"Q&A" "{tag}"')
    issue_body = f'Chapter: {title}\nRevision: {revision}\n\nCurrent text or section:\n\nSuggested change and reason:\n'
    issue = url('issues/new', title=f'[{tag}] ', template='correction.md', body=issue_body)
    corrections = url('issues', q=f'is:issue label:"textbook feedback" "[{tag}]"')
    proposals = url('pulls', q=f'is:pr label:"reader proposal" "{tag}"')
    source = f'/{revision}/verso/PLBook/{"Translations/" if ko else ""}{unit_module(number)}.lean'
    workbook_assets = (
        '<link rel="stylesheet" href="static/workbook-views.css">'
        '<script type="module" src="static/workbook-views.mjs"></script>'
        if has_lab_workbook(number) else ''
    )
    intake_attrs = f' data-intake-endpoint="{unit_intake[0]}" data-intake-sitekey="{unit_intake[1]}"' if unit_intake else ''

    def compose(mode, text, href):
        if unit_intake:
            return f'<button type="button" data-compose="{mode}">{text}</button>'
        return f'<a data-compose="{mode}" href="{href}">{text}</a>'

    return f"""<aside class="study" lang="{label('en','ko')}" data-session="{session}" data-slug="{slug}" data-tag="{tag}" data-thread="{thread or ''}" data-revision="{revision}" data-english-title="{html.escape(thread_title, quote=True)}" aria-labelledby="study-together"{intake_attrs}>
<h2 id="study-together" tabindex="-1">{label('Questions and feedback','질문과 의견')}</h2>
<div class="study-actions">{compose('question', label('Ask a question','질문하기'), ask)}
{compose('correction', label('Suggest a correction','정정 제안'), issue)}
<button type="button" class="passage-picker">{label('Choose a passage','문단 선택')}</button></div>
<details class="discussion-panel"><summary>{label('Reader questions and discussion','독자 질문과 토론')}</summary>
<div class="chapter-questions"><div class="questions-heading"><h3>{label('Questions from readers','독자 질문')}</h3><button type="button" class="refresh-questions" hidden>{label('Refresh','새로고침')}</button></div>
<div class="question-feed" aria-live="polite"></div><a href="{questions}">{label('All chapter questions','이 장의 질문 전체')}</a></div>
<div class="comments" id="chapter-discussion" tabindex="-1"><h3>{label('Chapter discussion','장 토론')}</h3>
<p class="discussion-help"><a href="{discussion}">{label('Reply on GitHub','GitHub에서 댓글 쓰기')}</a></p>
<div class="giscus"></div></div></details>
<details class="saved" hidden><summary>{label('Saved passages','저장한 문단')}</summary><div></div></details>
<details class="feedback-progress"><summary>{label('Feedback and chapter history','의견과 원고 이력')}</summary>
{reviews}<div class="correction-feed" aria-live="polite"></div>
<p><a href="{corrections}">{label('All chapter feedback','이 장의 의견 전체')}</a> · <a href="{proposals}">{label('Chapter review decisions','검토 결과')}</a></p>
<p><a class="source-revision" href="{REPO}/blob{source}">{label('Manuscript','원고')} {revision[:7]}</a> · <a href="{REPO}/commits{source}">{label('Chapter history','원고 변경 이력')}</a> · <a lang="ko" href="{REPO}/blob/main/docs/feedback-maintenance.ko.md">정정 검토 안내</a></p></details>
<a class="reader-guide" lang="ko" href="{REPO}/blob/main/docs/reader-guide.ko.md">스터디 이용 안내</a>
</aside><link rel="stylesheet" href="static/composer.css"><script defer src="static/study-math.js"></script><script defer src="static/composer.js?rev={revision}"></script>{workbook_assets}<script defer src="static/study.js?rev={revision}"></script>"""


def finish_chapters(site, names):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    intake = reader_intake_config()
    for number, title in names.items():
        slug = f'{unit_slug(number)}/index.html'
        tag = unit_tag(number)
        english = (site / slug).read_text()
        heading = re.search(rf'<h1 id="{re.escape(tag)}">\s*(.*?)<span class="permalink-widget', english, re.S)
        thread_title = html.unescape(heading[1].strip())
        for ko, path in ((False, site / slug), (True, site / 'ko' / slug)):
            if not path.exists():
                continue
            page = path.read_text()
            if '<main>' not in page:  # A stale translation has a redirect notice.
                continue
            page, reviews = chapter_reviews(page, number, ko, inject_credits=False)
            page = reading_materials(page, number, ko)
            page = polish_page(page, is_chapter=True)
            page = chapter_credits(page, number, ko)
            page = chapter_open_notes(page, number, ko)
            i = page.index('</nav>', page.rindex('<nav class="prev-next-buttons">')) + len('</nav>')
            locations = ReaderLocations()
            locations.feed(page[page.index('<main>'):page.index('</main>')])
            path.with_name('reader-location.json').write_text(
                json.dumps({'revision': revision, 'anchors': locations.anchors}) + '\n', encoding='utf-8')
            panel = chapter_tools(number, title, revision, reviews, ko, thread_title, intake)
            path.write_text(page[:i] + panel + page[i:])
    write_workbooks(site)
