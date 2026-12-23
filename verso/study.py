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
# Bump the chapter workbook revision when changing a published starter.
BOOK_WORKBOOK_REVISION = "1"
LAB_REPO = "https://github.com/Maokami/pl-semantics-labs"
REPO = "https://github.com/Maokami/programming-languages"
WORKBOOK_BOOK = "programming-languages"
WORKBOOK_EXERCISE = "workbook"
WORKBOOK_EDITOR = "https://plbook-lean.duckdns.org/"
WORKBOOK_PROJECT = "PLBook"
WORKBOOK_FALLBACK_PROJECT = "lean-v4.35.0"
WORKBOOK_SOURCE_DIR = ROOT / "workbooks"
WORKBOOK_GOALS = {
    1: ('Build evaluation derivations for arithmetic expressions.',
        '산술식의 평가 유도 트리를 만든다.'),
    2: ('Find and justify the intermediate state between two assignments.',
        '두 대입 사이의 중간 상태를 찾고 실행을 증명한다.'),
    3: ('Prove why two terminating executions agree.',
        '종료하는 두 실행의 최종 상태가 같은 이유를 증명한다.'),
    4: ('Construct small-step paths and reason about divergence.',
        '소단계 실행 경로를 구성하고 발산을 증명한다.'),
    5: ('Prove agreement between big-step and small-step semantics.',
        '대단계와 소단계 의미론이 일치함을 증명한다.'),
    6: ('Prove program equivalences and lift them through command contexts.',
        '프로그램의 동치를 증명하고 명령 문맥으로 확장한다.'),
    7: ('Compute command meanings and prove monotonicity of sequencing.',
        '명령의 표시를 계산하고 순차 합성의 단조성을 증명한다.'),
    8: ('Compute finite loop approximations and use continuity and leastness.',
        '반복문의 유한 근사열을 계산하고 연속성과 최소성을 적용한다.'),
    9: ('Translate between big-step executions and denotational results.',
        '대단계 실행과 표시 의미론의 결과를 서로 변환한다.'),
    10: ('Prove validity of Hoare triples and calculate weakest liberal preconditions for assignments and sequences.',
         '대입과 순차 합성의 Hoare 삼중항이 타당함을 증명하고 최약 자유 사전 조건을 계산한다.'),
    11: ('Generate and discharge verification conditions using a loop invariant.',
         '루프 불변식으로 검증 조건을 생성하고 증명한다.'),
    12: ('Use a decreasing variant to prove termination and total correctness.',
         '감소하는 변량으로 종료와 전체 정확성을 증명한다.'),
    16: ('Follow CEK transitions with closures and continuations, then use determinacy.',
         '클로저와 연속을 사용하는 CEK 기계의 전이를 구성하고 결정성을 적용한다.'),
    17: ('Use inversion of typing and canonical forms, then apply type safety to a path.',
         '타입 판단의 역전과 정준형을 사용하고 실행 경로에 타입 안전성을 적용한다.'),
    18: ('Extend a typing context by weakening and use the substitution lemma for closed terms.',
         '약화로 타입 문맥을 확장하고 타입 보존 항 치환 보조정리를 닫힌 항에 적용한다.'),
    19: ('Use the canonical form of a function value to justify progress, then combine preservation and progress.',
         '함수 값의 정준형으로 진행을 보이고 보존과 진행을 결합한다.'),
    20: ('Use canonical forms for product and sum types to justify projection and case steps, then type a substituted branch.',
         '곱 타입의 사영과 합 타입의 case 항 평가를 정준형으로 보이고 치환한 가지의 타입을 증명한다.'),
    22: ('Run an occurs check, validate a unifier, and use soundness and completeness of unification.',
         '출현 검사를 하고 단일화자를 확인한 뒤 단일화의 건전성과 완전성을 적용한다.'),
    24: ('Use contravariant domains and covariant codomains, then compose algorithmic subtyping judgments.',
         '반변인 정의역과 공변인 공역의 규칙을 적용하고 알고리즘적 서브타이핑 판단을 합성한다.'),
    29: ('Use a store typing invariant to combine multi-step preservation and progress into type safety.',
         '저장소 타입 불변식으로 여러 걸음에 걸친 보존과 진행을 결합해 타입 안전성을 보인다.'),
    31: ('Relate two counter implementations and prove representation independence for typed clients.',
         '논리 관계로 두 카운터 구현을 연결하고 타입이 있는 클라이언트의 표현 독립성을 증명한다.'),
    32: ('Prove fold uniqueness and fusion, then use uniqueness of homomorphisms from an initial algebra.',
         '접기의 유일성과 접기 융합을 증명한 뒤 초기 대수에서 나가는 준동형의 유일성을 적용한다.'),
}
BOOK_WORKBOOK_CHAPTERS = tuple(number for number in WORKBOOK_GOALS if number > LAB_MAX_SESSION)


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
    return unit in WORKBOOK_GOALS


def workbook_stem(number):
    prefix = 'session' if number <= LAB_MAX_SESSION else 'chapter'
    return f'{prefix}-{number:02}'


def workbook_revision(number):
    return LAB_REVISION if number <= LAB_MAX_SESSION else BOOK_WORKBOOK_REVISION


def workbook_descriptor(number, ko, *, editor=None, project=None):
    if not has_lab_workbook(number):
        raise ValueError(f'Workbook descriptor requested for non-lab unit: {number!r}')
    raw_editor = editor if editor is not None else os.environ.get('LEAN_PLAYGROUND_URL', '')
    normalized_editor = validate_playground_url(raw_editor) if (raw_editor and raw_editor.strip()) else validate_playground_url(WORKBOOK_EDITOR)
    raw_project = project if project is not None else os.environ.get('LEAN_PLAYGROUND_PROJECT', '')
    resolved_project = raw_project.strip() if (raw_project and raw_project.strip()) else WORKBOOK_PROJECT
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,127}', resolved_project):
        raise ValueError(f'Invalid workbook project name: {resolved_project!r}')
    stem = workbook_stem(number)
    return {
        'book': WORKBOOK_BOOK,
        'edition': 'ko' if ko else 'en',
        'chapter': stem,
        'exercise': WORKBOOK_EXERCISE,
        'revision': workbook_revision(number),
        'starter': f'./{stem}.lean',
        'editor': normalized_editor + '/',
        'project': resolved_project,
        **({'fallbackProject': WORKBOOK_FALLBACK_PROJECT} if number <= LAB_MAX_SESSION else {}),
    }


def write_workbooks(site, *, source_dir=None, editor=None, project=None):
    src = Path(source_dir) if source_dir is not None else WORKBOOK_SOURCE_DIR
    dest = Path(site) / 'workbooks'
    dest.mkdir(parents=True, exist_ok=True)
    for number in WORKBOOK_GOALS:
        stem = workbook_stem(number)
        starter_name = f'{stem}.lean'
        starter_src = src / starter_name
        if not starter_src.is_file():
            raise FileNotFoundError(f'Missing workbook starter file: {starter_src}')
        shutil.copyfile(starter_src, dest / starter_name)
        for ko in (False, True):
            edition = 'ko' if ko else 'en'
            descriptor = workbook_descriptor(number, ko, editor=editor, project=project)
            (dest / f'{stem}-{edition}.json').write_text(
                json.dumps(descriptor, indent=2) + '\n', encoding='utf-8'
            )


def practice(number, ko):
    if not has_lab_workbook(number):
        return ''
    session = f'{number:02}'
    edition = 'ko' if ko else 'en'
    prefix = '../../' if ko else '../'
    stem = workbook_stem(number)
    descriptor = f'{prefix}workbooks/{stem}-{edition}.json'
    source = (
        f'{LAB_REPO}/blob/{LAB_REVISION}/Exercises/Session{session}.lean'
        if number <= LAB_MAX_SESSION else f'workbooks/{stem}.lean'
    )
    goal = WORKBOOK_GOALS[number][ko]
    return f"""<div class="lean-lab" data-session="{session}" data-revision="{workbook_revision(number)}">
<div data-workbook-descriptor="{descriptor}">
<div class="workbook-intro"><div>
<h3>{'Lean 실습' if ko else 'Lean practice'}</h3>
<p>{goal}</p></div>
<div class="workbook-launch"><a href="{source}" target="_blank" rel="noopener noreferrer">{'원본 보기 ↗' if ko else 'View source ↗'}</a></div>
</div></div></div>"""


def appendix_preview(kind, body, ko):
    labels = re.findall(r'<p\b[^>]*>\s*'
                        r'(?:<span id="[^"]+" data-current-passage="[^"]+"></span>\s*)*'
                        r'<strong>([^<]+)</strong>', body)
    preview = []
    if kind == 'solutions':
        answers = {match[1] for label in labels if (
            match := re.fullmatch(r'(?:Exercise |연습문제 )?((?:A\.)?\d+(?:\.\d+)+)[.:]', label)
        )}
        if answers:
            count = len(answers)
            preview.append(f'해답 {count}개' if ko else f'{count} solution' + ('s' if count != 1 else ''))
        if any(label.startswith('더 읽을거리' if ko else 'Further reading') for label in labels):
            preview.append('더 읽을거리' if ko else 'Further reading')
    elif kind == 'seminar':
        agenda = [match for label in labels if (
            match := re.fullmatch(r'(.+?) · (\d+)\s*(?:minutes?|분)\.', label)
        )]
        if agenda:
            minutes = sum(int(match[2]) for match in agenda)
            preview.append(f'{minutes}분' if ko else f'{minutes} min')
        preparation = '세미나 전 준비:' if ko else 'Before seminar:'
        discussion = '토론 질문:' if ko else 'Discussion question:'
        if preparation in labels:
            preview.append('세미나 전 준비' if ko else 'Preparation')
        if discussion in labels:
            preview.append('토론 질문' if ko else 'Discussion question')
        if agenda and len(preview) == 1:
            preview.append(agenda[min(1, len(agenda) - 1)][1])
    elif kind == 'sources':
        first_paragraph = body.split('</p>', 1)[0]
        if '<em>' in first_paragraph or re.search(r'href="(?:https?://|[^"]*#(?:imp|lambda|machine)-sources)', body):
            preview.append('참고 문헌' if ko else 'References')
        modules = sorted(set(re.findall(r'href="lean/([A-Za-z0-9_-]+)\.html#', body)))
        if modules:
            preview.append(f'Lean · {modules[0]}' if len(modules) == 1 else (
                f'Lean 모듈 {len(modules)}개' if ko else f'{len(modules)} Lean modules'))
        elif ('종이 증명만' if ko else 'Paper proof only') in body:
            preview.append('종이 증명' if ko else 'Paper proofs')
    return f'<span class="appendix-preview">{html.escape(" · ".join(preview))}</span>' if preview else ''


def chapter_pager(nav, ko):
    labels = {'prev': '← 이전 읽기' if ko else '← Previous', 'next': '다음 읽기 →' if ko else 'Next →'}

    def direction(match):
        anchor, rel, title = match.groups()
        return f'{anchor}<span class="pager-direction">{labels[rel]}</span>{title}</a>'

    nav = re.sub(r'(<a [^>]*rel="(prev|next)"[^>]*>)(?:<span class="arrow">[^<]+</span>)?'
                 r'(<span class="where">[^<]+</span>)(?:<span class="arrow">[^<]+</span>)?</a>',
                 direction, nav)
    name = '읽기 이동' if ko else 'Reading navigation'
    return nav.replace('class="prev-next-buttons"', f'class="prev-next-buttons chapter-pager" aria-label="{name}"', 1)


def reading_materials(page, number, ko):
    # Verso's unnumbered chapter sections are siblings. Keep their tags and
    # passage IDs intact when pairing an exercise with its solutions.
    labels = (('연습문제', '해답과 더 읽을거리', '세미나 읽기', '출처와 형식화') if ko else
              ('Exercises', 'Solutions and Further Reading', 'Reading for the Seminar', 'Sources and Formalization'))
    kinds = dict(zip(labels, ('exercises', 'solutions', 'seminar', 'sources')))
    pattern = r'<section>\s*(<h2 id="[^"]+">\s*(' + '|'.join(map(re.escape, labels)) + r')<span class="permalink-widget.*?</h2>)(.*?)</section>'
    sections = list(re.finditer(pattern, page, re.S))
    present = {match[2] for match in sections}
    required = {label for label, kind in kinds.items() if kind != 'seminar'}
    if (not required <= present or len(sections) != len(present)
            or any(page[a.end():b.start()].strip() for a, b in zip(sections, sections[1:]))):
        raise ValueError(f'Unexpected supplementary sections in chapter {number}')
    labels = tuple(label for label in labels if label in present)
    rendered = {}
    tag = unit_discussion_tag(number)
    for match in sections:
        heading, label, body = match.groups()
        kind = kinds[label]
        preview = appendix_preview(kind, body, ko)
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
                           f'<summary>{heading}{preview}</summary>{body}</details></section>')
    page = page[:sections[0].start()] + '\n'.join(rendered[label] for label in labels) + page[sections[-1].end():]
    # The chapter sidebar lists the same rows.
    rows = re.compile(r'<tr class="unnumbered">(?:(?!</tr>).)*?>(%s)</a></td></tr>' % '|'.join(map(re.escape, labels)), re.S)
    matches = list(rows.finditer(page))
    if (len(matches) == len(labels) and {match[1] for match in matches} == present
            and not any(page[a.end():b.start()].strip() for a, b in zip(matches, matches[1:]))):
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
    chapter_url = f'https://maokami.github.io/programming-languages/{"ko/" if ko else ""}{slug}/#{unit_tag(number)}'

    def issue_url(mode, prompt):
        body = (f'{prompt}\n\n{chapter_url}\n\nSession: {session}\n\n'
                f'Chapter: {title}\n\nEdition: {"ko" if ko else "en"}\n\nRevision: {revision}\n\nKind: {mode}\n')
        return url('issues/new', title=f'[{tag}] ', template=f'{mode}.md', body=body)

    ask = issue_url('question', label('What would you like to ask?', '무엇이 궁금한가요?'))
    issue = issue_url('correction', label('Current wording and suggested change:', '현재 문구와 제안하는 수정:'))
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
        return f'<a data-compose="{mode}" href="{href}">{text}</a>'

    return f"""<aside class="study" lang="{label('en','ko')}" data-session="{session}" data-slug="{slug}" data-tag="{tag}" data-thread="{thread or ''}" data-revision="{revision}" data-english-title="{html.escape(thread_title, quote=True)}" aria-labelledby="study-together"{intake_attrs}>
<h2 id="study-together" tabindex="-1">{label('Questions and feedback','질문과 의견')}</h2>
<div class="study-actions">{compose('question', label('Ask a question','질문 남기기'), ask)}
{compose('correction', label('Suggest a correction','정정 제안'), issue)}
<button type="button" class="passage-picker" hidden>{label('Choose a passage','문단 선택')}</button></div>
<div id="chapter-discussion" tabindex="-1"><!-- approved-reader-questions -->
<details class="discussion-panel"><summary>{label('Chapter discussion','장 토론')}</summary>
<div class="comments"><p class="discussion-help"><a href="{discussion}">{label('Comment on the chapter discussion ↗','장 토론에 댓글 쓰기 ↗')}</a></p>
<div class="giscus"></div></div></details></div>
<details class="saved" hidden><summary>{label('Saved passages','저장한 문단')}</summary><div></div></details>
<div class="study-meta"><details class="feedback-progress"><summary>{label('Manuscript history','원고 이력')}</summary>
{reviews}
<p><a href="{corrections}">{label('All chapter feedback','이 장의 의견 전체')}</a> · <a href="{proposals}">{label('Chapter review decisions','검토 결과')}</a></p>
<p><a class="source-revision" href="{REPO}/blob{source}">{label('Manuscript','원고')} {revision[:7]}</a> · <a href="{REPO}/commits{source}">{label('Chapter history','원고 변경 이력')}</a> · <a lang="ko" href="{REPO}/blob/main/docs/feedback-maintenance.ko.md">정정 검토 안내</a></p></details>
<a class="reader-guide" lang="ko" href="{REPO}/blob/main/docs/reader-guide.ko.md">스터디 이용 안내</a></div>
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
            start = page.rindex('<nav class="prev-next-buttons">')
            end = page.index('</nav>', start) + len('</nav>')
            locations = ReaderLocations()
            locations.feed(page[page.index('<main>'):page.index('</main>')])
            path.with_name('reader-location.json').write_text(
                json.dumps({'revision': revision, 'anchors': locations.anchors}) + '\n', encoding='utf-8')
            panel = chapter_tools(number, title, revision, reviews, ko, thread_title, intake)
            pager = chapter_pager(page[start:end], ko)
            path.write_text(chapter_open_notes(page[:start] + panel + pager + page[end:], number, ko))
    write_workbooks(site)
