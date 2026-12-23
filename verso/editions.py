"""Apply seminar order to the navigation of the rendered Verso editions."""
import html
import re
from passages import address_passages
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CHAPTER_RANGE = range(1, 38)
APPENDIX_UNITS = tuple(f"A{i}" for i in range(1, 8))
ALL_UNITS = (*CHAPTER_RANGE, *APPENDIX_UNITS)

PARTS = (
    (1, 13, "IMP와 세 가지 의미론", "Part 1 · IMP and Three Semantics"),
    (14, 29, "함수와 타입", "Part 2 · Functions and Types"),
    (30, 37, "논리 관계와 PCF", "Part 3 · Logical Relations and PCF"),
    ("A1", "A7", "부록 A · IMP 컴파일러와 정적 분석", "Appendix A · IMP Compiler and Static Analysis"),
)
PART_INTROS = (
    (1, "part-1", "Part1Intro", "Part 1 Introduction", "1부 들어가며"),
    (2, "part-2", "Part2Intro", "Part 2 Introduction", "2부 들어가며"),
    (3, "part-3", "Part3Intro", "Part 3 Introduction", "3부 들어가며"),
)
PART_INTRO_BY_PART = {part: (slug, module, en_title, ko_title)
                      for part, slug, module, en_title, ko_title in PART_INTROS}
PART_INTRO_BY_SLUG = {slug: (part, module, en_title, ko_title)
                      for part, slug, module, en_title, ko_title in PART_INTROS}
REFERENCE_CARDS = (
    ("imp-card", "LanguageCard", "IMP Language Card", "IMP 언어 카드"),
    ("machine-card", "MachineCard", "Stack Machine Card", "스택 기계 카드"),
    ("lambda-card", "LambdaCard", "Lambda Language Card", "람다 언어 카드"),
    ("glossary", "Glossary", "Glossary", "영한 용어집"),
)
REFERENCE_CARD_BY_SLUG = {
    slug: (module, en_title, ko_title)
    for slug, module, en_title, ko_title in REFERENCE_CARDS
}
REFERENCES = (
    ("imp-card", "IMP language card"),
    ("machine-card", "Stack machine card"),
    ("lambda-card", "Lambda language card"),
    ("glossary", "Glossary"),
    ("contributions", "Reader contributions"),
)


def is_part_intro(unit):
    return isinstance(unit, str) and unit in PART_INTRO_BY_SLUG


def reading_order(groups):
    order = []
    for part, (*_, chapters) in enumerate(groups, 1):
        intro = PART_INTRO_BY_PART.get(part)
        if intro:
            order.append(intro[0])
        order.extend(chapters)
    return order


def is_appendix(unit):
    return isinstance(unit, str) and bool(re.fullmatch(r"A[1-7]", unit))


def unit_module(unit):
    return f"App{unit}" if is_appendix(unit) else f"Ch{unit:02}"


def unit_tag(unit):
    return f"app-{unit.lower()}" if is_appendix(unit) else f"ch{unit:02}"


def unit_slug(unit):
    return f"appendix-{unit.lower()}" if is_appendix(unit) else f"chapter-{unit:02}"


def unit_session(unit):
    return unit if is_appendix(unit) else f"{unit:02}"


def unit_short(unit):
    return f"A.{unit[1:]}" if is_appendix(unit) else str(unit)


def unit_label_en(unit):
    return f"Appendix A.{unit[1:]}" if is_appendix(unit) else f"Session {unit}"


def unit_label_ko(unit):
    return f"부록 A.{unit[1:]}" if is_appendix(unit) else f"{unit}장"


def units(ko=False):
    for first, last, korean, english in PARTS:
        members = APPENDIX_UNITS if is_appendix(first) else range(first, last + 1)
        yield first, last, korean, english, members


@lru_cache(maxsize=None)
def chapter_slug(n, ko=False):
    # korean_site publishes the current translation under the canonical unit slug.
    if ko:
        return unit_slug(n)
    source = (ROOT / "PLBook" / f"{unit_module(n)}.lean").read_text()
    return re.search(r'^file := "([^"]+)"$', source, re.M)[1]


def titles():
    folder = ROOT / "PLBook"
    result = {}
    for p in folder.glob('Ch*.lean'):
        result[int(p.stem[2:])] = re.search(r'^#doc \(Manual\) "([^"]+)"', p.read_text(), re.M)[1]
    for p in folder.glob('AppA*.lean'):
        result[p.stem[3:]] = re.search(r'^#doc \(Manual\) "([^"]+)"', p.read_text(), re.M)[1]
    return result


def chapter_link(n, ko=False):
    if is_part_intro(n):
        return f'{n}/index.html'
    return f'{chapter_slug(n, ko)}/index.html'


def reader_buttons(page, current, order, names, translated=(), ko_home=False):
    position = order.index(current) if current is not None else -1
    buttons = []
    if position == 0 and is_part_intro(current):
        home_href = 'ko/index.html' if ko_home else 'index.html'
        home_label = '프로그래밍 언어' if ko_home else 'Programming Languages'
        buttons.append(
            f'<a class="local-button active" rel="prev" href="{home_href}">'
            f'<span class="arrow">←</span><span class="where">{home_label}</span></a>'
        )
    for rel, offset in [('prev', -1), ('next', 1)]:
        j = position + offset
        if 0 <= j < len(order):
            n = order[j]
            label = html.escape(names[n]) if is_part_intro(n) else f'{unit_short(n)}. {html.escape(names[n])}'
            where = f'<span class="where">{label}</span>'
            arrow = '<span class="arrow">←</span>' if offset < 0 else '<span class="arrow">→</span>'
            body = arrow + where if offset < 0 else where + arrow
            target = ('ko/' if n in translated else '') + chapter_link(n)
            buttons.append(f'<a class="local-button active" rel="{rel}" href="{target}">{body}</a>')
    return re.sub(r'<nav class="prev-next-buttons">.*?</nav>',
                  lambda _: '<nav class="prev-next-buttons">' + ''.join(buttons) + '</nav>',
                  page, flags=re.S)


def course_nav(groups, names, current, sidebar, reference=None, korean_rows=None):
    blocks = []
    for part, (first, _, korean, label, chapters) in enumerate(groups, 1):
        if korean_rows is not None:
            label = korean if is_appendix(first) else f'{part}부 · {korean}'
        rows = []
        intro = PART_INTRO_BY_PART.get(part)
        if intro:
            intro_slug, _, intro_en, intro_ko = intro
            active = ' aria-current="page"' if current == intro_slug else ''
            if korean_rows is not None:
                rows.append(
                    f'<li class="toc-intro"><a{active} href="ko/{intro_slug}/index.html">'
                    f'<span class="meeting-no">도입</span>'
                    f'<span class="toc-entry-title" lang="ko">{html.escape(intro_ko)}</span></a></li>'
                )
            else:
                rows.append(
                    f'<li class="toc-intro"><a{active} href="{intro_slug}/index.html">'
                    f'<span class="meeting-no">Intro</span>'
                    f'<span class="toc-entry-title">{html.escape(intro_en)}</span></a></li>'
                )
        for n in chapters:
            num_cls = 'meeting-no meeting-no--appendix' if is_appendix(n) else 'meeting-no'
            active = ' aria-current="page"' if current == n else ''
            if korean_rows is not None:
                target = '' if sidebar else f' id="{unit_tag(n)}"'
                href, language, title, status_chip = korean_rows[n]
                badge = ''
                if status_chip:
                    if sidebar:
                        badge = '<small class="toc-lang-badge" lang="en" aria-label="영어 원문">EN</small>'
                    else:
                        badge = f'<span class="toc-status">{html.escape(status_chip)}</span>'
                rows.append(
                    f'<li{target}><a{active} href="{href}">'
                    f'<span class="{num_cls}">{unit_label_ko(n)}</span>'
                    f'<span class="toc-entry-title" lang="{language}">{html.escape(title)}</span>'
                    f'{badge}</a></li>'
                )
                continue
            meeting = unit_label_en(n)
            rows.append(
                f'<li><a{active} href="{chapter_link(n)}">'
                f'<span class="{num_cls}">{meeting}</span>'
                f'<span class="toc-entry-title">{html.escape(names[n])}</span></a></li>'
            )
        listing = '<ul>' + ''.join(rows) + '</ul>'
        if sidebar:
            opened = ' open' if (current in chapters or (intro and current == intro[0])) else ''
            blocks.append(f'<details{opened}><summary>{label}</summary>{listing}</details>')
        else:
            blocks.append(f'<section><h3>{label}</h3>{listing}</section>')
    ref_title = '참조 자료' if korean_rows is not None else 'Reference materials'
    korean_refs = {slug: ko_title for slug, _, _, ko_title in REFERENCE_CARDS}
    korean_refs['contributions'] = '독자 기여'
    links = []
    for slug, label in REFERENCES:
        href = f'{slug}/index.html'
        if korean_rows is not None:
            label = korean_refs[slug]
            if slug == 'contributions' or slug in REFERENCE_CARD_BY_SLUG:
                href = f'ko/{slug}/index.html'
        active = ' aria-current="page"' if slug == reference else ''
        links.append(
            f'<li><a{active} href="{href}">'
            f'<span class="toc-entry-title">{label}</span></a></li>'
        )
    if korean_rows is not None:
        json_badge = (
            '<small class="toc-lang-badge" lang="en">JSON</small>'
            if sidebar
            else '<span class="toc-status" lang="en">JSON</span>'
        )
        links.append(
            f'<li><a href="ko/terms.json">'
            f'<span class="toc-entry-title">용어 데이터와 출처</span>{json_badge}</a></li>'
        )
    listing = '<ul>' + ''.join(links) + '</ul>'
    if sidebar:
        opened = ' open' if reference else ''
        blocks.append(f'<details{opened}><summary>{ref_title}</summary>{listing}</details>')
    else:
        blocks.append(f'<section><h3>{ref_title}</h3>{listing}</section>')
    return '<div class="course-toc">' + ''.join(blocks) + '</div>'


REFERENCE_BLOCK = re.compile(r'<(?P<tag>p|pre)\b(?P<attrs>[^>]*)>(?P<body>.*?)</(?P=tag)>', re.S)


def address_reference_blocks(page, slug):
    if '<main>' not in page or '<section>' not in page:
        return page
    start = page.index('<section>', page.index('<main>'))
    end = page.rindex('</section>', start, page.index('</main>', start)) + len('</section>')
    count = 0

    def tag_block(match):
        nonlocal count
        count += 1
        attrs = match['attrs']
        if 'id=' not in attrs:
            attrs = f'{attrs} id="{slug}-p-{count}"'
        return f'<{match["tag"]}{attrs}>{match["body"]}</{match["tag"]}>'

    body = REFERENCE_BLOCK.sub(tag_block, page[start:end])
    return page[:start] + body + page[end:]


def update_pages(site):
    groups = list(units())
    names = titles()
    for _, slug, _, en_title, _ in PART_INTROS:
        names[slug] = en_title
    order = reading_order(groups)
    chapter_units = [n for *_, chapters in groups for n in chapters]
    by_slug = {chapter_slug(n): n for n in chapter_units}
    for p in [site/'index.html', *site.glob('*/index.html')]:
        s = p.read_text()
        if 'split-toc book' not in s:
            continue
        ch = by_slug.get(p.parent.name)
        part_intro = p.parent.name if is_part_intro(p.parent.name) else None
        current = ch if ch is not None else part_intro
        tag = unit_tag(ch) if ch is not None else p.parent.name
        if current is not None or any(tag == slug for slug, _ in REFERENCES):
            # Verso links to the part tag but leaves its own page heading untagged.
            s = re.sub(r'(<section>\s*)<h1>', rf'\1<h1 id="{tag}">', s, count=1)
        reference = tag if tag in dict(REFERENCES) else None
        # Verso uses a heading div for some releases, so anchor on this book's first table.
        pattern = r'(<div class="split-toc book">(?:(?!<table>).)*?)<table>.*?</table>'
        s, k = re.subn(pattern, lambda m: m[1]+course_nav(groups,names,current,True,reference),s,count=1,flags=re.S)
        if k != 1: raise ValueError(f'Book navigation missing in {p}')
        if p == site/'index.html':
            s, k = re.subn(r'<ol class="section-toc">.*?</ol>',lambda m: course_nav(groups,names,current,False),s,count=1,flags=re.S)
            if k != 1: raise ValueError(f'Root navigation missing in {p}')
        if current is not None or p == site/'index.html':
            s = reader_buttons(s, current, order, names)
        if current is not None:
            # Keep the heading links for the current page first in keyboard and visual order.
            book = r'(<div class="split-toc book">.*?<div class="course-toc">.*?</div>\s*</div>)'
            outline = r'(\s*<div class="split-toc">.*?</table>\s*</div>)'
            s, count = re.subn(book + outline, r'\2\1', s, count=1, flags=re.S)
            if count != 1:
                raise ValueError(f'Page outline missing in {p}')
        if ch is not None:
            s = address_passages(s)
        elif reference in REFERENCE_CARD_BY_SLUG:
            s = address_reference_blocks(s, reference)
        p.write_text(s.replace('<html>', '<html lang="en">', 1))
