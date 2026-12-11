"""Apply seminar order to the navigation of the rendered Verso editions."""
import html
import re
from passages import address_passages
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CHAPTER_RANGE = range(1, 34)
APPENDIX_UNITS = tuple(f"A{i}" for i in range(1, 8))
ALL_UNITS = (*CHAPTER_RANGE, *APPENDIX_UNITS)

PARTS = (
    (1, 13, "IMP와 세 가지 의미론", "Part 1 · IMP and Three Semantics"),
    (14, 26, "함수와 타입", "Part 2 · Functions and Types"),
    (27, 33, "논리 관계와 PCF", "Part 3 · Logical Relations and PCF"),
    ("A1", "A7", "부록 A · IMP 컴파일러와 정적 분석", "Appendix A · IMP Compiler and Static Analysis"),
)
REFERENCES = (
    ("imp-card", "IMP language card"),
    ("machine-card", "Stack machine card"),
    ("lambda-card", "Lambda language card"),
    ("glossary", "Glossary"),
)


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
    parts = [(1, 7, "실행 규칙과 구조적 귀납", "")] if ko else PARTS
    for first, last, korean, english in parts:
        members = APPENDIX_UNITS if is_appendix(first) else range(first, last + 1)
        yield first, last, korean, english, members


@lru_cache(maxsize=None)
def chapter_slug(n, ko=False):
    folder = ROOT / ("PLBook/Ko" if ko else "PLBook")
    source = (folder / f"{unit_module(n)}.lean").read_text()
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
    return f'{chapter_slug(n, ko)}/index.html'


def reader_buttons(page, current, order, names, translated=()):
    position = order.index(current) if current is not None else -1
    buttons = []
    for rel, offset in [('prev', -1), ('next', 1)]:
        j = position + offset
        if 0 <= j < len(order):
            n = order[j]
            where = f'<span class="where">{unit_short(n)}. {html.escape(names[n])}</span>'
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
        for n in chapters:
            if korean_rows is not None:
                target = '' if sidebar else f' id="{unit_tag(n)}"'
                row = korean_rows[n]
                if sidebar and '</a> · ' in row:
                    row = row.split('</a>', 1)[0] + ' <small lang="en" aria-label="영어 원문">EN</small></a>'
                if n == current:
                    row = row.replace('<a ', '<a aria-current="page" ', 1)
                rows.append(f'<li{target}>{row}</li>')
                continue
            meeting = unit_label_en(n)
            active = ' aria-current="page"' if current == n else ''
            rows.append(f'<li><a{active} href="{chapter_link(n)}"><span class="meeting-no">{meeting}</span>'
                        f' · {html.escape(names[n])}</a></li>')
        listing = '<ul>' + ''.join(rows) + '</ul>'
        if sidebar:
            opened = ' open' if current in chapters else ''
            blocks.append(f'<details{opened}><summary>{label}</summary>{listing}</details>')
        else:
            blocks.append(f'<section><h3>{label}</h3>{listing}</section>')
    ref_title = '참조 자료' if korean_rows is not None else 'Reference materials'
    korean_refs = {'imp-card': 'IMP 언어 카드', 'machine-card': '스택 기계 카드',
                   'lambda-card': '람다 언어 카드', 'glossary': '영한 용어집'}
    links = []
    for slug, label in REFERENCES:
        if korean_rows is not None:
            label = korean_refs[slug]
        active = ' aria-current="page"' if slug == reference else ''
        links.append(f'<li><a{active} href="{slug}/index.html">{label}</a></li>')
    listing = '<ul>' + ''.join(links) + '</ul>'
    if sidebar:
        opened = ' open' if reference else ''
        blocks.append(f'<details{opened}><summary>{ref_title}</summary>{listing}</details>')
    else:
        blocks.append(f'<section><h3>{ref_title}</h3>{listing}</section>')
    return '<div class="course-toc">' + ''.join(blocks) + '</div>'


def update_pages(site):
    groups = list(units())
    names = titles()
    order = [n for *_, chapters in groups for n in chapters]
    by_slug = {chapter_slug(n): n for n in order}
    for p in [site/'index.html', *site.glob('*/index.html')]:
        s = p.read_text()
        if 'split-toc book' not in s:
            continue
        ch = by_slug.get(p.parent.name)
        tag = unit_tag(ch) if ch is not None else p.parent.name
        if ch is not None or any(tag == slug for slug, _ in REFERENCES):
            # Verso links to the part tag but leaves its own page heading untagged.
            s = re.sub(r'(<section>\s*)<h1>', rf'\1<h1 id="{tag}">', s, count=1)
        reference = tag if tag in dict(REFERENCES) else None
        # Verso uses a heading div for some releases, so anchor on this book's first table.
        pattern = r'(<div class="split-toc book">(?:(?!<table>).)*?)<table>.*?</table>'
        s, k = re.subn(pattern, lambda m: m[1]+course_nav(groups,names,ch,True,reference),s,count=1,flags=re.S)
        if k != 1: raise ValueError(f'Book navigation missing in {p}')
        if p == site/'index.html':
            s, k = re.subn(r'<ol class="section-toc">.*?</ol>',lambda m: course_nav(groups,names,ch,False),s,count=1,flags=re.S)
            if k != 1: raise ValueError(f'Root navigation missing in {p}')
        if ch is not None or p == site/'index.html':
            s = reader_buttons(s, ch, order, names)
        if ch is not None:
            # Keep the heading links for the current chapter first in keyboard and visual order.
            book = r'(<div class="split-toc book">.*?<div class="course-toc">.*?</div>\s*</div>)'
            outline = r'(\s*<div class="split-toc">.*?</table>\s*</div>)'
            s, count = re.subn(book + outline, r'\2\1', s, count=1, flags=re.S)
            if count != 1:
                raise ValueError(f'Chapter outline missing in {p}')
            s = address_passages(s)
        p.write_text(s.replace('<html>', '<html lang="en">', 1))
