"""Render synchronized Verso manuscripts with the same passage addresses in both editions."""
from html import escape, unescape
import json
import re
import subprocess

from editions import (
    ALL_UNITS,
    CHAPTER_RANGE,
    PART_INTROS,
    REFERENCE_CARDS,
    course_nav,
    is_appendix,
    reader_buttons,
    reading_order,
    unit_label_ko,
    unit_module,
    unit_slug,
    unit_tag,
    units,
)
from translation import (
    ROOT,
    chapter_paths,
    state,
    terms,
    verify,
    verify_part_intro,
    verify_reference_card,
)

BLOCK = re.compile(r'<(?P<tag>p|pre)\b(?P<attrs>[^>]*)>(?P<body>.*?)</(?P=tag)>', re.S)
HEADING = re.compile(r'<h[123](?: id="[^"]*")?>\s*(.*?)<span class="permalink-widget', re.S)
REFERENCE_LINK = re.compile(r'href="(' + '|'.join(re.escape(slug) for slug, *_ in REFERENCE_CARDS) + r')/')


def manuscript(page):
    start = page.index('<section>', page.index('<main>'))
    end = page.rindex('</section>', start, page.index('</main>', start))
    return start, end + len('</section>')


def korean_shell(page, previous_base, new_base):
    page = page.replace('<html lang="en">', '<html lang="ko">')
    page = page.replace(f'<base href="{previous_base}">', f'<base href="{new_base}">')
    page = page.replace('Programming Languages</h1>', '프로그래밍 언어</h1>').replace('>Table of Contents<', '>차례<')
    # The upstream full-text index contains the English manuscript only.
    page = re.sub(r'<script[^>]+src="-verso-search/(?:elasticlunr.min|fuzzysort.min|searchIndex|search-config|search-init)\.js"></script>', '', page)
    form = ('<form class="korean-search" action="ko/index.html#book-search" role="search">'
            '<input type="search" name="q" required aria-label="한국어판 검색" placeholder="교재 검색">'
            '<button type="submit">검색</button></form>')
    page = page.replace('</header>', form + '</header>', 1)
    return re.sub(r'href=""(?= class="(?:header-title|toc-title)")', 'href="ko/index.html"', page)


def localize_appendix_links(page, available):
    return re.sub(r'href="appendix-(a[1-7])/', lambda m: f'href="ko/appendix-{m[1]}/'
                  if m[1].upper() in available else m[0], page)


def localize_card_links(page, available):
    return REFERENCE_LINK.sub(lambda m: f'href="ko/{m[1]}/' if m[1] in available else m[0], page)


def localize_reference_pager(page, label_map):
    def replace_nav(match):
        nav = match[0]
        for en_title, ko_title in label_map.items():
            en_esc, ko_esc = escape(en_title, quote=True), escape(ko_title, quote=True)
            nav = nav.replace(f'title="{en_esc}"', f'title="{ko_esc}"')
            nav = nav.replace(f'<span class="where">{escape(en_title)}</span>',
                              f'<span class="where">{escape(ko_title)}</span>')
        return nav

    return re.sub(r'<nav class="prev-next-buttons">.*?</nav>', replace_nav, page, flags=re.S)


def localized_page(en, ko, number, available):
    start, end = manuscript(en)
    left, right = manuscript(ko)
    original, translated = en[start:end], ko[left:right]
    english_blocks = list(BLOCK.finditer(original))
    if len(english_blocks) != len(list(BLOCK.finditer(translated))):
        raise ValueError(f'Chapter {number}: paragraph alignment failed')
    blocks = iter(english_blocks)
    def align(match):
        reference = next(blocks)
        if reference['tag'] != match['tag']:
            raise ValueError(f'Chapter {number}: mismatched paragraph kind')
        aliases = ''.join(re.findall(r'<span id="[^"]+" data-current-passage="[^"]+"></span>', reference['body']))
        return f'<{match["tag"]}{reference["attrs"]}>{aliases}{match["body"]}</{match["tag"]}>'
    translated = BLOCK.sub(align, translated)
    slug = unit_slug(number)
    tag = unit_tag(number)
    module = unit_module(number)
    translated = translated.replace('<h1>', f'<h1 id="{tag}">', 1)
    shell = en[:start] + '⟪chapter⟫' + en[end:]
    eng_heads, ko_heads = HEADING.findall(original), HEADING.findall(translated)
    if len(eng_heads) != len(ko_heads):
        raise ValueError(f'Chapter {number}: heading alignment failed')
    for old, new in zip(eng_heads, ko_heads):
        # Verso's sidebar and page title omit the section number.
        a, b = [re.sub(r'^\d+(?:\.\d+)*\.\s*', '', s.strip()) for s in (old, new)]
        shell = shell.replace('>' + a + '<', '>' + b + '<')
    page = shell.replace('⟪chapter⟫', translated)
    page = korean_shell(page, './../', '../../')
    page = page.replace(f'/verso/PLBook/{module}.lean', f'/verso/PLBook/Translations/{module}.lean')
    page = re.sub(r'href="find/\?domain=Verso.Genre.Manual.section&amp;name=((?:ch\d+|app-a\d+|part-[123])[-\w]*)"',
                  lambda m: f'href="{slug}/#{m[1]}"', page)
    page = re.sub(r'href="chapter-(\d\d)/', lambda m: f'href="ko/chapter-{m[1]}/'
                  if int(m[1]) in available else m[0], page)
    page = localize_appendix_links(page, available)
    page = localize_card_links(page, available)
    return re.sub(r'href="(part-[123])/', lambda m: f'href="ko/{m[1]}/', page)


def _localized_supplement(en, ko, slug, module, available, tag_pattern):
    start, end = manuscript(en)
    left, right = manuscript(ko)
    original, translated = en[start:end], ko[left:right]
    english_blocks = list(BLOCK.finditer(original))
    if len(english_blocks) != len(list(BLOCK.finditer(translated))):
        raise ValueError(f'{module}: paragraph alignment failed')
    blocks = iter(english_blocks)
    counter = iter(range(1, len(english_blocks) + 1))

    def align(match):
        reference = next(blocks)
        if reference['tag'] != match['tag']:
            raise ValueError(f'{module}: mismatched paragraph kind')
        idx = next(counter)
        attrs = reference['attrs']
        if 'id=' not in attrs:
            attrs = f'{attrs} id="{slug}-p-{idx}"'
        return f'<{match["tag"]}{attrs}>{match["body"]}</{match["tag"]}>'

    translated = BLOCK.sub(align, translated)
    translated = translated.replace('<h1>', f'<h1 id="{slug}">', 1)
    shell = en[:start] + '⟪intro⟫' + en[end:]
    eng_heads, ko_heads = HEADING.findall(original), HEADING.findall(translated)
    if len(eng_heads) != len(ko_heads):
        raise ValueError(f'{module}: heading alignment failed')
    for old, new in zip(eng_heads, ko_heads):
        a, b = old.strip(), new.strip()
        shell = shell.replace('>' + a + '<', '>' + b + '<')
    page = shell.replace('⟪intro⟫', translated)
    page = korean_shell(page, './../', '../../')
    page = re.sub(
        rf'href="find/\?domain=Verso\.Genre\.Manual\.section&amp;name=({tag_pattern}[-\w]*)"',
        lambda m: f'href="{slug}/#{m[1]}"',
        page,
    )
    page = re.sub(r'href="chapter-(\d\d)/', lambda m: f'href="ko/chapter-{m[1]}/'
                  if int(m[1]) in available else m[0], page)
    page = localize_appendix_links(page, available)
    page = localize_card_links(page, available)
    return re.sub(r'href="(part-[123])/', lambda m: f'href="ko/{m[1]}/', page)


def localized_part_intro(en, ko, slug, module, available):
    return _localized_supplement(
        en, ko, slug, module, available, r'(?:ch\d+|app-a\d+|part-[123])'
    )


def localized_reference_card(en, ko, slug, module, available):
    prefix = re.escape(slug.split('-', 1)[0])
    return _localized_supplement(en, ko, slug, module, available, prefix)


def edition_link(page, target, label, lang, *, preserve_fragment=False):
    current_lang, current_name = ('ko', '한국어') if lang == 'en' else ('en', 'English')
    current = f'<span lang="{current_lang}" aria-current="true">{current_name}</span>'
    alternate = f'<a class="edition-link" lang="{lang}" hreflang="{lang}" href="{target}">{label}</a>'
    choices = current + alternate if current_lang == 'en' else alternate + current
    name = '교재 언어' if current_lang == 'ko' else 'Reading language'
    switch = f'<nav class="edition-switch" aria-label="{name}">{choices}</nav>'
    if preserve_fragment:
        switch += (
            "<script>(() => {"
            "const alternate = document.currentScript.previousElementSibling.querySelector('.edition-link');"
            "const syncFragment = () => { alternate.hash = location.hash; };"
            "syncFragment();"
            "window.addEventListener('hashchange', syncFragment);"
            "})();</script>"
        )
    start = page.index('<main')
    end = page.index('</h1>', start) + len('</h1>')
    return page[:end] + switch + page[end:]


def localized_home(english, names, rows, available):
    page = korean_shell(english, './', '../')
    page = page.replace('Programming Languages', '프로그래밍 언어').replace('>Table of Contents<', '>차례<')
    page = page.replace('href="find/?domain=Verso.Genre.Manual.section&amp;name=pl-study"', 'href="ko/index.html"')
    start = page.index('<p>', page.index('<div class="titlepage">'))
    end = page.index('</div>', start)
    preface = (ROOT / 'PLBook/Translations/home.html').read_text()
    paragraphs = iter(range(1, len(re.findall(r'<p>', preface)) + 1))
    preface = re.sub(r'<p>', lambda _: f'<p id="preface-{next(paragraphs)}">', preface)
    preface = localize_card_links(localize_appendix_links(preface, available), available)
    page = page[:start] + preface + page[end:]
    note = '<h2>차례</h2><p class="toc-note">영어 원문과 대조를 마친 장은 한국어로, 번역 대기 중인 장은 영어로 열린다.</p>'
    page = re.sub(r'<h2>\s*Contents</h2>', note, page, count=1)
    groups = list(units())
    page = re.sub(r'<div class="course-toc">.*?</div>',
                  lambda match: course_nav(groups, names, None, '<details' in match[0], korean_rows=rows),
                  page, flags=re.S)
    page = page.replace('<h2>차례</h2>', '<section id="book-search" hidden></section><script defer src="static/korean-search.js"></script><h2>차례</h2>')
    order = reading_order(groups)
    return reader_buttons(page, None, order, names, translated=available, ko_home=True)


def publish(site, work):
    states = {u: state(u) for u in ALL_UNITS}
    available = {u for u in states if states[u] == 'current'}
    available_ordered = [u for u in ALL_UNITS if u in available]
    part_intros_present = [entry for entry in PART_INTROS if (site / entry[1] / 'index.html').is_file()]
    reference_cards_present = [entry for entry in REFERENCE_CARDS if (site / entry[0] / 'index.html').is_file()]
    for u in available_ordered:
        verify(u)
    for _, _, module, _, _ in part_intros_present:
        verify_part_intro(module)
    for _, module, _, _ in reference_cards_present:
        verify_reference_card(module)
    if available_ordered or part_intros_present or reference_cards_present:
        modules = [f'PLBook.Translations.{unit_module(u)}' for u in available_ordered]
        modules += [f'PLBook.Translations.{module}' for _, _, module, _, _ in part_intros_present]
        modules += [f'PLBook.Translations.{module}' for _, module, _, _ in reference_cards_present]
        subprocess.run(['lake', 'build', *('+' + name for name in modules)], cwd=ROOT, check=True)
        # Include all chapter slots up to the highest translated chapter to retain original numbering.
        available_chapters = [u for u in available_ordered if not is_appendix(u)]
        available_appendices = [u for u in available_ordered if is_appendix(u)]
        max_chapter = max(available_chapters, default=0)
        slots = [
            f'{{include 1 PLBook.Translations.{unit_module(n)}}}' if n in available
            else f'# Session {n}'
            for n in range(1, max_chapter + 1)
        ]
        slots += [
            f'{{include 1 PLBook.Translations.{unit_module(u)}}}'
            for u in available_appendices
        ]
        slots += [
            f'{{include 1 PLBook.Translations.{module}}}'
            for _, _, module, _, _ in part_intros_present
        ]
        slots += [
            f'{{include 1 PLBook.Translations.{module}}}'
            for _, module, _, _ in reference_cards_present
        ]
        driver = work / 'KoreanEdition.lean'
        driver.write_text('\n'.join('import ' + name for name in modules) +
                          '\nopen Verso Verso.Genre Verso.Genre.Manual\n#doc (Manual) "프로그래밍 언어" =>\n' +
                          '\n\n'.join(slots) +
                          '\n')
        subprocess.run(['lake', 'env', 'lean', '--root=' + str(work), '-o',
                        str(work / 'KoreanEdition.olean'), str(driver)], cwd=ROOT, check=True)
        main = work / 'RenderKorean.lean'
        main.write_text('import KoreanEdition\nopen Verso Verso.Genre Verso.Genre.Manual\n'
                        'def main := manualMain (%doc KoreanEdition) (config := { htmlDepth := 1, emitHtmlMulti := .immediately })\n')
        search = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()
        subprocess.run(['lake', 'env', 'env', f'LEAN_PATH={work}:{search}', 'lean', '--run', str(main),
                        '--output', str(work / 'translated')], cwd=ROOT, check=True)
    chapters = {}
    part_intro_pages = {}
    reference_card_pages = {}
    search = []
    rows = {}
    names = {}
    for _, slug, _, _, ko_title in PART_INTROS:
        names[slug] = ko_title
    translated_nav = (
        set(available)
        | {entry[1] for entry in part_intros_present}
        | {entry[0] for entry in reference_cards_present}
    )
    for u, status in states.items():
        slug = unit_slug(u)
        tag = unit_tag(u)
        path = site / slug / 'index.html'
        english = path.read_text()
        en_source, ko_source = chapter_paths(u)
        name = re.search(r'#doc \(Manual\) "([^"]+)"', en_source.read_text())[1]
        if u in available:
            raw = (work / 'translated/html-multi' / slug / 'index.html').read_text()
            korean = localized_page(english, raw, u, translated_nav)
            dest = site / 'ko' / slug / 'index.html'
            dest.parent.mkdir(parents=True, exist_ok=True)
            chapters[u] = (dest, edition_link(korean, f'{slug}/index.html', 'English', 'en'))
            path.write_text(edition_link(english, f'ko/{slug}/index.html', '한국어', 'ko'))
            ko_name = re.search(r'#doc \(Manual\) "([^"]+)"', ko_source.read_text())[1]
            name = ko_name
            target, language, status_chip = f'ko/{slug}/index.html', 'ko', ''
        else:
            if status == 'stale':
                dest = site / 'ko' / slug / 'index.html'
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text('<!doctype html><html lang="ko"><meta charset="utf-8">'
                                '<meta name="viewport" content="width=device-width, initial-scale=1">'
                                '<title>번역 갱신 대기</title><h1>번역 갱신 대기</h1>'
                                '<p>원문 또는 용어가 바뀌어 이 장의 번역을 다시 대조하고 있습니다.</p>'
                                f'<a id="original" href="../../{slug}/index.html">같은 위치의 영어 원문</a> · '
                                '<a href="../index.html">한국어판 목차</a>'
                                '<script>document.querySelector("#original").hash=location.hash;</script></html>')
            edition_label = '원문 변경 · 번역 갱신 대기' if status == 'stale' else '번역 대기'
            status_chip = '번역 갱신 대기' if status == 'stale' else '번역 대기'
            target, language = f'{slug}/index.html', 'en'
            path.write_text(edition_link(english, f'ko/index.html#{tag}', f'한국어 · {edition_label}', 'ko'))
        names[u] = name
        rows[u] = (target, language, name, status_chip)
    for _, slug, module, _, ko_title in part_intros_present:
        path = site / slug / 'index.html'
        english = path.read_text()
        raw = (work / 'translated/html-multi' / slug / 'index.html').read_text()
        korean = localized_part_intro(english, raw, slug, module, translated_nav)
        dest = site / 'ko' / slug / 'index.html'
        dest.parent.mkdir(parents=True, exist_ok=True)
        part_intro_pages[slug] = (dest, edition_link(korean, f'{slug}/index.html', 'English', 'en'), ko_title)
        path.write_text(edition_link(english, f'ko/{slug}/index.html', '한국어', 'ko'))
    for slug, module, _, ko_title in reference_cards_present:
        path = site / slug / 'index.html'
        english = path.read_text()
        raw = (work / 'translated/html-multi' / slug / 'index.html').read_text()
        korean = localized_reference_card(english, raw, slug, module, translated_nav)
        dest = site / 'ko' / slug / 'index.html'
        dest.parent.mkdir(parents=True, exist_ok=True)
        preserve_fragment = slug == 'glossary'
        alternate = edition_link(korean, f'{slug}/index.html', 'English', 'en',
                                 preserve_fragment=preserve_fragment)
        reference_card_pages[slug] = (dest, alternate, ko_title)
        path.write_text(edition_link(english, f'ko/{slug}/index.html', '한국어', 'ko',
                                     preserve_fragment=preserve_fragment))
    groups = list(units())
    nav_order = reading_order(groups)
    for u, (dest, page) in chapters.items():
        nav = course_nav(groups, names, u, True, korean_rows=rows)
        page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
        dest.write_text(reader_buttons(page, u, nav_order, names, translated=translated_nav, ko_home=True))
        # Use the published passage addresses, including paragraphs in folded sections.
        slug = unit_slug(u)
        for block in BLOCK.finditer(page):
            anchor = re.search(r'\bid="([^"]+)" data-passage', block['attrs'])
            if anchor:
                snippet = ' '.join(unescape(re.sub(r'<[^>]+>', '', block['body'])).split())
                search.append([f'{unit_label_ko(u)} · {names[u]}', f'ko/{slug}/index.html#{anchor[1]}', snippet])
    for slug, (dest, page, ko_title) in part_intro_pages.items():
        nav = course_nav(groups, names, slug, True, korean_rows=rows)
        page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
        page = reader_buttons(page, slug, nav_order, names, translated=translated_nav, ko_home=True)
        dest.write_text(page)
        for block in BLOCK.finditer(page):
            anchor = re.search(rf'\bid="({re.escape(slug)}-p-\d+)"', block['attrs'])
            if anchor:
                snippet = ' '.join(unescape(re.sub(r'<[^>]+>', '', block['body'])).split())
                if snippet:
                    search.append([ko_title, f'ko/{slug}/index.html#{anchor[1]}', snippet])
    pager_labels = {en_title: ko_title for _, _, en_title, ko_title in REFERENCE_CARDS}
    if 'A7' in available:
        a7_en = re.search(r'#doc \(Manual\) "([^"]+)"', chapter_paths('A7')[0].read_text())[1]
        pager_labels[a7_en] = names['A7']
    for slug, (dest, page, ko_title) in reference_card_pages.items():
        nav = course_nav(groups, names, None, True, reference=slug, korean_rows=rows)
        page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
        page = localize_reference_pager(page, pager_labels)
        dest.write_text(page)
        for block in BLOCK.finditer(page):
            anchor = re.search(rf'\bid="({re.escape(slug)}-p-\d+)"', block['attrs'])
            if anchor:
                snippet = ' '.join(unescape(re.sub(r'<[^>]+>', '', block['body'])).split())
                if snippet:
                    search.append([ko_title, f'ko/{slug}/index.html#{anchor[1]}', snippet])
    out = site / 'ko'
    out.mkdir(exist_ok=True)
    (out / 'terms.json').write_text(json.dumps(list(terms().values()), indent=2, ensure_ascii=False) + '\n')
    home = site / 'index.html'
    english = home.read_text()
    index_page = localized_home(english, names, rows, translated_nav)
    for block in BLOCK.finditer(index_page):
        anchor = re.search(r'id="(preface-\d+)"', block['attrs'])
        if anchor:
            snippet = ' '.join(unescape(re.sub(r'<[^>]+>', '', block['body'])).split())
            search.append(['서문', f'ko/index.html#{anchor[1]}', snippet])
    (out / 'search-passages.json').write_text(json.dumps(search, ensure_ascii=False))
    (out / 'index.html').write_text(edition_link(index_page, 'index.html', 'English', 'en'))
    home.write_text(edition_link(english, 'ko/index.html', '한국어', 'ko'))
    return names, rows, available
