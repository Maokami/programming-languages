"""Post-process rendered textbook HTML for academic layout and mobile polish."""
import re

ALIAS_SPAN = r'(?:<span\s+id="[^"]+"\s+data-current-passage="[^"]+"></span>\s*)*'

STATEMENT_HEAD = re.compile(
    r'^\s*' + ALIAS_SPAN + r'<strong>\s*(?:'
    r'(?P<theorem>Theorem|Lemma|Proposition|Corollary|정리|보조정리|명제|따름정리)'
    r'|(?P<definition>Definition|정의)'
    r'|(?P<example>Example|예|예제)'
    r')\s+(?P<num>(?:[A-Z]\.)?\d+(?:\.\d+)+)\s*(?:\.\s*</strong>|\()',
    re.S,
)

PURE_DISPLAY_MATH_P = re.compile(
    r'^\s*' + ALIAS_SPAN + r'<code class="math display">.*?</code>\s*$',
    re.S,
)

LEAN_META_P = re.compile(
    r'(<p\b(?P<attrs>[^>]*)>)(?P<body>\s*' + ALIAS_SPAN +
    r'<strong>\s*Lean 4(?:\s+(?:verification|검증):?)?\s*</strong>.*?)</p>',
    re.S,
)

LEAN_DISCLOSURE = re.compile(
    r'<details class="reading-detail">(<summary>\s*Lean 4(?:\s+(?:formalization|형식화)\b|\s*·))',
)

LEGACY_GUIDE_LABEL = re.compile(
    r'^\s*' + ALIAS_SPAN + r'<strong>\s*(?:'
    r'Map position|Where we are|In this chapter|지도 위치|지금 여기|이 장에서'
    r')\.',
    re.S,
)


def _add_class(attrs: str, cls: str) -> str:
    m = re.search(r'\bclass="([^"]*)"', attrs)
    if m:
        classes = m.group(1).split()
        if cls in classes:
            return attrs
        return attrs[:m.start(1)] + m.group(1) + ' ' + cls + attrs[m.end(1):]
    return attrs + f' class="{cls}"'


def _find_matching_close(html: str, tag: str, open_end: int) -> int:
    """Return index immediately after the matching </tag> starting from open_end."""
    token = re.compile(rf'<(/?){tag}\b[^>]*>', re.I)
    depth = 1
    for m in token.finditer(html, open_end):
        if m.group(1):
            depth -= 1
            if depth == 0:
                return m.end()
        else:
            depth += 1
    return -1


def wrap_tables(html: str) -> str:
    """Wrap Verso tabular tables in a horizontal-scroll container for mobile."""
    pattern = re.compile(r'<table\b[^>]*\bclass="[^"]*\btabular\b[^"]*"[^>]*>', re.I)
    out = []
    pos = 0
    for m in pattern.finditer(html):
        if m.start() < pos:
            continue
        prefix = html[max(0, m.start() - 40):m.start()]
        if 'class="table-scroll"' in prefix:
            continue
        end = _find_matching_close(html, 'table', m.end())
        if end < 0:
            continue
        out.append(html[pos:m.start()])
        out.append('<div class="table-scroll">')
        out.append(html[m.start():end])
        out.append('</div>')
        pos = end
    out.append(html[pos:])
    return ''.join(out)


def mark_lean_meta(html: str) -> str:
    """Tag chapter-top Lean 4 metadata paragraphs with class="lean-meta"."""
    def repl(m):
        attrs = _add_class(m.group('attrs'), 'lean-meta')
        return f'<p{attrs}>{m.group("body")}</p>'

    if '<main>' not in html or '</main>' not in html:
        return html
    start = html.index('<main>')
    end = html.index('</main>', start)
    body = LEAN_META_P.sub(repl, html[start:end], count=1)
    return html[:start] + body + html[end:]


def classify_reading_details(html: str) -> str:
    """Mark Lean 4 formalization disclosure cards separately from general notes."""
    return LEAN_DISCLOSURE.sub(r'<details class="reading-detail" data-detail-kind="lean">\1', html)


def normalize_legacy_chapter_guide(html: str) -> str:
    """Collapse legacy Verso blockquote runs at chapter start into <aside class="chapter-guide">."""
    if '<nav class="edition-switch"' not in html or '<aside class="chapter-guide">' in html:
        return html
    nav_end = html.index('</nav>', html.index('<nav class="edition-switch"')) + len('</nav>')
    # Match immediate whitespace + one or more consecutive <blockquote>...</blockquote> elements
    m = re.match(r'(\s*)((?:<blockquote>.*?</blockquote>\s*)+)', html[nav_end:], re.S)
    if not m:
        return html
    block_html = m.group(2)
    paras = re.findall(r'<p\b[^>]*>.*?</p>', block_html, re.S)
    if not paras:
        return html
    first_body = re.sub(r'^<p\b[^>]*>|</p>$', '', paras[0], flags=re.S)
    if not LEGACY_GUIDE_LABEL.match(first_body):
        return html
    guide = '<aside class="chapter-guide">' + ''.join(paras) + '</aside>'
    return html[:nav_end] + m.group(1) + guide + html[nav_end + m.end():]


def _consume_statement_continuations(body: str, pos: int) -> int:
    """Advance pos past immediate display-math paragraphs and a single following list."""
    cursor = pos
    # 1. Any immediately following pure display-math paragraphs
    while True:
        ws = re.match(r'\s*', body[cursor:])
        nxt = cursor + ws.end()
        pm = re.match(r'<p\b[^>]*>', body[nxt:])
        if not pm:
            break
        p_end = _find_matching_close(body, 'p', nxt + pm.end())
        if p_end < 0:
            break
        inner = body[nxt + pm.end():p_end - 4]
        if PURE_DISPLAY_MATH_P.match(inner):
            cursor = p_end
        else:
            break

    # 2. Optional single immediately following <ol> or <ul> that belongs to the statement
    ws = re.match(r'\s*', body[cursor:])
    nxt = cursor + ws.end()
    lm = re.match(r'<(ol|ul)\b[^>]*>', body[nxt:])
    if lm:
        l_end = _find_matching_close(body, lm.group(1), nxt + lm.end())
        if l_end >= 0:
            cursor = l_end

    return cursor


def group_math_statements(html: str) -> str:
    """Wrap body Definition / Theorem / Lemma / Corollary / Example blocks cleanly."""
    if '<main>' not in html or '</main>' not in html:
        return html
    main_start = html.index('<main>')
    main_end = html.index('</main>', main_start)
    body = html[main_start:main_end]

    # Stop before chapter-appendix (Exercises / Solutions / Seminar / Sources) and .study aside
    cutoff = len(body)
    for marker in ('<details class="chapter-appendix"', '<aside class="study"'):
        idx = body.find(marker)
        if idx != -1 and idx < cutoff:
            cutoff = idx

    region = body[:cutoff]
    out = []
    pos = 0
    # Track nesting depth of elements inside which we must NOT wrap statements
    skip_tags = {'details', 'ul', 'ol', 'li', 'table', 'blockquote', 'aside'}
    skip_depth = 0
    math_block_depth = 0
    seen_statements = set()

    tag_re = re.compile(r'<(/?)([a-zA-Z0-9]+)\b([^>]*)>')
    cursor = 0
    while cursor < len(region):
        m = tag_re.search(region, cursor)
        if not m:
            break
        closing, tag_raw, attrs = m.group(1), m.group(2).lower(), m.group(3)
        self_closing = attrs.rstrip().endswith('/')

        if tag_raw == 'div':
            if not closing and not self_closing and 'math-block' in attrs:
                math_block_depth += 1
            elif closing and math_block_depth > 0:
                math_block_depth -= 1
            cursor = m.end()
            continue

        if tag_raw in skip_tags:
            if not closing and not self_closing:
                skip_depth += 1
            elif closing and skip_depth > 0:
                skip_depth -= 1
            cursor = m.end()
            continue

        if tag_raw == 'p' and not closing and skip_depth == 0 and math_block_depth == 0:
            p_end = _find_matching_close(region, 'p', m.end())
            if p_end < 0:
                cursor = m.end()
                continue
            inner = region[m.end():p_end - 4]
            sm = STATEMENT_HEAD.match(inner)
            if sm:
                kind = 'theorem' if sm.group('theorem') else 'definition' if sm.group('definition') else 'example'
                stmt_key = (kind, sm.group('num'))
                if stmt_key in seen_statements:
                    cursor = p_end
                    continue
                seen_statements.add(stmt_key)
                block_end = _consume_statement_continuations(region, p_end)
                out.append(region[pos:m.start()])
                out.append(f'<div class="math-block math-block--{kind}">')
                out.append(region[m.start():block_end])
                out.append('</div>')
                pos = block_end
                cursor = block_end
                continue
            cursor = p_end
            continue

        cursor = m.end()

    out.append(region[pos:])
    return html[:main_start] + ''.join(out) + body[cutoff:] + html[main_end:]


def polish_page(html: str, is_chapter: bool = False) -> str:
    """Apply layout and semantic HTML polish to a rendered Verso page."""
    html = wrap_tables(html)
    if is_chapter:
        html = normalize_legacy_chapter_guide(html)
        html = mark_lean_meta(html)
        html = classify_reading_details(html)
        html = group_math_statements(html)
    return html
