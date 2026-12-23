"""Render accepted feedback records alongside their passages and in the contributions chapter."""
import ast
import html
import json
import os
import re
import shutil
import subprocess
import unicodedata
from collections import Counter, defaultdict
from datetime import datetime
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

from passages import PUBLISHED_ALIASES
from reader_answers import answer_text, disposition, validate_question
from editions import (
    ALL_UNITS,
    course_nav,
    is_appendix,
    unit_label_en,
    unit_label_ko,
    unit_module,
    unit_slug,
    unit_tag,
    units,
    update_pages,
)
from korean_site import edition_link, korean_shell

DIRECTORY = Path(__file__).resolve().parents[1] / 'feedback/reviews'
DEFAULT_OPEN_NOTES = Path(__file__).resolve().parents[1] / 'feedback/open-notes.json'
DISCUSSION_NOTES = DEFAULT_OPEN_NOTES.with_name('discussion-notes.json')
REPOSITORY = 'Maokami/programming-languages'
REPO = 'https://github.com/Maokami/programming-languages'
TARGET = re.compile(
    r'(?:ko/)?(?:chapter-(0[1-9]|[12][0-9]|3[0-8])/#(ch[0-9]{2}(?:-[a-z0-9]+)*)'
    r'|appendix-(a[1-7])/#(app-a[1-7](?:-[a-z0-9]+)*))'
)
SOURCE = re.compile(re.escape(REPO) + r'/(issues|discussions)/([1-9][0-9]*)(?:#discussioncomment-[0-9]+)?')
ISSUE_URL = re.compile(re.escape(REPO) + r'/issues/([1-9][0-9]*)')
ANCHOR = re.compile(r'(?:ch(0[1-9]|[12][0-9]|3[0-8])|app-(a[1-7]))(?:-[a-z0-9]+)*')
LABELS = {'change': 'Published correction', 'no-change': 'Reviewed · no change', 'needs-discussion': 'Further discussion'}
KO_LABELS = {'change': '반영된 정정', 'no-change': '검토 완료 · 원고 유지', 'needs-discussion': '추가 논의'}
GITHUB_LOGIN = re.compile(r'^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$', re.ASCII)
CREDIT_LINK = re.compile(
    r'://|\bwww\.|\b(?:mailto|javascript|data):'
    r'|\b[a-z0-9](?:[a-z0-9-]*[a-z0-9])?\.(?:com|org|net|io|dev|kr|edu|gov|co|me|ai|app|gg|xyz|info|biz|tv|cc|uk|jp|de|fr|cn|page|site|link|ly|to|sh|ac|or|re|go|ne)\b',
    re.I | re.ASCII,
)
CREDIT_AUTOLINK = re.compile(r'(?:^|[\s(\[{\'".,:;!?/])#\d+\b', re.ASCII)
CREDIT_FORBIDDEN = re.compile(r'[<>[\]`*_~\\|!#@]')
HEADING = re.compile(r'<h([123])\b[^>]*\bid="([^"]+)"[^>]*>(.*?)</h\1>', re.S)
PERMALINK_SPAN = re.compile(r'<span class="permalink-widget.*?</span>', re.S)


def unit_sort_key(unit):
    if is_appendix(unit):
        return (1, int(unit[1:]))
    return (0, int(unit))


def validate_contributor(value):
    if value is None:
        return None
    if not isinstance(value, str) or not value or len(value) > 40:
        raise ValueError(f'Invalid contributor value: {value!r}')
    if value.startswith('@'):
        if not GITHUB_LOGIN.fullmatch(value[1:]):
            raise ValueError(f'Invalid contributor login: {value!r}')
        return value
    if (any(unicodedata.category(ch) in ('Cc', 'Cf') for ch in value)
            or CREDIT_FORBIDDEN.search(value)
            or CREDIT_LINK.search(value)
            or CREDIT_AUTOLINK.search(value)
            or value != ' '.join(value.split())):
        raise ValueError(f'Unsafe contributor display name: {value!r}')
    return value


def contributor_label(contributor, ko=False):
    if contributor:
        return contributor
    return '익명 독자' if ko else 'Anonymous reader'


def source_label(kind, number, ko=False):
    if ko:
        return f'{"이슈" if kind == "issues" else "토론"} #{number}'
    return f'{"Issue" if kind == "issues" else "Discussion"} #{number}'


def load_records(directory=DIRECTORY):
    records = []
    for path in sorted(Path(directory).glob('*.json')):
        record = json.loads(path.read_text(encoding='utf-8'))
        if record.get('smoke_test'):
            continue
        source = SOURCE.fullmatch(record['source_url'])
        target = TARGET.fullmatch(record['target'])
        if not source or not target or path.stem != record['key']:
            raise ValueError(f'Invalid feedback record {path}')
        record_unit: int | str
        if target[1] is not None:
            record_unit = int(target[1])
            anchor = target[2]
            prefix = 'ch' + target[1]
        else:
            record_unit = target[3].upper()
            anchor = target[4]
            prefix = 'app-' + target[3]
        if not anchor.startswith(prefix):
            raise ValueError(f'Invalid feedback record {path}')
        record['disposition'] = disposition(record)
        validate_question(record)
        if 'public_question' in record:
            if not ISSUE_URL.fullmatch(record['source_url']):
                raise ValueError(f'Expected an Issue for {path}')
        if record.get('disposition') not in LABELS:
            raise ValueError(f'Invalid disposition in {path}')
        if 'contributor' not in record:
            raise ValueError(f'Review record {path.name} is missing contributor')
        contributor = validate_contributor(record.get('contributor'))
        records.append({
            **record,
            'path': path,
            'unit': record_unit,
            'prefix': prefix,
            'anchor': anchor,
            'source_kind': source[1],
            'source_number': int(source[2]),
            'contributor': contributor,
        })
    resolve_review_anchors(records)
    records.sort(key=lambda r: (
        unit_sort_key(r['unit']), 0 if r['source_kind'] == 'issues' else 1, r['source_number'], r['key']
    ))
    return records


def resolve_review_anchors(records):
    # Repeated declarations are compatible only when they lead to the same final passage.
    published = {old: current for current, previous in PUBLISHED_ALIASES.items() for old in previous}
    successors = defaultdict(set)
    for old, current in published.items():
        successors[old].add(current)
    review_aliases = set()
    for record in records:
        previous = record.get('previous_anchors', [])
        if not isinstance(previous, list) or (previous and record['disposition'] != 'change'):
            raise ValueError(f'Invalid previous_anchors in {record["path"].name}')
        prefix = re.escape(record['prefix'])
        for old in previous:
            if not isinstance(old, str) or not re.fullmatch(rf'{prefix}(?:-[a-z0-9]+)*-p-[a-z0-9-]+', old):
                raise ValueError(f'Invalid passage alias {old}')
            target = record['anchor']
            if target in successors[old]:
                raise ValueError(f'Duplicate passage alias {old}')
            review_aliases.add(old)
            successors[old].add(target)

    @lru_cache(maxsize=None)
    def final(anchor, trail=frozenset()):
        if anchor in trail:
            raise ValueError(f'Cyclic passage alias {anchor}')
        targets = successors.get(anchor)
        if not targets:
            return anchor
        ends = {final(target, trail | {anchor}) for target in targets}
        if len(ends) != 1:
            raise ValueError(f'Conflicting passage alias {anchor}')
        return ends.pop()

    # Static aliases normally come from update_pages. Reattach them here when
    # their former passage was replaced by a review and no longer gets rendered.
    aliases_by_target = defaultdict(list)
    for old in sorted(review_aliases | {old for old, current in published.items() if current in review_aliases}):
        aliases_by_target[final(old)].append(old)

    for record in records:
        anchor = record['anchor']
        if anchor in review_aliases or 'public_question' in record:
            current = final(anchor)
            if not current.startswith(record['prefix']):
                raise ValueError(f'Invalid passage alias for {record["path"]}')
            record['anchor'] = current
            record['target'] = record['target'].split('#')[0] + '#' + current
        record['resolved_aliases'] = aliases_by_target.pop(record['anchor'], ())


def has_addressable_target(page, anchor):
    escaped = re.escape(anchor)
    return bool(re.search(rf'<(?:p|pre|h[123])\b[^>]*\bid="{escaped}"[^>]*>', page))


def resolve_note_anchor(page, anchor, *, allow_section=True):
    """Resolve an untrusted open-note anchor to an addressable element, or None to skip."""
    if has_addressable_target(page, anchor):
        return anchor
    escaped = re.escape(anchor)
    alias = re.search(rf'<span\b[^>]*\bid="{escaped}"[^>]*\bdata-current-passage="([^"]+)"', page)
    if alias and has_addressable_target(page, alias[1]):
        return alias[1]
    if allow_section and '-p-' in anchor:
        section = anchor.split('-p-', 1)[0]
        if has_addressable_target(page, section):
            return section
    return None


def insert_after_target(page, anchor, snippet, *, required=True):
    escaped = re.escape(anchor)
    pattern = re.compile(
        rf'(<(?P<tag>p|pre|h[123])\b[^>]*\bid="{escaped}"[^>]*>.*?</(?P=tag)>)'
        rf'((?:\s*<nav class="edition-switch"[^>]*>.*?</nav>)?)',
        re.S,
    )
    updated, count = pattern.subn(
        lambda m: (m[1] + m[3] + snippet) if m['tag'] == 'h1' else (m[1] + snippet + m[3]),
        page,
        count=1,
    )
    if count != 1:
        if required:
            raise ValueError(f'Missing or non-addressable target element: {anchor}')
        return page
    return updated


def render_credit_block(anchor, items, ko=False):
    prefix = '독자 의견으로 보완' if ko else 'Revised from reader feedback'
    parts = []
    for record in items:
        author = html.escape(contributor_label(record['contributor'], ko))
        url = html.escape(record['source_url'], quote=True)
        link_text = html.escape(source_label(record['source_kind'], record['source_number'], ko))
        parts.append(f'<span class="credit-entry"><span class="credit-author">{author}</span> '
                     f'(<a href="{url}">{link_text}</a>)</span>')
    joined = ' · '.join(parts)
    return (f'<div class="reader-credit" role="note" data-credit-for="{html.escape(anchor, quote=True)}">'
            f'<span class="credit-label">{prefix}</span> · {joined}</div>')


def chapter_credits(page, number, ko=False, *, directory=DIRECTORY):
    credits_by_anchor = defaultdict(list)
    for record in load_records(directory):
        if record['unit'] == number and record['disposition'] == 'change':
            credits_by_anchor[record['anchor']].append(record)
    for anchor, items in credits_by_anchor.items():
        page = insert_after_target(page, anchor, render_credit_block(anchor, items, ko))
    return page


VERSO = Path(__file__).resolve().parent
PASSAGE_ID = re.compile(r'<(?:p|pre) id="([^"]+)" data-passage|<span id="([^"]+)" data-current-passage=')


def passage_ids(page):
    return [current or old for current, old in PASSAGE_ID.findall(page)]


@lru_cache(maxsize=1)
def baseline_passages(base):
    """Render the PR's original English passages once, reusing the built dependencies."""
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=VERSO.parent, text=True)

    ancestor = git('merge-base', base, 'HEAD').strip()
    paths = set(git('diff', '--name-only', '--no-renames', ancestor, 'HEAD', '--', 'verso/PLBook').splitlines())
    changed = {unit: f'PLBook/{unit_module(unit)}.lean' for unit in ALL_UNITS
               if f'verso/PLBook/{unit_module(unit)}.lean' in paths}
    if not changed:
        return {}
    # Lean resolves an entire namespace from the first matching directory.
    # Overlay a private copy so no baseline build can change the actual book.
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copytree(VERSO / '.lake/build/lib/lean/PLBook', root / 'PLBook')
        search = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'],
                                         cwd=VERSO, text=True).strip()
        env = os.environ | {'LEAN_PATH': str(root) + os.pathsep + search}

        def lean(*args):
            subprocess.run(['lean', *args], cwd=VERSO, env=env, check=True)

        for path in changed.values():
            source = root / path
            source.write_text(git('show', f'{ancestor}:verso/{path}'))
            lean('-R', root, '-o', source.with_suffix('.olean'), source)
        lean('-o', root / 'PLBook.olean', 'PLBook.lean')
        lean('--run', 'Main.lean', '--output', root)
        site = root / 'html-multi'
        update_pages(site)
        result = {unit: set(passage_ids((site / unit_slug(unit) / 'index.html').read_text()))
                  for unit in changed}
    # update_pages uses today's alias table. Include aliases that were
    # published at the merge base even if the table itself has since changed.
    # Read only the literal mapping, never import code from another revision.
    source = ast.parse(git('show', f'{ancestor}:verso/passages.py'))
    aliases = ast.literal_eval(next(node.value for node in source.body if isinstance(node, ast.Assign)
                                    and isinstance(node.targets[0], ast.Name)
                                    and node.targets[0].id == 'PUBLISHED_ALIASES'))
    for ids in result.values():
        for current in ids.intersection(aliases):
            ids.update(aliases[current])
    for path in git('ls-tree', '-r', '--name-only', ancestor, '--', 'feedback/reviews').splitlines():
        if path.endswith('.json'):
            record = json.loads(git('show', f'{ancestor}:{path}'))
            for unit in changed:
                if record.get('target', '').removeprefix('ko/').startswith(unit_slug(unit) + '/'):
                    result[unit].update(record.get('previous_anchors', []))
    return result


def published_passages(number, directory):
    base = os.environ.get('TRANSLATION_BASE')
    if directory == DIRECTORY and base:
        return baseline_passages(base).get(number, set())
    return set()


def chapter_reviews(page, number, ko=False, *, directory=DIRECTORY, inject_credits=True):
    rows = []
    for record in load_records(directory):
        if record['unit'] != number:
            continue
        anchor = record['anchor']
        if f'id="{anchor}"' not in page:
            raise ValueError(f'{record["path"].name}: missing target {anchor}')
        for old in record['resolved_aliases']:
            if f'id="{old}"' in page:
                if (page.count(f'id="{old}"') == 1
                        and f'<span id="{old}" data-current-passage="{anchor}"></span>' in page):
                    continue
                raise ValueError(f'Invalid or duplicate passage alias {old}')
            # Put the historical target inside the same paragraph (also works without JS).
            page = re.sub(r'(<(?:p|pre) id="' + anchor + r'"[^>]*>)',
                          rf'\1<span id="{old}" data-current-passage="{anchor}"></span>', page, count=1)
            if f'id="{old}"' not in page:
                raise ValueError(f'Passage alias requires an addressable paragraph: {anchor}')
        label = (KO_LABELS if ko else LABELS)[record['disposition']]
        target_url = record['target']
        if ko and not target_url.startswith('ko/'):
            target_url = 'ko/' + target_url
        if record['target'].startswith('ko/'):
            label += ' · 한국어판'
        author = html.escape(contributor_label(record['contributor'], ko))
        rows.append(
            f'<li data-review-source="{record["source_kind"]}/{record["source_number"]}">{label} · {author} · '
            f'<a href="{html.escape(record["source_url"], quote=True)}">{"의견" if ko else "Feedback"} #{record["source_number"]}</a> · '
            f'<a href="{target_url}">{"문단 보기" if ko else "View passage"}</a></li>'
        )
    if expected := published_passages(number, directory):
        counts = Counter(passage_ids(page))
        lost = sorted(anchor for anchor in expected if counts[anchor] != 1)
        if lost:
            raise ValueError(f'Preserve each published ID once via previous_anchors: {lost}')
    if inject_credits:
        page = chapter_credits(page, number, ko, directory=directory)
    listing = '<ul class="published-reviews">' + ''.join(rows) + '</ul>' if rows else ''
    return page, listing


def chapter_headings(page_path):
    if not page_path.is_file():
        return {}
    page = page_path.read_text(encoding='utf-8')
    headings = {}
    for _, heading_id, inner in HEADING.findall(page):
        cleaned = PERMALINK_SPAN.sub('', inner)
        text = ' '.join(html.unescape(re.sub(r'<[^>]+>', '', cleaned)).split())
        if text:
            headings[heading_id] = text
    return headings


def contributions_body(records, site, en_names, ko_names, available, ko=False):
    heading_cache = {}

    def section_title(unit, anchor):
        use_ko = ko and unit in available
        key = (unit, use_ko)
        if key not in heading_cache:
            path = site / ('ko' if use_ko else '') / f'{unit_slug(unit)}/index.html'
            heading_cache[key] = chapter_headings(path)
        headings = heading_cache[key]
        section_id = anchor.split('-p-', 1)[0]
        if section_id in headings and section_id != unit_tag(unit):
            return headings[section_id]
        return None

    title = '독자 기여' if ko else 'Reader contributions'
    intro = (
        '독자의 질문과 정정 제안으로 본문을 보완한 기록입니다. '
        'GitHub에 직접 올린 글은 작성자 계정을, 사이트 의견 창에 이름을 남긴 글은 표시 이름을 적으며, '
        '이름을 비워 둔 제출은 ‘익명 독자’로 표시합니다.'
        if ko else
        'This chapter lists revisions made in response to reader questions and corrections. '
        'Posts filed directly on GitHub are credited to their author handle; feedback submitted through '
        'the site form uses the reader’s chosen credit name, or “Anonymous reader” when left blank.'
    )
    changes = [r for r in records if r['disposition'] == 'change']
    if not changes:
        content = f'<p class="contributions-empty">{"아직 반영된 독자 기여가 없습니다." if ko else "No published reader contributions yet."}</p>'
    else:
        rows = []
        for record in changes:
            unit = record['unit']
            anchor = record['anchor']
            author = html.escape(contributor_label(record['contributor'], ko))
            use_ko = ko and unit in available
            unit_prefix = unit_label_ko(unit) if ko else unit_label_en(unit)
            unit_name = (ko_names if use_ko else en_names).get(unit, '')
            sec = section_title(unit, anchor)
            location_label = f'{unit_prefix} · {sec}' if sec else f'{unit_prefix} · {unit_name}'
            href = f'{"ko/" if use_ko else ""}{unit_slug(unit)}/index.html#{anchor}'
            src_url = html.escape(record['source_url'], quote=True)
            src_text = html.escape(source_label(record['source_kind'], record['source_number'], ko))
            rows.append(
                f'<tr>'
                f'<td class="contrib-author">{author}</td>'
                f'<td class="contrib-location"><a href="{href}">{html.escape(location_label)}</a></td>'
                f'<td class="contrib-source"><a href="{src_url}">{src_text}</a></td>'
                f'</tr>'
            )
        headers = ('질문자', '장·절', '원 글') if ko else ('Contributor', 'Chapter & section', 'Source')
        content = (
            '<div class="contributions-wrap"><table class="contributions-table">'
            f'<thead><tr><th>{headers[0]}</th><th>{headers[1]}</th><th>{headers[2]}</th></tr></thead>'
            f'<tbody>{"".join(rows)}</tbody></table></div>'
        )
    return f'<section><h1 id="contributions">{title}</h1><p>{intro}</p>{content}</section>'


def render_contributions_page(shell, body, nav, title, alternate_href, alternate_label, alternate_lang, ko=False):
    page = re.sub(r'<div class="split-toc">.*?</table>\s*</div>', '', shell, flags=re.S)
    page = re.sub(r'<nav class="prev-next-buttons">.*?</nav>', '', page, flags=re.S)
    page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
    page = re.sub(r'<title>.*?</title>', f'<title>{html.escape(title)}</title>', page, count=1, flags=re.S)
    page = re.sub(r'<main\b[^>]*>.*?</main>', lambda _: f'<main>{body}</main>', page, count=1, flags=re.S)
    if ko:
        page = korean_shell(page, './../', '../../')
    return edition_link(page, alternate_href, alternate_label, alternate_lang)


def write_contributions(site, en_names, ko_names, ko_rows, available, *, directory=DIRECTORY):
    glossary = site / 'glossary/index.html'
    if not glossary.is_file():
        return
    shell = glossary.read_text(encoding='utf-8')
    records = load_records(directory)
    groups = list(units())

    en_nav = course_nav(groups, en_names, None, True, reference='contributions')
    en_body = contributions_body(records, site, en_names, ko_names, available, ko=False)
    en_page = render_contributions_page(
        shell, en_body, en_nav, 'Reader contributions — Programming Languages',
        'ko/contributions/index.html', '한국어', 'ko', ko=False,
    )
    en_dest = site / 'contributions/index.html'
    en_dest.parent.mkdir(parents=True, exist_ok=True)
    en_dest.write_text(en_page, encoding='utf-8')

    ko_nav = course_nav(groups, ko_names, None, True, reference='contributions', korean_rows=ko_rows)
    ko_body = contributions_body(records, site, en_names, ko_names, available, ko=True)
    ko_page = render_contributions_page(
        shell, ko_body, ko_nav, '독자 기여 — 프로그래밍 언어',
        'contributions/index.html', 'English', 'en', ko=True,
    )
    ko_dest = site / 'ko/contributions/index.html'
    ko_dest.parent.mkdir(parents=True, exist_ok=True)
    ko_dest.write_text(ko_page, encoding='utf-8')


def open_notes_file(notes_path=None):
    if notes_path is not None:
        return Path(notes_path)
    env = os.environ.get('OPEN_NOTES_PATH')
    return Path(env) if env else DEFAULT_OPEN_NOTES


def clean_note_text(value, limit):
    if not isinstance(value, str):
        return ''
    text = re.sub(r'[\r\n\t]+', ' ', value)
    text = ''.join(ch for ch in text if unicodedata.category(ch) not in ('Cc', 'Cf'))
    text = re.sub(r'\s+', ' ', text).strip()
    if len(text) > limit:
        text = text[: max(1, limit - 1)].rstrip() + '…'
    return text


ISO_TIMESTAMP = re.compile(
    r'[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?(?:Z|[+-][0-9]{2}:[0-9]{2})',
    re.ASCII,
)


def parse_iso_timestamp(raw):
    if not isinstance(raw, str):
        return None
    text = raw.strip()
    if not ISO_TIMESTAMP.fullmatch(text):
        return None
    try:
        parsed = datetime.fromisoformat(text.replace('Z', '+00:00'))
    except ValueError:
        return None
    return text if parsed.tzinfo is not None else None


def load_open_notes(notes_path=None, *, reviews_directory=DIRECTORY):
    path = open_notes_file(notes_path)
    if not path.is_file():
        return []
    raw = json.loads(path.read_text(encoding='utf-8'))
    if not isinstance(raw, dict) or raw.get('schema_version') != 1 or not isinstance(raw.get('notes'), list):
        raise ValueError(f'Invalid open-notes file: {path}')
    resolved = {
        r['source_number']
        for r in load_records(reviews_directory)
        if r['source_kind'] == 'issues' and (r['disposition'] == 'change' or 'public_question' in r)
    }
    validated = []
    seen = set()
    for item in raw['notes']:
        if not isinstance(item, dict):
            continue
        number = item.get('number')
        url = item.get('url') or ''
        chapter = item.get('chapter')
        anchor = item.get('anchor') or ''
        valid_unit = (
            (isinstance(chapter, int) and 1 <= chapter <= 38)
            or (isinstance(chapter, str) and is_appendix(chapter))
        )
        if type(number) is not int or number <= 0 or number in resolved or number in seen or not valid_unit:
            continue
        url_match = ISSUE_URL.fullmatch(url) if isinstance(url, str) else None
        anchor_match = ANCHOR.fullmatch(anchor) if isinstance(anchor, str) else None
        anchor_unit = int(anchor_match[1]) if (anchor_match and anchor_match[1]) else (
            anchor_match[2].upper() if (anchor_match and anchor_match[2]) else None
        )
        if not url_match or int(url_match[1]) != number or anchor_unit != chapter:
            continue
        try:
            contributor = validate_contributor(item.get('contributor'))
        except ValueError:
            contributor = None
        title = clean_note_text(item.get('title') or '', 120)
        excerpt = clean_note_text(item.get('excerpt') or '', 240)
        if not title and not excerpt:
            continue
        created_at = parse_iso_timestamp(item.get('created_at'))
        entry = {
            'number': number,
            'url': url,
            'chapter': chapter,
            'edition': 'ko' if item.get('edition') == 'ko' else 'en',
            'anchor': anchor,
            'contributor': contributor,
            'title': title,
            'excerpt': excerpt,
            'status': 'under_review',
        }
        if created_at is not None:
            entry['created_at'] = created_at
        validated.append(entry)
        seen.add(number)
    validated.sort(key=lambda n: (unit_sort_key(n['chapter']), n['anchor'], n['number']))
    return validated


def discussion_text(value, limit):
    if not isinstance(value, str):
        return ''
    value = value.replace('\r\n', '\n')
    value = ''.join(ch for ch in value if ch == '\n' or unicodedata.category(ch) not in ('Cc', 'Cf'))
    value = value.strip()
    return value if len(value) <= limit else ''


def discussion_author(value):
    if isinstance(value, str) and value.startswith('@') and GITHUB_LOGIN.fullmatch(value[1:]):
        return value
    return None


def verified_discussion_answer(answer, url):
    if not isinstance(answer, dict):
        return None
    comment_id = answer.get('sourceCommentId')
    if type(comment_id) is not int or comment_id <= 0:
        return None
    canonical = f'{url}#discussioncomment-{comment_id}'
    contributor = discussion_author(answer.get('contributor'))
    created_at = parse_iso_timestamp(answer.get('created_at'))
    text = discussion_text(answer.get('text'), 8000)
    if answer.get('url') != canonical or not all((text, contributor, created_at)):
        return None
    return dict(sourceCommentId=comment_id, url=canonical, text=text,
                contributor=contributor, created_at=created_at)


def load_discussion_notes(path=DISCUSSION_NOTES):
    # The checked-in manifest is the approval for these exact text projections.
    if not path.is_file():
        return []
    raw = json.loads(path.read_text(encoding='utf-8'))
    if (not isinstance(raw, dict) or raw.get('schema_version') != 1
            or raw.get('repository') != REPOSITORY or not isinstance(raw.get('discussions'), list)):
        raise ValueError(f'Invalid discussion notes file: {path}')
    validated = {}
    for item in raw['discussions']:
        if not isinstance(item, dict):
            continue
        number, chapter, edition = (item.get(key) for key in ('number', 'chapter', 'edition'))
        if (type(number) is not int or number <= 0 or type(chapter) not in (int, str)
                or chapter not in ALL_UNITS or edition not in ('en', 'ko')):
            continue
        url = f'{REPO}/discussions/{number}'
        anchor = item.get('anchor')
        revision = item.get('revision')
        if (item.get('url') != url or not isinstance(anchor, str) or not isinstance(revision, str)
                or not re.fullmatch(r'[a-f0-9]{40}', revision)
                or not re.fullmatch(re.escape(unit_tag(chapter)) + r'(?:-[a-z0-9]+)*', anchor)):
            continue
        title = clean_note_text(item.get('title'), 120)
        excerpt = discussion_text(item.get('excerpt'), 4000)
        contributor = discussion_author(item.get('contributor'))
        created_at = parse_iso_timestamp(item.get('created_at'))
        if not all((title, excerpt, contributor, created_at)):
            continue
        note = dict(kind='discussions', number=number, url=url, chapter=chapter, edition=edition,
                    anchor=anchor, revision=revision, title=title, excerpt=excerpt, contributor=contributor,
                    created_at=created_at, quote=discussion_text(item.get('quote'), 2000))
        note['verifiedAnswer'] = verified_discussion_answer(item.get('verifiedAnswer'), url)
        if number in validated:
            raise ValueError(f'Duplicate Discussion #{number} in {path}')
        validated[number] = note
    return list(validated.values())


def resolved_issues(notes_path=None, reviews_directory=DIRECTORY):
    # Pages supplies the live approval set. Offline PR previews use the exact
    # checked-in text and never fetch Issue bodies or infer answers from reasons.
    path = open_notes_file(notes_path)
    approvals = json.loads(path.read_text(encoding='utf-8')).get('resolved') if path.is_file() else None
    seen = set()
    for record in load_records(reviews_directory):
        question = record.get('public_question')
        if not question or (approvals is not None and record['key'] not in approvals):
            continue
        number = record['source_number']
        if number in seen:
            raise ValueError(f'Duplicate public answer for Issue #{number}')
        seen.add(number)
        pr = question.get('pr') or (approvals or {}).get(record['key'])
        yield dict(kind='issues', number=number, url=record['source_url'], chapter=record['unit'],
                   edition='ko' if record['target'].startswith('ko/') else 'en',
                   anchor=record['anchor'], contributor=record['contributor'], status='resolved',
                   title=question['title'], excerpt=question['excerpt'], quote=question.get('quote'),
                   answer_ko=answer_text(record, True), answer_en=answer_text(record, False),
                   pr=pr if type(pr) is int and pr > 0 else None)


NOTE_BADGES = {
    'resolved': ('Resolved', '완료됨'),
    'applied': ('Applied to the manuscript', '본문 반영됨'),
    'answered': ('Answered', '답변 완료'),
    'under_review': ('Under review', '검토 중'),
}


def load_reader_notes(notes_path=None, *, discussions_path=DISCUSSION_NOTES, reviews_directory=DIRECTORY):
    issues = load_open_notes(notes_path, reviews_directory=reviews_directory)
    issues.extend(resolved_issues(notes_path, reviews_directory))
    reviews = {r['source_url'] for r in load_records(reviews_directory) if r['disposition'] == 'change'}
    discussions = load_discussion_notes(discussions_path)
    for note in discussions:
        answer = note['verifiedAnswer']
        # The review records and manuscript are rendered and published together with these cards.
        applied = note['url'] in reviews or (answer and answer['url'] in reviews)
        note['status'] = 'applied' if applied else 'answered' if answer else 'under_review'
    return [dict(note, kind='issues') for note in issues] + discussions


def note_id(note):
    return f'reader-note-{note.get("kind", "issues")}-{note["number"]}'


def note_badge(note, ko):
    return NOTE_BADGES[note['status']][ko]


NOTE_BUBBLE_SVG = (
    '<svg class="reader-note-icon" viewBox="0 0 16 16" width="14" height="14" aria-hidden="true">'
    '<path fill="currentColor" d="M2.5 2.75A1.75 1.75 0 0 1 4.25 1h7.5a1.75 1.75 0 0 1 1.75 1.75v6.5'
    'A1.75 1.75 0 0 1 11.75 11H6.3l-2.66 2.66A.5.5 0 0 1 2.8 13.3V11h-.3A1.75 1.75 0 0 1 .75 9.25v-6.5'
    'A1.75 1.75 0 0 1 2.5 2.75Zm1.75-.5a.5.5 0 0 0-.5.5v6.5a.5.5 0 0 0 .5.5h.55v1.69l1.7-1.69h5.25'
    'a.5.5 0 0 0 .5-.5v-6.5a.5.5 0 0 0-.5-.5h-7.5Z"/></svg>'
)


def note_avatar_html(contributor):
    if contributor:
        trimmed = contributor.lstrip('@').strip()
        if trimmed:
            initial = html.escape(trimmed[0].upper())
            return f'<span class="reader-note-item-avatar" aria-hidden="true">{initial}</span>'
    return f'<span class="reader-note-item-avatar is-anonymous" aria-hidden="true">{NOTE_BUBBLE_SVG}</span>'


def format_note_time_html(note, ko=False):
    raw = note.get('created_at')
    if raw:
        display = html.escape(raw[:16].replace('T', ' '))
        return f'<time class="reader-note-time" datetime="{html.escape(raw, quote=True)}">{display}</time>'
    return f'<span class="reader-note-time">#{note["number"]}</span>'


def render_note_item(note, ko):
    author = html.escape(contributor_label(note['contributor'], ko))
    title = html.escape(note['title'])
    excerpt = html.escape(note['excerpt'])
    excerpt_html = (
        f'<div class="reader-note-excerpt">{excerpt}</div>' if excerpt and excerpt != title else ''
    )
    url = html.escape(note['url'], quote=True)
    badge = note_badge(note, ko)
    quote = note.get('quote')
    quote_html = f'<blockquote class="reader-note-quote">{html.escape(quote)}</blockquote>' if quote else ''
    answer = note.get('verifiedAnswer')
    answer_html = ''
    if answer:
        answer_url = html.escape(answer['url'], quote=True)
        label = '채택 답변' if ko else 'Accepted answer'
        original = 'GitHub에서 답변 보기 ↗' if ko else 'View answer on GitHub ↗'
        answer_html = (
            f'<div class="reader-note-answer"><strong>{label}</strong> '
            f'{html.escape(answer["contributor"])} {format_note_time_html(answer, ko)}'
            f'<div class="reader-note-excerpt">{html.escape(answer["text"])}</div>'
            f'<div class="reader-note-meta"><a href="{answer_url}" target="_blank" '
            f'rel="noopener noreferrer">{original}</a></div></div>'
        )
    elif note['status'] == 'resolved':
        label = '답변' if ko else 'Answer'
        answer_html = (
            f'<div class="reader-note-answer"><strong>{label}</strong>'
            f'<div class="reader-note-excerpt">{html.escape(answer_text(note, ko))}</div></div>'
        )
        if pr := note.get('pr'):
            answer_html += (f'<div class="reader-note-meta"><a href="{REPO}/pull/{pr}" '
                            f'target="_blank" rel="noopener noreferrer">PR #{pr} ↗</a></div>')
    link_label = f'원 글 보기 (#{note["number"]})' if ko else f'View original (#{note["number"]})'
    issue_attr = f' data-issue="{note["number"]}"' if note.get('kind', 'issues') == 'issues' else ''
    return (
        f'<li class="reader-note-item" id="{note_id(note)}"{issue_attr}>'
        f'<div class="reader-note-item-head">{note_avatar_html(note["contributor"])}'
        f'<div class="reader-note-item-who"><span class="reader-note-author">{author}</span>'
        f'{format_note_time_html(note, ko)}</div><span class="reader-note-badge">{badge}</span></div>'
        f'<div class="reader-note-summary">{title}</div>'
        f'{excerpt_html}{quote_html}'
        f'<div class="reader-note-meta"><a href="{url}" target="_blank" rel="noopener noreferrer">'
        f'{link_label} ↗</a></div>{answer_html}</li>'
    )


def render_open_notes_block(anchor, items, ko=False):
    count = len(items)
    escaped_anchor = html.escape(anchor, quote=True)
    card_id = f'reader-note-card-{escaped_anchor}'
    count_label = (
        f'독자 질문 {count}건' if ko
        else ('1 reader question' if count == 1 else f'{count} reader questions')
    )
    marker_aria = f'{count_label} 보기' if ko else f'Toggle {count_label}'
    region_aria = '독자 질문 목록' if ko else 'Reader questions'
    close_aria = '질문 카드 닫기' if ko else 'Close reader notes'
    return_label = '문단으로 돌아가기' if ko else 'Return to passage'
    list_items = ''.join(render_note_item(note, ko) for note in items)
    return (
        f'<div class="reader-notes" data-notes-for="{escaped_anchor}" data-note-count="{count}">'
        f'<button type="button" class="reader-note-marker" hidden aria-expanded="true" '
        f'aria-controls="{card_id}" aria-label="{marker_aria}">'
        f'{NOTE_BUBBLE_SVG}<span class="reader-note-count" aria-hidden="true">{count}</span>'
        f'<span class="reader-note-marker-label">{count_label}</span>'
        f'</button>'
        f'<div class="reader-note-card" id="{card_id}" role="region" aria-label="{region_aria}">'
        f'<div class="reader-note-card-header">'
        f'<span class="reader-note-card-count">{count_label}</span>'
        f'<button type="button" class="reader-note-close" aria-label="{close_aria}">×</button>'
        f'</div>'
        f'<ul class="reader-note-list">{list_items}</ul>'
        f'<button type="button" class="reader-note-return">{return_label}</button>'
        f'</div></div>'
    )


def render_question_index(attached, unplaced, ko, chapter_path):
    count = len(attached) + len(unplaced)
    if not count:
        return ''
    label = f'이 장의 공개 질문 {count}' if ko else f'Public questions in this chapter ({count})'
    entries = []
    for note in attached:
        title = html.escape(note['title'] or note['excerpt'])
        original = source_label(note['kind'], note['number'], ko)
        entries.append(
            f'<li><a data-reader-note-link href="{chapter_path}#{note_id(note)}">{title}</a> '
            f'<small>{note_badge(note, ko)}</small> · <a href="{note["url"]}" target="_blank" '
            f'rel="noopener noreferrer">{original} ↗</a></li>'
        )
    index = f'<ul class="question-feed">{"".join(entries)}</ul>' if entries else ''
    items = ''.join(render_note_item(note, ko) for note in unplaced)
    fallback = f'<ul class="reader-note-list">{items}</ul>' if items else ''
    return f'<section class="chapter-questions"><h3>{label}</h3>{index}{fallback}</section>'


def chapter_open_notes(page, number, ko=False, *, notes_path=None, discussions_path=DISCUSSION_NOTES,
                       reviews_directory=DIRECTORY):
    grouped = defaultdict(list)
    unplaced = []
    edition = 'ko' if ko else 'en'
    for note in load_reader_notes(notes_path, discussions_path=discussions_path, reviews_directory=reviews_directory):
        if note['chapter'] != number:
            continue
        is_issue = note['kind'] == 'issues'
        if not is_issue and note['edition'] != edition:
            continue
        target = resolve_note_anchor(page, note['anchor'], allow_section=is_issue)
        if target is not None:
            grouped[target].append(note)
        elif note['edition'] == edition:
            unplaced.append(note)
    attached = []
    for anchor, items in grouped.items():
        updated = insert_after_target(page, anchor, render_open_notes_block(anchor, items, ko), required=False)
        if updated != page:
            page = updated
            attached.extend(items)
        else:
            unplaced.extend(items)
    chapter_path = f'{"ko/" if ko else ""}{unit_slug(number)}/index.html' if '<base href=' in page else ''
    index = render_question_index(attached, unplaced, ko, chapter_path)
    return page.replace('<!-- approved-reader-questions -->', index)


def write_open_notes_snapshot(site, *, notes_path=None, reviews_directory=DIRECTORY):
    notes = load_open_notes(notes_path, reviews_directory=reviews_directory)
    payload = {'schema_version': 1, 'notes': notes}
    source = open_notes_file(notes_path)
    if source.is_file():
        raw = json.loads(source.read_text(encoding='utf-8'))
        if 'resolved' in raw:
            payload['resolved'] = raw['resolved']
    (Path(site) / 'open-notes.json').write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + '\n', encoding='utf-8'
    )


def write_reader_notes_snapshot(site):
    payload = {'schema_version': 1, 'repository': REPOSITORY, 'notes': load_reader_notes()}
    (Path(site) / 'reader-notes.json').write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + '\n', encoding='utf-8'
    )
