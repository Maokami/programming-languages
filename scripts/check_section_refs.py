#!/usr/bin/env python3
"""Verify cross-reference section labels match actual section numbers in source and HTML."""

import argparse
from html.parser import HTMLParser
from pathlib import Path
import re
import sys
from urllib.parse import SplitResult, urlsplit

LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
_CITE_SPACE = r"(?:[\s\u00a0]|&nbsp;)"
SECTION_CITE_RE = re.compile(
    rf"(?:§§?{_CITE_SPACE}*|Section{_CITE_SPACE}+)((?:A\.)?\d+\.\d+)(?!\.\d)"
    r"|(?<![A-Za-z0-9.])((?:A\.)?\d+\.\d+)절"
)
# Exclude range citations like "§§22.3–22.5" from single-anchor exact-equality checks,
# while still checking single section citations and unlinked range endpoints.
RANGE_AFTER_RE = re.compile(rf"^[–-](?:§§?{_CITE_SPACE}*)?(?:A\.)?\d+(?:\.\d+)*")
RANGE_END_SEC_RE = re.compile(rf"^[–-](?:§§?{_CITE_SPACE}*)?((?:A\.)?\d+\.\d+)(?!\.\d)")
# External-literature cues immediately before an unlinked citation. Requires an
# explicit author/book cue (with optional parenthesized publication/year and chapter
# qualifier) so internal phrasing like "In this chapter 17, §17.99" is still checked.
EXTERNAL_SOURCE_BEFORE_RE = re.compile(
    r"(?<![A-Za-z0-9])(?:"
    r"TAPL|PFPL|ATTPL|Pierce|Winskel|Harper|Reynolds|Mitchell|Nipkow|Klein|"
    r"Plotkin|Milner|Cardelli|Abadi|Barendregt|Hoare|Dijkstra|Nielson|O['’]Hearn|"
    r"Wadler|Girard|Pitts|Gunter|Appel|Chlipala|"
    r"Concrete\s+Semantics(?:\s+with\s+Isabelle/HOL)?|Software\s+Foundations|"
    r"Types\s+and\s+Programming\s+Languages|"
    r"Practical\s+Foundations\s+for\s+Programming\s+Languages|"
    r"Theories\s+of\s+Programming\s+Languages|"
    r"The\s+Formal\s+Semantics\s+of\s+Programming\s+Languages"
    r")(?![A-Za-z0-9])"
    r"(?:['’]s|의)?"
    r"(?:[\s\u00a0,_*`\"'”’]*\([^()§]{1,60}\))?"
    r"(?:[\s\u00a0,_*`\"'”’]+(?:[Cc]hapter|[Cc]h\.?)\s+\d+)?"
    r"[\s\u00a0,_*`\"'”’()–-]*$"
)
# Distinguish legacy v1.0 course-session wording ("In this session we prove...",
# "Session 7", "세션 7") from session-type terminology ("This session channel...",
# "세션 채널").
LEGACY_SESSION_RE = re.compile(
    r"\bSession\s+\d+\b"
    r"|(?<![가-힣A-Za-z0-9])세션\s+\d+(?![0-9.])"
    r"|\bthis\s+session\b(?!"
    r"\s+(?:channel|channels|type|types|typed|typing|endpoint|endpoints|"
    r"fidelity|protocol|protocols|duality|calculus|communication)\b"
    r"|-typed\b)"
    r"|\bthe\s+session\s+you\s+are\s+reading\b",
    re.I,
)
TARGET_SLUG_RE = re.compile(r"(?:^|/)(chapter-\d{2}|appendix-a[1-7])/index\.html$")
HEADING_NUM_RE = re.compile(r"^\s*((?:A\.)?\d+\.\d+)\b")
_HTML_BLOCK_TAGS = frozenset(
    {
        "p",
        "li",
        "dd",
        "dt",
        "td",
        "th",
        "div",
        "section",
        "blockquote",
        "pre",
        "h1",
        "h2",
        "h3",
        "h4",
        "h5",
        "h6",
    }
)


def _is_external_url(parsed: SplitResult) -> bool:
    """Return True for absolute or protocol-relative external URLs."""
    return bool(parsed.scheme or parsed.netloc)


def _slug_to_prefix(slug: str) -> str | None:
    """Return the section-number prefix ('17' or 'A.1') for a chapter/appendix slug."""
    m_ch = re.fullmatch(r"chapter-(\d{2})", slug)
    if m_ch:
        return str(int(m_ch.group(1)))
    m_app = re.fullmatch(r"appendix-a(\d)", slug)
    if m_app:
        return f"A.{m_app.group(1)}"
    return None


def _source_file_slug(path: Path) -> str | None:
    """Return the canonical page slug for a chapter or appendix .lean file."""
    m_ch = re.fullmatch(r"Ch(\d{2})\.lean", path.name)
    if m_ch:
        return f"chapter-{int(m_ch.group(1)):02d}"
    m_app = re.fullmatch(r"AppA(\d)\.lean", path.name)
    if m_app:
        return f"appendix-a{m_app.group(1)}"
    return None


def _strip_markdown_links(line: str) -> tuple[str, list[tuple[int, int]]]:
    """Replace [label](href) with label while recording link spans in the plain text."""
    parts: list[str] = []
    link_spans: list[tuple[int, int]] = []
    cursor = 0
    out_len = 0
    for match in LINK_RE.finditer(line):
        before = line[cursor : match.start()]
        parts.append(before)
        out_len += len(before)
        label = match.group(1)
        parts.append(label)
        link_spans.append((out_len, out_len + len(label)))
        out_len += len(label)
        cursor = match.end()
    parts.append(line[cursor:])
    return "".join(parts), link_spans


def _overlaps_any(start: int, end: int, spans: list[tuple[int, int]]) -> bool:
    return any(start < s_end and end > s_start for s_start, s_end in spans)


def unlinked_same_chapter_sections(
    text: str, link_spans: list[tuple[int, int]], chapter_prefix: str
) -> list[str]:
    """Return same-chapter section numbers cited outside links and external sources."""
    results: list[str] = []
    for match in SECTION_CITE_RE.finditer(text):
        if _overlaps_any(match.start(), match.end(), link_spans):
            continue
        if EXTERNAL_SOURCE_BEFORE_RE.search(text[: match.start()]):
            continue
        sec = match.group(1) or match.group(2)
        if sec and sec.rsplit(".", 1)[0] == chapter_prefix:
            results.append(sec)
        rm = RANGE_END_SEC_RE.match(text[match.end() :])
        if rm and not _overlaps_any(match.end(), match.end() + rm.end(), link_spans):
            end_sec = rm.group(1)
            if end_sec.rsplit(".", 1)[0] == chapter_prefix:
                results.append(end_sec)
    return results


def _parse_source_index(
    book_root: Path,
) -> tuple[dict[tuple[str, str], str | None], dict[str, set[str]]]:
    """Build (slug, anchor_tag) -> section_num and slug -> valid numbered sections."""
    mapping: dict[tuple[str, str], str | None] = {}
    valid_sections: dict[str, set[str]] = {}
    book_dir = book_root / "verso" / "PLBook"

    for path in sorted(book_dir.glob("Ch*.lean")):
        m_ch = re.fullmatch(r"Ch(\d{2})\.lean", path.name)
        if not m_ch:
            continue
        ch_num = int(m_ch.group(1))
        slug = f"chapter-{ch_num:02d}"
        valid_sections.setdefault(slug, set())
        lines = path.read_text(encoding="utf-8").splitlines()
        sec_counter = 0
        current_sec: str | None = None
        i = 0
        while i < len(lines):
            line = lines[i]
            if line.startswith("# "):
                numbered = True
                tag = None
                if i + 1 < len(lines) and lines[i + 1].strip() == "%%%":
                    j = i + 2
                    while j < len(lines) and lines[j].strip() != "%%%":
                        tm = re.match(r'\s*tag\s*:=\s*"([^"]+)"', lines[j])
                        if tm:
                            tag = tm.group(1)
                        if re.match(r"\s*number\s*:=\s*false\b", lines[j]):
                            numbered = False
                        j += 1
                    i = j
                if numbered:
                    sec_counter += 1
                    current_sec = f"{ch_num}.{sec_counter}"
                    valid_sections[slug].add(current_sec)
                else:
                    current_sec = None
                if tag:
                    mapping[(slug, tag)] = current_sec
            elif line.startswith("## ") or line.startswith("### "):
                if i + 1 < len(lines) and lines[i + 1].strip() == "%%%":
                    j = i + 2
                    while j < len(lines) and lines[j].strip() != "%%%":
                        tm = re.match(r'\s*tag\s*:=\s*"([^"]+)"', lines[j])
                        if tm:
                            mapping[(slug, tm.group(1))] = current_sec
                        j += 1
                    i = j
            i += 1

    for path in sorted(book_dir.glob("AppA*.lean")):
        m_app = re.fullmatch(r"AppA(\d)\.lean", path.name)
        if not m_app:
            continue
        slug = f"appendix-a{m_app.group(1)}"
        valid_sections.setdefault(slug, set())
        lines = path.read_text(encoding="utf-8").splitlines()
        current_sec = None
        i = 0
        while i < len(lines):
            line = lines[i]
            if line.startswith("# "):
                title = line[2:].strip()
                hm = HEADING_NUM_RE.match(title)
                current_sec = hm.group(1) if hm else None
                if current_sec is not None:
                    valid_sections[slug].add(current_sec)
                tag = None
                if i + 1 < len(lines) and lines[i + 1].strip() == "%%%":
                    j = i + 2
                    while j < len(lines) and lines[j].strip() != "%%%":
                        tm = re.match(r'\s*tag\s*:=\s*"([^"]+)"', lines[j])
                        if tm:
                            tag = tm.group(1)
                        j += 1
                    i = j
                if tag:
                    mapping[(slug, tag)] = current_sec
            elif line.startswith("## ") or line.startswith("### "):
                if i + 1 < len(lines) and lines[i + 1].strip() == "%%%":
                    j = i + 2
                    while j < len(lines) and lines[j].strip() != "%%%":
                        tm = re.match(r'\s*tag\s*:=\s*"([^"]+)"', lines[j])
                        if tm:
                            mapping[(slug, tm.group(1))] = current_sec
                        j += 1
                    i = j
            i += 1

    return mapping, valid_sections


def parse_source_sections(book_root: Path) -> dict[tuple[str, str], str | None]:
    """Map (slug, anchor_tag) -> rendered section number (or None if unnumbered)."""
    return _parse_source_index(book_root)[0]


def cited_sections(label: str) -> list[str]:
    """Return single-section citations like '17.3' or 'A.1.2' found in a link label."""
    results: list[str] = []
    for match in SECTION_CITE_RE.finditer(label):
        after = label[match.end() :]
        if RANGE_AFTER_RE.match(after):
            continue
        sec = match.group(1) or match.group(2)
        if sec:
            results.append(sec)
    return results


def check_source_refs(book_root: Path) -> list[str]:
    """Check linked and unlinked same-chapter section references in Verso .lean sources."""
    section_map, valid_sections = _parse_source_index(book_root)
    book_dir = book_root / "verso" / "PLBook"
    files = (
        [book_root / "verso" / "PLBook.lean"]
        + sorted(book_dir.glob("*.lean"))
        + sorted((book_dir / "Translations").glob("*.lean"))
    )
    errors: list[str] = []

    for path in files:
        if not path.is_file() or path.name == "Disclosure.lean":
            continue
        rel = path.relative_to(book_root).as_posix()
        file_slug = _source_file_slug(path)
        chapter_prefix = _slug_to_prefix(file_slug) if file_slug else None
        chapter_valid = valid_sections.get(file_slug) if file_slug else None

        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for m in LINK_RE.finditer(line):
                label, href = m.group(1), m.group(2)
                parsed = urlsplit(href)
                if _is_external_url(parsed) or not parsed.fragment:
                    continue
                sm = TARGET_SLUG_RE.search(parsed.path)
                if not sm:
                    continue
                target_slug = sm.group(1)
                frag = parsed.fragment
                key = (target_slug, frag)
                if key not in section_map:
                    continue
                actual = section_map[key]
                for cited in cited_sections(label):
                    if actual is None:
                        errors.append(
                            f"{rel}:{lineno}: link [{label}]({href}) cites §{cited}, "
                            f"but #{frag} is in an unnumbered section"
                        )
                    elif cited != actual:
                        errors.append(
                            f"{rel}:{lineno}: link [{label}]({href}) cites §{cited}, "
                            f"but #{frag} renders as §{actual}"
                        )

            if file_slug and chapter_prefix and chapter_valid is not None:
                plain_text, link_spans = _strip_markdown_links(line)
                for cited in unlinked_same_chapter_sections(plain_text, link_spans, chapter_prefix):
                    if cited not in chapter_valid:
                        errors.append(
                            f"{rel}:{lineno}: unlinked reference cites §{cited}, "
                            f"which does not exist in {file_slug}"
                        )

    return errors


def check_legacy_session_prose(book_root: Path) -> list[str]:
    """Flag legacy v1.0 'Session N' / '세션 N' / 'this session' phrasing in .lean files."""
    book_dir = book_root / "verso" / "PLBook"
    files = sorted(book_dir.glob("*.lean")) + sorted((book_dir / "Translations").glob("*.lean"))
    errors: list[str] = []
    for path in files:
        if not path.is_file() or path.name == "Disclosure.lean":
            continue
        rel = path.relative_to(book_root).as_posix()
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = LEGACY_SESSION_RE.search(line)
            if m:
                errors.append(
                    f"{rel}:{lineno}: legacy session reference {m.group(0)!r} in manuscript prose"
                )
    return errors


class _RenderedPageParser(HTMLParser):
    """Extract section-number mapping, links, and prose blocks inside <main>."""

    def __init__(self) -> None:
        super().__init__()
        self.in_main = False
        self.section_stack: list[str | None] = []
        self.id_to_section: dict[str, str | None] = {}
        self.numbered_sections: set[str] = set()
        self.links: list[tuple[str, str]] = []
        self.text_blocks: list[tuple[str, list[tuple[int, int]]]] = []

        self._in_ignored = False
        self._block_parts: list[tuple[str, bool]] = []

        self._in_h2 = False
        self._h2_id: str | None = None
        self._h2_skip_depth = 0
        self._h2_parts: list[str] = []

        self._in_a = False
        self._a_href = ""
        self._a_parts: list[str] = []

    def _current_section(self) -> str | None:
        for sec in reversed(self.section_stack):
            if sec is not None:
                return sec
        return None

    def _flush_block(self) -> None:
        if not self._block_parts:
            return
        chunks: list[str] = []
        link_spans: list[tuple[int, int]] = []
        offset = 0
        for text, is_link in self._block_parts:
            chunks.append(text)
            if is_link:
                link_spans.append((offset, offset + len(text)))
            offset += len(text)
        full_text = "".join(chunks)
        if full_text.strip():
            self.text_blocks.append((full_text, link_spans))
        self._block_parts = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        a = dict(attrs)
        if tag == "main":
            self.in_main = True
            return
        if not self.in_main:
            return

        if tag in ("script", "style"):
            self._in_ignored = True
            return

        if tag in _HTML_BLOCK_TAGS:
            self._flush_block()

        if tag == "section":
            self.section_stack.append(None)

        if self._in_h2:
            cls = a.get("class") or ""
            if "permalink-widget" in cls or self._h2_skip_depth > 0:
                self._h2_skip_depth += 1

        if tag == "h2":
            self._in_h2 = True
            self._h2_id = a.get("id")
            self._h2_skip_depth = 0
            self._h2_parts = []
        elif tag == "a" and a.get("href"):
            self._in_a = True
            self._a_href = a["href"] or ""
            self._a_parts = []

        elem_id = a.get("id")
        if elem_id and tag != "h2":
            self.id_to_section[elem_id] = self._current_section()

    def handle_endtag(self, tag: str) -> None:
        if tag == "main":
            self._flush_block()
            self.in_main = False
            return
        if not self.in_main:
            return

        if tag in ("script", "style"):
            self._in_ignored = False
            return

        if self._in_h2 and tag != "h2" and self._h2_skip_depth > 0:
            self._h2_skip_depth -= 1

        if tag == "h2" and self._in_h2:
            heading_text = "".join(self._h2_parts).strip()
            hm = HEADING_NUM_RE.match(heading_text)
            sec_num = hm.group(1) if hm else None
            if sec_num is not None:
                self.numbered_sections.add(sec_num)
            if self.section_stack:
                self.section_stack[-1] = sec_num
            if self._h2_id:
                self.id_to_section[self._h2_id] = sec_num
            self._in_h2 = False
            self._h2_id = None
            self._h2_skip_depth = 0
            self._h2_parts = []
        elif tag == "a" and self._in_a:
            label = " ".join("".join(self._a_parts).split())
            self.links.append((self._a_href, label))
            self._in_a = False
            self._a_href = ""
            self._a_parts = []
        elif tag == "section" and self.section_stack:
            self.section_stack.pop()

        if tag in _HTML_BLOCK_TAGS:
            self._flush_block()

    def handle_data(self, data: str) -> None:
        if not self.in_main or self._in_ignored:
            return
        if self._in_h2 and self._h2_skip_depth == 0:
            self._h2_parts.append(data)
        if self._in_a:
            self._a_parts.append(data)
        if not self._in_h2:
            self._block_parts.append((data, self._in_a))


def check_html_refs(html_root: Path) -> list[str]:
    """Check linked and unlinked same-chapter section references in rendered HTML."""
    if not html_root.exists() or not html_root.is_dir():
        return [f"HTML root does not exist or is not a directory: {html_root}"]

    html_root = html_root.resolve()
    page_sections: dict[Path, dict[str, str | None]] = {}
    page_numbered: dict[Path, set[str]] = {}
    page_blocks: dict[Path, list[tuple[str, list[tuple[int, int]]]]] = {}
    page_links: dict[Path, tuple[Path, list[tuple[str, str]]]] = {}
    chapter_or_appendix_pages = 0

    for html_file in sorted(html_root.rglob("index.html")):
        rel = html_file.relative_to(html_root).as_posix()
        if "slides/" in rel:
            continue
        text = html_file.read_text(encoding="utf-8")
        if "<main>" not in text:
            continue
        if TARGET_SLUG_RE.search(rel):
            chapter_or_appendix_pages += 1
        parser = _RenderedPageParser()
        parser.feed(text)
        resolved = html_file.resolve()
        page_sections[resolved] = parser.id_to_section
        page_numbered[resolved] = parser.numbered_sections
        page_blocks[resolved] = parser.text_blocks

        base_match = re.search(r'<base href="([^"]*)"', text)
        origin = (html_file.parent / (base_match.group(1) if base_match else "")).resolve()
        page_links[resolved] = (origin, parser.links)

    if not page_links:
        return [f"No rendered HTML pages with <main> found under {html_root}"]
    if chapter_or_appendix_pages == 0:
        return [f"No rendered chapter or appendix HTML pages found under {html_root}"]

    errors: list[str] = []
    for page_path, (origin, links) in page_links.items():
        rel = page_path.relative_to(html_root).as_posix()
        for href, label in links:
            cites = cited_sections(label)
            if not cites:
                continue
            parsed = urlsplit(href)
            if _is_external_url(parsed) or not parsed.fragment:
                continue
            if parsed.path:
                target = (origin / parsed.path).resolve()
                if target.is_dir():
                    target = target / "index.html"
            else:
                target = page_path
            if target not in page_sections:
                continue
            target_rel = target.relative_to(html_root).as_posix()
            if not TARGET_SLUG_RE.search(target_rel):
                continue
            id_map = page_sections[target]
            if parsed.fragment not in id_map:
                continue
            actual = id_map[parsed.fragment]
            for cited in cites:
                if actual is None:
                    errors.append(
                        f"{rel}: link '{label}' ({href}) cites §{cited}, "
                        f"but #{parsed.fragment} in {target_rel} is unnumbered"
                    )
                elif cited != actual:
                    errors.append(
                        f"{rel}: link '{label}' ({href}) cites §{cited}, "
                        f"but #{parsed.fragment} in {target_rel} renders as §{actual}"
                    )

        sm_page = TARGET_SLUG_RE.search(rel)
        if sm_page:
            page_slug = sm_page.group(1)
            chapter_prefix = _slug_to_prefix(page_slug)
            if chapter_prefix:
                valid = page_numbered[page_path]
                for block_text, link_spans in page_blocks[page_path]:
                    for cited in unlinked_same_chapter_sections(
                        block_text, link_spans, chapter_prefix
                    ):
                        if cited not in valid:
                            errors.append(
                                f"{rel}: unlinked reference cites §{cited}, "
                                f"which does not exist in {page_slug}"
                            )

    return errors


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory",
    )
    ap.add_argument(
        "--html-root",
        type=Path,
        default=None,
        help="Built HTML directory (e.g. verso/site/html-multi) to verify rendered section numbers",
    )
    ap.add_argument(
        "--skip-source",
        action="store_true",
        help="Skip source .lean checks (only run HTML check)",
    )
    args = ap.parse_args(argv)

    errors: list[str] = []
    if not args.skip_source:
        errors.extend(check_source_refs(args.root))
        errors.extend(check_legacy_session_prose(args.root))
    if args.html_root is not None:
        errors.extend(check_html_refs(args.html_root))

    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        print(f"Found {len(errors)} section-reference/session error(s).", file=sys.stderr)
        return 1

    checked = []
    if not args.skip_source:
        checked.append("source .lean files")
    if args.html_root is not None:
        checked.append(f"rendered HTML in {args.html_root}")
    print(f"Section-reference and session checks passed ({', '.join(checked)}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
