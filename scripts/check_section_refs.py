#!/usr/bin/env python3
"""Verify cross-reference section labels match actual section numbers in source and HTML."""

import argparse
from html.parser import HTMLParser
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit

LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
SECTION_CITE_RE = re.compile(
    r"(?:§§?|Section\s+)((?:A\.)?\d+\.\d+)(?!\.\d)"
    r"|(?<![A-Za-z0-9.])((?:A\.)?\d+\.\d+)절"
)
# Exclude range citations like "§§22.3–22.5" from single-anchor exact-equality checks,
# while still checking single section citations and the start of non-range citations.
RANGE_AFTER_RE = re.compile(r"^[–-](?:A\.)?\d+(?:\.\d+)*")
LEGACY_SESSION_RE = re.compile(
    r"\bSession\s+\d+\b|\bthis\s+session\b|\bthe\s+session\s+you\s+are\s+reading\b",
    re.I,
)
TARGET_SLUG_RE = re.compile(r"(?:^|/)(chapter-\d{2}|appendix-a[1-7])/index\.html$")
HEADING_NUM_RE = re.compile(r"^\s*((?:A\.)?\d+\.\d+)\b")


def parse_source_sections(book_root: Path) -> dict[tuple[str, str], str | None]:
    """Map (slug, anchor_tag) -> rendered section number (or None if unnumbered)."""
    mapping: dict[tuple[str, str], str | None] = {}
    book_dir = book_root / "verso" / "PLBook"

    for path in sorted(book_dir.glob("Ch*.lean")):
        m_ch = re.fullmatch(r"Ch(\d{2})\.lean", path.name)
        if not m_ch:
            continue
        ch_num = int(m_ch.group(1))
        slug = f"chapter-{ch_num:02d}"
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
        lines = path.read_text(encoding="utf-8").splitlines()
        current_sec = None
        i = 0
        while i < len(lines):
            line = lines[i]
            if line.startswith("# "):
                title = line[2:].strip()
                hm = HEADING_NUM_RE.match(title)
                current_sec = hm.group(1) if hm else None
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

    return mapping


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
    """Check all linked section references in Verso .lean manuscript sources."""
    section_map = parse_source_sections(book_root)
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
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for m in LINK_RE.finditer(line):
                label, href = m.group(1), m.group(2)
                if "#" not in href:
                    continue
                path_part, frag = href.split("#", 1)
                sm = TARGET_SLUG_RE.search(path_part)
                if not sm:
                    continue
                target_slug = sm.group(1)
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

    return errors


def check_legacy_session_prose(book_root: Path) -> list[str]:
    """Flag legacy v1.0 'Session N' / 'this session' phrasing in manuscript .lean files."""
    book_dir = book_root / "verso" / "PLBook"
    errors: list[str] = []
    for path in sorted(book_dir.glob("*.lean")):
        if path.name == "Disclosure.lean":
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
    """Extract section-number mapping for every HTML ID and every link inside <main>."""

    def __init__(self) -> None:
        super().__init__()
        self.in_main = False
        self.section_stack: list[str | None] = []
        self.id_to_section: dict[str, str | None] = {}
        self.links: list[tuple[str, str]] = []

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

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        a = dict(attrs)
        if tag == "main":
            self.in_main = True
            return
        if not self.in_main:
            return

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
            self.in_main = False
            return
        if not self.in_main:
            return

        if self._in_h2 and tag != "h2" and self._h2_skip_depth > 0:
            self._h2_skip_depth -= 1

        if tag == "h2" and self._in_h2:
            heading_text = "".join(self._h2_parts).strip()
            hm = HEADING_NUM_RE.match(heading_text)
            sec_num = hm.group(1) if hm else None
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

    def handle_data(self, data: str) -> None:
        if not self.in_main:
            return
        if self._in_h2 and self._h2_skip_depth == 0:
            self._h2_parts.append(data)
        if self._in_a:
            self._a_parts.append(data)


def check_html_refs(html_root: Path) -> list[str]:
    """Check all linked section labels against actual rendered HTML section numbers."""
    html_root = html_root.resolve()
    page_sections: dict[Path, dict[str, str | None]] = {}
    page_links: dict[Path, tuple[Path, list[tuple[str, str]]]] = {}

    for html_file in sorted(html_root.rglob("index.html")):
        rel = html_file.relative_to(html_root).as_posix()
        if "slides/" in rel:
            continue
        text = html_file.read_text(encoding="utf-8")
        if "<main>" not in text:
            continue
        parser = _RenderedPageParser()
        parser.feed(text)
        resolved = html_file.resolve()
        page_sections[resolved] = parser.id_to_section

        base_match = re.search(r'<base href="([^"]*)"', text)
        origin = (html_file.parent / (base_match.group(1) if base_match else "")).resolve()
        page_links[resolved] = (origin, parser.links)

    errors: list[str] = []
    for page_path, (origin, links) in page_links.items():
        rel = page_path.relative_to(html_root).as_posix()
        for href, label in links:
            cites = cited_sections(label)
            if not cites:
                continue
            parsed = urlsplit(href)
            if parsed.scheme in ("http", "https", "mailto", "javascript") or not parsed.fragment:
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
