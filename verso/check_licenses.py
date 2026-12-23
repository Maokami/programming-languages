"""Check that the published site carries a license notice for every file it ships.

Every file under the site root must match a rule below. Files that belong to a
third-party component need that component's section in the deployed
static/THIRD-PARTY-NOTICES.txt, with its copyright lines and license text. Fonts
are checked against the copyright records embedded in the font files, and pages
are checked for a license footer whose links resolve.
"""
import argparse
import re
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NOTICES = "static/THIRD-PARTY-NOTICES.txt"
LICENSE_URL = ("https://github.com/Maokami/programming-languages/blob/main/"
               "README.md#%EB%9D%BC%EC%9D%B4%EC%84%A0%EC%8A%A4")
OWN = "own"

SLIDE_LIB = "static/slides/lib/{code-block-bg.js,diagram.css,highlighting.css,highlighting.js," \
    "illuminate-anim.css,illuminate-reveal.js,lightbox.css,lightbox.js,math.js,panel.css,panel.js," \
    "slides-highlight.css,table.css,tippy-panel-filter.js}"
SEARCH = "-verso-search/{domain-display.css,domain-mappers.d.ts,domain-mappers.js,jsconfig.json," \
    "README.txt,search-box.css,search-config.js,search-highlight.css,search-highlight.js," \
    "search-init.js,search-page.css,search-page.js}"
STATIC = "static/{composer.css,composer.js,historical-redirects.js,historical-redirects-data.js," \
    "korean-search.js,lean-playground.css,lean-playground.js,reader.css,reader.js,study.js,textbook-ui.css," \
    "study-math.js,study-threads.json,workbook.js,workbook-drafts.mjs,workbook-views.css,workbook-views.mjs," \
    "workbook.html,term-popover.js,glossary-index.json,ui-next.js,command-index.json,xref-index.json}"

# First match wins. Paths are relative to the site root. "*" stays within one
# path segment, "**" crosses segments and {a,b} lists alternatives, so a new
# file needs its own rule.
RULES = (
    ("lean/Language.html", "leroy-imp"),
    ("lean/LICENSE.txt", "leroy-imp"),
    ("workbooks/session-*.lean", "leroy-imp"),
    ("workbooks/chapter-*.lean", OWN),
    ("static/THIRD-PARTY-NOTICES.txt", OWN),
    ("static/marked-LICENSE.md", "marked"),
    ("static/marked.min.js", "marked"),
    ("static/slides/lib/marked.min.js", "marked"),
    ("static/slides/lib/katex/dist/fonts/*", "katex-fonts"),
    ("-verso-data/katex/fonts/*", "katex-fonts"),
    ("static/slides/lib/katex/dist/katex.min.*", "katex"),
    ("-verso-data/katex/katex.*", "katex"),
    ("-verso-data/katex/math.js", "verso"),
    ("static/slides/lib/popper.js", "popper"),
    ("-verso-data/popper.min.js*", "popper"),
    ("static/slides/lib/tippy.js", "tippy"),
    ("static/slides/lib/tippy-border.css", "tippy"),
    ("-verso-data/tippy-*", "tippy"),
    ("static/slides/lib/reveal.js/dist/reset.css", "reset-css"),
    ("static/slides/lib/reveal.js/dist/theme/fonts/source-sans-pro/*", "source-sans"),
    ("static/slides/lib/reveal.js/plugin/highlight/highlight.js", ("revealjs", "highlightjs")),
    ("static/slides/lib/reveal.js/plugin/notes/notes.js", ("revealjs", "marked")),
    ("static/slides/lib/reveal.js/dist/{reveal.js,reveal.css,theme/white.css}", "revealjs"),
    ("static/slides/lib/github.css", "highlightjs"),
    ("static/slides/lib/monokai.css", "highlightjs"),
    ("static/slides/lib/pretty.js", "lean4-format"),
    (SLIDE_LIB, "verso"),
    ("static/slides/s*/talk-kit/theme.css", "revealjs"),
    ("static/slides/s*/talk-kit/licenses/revealjs-LICENSE.txt", "revealjs"),
    ("static/slides/s*/talk-kit/fonts/JuliaMono-*", "juliamono"),
    ("static/slides/s*/talk-kit/licenses/JuliaMono-LICENSE.txt", "juliamono"),
    ("static/slides/s*/talk-kit/fonts/Pretendard*", "pretendard"),
    ("static/slides/s*/talk-kit/licenses/Pretendard-LICENSE.txt", "pretendard"),
    ("static/slides/s*/index.html", OWN),
    ("static/slides/s*/*.css", OWN),
    ("static/slides/s*/-verso-docs.json", OWN),
    (STATIC, OWN),
    ("-verso-search/elasticlunr.min.js", "elasticlunr"),
    ("-verso-search/fuzzysort.*", "fuzzysort"),
    ("-verso-search/search-box.js", ("verso", "w3c-combobox")),
    ("-verso-search/licenses.md", ("fuzzysort", "w3c-combobox")),
    ("-verso-search/unicode-input*.min.js", "unicode-input"),
    ("-verso-search/searchIndex*", OWN),
    (SEARCH, "verso"),
    ("book.css", "verso"),
    ("verso-vars.css", "verso"),
    ("toc-resize.js", "verso"),
    ("**.html", OWN),
    ("**.json", OWN),
    ("lean/source.css", OWN),
)

MIT = "The above copyright notice and this permission notice shall be included in"
APACHE = "END OF TERMS AND CONDITIONS"
OFL = "OTHER DEALINGS IN THE FONT SOFTWARE."
# Each component's section must contain these strings (after normalizing whitespace).
REQUIRED = {
    "katex": ("Copyright (c) 2013-2020 Khan Academy and other contributors", MIT),
    "katex-fonts": ("SIL Open Font License, Version 1.1", "[ofl]"),
    "popper": ("Copyright (c) 2019 Federico Zivolo", MIT),
    "tippy": ("Copyright (c) 2017-present atomiks", MIT),
    "revealjs": ("Copyright (C) 2011-2024 Hakim El Hattab", MIT),
    "highlightjs": ("Copyright (c) 2006, Ivan Sagalaev.",
                    "Redistribution and use in source and binary forms",
                    "Neither the name of the copyright holder nor the names of its"),
    "marked": ("Copyright (c) 2011-2018, Christopher Jeffrey", "Copyright (c) 2018+, MarkedJS",
               MIT),
    "elasticlunr": ("Copyright (C) 2013 by Oliver Nightingale", "Copyright (C) 2015 by Wei Song",
                    "Copyright (C) 2017 Oliver Nightingale", "Copyright (C) 2017 Wei Song"),
    "fuzzysort": ("Copyright (c) 2018 Stephen Kamenar", MIT),
    "w3c-combobox": ("Copyright © 2024 World Wide Web Consortium",
                     "The full text of this NOTICE in a location viewable to users",
                     "Title to copyright in this work will at all times remain with copyright"),
    "unicode-input": ("Apache License, Version 2.0", "[apache]"),
    "verso": ("Lean FRO LLC", "[apache]"),
    "lean4-format": ("Copyright (c) 2018 Microsoft Corporation", "[apache]"),
    "reset-css": ("public domain",),
    "source-sans": ("Copyright 2010, 2012 Adobe Systems Incorporated", "[ofl]"),
    "juliamono": ("Copyright (c) 2020 - 2023, cormullion", "[ofl]"),
    "pretendard": ("Copyright (c) 2021, Kil Hyung-jin", "[ofl]"),
    "leroy-imp": ("Copyright (c) 2025 Lean FRO, LLC", "Wojciech Różowski", "lean/LICENSE.txt"),
    "apache": (APACHE, "APPENDIX: How to apply the Apache License to your work."),
    "ofl": ("SIL OPEN FONT LICENSE Version 1.1 - 26 February 2007", OFL),
}
# Files that must ship next to the component they license.
COMPANIONS = {
    "source-sans": ("static/slides/lib/reveal.js/dist/theme/fonts/source-sans-pro/LICENSE",),
    "leroy-imp": ("lean/LICENSE.txt",),
}
FONT_SUFFIXES = (".ttf", ".otf")


def flat(text):
    return re.sub(r"\s+", " ", text)


def pattern_regex(pattern):
    out = ""
    for token in re.split(r"(\*\*|\*|\{[^}]*\})", pattern):
        if token == "**":
            out += ".*"
        elif token == "*":
            out += "[^/]*"
        elif token.startswith("{"):
            out += "(?:" + "|".join(map(re.escape, token[1:-1].split(","))) + ")"
        else:
            out += re.escape(token)
    return re.compile(out + r"\Z")


COMPILED = tuple((pattern_regex(pattern), owner) for pattern, owner in RULES)


def owners(path):
    for pattern, owner in COMPILED:
        if pattern.match(path):
            return (owner,) if isinstance(owner, str) else owner
    return None


def sections(notices):
    found = {}
    for part in re.split(r"\n={20,}\n", notices):
        head = re.match(r"\s*\[([\w-]+)\]", part)
        if head:
            found[head[1]] = flat(part)
    return found


def font_records(data):
    """Copyright (0) and license description (13) records from a TrueType name table."""
    records = []
    count = struct.unpack(">H", data[4:6])[0]
    for i in range(count):
        tag, _, offset, _ = struct.unpack(">4sIII", data[12 + 16 * i:28 + 16 * i])
        if tag != b"name":
            continue
        _, entries, strings = struct.unpack(">HHH", data[offset:offset + 6])
        for j in range(entries):
            platform, _, _, name, length, at = struct.unpack(
                ">HHHHHH", data[offset + 6 + 12 * j:offset + 18 + 12 * j])
            if platform == 3 and name == 13:
                start = offset + strings + at
                records.append(data[start:start + length].decode("utf-16-be"))
    return records


def check_font(path, section):
    errors = []
    for record in font_records(path.read_bytes()):
        lines = [line.strip().rstrip(",") for line in record.splitlines()]
        for line in lines:
            if line.startswith("Copyright") and flat(line) not in section:
                errors.append(f"{path.name}: font copyright not in notices: {line}")
            name = re.match(r"with Reserved Font Name (\S+?)\.?$", line)
            if name and name[1] not in section:
                errors.append(f"{path.name}: reserved font name not in notices: {name[1]}")
    return errors


def check_footer(site, page, html):
    errors = []
    footers = re.findall(r'<footer class="license-notice".*?</footer>', html, re.S)
    if len(footers) != 1:
        return [f"{page}: expected one license footer, found {len(footers)}"]
    footer = footers[0]
    if LICENSE_URL not in footer:
        errors.append(f"{page}: footer does not link the README license section")
    base = re.search(r'<base href="([^"]*)"', html)
    origin = (site / page).parent / (base[1] if base else "")
    for href in re.findall(r'href="([^"]+)"', footer):
        if not href.startswith("https://") and not (origin / href).resolve().is_file():
            errors.append(f"{page}: footer link does not resolve: {href}")
    if page == "lean/Language.html" and "LGPL-2.1" not in footer:
        errors.append(f"{page}: footer does not state LGPL-2.1")
    return errors


def check(site):
    site = Path(site)
    notices_path = site / NOTICES
    if not notices_path.is_file():
        return [f"missing {NOTICES}"]
    found = sections(notices_path.read_text(encoding="utf-8"))
    errors = []
    for key, strings in REQUIRED.items():
        if key not in found:
            errors.append(f"notices: missing section [{key}]")
            continue
        errors += [f"notices [{key}]: missing {s!r}" for s in strings if flat(s) not in found[key]]
    used = set()
    for path in sorted(p for p in site.rglob("*") if p.is_file()):
        rel = path.relative_to(site).as_posix()
        owner = owners(rel)
        if owner is None:
            errors.append(f"{rel}: no license rule")
            continue
        used.update(o for o in owner if o != OWN)
        if path.suffix in FONT_SUFFIXES and "katex-fonts" in owner and "katex-fonts" in found:
            errors += check_font(path, found["katex-fonts"])
        if path.suffix == ".html":
            html = path.read_text(encoding="utf-8")
            if "</main>" in html and "data-workbook-fullscreen" not in html:
                errors += check_footer(site, rel, html)
    for key in sorted(used):
        errors += [f"{key}: missing {name}" for name in COMPANIONS.get(key, ())
                   if not (site / name).is_file()]
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", nargs="?", default=ROOT / "site" / "html-multi", type=Path)
    errors = check(parser.parse_args().site)
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        sys.exit(1)
    print("Every published file has a license rule and its notices ship with the site.")


if __name__ == "__main__":
    main()
