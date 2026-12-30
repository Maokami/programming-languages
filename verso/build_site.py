"""Build the English textbook and its navigation in site/html-multi."""
import argparse
from html import escape
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from editions import ALL_UNITS, titles, unit_label_en, unit_label_ko, unit_slug, update_pages
from korean_site import publish
from lean_playground import enhance_lean_playground
from lean_sources import write_lean_sources
from passages import (
    HISTORICAL_CHAPTER_REDIRECTS,
    RETIRED_CHAPTER_REDIRECTS,
    historical_redirect_config,
)
from polish import polish_page
from review_index import write_contributions, write_open_notes_snapshot, write_reader_notes_snapshot
from study import finish_chapters
from term_popovers import annotate_first_terms
from ui_enhancements import enhance_reader

ROOT = Path(__file__).resolve().parent
BOOK_ID = "programming-languages"
HTML_OPEN_RE = re.compile(r"<html\b(?![^>]*\bdata-book-id=)([^>]*)>")
LICENSE_URL = ("https://github.com/Maokami/programming-languages/blob/main/"
               "README.md#%EB%9D%BC%EC%9D%B4%EC%84%A0%EC%8A%A4")
NOTICES = "static/THIRD-PARTY-NOTICES.txt"
LGPL_PAGE = "lean/Language.html"
# Shared wording with the other textbooks: consent is given when a contribution is submitted.
CONTRIBUTION = {
    "en": ("By submitting a contribution (a pull request, a correction issue, or a message from"
           " the site's feedback form), you agree that it may be used under this repository's"
           " terms: CC BY 4.0 for textbook content and Apache-2.0 for code."),
    "ko": ("기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0,"
           " 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다."),
}
FOOTER_TEXT = {
    "en": ("Text and figures: CC BY 4.0 · Code: Apache-2.0 · Third-party material keeps its own"
           " license ({notices}). " + CONTRIBUTION["en"] + " {details}"),
    "ko": ("본문·그림: CC BY 4.0 · 코드: Apache-2.0 · 제3자 자료는 원래 라이선스를 따릅니다({notices})."
           " " + CONTRIBUTION["ko"] + " {details}"),
    "lgpl": ("Code on this page: LGPL-2.1, adapted from the Lean port of Xavier Leroy’s compiler"
             " verification course ({lgpl}). Elsewhere in the textbook, text and figures are"
             " CC BY 4.0 and code is Apache-2.0; third-party material keeps its own license"
             " ({notices}). " + CONTRIBUTION["en"] + " {details}"),
}
LINK_TEXT = {
    "en": ("third-party notices", "License details"),
    "ko": ("제3자 고지", "라이선스 안내"),
    "lgpl": ("third-party notices", "License details"),
}
READER_SCRIPT = '<script defer="defer" src="static/reader.js"></script>'
JS_CLASS_SCRIPT = "<script>document.documentElement.classList.add('js');</script>"
REDIRECT_SCRIPTS = (
    '<script defer="defer" src="static/historical-redirects-data.js"></script>'
    '<script defer="defer" src="static/historical-redirects.js"></script>'
)


def link_base(page, html):
    """Directory that relative links on the page resolve against."""
    base = re.search(r'<base href="([^"]*)"', html)
    return (page.parent / base[1]).resolve() if base else page.parent.resolve()


def site_link(page, html, site, target):
    return os.path.relpath((site / target).resolve(), link_base(page, html)).replace(os.sep, "/")


def license_footer(page, html, site):
    path = page.relative_to(site).as_posix()
    kind = "lgpl" if path == LGPL_PAGE else "ko" if path.startswith("ko/") else "en"
    language = "ko" if kind == "ko" else "en"
    notices, details = LINK_TEXT[kind]
    text = FOOTER_TEXT[kind].format(
        notices=f'<a href="{site_link(page, html, site, NOTICES)}">{notices}</a>',
        lgpl=f'<a href="{site_link(page, html, site, "lean/LICENSE.txt")}">LGPL-2.1 text</a>',
        details=f'<a href="{LICENSE_URL}">{details}</a>',
    )
    return f'<footer class="license-notice" lang="{language}"><p>{text}</p></footer>'


def write_historical_redirects(stage, chapter_titles):
    """Write the historical redirect manifest, attach it to chapters, and emit retired stubs."""
    target_sections = {}
    for target_slug in {entry[0] for entry in HISTORICAL_CHAPTER_REDIRECTS.values()}:
        page_path = stage / target_slug / "index.html"
        if not page_path.is_file():
            continue
        html = page_path.read_text(encoding="utf-8")
        main = html[html.index("<main>"):html.index("</main>")]
        headings = re.findall(r'<h[1-3]\b[^>]*\bid="([^"]+)"', main)
        # A removed section can still be reached through its alias on a surviving passage.
        section_aliases = re.findall(
            r'<span id="((?:ch\d{2}|app-a[1-7])-s\d+)" data-current-passage="[^"]+">', main
        )
        target_sections[target_slug] = headings + section_aliases

    translated_slugs = []
    for u in ALL_UNITS:
        slug = unit_slug(u)
        ko_page = stage / "ko" / slug / "index.html"
        if ko_page.is_file() and "<main>" in ko_page.read_text(encoding="utf-8"):
            translated_slugs.append(slug)

    config = historical_redirect_config(translated_slugs, target_sections)
    payload = json.dumps(config, ensure_ascii=False, separators=(",", ":"))
    (stage / "static").mkdir(parents=True, exist_ok=True)
    (stage / "static" / "historical-redirects-data.js").write_text(
        f"globalThis.PL_HISTORICAL_REDIRECTS = {payload};\n", encoding="utf-8"
    )

    for u in ALL_UNITS:
        slug = unit_slug(u)
        for page_path in (stage / slug / "index.html", stage / "ko" / slug / "index.html"):
            if not page_path.is_file():
                continue
            html = page_path.read_text(encoding="utf-8")
            if READER_SCRIPT in html and REDIRECT_SCRIPTS not in html:
                page_path.write_text(
                    html.replace(READER_SCRIPT, REDIRECT_SCRIPTS + "\n    " + READER_SCRIPT, 1),
                    encoding="utf-8",
                )

    unit_by_slug = {unit_slug(u): u for u in ALL_UNITS}
    translated_set = set(translated_slugs)
    for old_slug, (target_slug, *_rest) in RETIRED_CHAPTER_REDIRECTS.items():
        target_unit = unit_by_slug[target_slug]
        target_title = (
            chapter_titles.get(target_unit) if isinstance(chapter_titles, dict) else None
        ) or unit_label_en(target_unit)
        en_target = f"{target_slug}/index.html"
        en_stub = (
            '<!doctype html><html lang="en"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width, initial-scale=1">'
            '<base href="../">'
            f'<meta name="historical-redirect-slug" content="{old_slug}">'
            f'<title>Moved · {escape(target_title)}</title>'
            '<script src="static/historical-redirects-data.js"></script>'
            '<script src="static/historical-redirects.js"></script>'
            f'<noscript><meta http-equiv="refresh" content="0; url={en_target}"></noscript>'
            '</head><body><main>'
            '<h1>This chapter has moved</h1>'
            f'<p>Continue to <a id="redirect-target" href="{en_target}">'
            f'{escape(unit_label_en(target_unit))} · {escape(target_title)}</a>.</p>'
            '</main></body></html>\n'
        )
        en_dest = stage / old_slug / "index.html"
        en_dest.parent.mkdir(parents=True, exist_ok=True)
        en_dest.write_text(en_stub, encoding="utf-8")

        ko_target = f"ko/{target_slug}/index.html" if target_slug in translated_set else en_target
        ko_note = (
            f'이 장은 <a id="redirect-target" href="{ko_target}">{escape(unit_label_ko(target_unit))}</a>로 이동했습니다.'
            if target_slug in translated_set
            else f'이 장은 <a id="redirect-target" href="{ko_target}">{escape(unit_label_ko(target_unit))} (영어 원문)</a>로 이동했습니다.'
        )
        ko_stub = (
            '<!doctype html><html lang="ko"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width, initial-scale=1">'
            '<base href="../../">'
            f'<meta name="historical-redirect-slug" content="{old_slug}">'
            '<title>장이 이동했습니다</title>'
            '<script src="static/historical-redirects-data.js"></script>'
            '<script src="static/historical-redirects.js"></script>'
            f'<noscript><meta http-equiv="refresh" content="0; url={ko_target}"></noscript>'
            '</head><body><main>'
            '<h1>이 장의 주소가 바뀌었습니다</h1>'
            f'<p>{ko_note}</p>'
            '</main></body></html>\n'
        )
        ko_dest = stage / "ko" / old_slug / "index.html"
        ko_dest.parent.mkdir(parents=True, exist_ok=True)
        ko_dest.write_text(ko_stub, encoding="utf-8")


def source_commit():
    try:
        commit = subprocess.check_output(
            ["git", "rev-parse", "--verify", "HEAD^{commit}"],
            cwd=ROOT, stderr=subprocess.DEVNULL, text=True,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        commit = ""
    if re.fullmatch(r"[0-9a-f]{40}", commit):
        return commit
    print("Warning: book source commit unavailable; recording unknown", file=sys.stderr)
    return "unknown"


def verify_typescript(repo_root=None, *, strict=False):
    base = Path(repo_root) if repo_root is not None else ROOT.parent
    ts_build = base / "ts" / "build.ts"
    tsconfig = base / "tsconfig.json"
    if not ts_build.is_file() or not tsconfig.is_file():
        return
    missing = [tool for tool in ("node", "tsc", "esbuild") if shutil.which(tool) is None]
    if missing:
        if strict or os.environ.get("REQUIRE_TS_TOOLCHAIN") == "1":
            raise RuntimeError(f"Missing TypeScript build tools: {', '.join(missing)}")
        print(
            f"Note: skipping TypeScript rebuild check ({', '.join(missing)} not in PATH); using checked-in static bundles",
            file=sys.stderr,
        )
        return
    subprocess.run(["tsc", "--noEmit", "-p", str(tsconfig)], cwd=base, check=True)
    subprocess.run(["node", str(ts_build), "--check"], cwd=base, check=True)


def build():
    verify_typescript()
    commit = source_commit()
    site = ROOT / "site"
    site.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "+PLBook"], cwd=ROOT, check=True)
    with TemporaryDirectory(dir=site) as work:
        out = Path(work)
        subprocess.run(["lake", "env", "lean", "--run", "Main.lean", "--output", str(out)],
                       cwd=ROOT, check=True)
        stage = out / "html-multi"
        for page in [stage / "index.html", *stage.glob("*/index.html")]:
            text = page.read_text().replace(', minimum-scale=1, maximum-scale=1', '')
            external = "https://cdn.jsdelivr.net/npm/marked@11.1.1/marked.min.js"
            if external in text:
                text = re.sub(r'<script src="' + re.escape(external) + r'"[^>]*>',
                                       '<script src="static/marked.min.js">', text)
            page.write_text(text)
        update_pages(stage)
        published = publish(stage, out)
        chapter_titles = titles()
        finish_chapters(stage, chapter_titles)
        annotate_first_terms(stage)
        if published is not None:
            ko_names, ko_rows, available = published
            write_contributions(stage, chapter_titles, ko_names, ko_rows, available)
        write_open_notes_snapshot(stage)
        write_reader_notes_snapshot(stage)
        write_lean_sources(stage)
        write_historical_redirects(stage, chapter_titles)
        enhance_lean_playground(stage)
        enhance_reader(stage)
        (stage / "release.json").write_text(
            json.dumps({"source_commit": commit}) + "\n", encoding="utf-8"
        )
        meta = f'<meta name="book-source-commit" content="{commit}">'
        for page in stage.rglob("*.html"):
            html = page.read_text(encoding="utf-8")
            html = HTML_OPEN_RE.sub(rf'<html\1 data-book-id="{BOOK_ID}">', html, count=1)
            if "</head>" in html:
                head_tags = meta + (JS_CLASS_SCRIPT if READER_SCRIPT in html and JS_CLASS_SCRIPT not in html else "")
                html = html.replace("</head>", f"{head_tags}</head>", 1)
            else:
                # Korean translation waiting pages omit the head tags.
                html = html.replace("<title>", f"{meta}<title>", 1)
            if "</main>" in html and "data-workbook-fullscreen" not in html:
                html = polish_page(html, is_chapter=False)
                head, tail = html.rsplit("</main>", 1)
                footer = license_footer(page, html, stage)
                if 'class="prev-next-buttons chapter-pager"' in head:
                    wrapper_end = re.search(r'</div>\s*$', head)
                    if wrapper_end is None:
                        raise ValueError(f'Missing chapter content wrapper: {page}')
                    split = wrapper_end.start()
                    head = head[:split] + footer + head[split:]
                else:
                    head += footer
                html = head + "</main>" + tail
            page.write_text(html, encoding="utf-8")
        destination = site / "html-multi"
        if destination.exists():
            destination.rename(out / "previous")
        stage.rename(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=["en"], default="en")
    parser.parse_args()
    build()
