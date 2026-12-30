"""Publish the checked Lean modules and the in-chapter proof blocks as readable HTML."""
from html import escape, unescape
from pathlib import Path
import re
import shutil

BOOK = Path(__file__).resolve().parent / "PLBook"
DECLARATION = re.compile(
    r"^(?:@\[[^\]]+\] )*(?:(?:private|noncomputable|protected) )*"
    r"(?:inductive|structure|theorem|lemma|abbrev|def)\s+([\w']+(?:\.[\w']+)*)"
)
# Constructors referenced by name on the IMP card.
CONSTRUCTOR = re.compile(r"^  \| (cexec_\w+)\s*:")

# Ordered Part groups and concise bilingual metadata for the 18 formalization modules.
# Tuple format: (stem, primary_chapter_num, ch_label_en, ch_label_ko, desc_en, desc_ko)
MODULE_GROUPS = (
    (
        "part-1",
        "Part 1 · IMP",
        "1부 · 명령형 언어와 세 가지 의미론",
        (
            ("Language", 1, "Ch. 1–2", "1–2장", "IMP syntax, states, and big-step semantics", "IMP 구문·상태·큰걸음 의미론"),
            ("Arithmetic", 1, "Ch. 1", "1장", "Arithmetic evaluation, correspondence, coincidence", "산술식 평가·대응·일치 정리"),
            ("Determinacy", 2, "Ch. 2–3", "2–3장", "Big-step command properties and determinacy", "명령 큰걸음 성질과 결정성"),
            ("Paths", 4, "Ch. 4–5", "4–5장", "Small-step transitions, infinite paths, agreement", "작은걸음·무한 경로·큰걸음 일치"),
            ("Equivalence", 6, "Ch. 6", "6장", "Program equivalence, congruence, loop unfolding", "프로그램 동치·합동성·루프 펼침"),
            ("Denotation", 7, "Ch. 7–8", "7–8장", "State transformers and Kleene least fixed points", "상태 변환기와 최소 고정점"),
            ("Correspondence", 9, "Ch. 9", "9장", "Denotational ↔ operational equivalence", "표시적·운영적 의미론 일치"),
            ("Hoare", 10, "Ch. 10–12", "10–12장", "Hoare logic soundness, partial and total correctness", "Hoare 논리 건전성과 전체 정확성"),
        ),
    ),
    (
        "part-2",
        "Part 2 · Lambda",
        "2부 · 람다 계산과 타입 안전성",
        (
            ("CEK", 16, "Ch. 16", "16장", "Environments, closures, CEK ↔ CBV equivalence", "환경·클로저·CEK 기계 동치"),
            ("ArithSafety", 17, "Ch. 17", "17장", "Bool & Nat canonical forms, progress, preservation", "불리언·자연수 타입 안전성"),
            ("STLC", 18, "Ch. 18–20", "18–20장", "STLC substitution, weakening, products/sums, safety", "STLC 치환·약화·곱/합·안전성"),
            ("Unify", 22, "Ch. 22", "22장", "Constraint unification soundness, completeness, termination", "단일화 건전성·완전성·종료성"),
            ("Subtyping", 24, "Ch. 24", "24장", "Subtyping, subsumption, algorithmic subtyping", "서브타이핑·포섭·알고리즘적 판정"),
            ("Safety", 29, "Ch. 29", "29장", "Part 2 type safety synthesis", "2부 타입 안전성 종합"),
        ),
    ),
    (
        "part-3",
        "Part 3 · Logical Relations & Algebras",
        "3부 · 논리 관계와 초기 대수",
        (
            ("CounterClients", 31, "Ch. 31", "31장", "Untyped counter simulation", "비타입 카운터 시뮬레이션"),
            ("TypedCounter", 31, "Ch. 31", "31장", "Binary logical relation & representation independence", "이항 논리 관계와 표현 독립성"),
            ("Fold", 32, "Ch. 32", "32장", "Expression fold and universal property", "식의 접기와 보편 성질"),
            ("Algebra", 32, "Ch. 32", "32장", "Initial algebras and Lambek’s lemma", "초기 대수와 Lambek 보조정리"),
        ),
    ),
)

MODULE_META = {
    name: (group_id, ch_num, ch_en, ch_ko, desc_en, desc_ko)
    for group_id, _, _, items in MODULE_GROUPS
    for name, ch_num, ch_en, ch_ko, desc_en, desc_ko in items
}

SOURCE_CSS = """
:root {
  --lean-ink: #192631;
  --lean-muted: #526578;
  --lean-accent: #20554a;
  --lean-accent-dark: #163d35;
  --lean-border: #dfe6e9;
  --lean-surface: #f5f8f7;
}
* { box-sizing: border-box; }
body {
  margin: 0;
  font: 1rem/1.6 system-ui, -apple-system, BlinkMacSystemFont, "Apple SD Gothic Neo", "Noto Sans KR", "Noto Sans CJK KR", "Malgun Gothic", sans-serif;
  color: var(--lean-ink);
  background: #ffffff;
}
a { color: var(--lean-accent); }
a:hover { color: var(--lean-accent-dark); }
.lean-header {
  border-bottom: 1px solid #e4e9ec;
  background: #fafcfb;
}
.lean-header-inner {
  max-width: 72rem;
  margin: 0 auto;
  padding: 0.72rem 1.5rem;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 0.5rem 1rem;
}
.lean-nav {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.4rem 0.55rem;
  font-size: 0.92rem;
}
.lean-nav a {
  color: #2b3f4a;
  text-decoration: none;
  font-weight: 500;
}
.lean-nav a:hover,
.lean-nav a:focus-visible {
  color: var(--lean-accent);
  text-decoration: underline;
  text-underline-offset: 0.18em;
}
.lean-nav .lean-brand {
  font-weight: 650;
  color: #162a33;
}
.lean-nav .lean-sep {
  color: #95a5ae;
  user-select: none;
}
.lean-nav .lean-current {
  color: var(--lean-accent);
  font-weight: 600;
}
.lean-editions {
  display: inline-flex;
  align-items: center;
  gap: 0.45rem;
  font-size: 0.86rem;
}
.lean-edition-pill {
  display: inline-flex;
  align-items: center;
  padding: 0.24rem 0.62rem;
  border: 1px solid #cdd8d4;
  border-radius: 4px;
  background: #ffffff;
  color: #243b36;
  text-decoration: none;
  font-weight: 500;
  white-space: nowrap;
  transition: background-color 0.14s ease, border-color 0.14s ease;
}
.lean-edition-pill:hover,
.lean-edition-pill:focus-visible {
  background: #eef4f2;
  border-color: var(--lean-accent);
  color: var(--lean-accent-dark);
}
main {
  max-width: 72rem;
  margin: 0 auto;
  padding: 1.75rem 1.5rem 2.5rem;
}
h1 {
  margin: 0 0 0.45rem;
  font-size: clamp(1.4rem, 1.8vw + 0.95rem, 1.85rem);
  line-height: 1.28;
  letter-spacing: -0.015em;
  color: #162a33;
}
.lean-title-ko {
  font-weight: 500;
  font-size: 0.72em;
  color: var(--lean-muted);
}
.lean-intro {
  margin: 0.25rem 0 1.2rem;
  color: #3a4c59;
  font-size: 0.95rem;
  line-height: 1.62;
  max-width: 56rem;
  word-break: keep-all;
}
.lean-module-meta {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.35rem 0.5rem;
  margin: 0.25rem 0 0.95rem;
  color: var(--lean-muted);
  font-size: 0.92rem;
  word-break: keep-all;
}
.lean-module-meta .lean-ch-pill {
  display: inline-flex;
  align-items: center;
  padding: 0.14rem 0.55rem;
  border: 1px solid #c9dad4;
  border-radius: 999px;
  background: #eaf2ef;
  color: var(--lean-accent-dark);
  font-weight: 600;
  font-size: 0.82rem;
  font-variant-numeric: tabular-nums;
  text-decoration: none;
  transition: background-color 0.14s ease, border-color 0.14s ease;
}
.lean-module-meta a.lean-ch-pill:hover,
.lean-module-meta a.lean-ch-pill:focus-visible {
  background: #dceae5;
  border-color: var(--lean-accent);
  color: var(--lean-accent-dark);
}
.lean-group {
  margin: 2rem 0 0;
}
.lean-group:first-of-type {
  margin-top: 1.35rem;
}
.lean-group h2 {
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  gap: 0.35rem 0.7rem;
  margin: 0 0 0.35rem;
  padding-bottom: 0.45rem;
  border-bottom: 1.5px solid #d5e0dd;
  color: #1b433b;
  font-size: 1.06rem;
  font-weight: 650;
  letter-spacing: -0.01em;
}
.lean-group-ko {
  font-size: 0.88rem;
  font-weight: 500;
  color: var(--lean-muted);
}
.lean-module-list {
  list-style: none;
  margin: 0;
  padding: 0;
}
.lean-module-row {
  display: flex;
  align-items: center;
  gap: 0.65rem;
  border-bottom: 1px solid #e7ecee;
  transition: background-color 0.14s ease;
}
.lean-module-row:last-child {
  border-bottom-color: #dce4e7;
}
.lean-module-row:hover {
  background: #f4f7f6;
}
.lean-module-link {
  flex: 1 1 auto;
  min-width: 0;
  display: flex;
  align-items: baseline;
  gap: 0.75rem;
  padding: 0.62rem 0.55rem;
  color: #1f2933;
  text-decoration: none;
}
.lean-module-link:visited {
  color: #1f2933;
}
.lean-module-link:hover,
.lean-module-link:focus-visible {
  color: var(--lean-accent);
  text-decoration: none;
}
.lean-module-link:focus-visible {
  outline: 2px solid var(--lean-accent);
  outline-offset: -2px;
  border-radius: 3px;
}
.lean-ch-badge {
  flex: 0 0 5.3rem;
  font-size: 0.84rem;
  font-weight: 600;
  color: var(--lean-muted);
  font-variant-numeric: tabular-nums;
  white-space: nowrap;
}
.lean-module-link:hover .lean-ch-badge {
  color: var(--lean-accent);
}
.lean-module-info {
  flex: 1 1 auto;
  min-width: 0;
  display: flex;
  flex-direction: column;
  gap: 0.12rem;
}
.lean-module-name {
  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  font-size: 0.93rem;
  font-weight: 600;
  color: inherit;
  overflow-wrap: anywhere;
}
.lean-module-desc {
  font-size: 0.86rem;
  color: #4f606e;
  line-height: 1.45;
  word-break: keep-all;
}
.lean-row-playground {
  flex: none;
  margin-inline-end: 0.5rem;
  padding: 0.28rem 0.62rem;
  border: 1px solid #c3d0cc;
  border-radius: 4px;
  background: #ffffff;
  color: #1b433b;
  font-size: 0.8rem;
  font-weight: 550;
  text-decoration: none;
  white-space: nowrap;
  transition: background-color 0.14s ease, border-color 0.14s ease, color 0.14s ease;
}
.lean-row-playground:visited {
  color: #1b433b;
}
.lean-row-playground:hover,
.lean-row-playground:focus-visible {
  background: var(--lean-accent);
  border-color: var(--lean-accent);
  color: #ffffff;
}
pre {
  background: #f5f7f8;
  border: 1px solid #e2e8ec;
  border-radius: 5px;
  padding: 1rem 1.1rem;
  overflow-x: auto;
  tab-size: 2;
  font: 0.92rem/1.55 ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
}
code span:target {
  background: #fff1ac;
  outline: 2px solid #c18b17;
  scroll-margin-top: 3rem;
}
.license-notice {
  margin-top: 2.25rem;
  padding-top: 0.8rem;
  border-top: 1px solid #d5dbe0;
  font-size: 0.85rem;
  color: #4a5866;
}
.license-notice p { margin: 0; line-height: 1.5; }
@media screen and (max-width: 640px) {
  .lean-header-inner { padding: 0.65rem 1rem; }
  main { padding: 1.25rem 1rem 2rem; }
  .lean-module-row {
    flex-wrap: wrap;
    padding-bottom: 0.45rem;
  }
  .lean-module-link {
    width: 100%;
    gap: 0.5rem;
    padding: 0.55rem 0.35rem 0.25rem;
  }
  .lean-ch-badge {
    flex: 0 0 4.3rem;
    font-size: 0.8rem;
  }
  .lean-row-playground {
    display: inline-flex;
    align-items: center;
    min-height: 2.25rem;
    margin-top: 0.2rem;
    margin-inline-start: 4.85rem;
    margin-bottom: 0.25rem;
    padding: 0.36rem 0.78rem;
  }
  pre {
    padding: 0.8rem;
    font-size: 0.84rem;
  }
}

@media screen and (forced-colors: none) {
  html[data-textbook-dark] {
    color-scheme: dark;
    --lean-ink: #e6edf3;
    --lean-muted: #abbac7;
    --lean-accent: #9be3cb;
    --lean-accent-dark: #c2f3e2;
    --lean-border: #516471;
    --lean-surface: #202a32;
    --lean-canvas: #151a20;
    --lean-hover: #293641;
    --textbook-bg: #151a20;
    --textbook-ink: #e6edf3;
    --textbook-muted: #abbac7;
    --textbook-link: #9be3cb;
    --textbook-surface: #202a32;
    --textbook-raised: #293641;
    --textbook-border: #516471;
  }
  :where(html[data-textbook-dark]) body { background: var(--lean-canvas); color: var(--lean-ink); }
  :where(html[data-textbook-dark]) :is(.lean-header, .lean-edition-pill, .lean-module-meta .lean-ch-pill, pre, .lean-row-playground) {
    background: var(--lean-surface);
    border-color: var(--lean-border);
    color: var(--lean-ink);
  }
  :where(html[data-textbook-dark]) :is(.lean-nav .lean-brand, .lean-nav a, .lean-module-link:visited, .lean-module-link, h1) {
    color: var(--lean-ink);
  }
  :where(html[data-textbook-dark]) :is(.lean-intro, .lean-module-desc, .license-notice) { color: var(--lean-muted); }
  :where(html[data-textbook-dark]) :is(.lean-group h2, .lean-row-playground:visited) { color: var(--lean-accent); }
  :where(html[data-textbook-dark]) :is(.lean-group h2, .lean-module-row, .lean-module-row:last-child, .license-notice) {
    border-color: var(--lean-border);
  }
  :where(html[data-textbook-dark]) :is(.lean-module-row:hover, .lean-edition-pill:hover, .lean-edition-pill:focus-visible,
      .lean-module-meta a.lean-ch-pill:hover, .lean-module-meta a.lean-ch-pill:focus-visible,
      .lean-row-playground:hover, .lean-row-playground:focus-visible) {
    background: var(--lean-hover);
    color: var(--lean-accent);
  }
  :where(html[data-textbook-dark]) code span:target { color: #fff3bb; background: #493b18; }
}
""".lstrip()

THEME_BOOTSTRAP_SCRIPT = (
    "<script>(() => {"
    "const d=matchMedia('(prefers-color-scheme: dark)'),f=matchMedia('(forced-colors: active)');"
    "function r(){"
    "const b=document.documentElement.dataset.bookId||'programming-languages';"
    "const k=(b==='programming-languages'?'pl':b)+'-reader:theme';"
    "for(const n of['textbook-reader:theme',k,'pl-reader:theme']){"
    "try{const v=localStorage.getItem(n);if(v!==null){const m=JSON.parse(v);"
    "if(m==='light'||m==='dark'||m==='system')return m;}}catch{}}"
    "return'system';}"
    "function s(){const m=r();"
    "document.documentElement.toggleAttribute('data-textbook-dark',!f.matches&&(m==='dark'||(m==='system'&&d.matches)));}"
    "s();d.addEventListener('change',s);f.addEventListener('change',s);addEventListener('storage',s);"
    "})();</script>"
)


def document(title, content, *, is_index=False, heading_html=None):
    trail = (
        '<span class="lean-current">Lean 4 sources</span>'
        if is_index
        else '<a href="index.html">Lean 4 sources</a>'
    )
    h1 = heading_html if heading_html is not None else escape(title)
    page_title = "Lean 4 sources · Programming Languages" if is_index else f"{escape(title)} · Lean sources"
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{page_title}</title>{THEME_BOOTSTRAP_SCRIPT}<link rel="stylesheet" href="source.css"></head>
<body><header class="lean-header"><div class="lean-header-inner">
<nav class="lean-nav" aria-label="Breadcrumb"><a class="lean-brand" href="../index.html">Programming Languages</a><span class="lean-sep" aria-hidden="true">/</span>{trail}</nav>
<div class="lean-editions" aria-label="Return to textbook"><a class="lean-edition-pill" href="../index.html">← English book</a><a class="lean-edition-pill" lang="ko" href="../ko/index.html">← 한국어판 목차</a></div>
</div></header>
<main><h1>{h1}</h1>{content}</main></body></html>
"""


def _render_module_row(name, title, ch_label="", desc_en="", desc_ko=""):
    badge = f'<span class="lean-ch-badge">{escape(ch_label)}</span>' if ch_label else ""
    desc_parts = [p for p in (desc_en, desc_ko) if p]
    desc = f'<span class="lean-module-desc">{" · ".join(escape(p) for p in desc_parts)}</span>' if desc_parts else ""
    return (
        f'<li class="lean-module-row" data-lean-module="{escape(name, quote=True)}">'
        f'<a class="lean-module-link" href="{escape(name, quote=True)}.html">'
        f'{badge}<span class="lean-module-info"><strong class="lean-module-name">{escape(title)}</strong>{desc}</span>'
        f'</a></li>'
    )


def _render_index_body(modules, titles):
    intro = (
        '<p class="lean-intro">'
        'Machine-checked Lean 4 modules backing the textbook, grouped by part. '
        '<span lang="ko">교재의 기계 검증된 Lean 4 모듈을 부별로 정리했습니다. 각 모듈을 눌러 증명 코드를 확인하거나 Playground에서 바로 실행할 수 있습니다.</span>'
        '</p>'
    )
    sections = []
    placed = set()
    for group_id, title_en, title_ko, items in MODULE_GROUPS:
        rows = []
        for name, _ch_num, ch_label, _ch_ko, desc_en, desc_ko in items:
            if name in modules:
                rows.append(_render_module_row(name, titles[name], ch_label, desc_en, desc_ko))
                placed.add(name)
        if rows:
            sections.append(
                f'<section class="lean-group" id="group-{group_id}">'
                f'<h2>{escape(title_en)} <span class="lean-group-ko" lang="ko">{escape(title_ko)}</span></h2>'
                f'<ul class="lean-module-list">{"".join(rows)}</ul>'
                f'</section>'
            )
    leftovers = [name for name in modules if name not in placed]
    if leftovers:
        rows = [_render_module_row(name, titles[name]) for name in leftovers]
        sections.append(
            '<section class="lean-group" id="group-other">'
            '<h2>Additional modules <span class="lean-group-ko" lang="ko">기타 모듈</span></h2>'
            f'<ul class="lean-module-list">{"".join(rows)}</ul>'
            '</section>'
        )
    return intro + "".join(sections)


def write_lean_sources(site):
    out = site / "lean"
    out.mkdir()
    imp = BOOK / "IMP"
    lam = BOOK / "Lambda"
    cat = BOOK / "Category"
    modules = {}
    titles = {}
    for subdir, prefix in ((imp, "PLBook.IMP"), (lam, "PLBook.Lambda"), (cat, "PLBook.Category")):
        if subdir.is_dir():
            for p in sorted(subdir.glob("*.lean")):
                modules[p.stem] = p.read_text()
                titles[p.stem] = f"{prefix}.{p.stem}"
    for block in re.findall(r"^```lean\n(.*?)^```$", (BOOK / "Ch31.lean").read_text(), re.M | re.S):
        namespace = re.search(r"^namespace (\w+)$", block, re.M)[1]
        if namespace in modules:
            modules[namespace] = modules[namespace] + "\n" + block
        else:
            modules[namespace] = block
        titles[namespace] = f"Ch. 31 · {namespace}"
    (out / "source.css").write_text(SOURCE_CSS, encoding="utf-8")
    shutil.copyfile(imp / "LICENSE.md", out / "LICENSE.txt")
    targets = {"lean/index.html"}
    for name, source in modules.items():
        url = f"lean/{name}.html"
        targets.add(url)
        lines = []
        for line in source.splitlines():
            declaration = DECLARATION.match(line) or CONSTRUCTOR.match(line)
            if declaration:
                targets.add(f"{url}#{declaration[1]}")
                anchor = escape(declaration[1], quote=True)
                lines.append(f'<span id="{anchor}">{escape(line)}</span>')
            else:
                lines.append(escape(line))
        meta_html = ""
        if name in MODULE_META:
            _, ch_num, ch_en, ch_ko, desc_en, desc_ko = MODULE_META[name]
            en_ch_href = f"../chapter-{ch_num:02d}/index.html"
            ko_ch_href = f"../ko/chapter-{ch_num:02d}/index.html"
            meta_html = (
                f'<p class="lean-module-meta">'
                f'<a class="lean-ch-pill" href="{en_ch_href}">← {escape(ch_en)}</a>'
                f'<a class="lean-ch-pill" lang="ko" href="{ko_ch_href}">← {escape(ch_ko)}</a>'
                f'<span>{escape(desc_en)} <span lang="ko">· {escape(desc_ko)}</span></span></p>'
            )
        listing = meta_html + "<pre><code>" + "\n".join(lines) + "\n</code></pre>"
        if name == "Language":
            listing += '<p><a href="LICENSE.txt">License for the adapted IMP definitions</a></p>'
        title = titles[name]
        (out / f"{name}.html").write_text(document(title, listing), encoding="utf-8")
    index_heading = 'Lean 4 sources <span class="lean-title-ko" lang="ko">· 형식화 소스</span>'
    (out / "index.html").write_text(
        document("Lean 4 sources", _render_index_body(modules, titles), is_index=True, heading_html=index_heading),
        encoding="utf-8",
    )

    for page in site.glob("*/index.html"):
        for link in re.findall(r'href="(lean/[^"]+)"', page.read_text()):
            if unescape(link) not in targets:
                raise ValueError(f"{page.relative_to(site)} links to a missing Lean declaration: {link}")
