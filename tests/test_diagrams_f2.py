# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.65.2"]
# ///
"""Audit Wave F-2 after a site build against an unchanged --baseline build."""
import argparse
from pathlib import Path

from test_diagrams_v2 import AUDIT, CSS, SITE, check_fonts, passages, serve

# These strings are the visible results from the manuscript's worked examples.
FIGURES = {
    14: ("ch14-substitution-capture", ("λy.y y", "λz.y z")),
    15: ("ch15-cbv-vs-cbn", ("u → u", "(λz.z) id →ₙ id")),
    16: ("ch16-cek-machine", ()),
    17: ("ch17-arithmetic-type-safety", ("⊢ pred (succ 0) : Nat", "pred (succ false)")),
    18: ("ch18-debruijn-shifting", ("λ:Bool. 1", "λ:Bool. 0")),
    19: ("ch19-stlc-type-safety", ("inc 0 → succ 0", "true 0")),
    20: ("ch20-products-sums", ("{0, true}.2 → true", "inr true as Nat + Bool")),
    21: ("ch21-fix-patterns", (
        "fix (λx:T₁.t₂)", "[x↦fix (λx:T₁.t₂)]t₂", "Ω_T → Ω_T", "Cons(0, Nil)",
    )),
}
CEK_HEADINGS = {
    "en": "In a Return state, the top continuation frame selects the next transition",
    "ko": "반환 상태에서는 연속의 맨 위 프레임이 다음 전이를 결정한다",
}

VISIBLE = """scope => {
  const figures = document.querySelectorAll('figure[data-diagram="' + scope + '"]');
  if (figures.length !== 1) throw Error(scope + ': expected one figure');
  const figure = figures[0], svg = figure.querySelector('svg.dv2');
  if (!svg || svg.viewBox.baseVal.width !== 680) throw Error(scope + ': wrong v2 grid');
  const frame = svg.parentElement;
  const ids = svg.getAttribute('aria-labelledby').split(/\\s+/);
  if (ids.join(' ') !== scope + '-title ' + scope + '-desc' ||
      frame.getAttribute('aria-labelledby') !== ids[0])
    throw Error(scope + ': wrong accessible references');
  const labels = [...svg.querySelectorAll('text')];
  for (const label of labels) {
    for (const node of label.childNodes) {
      if (node.nodeType === Node.TEXT_NODE && /[↦⟨⟩λ⟶⊢×+↑Ω→βασΓ₀₁₂ₙ✓✗]/u.test(node.data) &&
          !label.classList.contains('formula') && scope !== 'ch16-cek-machine')
        throw Error(scope + ': math outside formula: ' + node.data);
    }
  }
  return {
    caption: figure.querySelector('figcaption').textContent.trim(),
    heading: svg.querySelector('text.heading').textContent,
    labels: labels.map(label => label.textContent),
    bodyWidth: document.body.getBoundingClientRect().width,
    scrollWidth: document.documentElement.scrollWidth,
    innerWidth,
  };
}"""

A4 = """() => {
  const article = document.createElement('article');
  article.className = 'print-chapter';
  article.append(...document.querySelectorAll('figure.pl-figure'));
  document.body.replaceChildren(article);
}"""


def check_passages(baseline: Path) -> None:
    """Compare every public passage and alias in both editions."""
    assert (baseline / "release.json").is_file(), baseline
    compared = 0
    for old in sorted(baseline.rglob("index.html")):
        ids = passages(old.read_text())
        if ids:
            relative = old.relative_to(baseline)
            actual = passages((SITE / relative).read_text())
            assert ids == actual, (relative, "missing", ids - actual, "added", actual - ids)
            compared += len(ids)
    assert compared > 0
    print(f"Public passage IDs and aliases unchanged: {compared}", flush=True)


def check_visible(page, chapter: int, lang: str, *, a4: bool = False) -> None:
    scope, expected = FIGURES[chapter]
    observed = page.evaluate(VISIBLE, scope)
    if chapter == 16:
        assert observed["heading"] == CEK_HEADINGS[lang], observed
    else:
        prefix = "그림" if lang == "ko" else "Figure"
        assert observed["caption"].startswith(f"{prefix} {chapter}.1."), observed
        assert all(any(value in label for label in observed["labels"]) for value in expected), observed
    if a4:
        assert abs(observed["bodyWidth"] - 168 * 96 / 25.4) < 0.1, observed


def check_formula_fonts(session) -> None:
    """Require JuliaMono for formula runs, including individual tspans."""
    root = session.send("DOM.getDocument")["root"]["nodeId"]
    nodes = session.send("DOM.querySelectorAll", {
        "nodeId": root, "selector": "svg.dv2 :is(text, tspan).formula",
    })["nodeIds"]
    assert nodes
    for node in nodes:
        fonts = session.send("CSS.getPlatformFontsForNode", {"nodeId": node})["fonts"]
        assert fonts and all(font["familyName"] == "JuliaMono" for font in fonts), (node, fonts)


def main() -> None:
    from playwright.sync_api import sync_playwright

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    args = parser.parse_args()
    check_passages(args.baseline)
    with serve(SITE) as base, sync_playwright() as api:
        browser = api.chromium.launch()
        page = browser.new_page()
        session = page.context.new_cdp_session(page)
        session.send("DOM.enable")
        session.send("CSS.enable")
        page.route("**/*", lambda route: route.continue_()
                   if route.request.url.startswith(base + "/") else route.abort())
        for chapter in FIGURES:
            for lang, prefix in (("en", ""), ("ko", "/ko")):
                path = f"{prefix}/chapter-{chapter}/index.html"
                page.goto(base + path)
                for width in (390, 1440):
                    page.set_viewport_size({"width": width, "height": 900})
                    for mode in ("light", "dark", "forced-colors", "print"):
                        page.emulate_media(
                            media="print" if mode == "print" else "screen",
                            color_scheme="dark" if mode == "dark" else "light",
                            forced_colors="active" if mode == "forced-colors" else "none",
                        )
                        check_visible(page, chapter, lang)
                        result = page.evaluate(AUDIT, mode)
                        check_fonts(session)
                        check_formula_fonts(session)
                        print(path, width, mode, result, flush=True)
                page.add_style_tag(content=CSS)
                page.evaluate(A4)
                check_visible(page, chapter, lang, a4=True)
                result = page.evaluate(AUDIT, "print")
                check_fonts(session)
                check_formula_fonts(session)
                print(path, "A4", result, flush=True)
        browser.close()


if __name__ == "__main__":
    main()
