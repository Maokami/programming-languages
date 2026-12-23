# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.65.2"]
# ///
"""Audit the 22 Wave F-1 figures against the built, merged baseline.

Run after verify.sh: uv run tests/test_diagrams_f1.py --baseline OLD_HTML_MULTI
"""
import argparse
import json
from pathlib import Path

from test_diagrams_v2 import AUDIT, CSS, SITE, check_fonts, passages, serve

FIGURES = (
    ("ch03-determinism", ("σ₁ = σ₂", "σ′ = σ″")),
    ("ch04-smallstep-paths", ("⟨skip, σ[x↦1]⟩", "⟨skip; Ω, σ⟩")),
    ("ch05-big-vs-small", ("⟨skip; c₂, σ₁⟩ ⟶ ⟨c₂, σ₁⟩", "σ ⊢ c ⇓ σ′")),
    ("ch06-contextual-equiv", ("C[·] = · ; x := y", "x = 1", "x = 2")),
    ("ch07-information-order", ("⊥ ⊑ ⊥ ⊑ σ′", "σ′ ⊑ σ″    (σ′ ≠ σ″)")),
    ("ch08-denotational-imp", ("f_c₂†", "wₙ₊₁ = F(wₙ)")),
    ("ch09-operational-denotational", ("σ ⊢ c ⇓ σ′", "f_c(σ) = ⊥")),
    ("ch10-hoare-triples", ("⊨ {Q[e/x]} x := e {Q}", "x + 3 = 8")),
    ("ch11-loop-invariant", ("I ∧ F_b", "2a = i(i + 1) ∧ F_b ⇏ Q")),
    ("ch12-weakest-preconditions", ("P ⇒ wlp(c₁; c₂, Q)", "∃σ′, σ ⊢ c ⇓ σ′")),
    ("ch13-hoare-sound-complete", ("⊢H {P} c {Q}", "⊨ {P} c {Q}")),
)

FIGURE = r"""([scope, prefix, korean, expected]) => {
  const matching = document.querySelectorAll('figure[data-diagram="' + scope + '"]');
  if (matching.length !== 1) throw Error(scope + ': expected one published figure');
  const figure = matching[0];
  if (!figure.querySelector('figcaption').textContent.trim().startsWith(prefix))
    throw Error(scope + ': wrong caption');
  const svg = figure.querySelector('svg.dv2');
  if (svg.viewBox.baseVal.width !== 680) throw Error(scope + ': wrong v2 grid');
  const arrows = [...svg.querySelectorAll('path[marker-end]')];
  for (const arrow of arrows) {
    const d = arrow.getAttribute('d') ?? '';
    if ((d.match(/[Mm]/g) ?? []).length !== 1)
      throw Error(scope + ': expected a single subpath for arrow ' + d);
  }
  if (scope === 'ch04-smallstep-paths') {
    const endpoints = arrows.map(arrow => [
      arrow.getPointAtLength(0), arrow.getPointAtLength(arrow.getTotalLength()),
    ]);
    // The bottom panel connects the facing edges of the two configuration chips.
    const cycle = endpoints.filter(([start, end]) => start.y > 148 || end.y > 148);
    const hasArrow = (fromX, toX, y) => cycle.some(([start, end]) =>
      Math.abs(start.x - fromX) < 0.1 && Math.abs(start.y - y) < 0.1 &&
      Math.abs(end.x - toX) < 0.1 && Math.abs(end.y - y) < 0.1);
    if (cycle.length !== 2 || !hasArrow(264, 416, 253) || !hasArrow(416, 264, 265))
      throw Error(scope + ': expected both directed cycle arrows at their chip edges');
  }
  for (const node of svg.querySelectorAll('title, desc, text')) {
    if (/[가-힣]/.test(node.textContent) && !korean)
      throw Error(scope + ': Korean in the English SVG');
  }
  if (/[가-힣]/.test(svg.querySelector('title').textContent) !== korean)
    throw Error(scope + ': wrong SVG locale');
  const labels = [...svg.querySelectorAll('text')];
  for (const value of expected) {
    if (!labels.some(label => label.textContent.includes(value)))
      throw Error(scope + ': missing ' + value);
  }
  const math = /[↦⟨⟩⇓⟶⊑⊥⟦⟧⊢⊨α-ωΑ-Ω∀∧¬⇒⇔′₀-₉]/;
  for (const label of labels) {
    const walker = document.createTreeWalker(label, NodeFilter.SHOW_TEXT);
    for (let run; (run = walker.nextNode());) {
      if (math.test(run.data) && !run.parentElement.closest('.formula'))
        throw Error(scope + ': formula class missing on ' + run.data);
    }
  }
}"""

A4 = """() => {
  const article = document.createElement('article');
  article.className = 'print-chapter';
  article.append(...document.querySelectorAll('figure.pl-figure'));
  document.body.replaceChildren(article);
  const width = article.getBoundingClientRect().width;
  if (Math.abs(width - 168 * 96 / 25.4) > 1) throw Error('wrong A4 width ' + width);
}"""


def check_figures_present() -> None:
    for number, (scope, _) in enumerate(FIGURES, 3):
        for locale in ("", "ko"):
            path = SITE / locale / f"chapter-{number:02}" / "index.html"
            assert path.read_text().count(f'data-diagram="{scope}"') == 1, (path, scope)


def check_baseline(baseline: Path) -> None:
    assert baseline.resolve() != SITE.resolve(), "supply the pre-change baseline"
    page_count = id_count = 0
    for old in baseline.rglob("index.html"):
        page_count += 1
        ids = passages(old.read_text())
        id_count += len(ids)
        if ids:
            relative = old.relative_to(baseline)
            missing = ids - passages((SITE / relative).read_text())
            assert not missing, (relative, missing)
    assert page_count and id_count, ("empty baseline pages or passage IDs", page_count, id_count)
    old_commit = json.loads((baseline / "release.json").read_text())["source_commit"]
    new_commit = json.loads((SITE / "release.json").read_text())["source_commit"]
    assert old_commit and old_commit not in ("unknown", new_commit), "supply a distinct baseline build"


def audit(page, session, mode: str) -> dict:
    result = page.evaluate(AUDIT, mode)
    check_fonts(session)
    root = session.send("DOM.getDocument")["root"]["nodeId"]
    nodes = session.send("DOM.querySelectorAll", {
        "nodeId": root, "selector": ".dv2 .formula",
    })["nodeIds"]
    assert nodes, "no formula runs"
    for node in nodes:
        fonts = session.send("CSS.getPlatformFontsForNode", {"nodeId": node})["fonts"]
        assert fonts and all(font["familyName"] == "JuliaMono" for font in fonts), fonts
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    args = parser.parse_args()
    check_figures_present()
    check_baseline(args.baseline)

    from playwright.sync_api import sync_playwright

    with serve(SITE) as base, sync_playwright() as api:
        browser = api.chromium.launch()
        page = browser.new_page()
        session = page.context.new_cdp_session(page)
        session.send("DOM.enable")
        session.send("CSS.enable")
        page.route("**/*", lambda route: route.continue_()
                   if route.request.url.startswith(base + "/") else route.abort())
        for number, (scope, expected) in enumerate(FIGURES, 3):
            for locale in ("", "ko/"):
                path = f"{locale}chapter-{number:02}/index.html"
                page.goto(f"{base}/{path}")
                prefix = f"{'그림' if locale else 'Figure'} {number}.1."
                page.evaluate(FIGURE, [scope, prefix, bool(locale), expected])
                for width in (390, 1440):
                    page.set_viewport_size({"width": width, "height": 900})
                    for mode in ("light", "dark", "forced-colors", "print"):
                        page.emulate_media(
                            media="print" if mode == "print" else "screen",
                            color_scheme="dark" if mode == "dark" else "light",
                            forced_colors="active" if mode == "forced-colors" else "none",
                        )
                        print(path, width, mode, audit(page, session, mode), flush=True)
                page.add_style_tag(content=CSS)
                page.evaluate(A4)
                print(path, "A4", audit(page, session, "print"), flush=True)
        browser.close()


if __name__ == "__main__":
    main()
