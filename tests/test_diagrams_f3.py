# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.65.2"]
# ///
"""Run after building both revisions: uv run tests/test_diagrams_f3.py --baseline OLD_HTML_MULTI."""

import argparse
import re
import unittest
from pathlib import Path

from test_diagrams_v2 import AUDIT, CSS, ROOT, SITE, check_passages, passages, serve

DIAGRAMS = {
    22: ("ch22-bidirectional-typing", "Γ ⊢ t ⇒ T", "Γ, x:A ⊢ t ⇐ B"),
    23: ("ch23-let-polymorphism", "∀X.X → X", "r := f"),
    24: ("ch24-subtyping-variance", "T₁ <: S₁", "{}.x"),
    25: ("ch25-mutable-references", "Σ ⊆ Σ′", "l := true"),
    26: ("ch26-existential-packages", "X ∉ FV(Nat)", "X ∈ FV(X)"),
    27: ("ch27-control-and-effects", "λa.λk′.k a", "S → (A × S) + E"),
    28: ("ch28-linear-affine-types", "Γ = Γ₁ ⊎ Γ₂", "if true then x else unit", "x : Unit ∈ Γ"),
    29: ("ch29-safety-composition", "u′ | μ₁", "{!l, l} | μ₁"),
}


class FigureDirectives(unittest.TestCase):
    def test_one_localized_figure_per_chapter(self):
        for chapter, (scope, *_) in DIAGRAMS.items():
            for directory, prefix in (("PLBook", "Figure"), ("PLBook/Translations", "그림")):
                with self.subTest(chapter=chapter, edition=prefix):
                    source = (ROOT / directory / f"Ch{chapter}.lean").read_text(encoding="utf-8")
                    figures = re.findall(r'^:::figureDiagram "([^"]+)"\n([^\n]+)\n:::$', source, re.MULTILINE)
                    self.assertEqual(len(figures), 1)
                    name, caption = figures[0]
                    self.assertEqual(name, scope)
                    self.assertTrue(caption.startswith(f"{prefix} {chapter}.1. "))
                    self.assertEqual(bool(re.search("[가-힣]", caption)), prefix == "그림")
                    if chapter == 28:
                        self.assertIn(r"$`x : \mathsf{Unit} \in \Gamma`", caption)


def check_glyphs(session):
    root = session.send("DOM.getDocument")["root"]["nodeId"]
    for selector, families in (
        ("svg.dv2 text:not(.formula)", {"Pretendard", "Pretendard Variable"}),
        ("svg.dv2 .formula", {"JuliaMono"}),
    ):
        nodes = session.send("DOM.querySelectorAll", {"nodeId": root, "selector": selector})["nodeIds"]
        assert nodes, selector
        for node in nodes:
            fonts = session.send("CSS.getPlatformFontsForNode", {"nodeId": node})["fonts"]
            assert fonts and all(font["familyName"] in families and font["isCustomFont"]
                                 for font in fonts), (node, selector, fonts)


def check_variance_premises(svg):
    panel = svg.locator("g.s-arrow")
    assert panel.count() == 1, "expected one S-Arrow panel"
    assert panel.locator("text.heading").text_content() == "S-Arrow"
    premises = panel.locator("text.formula").all_text_contents()
    assert "S₂ <: T₂" in premises, ("S-Arrow result premise", premises)
    assert "T₂ <: S₂" not in premises, ("reversed S-Arrow result premise", premises)


def audit_page(page, session, chapter, spec, ko):
    scope, *formulas = spec
    assert page.locator("html").get_attribute("lang") == ("ko" if ko else "en")
    figure = page.locator("figure.pl-figure")
    assert figure.count() == 1
    assert figure.get_attribute("data-diagram") == scope
    assert figure.locator("figcaption").inner_text().startswith(f"{'그림' if ko else 'Figure'} {chapter}.1.")
    svg = figure.locator("svg.dv2")
    assert svg.get_attribute("viewBox").split()[:3] == ["0", "0", "680"]
    assert bool(re.search("[가-힣]", svg.locator("title").text_content())) == ko
    prose = svg.locator("text:not(.formula)").all_text_contents()
    assert not any(re.search(r"[ΓΣμλ∀∃⊎⊆↦→⇒⇐×⊢]|<:", label) for label in prose), prose
    runs = svg.locator(".formula").all_text_contents()
    assert all(any(value in run for run in runs) for value in formulas), (scope, formulas, runs)

    if chapter == 24:
        check_variance_premises(svg)
    paths = svg.locator("path[marker-end]").evaluate_all("paths => paths.map(path => path.getAttribute('d'))")
    assert all(len(re.findall(r"[Mm]", path)) == 1 for path in paths), (scope, paths)

    # Keep the complete 390/1440 matrix, plus a tablet check for the changed panel.
    widths = (390, 768, 1440) if chapter == 28 else (390, 1440)
    for width in widths:
        page.set_viewport_size({"width": width, "height": 900})
        for mode in ("light", "dark", "forced-colors", "print"):
            page.emulate_media(media="print" if mode == "print" else "screen",
                               color_scheme="dark" if mode == "dark" else "light",
                               forced_colors="active" if mode == "forced-colors" else "none")
            print(chapter, ko, width, mode, flush=True)
            result = page.evaluate(AUDIT, mode)
            assert result["smallestPx"] >= 10.5, (scope, width, mode, result)
            check_glyphs(session)
            if mode == "print":
                # A narrow preview can already overflow on the manuscript's wide
                # display math. Audit the figure bounds separately (AUDIT) and
                # verify that the figure has not increased the page extent.
                assert figure.evaluate("""el => {
                  const withFigure = document.documentElement.scrollWidth;
                  el.style.display = 'none';
                  const withoutFigure = document.documentElement.scrollWidth;
                  el.style.removeProperty('display');
                  return withFigure <= withoutFigure;
                }"""), (scope, width, mode)
            else:
                assert page.evaluate("document.documentElement.scrollWidth <= innerWidth"), (scope, width, mode)
            print(result, flush=True)
    page.add_style_tag(content=CSS)
    body_mm = page.evaluate("""() => {
      const article = document.createElement('article');
      article.className = 'print-chapter';
      article.append(document.querySelector('figure.pl-figure'));
      document.body.replaceChildren(article);
      return document.body.getBoundingClientRect().width * 25.4 / 96;
    }""")
    assert abs(body_mm - 168) < 0.02, body_mm
    print(chapter, ko, "A4", page.evaluate(AUDIT, "print"), flush=True)
    check_glyphs(session)


def main():
    from playwright.sync_api import sync_playwright

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    args = parser.parse_args()
    check_passages(args.baseline)
    for chapter in DIAGRAMS:
        for edition in ("", "ko"):
            path = Path(edition) / f"chapter-{chapter:02}" / "index.html"
            before = passages((args.baseline / path).read_text(encoding="utf-8"))
            after = passages((SITE / path).read_text(encoding="utf-8"))
            assert before and before == after, (path, before - after, after - before)
            print(path, len(before), "unchanged public passage IDs", flush=True)
    with serve(SITE) as base, sync_playwright() as api:
        browser = api.chromium.launch()
        page = browser.new_page()
        session = page.context.new_cdp_session(page)
        session.send("DOM.enable")
        session.send("CSS.enable")
        page.route("**/*", lambda route: route.continue_()
                   if route.request.url.startswith(base + "/") else route.abort())
        for chapter, spec in DIAGRAMS.items():
            for prefix in ("", "ko/"):
                response = page.goto(f"{base}/{prefix}chapter-{chapter:02}/index.html")
                assert response and response.ok, (prefix, chapter)
                audit_page(page, session, chapter, spec, bool(prefix))
        browser.close()


if __name__ == "__main__":
    main()
