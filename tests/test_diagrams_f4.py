# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.65.2"]
# ///
"""Audit Wave F-4 after the site build with --baseline OLD_HTML_MULTI."""

import argparse
from pathlib import Path
from unittest import TestCase

from test_diagrams_v2 import AUDIT, CSS, ROOT, SITE, check_passages, serve

FIGURES = {
    "Ch30": ("ch30-logical-relations", "30.1", "γ(t) ∈ R_T"),
    "Ch31": ("ch31-counter-representations", "31.1", "n ≈ (a,b)"),
    "Ch32": ("ch32-initial-algebra", "32.1", "φ ∘ h_A = h_B"),
    "Ch33": ("ch33-scott-induction", "33.1", "lfp(f)"),
    "Ch34": ("ch34-pcf-soundness", "34.1", "⟦t⟧ = ⟦v⟧"),
    "Ch35": ("ch35-formal-approximation", "35.1", "f(d) ◁_S t u"),
    "Ch36": ("ch36-adequacy-fixed-point", "36.1", "lfp(f) ◁_T w"),
    "Ch37": ("ch37-full-abstraction", "37.1", "T₀ ≅ T₁"),
    "AppA1": ("app-a1-stack-fold", "A.1.1", "[9,11]"),
    "AppA2": ("app-a2-branch-exits", "A.2.1", "pc+|K|+d₁"),
    "AppA3": ("app-a3-command-contract", "A.3.1", "ccom(c)"),
    "AppA4": ("app-a4-abstract-join", "A.4.1", "{x↦7}"),
    "AppA5": ("app-a5-constant-propagation", "A.5.1", "σ ∈ γ(A)"),
    "AppA6": ("app-a6-loop-liveness", "A.6.1", "F(H) ⊆ H"),
    "AppA7": ("app-a7-dead-assignment", "A.7.1", "x ∉ {z}"),
}


class ManuscriptFigures(TestCase):
    def test_bilingual_directives(self):
        for unit, (scope, number, _) in FIGURES.items():
            for folder, label in (("", "Figure"), ("Translations", "그림")):
                with self.subTest(unit=unit, language=label):
                    source = (ROOT / "PLBook" / folder / f"{unit}.lean").read_text()
                    directive = f':::figureDiagram "{scope}"\n'
                    self.assertEqual(source.count(directive), 1)
                    self.assertIn(f"{directive}{label} {number}. ", source)


def check_fonts(session, scope):
    root = session.send("DOM.getDocument")["root"]["nodeId"]
    nodes = session.send("DOM.querySelectorAll", {
        "nodeId": root,
        "selector": f'figure[data-diagram="{scope}"] svg :is(text, tspan)',
    })["nodeIds"]
    assert nodes, scope
    for node in nodes:
        markup = session.send("DOM.getOuterHTML", {"nodeId": node})["outerHTML"]
        roles = markup.split(">", 1)[0]
        fonts = session.send("CSS.getPlatformFontsForNode", {"nodeId": node})["fonts"]
        expected = {"JuliaMono"} if 'class="formula' in roles else {
            "Pretendard", "Pretendard Variable", "JuliaMono",
        }
        assert fonts and all(
            font["isCustomFont"] and font["familyName"] in expected for font in fonts
        ), (scope, markup, fonts)


def audit(page, session, scope, marker, mode):
    result = page.evaluate(AUDIT, mode)
    assert result["scopes"].count(scope) == 1, result
    figure = page.locator(f'figure[data-diagram="{scope}"]')
    assert figure.locator("svg.dv2").get_attribute("viewBox").startswith("0 0 680 ")
    assert marker in figure.locator("svg .formula").all_text_contents(), (scope, marker)
    title = figure.locator("svg title").text_content()
    assert title and any("가" <= char <= "힣" for char in title) == ("/ko/" in page.url), scope
    unstyled_math = figure.locator("svg").evaluate(r"""svg =>
      [...svg.querySelectorAll('text, tspan')].filter(el => !el.closest('.formula'))
        .flatMap(el => [...el.childNodes].filter(node => node.nodeType === Node.TEXT_NODE))
        .map(node => node.data)
        .filter(text => /[α-ωΑ-Ω↦→⇒⇓⟨⟩⟦⟧⊢⊨⊥⊔⊆∈∉◁≅≈≠∘]/u.test(text))
    """)
    assert not unstyled_math, (scope, unstyled_math)
    check_fonts(session, scope)
    return result


def page_overflow(page):
    return page.evaluate("""async () => {
      await document.fonts.ready;
      return Math.max(0, document.documentElement.scrollWidth - innerWidth);
    }""")


def check_print_overflow(page, reference, url, width):
    # Narrow print-media emulation can expose a long formula in the existing
    # manuscript. Measure that same page at the base SHA before attributing
    # the overflow to the new figure. The A4 figure test below is strict.
    current = page_overflow(page)
    if current:
        reference.set_viewport_size({"width": width, "height": 900})
        reference.goto(url)
        previous = page_overflow(reference)
        assert current <= previous, (url, width, current, previous)
        print(f"Existing print overflow at {width}px: {previous}px → {current}px")


def main():
    from playwright.sync_api import sync_playwright

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--chrome", help="Chromium executable for the pod")
    args = parser.parse_args()
    check_passages(args.baseline)
    cases = 0
    with serve(SITE) as base, serve(args.baseline) as previous, sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=args.chrome)
        context = browser.new_context()
        page = context.new_page()
        reference = context.new_page()
        reference.emulate_media(media="print", color_scheme="light", forced_colors="none")
        session = context.new_cdp_session(page)
        session.send("DOM.enable")
        session.send("CSS.enable")
        context.route("**/*", lambda route: route.continue_()
                      if route.request.url.startswith((base + "/", previous + "/"))
                      else route.abort())
        for unit, (scope, number, marker) in FIGURES.items():
            slug = f"chapter-{unit[2:]}" if unit.startswith("Ch") else f"appendix-{unit[3:].lower()}"
            for prefix, label in (("", "Figure"), ("ko/", "그림")):
                page.goto(f"{base}/{prefix}{slug}/index.html")
                caption = page.locator(f'figure[data-diagram="{scope}"] figcaption')
                assert caption.inner_text().startswith(f"{label} {number}. "), scope
                for width in (390, 1440):
                    page.set_viewport_size({"width": width, "height": 900})
                    for mode in ("light", "dark", "forced-colors", "print"):
                        page.emulate_media(
                            media="print" if mode == "print" else "screen",
                            color_scheme="dark" if mode == "dark" else "light",
                            forced_colors="active" if mode == "forced-colors" else "none",
                        )
                        print(prefix + slug, width, mode, flush=True)
                        print(audit(page, session, scope, marker, mode))
                        if mode == "print":
                            check_print_overflow(page, reference, f"{previous}/{prefix}{slug}/index.html", width)
                        cases += 1
                page.add_style_tag(content=CSS)
                page.evaluate("""() => {
                  const article = document.createElement('article');
                  article.className = 'print-chapter';
                  article.append(...document.querySelectorAll('figure.pl-figure'));
                  document.body.replaceChildren(article);
                }""")
                print(prefix + slug, "A4", audit(page, session, scope, marker, "print"))
                assert abs(page.locator("body").bounding_box()["width"] - 168 * 96 / 25.4) < 0.1
                assert page_overflow(page) == 0, (scope, "A4 page overflow")
                cases += 1
        browser.close()
    print(f"{cases} browser cases passed. Baseline public passage IDs preserved.")


if __name__ == "__main__":
    main()
