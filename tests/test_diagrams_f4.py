# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.65.2"]
# ///
"""Audit Wave F-4 after the site build with --baseline OLD_HTML_MULTI."""

import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from test_diagrams_v2 import AUDIT, CSS, ROOT, SITE, passages, serve

FIGURES = {
    "Ch30": ("ch30-logical-relations", "30.1", "γ(t) ∈ R_T"),
    "Ch31": ("ch31-counter-representations", "31.1", "n ≈ (a,b)"),
    "Ch32": ("ch32-initial-algebra", "32.1", "φ ∘ h_A = h_B"),
    "Ch33": ("ch33-scott-induction", "33.1", "⊔ₙ fⁿ(⊥) = lfp(f)"),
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

PASSAGE_PAGES = {
    Path(language) / slug / "index.html"
    for language in ("", "ko")
    for slug in (
        *(f"chapter-{number:02}" for number in range(1, 38)),
        *(f"appendix-a{number}" for number in range(1, 8)),
    )
}
MIN_PASSAGE_IDS = 16_000


def release_sha(site: Path) -> str:
    release = json.loads((site / "release.json").read_text())
    sha = release.get("source_commit") if isinstance(release, dict) else None
    assert isinstance(sha, str) and re.fullmatch(r"[0-9a-f]{40}", sha), (
        site, "invalid release SHA", sha
    )
    return sha


def passage_index(site: Path) -> dict[Path, set[str]]:
    index = {}
    for page in site.rglob("index.html"):
        ids = passages(page.read_text())
        if ids:
            index[page.relative_to(site)] = ids
    absent = PASSAGE_PAGES - index.keys()
    assert not absent, (site, "missing passage pages", sorted(absent))
    count = sum(map(len, index.values()))
    assert count >= MIN_PASSAGE_IDS, (site, "too few passage IDs", count)
    return index


def check_passages(baseline: Path, candidate: Path) -> None:
    old_sha = release_sha(baseline)
    new_sha = release_sha(candidate)
    assert old_sha != new_sha, ("baseline and candidate share release SHA", old_sha)
    old_index = passage_index(baseline)
    new_index = passage_index(candidate)
    for path, ids in old_index.items():
        missing = ids - new_index.get(path, set())
        assert not missing, (path, "lost passage IDs", sorted(missing))
    print(f"Compared {sum(map(len, old_index.values()))} passage IDs on {len(old_index)} pages")


class PassageBaseline(TestCase):
    def test_rejects_invalid_release_empty_site_and_candidate_as_baseline(self):
        with TemporaryDirectory() as directory:
            baseline = Path(directory) / "baseline"
            candidate = Path(directory) / "candidate"
            baseline.mkdir()
            candidate.mkdir()
            (baseline / "release.json").write_text("{}")
            (candidate / "release.json").write_text(json.dumps({"source_commit": "b" * 40}))
            with self.assertRaisesRegex(AssertionError, "invalid release SHA"):
                check_passages(baseline, candidate)
            (baseline / "release.json").write_text(json.dumps({"source_commit": "a" * 40}))
            with self.assertRaisesRegex(AssertionError, "missing passage pages"):
                check_passages(baseline, candidate)
            with self.assertRaisesRegex(AssertionError, "share release SHA"):
                check_passages(candidate, candidate)

    def test_rejects_sites_with_all_pages_but_too_few_ids(self):
        with TemporaryDirectory() as directory:
            site = Path(directory)
            for relative in PASSAGE_PAGES:
                path = site / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('<p id="only" data-passage="only">passage</p>')
            with self.assertRaisesRegex(AssertionError, "too few passage IDs"):
                passage_index(site)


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
    formulas = figure.locator("svg .formula").all_text_contents()
    assert marker in formulas, (scope, marker)
    if scope == "ch33-scott-induction":
        assert "⋯" in formulas, (scope, "missing continuation of the chain")
    if scope == "ch36-adequacy-fixed-point":
        lemma = "보조정리 35.9" if "/ko/" in page.url else "Lemma 35.9"
        assert lemma in figure.locator("svg text").all_text_contents(), (scope, lemma)
        assert "f ◁_(T→T) h" in formulas, (scope, "missing arrow-clause premise")
        assert "B-Fix · h w ⇓ v ⇒ w ⇓ v" in formulas, (scope, "missing evaluation implication")
    for arrow in figure.locator("svg path.arrow, svg path[marker-end]").evaluate_all(
        """paths => paths.map(path => ({
          data: path.getAttribute('d') || '',
          marker: path.getAttribute('marker-end'),
        }))"""
    ):
        # marker-end supplies a tip only to the final subpath.
        assert len(re.findall(r"[Mm]", arrow["data"])) == 1, (scope, "one subpath per arrow", arrow)
        assert arrow["marker"] == f"url(#{scope}-arrow)", (scope, "missing arrow tip", arrow)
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
    check_passages(args.baseline, SITE)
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
