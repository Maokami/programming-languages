# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.65.2"]
# ///
"""After verify.sh, run uv run tests/test_diagrams_v2.py [--baseline OLD_HTML_MULTI].

The pre-build unittest discovery in verify.sh must not depend on a stale site.
Use the same Chromium and local HTTP server as print_book.py.
"""
import argparse
import re
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "verso"
SITE = ROOT / "site/html-multi"
sys.path.insert(0, str(ROOT))
from print_book import CSS, serve

# Public passage IDs and aliases at 9e340ef8. For manuscript revisions supply
# the previous build instead, so additional passages are allowed.
SNAPSHOT = {
    "chapter-01": "d97c26cbfc19614ef6c07a9ee9eca8a39a4cde80214d091501e5e9ff41cdb6fc",
    "chapter-02": "e272020bed2f6af112f0ddab7c54e44778680951d86d212a2ae63d6d436e9b93",
    "chapter-16": "f41037b6bfe5ba9223fc6b6377b6abd0b357c30228eeffe55d48615f75fa2652",
}
REQUIRED = {
    "chapter-01": "ch01-syntax",
    "chapter-02": "ch02-bigstep-flow",
    "chapter-16": "ch16-cek-machine",
}


def passages(html: str) -> set[str]:
    return set(re.findall(r' id="([^"]+)" data-(?:passage\b|current-passage=)', html))


def check_passages(baseline: Path | None) -> None:
    if baseline:
        assert (baseline / "release.json").exists()
        for old in baseline.rglob("index.html"):
            path = old.relative_to(baseline)
            ids = passages(old.read_text())
            if ids:
                missing = ids - passages((SITE / path).read_text())
                assert not missing, (path, missing)
    else:
        for slug, digest in SNAPSHOT.items():
            for lang in ("", "ko"):
                ids = passages((SITE / lang / slug / "index.html").read_text())
                actual = sha256("\n".join(sorted(ids)).encode()).hexdigest()
                assert actual == digest, (lang, slug, "passage IDs changed", actual)


# Exercise the actual nested radio groups, including every possible loop start.
TRACES = r"""() => {
  const select = (group, i, size) => {
    const buttons = [...group.querySelectorAll(':scope > label > input[type=radio]')];
    if (buttons.length !== size) throw Error('wrong step count ' + size);
    buttons[i].click();
    const visible = [...group.children].filter(el => el.matches('div') && el.getClientRects().length);
    if (visible.length !== 1 || visible[0] !== buttons[i].parentNode.nextElementSibling)
      throw Error('wrong trace panel ' + i);
    return visible[0];
  };
  const loop = document.querySelector('[data-diagram="ch02-bigstep-flow"] .pl-trace-options');
  if (document.querySelector('[data-diagram="ch02-bigstep-flow"]')) {
    for (let start=0; start<3; ++start) {
      const block = select(loop, start, 3);
      if (!block.firstChild.data.endsWith(String(2-start))) throw Error('wrong height');
      for (let x=start; x<=2; ++x) {
        const test = select(block.querySelector('.pl-trace-options'), x-start, 3-start);
        if (!test.textContent.startsWith(x+' < 2') || !test.textContent.includes(x===2?'WhileF':'WhileT'))
          throw Error('wrong guard ' + x);
      }
    }
  }
  if (document.querySelector('[data-diagram="ch16-cek-machine"]')) {
    const rows = document.querySelector('[data-diagram="ch16-cek-machine"] .pl-trace-options');
    const rules = ['App','App','Abs','Arg','Abs','Call','Abs','Arg','Abs','Call','Var'];
    rules.forEach((rule,i) => {
      if (!select(rows,i,12).innerText.includes('M-'+rule)) throw Error('wrong transition '+i);
    });
    if (!/c_id.*κ = halt.*(Final|종료)/s.test(select(rows,11,12).innerText))
      throw Error('wrong final state');
  }
}"""


AUDIT = r"""async mode => {
  const check = (ok, message) => { if (!ok) throw Error(message); };
  check(matchMedia('(forced-colors: active)').matches === (mode === 'forced-colors'), mode);
  check(matchMedia('print').matches === (mode === 'print'), mode);
  document.documentElement.toggleAttribute('data-textbook-dark', mode === 'dark');
  document.querySelectorAll('details:has(.pl-figure)').forEach(el => el.open = true);
  await document.fonts.ready;
  const ids = [...document.querySelectorAll('[id]')].map(el => el.id);
  check(new Set(ids).size === ids.length, 'duplicate page IDs');
  const luminance = rgb => {
    const channels = rgb.match(/^rgb\((\d+), (\d+), (\d+)\)$/);
    check(channels, 'expected opaque sRGB paint, got ' + rgb);
    const [r,g,b] = channels.slice(1).map(c => c / 255)
      .map(c => c <= .04045 ? c / 12.92 : ((c + .055) / 1.055) ** 2.4);
    return .2126*r + .7152*g + .0722*b;
  };
  const contains = (a,b) => a.left <= b.left && b.right <= a.right &&
                            a.top <= b.top && b.bottom <= a.bottom;
  const overlaps = (a,b) => a.left < b.right && b.left < a.right &&
                            a.top < b.bottom && b.top < a.bottom;
  let minimum = Infinity;
  const scopes = [];
  for (const figure of document.querySelectorAll('figure.pl-figure')) {
    const scope = figure.dataset.diagram;
    scopes.push(scope);
    check(figure.querySelectorAll('svg').length === 1, scope + ' expected one SVG');
    const svg = figure.querySelector('svg');
    check(svg && [640,680].includes(svg.viewBox.baseVal.width), scope + ' grid');
    for (const el of svg.querySelectorAll('[id],title,desc,marker'))
      check(el.id.startsWith(scope + '-'), scope + ' unscoped ' + el.id);
    for (const id of svg.getAttribute('aria-labelledby').split(/\s+/))
      check(svg.contains(document.getElementById(id)), 'missing ' + id);
    for (const path of svg.querySelectorAll('[marker-end]')) {
      const id = path.getAttribute('marker-end').slice(5,-1);
      check(svg.contains(document.getElementById(id)), 'missing marker ' + id);
    }
    const expected = {
      'ch01-syntax': ['(x - 4) + 1', 'x - (4 + 1)', '−1 + 1 = 0', '3 − 5 = −2'],
      'ch02-bigstep-flow': ['σ₁(x) = 1 → 1 + 3 = 4', '8 + 3 = 11', 'WhileT · h=2', 'h′ < h'],
      'ch16-cek-machine': ['Eval', 'Return', 'ρ′ = [x↦1]', '1 + 2 = 3', '99 + 2 = 101'],
    };
    for (const value of expected[scope] || [])
      check(svg.textContent.includes(value), scope + ' missing ' + value);
    const bounds = svg.getBoundingClientRect();
    const box = svg.viewBox.baseVal;
    const labels = [...svg.querySelectorAll('text')];
    check(bounds.width && labels.length, scope + ' empty');
    check(bounds.left >= 0 && bounds.right <= innerWidth, scope + ' outside viewport');
    const seen = [];
    for (const family of ['JuliaMono', 'Pretendard Variable'])
      check([...document.fonts].some(f => f.family.replaceAll('"','') === family && f.status === 'loaded'),
            'font not loaded ' + family);
    const paint = [...svg.querySelectorAll('rect,circle,path,polygon,ellipse')]
      .filter(n => !n.closest('defs') && getComputedStyle(n).fill !== 'none')
      .reverse();
    const inverse = svg.getScreenCTM().inverse();
    for (const el of labels) {
      const rect = el.getBoundingClientRect(), name = scope + ' ' + el.textContent;
      check(rect.width && rect.height && contains(bounds, rect) &&
            contains(figure.getBoundingClientRect(), rect), 'clipped ' + name);
      for (const x of [rect.left, rect.right]) for (const y of [rect.top, rect.bottom]) {
        const p = new DOMPoint(x,y).matrixTransform(inverse);
        check(p.x >= box.x && p.y >= box.y && p.x <= box.x+box.width &&
              p.y <= box.y+box.height, 'viewBox ' + name);
      }
      for (const [other, text] of seen)
        check(!overlaps(rect, other), 'overlap ' + name + ' / ' + text);
      seen.push([rect, name]);
      check(parseFloat(getComputedStyle(el).fontSize) >= 12, 'small ' + name);
      // Hit-test the painted shape under each label (including changed bindings).
      // Transform the sample into each shape's space without scrolling.
      // Scrolling here would invalidate every rectangle already recorded.
      for (const run of [el, ...el.querySelectorAll('tspan')]) {
        const r = run.getBoundingClientRect();
        const point = new DOMPoint(r.x+r.width/2, r.y+r.height/2);
        const bg = paint.find(n => n.isPointInFill(point.matrixTransform(n.getScreenCTM().inverse())));
        check(bg, 'missing background ' + name);
        for (const node of [run,bg]) {
          check(getComputedStyle(node).fillOpacity === '1', 'translucent paint ' + name);
          for (let n=node; n!==svg; n=n.parentNode)
            check(getComputedStyle(n).opacity === '1', 'translucent layer ' + name);
        }
        const fgL = luminance(getComputedStyle(run).fill), bgL = luminance(getComputedStyle(bg).fill);
        const ratio = (Math.max(fgL,bgL)+.05)/(Math.min(fgL,bgL)+.05);
        check(ratio >= 4.5, name + ' contrast ' + ratio);
        minimum = Math.min(minimum,ratio);
      }
    }
    if (scope === 'ch01-syntax') {
      check(figure.querySelector('span#ch01-syn-arrow') && !svg.querySelector('#ch01-syn-arrow'), 'alias');
    }
    if (mode === 'print')
      check(!figure.querySelector('.pl-trace')?.getClientRects().length, 'printed trace');
  }
  check(scopes.length, 'no diagrams');
  return {scopes, minimum};
}"""


def main() -> None:
    from playwright.sync_api import sync_playwright

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path)
    args = parser.parse_args()
    check_passages(args.baseline)
    pages = [p.relative_to(SITE) for p in SITE.rglob("index.html")
             if 'data-diagram="' in p.read_text()]
    for slug, scope in REQUIRED.items():
        for lang in ("", "ko"):
            path = Path(lang) / slug / "index.html"
            assert path in pages and f'data-diagram="{scope}"' in (SITE / path).read_text(), path
    with serve(SITE) as base, sync_playwright() as api:
        browser = api.chromium.launch()
        page = browser.new_page()
        page.route("**/*", lambda route: route.continue_()
                   if route.request.url.startswith(base + "/") else route.abort())
        for path in sorted(pages):
            page.goto(f"{base}/{path}")
            for width in (390, 1440):
                page.set_viewport_size({"width": width, "height": 900})
                for mode in ("light", "dark", "forced-colors", "print"):
                    page.emulate_media(media="print" if mode == "print" else "screen",
                                       color_scheme="dark" if mode == "dark" else "light",
                                       forced_colors="active" if mode == "forced-colors" else "none")
                    print(path, width, mode, flush=True)
                    print(page.evaluate(AUDIT, mode))
                    if mode == "light":
                        page.evaluate(TRACES)
            # Also lay out just the figures at the book's A4 content width.
            page.add_style_tag(content=CSS)
            page.evaluate("""() => {
              const article = document.createElement('article');
              article.className = 'print-chapter';
              article.append(...document.querySelectorAll('figure.pl-figure'));
              document.body.replaceChildren(article);
            }""")
            print(path, "A4", page.evaluate(AUDIT, "print"))
        browser.close()


if __name__ == "__main__":
    main()
