import json
import re
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
from term_popovers import (
    anchor_rows,
    annotate_first_terms,
    annotate_page,
    glossary_index,
    term_slug,
)


class TermTests(unittest.TestCase):
    def setUp(self):
        self.terms = glossary_index()["terms"]

    def test_source(self):
        self.assertEqual(term_slug("Closure (of a function)"), "closure")
        self.assertEqual(term_slug("abstract syntax / concrete syntax"), "abstract-syntax")
        self.assertIn("state", self.terms["imp-state"]["aliases_en"])
        self.assertEqual(self.terms["command"]["first_chapter"], 2)
        self.assertEqual(sum(k.startswith("substitution-lemma") for k in self.terms), 2)
        for slug in self.terms:
            self.assertRegex(slug, "^[a-z0-9]+(-[a-z0-9]+)*$")

    def test_optional_translation(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Glossary.lean"
            self.assertIsNone(glossary_index(path)["terms"]["command"]["meaning_ko"])
            path.write_text("*\n  * command\n  * 명령\n  * 명령의 뜻\n  * 첫 사용\n")
            term = glossary_index(path)["terms"]["command"]
            self.assertEqual(term["meaning_ko"], "명령의 뜻")
            self.assertEqual(term["glossary_href_ko"], "ko/glossary/index.html#term-command")

    def test_stage(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "static").mkdir()
            glossary = root / "glossary/index.html"
            glossary.parent.mkdir()
            glossary.write_text("".join(f'<tr><td>{e["en"]}</td></tr>' for e in reversed(self.terms.values())))
            chapter = root / "chapter-02/index.html"
            chapter.parent.mkdir()
            chapter.write_text(
                '<head></head><main><section><aside class="key-terms"><table>'
                '<tr><td><a href="glossary/index.html#term-command">command</a></td>'
                '<td><code class="math inline">c</code></td><td>Instruction</td><td>2</td>'
                '</tr><tr><td>Unlinked notation</td></tr>'
                '<tr><td><a href="glossary/index.html#term-imp-state">state</a></td>'
                '<td>S</td><td>Earlier term</td><td>1</td></tr>'
                '</table></aside><p id="keep">command</p></section></main>'
            )
            annotate_first_terms(root)
            self.assertIn('<tr id="term-command"><td>command', glossary.read_text())
            self.assertIn('static/term-popover.js', chapter.read_text())
            self.assertIn('<p id="keep"><dfn', chapter.read_text())
            index = json.loads((root / "static/glossary-index.json").read_text())
            self.assertEqual(index["terms"]["command"]["symbol"], "c")

    def test_missing_rows_and_invalid_slug(self):
        with self.assertRaisesRegex(ValueError, "Missing glossary rows"):
            anchor_rows("", self.terms)
        with patch("term_popovers.terms", return_value={"!": {}}), self.assertRaisesRegex(ValueError, "slug"):
            glossary_index()

    def test_exclusions(self):
        tags = ["h1", "h2", "h3", "h4", "h5", "h6", "a", "code", "pre", "figure", "summary", "table", "button"]
        classes = ["chapter-guide", "key-terms", "chapter-appendix", "study", "katex", "math"]
        excluded = "".join(f"<{tag}><em>command</em></{tag}>" for tag in tags)
        excluded += "".join(f'<div class="x {name}">command</div>' for name in classes)
        prefix = f'command<main>command<section>{excluded}<p id="old">commander &amp; '
        suffix = "</strong> command</p></section>command</main>"
        source = prefix + "<strong>commands" + suffix
        expected = prefix + '<strong><dfn class="term-ref term-ref--new" data-term-id="command">commands</dfn>' + suffix
        self.assertEqual(annotate_page(source, self.terms, 2, False), expected)

    def test_limit(self):
        old = " ".join(f"word{i}" for i in range(13))
        rows = {f"word{i}": {"first_chapter": 1, "aliases_en": [f"word{i}"]} for i in range(13)}
        body = f"<main><section>{old} {old} command closure</section></main>"
        out = annotate_page(body, {**self.terms, **rows}, 2, False)
        self.assertEqual(out.count("term-ref--recall"), 12)
        self.assertEqual(out.count("term-ref--new"), 1)
        self.assertNotIn('data-term-id="word12"', out)
        self.assertEqual(re.sub(r'</?(?:span|dfn)\b[^>]*>', '', out), body)

    def test_omitted_table_cell_end_tag(self):
        # Verso's split TOC uses optional </td> before an unnumbered section.
        table = '<table><tr><td class="num"><td>command</td></tr></table>'
        page = table + '<main><section>' + table + '<br/><p>command</p></section></main>'
        result = annotate_page(page, self.terms, 2, False)
        self.assertEqual(result.count(table), 2)
        self.assertIn('<p><dfn class="term-ref term-ref--new"', result)

    def test_local_gloss(self):
        card = ('<aside class="key-terms"><table><tr><td><a href="glossary/index.html#term-command">'
                '명령</a></td><td>c</td><td>상태를 "변경"</td><td>2</td></tr></table></aside>')
        page = "<main><section>" + card + "명령어 명령은 명령</section></main>"
        result = annotate_page(page, self.terms, 2, True)
        self.assertIn('data-gloss="상태를 &quot;변경&quot;">명령</dfn>은', result)
        self.assertEqual(result.count('data-term-id='), 1)
