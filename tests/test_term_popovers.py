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
from translation import terms


class TermTests(unittest.TestCase):
    def setUp(self):
        self.terms = glossary_index()["terms"]

    def test_source(self):
        self.assertEqual(term_slug("Closure (of a function)"), "closure")
        self.assertEqual(term_slug("abstract syntax / concrete syntax"), "abstract-syntax")
        self.assertIn("state", self.terms["imp-state"]["aliases_en"])
        self.assertEqual(self.terms["command"]["first_chapter"], 2)
        self.assertEqual(self.terms["domain"]["en"], "domain")
        self.assertEqual(self.terms["domain-of-a-function-type"]["en"], "domain (of a function type)")
        self.assertIn("substitution-lemma-imp-expressions", self.terms)
        self.assertIn("substitution-lemma-typing", self.terms)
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

    def test_appended_homonym_keeps_original_address(self):
        first, second = "closure (of a function)", "closure (of a relation)"
        rows = {first: terms()[first]}
        with patch("term_popovers.terms", return_value=rows):
            before = glossary_index()["terms"]
            rows[second] = {**rows[first], "meaning": "A relation."}
            after = glossary_index()["terms"]
        self.assertEqual(after["closure"], before["closure"])
        self.assertEqual(after["closure-of-a-relation"]["en"], second)
        page = anchor_rows(f"<tr><td>{second}</td></tr><tr><td>{first}</td></tr>", after)
        self.assertIn(f'<tr id="term-closure"><td>{first}</td>', page)
        self.assertIn(f'<tr id="term-closure-of-a-relation"><td>{second}</td>', page)

    def test_prepended_homonym_keeps_original_address(self):
        original, added = "closure (of a function)", "closure (of a relation)"
        rows = terms()
        rows = {added: {**rows[original], "meaning": "A relation."}, **rows}
        with patch("term_popovers.terms", return_value=rows):
            after = glossary_index()["terms"]
        self.assertEqual(after["closure"], self.terms["closure"])
        self.assertEqual(after["closure-of-a-relation"]["en"], added)
        page = anchor_rows("".join(f"<tr><td>{name}</td></tr>" for name in rows), after)
        self.assertIn(f'<tr id="term-closure"><td>{original}</td>', page)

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

    def test_unicode_case_variants(self):
        source = "<main><section>ſtate ımp stateſ 한state State</section></main>"
        self.assertEqual(annotate_page(source, self.terms, 2, False), source.replace(
            "State", '<span class="term-ref term-ref--recall" data-term-id="imp-state">State</span>'))

    def test_emphasis(self):
        source = "<main><section><p><em>command</em></p></section></main>"
        expected = '<dfn class="term-ref term-ref--new" data-term-id="command">command</dfn>'
        self.assertEqual(annotate_page(source, self.terms, 2, False), source.replace("command", expected))

    def test_character_references(self):
        for prefix, word in [
            ("commander ", "command"), ("command&#101;r ", "command"),
            ("&#x61;command ", "com&#109;and"), ("&amp; ", "co&#x6D;mand"),
            ("command&eacute; ", "command"), ("&quot; &lt; ", "command"),
        ]:
            with self.subTest(prefix=prefix, word=word):
                start = f'<main><section><p>{prefix}<em>'
                end = '</em> command</p></section></main>'
                marked = f'<dfn class="term-ref term-ref--new" data-term-id="command">{word}</dfn>'
                self.assertEqual(annotate_page(start + word + end, self.terms, 2, False), start + marked + end)

    def test_reference_inside_same_text_run(self):
        for spelling in ("commander", "command&#101;r", "command&#x65;r", "command&eacute;", "&fjlig;", "&#1;"):
            with self.subTest(spelling=spelling):
                start = f'<main><section><p id="same">{spelling} '
                end = ' command</p></section></main>'
                marked = '<dfn class="term-ref term-ref--new" data-term-id="command">command</dfn>'
                self.assertEqual(annotate_page(start + "command" + end, self.terms, 2, False), start + marked + end)

    def test_never_split_a_two_character_entity(self):
        source = "<main><section>&nvlt;</section></main>"
        rows = {"less": {"first_chapter": 1, "aliases_en": ["<"]}}
        self.assertEqual(annotate_page(source, rows, 1, False), source)

    def test_implicit_siblings(self):
        for parent, first, second in [
            ("div", "p", "p"), ("div", "p", "div"), ("ol", "li", "li"),
            ("dl", "dt", "dd"), ("dl", "dd", "dt"), ("dl", "dd", "dd"),
        ]:
            for close in ("", f"</{first}>"):
                with self.subTest(parent=parent, first=first, second=second, close=close):
                    start = f'<main><section><{parent}><{first} class="study">command{close}<{second}>'
                    end = f'</{second}></{parent}></section></main>'
                    marked = '<dfn class="term-ref term-ref--new" data-term-id="command">command</dfn>'
                    self.assertEqual(annotate_page(start + "command" + end, self.terms, 2, False), start + marked + end)

    def test_svg_paragraph_preserves_outer_exclusion(self):
        start = ('<main><section><p class="study"><svg><foreignObject><p>command</p>'
                 '</foreignObject></svg> command</p><p>')
        end = '</p></section></main>'
        marked = '<dfn class="term-ref term-ref--new" data-term-id="command">command</dfn>'
        self.assertEqual(annotate_page(start + 'command' + end, self.terms, 2, False), start + marked + end)

    def test_nested_lists_preserve_excluded_parent(self):
        for parent, item in (("ul", "li"), ("ol", "li"), ("dl", "dd")):
            page = (f'<main><section><{parent}><{item} class="study"><{parent}>'
                    f'<{item}>command</{item}></{parent}>command</{item}></{parent}></section></main>')
            self.assertEqual(annotate_page(page, self.terms, 2, False), page)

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
