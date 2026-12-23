"""Public links and bilingual labels come from the published HTML."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
from ui_enhancements import enhance_reader, excerpt


class ReaderIndexes(unittest.TestCase):
    def test_excerpt_preserves_complete_formula(self):
        expression = "x + " * 100 + "y"
        self.assertEqual(excerpt(f'<code class="math inline">{expression}</code> after'),
                         f"${expression}$…")
        self.assertEqual(excerpt("word " * 100), "word " * 72 + "word…")

    def test_bilingual_targets_and_second_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            static = site / "static"
            static.mkdir()
            term = {"en": "state", "ko": "상태", "glossary_href": "glossary/index.html#term-state",
                        "glossary_href_ko": "ko/glossary/index.html#term-state"}
            (static / "glossary-index.json").write_text(json.dumps({"terms": {"state": term}}))
            (site / "lean").mkdir()
            (site / "lean/IMP.html").write_text('<pre><span id="run">def run</span></pre>')
            for prefix, label in [("", "Lemma 2.6"), ("ko/", "보조정리 2.6")]:
                unit = site / prefix / "chapter-02"
                unit.mkdir(parents=True)
                (unit / "index.html").write_text(
                    '<head><script defer="defer" src="static/reader.js"></script></head>'
                    '<main><h1 id="chapter">IMP</h1><h2 id="seq">Sequence</h2>'
                    '<p id="exact" data-passage><span id="old" data-current-passage="exact"></span>'
                    f'<strong>{label}.</strong> <code class="math inline">x &lt; y</code></p>'
                    '<p id="mention" data-passage>Lemma 2.6 is useful.</p>'
                    '<p id="list" data-passage><strong>Definition 2.7.</strong></p>'
                    '<ol start="1"><li><p id="part" data-passage>First claim.</p></li></ol>'
                    '<p id="eq" data-passage><strong>Example 2.8.</strong></p>'
                    '<p id="formula" data-passage><code class="math display">x=y</code></p>'
                    '<details data-kind="sources"><p id="repeat" data-passage>'
                    '<strong>Example 2.8.</strong></p></details></main>')
            enhance_reader(site)
            before = {p: p.read_bytes() for p in site.rglob("*") if p.is_file()}
            enhance_reader(site)
            self.assertEqual(before, {p: p.read_bytes() for p in before})
            self.assertEqual((site / "chapter-02/index.html").read_text().count("ui-next.js"), 1)
            refs = json.loads((static / "xref-index.json").read_text())
            href = "chapter-02/index.html#exact"
            self.assertEqual(len(refs), 6)
            self.assertEqual(refs["ko/chapter-02/index.html#list"]["summary"], "First claim.")
            self.assertEqual(refs["chapter-02/index.html#eq"]["summary"], "$x=y$")
            self.assertEqual(refs[href]["section"], "seq")
            self.assertEqual(refs[href]["summary"], "$x < y$")
            commands = json.loads((static / "command-index.json").read_text())
            rows = {row["href"]: row for row in commands}
            self.assertEqual(rows[href]["ko"], "보조정리 2.6.")
            self.assertEqual(rows[href]["en"], "Lemma 2.6.")
            self.assertEqual(rows[href]["number"], "2.6")
            self.assertIn("chapter-02/index.html#seq", rows)
            self.assertIn("lean/IMP.html#run", rows)
            self.assertEqual(rows[term["glossary_href"]]["ko"], "상태")
