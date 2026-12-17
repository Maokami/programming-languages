import json
import sys
from tempfile import TemporaryDirectory
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import polish


class PolishHtmlTests(unittest.TestCase):
    def test_wrap_tables_is_idempotent(self):
        html = '<main><table class="tabular"><tr><td>A</td></tr></table></main>'
        once = polish.wrap_tables(html)
        self.assertIn('<div class="table-scroll"><table class="tabular">', once)
        self.assertIn('</table></div>', once)
        self.assertEqual(once, polish.wrap_tables(once))

    def test_marks_lean_meta_and_lean_disclosures(self):
        html = (
            '<main><section>'
            '<p id="ch01-p-1" data-passage><strong>Lean 4</strong> · '
            '<a href="lean/Arithmetic.html">Arithmetic.lean</a> (4 theorems)</p>'
            '<details class="reading-detail"><summary>Lean 4 formalization · correspondence</summary><p>Proof.</p></details>'
            '<details class="reading-detail"><summary>Lean 4 · <code>Subtyping.lean</code></summary><p>Checked.</p></details>'
            '<details class="reading-detail"><summary>Lean 4 형식화 · <code>Subtyping.lean</code></summary><p>검사됨.</p></details>'
            '<details class="reading-detail"><summary>Why take the least closed set?</summary><p>Note.</p></details>'
            '<details class="reading-detail"><summary>Hint and check</summary><p>Compare with Lean.</p></details>'
            '</section></main>'
        )
        out = polish.polish_page(html, is_chapter=True)
        self.assertIn('data-passage class="lean-meta"', out)
        self.assertIn('<details class="reading-detail" data-detail-kind="lean"><summary>Lean 4 formalization', out)
        self.assertIn('<details class="reading-detail" data-detail-kind="lean"><summary>Lean 4 · <code>Subtyping.lean</code>', out)
        self.assertIn('<details class="reading-detail" data-detail-kind="lean"><summary>Lean 4 형식화 · <code>Subtyping.lean</code>', out)
        self.assertIn('<details class="reading-detail"><summary>Why take the least closed set?</summary>', out)
        self.assertIn('<details class="reading-detail"><summary>Hint and check</summary>', out)

    def test_groups_statements_and_continuations_without_touching_appendix_or_false_positives(self):
        html = (
            '<main><section>'
            '<p id="p1" data-passage><strong>Definition 1.1 (Syntax).</strong> Let e be:</p>'
            '<p id="p2" data-passage><code class="math display">e ::= n \\mid x</code></p>'
            '<p id="p3" data-passage>Prose after definition.</p>'
            '<p id="p4" data-passage><span id="old" data-current-passage="p4"></span>'
            '<strong>정리 1.7 (대응).</strong> 모든 식에 대해</p>'
            '<p id="p5" data-passage><code class="math display">a \\iff b</code></p>'
            '<p id="p6" data-passage><strong>정리 5.8의 완성 (역방향).</strong> 일반 문단이다.</p>'
            '<p id="p7" data-passage><strong>예 1.6.</strong> 세 단계:</p>'
            '<ol><li><p>1단계</p></li></ol>'
            '<details class="reading-detail"><summary>Note</summary>'
            '<p><strong>Lemma 9.9.</strong> Inside disclosure.</p></details>'
            '<section><details class="chapter-appendix" data-kind="sources">'
            '<summary><h2>Sources</h2></summary>'
            '<p><strong>Theorem 1.7.</strong> Appendix line.</p>'
            '</details></section>'
            '</section></main>'
        )
        out = polish.polish_page(html, is_chapter=True)
        self.assertIn(
            '<div class="math-block math-block--definition">'
            '<p id="p1" data-passage><strong>Definition 1.1 (Syntax).</strong> Let e be:</p>'
            '<p id="p2" data-passage><code class="math display">e ::= n \\mid x</code></p>'
            '</div>',
            out,
        )
        self.assertIn(
            '<div class="math-block math-block--theorem">'
            '<p id="p4" data-passage><span id="old" data-current-passage="p4"></span>'
            '<strong>정리 1.7 (대응).</strong> 모든 식에 대해</p>'
            '<p id="p5" data-passage><code class="math display">a \\iff b</code></p>'
            '</div>',
            out,
        )
        # Must NOT misclassify "정리 5.8의 완성"
        self.assertNotIn(
            '<div class="math-block math-block--theorem"><p id="p6"',
            out,
        )
        # Example + list grouped together
        self.assertIn(
            '<div class="math-block math-block--example">'
            '<p id="p7" data-passage><strong>예 1.6.</strong> 세 단계:</p>'
            '<ol><li><p>1단계</p></li></ol>'
            '</div>',
            out,
        )
        # Nothing wrapped inside disclosure or chapter-appendix
        self.assertEqual(out.count('class="math-block '), 3)

    def test_groups_appendix_a_statements_and_skips_later_walkthrough_repeats(self):
        html = (
            '<main><section>'
            '<p id="a1" data-passage><strong>Definition A.1.1 (Branch-free code).</strong> Code:</p>'
            '<p id="a2" data-passage><code class="math display">K ::= []</code></p>'
            '<p id="a3" data-passage><strong>Lemma A.1.1 (Concatenation).</strong> For all K.</p>'
            '<p id="a4" data-passage><strong>Lemma A.1.1.</strong> Walkthrough of earlier lemma.</p>'
            '</section></main>'
        )
        out = polish.polish_page(html, is_chapter=True)
        self.assertIn('<div class="math-block math-block--definition"><p id="a1"', out)
        self.assertIn('<div class="math-block math-block--theorem"><p id="a3"', out)
        self.assertNotIn('<div class="math-block math-block--theorem"><p id="a4"', out)
        self.assertEqual(out.count('class="math-block '), 2)

    def test_normalizes_legacy_chapter_guide_blockquote(self):
        html = (
            '<main><section><h1 id="ch13">Ch 13</h1>'
            '<nav class="edition-switch"><span aria-current="true">English</span></nav>'
            '<blockquote><p><strong>Map position.</strong> Part 1.</p></blockquote>'
            '<blockquote></blockquote>'
            '<blockquote><p><strong>Next.</strong> Part 2.</p></blockquote>'
            '<p>Body.</p></section></main>'
        )
        out = polish.normalize_legacy_chapter_guide(html)
        self.assertIn('<aside class="chapter-guide"><p><strong>Map position.</strong> Part 1.</p><p><strong>Next.</strong> Part 2.</p></aside>', out)
        self.assertNotIn('<blockquote>', out)

    def test_v060_chapter_numbers_and_chapter_zero_helpers(self):
        self.assertEqual(list(polish.chapter_numbers({"chapter_count": 3})), [1, 2, 3])
        self.assertEqual(list(polish.chapter_numbers({"chapter_count": 3, "chapter_zero": False})), [1, 2, 3])
        self.assertEqual(list(polish.chapter_numbers({"chapter_count": 3, "chapter_zero": True})), [0, 1, 2, 3])
        with TemporaryDirectory() as tmp:
            site = Path(tmp)
            # No-op when chapter_zero is disabled (PL default).
            polish.check_chapter_zero(site, {"chapter_count": 38})
            (site / "chapter-00").mkdir(parents=True)
            (site / "ko/chapter-00").mkdir(parents=True)
            (site / "chapter-00/index.html").write_text("<main><h1>0. Getting Started</h1></main>", encoding="utf-8")
            (site / "ko/chapter-00/index.html").write_text("<main><h1>0장 시작하기</h1></main>", encoding="utf-8")
            polish.check_chapter_zero(site, {"chapter_count": 38, "chapter_zero": True})

    def test_v060_apply_moved_anchors_noops_without_file_and_installs_redirects(self):
        with TemporaryDirectory() as tmp:
            site = Path(tmp)
            mapping = site / "moved-anchors.json"
            polish.apply_moved_anchors(site, mapping)
            for edition in ("", "ko"):
                (site / edition / "chapter-01").mkdir(parents=True)
                (site / edition / "chapter-02").mkdir(parents=True)
                (site / edition / "chapter-01/index.html").write_text(
                    "<html><body><main><h1 id=\"ch01\">1</h1></main></body></html>", encoding="utf-8"
                )
                (site / edition / "chapter-02/index.html").write_text(
                    "<html><body><main><p id=\"target\">T</p></main></body></html>", encoding="utf-8"
                )
            mapping.write_text(json.dumps({"chapter-01": {"old-anchor": "chapter-02/#target"}}), encoding="utf-8")
            polish.apply_moved_anchors(site, mapping)
            polish.apply_moved_anchors(site, mapping)
            for edition in ("", "ko"):
                page = (site / edition / "chapter-01/index.html").read_text(encoding="utf-8")
                self.assertEqual(page.count("data-textbook-moved-anchors"), 1)
                self.assertIn("../chapter-02/#target", page)


if __name__ == "__main__":
    unittest.main()
