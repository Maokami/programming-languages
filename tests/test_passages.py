import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import korean_site
import passages


class PassageAnchorPreservationTests(unittest.TestCase):
    def test_ch01_example_and_result_keys_are_preserved(self):
        html = (
            '<html><body><main><section>'
            '<h1 id="ch01">Ch 1</h1>'
            '<h2 id="ch01-s2">Evaluation</h2>'
            '<p><strong>Example 1.4.</strong> If x = 3.</p>'
            '<p><code class="math display">eval(x + 4) = 7</code></p>'
            '<h2 id="ch01-s4">Judgments</h2>'
            '<p><strong>Definition 1.5.</strong> Evaluation judgment.</p>'
            '<p><strong>Example 1.6.</strong> Derivation.</p>'
            '<p><code class="math display">x + 4 \\Downarrow 7</code></p>'
            '<h2 id="ch01-s5">Correspondence</h2>'
            '<p><strong>Theorem 1.7.</strong> Correspondence.</p>'
            '<h2 id="ch01-notes">Sources</h2>'
            '<p><strong>Theorem 1.7.</strong> Checked.</p>'
            '</section></main></body></html>'
        )
        out = passages.address_passages(html)
        self.assertIn('id="ch01-s2-p-example-1-1" data-passage', out)
        self.assertIn('id="ch01-s2-p-example-1-1-equation-1" data-passage', out)
        self.assertIn('id="ch01-s4-p-definition-1-5" data-passage', out)
        self.assertIn('id="ch01-s4-p-example-1-2" data-passage', out)
        self.assertIn('id="ch01-s4-p-example-1-2-equation-1" data-passage', out)
        self.assertIn('id="ch01-s5-p-theorem-1-3" data-passage', out)
        self.assertIn('id="ch01-notes-p-theorem-1-3" data-passage', out)

    def test_ch02_and_ch03_aliases_are_emitted_and_copied_to_korean(self):
        en_raw = (
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>Chapter 2<span class="permalink-widget"></span></h1>'
            '<h2 id="ch02-s1">Syntax<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 2.1.</strong> Boolean expressions.</p>'
            '<h2 id="ch02-s2">Execution<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 2.3.</strong> Execution judgment.</p>'
            '<h2 id="ch02-s3">Sequencing<span class="permalink-widget"></span></h2>'
            '<p><strong>Lemma 2.6.</strong> Sequence inversion.</p>'
            '<h2 id="ch02-notes">Sources<span class="permalink-widget"></span></h2>'
            '<p><strong>Lemma 2.6.</strong> Checked.</p>'
            '</section></main></body></html>'
        )
        ko_raw = (
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>2장<span class="permalink-widget"></span></h1>'
            '<h2 id="ch02-s1">구문<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 2.1.</strong> 조건식.</p>'
            '<h2 id="ch02-s2">실행<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 2.3.</strong> 실행 판단.</p>'
            '<h2 id="ch02-s3">순차 합성<span class="permalink-widget"></span></h2>'
            '<p><strong>보조정리 2.6.</strong> 순차 합성 역전.</p>'
            '<h2 id="ch02-notes">출처<span class="permalink-widget"></span></h2>'
            '<p><strong>보조정리 2.6.</strong> 검사됨.</p>'
            '</section></main></body></html>'
        )
        en = passages.address_passages(en_raw)
        ko = korean_site.localized_page(en, ko_raw, 2, {1, 2, 3})
        for page in (en, ko):
            self.assertIn(
                '<span id="ch02-s2-p-definition-2-1" data-current-passage="ch02-s2-p-definition-2-3"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch02-s3-p-proposition-2-2" data-current-passage="ch02-s3-p-lemma-2-6"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch02-notes-p-proposition-2-2" data-current-passage="ch02-notes-p-lemma-2-6"></span>',
                page,
            )
            self.assertEqual(page.count('id="ch02-s2-p-definition-2-1"'), 1)
            self.assertEqual(page.count('id="ch02-s1-p-definition-2-1"'), 1)

    def test_ch03_and_ch21_aliases_are_emitted(self):
        ch03 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch03">Ch 3</h1>'
            '<h2 id="ch03-inversion">Inversion</h2>'
            '<p><strong>Lemma 3.4.</strong> Assignment result.</p>'
            '<h2 id="ch03-s2">Determinacy</h2>'
            '<p><strong>Theorem 3.7.</strong> Determinacy.</p>'
            '<h2 id="ch03-notes">Sources</h2>'
            '<p><strong>Lemma 3.4.</strong> Checked.</p>'
            '<p><strong>Theorem 3.7.</strong> Checked.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch03-s2-p-lemma-3-1" data-current-passage="ch03-inversion-p-lemma-3-4"></span>',
            ch03,
        )
        self.assertIn(
            '<span id="ch03-notes-p-lemma-3-1" data-current-passage="ch03-notes-p-lemma-3-4"></span>',
            ch03,
        )
        self.assertIn(
            '<span id="ch03-s2-p-theorem-3-2" data-current-passage="ch03-s2-p-theorem-3-7"></span>',
            ch03,
        )
        self.assertIn(
            '<span id="ch03-notes-p-theorem-3-2" data-current-passage="ch03-notes-p-theorem-3-7"></span>',
            ch03,
        )

        ch21 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch21">Ch 21</h1>'
            '<h2 id="ch21-s1">Overview</h2>'
            '<p><strong>Theorem 5.8.</strong> Restated.</p>'
            '<p><strong>Theorem 9.6.</strong> Restated.</p>'
            '<h2 id="ch21-notes">Sources</h2>'
            '<p><strong>Theorem 5.8.</strong> Notes.</p>'
            '<p><strong>Theorem 9.6.</strong> Notes.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch21-s1-p-theorem-6-2" data-current-passage="ch21-s1-p-theorem-5-8"></span>',
            ch21,
        )
        self.assertIn(
            '<span id="ch21-s1-p-theorem-10-2" data-current-passage="ch21-s1-p-theorem-9-6"></span>',
            ch21,
        )
        self.assertIn(
            '<span id="ch21-s1-p-theorem-9-2" data-current-passage="ch21-s1-p-theorem-9-6"></span>',
            ch21,
        )
        self.assertIn(
            '<span id="ch21-notes-p-theorem-6-2" data-current-passage="ch21-notes-p-theorem-5-8"></span>',
            ch21,
        )
        self.assertIn(
            '<span id="ch21-notes-p-theorem-10-2" data-current-passage="ch21-notes-p-theorem-9-6"></span>',
            ch21,
        )
        self.assertIn(
            '<span id="ch21-notes-p-theorem-9-2" data-current-passage="ch21-notes-p-theorem-9-6"></span>',
            ch21,
        )

    def test_ch07_to_ch09_aliases_are_emitted(self):
        ch07 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch07">Ch 7</h1>'
            '<h2 id="ch07-s3">Assoc</h2>'
            '<p><strong>Theorem 7.8.</strong> Assoc.</p>'
            '<h2 id="ch07-s5">Lub</h2>'
            '<p><strong>Lemma 7.17.</strong> Chain.</p>'
            '<p><strong>Theorem 7.19.</strong> Pointwise.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch07-s3-p-theorem-7-5" data-current-passage="ch07-s3-p-theorem-7-8"></span>',
            ch07,
        )
        self.assertIn(
            '<span id="ch07-s4-p-lemma-7-10" data-current-passage="ch07-s5-p-lemma-7-17"></span>',
            ch07,
        )
        self.assertIn(
            '<span id="ch07-s4-p-proposition-7-11" data-current-passage="ch07-s5-p-theorem-7-19"></span>',
            ch07,
        )
        ch09 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch09">Ch 9</h1>'
            '<h2 id="ch09-s3">Main</h2>'
            '<p><strong>Theorem 9.6.</strong> Correspondence.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch09-s1-p-theorem-9-2" data-current-passage="ch09-s3-p-theorem-9-6"></span>',
            ch09,
        )

    def test_ch08_monotonicity_anchors_preserved_without_colliding_with_new_lemma_8_2(self):
        en_raw = (
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>Chapter 8<span class="permalink-widget"></span></h1>'
            '<h2 id="ch08-s2">Unfolding<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 8.1.</strong> Unfolding operator.</p>'
            '<p><strong>Lemma 8.2.</strong> Three cases of F.</p>'
            '<h2 id="ch08-s4">Approximations<span class="permalink-widget"></span></h2>'
            '<p><strong>Lemma 8.7.</strong> Monotonicity of the unfolding operator.</p>'
            '<h2 id="ch08-notes">Sources<span class="permalink-widget"></span></h2>'
            '<p><strong>Lemma 8.2.</strong> unfoldLoop_case1.</p>'
            '<p><strong>Lemma 8.7.</strong> unfoldMono.</p>'
            '</section></main></body></html>'
        )
        ko_raw = (
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>8장<span class="permalink-widget"></span></h1>'
            '<h2 id="ch08-s2">펼침<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 8.1.</strong> 펼침 연산자.</p>'
            '<p><strong>보조정리 8.2.</strong> F의 세 경우.</p>'
            '<h2 id="ch08-s4">근사<span class="permalink-widget"></span></h2>'
            '<p><strong>보조정리 8.7.</strong> 펼침 연산자의 단조성.</p>'
            '<h2 id="ch08-notes">출처<span class="permalink-widget"></span></h2>'
            '<p><strong>보조정리 8.2.</strong> unfoldLoop_case1.</p>'
            '<p><strong>보조정리 8.7.</strong> unfoldMono.</p>'
            '</section></main></body></html>'
        )
        en = passages.address_passages(en_raw)
        ko = korean_site.localized_page(en, ko_raw, 8, {1, 2, 3, 4, 5, 6, 7, 8, 9})
        for page in (en, ko):
            self.assertIn('id="ch08-s2-p-lemma-8-2-cases" data-passage', page)
            self.assertIn('id="ch08-notes-p-lemma-8-2-cases" data-passage', page)
            self.assertIn(
                '<span id="ch08-s2-p-lemma-8-2" data-current-passage="ch08-s4-p-lemma-8-7"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch08-notes-p-lemma-8-2" data-current-passage="ch08-notes-p-lemma-8-7"></span>',
                page,
            )
            self.assertEqual(page.count('id="ch08-s2-p-lemma-8-2"'), 1)
            self.assertEqual(page.count('id="ch08-notes-p-lemma-8-2"'), 1)


if __name__ == "__main__":
    unittest.main()
