import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import build_site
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

        ch13_en = passages.address_passages(
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>Chapter 13<span class="permalink-widget"></span></h1>'
            '<h2 id="ch13-s2">Reading<span class="permalink-widget"></span></h2>'
            '<p><strong>Theorem 13.2.</strong> Restated.</p>'
            '<p><strong>Theorem 13.3.</strong> Restated.</p>'
            '<h2 id="ch13-s5">Appendix<span class="permalink-widget"></span></h2>'
            '<p><strong>Theorem 13.11.</strong> Compiled commands.</p>'
            '<p><strong>Theorem 13.16.</strong> Dead assignment.</p>'
            '<h2 id="ch13-notes">Sources<span class="permalink-widget"></span></h2>'
            '<p><strong>Theorem 13.2.</strong> Notes.</p>'
            '<p><strong>Theorem 13.3.</strong> Notes.</p>'
            '<p><strong>Theorem 13.11.</strong> Notes.</p>'
            '<p><strong>Theorem 13.16.</strong> Notes.</p>'
            '</section></main></body></html>'
        )
        ch13_ko = korean_site.localized_page(
            ch13_en,
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>13장<span class="permalink-widget"></span></h1>'
            '<h2 id="ch13-s2">읽기<span class="permalink-widget"></span></h2>'
            '<p><strong>정리 13.2.</strong> 재진술.</p>'
            '<p><strong>정리 13.3.</strong> 재진술.</p>'
            '<h2 id="ch13-s5">부록<span class="permalink-widget"></span></h2>'
            '<p><strong>정리 13.11.</strong> 컴파일.</p>'
            '<p><strong>정리 13.16.</strong> 죽은 대입.</p>'
            '<h2 id="ch13-notes">출처<span class="permalink-widget"></span></h2>'
            '<p><strong>정리 13.2.</strong> 참고.</p>'
            '<p><strong>정리 13.3.</strong> 참고.</p>'
            '<p><strong>정리 13.11.</strong> 참고.</p>'
            '<p><strong>정리 13.16.</strong> 참고.</p>'
            '</section></main></body></html>',
            13,
            set(range(1, 14)),
        )
        for page in (ch13_en, ch13_ko):
            self.assertIn(
                '<span id="ch21-s1-p-theorem-6-2" data-current-passage="ch13-s2-p-theorem-13-2"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-s1-p-theorem-5-8" data-current-passage="ch13-s2-p-theorem-13-2"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-s1-p-theorem-10-2" data-current-passage="ch13-s2-p-theorem-13-3"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-s1-p-theorem-9-2" data-current-passage="ch13-s2-p-theorem-13-3"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-s1-p-theorem-16-2" data-current-passage="ch13-s5-p-theorem-13-11"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-s1-p-theorem-20-2" data-current-passage="ch13-s5-p-theorem-13-16"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-notes-p-theorem-6-2" data-current-passage="ch13-notes-p-theorem-13-2"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-notes-p-theorem-10-2" data-current-passage="ch13-notes-p-theorem-13-3"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch21-notes-p-theorem-9-2" data-current-passage="ch13-notes-p-theorem-13-3"></span>',
                page,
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

    def test_ch10_to_ch12_aliases_and_disambiguated_anchors_have_no_collisions(self):
        ch10_en = passages.address_passages(
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>Chapter 10<span class="permalink-widget"></span></h1>'
            '<h2 id="ch10-s2">Substitution<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 10.1 (Substitution).</strong> Subst.</p>'
            '<p><strong>Lemma 10.3 (Substitution lemma).</strong> Eval subst.</p>'
            '<h2 id="ch10-s3">Assertions<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 10.4 (Assertion).</strong> Assert.</p>'
            '<p><strong>Definition 10.5 (Hoare triple).</strong> Triple.</p>'
            '<h2 id="ch10-s4">Assignment<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 10.8 (Substituted assertion).</strong> Q[e/x].</p>'
            '<p><strong>Lemma 10.9 (Substitution in an assertion).</strong> Written.</p>'
            '<p><strong>Theorem 10.10 (Validity of assignment triples).</strong> Valid.</p>'
            '<p><strong>Lemma 10.11 (Preconditions of an assignment).</strong> Pre.</p>'
            '<h2 id="ch10-s5">Sequences<span class="permalink-widget"></span></h2>'
            '<p><strong>Lemma 10.12 (Sequence and consequence).</strong> Seq.</p>'
            '<h2 id="ch10-notes">Sources<span class="permalink-widget"></span></h2>'
            '<p><strong>Theorem 10.10.</strong> assignmentValid.</p>'
            '<p><strong>Lemma 10.11.</strong> assignmentPrecondition.</p>'
            '<p><strong>Lemma 10.12.</strong> validSequence.</p>'
            '</section></main></body></html>'
        )
        ch10_ko = korean_site.localized_page(
            ch10_en,
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>10장<span class="permalink-widget"></span></h1>'
            '<h2 id="ch10-s2">치환<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 10.1 (치환).</strong> 치환.</p>'
            '<p><strong>보조정리 10.3 (식 치환 보조정리).</strong> 평가.</p>'
            '<h2 id="ch10-s3">단언<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 10.4 (단언).</strong> 단언.</p>'
            '<p><strong>정의 10.5 (Hoare 삼중항).</strong> 삼중항.</p>'
            '<h2 id="ch10-s4">대입<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 10.8 (치환한 단언).</strong> Q[e/x].</p>'
            '<p><strong>보조정리 10.9 (단언 안의 치환).</strong> 식.</p>'
            '<p><strong>정리 10.10 (대입 삼중항의 타당성).</strong> 타당.</p>'
            '<p><strong>보조정리 10.11 (대입의 사전 조건).</strong> 사전 조건.</p>'
            '<h2 id="ch10-s5">순차 합성<span class="permalink-widget"></span></h2>'
            '<p><strong>보조정리 10.12 (순차 합성과 귀결).</strong> 순차.</p>'
            '<h2 id="ch10-notes">출처<span class="permalink-widget"></span></h2>'
            '<p><strong>정리 10.10.</strong> assignmentValid.</p>'
            '<p><strong>보조정리 10.11.</strong> assignmentPrecondition.</p>'
            '<p><strong>보조정리 10.12.</strong> validSequence.</p>'
            '</section></main></body></html>',
            10,
            set(range(1, 13)),
        )
        for page in (ch10_en, ch10_ko):
            self.assertIn('id="ch10-s3-p-definition-10-5-triple" data-passage', page)
            self.assertIn(
                '<span id="ch10-s3-p-definition-10-5" data-current-passage="ch10-s4-p-definition-10-8"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch10-s3-p-theorem-10-7" data-current-passage="ch10-s4-p-theorem-10-10"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch10-notes-p-proposition-10-8" data-current-passage="ch10-notes-p-lemma-10-11"></span>',
                page,
            )
            self.assertEqual(page.count('id="ch10-s3-p-definition-10-5"'), 1)

        ch11_en = passages.address_passages(
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>Chapter 11<span class="permalink-widget"></span></h1>'
            '<h2 id="ch11-s1">Preliminaries<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 11.1 (Guard assertions).</strong> Guard.</p>'
            '<h2 id="ch11-s2">Invariants<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 11.2 (Loop invariant).</strong> Inv.</p>'
            '<h2 id="ch11-s3">Hoare system<span class="permalink-widget"></span></h2>'
            '<p><strong>Definition 11.4 (Hoare proof system).</strong> Rules.</p>'
            '<h2 id="ch11-s4">Soundness<span class="permalink-widget"></span></h2>'
            '<p><strong>Theorem 11.6 (Soundness).</strong> Sound.</p>'
            '<h2 id="ch11-notes">Sources<span class="permalink-widget"></span></h2>'
            '<p><strong>Theorem 11.6.</strong> hoareSound.</p>'
            '</section></main></body></html>'
        )
        ch11_ko = korean_site.localized_page(
            ch11_en,
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1>11장<span class="permalink-widget"></span></h1>'
            '<h2 id="ch11-s1">준비<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 11.1 (가드 단언).</strong> 가드.</p>'
            '<h2 id="ch11-s2">불변식<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 11.2 (루프 불변식).</strong> 불변식.</p>'
            '<h2 id="ch11-s3">Hoare 체계<span class="permalink-widget"></span></h2>'
            '<p><strong>정의 11.4 (Hoare 증명 체계).</strong> 규칙.</p>'
            '<h2 id="ch11-s4">건전성<span class="permalink-widget"></span></h2>'
            '<p><strong>정리 11.6 (건전성).</strong> 건전.</p>'
            '<h2 id="ch11-notes">출처<span class="permalink-widget"></span></h2>'
            '<p><strong>정리 11.6.</strong> hoareSound.</p>'
            '</section></main></body></html>',
            11,
            set(range(1, 13)),
        )
        for page in (ch11_en, ch11_ko):
            self.assertIn('id="ch11-s1-p-definition-11-1-guard" data-passage', page)
            self.assertIn('id="ch11-s2-p-definition-11-2-invariant" data-passage', page)
            self.assertIn(
                '<span id="ch11-s1-p-definition-11-1" data-current-passage="ch11-s2-p-definition-11-2-invariant"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch11-s2-p-definition-11-2" data-current-passage="ch11-s3-p-definition-11-4"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch11-s3-p-theorem-11-3" data-current-passage="ch11-s4-p-theorem-11-6"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch11-notes-p-theorem-11-3" data-current-passage="ch11-notes-p-theorem-11-6"></span>',
                page,
            )
            self.assertEqual(page.count('id="ch11-s1-p-definition-11-1"'), 1)
            self.assertEqual(page.count('id="ch11-s2-p-definition-11-2"'), 1)

        ch12 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch12">Ch 12</h1>'
            '<h2 id="ch12-s2">Total</h2>'
            '<p><strong>Definition 12.1 (Total correctness).</strong> Total.</p>'
            '<h2 id="ch12-s3">Variants</h2>'
            '<p><strong>Definition 12.4 (Total-correctness proof system).</strong> Rules.</p>'
            '<h2 id="ch12-s5">Soundness</h2>'
            '<p><strong>Theorem 12.7 (Soundness for total correctness).</strong> Sound.</p>'
            '<h2 id="ch12-notes">Sources</h2>'
            '<p><strong>Theorem 12.7.</strong> totalHoareSound.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch12-s1-p-definition-12-1" data-current-passage="ch12-s2-p-definition-12-1"></span>',
            ch12,
        )
        self.assertIn(
            '<span id="ch12-s2-p-definition-12-2" data-current-passage="ch12-s3-p-definition-12-4"></span>',
            ch12,
        )
        self.assertIn(
            '<span id="ch12-s3-p-theorem-12-3" data-current-passage="ch12-s5-p-theorem-12-7"></span>',
            ch12,
        )
        self.assertIn(
            '<span id="ch12-notes-p-theorem-12-3" data-current-passage="ch12-notes-p-theorem-12-7"></span>',
            ch12,
        )

    def test_appendix_a_and_relocated_ch27_aliases(self):
        app_a3 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="app-a3">Compiling Commands</h1>'
            '<h2 id="app-a3-s2">Contract</h2>'
            '<p><strong>Theorem A.3.2 (Compiled commands).</strong> Contract.</p>'
            '<h2 id="app-a3-notes">Sources</h2>'
            '<p><strong>Theorem A.3.2.</strong> Externally checked.</p>'
            '</section></main></body></html>'
        )
        self.assertIn('id="app-a3-s2-p-theorem-a-3-2" data-passage', app_a3)
        self.assertIn(
            '<span id="ch16-s2-p-theorem-16-2" data-current-passage="app-a3-s2-p-theorem-a-3-2"></span>',
            app_a3,
        )
        self.assertIn(
            '<span id="ch16-notes-p-theorem-16-2" data-current-passage="app-a3-notes-p-theorem-a-3-2"></span>',
            app_a3,
        )
        ch18 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch18">Weakening and the Substitution Lemma</h1>'
            '<h2 id="ch18-s1">Typing contexts</h2>'
            '<p><strong>Lemma 18.4 (Free variables lie in the context).</strong> Scoping.</p>'
            '<h3 id="ch18-s2-formal">Formal statements and proofs</h3>'
            '<p><strong>Lemma 18.7 (Permutation).</strong> Perm.</p>'
            '<p><strong>Lemma 18.8 (Renaming the parameter).</strong> Rename.</p>'
            '<p><strong>Lemma 18.9 (Weakening).</strong> Weaken.</p>'
            '<h3 id="ch18-s3-statement">Statement and strategy</h3>'
            '<p><strong>Theorem 18.11 (Substitution lemma).</strong> Subst.</p>'
            '<h2 id="ch18-notes">Sources</h2>'
            '<p><strong>Lemma 18.4.</strong> hasType_closedAt.</p>'
            '<p><strong>Lemma 18.7.</strong> rename_typing.</p>'
            '<p><strong>Lemma 18.8.</strong> Paper proof only.</p>'
            '<p><strong>Lemma 18.9.</strong> weakening.</p>'
            '<p><strong>Theorem 18.11.</strong> subst_preserves_typing.</p>'
            '</section></main></body></html>'
        )
        for old_id, current_id in (
            ('ch18-s1-p-lemma-18-1', 'ch18-s1-p-lemma-18-4'),
            ('ch18-notes-p-lemma-18-1', 'ch18-notes-p-lemma-18-4-scoping'),
            ('ch18-s2-p-lemma-18-2', 'ch18-s2-formal-p-lemma-18-7'),
            ('ch18-notes-p-lemma-18-2', 'ch18-notes-p-lemma-18-7'),
            ('ch18-s2-p-lemma-18-3', 'ch18-s2-formal-p-lemma-18-8'),
            ('ch18-notes-p-lemma-18-3', 'ch18-notes-p-lemma-18-8'),
            ('ch18-s2-p-lemma-18-4', 'ch18-s2-formal-p-lemma-18-9'),
            ('ch18-notes-p-lemma-18-4', 'ch18-notes-p-lemma-18-9'),
            ('ch18-s3-p-theorem-18-5', 'ch18-s3-statement-p-theorem-18-11'),
            ('ch18-notes-p-theorem-18-5', 'ch18-notes-p-theorem-18-11'),
        ):
            self.assertIn(
                f'<span id="{old_id}" data-current-passage="{current_id}"></span>',
                ch18,
            )
        ch29 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch29">Part 2 Epilogue</h1>'
            '<h2 id="ch29-s2">Theorem</h2>'
            '<p><strong>Theorem 29.2 (Progress).</strong> Progress.</p>'
            '<p><strong>Theorem 29.3 (Preservation).</strong> Preservation.</p>'
            '<h2 id="ch29-notes">Sources</h2>'
            '<p><strong>Theorem 29.2.</strong> Paper proof only.</p>'
            '<p><strong>Theorem 29.3.</strong> Paper proof only.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch27-s1-p-theorem-25-9" data-current-passage="ch29-s2-p-theorem-29-2"></span>',
            ch29,
        )
        self.assertIn(
            '<span id="ch27-s1-p-theorem-25-10" data-current-passage="ch29-s2-p-theorem-29-3"></span>',
            ch29,
        )
        ch31 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch31">Binary Logical Relations</h1>'
            '<h2 id="ch31-s1">Counters</h2>'
            '<p><strong>Lemma 31.3 (Simulation).</strong> Agree.</p>'
            '<h2 id="ch31-s3">Fundamental</h2>'
            '<p><strong>Theorem 31.8 (Fundamental).</strong> Holds.</p>'
            '<h2 id="ch31-s4">Rep Indep</h2>'
            '<p><strong>Corollary 31.9 (Representation independence).</strong> Equal.</p>'
            '<h2 id="ch31-notes">Sources</h2>'
            '<p><strong>Lemma 31.3.</strong> simulation.</p>'
            '<p><strong>Theorem 31.8.</strong> fundamental.</p>'
            '<p><strong>Corollary 31.9.</strong> repIndep.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch30-s1-p-proposition-30-2" data-current-passage="ch31-s1-p-lemma-31-3"></span>',
            ch31,
        )
        self.assertIn(
            '<span id="ch30-s3-p-theorem-30-6-fundamental" data-current-passage="ch31-s3-p-theorem-31-8"></span>',
            ch31,
        )
        self.assertIn(
            '<span id="ch30-s4-p-corollary-30-7" data-current-passage="ch31-s4-p-corollary-31-9"></span>',
            ch31,
        )
        ch32 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch32">Expression Folds</h1>'
            '<h2 id="ch32-s2">Uniqueness</h2>'
            '<p><strong>Theorem 32.4 (Fold).</strong> Unique.</p>'
            '<h2 id="ch32-notes">Sources</h2>'
            '<p><strong>Theorem 32.4.</strong> uniqueFold.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch31-s2-p-theorem-31-1" data-current-passage="ch32-s2-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch29-s2-p-theorem-29-1" data-current-passage="ch32-s2-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch28-s2-p-theorem-28-1" data-current-passage="ch32-s2-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch27-s2-p-theorem-27-1" data-current-passage="ch32-s2-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch26-s2-p-theorem-26-1" data-current-passage="ch32-s2-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch13-s2-p-theorem-13-1" data-current-passage="ch32-s2-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch13-notes-p-theorem-13-1" data-current-passage="ch32-notes-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch04-s2-p-theorem-4-1" data-current-passage="ch32-s2-p-theorem-32-4"></span>',
            ch32,
        )
        self.assertIn(
            '<span id="ch04-notes-p-theorem-4-1" data-current-passage="ch32-notes-p-theorem-32-4"></span>',
            ch32,
        )
        ch33 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch33">Function Domains</h1>'
            '<h3 id="ch33-s1-lfp">Least fixed point</h3>'
            '<p><strong>Theorem 33.5 (Kleene).</strong> Exists.</p>'
            '<h2 id="ch33-s3">Scott induction</h2>'
            '<p><strong>Theorem 33.10 (Scott induction).</strong> Holds.</p>'
            '<h2 id="ch33-notes">Sources</h2>'
            '<p><strong>Theorem 33.5.</strong> Paper.</p>'
            '<p><strong>Theorem 33.10.</strong> Paper.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch33-s1-p-proposition-33-4" data-current-passage="ch33-s1-lfp-p-theorem-33-5"></span>',
            ch33,
        )
        self.assertIn(
            '<span id="ch33-s3-p-theorem-33-8" data-current-passage="ch33-s3-p-theorem-33-10"></span>',
            ch33,
        )
        self.assertIn(
            '<span id="ch33-notes-p-theorem-33-8" data-current-passage="ch33-notes-p-theorem-33-10"></span>',
            ch33,
        )
        ch34 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch34">PCF</h1>'
            '<h2 id="ch34-s4">Soundness</h2>'
            '<p><strong>Theorem 34.11 (Soundness).</strong> Sound.</p>'
            '<h2 id="ch34-notes">Sources</h2>'
            '<p><strong>Theorem 34.11.</strong> Paper.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch34-s4-p-theorem-34-8" data-current-passage="ch34-s4-p-theorem-34-11"></span>',
            ch34,
        )
        self.assertIn(
            '<span id="ch34-notes-p-theorem-34-8" data-current-passage="ch34-notes-p-theorem-34-11"></span>',
            ch34,
        )
        ch35 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch35">Adequacy I</h1>'
            '<h3 id="ch35-s1-statement">Statement</h3>'
            '<p><strong>Theorem 35.2 (Adequacy).</strong> Adequate.</p>'
            '<h2 id="ch35-notes">Sources</h2>'
            '<p><strong>Theorem 35.2.</strong> Paper.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch35-s1-p-theorem-35-1" data-current-passage="ch35-s1-statement-p-theorem-35-2"></span>',
            ch35,
        )
        self.assertIn(
            'id="ch35-notes-p-theorem-35-2-adequacy"',
            ch35,
        )
        self.assertIn(
            '<span id="ch35-notes-p-theorem-35-1" data-current-passage="ch35-notes-p-theorem-35-2-adequacy"></span>',
            ch35,
        )
        self.assertNotIn('id="ch35-notes-p-theorem-35-2"', ch35)
        ch36 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch36">Adequacy II</h1>'
            '<h3 id="ch36-s2-statement">Fundamental</h3>'
            '<p><strong>Theorem 36.6 (Fundamental).</strong> Holds.</p>'
            '<h2 id="ch36-notes">Sources</h2>'
            '<p><strong>Theorem 36.6.</strong> Paper.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch36-s1-p-theorem-36-2" data-current-passage="ch36-s2-statement-p-theorem-36-6"></span>',
            ch36,
        )
        ch37 = passages.address_passages(
            '<html><body><main><section>'
            '<h1 id="ch37">Full Abstraction</h1>'
            '<h2 id="ch37-s2">Computing</h2>'
            '<p><strong>Lemma 37.4 (Adding).</strong> Adds.</p>'
            '<h2 id="ch37-s3">Equivalence</h2>'
            '<p><strong>Corollary 37.5 (Same answers).</strong> Same.</p>'
            '<h2 id="ch37-notes">Sources</h2>'
            '<p><strong>Lemma 37.4.</strong> Paper.</p>'
            '<p><strong>Corollary 37.5.</strong> Paper.</p>'
            '</section></main></body></html>'
        )
        self.assertIn(
            '<span id="ch37-s1-p-lemma-37-1" data-current-passage="ch37-s2-p-lemma-37-4"></span>',
            ch37,
        )
        self.assertIn(
            '<span id="ch37-s2-p-corollary-37-2" data-current-passage="ch37-s3-p-corollary-37-5"></span>',
            ch37,
        )

    def test_historical_prefix_redirect_uses_removed_section_alias(self):
        hint = 'ch29-s6-p-eacac603d293'
        rewritten = 'ch23-s6-p-eacac603d293'
        destination = 'ch23-s7-p-e89f5e4c1013'
        passage_alias = 'ch23-s6-p-bcf786bbd699'
        html = (
            '<main><h2 id="ch23-s7">Solutions</h2>'
            f'<p id="{destination}" data-passage>'
            f'<span id="ch23-s6" data-current-passage="{destination}"></span>'
            f'<span id="{passage_alias}" data-current-passage="{destination}"></span>'
            'First solution.</p></main>'
        )
        with TemporaryDirectory() as directory:
            stage = Path(directory)
            for edition in ('', 'ko'):
                page = stage / edition / 'chapter-23' / 'index.html'
                page.parent.mkdir(parents=True)
                page.write_text(html, encoding='utf-8')
            build_site.write_historical_redirects(stage, {})
            payload = (stage / 'static/historical-redirects-data.js').read_text(encoding='utf-8')
            config = json.loads(
                payload.removeprefix('globalThis.PL_HISTORICAL_REDIRECTS = ').strip().removesuffix(';')
            )

        sections = config['chapters']['chapter-29']['sections']
        self.assertEqual(sections, ['ch23-s6', 'ch23-s7'])
        for edition in ('', 'ko/'):
            with self.subTest(edition=edition):
                self.assertEqual(
                    passages.resolve_historical_redirect(config, 'chapter-29', hint, is_korean=bool(edition)),
                    f'{edition}chapter-23/#{rewritten}',
                )
                self.assertEqual(
                    passages.resolve_historical_redirect(config, 'chapter-23', rewritten, is_korean=bool(edition)),
                    f'{edition}chapter-23/#ch23-s6',
                )

    def test_historical_url_redirect_resolution(self):
        translated = [f'chapter-{i:02}' for i in range(1, 38)]
        target_sections = {
            'chapter-13': ['ch13', 'ch13-s1', 'ch13-s2', 'ch13-s3', 'ch13-s4', 'ch13-s5', 'ch13-s6', 'ch13-notes'],
            'chapter-14': ['ch14', 'ch14-s1', 'ch14-s2', 'ch14-s3', 'ch14-s4', 'ch14-notes'],
            'chapter-15': ['ch15', 'ch15-s1', 'ch15-s2', 'ch15-s3', 'ch15-s4', 'ch15-s5', 'ch15-s6', 'ch15-s7', 'ch15-notes'],
            'chapter-17': ['ch17', 'ch17-s1', 'ch17-s2', 'ch17-s3', 'ch17-s4', 'ch17-notes'],
            'chapter-18': ['ch18', 'ch18-s1', 'ch18-s2', 'ch18-s3', 'ch18-notes'],
            'chapter-19': ['ch19', 'ch19-s1', 'ch19-s2', 'ch19-s3', 'ch19-s4', 'ch19-s5', 'ch19-notes'],
            'chapter-20': ['ch20', 'ch20-s1', 'ch20-s2', 'ch20-s3', 'ch20-s4', 'ch20-notes'],
            'chapter-25': ['ch25', 'ch25-s1', 'ch25-s2', 'ch25-s3', 'ch25-s4', 'ch25-notes'],
            'chapter-26': ['ch26', 'ch26-s1', 'ch26-s2', 'ch26-s3', 'ch26-notes'],
            'chapter-29': ['ch29', 'ch29-s1', 'ch29-s2', 'ch29-s3', 'ch29-s4', 'ch29-s5', 'ch29-s6', 'ch29-notes'],
            'chapter-30': ['ch30', 'ch30-s1', 'ch30-s2', 'ch30-s3', 'ch30-s4', 'ch30-s5', 'ch30-s6', 'ch30-s7', 'ch30-notes'],
            'chapter-31': ['ch31', 'ch31-s1', 'ch31-s2', 'ch31-s3', 'ch31-s4', 'ch31-s5', 'ch31-s6', 'ch31-s7', 'ch31-notes'],
            'chapter-32': ['ch32', 'ch32-s0', 'ch32-s1', 'ch32-s2', 'ch32-s3', 'ch32-s4', 'ch32-s5', 'ch32-s6', 'ch32-s7', 'ch32-s8', 'ch32-notes'],
            'chapter-33': ['ch33', 'ch33-s0', 'ch33-s1', 'ch33-s2', 'ch33-s3', 'ch33-s4', 'ch33-notes'],
            'chapter-34': ['ch34', 'ch34-s1', 'ch34-s2', 'ch34-s3', 'ch34-s4', 'ch34-s5', 'ch34-notes'],
            'chapter-35': ['ch35', 'ch35-s1', 'ch35-s2', 'ch35-s3', 'ch35-s3b', 'ch35-notes'],
            'chapter-36': ['ch36', 'ch36-s0', 'ch36-s1', 'ch36-s2', 'ch36-s3', 'ch36-s4', 'ch36-s5', 'ch36-s6', 'ch36-notes'],
            'chapter-37': ['ch37', 'ch37-s1', 'ch37-s2', 'ch37-s3', 'ch37-s4', 'ch37-s5', 'ch37-s6', 'ch37-s7', 'ch37-notes'],
            'appendix-a1': ['app-a1', 'app-a1-s1', 'app-a1-s2', 'app-a1-s3', 'app-a1-notes'],
            'appendix-a3': ['app-a3', 'app-a3-s1', 'app-a3-s2', 'app-a3-notes'],
            'appendix-a7': ['app-a7', 'app-a7-s1', 'app-a7-s2', 'app-a7-notes'],
        }
        config = passages.historical_redirect_config(translated, target_sections)

        # Old Ch. 21 (Part 1 conclusion) -> Ch. 13
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-21', '#ch21-s1-p-theorem-6-2'),
            'chapter-13/#ch21-s1-p-theorem-6-2',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-21', '#ch21-notes-p-theorem-10-2', is_korean=True),
            'ko/chapter-13/#ch21-notes-p-theorem-10-2',
        )

        # Old Fold (v1.2 Ch. 4, old Ch. 13, 31-ch Ch. 26, 32-ch Ch. 27, 33-ch Ch. 28, 34-ch Ch. 29, 36-ch Ch. 31) -> Ch. 32 (preserving /ko/)
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-13', '#ch13-s2-p-theorem-13-1'),
            'chapter-32/#ch13-s2-p-theorem-13-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-13', '#ch13-s2-p-theorem-13-1', is_korean=True),
            'ko/chapter-32/#ch13-s2-p-theorem-13-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-04', '#ch04-s2-p-theorem-4-1', is_korean=True),
            'ko/chapter-32/#ch04-s2-p-theorem-4-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-26', '#ch26-s2-p-theorem-26-1', is_korean=True),
            'ko/chapter-32/#ch26-s2-p-theorem-26-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-27', '#ch27-s2-p-theorem-27-1', is_korean=True),
            'ko/chapter-32/#ch27-s2-p-theorem-27-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-28', '#ch28-s2-p-theorem-28-1', is_korean=True),
            'ko/chapter-32/#ch28-s2-p-theorem-28-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-29', '#ch29-s2-p-theorem-29-1', is_korean=True),
            'ko/chapter-32/#ch29-s2-p-theorem-29-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-31', '#ch31-s2-p-theorem-31-1', is_korean=True),
            'ko/chapter-32/#ch31-s2-p-theorem-31-1',
        )
        # Non-existent section in Fold (s9 belongs only to new Ch. 13) must NOT falsely redirect.
        self.assertIsNone(
            passages.resolve_historical_redirect(config, 'chapter-13', '#ch13-s9-p-deadbeef1234'),
        )

        # Old compiler & analysis chapters (Ch. 14-20) -> Appendix A.1-A.7 (untranslated -> EN fallback)
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-14', '#ch14-s3-p-corollary-14-4'),
            'appendix-a1/#ch14-s3-p-corollary-14-4',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-14', '#ch14-s2-p-theorem-14-2', is_korean=True),
            'appendix-a1/#app-a1-s2-p-theorem-a-1-2',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-16', '#ch16-s2-p-theorem-16-2'),
            'appendix-a3/#ch16-s2-p-theorem-16-2',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-20', '#ch20-s2-p-theorem-20-2'),
            'appendix-a7/#ch20-s2-p-theorem-20-2',
        )

        # Relocated Parts 2-3 (reused Ch. 22-36 and retired Ch. 37-38)
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-22', '#ch22-s3-p-corollary-22-4'),
            'chapter-14/#ch22-s3-p-corollary-22-4',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-22', '#ch22-s3-p-corollary-22-4', is_korean=True),
            'ko/chapter-14/#ch22-s3-p-corollary-22-4',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-23', '#ch23-s2-p-theorem-23-1', is_korean=True),
            'ko/chapter-15/#ch23-s2-p-theorem-23-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-25', '#ch25-s2-p-lemma-25-3'),
            'chapter-18/#ch25-s2-p-lemma-25-3',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-31', '#ch31-s2-p-proposition-31-2'),
            'chapter-26/#ch31-s2-p-proposition-31-2',
        )
        # chapter-33..37 are now live, so bare URLs stay; old 38-ch fragments redirect to Ch. 31..36,
        # while retired Ch. 38 redirects even bare to Ch. 37.
        self.assertIsNone(
            passages.resolve_historical_redirect(config, 'chapter-33', ''),
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-33', '#ch33-s2-p-theorem-33-2', is_korean=True),
            'ko/chapter-31/#ch31-s2-p-theorem-31-2',
        )
        self.assertIsNone(
            passages.resolve_historical_redirect(config, 'chapter-34', ''),
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-34', '#ch34-s3-p-theorem-34-8'),
            'chapter-33/#ch33-s3-p-theorem-33-8',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-34', '#ch34-s1-p-proposition-34-4', is_korean=True),
            'ko/chapter-33/#ch33-s1-p-proposition-33-4',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-35', '#ch35-s4-p-theorem-35-8', is_korean=True),
            'ko/chapter-34/#ch34-s4-p-theorem-34-8',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-35', '#ch35-notes-p-theorem-35-2', is_korean=True),
            'ko/chapter-36/#ch36-notes-p-theorem-36-2',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-36', '#ch36-s1-p-theorem-36-1', is_korean=True),
            'ko/chapter-35/#ch35-s1-p-theorem-35-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-37', '#ch37-s1-p-theorem-37-2', is_korean=True),
            'ko/chapter-36/#ch36-s1-p-theorem-36-2',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-38', '#ch38-s1-p-lemma-38-1', is_korean=True),
            'ko/chapter-37/#ch37-s1-p-lemma-37-1',
        )
        self.assertIsNone(
            passages.resolve_historical_redirect(config, 'chapter-35', ''),
        )
        self.assertIsNone(
            passages.resolve_historical_redirect(config, 'chapter-36', ''),
        )
        self.assertIsNone(
            passages.resolve_historical_redirect(config, 'chapter-37', ''),
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-38', ''),
            'chapter-37/',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-38', '#ch38-s1'),
            'chapter-37/#ch37-s1',
        )

        # 36-chapter edition (Ch. 30–36 -> Ch. 31–37) passages take highest precedence.
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-30', '#ch30-s3-p-theorem-30-6-fundamental', is_korean=True),
            'ko/chapter-31/#ch30-s3-p-theorem-30-6-fundamental',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-31', '#ch31-s2-p-theorem-31-1', is_korean=True),
            'ko/chapter-32/#ch31-s2-p-theorem-31-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-36', '#ch36-s1-p-lemma-36-1'),
            'chapter-37/#ch37-s1-p-lemma-37-1',
        )

        # 34-chapter edition (Ch. 27–34 -> Ch. 29–37) passages remain intact ahead of older rules.
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-27', '#ch27-s1-p-theorem-25-9', is_korean=True),
            'ko/chapter-29/#ch27-s1-p-theorem-25-9',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-28', '#ch28-s3-p-theorem-28-6'),
            'chapter-31/#ch30-s3-p-theorem-30-6-fundamental',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-29', '#ch29-s1-p-5ef65ca0d64c', is_korean=True),
            'ko/chapter-32/#ch32-s1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-34', '#ch34-s1-p-lemma-34-1'),
            'chapter-37/#ch37-s1-p-lemma-37-1',
        )

        # 33-chapter edition (Ch. 22–33 -> Ch. 22–37) passages remain intact ahead of older rules.
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-24', '#ch24-s2-p-lemma-24-1', is_korean=True),
            'ko/chapter-25/#ch24-s2-p-lemma-24-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-25', '#ch25-s3-p-theorem-25-5', is_korean=True),
            'ko/chapter-26/#ch25-s3-p-theorem-25-5',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-27', '#ch27-s3-p-theorem-27-6'),
            'chapter-31/#ch30-s3-p-theorem-30-6-fundamental',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-28', '#ch28-s1-p-5ef65ca0d64c', is_korean=True),
            'ko/chapter-32/#ch32-s1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-33', '#ch33-s1-p-lemma-33-1'),
            'chapter-37/#ch37-s1-p-lemma-37-1',
        )

        # 32-chapter edition (Ch. 21–32 -> Ch. 22–37) passages remain intact ahead of older rules.
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-21', '#ch21-s3-p-theorem-21-3'),
            'chapter-22/#ch22-s3-p-theorem-22-3',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-22', '#ch22-s3-p-proposition-22-4'),
            'chapter-23/#ch23-s3-p-proposition-23-4-letpoly',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-27', '#ch27-s1-p-5ef65ca0d64c', is_korean=True),
            'ko/chapter-32/#ch32-s1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-32', '#ch32-s1-p-lemma-32-1'),
            'chapter-37/#ch37-s1-p-lemma-37-1',
        )

        # 31-chapter edition passages for shifted Ch. 16–31 -> Ch. 17–37 remain intact.
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-16', '#ch16-s3-p-theorem-16-3'),
            'chapter-17/#ch17-s3-p-theorem-17-3',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-16', '#ch16-s2-p-lemma-16-1'),
            'chapter-17/#ch17-s2-p-lemma-17-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-16', '#ch16-s1-p-ae3e64295468'),
            'chapter-17/#ch17-s1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-17', '#ch17-s3-p-theorem-17-5'),
            'chapter-18/#ch18-s3-p-theorem-18-5',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-18', '#ch18-s4-p-corollary-18-4'),
            'chapter-19/#ch19-s4-p-corollary-19-4',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-19', '#ch19-s3-p-lemma-19-4'),
            'chapter-20/#ch20-s3-p-lemma-20-4',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-20', '#ch20-s3-p-theorem-20-3'),
            'chapter-22/#ch22-s3-p-theorem-22-3',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-21', '#ch21-s1-p-proposition-21-1'),
            'chapter-23/#ch23-s1-p-proposition-23-1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-25', '#ch25-s3-p-theorem-25-6'),
            'chapter-31/#ch30-s3-p-theorem-30-6-fundamental',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-26', '#ch26-s1-p-5ef65ca0d64c', is_korean=True),
            'ko/chapter-32/#ch32-s1',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-28', '#ch28-s4-p-theorem-28-8'),
            'chapter-34/#ch34-s4-p-theorem-34-8',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-31', '#ch31-s1-p-lemma-31-1'),
            'chapter-37/#ch37-s1-p-lemma-37-1',
        )
        # 38-chapter Appendix A aliases remain intact alongside 31-ch/32-ch redirects,
        # while retained 32-ch Ch. 18 aliases present on chapter-18 stay on chapter-18 (no false Appendix A.5 redirect).
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-17', '#ch17-s3-p-theorem-17-8'),
            'appendix-a4/#ch17-s3-p-theorem-17-8',
        )
        self.assertEqual(
            passages.resolve_historical_redirect(config, 'chapter-18', '#ch18-s3-p-theorem-18-4'),
            'appendix-a5/#ch18-s3-p-theorem-18-4',
        )
        for retained_ch18 in (
            'ch18-s1-p-lemma-18-1',
            'ch18-s2-p-lemma-18-2',
            'ch18-s2-p-lemma-18-4',
            'ch18-notes-p-lemma-18-2',
            'ch18-notes-p-lemma-18-4',
        ):
            self.assertIsNone(
                passages.resolve_historical_redirect(
                    config, 'chapter-18', f'#{retained_ch18}',
                    existing_ids={'ch18', retained_ch18},
                )
            )

        # Valid IDs on the current reused page must NEVER redirect.
        self.assertIsNone(
            passages.resolve_historical_redirect(
                config, 'chapter-21', '#ch21-s1-p-definition-21-1',
                existing_ids={'ch21', 'ch21-s1', 'ch21-s1-p-definition-21-1'},
            )
        )
        self.assertIsNone(
            passages.resolve_historical_redirect(
                config, 'chapter-13', '#ch13-s2-p-theorem-13-2',
                existing_ids={'ch13', 'ch13-s2', 'ch13-s2-p-theorem-13-2'},
            )
        )
        self.assertIsNone(
            passages.resolve_historical_redirect(config, 'chapter-21', ''),
        )

    def test_seminar_aliases_point_to_surviving_passages(self):
        page = ('<main><section><h2 id="ch16-s10">Reading for the Seminar</h2>'
                '<p><strong>Proof review · 20 minutes.</strong> Run <code>t_1</code> of Example 16.1 '
                'under both static and dynamic scoping (Theorem 16.20), and explain why closures fix '
                'the mismatch without needing any alpha-renaming at runtime.</p></section></main>')
        rendered = passages.address_passages(page)
        self.assertIn('<span id="ch16-s10-p-7572788976dd" '
                      'data-current-passage="ch16-s10-p-abce99a73486"></span>', rendered)
        targets = (
            ('ch21-s3-p-example-21-4', '978e1f75eda8', 'b44abe4e82d7'),
            ('ch21-exercises-p-exercise-21-9', 'c8705ae4e89e', '49f97c7a8913'),
            ('ch21-exercises-p-exercise-21-4', '40c4871a0bf1', 'e1d80e10e636'),
        )
        for target, *hashes in targets:
            for suffix in hashes:
                old = f'ch21-seminar-p-{suffix}'
                self.assertIn(old, passages.PUBLISHED_ALIASES[target])
                self.assertNotIn(old, passages.PUBLISHED_ALIASES)

    def test_pr3_edited_passage_aliases_are_preserved_in_en_and_ko(self):
        expected = {
            'ch02-p-1338ea5b21ed': 'ch02-p-c82d88b97af9',
            'ch02-s4-p-proposition-2-9': 'ch02-s4-p-7d1d3dece954',
            'ch02-s7-p-31993f2f08b1': 'ch02-s7-p-3e2afe150f0a',
            'ch16-s8-p-41d07f199409': 'ch16-s8-p-c8a13b7ab2c6',
            'ch16-s9-p-db48d3828b34': 'ch16-s9-p-dd824e1c93c2',
            'ch16-s9-p-07a33208ada2': 'ch16-s9-p-8ba527cf5a6b',
            'ch16-s9-p-3a6a9fef3cc6': 'ch16-s9-p-9b7e666724fa',
            'ch24-ex-p-041cfa03fae2': 'ch24-ex-p-04eb1915c1e0',
            'ch24-sol-p-44af20a792c5': 'ch24-sol-p-87fc6af4bcfd',
            'ch30-s10-p-09ce718d80c2': 'ch30-s10-p-e1f840aa7845',
            'ch37-s10-p-2c6aad6c5347': 'ch37-s10-p-d216694ac211',
        }
        for current, old in expected.items():
            self.assertIn(old, passages.PUBLISHED_ALIASES.get(current, ()))

        en_raw = (
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1 id="ch02">Chapter 2<span class="permalink-widget"></span></h1>'
            '<p><strong>Lean 4</strong> · <a href="lean/Determinacy.html">Determinacy.lean</a> (4 declarations)</p>'
            '<h2 id="ch02-s4">Loops<span class="permalink-widget"></span></h2>'
            '<p><strong>Proposition 2.9 (Nontermination of Ω).</strong> No finite derivation.</p>'
            '</section></main></body></html>'
        )
        ko_raw = (
            '<html><head><base href="./../"></head><body><main><section>'
            '<h1 id="ch02">2장<span class="permalink-widget"></span></h1>'
            '<p><strong>Lean 4</strong> · <a href="lean/Determinacy.html">Determinacy.lean</a> (4개 선언)</p>'
            '<h2 id="ch02-s4">반복<span class="permalink-widget"></span></h2>'
            '<p><strong>명제 2.9 (Ω의 비종료).</strong> 유한한 유도는 없다.</p>'
            '</section></main></body></html>'
        )
        en = passages.address_passages(en_raw)
        ko = korean_site.localized_page(en, ko_raw, 2, {1, 2, 3})
        for page in (en, ko):
            self.assertIn(
                '<span id="ch02-p-c82d88b97af9" data-current-passage="ch02-p-1338ea5b21ed"></span>',
                page,
            )
            self.assertIn(
                '<span id="ch02-s4-p-7d1d3dece954" data-current-passage="ch02-s4-p-proposition-2-9"></span>',
                page,
            )

    def test_seminar_aliases_preserve_published_addresses(self):
        current = 'ch16-s11-p-150a7095a7c5'
        self.assertTrue({
            'ch16-s10',
            'ch16-s10-p-abce99a73486',
            'ch16-s10-p-7572788976dd',
        }.issubset(passages.PUBLISHED_ALIASES[current]))


if __name__ == "__main__":
    unittest.main()
