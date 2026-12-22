from pathlib import Path
import sys
import base64
import subprocess
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'verso'), str(ROOT / 'scripts')]
import translation
import translation_intake as intake
import korean_site


class TranslationTests(unittest.TestCase):
    def test_same_math_can_move_within_but_not_between_paragraphs(self):
        translation.check_pair('Evaluate $`x` at $`s`.', '$`s`에서 $`x`를 평가한다.')
        with self.assertRaisesRegex(ValueError, 'formula'):
            translation.check_pair('Read $`x`.\n\nRead $`y`.', '$`y`를 읽는다.\n\n$`x`를 읽는다.')

    def test_appendix_queue_cli_keeps_numbered_chapter_default(self):
        command = [sys.executable, str(ROOT / 'verso/translation.py')]
        chapters = subprocess.check_output([*command, '--queue'], text=True).split()
        expected = []
        self.assertTrue(all(unit.isdecimal() for unit in chapters))
        extended = subprocess.check_output(
            [*command, '--queue', '--include-appendix'], text=True).split()
        self.assertEqual([unit for unit in extended if unit.isdecimal()], chapters)
        self.assertEqual([unit for unit in extended if not unit.isdecimal()], expected)
        self.assertEqual(extended, chapters)
        help_text = subprocess.check_output([*command, '--help'], text=True)
        self.assertIn('--include-appendix', help_text)
        self.assertEqual(subprocess.run([*command, '--include-appendix'],
                                        capture_output=True).returncode, 2)

    def test_math_text_can_be_translated_in_inline_and_display_roles(self):
        for marker in ('$', '$$'):
            en = marker + r'`n+1\quad\text{for every integer }n`'
            ko = marker + r'`n+1\quad\text{모든 정수 }n`'
            with self.subTest(marker=marker):
                translation.check_pair(en, ko)
        translation.check_pair(
            r'$$`\begin{aligned}x&=1\\' '\n' r'y&=\text{the next value}\end{aligned}`',
            r'$$`\begin{aligned}x&=1\\' '\n' r'y&=\text{다음 값}\end{aligned}`')
        translation.check_pair(
            r'Use $`x\text{for every integer}` and $`y\text{the same value}`.',
            r'$`y\text{같은 값}`와 $`x\text{모든 정수}`를 쓴다.')
        translation.check_pair(
            r'Use $`x\text{first value}` and $`x\text{second value}`.',
            r'$`x\text{둘째 값}`와 $`x\text{first value}`를 쓴다.')

    def test_math_text_matching_reassigns_an_already_matched_formula(self):
        translation.check_pair(
            r'Use $`\text{first value}+\text{second value}` and $`\text{first value}+\text{third value}`.',
            r'$`\text{첫 값}+\text{셋째 값}`와 $`\text{첫 값}+\text{second value}`를 쓴다.')

    def test_math_text_policy_rejects_changes_outside_plain_prose(self):
        en = r'$`n+1\quad\text{for every integer }n`'
        ko = r'$`n+1\quad\text{모든 정수 }n`'
        for original, changed in [
            (en, ko.replace('n+1', 'n-1')),
            (en, ko.replace('}n', '}m')),
            (en, ko.replace(r'\quad', r'\qquad')),
            (en, ko.replace('}n', 'n')),
            (en, '$' + ko),
            ('$' + en, '$$' + ko),
            (r'$`n`과 $`n`', r'$`n`과 ⟪0⟫'),
            (en, ko.replace('모든 정수', '')),
            (en, ko.replace('모든 정수', '모든 정수 2')),
            (en, ko.replace('모든 정수', r'모든 \alpha')),
            (en, ko.replace('모든 정수', '모든 {정수}')),
            (en, ko.replace('모든 정수', '모든 정수_')),
            (en, en.replace('for every integer', 'for some integer')),
            (r'$`\text{true and false}`', r'$`\text{참과 거짓}`'),
            (r'$`\text{first value`', r'$`\text{첫 값`'),
            (r'$`\text{first value}`', r'$`\text{첫 값}`' + ' $`x`'),
            (r'$`\text{first value}`', r'$`\text{, .}`'),
            (r'$`\text{for every integer }n`', r'$`\text{모든 정수}n`'),
            (r'$`\text{ for every}`', r'$`\text{모든}`'),
            (r'$`\text{Nat}`', r'$`\text{자연수}`'),
            (r'$`\text{n + 1}`', r'$`\text{정수}`'),
            (r'$`\text{\text{first value}}`', r'$`\text{\text{첫 값}}`'),
            (r'$`\text{\text{x} + \text{for every}}`', r'$`\text{\text{x} + \text{모든}}`'),
            (r'$`\\text{first value}`', r'$`\\text{첫 값}`'),
            (r'$`\mathrm{first value}`', r'$`\mathrm{첫 값}`'),
            (r'`\text{first value}`', r'`\text{첫 값}`'),
            (r'[`x`](first)', r'[`x`](second)'),
        ]:
            with self.subTest(original=original, changed=changed), self.assertRaisesRegex(ValueError, 'formula'):
                translation.check_pair(original, changed)

    def test_paragraphs_destinations_identifiers_and_spelling(self):
        for en, ko in [
            ('Read.\n\nProve.', '읽어라.'),
            ('[Result](chapter-02/#a)', '[결과](chapter-02/#b)'),
            ('*Theorem 1.3.*', '*정리 1.4.*'),
            ('*Theorem 1.3.*', '*보조정리 1.3.*'),
            ('Selected cases checked in Lean.', 'Lean으로 검사됨.'),
            ('*Structural induction* gives the claim.', '*구조 귀납법*을 쓴다.'),
            ('*Structural induction* gives the claim.', '*귀납*을 쓴다.'),
            ('Do the exercise.', 'Do the exercise.'),
        ]:
            with self.subTest(en=en), self.assertRaises(ValueError):
                translation.check_pair(en, ko)

    def test_source_and_relevant_term_changes_invalidate_independently(self):
        src = 'By structural induction.'
        initial = translation.stamps(src)
        self.assertNotEqual(initial[0], translation.stamps(src + ' Hence.')[0])
        records = translation.terms()
        with patch.dict(records['structural induction'], ko='새 표기'):
            self.assertNotEqual(initial[1], translation.stamps(src)[1])
        with patch.dict(records['free variable'], ko='새 표기'):
            self.assertEqual(initial, translation.stamps(src))

    def test_glossary_distinguishes_ambiguous_translations(self):
        records = translation.terms()
        for en, preferred in [('body', '본체'), ('frame', '프레임'), ('witness', '증인')]:
            self.assertEqual(records[en]['ko'], preferred)
            self.assertTrue(records[en]['evidence'])
        translation.check_pair('Evidence in the main text uses this framework.',
                               '본문에 이 틀을 사용하는 증거가 있다.')
        translation.check_pair('This witness is a state.', '이 증인은 상태다.')
        with self.assertRaisesRegex(ValueError, 'glossary forbids'):
            translation.check_pair('The oracle answers queries.', '신탁은 질의에 답한다.')

    def test_stale_edition_preserves_inbound_url_without_presenting_old_text(self):
        with TemporaryDirectory() as tmp:
            site = Path(tmp)
            (site / 'index.html').write_text('<main><div class="titlepage"><h1>Book</h1><p>Preface</p></div></main>')
            for u in translation.ALL_UNITS:
                slug = f'appendix-{u.lower()}' if isinstance(u, str) else f'chapter-{u:02}'
                dest = site / slug / 'index.html'
                dest.parent.mkdir()
                dest.write_text('<main><h1>Chapter</h1></main>')
            with patch.object(korean_site, 'state', lambda n: 'stale' if n == 1 else 'missing'):
                korean_site.publish(site, site)
            outdated = (site / 'ko/chapter-01/index.html').read_text()
            self.assertIn('번역 갱신 대기', outdated)
            self.assertIn('href="../../chapter-01/index.html"', outdated)
            self.assertIn('location.hash', outdated)
            self.assertFalse((site / 'ko/chapter-02/index.html').exists())
            self.assertIn('ko/index.html#ch02', (site / 'chapter-02/index.html').read_text())
            self.assertIn('ko/index.html#app-a1', (site / 'appendix-a1/index.html').read_text())

    def test_korean_preface_links_to_available_appendix(self):
        english = '<main><div class="titlepage"><h1>Book</h1><p>Preface</p></div></main>'
        target = '<a href="appendix-a1/index.html">부록 A</a>'
        for available, prefix in [({'A1'}, 'ko/'), (set(), '')]:
            with self.subTest(available=available):
                page = korean_site.localized_home(english, {'part-1': '1부'}, {}, available)
                preface = page.split('<div class="titlepage">', 1)[1].split('</div>', 1)[0]
                expected = target.replace('href="', f'href="{prefix}')
                self.assertEqual(preface.count(expected), 2)
                if prefix:
                    self.assertNotIn(target, preface)

    def test_appendix_unit_parsing_and_numbered_results(self):
        self.assertEqual(translation.parse_unit('13'), 13)
        self.assertEqual(translation.parse_unit('a3'), 'A3')
        translation.check_pair('*Theorem A.3.2 (Compiled commands).* Text.', '*정리 A.3.2 (컴파일된 명령).* 본문.')
        with self.assertRaises(ValueError):
            translation.check_pair('*Theorem A.3.2.* Text.', '*보조정리 A.3.2.* 본문.')
        self.assertTrue(all(isinstance(n, int) for n in translation.queue()))

    def test_human_translation_pr_holds_queue(self):
        def pages(url):
            if 'issues?' in url:
                return []
            if '/files' in url:
                return [{'filename': 'verso/PLBook/Translations/Ch02.lean'}]
            return [{'number': 10, 'html_url': 'pr/10'}]
        with patch.object(intake, 'pages', pages), patch.object(intake, 'queue', return_value=[2]):
            self.assertEqual(intake.select(), (None, 'Translation review in progress: pr/10 blocked_by=#10 state=unknown'))

    def test_pr49_head_4d98a02_against_old_and_changed_base(self):
        before = ('13027010e7045f683f944391b6248139f80ea333dbbab2f26ce916cbb9e626e8',
                  'f8fe687d84e0f94bf60ff131f378174666af4290ec08022170f140be52cacaf1')
        header = '-- English SHA-256: %s\n-- Terminology SHA-256: %s\n' % before
        files = [{'sha': '85f7f03e380c5fab642f2b12bfb3c63c539e5d60', 'filename': 'verso/PLBook/Translations/Ch03.lean'}]
        with patch.object(intake, 'api', return_value={'content': base64.b64encode(header.encode())}) as blob, patch.object(
                intake, 'stamps', return_value=before) as base:
            self.assertEqual(intake.fingerprint(files), 'current')
            base.return_value = ('f34cfbf7a3903c8576ea28267fd8407222d62c0a8ab77e643add02d3e1507dbd', before[1])
            self.assertEqual(intake.fingerprint(files), 'stale')
            blob.return_value = {'content': ''}
            self.assertEqual(intake.fingerprint(files), 'unknown')

    def test_blocked_outputs_with_unreadable_blob(self):
        with TemporaryDirectory() as tmp:
            summary, output = Path(tmp) / 'summary', Path(tmp) / 'output'
            pr = {'number': 49, 'html_url': 'pr/49'}
            files = [{'filename': 'verso/PLBook/Translations/Ch03.lean', 'sha': 'unavailable'}]
            with patch.object(intake, 'pages', side_effect=[[], [pr], files]), patch.object(intake, 'queue', return_value=[3]), patch.object(
                    intake, 'api', side_effect=ValueError()), patch.dict(intake.os.environ, {'GITHUB_STEP_SUMMARY': str(summary), 'GITHUB_OUTPUT': str(output)}):
                intake.main()
                self.assertEqual(output.read_text(), 'blocked_by=#49\nstate=unknown\n')
                self.assertIn('pr/49', summary.read_text())
