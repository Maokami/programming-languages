from pathlib import Path
import sys
import base64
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
