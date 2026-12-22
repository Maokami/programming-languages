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
import editions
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

    def test_glossary_rejects_changed_headword_or_equivalent(self):
        original = (translation.BOOK / 'Glossary.lean').read_text()
        korean = (translation.KOREAN / 'Glossary.lean').read_text()
        for old, new in [('metavariable', 'metavariables'), ('메타변수', '메타 변수')]:
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'headword'):
                translation.glossary_prose(original, korean.replace(f'  * {old}\n', f'  * {new}\n', 1))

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

    def test_reference_cards_are_verified_without_changing_queue_contract(self):
        self.assertEqual(
            translation.REFERENCE_CARDS,
            ('LanguageCard', 'MachineCard', 'LambdaCard', 'Glossary'),
        )
        for module in translation.REFERENCE_CARDS:
            with self.subTest(module=module):
                translation.verify_reference_card(module)
        self.assertEqual(translation.queue(), [])
        self.assertEqual(translation.queue(include_appendix=True), [])

    def test_verify_reference_card_rejects_missing_and_stale_files(self):
        with TemporaryDirectory() as tmp:
            fake_book = Path(tmp) / 'PLBook'
            fake_ko = fake_book / 'Translations'
            fake_ko.mkdir(parents=True)
            en_text = 'import VersoManual\n\n#doc (Manual) "Glossary" =>\n\nHello world.\n'
            (fake_book / 'Glossary.lean').write_text(en_text)
            with (
                patch.object(translation, 'BOOK', fake_book),
                patch.object(translation, 'KOREAN', fake_ko),
                patch.object(translation, 'terms', return_value={}),
            ):
                with self.assertRaisesRegex(ValueError, 'missing Korean translation'):
                    translation.verify_reference_card('Glossary')
                korean = 'import VersoManual\n\n#doc (Manual) "영한 용어집" =>\n\n안녕.\n'
                for index in range(2):
                    fingerprints = list(translation.stamps(en_text))
                    fingerprints[index] = '0' * 64
                    with self.subTest(index=index), self.assertRaisesRegex(ValueError, 'out of date'):
                        (fake_ko / 'Glossary.lean').write_text(
                            f'-- English SHA-256: {fingerprints[0]}\n'
                            f'-- Terminology SHA-256: {fingerprints[1]}\n' + korean
                        )
                        translation.verify_reference_card('Glossary')

    def test_korean_preface_and_pages_localize_available_card_links(self):
        english_home = '<main><div class="titlepage"><h1>Book</h1><p>Preface</p></div></main>'
        card_targets = (
            ('imp-card', '<a href="imp-card/index.html">IMP 카드</a>'),
            ('machine-card', '<a href="machine-card/index.html">스택 기계 카드</a>'),
            ('lambda-card', '<a href="lambda-card/index.html">람다 계산법 카드</a>'),
        )
        for available, expect_ko in [({'imp-card', 'machine-card', 'lambda-card'}, True), (set(), False)]:
            with self.subTest(available=sorted(available)):
                page = korean_site.localized_home(english_home, {'part-1': '1부'}, {}, available)
                preface = page.split('<div class="titlepage">', 1)[1].split('</div>', 1)[0]
                for slug, link in card_targets:
                    expected = link.replace('href="', 'href="ko/') if expect_ko else link
                    self.assertIn(expected, preface)
                    if expect_ko:
                        self.assertNotIn(link, preface)
                self.assertIn('<a href="glossary/index.html">용어집</a>', preface)

    def test_localize_card_links_preserves_fragments_and_skips_unlisted_targets(self):
        sample = (
            '<a href="imp-card/index.html#imp-a1">A.1</a>'
            '<a href="machine-card/index.html#machine-b9">B.9</a>'
            '<a href="lambda-card/index.html#lambda-c8">C.8</a>'
            '<a href="ko/imp-card/index.html#imp-a2">already</a>'
            '<a href="glossary/index.html#term">glossary</a>'
            '<a href="https://example.org/imp-card/index.html">ext</a>'
        )
        rewritten = korean_site.localize_card_links(sample, {'imp-card', 'lambda-card'})
        self.assertIn('href="ko/imp-card/index.html#imp-a1"', rewritten)
        self.assertIn('href="machine-card/index.html#machine-b9"', rewritten)
        self.assertIn('href="ko/lambda-card/index.html#lambda-c8"', rewritten)
        self.assertIn('href="ko/imp-card/index.html#imp-a2"', rewritten)
        self.assertNotIn('ko/ko/', rewritten)
        self.assertIn('href="glossary/index.html#term"', rewritten)
        self.assertIn('href="https://example.org/imp-card/index.html"', rewritten)

    def test_localized_reference_card_aligns_ids_headings_and_internal_links(self):
        en_html = (
            '<!doctype html><html lang="en"><head><base href="./../">'
            '<title>IMP Language Card</title></head><body>'
            '<header></header>'
            '<div class="split-toc"><table><tr><td>'
            '<a href="find/?domain=Verso.Genre.Manual.section&amp;name=imp-a1">A.1 Syntax</a>'
            '</td></tr></table></div>'
            '<main><section><h1 id="imp-card">IMP Language Card'
            '<span class="permalink-widget"></span></h1>'
            '<p>See <a href="imp-card/index.html#imp-a1">A.1</a> and '
            '<a href="chapter-01/index.html#ch01-s5">Ch 1</a> and '
            '<a href="appendix-a1/index.html">App A.1</a>.</p>'
            '<h2 id="imp-a1">A.1 Syntax<span class="permalink-widget"></span></h2>'
            '<p>Body text.</p></section></main></body></html>'
        )
        en_with_ids = editions.address_reference_blocks(en_html, 'imp-card')
        self.assertIn('<p id="imp-card-p-1">', en_with_ids)
        self.assertIn('<p id="imp-card-p-2">', en_with_ids)
        # Re-applying must not duplicate IDs.
        self.assertEqual(editions.address_reference_blocks(en_with_ids, 'imp-card'), en_with_ids)

        ko_raw = (
            '<html><body><main><section><h1>IMP 언어 카드'
            '<span class="permalink-widget"></span></h1>'
            '<p><a href="imp-card/index.html#imp-a1">A.1</a>, '
            '<a href="chapter-01/index.html#ch01-s5">1장</a>, '
            '<a href="appendix-a1/index.html">부록 A.1</a>을 보라.</p>'
            '<h2 id="imp-a1">A.1 구문<span class="permalink-widget"></span></h2>'
            '<p>본문.</p></section></main></body></html>'
        )
        available = {1, 'A1', 'imp-card', 'machine-card', 'lambda-card'}
        ko_page = korean_site.localized_reference_card(
            en_with_ids, ko_raw, 'imp-card', 'LanguageCard', available
        )
        ko_page = korean_site.edition_link(ko_page, 'imp-card/index.html', 'English', 'en')
        self.assertIn('<html lang="ko">', ko_page)
        self.assertIn('<base href="../../">', ko_page)
        self.assertIn('<title>IMP 언어 카드</title>', ko_page)
        self.assertIn('<h1 id="imp-card">IMP 언어 카드', ko_page)
        self.assertIn('<p id="imp-card-p-1">', ko_page)
        self.assertIn('<p id="imp-card-p-2">', ko_page)
        self.assertIn('href="ko/imp-card/#imp-a1">A.1 구문</a>', ko_page)
        self.assertIn('href="ko/imp-card/index.html#imp-a1"', ko_page)
        self.assertIn('href="ko/chapter-01/index.html#ch01-s5"', ko_page)
        self.assertIn('href="ko/appendix-a1/index.html"', ko_page)
        self.assertIn('href="imp-card/index.html">English</a>', ko_page)

        with self.assertRaisesRegex(ValueError, 'paragraph alignment'):
            korean_site.localized_reference_card(
                en_with_ids,
                ko_raw.replace('<p>본문.</p>', ''),
                'imp-card', 'LanguageCard', available,
            )
        with self.assertRaisesRegex(ValueError, 'mismatched paragraph kind'):
            korean_site.localized_reference_card(
                en_with_ids,
                ko_raw.replace('<p>본문.</p>', '<pre>본문.</pre>'),
                'imp-card', 'LanguageCard', available,
            )
        with self.assertRaisesRegex(ValueError, 'heading alignment'):
            korean_site.localized_reference_card(
                en_with_ids,
                ko_raw.replace('<h2 id="imp-a1">A.1 구문<span class="permalink-widget"></span></h2>', ''),
                'imp-card', 'LanguageCard', available,
            )
        # Fallback ID synthesis when English page has no pre-assigned block IDs.
        ko_fallback = korean_site.localized_reference_card(
            en_html, ko_raw, 'imp-card', 'LanguageCard', available
        )
        self.assertIn('<p id="imp-card-p-1">', ko_fallback)
        self.assertEqual(editions.address_reference_blocks('<div>no main</div>', 'imp-card'), '<div>no main</div>')

    def test_localized_page_and_part_intro_rewrite_card_links(self):
        en_part = (
            '<html lang="en"><head><base href="./../"><title>Part 1 Introduction</title></head>'
            '<body><header></header><main><section><h1 id="part-1">Part 1 Introduction'
            '<span class="permalink-widget"></span></h1>'
            '<p>See <a href="imp-card/index.html#imp-a1">IMP</a>.</p>'
            '</section></main></body></html>'
        )
        ko_part = (
            '<html><body><main><section><h1>1부 들어가며<span class="permalink-widget"></span></h1>'
            '<p><a href="imp-card/index.html#imp-a1">IMP 카드</a>를 보라.</p>'
            '</section></main></body></html>'
        )
        rendered_part = korean_site.localized_part_intro(
            en_part, ko_part, 'part-1', 'Part1Intro', {'imp-card'}
        )
        self.assertIn('href="ko/imp-card/index.html#imp-a1"', rendered_part)

        en_ch = (
            '<html lang="en"><head><base href="./../"><title>Chapter 1</title></head>'
            '<body><header></header><main><section><h1 id="ch01">1. Arithmetic'
            '<span class="permalink-widget"></span></h1>'
            '<p id="ch01-p-1" data-passage="1">See <a href="imp-card/index.html#imp-a3">A.3</a>.</p>'
            '</section></main></body></html>'
        )
        ko_ch = (
            '<html><body><main><section><h1>1. 산술식<span class="permalink-widget"></span></h1>'
            '<p><a href="imp-card/index.html#imp-a3">A.3</a>을 보라.</p>'
            '</section></main></body></html>'
        )
        rendered_ch = korean_site.localized_page(en_ch, ko_ch, 1, {1, 'imp-card'})
        self.assertIn('href="ko/imp-card/index.html#imp-a3"', rendered_ch)

    def test_publish_builds_and_indexes_present_reference_cards(self):
        with TemporaryDirectory() as tmp:
            site = Path(tmp) / 'site'
            work = Path(tmp) / 'work'
            site.mkdir()
            work.mkdir()
            (site / 'index.html').write_text('<main><div class="titlepage"><h1>Book</h1><p>Preface</p></div></main>')
            for u in translation.ALL_UNITS:
                slug = editions.unit_slug(u)
                dest = site / slug / 'index.html'
                dest.parent.mkdir(parents=True)
                if u == 1:
                    dest.write_text(
                        '<!doctype html><html lang="en"><head><base href="./../">'
                        '<title>1. Arithmetic</title></head><body><header></header>'
                        '<div class="course-toc"></div>'
                        '<nav class="prev-next-buttons"></nav>'
                        '<main><section><h1 id="ch01">1. Arithmetic'
                        '<span class="permalink-widget"></span></h1>'
                        '<p id="ch01-p-1" data-passage="1">See '
                        '<a href="imp-card/index.html#imp-a1">A.1</a> '
                        '<a href="glossary/index.html#glossary-part-1">Glossary</a>.</p>'
                        '</section></main></body></html>'
                    )
                else:
                    dest.write_text('<main><h1>Chapter</h1></main>')
            card_en = (
                '<!doctype html><html lang="en"><head><base href="./../">'
                '<title>IMP Language Card</title></head><body><header></header>'
                '<div class="course-toc"></div>'
                '<nav class="prev-next-buttons">'
                '<a href="machine-card/#machine-card" title="Stack Machine Card">'
                '<span class="where">Stack Machine Card</span></a></nav>'
                '<main><section><h1 id="imp-card">IMP Language Card'
                '<span class="permalink-widget"></span></h1>'
                '<p id="imp-card-p-1">Card intro <a href="imp-card/index.html#imp-a1">A.1</a>.</p>'
                '<h2 id="imp-a1">A.1 Syntax<span class="permalink-widget"></span></h2>'
                '<p id="imp-card-p-2">Rules.</p></section></main>'
                '<nav class="prev-next-buttons">'
                '<a href="machine-card/#machine-card" title="Stack Machine Card">'
                '<span class="where">Stack Machine Card</span></a></nav>'
                '</body></html>'
            )
            (site / 'imp-card').mkdir()
            (site / 'imp-card/index.html').write_text(card_en)

            glossary_en = card_en.replace('IMP Language Card', 'Glossary').replace(
                'imp-card', 'glossary').replace('imp-a1', 'glossary-part-1')
            (site / 'glossary').mkdir()
            (site / 'glossary/index.html').write_text(glossary_en)

            def fake_run(cmd, **kwargs):
                if '--output' in cmd:
                    ch1_out = Path(cmd[-1]) / 'html-multi' / 'chapter-01'
                    ch1_out.mkdir(parents=True, exist_ok=True)
                    (ch1_out / 'index.html').write_text(
                        '<html><body><main><section><h1>1. 산술식'
                        '<span class="permalink-widget"></span></h1>'
                        '<p><a href="imp-card/index.html#imp-a1">A.1</a>과 '
                        '<a href="glossary/index.html#glossary-part-1">용어집</a>을 보라.</p>'
                        '</section></main></body></html>'
                    )
                    out = Path(cmd[-1]) / 'html-multi' / 'imp-card'
                    out.mkdir(parents=True, exist_ok=True)
                    (out / 'index.html').write_text(
                        '<html><body><main><section><h1>IMP 언어 카드'
                        '<span class="permalink-widget"></span></h1>'
                        '<p>카드 소개 <a href="imp-card/index.html#imp-a1">A.1</a>.</p>'
                        '<h2 id="imp-a1">A.1 구문<span class="permalink-widget"></span></h2>'
                        '<p>규칙.</p></section></main></body></html>'
                    )

                    glossary_out = out.with_name('glossary')
                    glossary_out.mkdir()
                    (glossary_out / 'index.html').write_text(
                        (out / 'index.html').read_text().replace('IMP 언어 카드', '영한 용어집')
                        .replace('imp-card', 'glossary').replace('imp-a1', 'glossary-part-1')
                    )

            with (
                patch.object(korean_site, 'state', lambda u: 'current' if u == 1 else 'missing'),
                patch.object(korean_site, 'verify') as verify_unit,
                patch.object(korean_site, 'verify_reference_card') as verify_card,
                patch.object(korean_site.subprocess, 'run', side_effect=fake_run),
                patch.object(korean_site.subprocess, 'check_output', return_value=''),
            ):
                korean_site.publish(site, work)

            verify_unit.assert_called_once_with(1)
            self.assertEqual([entry.args for entry in verify_card.call_args_list],
                             [('LanguageCard',), ('Glossary',)])
            ko_ch1 = (site / 'ko/chapter-01/index.html').read_text()
            self.assertIn('href="ko/imp-card/index.html#imp-a1"', ko_ch1)
            self.assertNotIn('href="imp-card/index.html#imp-a1"', ko_ch1)
            self.assertIn('href="ko/glossary/index.html#glossary-part-1"', ko_ch1)
            en_glossary = (site / 'glossary/index.html').read_text()
            ko_glossary = (site / 'ko/glossary/index.html').read_text()
            self.assertIn('href="ko/glossary/index.html">한국어</a>', en_glossary)
            self.assertIn('href="glossary/index.html">English</a>', ko_glossary)
            self.assertIn('href="ko/glossary/index.html#glossary-part-1"', ko_glossary)
            for glossary_page in (en_glossary, ko_glossary):
                self.assertIn("addEventListener('hashchange', syncFragment)", glossary_page)
            ko_card = (site / 'ko/imp-card/index.html').read_text()
            en_card = (site / 'imp-card/index.html').read_text()
            self.assertIn('href="ko/imp-card/index.html">한국어</a>', en_card)
            self.assertIn('href="imp-card/index.html">English</a>', ko_card)
            self.assertIn('aria-current="page" href="ko/imp-card/index.html"', ko_card)
            self.assertIn('href="ko/imp-card/index.html#imp-a1"', ko_card)
            self.assertEqual(ko_card.count('title="스택 기계 카드"'), 2)
            self.assertEqual(ko_card.count('<span class="where">스택 기계 카드</span>'), 2)
            self.assertNotIn('Stack Machine Card', ko_card)
            import json as _json
            search = _json.loads((site / 'ko/search-passages.json').read_text())
            self.assertTrue(any(href == 'ko/imp-card/index.html#imp-card-p-1' for _, href, _ in search))

    def test_course_nav_links_korean_reference_cards_to_ko_edition(self):
        groups = list(editions.units())
        names = {u: f'Unit {u}' for u in editions.ALL_UNITS}
        rows = {u: (f'ko/{editions.unit_slug(u)}/index.html', 'ko', f'장 {u}', '') for u in editions.ALL_UNITS}
        nav = editions.course_nav(groups, names, None, True, reference='imp-card', korean_rows=rows)
        self.assertIn('aria-current="page" href="ko/imp-card/index.html"', nav)
        self.assertIn('href="ko/machine-card/index.html"', nav)
        self.assertIn('href="ko/lambda-card/index.html"', nav)
        self.assertIn('href="ko/glossary/index.html"', nav)
        self.assertIn('href="ko/contributions/index.html"', nav)
        en_nav = editions.course_nav(groups, names, None, True, reference='imp-card')
        self.assertIn('aria-current="page" href="imp-card/index.html"', en_nav)
        self.assertNotIn('href="ko/imp-card/index.html"', en_nav)
