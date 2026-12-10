"""Compare the merge gate with Git's squash tree and the canonical chapter verifier."""
import base64
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import merge_translation as merger
import translation_intake as intake


class TranslationSquashTests(unittest.TestCase):
    def test_valid_parents_can_squash_to_a_stale_translation(self):
        with TemporaryDirectory() as tmp:
            self.addCleanup(os.chdir, Path.cwd())
            os.chdir(tmp)
            verso = Path(tmp) / 'verso'
            source = verso / 'PLBook/Ch01.lean'
            chapter = verso / 'PLBook/Translations/Ch01.lean'
            policy = verso / 'term-evidence.json'
            chapter.parent.mkdir(parents=True)
            shutil.copy(ROOT / 'verso/translation.py', verso)
            (source.parent / 'Glossary.lean').write_text(
                ':::table +header\n*\n  * English\n  * Korean\n  * Meaning\n  * Source\n'
                '*\n  * term\n  * 용어\n  * Term.\n  * Session 1\n:::\n')
            source.write_text('A term.\n' * 8)
            body = '용어.\n' * 8

            def git(*args):
                return subprocess.check_output(['git', '-c', 'user.name=Fixture', '-c',
                    'user.email=test@example.org', '-c', 'commit.gpgSign=false', *args], text=True).strip()

            def cli(*args, check=True):
                return subprocess.run([sys.executable, '-I', str(verso / 'translation.py'), *args],
                                      check=check, capture_output=True, text=True)

            def header():
                return '\n'.join(cli('--chapter', '1').stdout.splitlines()[:2]) + '\n'

            git('init', '-q', '-b', 'base')
            policy.write_text('{}')
            original = header()
            chapter.write_text(original + body)
            policy.write_text('{"term":{"forbidden":["사용하지않는표기"]}}')
            revised = header()
            self.assertNotEqual(original, revised)
            git('add', '.')
            git('commit', '-qm', 'New policy with old translation header')
            ancestor = git('rev-parse', 'HEAD')
            git('switch', '-qc', 'proposal')
            policy.write_text('{}')
            chapter.write_text(original + body.rstrip()[:-1] + '!\n')
            cli('--check', '1')
            git('commit', '-qam', 'Restore policy and revise last sentence')
            head = git('rev-parse', 'HEAD')
            git('switch', '-q', 'base')
            chapter.write_text(revised + body)
            cli('--check', '1')
            git('commit', '-qam', 'Update translation header')
            base = git('rev-parse', 'HEAD')
            files = [{'filename': str(path.relative_to(tmp)), 'status': 'modified',
                      'sha': git('rev-parse', f'{head}:{path.relative_to(tmp)}')} for path in (chapter, policy)]
            pr = {'draft': False, 'number': 7, 'title': '[Korean translation] 1',
                  'user': {'login':'github-actions[bot]'}, 'base': {'ref':'main'},
                  'head': {'sha': head, 'repo': {'full_name': merger.REPO}}}
            review = {'state': 'APPROVED', 'commit_id': head, 'user': {'type': 'User', 'login': 'Maokami'}}
            status = {'context':'Textbook verification', 'state':'success', 'creator': pr['user']}

            def api(path):
                if path.endswith(f'/compare/{base}...{head}'):
                    return {'merge_base_commit': {'sha': ancestor}}
                if '/git/ref/heads/' in path:
                    return {'object': {'sha': base}}
                file, ref = path.split('/contents/')[1].split('?ref=')
                raw = subprocess.check_output(['git', 'show', f'{ref}:{file}'])
                return {'content': base64.b64encode(raw).decode(), 'size': len(raw), 'encoding': 'base64'}

            # Capture the only external write. Git and the verifier run normally.
            run = subprocess.run
            writes = []
            def record(cmd, *args, **kwargs):
                if cmd[0] == 'gh':
                    writes.append(cmd)
                    return subprocess.CompletedProcess(cmd, 0)
                return run(cmd, *args, **kwargs)

            with patch.object(intake, 'ROOT', verso), patch.object(intake, 'chapter_paths', return_value=(source, chapter)), patch.object(
                    intake, 'api', side_effect=api), patch.object(merger, 'api', side_effect=api), patch.object(
                    merger, 'pages', side_effect=[[pr], [review], files, [status]]), patch.object(subprocess, 'run', side_effect=record):
                decision = merger.merge_one()
                fingerprint = intake.fingerprint(files, pr)
            git('merge', '-q', '--squash', 'proposal')
            self.assertTrue(chapter.read_text().startswith(revised))
            self.assertTrue(chapter.read_text().endswith('!\n'))
            self.assertEqual(header(), original)
            check = cli('--check', '1', check=False)
            self.assertNotEqual(check.returncode, 0)
            self.assertIn('out of date', check.stderr)
            self.assertEqual((decision, fingerprint, writes), (False, 'stale', []))

    def test_existing_chapter_uses_merged_header_without_term_edits(self):
        original = '-- English SHA-256: ' + 'a' * 64 + '\n-- Terminology SHA-256: ' + 'b' * 64 + '\n'
        current = original.replace('a' * 64, 'c' * 64)
        body = 'Paragraph.\n' * 8
        proposal = original + body + 'End.\n'
        path = 'verso/PLBook/Translations/Ch01.lean'
        file = {'filename': path, 'status': 'modified', 'sha': 'blob'}
        def api(url):
            if '/compare/' in url:
                return {'merge_base_commit': {'sha': 'ancestor'}}
            endpoint = f'repos/{intake.REPO}/contents/{path}?ref='
            self.assertIn(url, (endpoint + 'head', endpoint + 'ancestor'))
            data = {endpoint + 'head': proposal, endpoint + 'ancestor': original + body}[url].encode()
            return {'content': base64.b64encode(data).decode(), 'size': len(data), 'encoding': 'base64'}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            local = root / path.removeprefix('verso/')
            local.parent.mkdir(parents=True)
            source = root / 'Ch01.lean'
            source.touch()
            with patch.object(intake, 'ROOT', root), patch.object(intake, 'api', side_effect=api), patch.object(
                    intake, 'chapter_paths', return_value=(source, local)), patch.object(intake, 'stamps', return_value=('c'*64, 'b'*64)):
                pr = {'head': {'sha': 'head'}}
                self.assertEqual(intake.fingerprint([file], pr), 'unknown')  # Base deleted it.
                local.write_text(current + body)
                self.assertEqual(intake.fingerprint([file], pr), 'current')
                self.assertEqual(intake.fingerprint([dict(file, status='added')], pr), 'unknown')  # Incompatible add/add.
                local.write_text(current + body + 'Different end.\n')
                self.assertEqual(intake.fingerprint([file], pr), 'unknown')  # Content conflict.

    def test_size_limits_include_base_terms_and_combined_file(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'PLBook').mkdir()
            (root / 'translation.py').touch()
            source = root / 'PLBook/Ch01.lean'
            source.touch()
            term = 'verso/PLBook/Glossary.lean'
            ancestor = 'left\nA\nB\nC\nright\n'
            proposed = ancestor.replace('right', 'r'*39)
            def contents(url):
                data = (proposed if url.endswith('=head') else ancestor).encode()
                return {'content': base64.b64encode(data).decode(), 'size': len(data), 'encoding': 'base64'}
            (root / 'term-evidence.json').write_text(' '*66)
            glossary = root / 'PLBook/Glossary.lean'
            with patch.object(intake, 'ROOT', root), patch.object(intake, 'api', side_effect=contents), patch.object(intake, 'MAX_INPUT_BYTES', 65):
                glossary.write_text(ancestor.replace('left', 'l'*39))
                with self.assertRaisesRegex(ValueError, 'Oversize merged'):
                    intake.merged_file(term, 'modified', 'ancestor', 'head')
                glossary.write_text(proposed)
                with self.assertRaisesRegex(ValueError, 'Oversize base'):
                    intake.merged_stamps({term: 'modified'}, 'ancestor', 'head', 1, source.read_text())
