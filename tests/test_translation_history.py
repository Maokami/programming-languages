"""Offline replays of fixed base, proposal and squash revisions."""
import base64
import json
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
import translation


def git_bytes(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args])


def blob(raw):
    return {'encoding': 'base64', 'size': len(raw), 'content': base64.b64encode(raw).decode()}


def copy_tree_files(ref, dest, names):
    for name in git_bytes('ls-tree', '-r', '--name-only', ref, '--', *names).decode().splitlines():
        target = dest / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(git_bytes('show', f'{ref}:{name}'))


class TranslationHistoryTests(unittest.TestCase):
    def test_board_fingerprints_at_twelve_historical_merges(self):
        cases = json.loads((ROOT / 'tests/fixtures/merged-translation-prs.json').read_text())
        self.assertEqual([c['number'] for c in cases], [39,40,42,43,45,46,47,53,59,60,62,66])
        # Each squash was current. Five untrusted vocabulary changes require manual review.
        manual = {39, 43, 46, 47, 59}
        self.addCleanup(translation.terms.cache_clear)
        for case in cases:
            with self.subTest(pr=case['number']), TemporaryDirectory() as tmp:
                work = Path(tmp)
                files = {f['filename']: f for f in case['files']}
                names = set(files) | intake.TERM_FILES | {n.replace('/Translations/', '/') for n in files}
                merge = case['merge']
                base = git_bytes('rev-parse', merge + '^').decode().strip()
                copy_tree_files(base, work, sorted(names))
                pr = {'number': case['number'], 'title': case['title'], 'user': {'login': case['user']},
                      'base': {'ref': 'main'}, 'head': {'sha': case['head'], 'repo': {'full_name': intake.REPO}}}
                def contents(path):
                    name, ref = path.split('/contents/')[1].split('?ref=')
                    self.assertIn(name, files)
                    if ref == case['head']:
                        return blob(git_bytes('cat-file', 'blob', files[name]['sha']))
                    self.assertEqual(ref, case['ancestor'])
                    return blob(git_bytes('show', f'{ref}:{name}'))
                verso = work / 'verso'
                translation.terms.cache_clear()
                with patch.object(translation, 'ROOT', verso), patch.object(translation, 'BOOK', verso/'PLBook'), patch.object(
                        translation, 'KOREAN', verso/'PLBook/Translations'), patch.object(intake, 'ROOT', verso), patch.object(
                        intake, 'merge_ancestor', return_value=case['ancestor']), patch.object(intake, 'api', side_effect=contents), patch.object(
                        intake, 'pages', return_value=case['files']):
                    self.assertEqual(intake.fingerprint(intake.translation_files(pr), pr),
                                     'unknown' if case['number'] in manual else 'current')

    def test_byte_identical_squash_allows_the_verified_chapter(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            en = 'verso/PLBook/Ch01.lean'
            ko = 'verso/PLBook/Translations/Ch01.lean'
            copy_tree_files('8c44c251946c8a02e0dac6e52197849e626d5dfb', work, [en, ko, *intake.TERM_FILES])
            shutil.copy(ROOT / 'verso/translation.py', work/'verso')
            chapter = work / ko
            original = chapter.read_bytes()
            def revise(rows, blank):
                return b''.join(line.rstrip(b'\n') + (' 이 해석을 따른다.'.encode() if n in rows else b'')
                                + (b'\n\n' if n in blank else b'\n') for n,line in enumerate(original.splitlines(True), 1))
            def git(*args):
                return subprocess.check_output(['git', '-C', tmp, '-c', 'user.name=Fixture', '-c', 'user.email=test@example.org',
                                                '-c', 'commit.gpgSign=false', *args], text=True).strip()
            def check():
                subprocess.run([sys.executable, '-I', str(work/'verso/translation.py'), '--check', '1'], check=True)
            git('init', '-q', '-b', 'ancestor')
            git('add', '.')
            git('commit', '-qm', '1장')
            git('switch', '-qc', 'proposal')
            proposed = revise({402,404,406}, {396,406})
            chapter.write_bytes(proposed)
            check()
            git('commit', '-qam', 'Revise the three paragraphs')
            head = git('rev-parse', 'HEAD')
            git('switch', '-qc', 'base', 'ancestor')
            chapter.write_bytes(revise({402}, set()))
            git('commit', '-qam', 'Revise the shared paragraph')
            check()
            base = git('rev-parse', 'HEAD')
            git('merge', '--squash', 'proposal')
            self.assertEqual(chapter.read_bytes(), proposed)
            check()
            git('reset', '--hard', 'HEAD')
            pr = {'number': 1, 'title': '[Korean translation] 1', 'draft': False, 'user': {'login':'github-actions[bot]'},
                  'base': {'ref':'main'}, 'head': {'sha': head, 'repo': {'full_name': merger.REPO}}}
            review = {'state':'APPROVED','commit_id':head,'user':{'type':'User','login':'Maokami'}}
            status = {'context':'Textbook verification','state':'success','creator':pr['user']}
            files = [{'filename':ko, 'status':'modified', 'sha':git('rev-parse', f'{head}:{ko}')}]
            def api(path):
                if path.startswith(f'repos/{intake.REPO}/compare/'):
                    return {'merge_base_commit':{'sha':'ancestor'}}
                return {f'repos/{intake.REPO}/contents/{ko}?ref={head}': blob(proposed),
                        f'repos/{intake.REPO}/contents/{ko}?ref=ancestor': blob(original)}[path]
            run = subprocess.run
            writes = []
            def capture(cmd, *args, **kwargs):
                if cmd[:2] == ['gh', 'api']:
                    writes.append(cmd)
                    return subprocess.CompletedProcess(cmd, 0)
                return run(cmd, *args, **kwargs)
            translation.terms.cache_clear()
            self.addCleanup(translation.terms.cache_clear)
            with patch.object(intake, 'ROOT', work/'verso'), patch.object(translation, 'ROOT', work/'verso'), patch.object(
                    translation, 'BOOK', work/'verso/PLBook'), patch.object(translation, 'KOREAN', chapter.parent), patch.object(
                    intake, 'api', side_effect=api), patch.object(merger, 'pages', side_effect=[[pr],[review],files,[status]]), patch.object(
                    merger, 'api', return_value={'object': {'sha': base}}), patch.object(subprocess,'run',side_effect=capture):
                old = Path.cwd()
                os.chdir(work)
                try:
                    self.assertEqual(intake.fingerprint(files, pr), 'current')
                    self.assertTrue(merger.merge_one())
                finally:
                    os.chdir(old)
            self.assertEqual(len(writes), 1)
            self.assertIn(f'sha={head}', writes[0])

    def test_coedited_english_includes_independent_base_edit(self):
        en = 'verso/PLBook/Ch01.lean'
        ko = 'verso/PLBook/Translations/Ch01.lean'
        ancestor = 'First.\n' + 'Middle.\n' * 8 + 'Last.\n'
        proposal = ancestor.replace('Last.', 'Updated last.')
        base = ancestor.replace('First.', 'Updated first.')
        def stamps(english):
            return translation.digest(english), 'a' * 64
        header = '-- English SHA-256: %s\n-- Terminology SHA-256: %s\n' % stamps(proposal)
        changes = [{'filename': ko, 'sha': 'chapter', 'status': 'added'},
                   {'filename': en, 'sha': 'english', 'status': 'modified'}]
        responses = {(ko, 'head'): header, (en, 'head'): proposal, (en, 'ancestor'): ancestor}
        def contents(url):
            name, ref = url.split('/contents/')[1].split('?ref=')
            return blob(responses[name, ref].encode())
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / 'PLBook/Ch01.lean'
            source.parent.mkdir()
            source.write_text(base)
            with patch.object(intake, 'ROOT', root), patch.object(intake, 'chapter_paths', return_value=(source, None)), patch.object(
                    intake, 'api', side_effect=contents), patch.object(intake, 'merge_ancestor', return_value='ancestor'), patch.object(
                    intake, 'stamps', side_effect=stamps):
                self.assertEqual(intake.fingerprint(changes), 'unknown')
                self.assertEqual(intake.fingerprint(changes, {'head': {'sha': 'head'}}), 'stale')
                responses[en, 'head'] = ancestor
                self.assertEqual(intake.merged_file(en, 'modified', 'ancestor', 'head'), base.encode())
