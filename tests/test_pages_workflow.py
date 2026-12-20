"""Local contracts for the Pages build and deployment jobs."""
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))


class PagesWorkflowTests(unittest.TestCase):
    def setUp(self):
        self.workflow = yaml.load((ROOT / '.github/workflows/pages.yml').read_text(),
                                  Loader=yaml.BaseLoader)

    def test_caches_only_save_after_successful_build_on_upstream_main(self):
        self.assertNotIn('pull_request', self.workflow['on'])
        book = self.workflow['jobs']['book']['steps']
        restores = [step for step in book if step.get('uses', '').startswith('actions/cache/restore@')]
        saves = [step for step in book if step.get('uses', '').startswith('actions/cache/save@')]
        self.assertEqual(len(restores), 2)
        self.assertEqual(len(saves), 2)
        setup = next(i for i, step in enumerate(book) if step.get('run') == 'python3 scripts/pages_lean.py toolchain')
        materialize = next(i for i, step in enumerate(book) if step.get('run') == 'python3 scripts/pages_lean.py materialize')
        build = next(i for i, step in enumerate(book) if step.get('run') == 'python3 verso/build_site.py')
        check = next(i for i, step in enumerate(book) if step.get('run') == 'python3 verso/check_study.py')
        self.assertLess(book.index(restores[0]), setup)
        self.assertLess(setup, book.index(restores[1]))
        self.assertLess(book.index(restores[1]), materialize)
        self.assertLess(materialize, build)
        self.assertLess(build, check)
        self.assertIn("hashFiles('verso/lean-toolchain')", restores[0]['with']['key'])
        self.assertIn("'verso/lake-manifest.json'", restores[1]['with']['key'])
        for restore, save in zip(restores, saves):
            self.assertLess(check, book.index(save))
            self.assertEqual(restore['with']['path'], save['with']['path'])
            cache = restore['id']
            self.assertEqual(save['with']['key'], '${{ steps.' + cache + '.outputs.cache-primary-key }}')
            self.assertEqual(
                save['if'], "success() && github.repository == 'Maokami/programming-languages' && "
                "github.ref == 'refs/heads/main' && "
                "(github.event_name == 'push' || github.event_name == 'workflow_dispatch') && "
                f"steps.{cache}.outputs.cache-hit != 'true'",
            )

    def test_followup_requires_the_served_revision_check(self):
        jobs = self.workflow['jobs']
        self.assertEqual(jobs['verify']['needs'], 'publish')
        self.assertEqual(jobs['chain']['needs'], 'verify')
        self.assertIn('success()', jobs['chain']['if'])
        self.assertIn("github.event.inputs.reason != 'open-notes'", jobs['chain']['if'])
        self.assertIn("github.actor == 'github-actions[bot]'", jobs['chain']['if'])
        self.assertIn('.source_commit == $sha', jobs['verify']['steps'][0]['run'])


class PagesLeanTests(unittest.TestCase):
    def setUp(self):
        import pages_lean
        self.lean = pages_lean
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.packages = self.root / '.lake/packages'
        self.revision = self.git_package('good')
        self.git_package('wrong')
        (self.packages / 'partial').mkdir()
        (self.packages / 'unlisted').mkdir()
        self.manifest = self.root / 'lake-manifest.json'
        self.manifest.write_text(json.dumps({'packages': [
            {'name': 'good', 'type': 'git', 'rev': self.revision},
            {'name': 'wrong', 'type': 'git', 'rev': '0' * 40},
            {'name': 'partial', 'type': 'git', 'rev': '1' * 40},
            {'name': 'absent', 'type': 'git', 'rev': '2' * 40},
            {'name': 'unlisted', 'type': 'path'},
        ]}))
        self.log = self.root / 'calls'
        lake = self.root / 'lake'
        lake.write_text("""#!/usr/bin/env python3
from pathlib import Path
import json, os, sys
assert sys.argv[1:] == ['env', 'true']
calls = Path('calls')
previous = calls.read_text().splitlines() if calls.exists() else []
packages = Path('.lake/packages')
with calls.open('a') as log:
    print(','.join(sorted(path.name for path in packages.iterdir())), file=log)
status, message = json.loads(os.environ['LAKE_TEST_PLAN'])[len(previous)]
print(message, file=sys.stderr)
sys.exit(status)
""")
        lake.chmod(0o755)

    def git_package(self, name):
        path = self.packages / name
        path.mkdir(parents=True, exist_ok=True)
        subprocess.run(['git', 'init', '-q', str(path)], check=True)
        (path / 'tracked').write_text(name)
        subprocess.run(['git', 'add', 'tracked'], cwd=path, check=True)
        subprocess.run(['git', '-c', 'user.email=ci@example.org', '-c', 'user.name=CI',
                        'commit', '-qm', 'fixture'], cwd=path, check=True)
        return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=path, text=True).strip()

    def materialize(self, *plan):
        original_manifest = self.manifest.read_bytes()
        env = {'PATH': f"{self.root}:{os.environ['PATH']}", 'LAKE_TEST_PLAN': json.dumps(plan)}
        with patch.dict(os.environ, env), patch.object(self.lean.time, 'sleep') as sleep:
            status = self.lean.materialize(self.root)
        self.assertEqual(self.manifest.read_bytes(), original_manifest)
        return status, self.log.read_text().splitlines(), [call.args[0] for call in sleep.call_args_list]

    def test_503_then_timeout_cleans_only_incomplete_git_packages(self):
        status, calls, delays = self.materialize(
            (128, "fatal: unable to access 'https://github.com/leanprover/verso/': The requested URL returned error: 503"),
            (128, "fatal: unable to access 'https://github.com/leanprover/verso/': SSL connection timeout"),
            (0, 'ready'),
        )
        self.assertEqual((status, calls, delays),
                         (0, ['good,partial,unlisted,wrong', 'good,unlisted', 'good,unlisted'], [15, 30]))

    def test_persistent_connection_failure_keeps_the_final_exit_code(self):
        diagnostic = "fatal: unable to access 'https://github.com/x/': Failed to connect to github.com port 443"
        status, calls, delays = self.materialize((128, diagnostic), (128, diagnostic), (7, diagnostic))
        self.assertEqual((status, len(calls), delays), (7, 3, [15, 30]))

    def test_lean_diagnostic_is_immediate_even_when_it_mentions_a_timeout(self):
        status, calls, delays = self.materialize((1, 'error: lakefile.lean:3:0: unknown identifier Timeout'))
        self.assertEqual((status, calls, delays), (1, ['good,partial,unlisted,wrong'], []))

    def test_permission_denied_is_immediate(self):
        status, calls, delays = self.materialize(
            (128, "fatal: unable to access 'https://github.com/x/': The requested URL returned error: 403"))
        self.assertEqual((status, calls, delays), (128, ['good,partial,unlisted,wrong'], []))

    def test_warm_materialization_does_not_cleanup_or_wait(self):
        status, calls, delays = self.materialize((0, 'ready'))
        self.assertEqual((status, calls, delays), (0, ['good,partial,unlisted,wrong'], []))

    def test_cleanup_detects_incomplete_checkout_even_at_the_pinned_head(self):
        (self.packages / 'good/tracked').unlink()
        subprocess.run(['git', 'init', '-q', str(self.packages / 'partial')], check=True)
        self.lean.clean_incomplete_packages(self.root)
        self.assertEqual([path.name for path in self.packages.iterdir()], ['unlisted'])

    def test_cleanup_rejects_paths_outside_the_package_directory(self):
        self.manifest.write_text('{"packages":[{"name":"../other","type":"git"}]}')
        with self.assertRaisesRegex(ValueError, 'invalid Lake package name'):
            self.lean.clean_incomplete_packages(self.root)
        self.packages.rename(self.root / 'other')
        self.packages.symlink_to(self.root / 'other', target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'unsafe Lake package directory'):
            self.lean.clean_incomplete_packages(self.root)

    def test_toolchain_bootstrap_and_warm_install(self):
        elan = self.root / '.elan/bin/elan'
        toolchain = 'leanprover/lean4:v4.35.0'
        (self.root / 'lean-toolchain').write_text(toolchain + '\n')
        with patch.dict(os.environ, {'HOME': str(self.root)}), \
                patch.object(self.lean, 'retry_download', side_effect=[22, 0, 0, 0]) as download, \
                patch.object(self.lean.subprocess, 'run') as run:
            self.assertEqual(self.lean.install_toolchain(self.root), 22)
            run.assert_not_called()
            self.assertEqual(self.lean.install_toolchain(self.root), 0)
            self.assertEqual([call.args[0][0] for call in run.call_args_list[:1]], ['tar'])
            self.assertTrue(run.call_args_list[1].args[0][0].endswith('/elan-init'))
            elan.parent.mkdir(parents=True)
            elan.touch()
            self.assertEqual(self.lean.install_toolchain(self.root), 0)
            self.assertEqual([call.args[0][0] for call in download.call_args_list],
                             ['curl', 'curl', str(elan), str(elan)])
            self.assertEqual(download.call_args.args[0], [str(elan), 'toolchain', 'install', toolchain])
