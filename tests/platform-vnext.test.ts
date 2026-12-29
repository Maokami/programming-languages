import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';
import { ROOT, TARGETS, compileTarget, runBuild } from '../ts/build.ts';

const HERE = path.dirname(fileURLToPath(import.meta.url));
assert.equal(ROOT, path.resolve(HERE, '..'));

test('TypeScript build compiles all 13 targets deterministically and --check catches drift', () => {
  assert.equal(TARGETS.length, 13);
  runBuild(true, ROOT);

  for (const target of TARGETS) {
    const srcAbs = path.join(ROOT, target.src);
    const outAbs = path.join(ROOT, target.out);
    assert.ok(existsSync(srcAbs), `Missing TS source ${target.src}`);
    assert.ok(existsSync(outAbs), `Missing compiled output ${target.out}`);
    const expected = compileTarget(srcAbs, target.out, ROOT);
    assert.equal(readFileSync(outAbs, 'utf-8'), expected, `Drift in ${target.out}`);
  }

  // Verify --check fails if an output file drifts in a temporary fixture directory.
  const tmpPy = `
import shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(${JSON.stringify(ROOT)})
with tempfile.TemporaryDirectory() as d:
    tmp = Path(d)
    shutil.copyfile(root / 'tsconfig.json', tmp / 'tsconfig.json')
    shutil.copytree(root / 'ts', tmp / 'ts')
    shutil.copytree(root / 'tests', tmp / 'tests', ignore=shutil.ignore_patterns('fixtures', '__pycache__'))
    for target_out in ${JSON.stringify(TARGETS.map((t) => t.out))}:
        src_out = root / target_out
        dst_out = tmp / target_out
        dst_out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src_out, dst_out)
    # Tamper with one compiled output and ensure --check exits non-zero.
    (tmp / 'verso/static/lean-playground.js').write_text('// drifted\\n', encoding='utf-8')
    res = subprocess.run(['node', str(tmp / 'ts/build.ts'), '--check'], cwd=tmp, capture_output=True, text=True)
    assert res.returncode == 1, res
    assert 'verso/static/lean-playground.js' in res.stderr, res.stderr
`;
  execFileSync('python3', ['-c', tmpPy], { encoding: 'utf-8' });
});

test('README.md, reader.css, and ui-next.js surface all 10 bilingual PDFs and 6 dark Verso tokens', () => {
  const readme = readFileSync(path.join(ROOT, 'README.md'), 'utf-8');
  const pdfBase = 'https://github.com/Maokami/programming-languages/releases/download/pdf-latest/';
  for (const edition of ['en', 'ko']) {
    for (const vol of ['book', 'part1', 'part2', 'part3', 'appendix-a']) {
      const url = `${pdfBase}pl-${vol}-${edition}.pdf`;
      assert.ok(readme.includes(url), `README.md missing ${url}`);
    }
  }

  const readerCss = readFileSync(path.join(ROOT, 'verso/static/reader.css'), 'utf-8');
  for (const token of [
    '--verso-code-info-hover-bg-color: #293f64',
    '--verso-code-warning-hover-bg-color: #55421f',
    '--verso-code-error-hover-bg-color: #58343d',
    '--verso-message-error-color: #ffb8bf',
    '--verso-tooltip-border-color:',
    '--verso-tactic-state-bg-color:',
  ]) {
    assert.ok(readerCss.includes(token), `reader.css missing ${token}`);
  }
  assert.ok(readerCss.includes('.reader-pdf-menu'), 'reader.css missing .reader-pdf-menu styles');
  assert.match(readerCss, /@media print[\s\S]*?\.reader-pdf,\s*\.reader-pdf-menu/);

  const uiNext = readFileSync(path.join(ROOT, 'verso/static/ui-next.js'), 'utf-8');
  assert.ok(uiNext.includes('reader-pdf-toggle'));
  assert.ok(uiNext.includes('reader-pdf-menu'));
  assert.ok(uiNext.includes('pl-appendix-a-'));
  assert.ok(uiNext.includes('textbook-reader:theme'));
  assert.ok(uiNext.includes('pl-reader:theme'));
});

test('lean/*.html theme bootstrap honors 3-mode manual theme, fallback, forced-colors, and storage events', () => {
  const py = `
import sys
sys.path.insert(0, ${JSON.stringify(path.join(ROOT, 'verso'))})
import lean_sources, lean_sources_ui
print(lean_sources.THEME_BOOTSTRAP_SCRIPT)
assert lean_sources.THEME_BOOTSTRAP_SCRIPT == lean_sources_ui.THEME_BOOTSTRAP_SCRIPT
assert 'prefers-color-scheme: dark' not in lean_sources.SOURCE_CSS
assert 'prefers-color-scheme: dark' not in lean_sources_ui.SOURCE_CSS
assert '@media screen and (forced-colors: none)' in lean_sources.SOURCE_CSS
assert '@media screen and (forced-colors: none)' in lean_sources_ui.SOURCE_CSS
`;
  const scriptTag = execFileSync('python3', ['-c', py], { encoding: 'utf-8' }).trim();
  const code = scriptTag.replace(/^<script>/, '').replace(/<\/script>$/, '');

  function runBootstrap(initialStore: Record<string, string>, osDark: boolean, forced = false) {
    const store = new Map<string, string>(Object.entries(initialStore));
    const attrs = new Set<string>();
    let darkMatches = osDark;
    let forcedMatches = forced;
    const darkListeners: Array<() => void> = [];
    const forcedListeners: Array<() => void> = [];
    const storageListeners: Array<() => void> = [];

    const sandbox: Record<string, unknown> = {
      localStorage: {
        getItem: (k: string) => (store.has(k) ? store.get(k)! : null),
        setItem: (k: string, v: string) => store.set(k, v),
      },
      matchMedia: (q: string) => {
        if (q.includes('prefers-color-scheme')) {
          return {
            get matches() {
              return darkMatches;
            },
            addEventListener: (_: string, fn: () => void) => darkListeners.push(fn),
          };
        }
        return {
          get matches() {
            return forcedMatches;
          },
          addEventListener: (_: string, fn: () => void) => forcedListeners.push(fn),
        };
      },
      document: {
        documentElement: {
          dataset: { bookId: 'programming-languages' },
          toggleAttribute(name: string, force?: boolean) {
            if (force) attrs.add(name);
            else attrs.delete(name);
          },
        },
      },
      addEventListener: (type: string, fn: () => void) => {
        if (type === 'storage') storageListeners.push(fn);
      },
    };
    vm.runInNewContext(code, sandbox);
    return {
      isDark: () => attrs.has('data-textbook-dark'),
      setStorage(k: string, v: string) {
        store.set(k, v);
        storageListeners.forEach((fn) => fn());
      },
      setOsDark(next: boolean) {
        darkMatches = next;
        darkListeners.forEach((fn) => fn());
      },
      setForced(next: boolean) {
        forcedMatches = next;
        forcedListeners.forEach((fn) => fn());
      },
    };
  }

  // Manual dark overrides OS light mode.
  const manualDark = runBootstrap({ 'textbook-reader:theme': '"dark"' }, false);
  assert.equal(manualDark.isDark(), true);

  // Manual light overrides OS dark mode.
  const manualLight = runBootstrap({ 'textbook-reader:theme': '"light"' }, true);
  assert.equal(manualLight.isDark(), false);

  // Legacy pl-reader:theme fallback works when textbook-reader:theme is absent.
  const legacyDark = runBootstrap({ 'pl-reader:theme': '"dark"' }, false);
  assert.equal(legacyDark.isDark(), true);

  // System mode tracks live OS changes, and storage events switch modes live.
  const systemMode = runBootstrap({}, false);
  assert.equal(systemMode.isDark(), false);
  systemMode.setOsDark(true);
  assert.equal(systemMode.isDark(), true);
  systemMode.setStorage('textbook-reader:theme', '"light"');
  assert.equal(systemMode.isDark(), false);
  systemMode.setStorage('textbook-reader:theme', '"dark"');
  assert.equal(systemMode.isDark(), true);
  systemMode.setForced(true);
  assert.equal(systemMode.isDark(), false);
});

test('workbook.html theme bootstrap migrates pl-reader:theme to textbook-reader:theme', () => {
  const html = readFileSync(path.join(ROOT, 'verso/static/workbook.html'), 'utf-8');
  const match = html.match(/<script>([\s\S]*?)<\/script>/);
  assert.ok(match, 'workbook.html missing inline theme script');
  const store = new Map<string, string>([['pl-reader:theme', '"dark"']]);
  const attrs = new Set<string>();
  const style = { colorScheme: '' };
  vm.runInNewContext(match[1], {
    localStorage: {
      getItem: (k: string) => (store.has(k) ? store.get(k)! : null),
      setItem: (k: string, v: string) => store.set(k, v),
    },
    matchMedia: () => ({ matches: false, addEventListener: () => {} }),
    document: {
      documentElement: {
        dataset: {},
        style,
        toggleAttribute(name: string, force?: boolean) {
          if (force) attrs.add(name);
          else attrs.delete(name);
        },
      },
    },
    addEventListener: () => {},
  });
  assert.equal(attrs.has('data-textbook-dark'), true);
  assert.equal(style.colorScheme, 'dark');
  assert.equal(store.get('textbook-reader:theme'), '"dark"');
});
