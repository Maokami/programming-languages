import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, '..');
const SCRIPT_PATH = path.join(ROOT, 'verso/static/historical-redirects.js');
const require = createRequire(import.meta.url);
const { resolveHistoricalRedirect } = require(SCRIPT_PATH) as HistoricalRedirectsApi;

function loadConfigFromPython(): HistoricalRedirectConfig {
  const py = `
import json, sys
sys.path.insert(0, ${JSON.stringify(path.join(ROOT, 'verso'))})
import passages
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
print(json.dumps(passages.historical_redirect_config(translated, target_sections)))
`;
  return JSON.parse(execFileSync('python3', ['-c', py], { encoding: 'utf-8' })) as HistoricalRedirectConfig;
}

const CONFIG = loadConfigFromPython();
const BASE = 'https://maokami.github.io/programming-languages/';

test('generated redirect manifest includes aliases for removed seminar headings', () => {
  const py = `
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
sys.path.insert(0, ${JSON.stringify(path.join(ROOT, 'verso'))})
from build_site import write_historical_redirects

with TemporaryDirectory() as directory:
    stage = Path(directory)
    for edition in ('', 'ko'):
        for chapter, seminar, passage in (
            (32, 'ch32-s7', 'ch32-s7-p-dc9ad9ae7110'),
            (34, 'ch34-s7', 'ch34-s7-p-obsolete'),
        ):
            page = stage / edition / f'chapter-{chapter}' / 'index.html'
            page.parent.mkdir(parents=True)
            page.write_text(
                f'<main><h2 id="ch{chapter}-s1">Exercises</h2>'
                f'<p id="ch{chapter}-s1-p-current" data-passage>'
                f'<span id="{seminar}" data-current-passage="ch{chapter}-s1-p-current"></span>'
                f'<span id="{passage}" data-current-passage="ch{chapter}-s1-p-current"></span>'
                f'<span id="ch{chapter}-s99"></span>Exercise</p></main>'
            )
    write_historical_redirects(stage, {})
    print((stage / 'static/historical-redirects-data.js').read_text(), end='')
`;
  const context = vm.createContext({});
  vm.runInContext(execFileSync('python3', ['-c', py], { encoding: 'utf-8' }), context);
  const config = context.PL_HISTORICAL_REDIRECTS as HistoricalRedirectConfig;

  for (const [slug, hash, destination] of [
    ['chapter-35', '#ch35-s7', 'chapter-34/#ch34-s7'],
    ['chapter-13', '#ch13-s7-p-dc9ad9ae7110', 'chapter-32/#ch32-s7-p-dc9ad9ae7110'],
  ] as const) {
    for (const edition of ['', 'ko/']) {
      assert.equal(
        resolveHistoricalRedirect(config, {
          slug,
          hash,
          isKorean: Boolean(edition),
          baseURI: BASE,
        }),
        BASE + edition + destination,
      );
    }
  }
  assert.equal(resolveHistoricalRedirect(config, { slug: 'chapter-35', hash: '#ch35-s99' }), null);
  assert.ok(!config.chapters?.['chapter-35']?.sections?.includes('ch34-s7-p-obsolete'));
});

test('old Chapter 21 anchors on reused chapter-21 redirect to chapter-13', () => {
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-21',
      hash: '#ch21-s1-p-theorem-6-2',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-21/',
      baseURI: BASE,
    }),
    BASE + 'chapter-13/#ch21-s1-p-theorem-6-2',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-21',
      hash: '#ch21-notes-p-theorem-10-2',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-21/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-13/#ch21-notes-p-theorem-10-2',
  );
});

test('old Fold anchors (Ch. 13, 31-ch Ch. 26, 32-ch Ch. 27, 33-ch Ch. 28, 34-ch Ch. 29, 36-ch Ch. 31, and v1.2 Ch. 4) redirect to chapter-32 preserving /ko/', () => {
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-13',
      hash: '#ch13-s2-p-theorem-13-1',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-13/',
      baseURI: BASE,
    }),
    BASE + 'chapter-32/#ch13-s2-p-theorem-13-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-13',
      hash: '#ch13-s2-p-theorem-13-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-13/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch13-s2-p-theorem-13-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-04',
      hash: '#ch04-s2-p-theorem-4-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-04/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch04-s2-p-theorem-4-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-26',
      hash: '#ch26-s2-p-theorem-26-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-26/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch26-s2-p-theorem-26-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-27',
      hash: '#ch27-s2-p-theorem-27-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-27/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch27-s2-p-theorem-27-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-28',
      hash: '#ch28-s2-p-theorem-28-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-28/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch28-s2-p-theorem-28-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-29',
      hash: '#ch29-s2-p-theorem-29-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-29/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch29-s2-p-theorem-29-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-31',
      hash: '#ch31-s2-p-theorem-31-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-31/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch31-s2-p-theorem-31-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-13',
      hash: '#ch13-s9-p-deadbeef1234',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-13/',
      baseURI: BASE,
    }),
    null,
  );
});

test('old Ch. 14-20 redirect to Appendix A.1-A.7 with English fallback when untranslated', () => {
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-14',
      hash: '#ch14-s3-p-corollary-14-4',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-14/',
      baseURI: BASE,
    }),
    BASE + 'appendix-a1/#ch14-s3-p-corollary-14-4',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-14',
      hash: '#ch14-s2-p-theorem-14-2',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-14/',
      baseURI: BASE,
    }),
    BASE + 'appendix-a1/#app-a1-s2-p-theorem-a-1-2',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-16',
      hash: '#ch16-s2-p-theorem-16-2',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-16/',
      baseURI: BASE,
    }),
    BASE + 'appendix-a3/#ch16-s2-p-theorem-16-2',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-20',
      hash: '#ch20-s2-p-theorem-20-2',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-20/',
      baseURI: BASE,
    }),
    BASE + 'appendix-a7/#ch20-s2-p-theorem-20-2',
  );
});

test('old Ch. 22-38 redirect to new Parts 2-3 locations, including retired stubs without hash', () => {
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-22',
      hash: '#ch22-s3-p-corollary-22-4',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-22/',
      baseURI: BASE,
    }),
    BASE + 'chapter-14/#ch22-s3-p-corollary-22-4',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-25',
      hash: '#ch25-s2-p-lemma-25-3',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-25/',
      baseURI: BASE,
    }),
    BASE + 'chapter-18/#ch25-s2-p-lemma-25-3',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-33',
      hash: '',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-33/',
      baseURI: BASE,
    }),
    null,
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-33',
      hash: '#ch33-s2-p-theorem-33-2',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-33/index.html',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-31/index.html#ch31-s2-p-theorem-31-2',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-34',
      hash: '',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-34/',
      baseURI: BASE,
    }),
    null,
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-34',
      hash: '#ch34-s3-p-theorem-34-8',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-34/',
      baseURI: BASE,
    }),
    BASE + 'chapter-33/#ch33-s3-p-theorem-33-8',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-34',
      hash: '#ch34-s1-p-proposition-34-4',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-34/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-33/#ch33-s1-p-proposition-33-4',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-35',
      hash: '#ch35-s4-p-theorem-35-8',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-35/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-34/#ch34-s4-p-theorem-34-8',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-35',
      hash: '#ch35-notes-p-theorem-35-2',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-35/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-36/#ch36-notes-p-theorem-36-2',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-36',
      hash: '#ch36-s1-p-theorem-36-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-36/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-35/#ch35-s1-p-theorem-35-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-37',
      hash: '#ch37-s1-p-theorem-37-2',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-37/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-36/#ch36-s1-p-theorem-36-2',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-38',
      hash: '#ch38-s1-p-lemma-38-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-38/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-37/#ch37-s1-p-lemma-37-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-35',
      hash: '',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-35/',
      baseURI: BASE,
    }),
    null,
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-36',
      hash: '',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-36/',
      baseURI: BASE,
    }),
    null,
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-37',
      hash: '',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-37/',
      baseURI: BASE,
    }),
    null,
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-38',
      hash: '',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-38/',
      baseURI: BASE,
    }),
    BASE + 'chapter-37/',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-38',
      hash: '#ch38-s1',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-38/',
      baseURI: BASE,
    }),
    BASE + 'chapter-37/#ch37-s1',
  );
});

test('36-chapter, 34-chapter, 33-chapter, 32-chapter, and 31-chapter edition passages redirect to 37-ch locations ahead of older 38-chapter rules', () => {
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-30',
      hash: '#ch30-s3-p-theorem-30-6-fundamental',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-30/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-31/#ch30-s3-p-theorem-30-6-fundamental',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-36',
      hash: '#ch36-s1-p-lemma-36-1',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-36/',
      baseURI: BASE,
    }),
    BASE + 'chapter-37/#ch37-s1-p-lemma-37-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-27',
      hash: '#ch27-s1-p-theorem-25-9',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-27/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-29/#ch27-s1-p-theorem-25-9',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-28',
      hash: '#ch28-s3-p-theorem-28-6',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-28/',
      baseURI: BASE,
    }),
    BASE + 'chapter-31/#ch30-s3-p-theorem-30-6-fundamental',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-29',
      hash: '#ch29-s1-p-5ef65ca0d64c',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-29/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch32-s1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-34',
      hash: '#ch34-s1-p-lemma-34-1',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-34/',
      baseURI: BASE,
    }),
    BASE + 'chapter-37/#ch37-s1-p-lemma-37-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-24',
      hash: '#ch24-s2-p-lemma-24-1',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-24/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-25/#ch24-s2-p-lemma-24-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-25',
      hash: '#ch25-s3-p-theorem-25-5',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-25/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-26/#ch25-s3-p-theorem-25-5',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-28',
      hash: '#ch28-s1-p-5ef65ca0d64c',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-28/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch32-s1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-33',
      hash: '#ch33-s1-p-lemma-33-1',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-33/',
      baseURI: BASE,
    }),
    BASE + 'chapter-37/#ch37-s1-p-lemma-37-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-21',
      hash: '#ch21-s3-p-theorem-21-3',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-21/',
      baseURI: BASE,
    }),
    BASE + 'chapter-22/#ch22-s3-p-theorem-22-3',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-27',
      hash: '#ch27-s1-p-5ef65ca0d64c',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-27/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch32-s1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-32',
      hash: '#ch32-s1-p-lemma-32-1',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-32/',
      baseURI: BASE,
    }),
    BASE + 'chapter-37/#ch37-s1-p-lemma-37-1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-16',
      hash: '#ch16-s3-p-theorem-16-3',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-16/',
      baseURI: BASE,
    }),
    BASE + 'chapter-17/#ch17-s3-p-theorem-17-3',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-16',
      hash: '#ch16-s1-p-ae3e64295468',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-16/',
      baseURI: BASE,
    }),
    BASE + 'chapter-17/#ch17-s1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-17',
      hash: '#ch17-s3-p-theorem-17-5',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-17/',
      baseURI: BASE,
    }),
    BASE + 'chapter-18/#ch18-s3-p-theorem-18-5',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-19',
      hash: '#ch19-s3-p-lemma-19-4',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-19/',
      baseURI: BASE,
    }),
    BASE + 'chapter-20/#ch20-s3-p-lemma-20-4',
  );
  // Retained 32-ch Ch. 18 aliases (e.g. permutation Lemma 18.2) emitted on chapter-18 must stay on chapter-18
  // and never fall through to the 38-chapter Appendix A.5 rule.
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-18',
      hash: '#ch18-s2-p-lemma-18-2',
      hasElement: (id: string) => id === 'ch18-s2-p-lemma-18-2',
      pathname: '/programming-languages/chapter-18/',
      baseURI: BASE,
    }),
    null,
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-18',
      hash: '#ch18-s3-p-theorem-18-4',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-18/',
      baseURI: BASE,
    }),
    BASE + 'appendix-a5/#ch18-s3-p-theorem-18-4',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-20',
      hash: '#ch20-s3-p-theorem-20-3',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-20/',
      baseURI: BASE,
    }),
    BASE + 'chapter-22/#ch22-s3-p-theorem-22-3',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-26',
      hash: '#ch26-s1-p-5ef65ca0d64c',
      hasElement: () => false,
      isKorean: true,
      pathname: '/programming-languages/ko/chapter-26/',
      baseURI: BASE,
    }),
    BASE + 'ko/chapter-32/#ch32-s1',
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-31',
      hash: '#ch31-s1-p-lemma-31-1',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-31/',
      baseURI: BASE,
    }),
    BASE + 'chapter-37/#ch37-s1-p-lemma-37-1',
  );
  // 38-chapter Appendix A anchor on chapter-16 still resolves to appendix-a3.
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-16',
      hash: '#ch16-s2-p-theorem-16-2',
      hasElement: () => false,
      pathname: '/programming-languages/chapter-16/',
      baseURI: BASE,
    }),
    BASE + 'appendix-a3/#ch16-s2-p-theorem-16-2',
  );
});

test('valid IDs on the current page are never redirected, and hashchange triggers redirects', () => {
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-21',
      hash: '#ch21-s1-p-definition-21-1',
      hasElement: (id: string) => id === 'ch21-s1-p-definition-21-1',
      pathname: '/programming-languages/chapter-21/',
      baseURI: BASE,
    }),
    null,
  );
  assert.equal(
    resolveHistoricalRedirect(CONFIG, {
      slug: 'chapter-13',
      hash: '#ch13-s2-p-theorem-13-2',
      hasElement: (id: string) => id === 'ch13-s2-p-theorem-13-2',
      pathname: '/programming-languages/chapter-13/',
      baseURI: BASE,
    }),
    null,
  );

  // Simulate browser load + hashchange on reused chapter-21.
  const source = readFileSync(SCRIPT_PATH, 'utf-8');
  const listeners: Record<string, () => void> = {};
  const replaced: string[] = [];
  const existing = new Set(['ch21', 'ch21-s1', 'ch21-s1-p-definition-21-1']);
  const loc = {
    href: BASE + 'chapter-21/#ch21-s1-p-definition-21-1',
    pathname: '/programming-languages/chapter-21/',
    protocol: 'https:',
    hash: '#ch21-s1-p-definition-21-1',
    replace(url: string) {
      replaced.push(url);
    },
  };
  const sandbox: Record<string, unknown> = {
    URL,
    PL_HISTORICAL_REDIRECTS: CONFIG,
    document: {
      documentElement: { lang: 'en' },
      baseURI: BASE,
      getElementById: (id: string) => (existing.has(id) ? { id } : null),
      querySelector: (sel: string) =>
        sel === 'main .study' ? { dataset: { slug: 'chapter-21' } } : null,
    },
    location: loc,
    window: {
      addEventListener(type: string, fn: () => void) {
        listeners[type] = fn;
      },
    },
  };
  sandbox.globalThis = sandbox;
  vm.runInNewContext(source, sandbox);
  assert.deepEqual(replaced, [], 'initial valid hash must not redirect');

  loc.hash = '#ch21-s1-p-theorem-6-2';
  loc.href = BASE + 'chapter-21/#ch21-s1-p-theorem-6-2';
  listeners.hashchange();
  assert.deepEqual(replaced, [BASE + 'chapter-13/#ch21-s1-p-theorem-6-2']);
});
