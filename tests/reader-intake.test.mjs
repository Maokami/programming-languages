import assert from 'node:assert/strict';
import { DatabaseSync } from 'node:sqlite';
import { test } from 'node:test';
import worker, { ReaderIntake } from '../reader-intake/worker.mjs';

const origin = 'https://maokami.github.io';
const repository = 'Maokami/programming-languages';
const revision = 'a'.repeat(40);
const app = 'pl-reader-intake[bot]';
const verified = {success: true, hostname: 'maokami.github.io', action: 'reader-feedback'};
const submission = overrides => ({
  id: crypto.randomUUID(), mode: 'correction', edition: 'ko', session: '01',
  anchor: 'ch01-s4-p-example-1-2-equation-1', revision, title: '표기 정정', text: '설명을 고쳐 주세요.',
  quote: '원문의 식', consent: true, token: 'test-token', ...overrides,
});

// Repository and published path of each book that shares the Worker.
const books = {
  'programming-languages': {repository, site: 'programming-languages'},
  'lean4-compiler-verification': {repository: 'Maokami/lean4-compiler-verification',
    site: 'lean4-compiler-verification'},
  'lean4-dependent-types': {repository: 'Maokami/lean4-dependent-types', site: 'lean4-dependent-types'},
};

function setup({create, verify, rate = true, manifest, signingKey, mint = 201, runtime,
  book = 'programming-languages'} = {}) {
  const target = books[book];
  const database = new DatabaseSync(':memory:');
  const sql = {exec(query, ...bindings) {
    const statement = database.prepare(query);
    const rows = statement.columns().length ? statement.all(...bindings) : (statement.run(...bindings), []);
    return {toArray: () => rows};
  }};
  const storage = {sql, sync: async () => {}};
  const issues = [], calls = [];
  const env = {
    TURNSTILE_SECRET: 'test-secret', GITHUB_APP_CLIENT_ID: 'test-client',
    GITHUB_INSTALLATION_ID: '1', GITHUB_APP_SLUG: 'pl-reader-intake',
    GITHUB_APP_PRIVATE_KEY: signingKey?.pem ?? '', INTAKE_RATE: {limit: async () => ({success: rate})},
  };
  async function fakeFetch(input, options) {
    const url = new URL(input);
    calls.push(url.pathname);
    assert.equal(options.redirect, 'manual');
    if (url.hostname === 'challenges.cloudflare.com') {
      assert.equal(JSON.parse(options.body).secret, 'test-secret');
      return typeof verify === 'function' ? verify(JSON.parse(options.body).response) : Response.json(verify ?? verified);
    }
    if (url.origin === origin) {
      assert.match(url.pathname, new RegExp('^/' + target.site + '/(ko/)?chapter-\\d{2}/reader-location\\.json$'));
      if (manifest) return manifest(url);
      return Response.json({revision, anchors: ['ch01-s4-p-example-1-2-equation-1', 'ch01']});
    }
    if (url.pathname === '/app/installations/1/access_tokens') {
      const [head, body, signature] = options.headers.Authorization.replace('Bearer ', '').split('.');
      assert.equal(JSON.parse(Buffer.from(head, 'base64url')).alg, 'RS256');
      assert.equal(JSON.parse(Buffer.from(body, 'base64url')).iss, 'test-client');
      assert.ok(await crypto.subtle.verify('RSASSA-PKCS1-v1_5', signingKey.publicKey,
        Buffer.from(signature, 'base64url'), Buffer.from(head + '.' + body)));
      assert.deepEqual(JSON.parse(options.body),
        {repositories: [target.repository.split('/')[1]], permissions: {issues: 'write'}});
      return Response.json({token: 'test-installation'}, {status: mint});
    }
    assert.equal(options.headers.Authorization, 'Bearer test-installation');
    assert.equal(url.pathname, '/repos/' + target.repository + '/issues');
    if (options.method !== 'POST') return Response.json(issues);
    const payload = JSON.parse(options.body);
    const issue = {
      ...payload, user: {login: app, type: 'Bot'},
      labels: payload.labels.map(name => ({name})), number: issues.length + 1,
    };
    issue.html_url = 'https://github.com/' + target.repository + '/issues/' + issue.number;
    return create ? create(issue, issues) : (issues.push(issue), Response.json(issue, {status: 201}));
  }
  if (runtime) {
    runtime.mock.method(globalThis, 'fetch', function (...args) {
      assert.equal(this, globalThis);
      return fakeFetch(...args);
    });
  }
  const object = new ReaderIntake({storage}, env, runtime ? undefined : fakeFetch,
    signingKey ? undefined : async () => 'test-installation');
  env.INTAKE = {getByName: () => ({fetch: request => object.fetch(request)})};
  function post(payload, headers = {Origin: origin}) {
    return worker.fetch(new Request('https://feedback.invalid/submit', {
      method: 'POST',
      headers: {'Content-Type': 'application/json', 'CF-Connecting-IP': '192.0.2.1', ...headers},
      body: JSON.stringify(payload),
    }), env, undefined, fakeFetch);
  }
  return {post, issues, calls, object, env, fakeFetch,
    changes: () => database.prepare('SELECT total_changes() AS count').get().count};
}

test('a recheck cannot declare an original request still waiting at Siteverify unsent', async () => {
  const started = Promise.withResolvers();
  const finish = Promise.withResolvers();
  let manifestReads = 0;
  const {post, issues} = setup({
    async verify(token) {
      if (token === 'original') {
        started.resolve();
        await finish.promise;
      }
      return Response.json(verified);
    },
    manifest() {
      if (++manifestReads === 1) return new Response('', {status: 503});
      return Response.json({revision, anchors: ['ch01-s4-p-example-1-2-equation-1']});
    },
  });
  const payload = submission({token: 'original'});
  const original = post(payload);
  await started.promise;
  const retry = await post({...payload, token: 'retry', retry: true});
  finish.resolve();
  assert.deepEqual(await retry.json(), {status: 'unknown'});
  assert.equal((await original).status, 200);
  assert.equal((await post({...payload, token: 'again', retry: true})).status, 200);
  assert.equal(issues.length, 1);
});

test('malformed Siteverify responses block this request before intake', async () => {
  const {post, calls, changes} = setup({verify: () => new Response('not JSON')});
  const payload = submission();
  for (const retry of [false, true]) {
    const response = await post({...payload, retry});
    assert.equal(response.status, 503);
    assert.deepEqual(await response.json(), {status: 'blocked'});
  }
  assert.deepEqual(calls, Array(2).fill('/turnstile/v0/siteverify'));
  assert.equal(changes(), 0);
});

test('the current anchor with an older revision is rejected without a GitHub call', async () => {
  const {post, issues, calls} = setup();
  const response = await post(submission({revision: 'b'.repeat(40)}));
  assert.equal(response.status, 422);
  assert.deepEqual(await response.json(), {status: 'not_sent', reason: 'location'});
  assert.equal(issues.length, 0);
  assert.equal(calls.length, 2);
});

test('a lost location rejection remains definitive for that ID after the manifest changes', async () => {
  const anchor = submission().anchor;
  const previous = 'b'.repeat(40);
  let published = revision;
  const {post, issues, calls} = setup({manifest: () => Response.json({revision: published, anchors: [anchor]})});
  const payload = submission({revision: previous});
  assert.equal((await post(payload)).status, 422);
  assert.equal(issues.length, 0);
  published = previous;
  const recheck = await post({...payload, retry: true});
  assert.equal(recheck.status, 422);
  assert.deepEqual(await recheck.json(), {status: 'not_sent', reason: 'location'});
  assert.equal(calls.filter(path => path.endsWith('reader-location.json')).length, 1);
  assert.equal((await post({...payload, revision})).status, 409);
  published = revision;
  assert.equal((await post(submission())).status, 200);
  assert.equal(issues.length, 1);
});

test('a location rejection during recheck prevents a late verified original from writing', async () => {
  const waiting = Promise.withResolvers();
  const release = Promise.withResolvers();
  const anchor = submission().anchor;
  const previous = 'b'.repeat(40);
  let published = revision;
  const {post, issues} = setup({
    async verify(token) {
      if (token === 'original') {
        waiting.resolve();
        await release.promise;
      }
      return Response.json(verified);
    },
    manifest: () => Response.json({revision: published, anchors: [anchor]}),
  });
  const payload = submission({revision: previous, token: 'original'});
  const original = post(payload);
  await waiting.promise;
  const recheck = await post({...payload, token: 'recheck', retry: true});
  published = previous;
  release.resolve();
  const late = await original;
  assert.equal(recheck.status, 422);
  assert.equal(late.status, 422);
  assert.equal(issues.length, 0);
  published = revision;
  assert.equal((await post(submission())).status, 200);
  assert.equal(issues.length, 1);
});

test('a pending write and its receipt take precedence over a newer manifest', async () => {
  const writing = Promise.withResolvers();
  const release = Promise.withResolvers();
  const anchor = submission().anchor;
  let published = revision;
  const {post, issues, calls} = setup({
    manifest: () => Response.json({revision: published, anchors: [anchor]}),
    async create(issue, items) {
      writing.resolve();
      await release.promise;
      items.push(issue);
      return Response.json(issue, {status: 201});
    },
  });
  const payload = submission();
  const original = post(payload);
  await writing.promise;
  published = 'b'.repeat(40);
  const pending = await post({...payload, retry: true});
  release.resolve();
  const receipt = await (await original).json();
  assert.deepEqual(await pending.json(), {status: 'unknown'});
  assert.equal(receipt.number, 1);
  assert.deepEqual(await (await post({...payload, retry: true})).json(), receipt);
  assert.equal(calls.filter(path => path.endsWith('reader-location.json')).length, 1);
  assert.equal(issues.length, 1);
});

test('concurrent calls and retries produce one recorded GitHub issue', async () => {
  const {post, issues} = setup();
  const payload = submission();
  await Promise.all(Array.from({length: 5}, () => post(payload)));
  const result = await post(payload);
  assert.equal(result.status, 200);
  assert.deepEqual(await result.json(), {status: 'received', number: 1, url: issues[0].html_url});
  assert.equal(issues.length, 1);
  assert.equal(issues[0].title, '[Session 01] 표기 정정');
  assert.deepEqual(issues[0].labels, [{name: 'textbook feedback'}]);
  assert.ok(issues[0].body.startsWith('설명을 고쳐 주세요.\n\n> 원문의 식\n\n'
    + origin + '/programming-languages/ko/chapter-01/#ch01-s4-p-example-1-2-equation-1'
    + '\n\nSession: 01\n\nEdition: ko\n\nRevision: ' + revision));
});

test('a lost GitHub response can be recovered, without issuing a second POST', async () => {
  const {post, issues} = setup({create(issue, items) {
    items.push(issue);
    throw new Error('response lost');
  }});
  const payload = submission();
  const uncertain = await post(payload);
  assert.equal(uncertain.status, 503);
  assert.deepEqual(await uncertain.json(), {status: 'unknown'});
  assert.equal((await (await post(payload)).json()).number, 1);
  assert.equal(issues.length, 1);
});

test('absence in the issue list leaves an uncertain request locked', async () => {
  let attempts = 0;
  const {post} = setup({create() {
    attempts++;
    return new Response('', {status: 503});
  }});
  const payload = submission();
  for (let i = 0; i < 5; i++) assert.deepEqual(await (await post(payload)).json(), {status: 'unknown'});
  assert.equal(attempts, 1);
});

test('upstream explicit denials and limits do not report success', async () => {
  for (const status of [401, 403, 429]) {
    const {post, issues} = setup({create: () => new Response('', {status})});
    assert.equal((await (await post(submission())).json()).status, 'not_sent');
    assert.equal(issues.length, 0);
  }
});

test('a forged origin, invalid challenge, malformed request or anchor makes no issue', async () => {
  const {post, issues, calls} = setup();
  assert.equal((await post(submission(), {Origin: 'https://example.invalid'})).status, 403);
  assert.equal((await post(submission({consent: false}))).status, 400);
  assert.equal((await post(submission({title: 'a'.repeat(121)}))).status, 400);
  assert.equal((await post(submission({text: '   '}))).status, 400);
  assert.equal(calls.length, 0);
  assert.equal((await (await post(submission({anchor: 'missing'}))).json()).status, 'not_sent');
  assert.equal(issues.length, 0);
  for (const verify of [{success: false}, {success: true, hostname: 'example.invalid', action: 'reader-feedback'},
    {success: true, hostname: 'maokami.github.io', action: 'other'}]) {
    const rejected = setup({verify});
    assert.equal((await rejected.post(submission())).status, 403);
    assert.equal(rejected.issues.length, 0);
  }
  assert.equal((await setup({rate: false}).post(submission())).status, 429);
});

test('a different draft with the same ID cannot use its receipt or create a second issue', async () => {
  const {post, issues} = setup();
  const payload = submission();
  await post(payload);
  assert.equal((await post({...payload, text: 'Other content'})).status, 409);
  assert.equal(issues.length, 1);
});

test('recovery ignores copied markers on human issues and unlabeled bot issues', async () => {
  const {post, issues} = setup({create(issue, items) {
    items.push({...issue, user: {login: 'reader', type: 'User'}});
    items.push({...issue, labels: []});
    return new Response('', {status: 503});
  }});
  const payload = submission();
  assert.equal((await post(payload)).status, 503);
  assert.equal((await post(payload)).status, 503);
  assert.equal(issues.length, 2);
});

test('the minute and daily quotas cap GitHub attempts and reset at the bucket boundary', async t => {
  let now = Date.UTC(2026, 11, 5);
  t.mock.method(Date, 'now', () => now);
  const {post, issues, changes} = setup();
  for (let minute = 0; minute < 8; minute++) {
    for (let n = 0; n < 5; n++) assert.equal((await post(submission())).status, 200);
    const before = changes();
    assert.equal((await post(submission())).status, 429);
    assert.equal(changes(), before, 'minute limit must not write a reservation or quota');
    now += 60_000;
  }
  const before = changes();
  assert.equal((await post(submission())).status, 429);
  assert.equal(changes(), before, 'daily limit must not write a reservation or quota');
  assert.equal(issues.length, 40);
  now += 24 * 60 * 60_000;
  assert.equal((await post(submission())).status, 200);
});

test('particular edition and session determine every canonical passage URL', async () => {
  for (const edition of ['en', 'ko']) {
    const {post, issues, object} = setup({manifest: url => {
      const session = url.pathname.match(/chapter-(\d{2})/)[1];
      return Response.json({revision, anchors: ['ch' + session]});
    }});
    object.takeSubmissionQuota = () => true;
    for (let i = 1; i <= 38; i++) {
      const session = String(i).padStart(2, '0');
      const anchor = 'ch' + session;
      const mode = i % 2 ? 'question' : 'correction';
      const response = await post(submission({edition, session, anchor, mode}));
      assert.equal(response.status, 200);
      const issue = issues.at(-1);
      const expected = origin + '/programming-languages/' + (edition === 'ko' ? 'ko/' : '')
        + 'chapter-' + session + '/#' + anchor;
      assert.ok(issue.body.includes('\n\n' + expected + '\n\nSession: ' + session + '\n\nEdition: ' + edition
        + '\n\nRevision: ' + revision + '\n\nKind: ' + mode + '\n\n'));
    }
  }
});

test('a dedicated GitHub App signs and requests an installation token scoped to Issues', async () => {
  const {privateKey, publicKey} = await crypto.subtle.generateKey({
    name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256', modulusLength: 2048, publicExponent: Uint8Array.of(1, 0, 1),
  }, true, ['sign', 'verify']);
  const key = Buffer.from(await crypto.subtle.exportKey('pkcs8', privateKey)).toString('base64');
  const signingKey = {publicKey, pem: '-----BEGIN PRIVATE KEY-----\n' + key + '\n-----END PRIVATE KEY-----'};
  const good = setup({signingKey});
  assert.equal((await good.post(submission())).status, 200);
  const denied = setup({signingKey, mint: 403});
  assert.equal((await denied.post(submission())).status, 503);
  assert.equal(denied.issues.length, 0);
});

test('the Worker routes preflights and rejects bad methods and oversized bodies before verifying', async () => {
  const {env, fakeFetch, calls} = setup();
  const url = 'https://feedback.invalid/submit';
  const headers = {Origin: origin, 'Content-Type': 'application/json', 'CF-Connecting-IP': '192.0.2.1'};
  const route = (path, options) => worker.fetch(new Request(path, {headers, ...options}), env, undefined, fakeFetch);
  const preflight = await route(url, {method: 'OPTIONS'});
  assert.equal(preflight.status, 204);
  assert.equal(preflight.headers.get('Access-Control-Allow-Origin'), origin);
  assert.equal((await route(url, {method: 'GET'})).status, 405);
  assert.equal((await route(url + '/other', {method: 'OPTIONS'})).status, 404);
  for (const body of ['{', 'x'.repeat(32 * 1024 + 1)]) {
    assert.equal((await route(url, {method: 'POST', body})).status, 400);
  }
  assert.equal(calls.length, 0);
});

test('the Durable Object calls the runtime fetch with its global receiver', async t => {
  const {post, issues} = setup({runtime: t});
  assert.equal((await post(submission())).status, 200);
  assert.equal(issues.length, 1);
});

const lean4 = overrides => {
  const {session: _session, ...rest} = submission({anchor: 'ch03-s2', ...overrides});
  return {book: 'lean4-compiler-verification', chapter: '03', ...rest, ...overrides};
};
const lean4Manifest = () => Response.json({revision, anchors: ['ch03-s2', 'sol-C03-WRAP']});

test('another book files into its own repository with its own Issue layout', async () => {
  const {post, issues, calls} = setup({book: 'lean4-compiler-verification', manifest: lean4Manifest});
  const response = await post(lean4({edition: 'en'}));
  assert.equal(response.status, 200);
  // The source repository is private, so the reader gets the receipt number only.
  assert.deepEqual(await response.json(), {status: 'received', number: 1});
  assert.ok(calls.includes('/lean4-compiler-verification/chapter-03/reader-location.json'));
  const [issue] = issues;
  assert.equal(issue.title, '[Chapter 03] 표기 정정');
  assert.deepEqual(issue.labels.map(label => label.name), ['textbook feedback']);
  assert.ok(issue.body.startsWith('## 본문 위치\n\n' + origin
    + '/lean4-compiler-verification/chapter-03/#ch03-s2\n\n> 원문의 식\n\n## 수정 제안과 근거'));
  assert.ok(issue.body.includes('\n\nChapter: 03\n\nEdition: en\n\nPassage: ch03-s2\n\nBook-Source-Commit: '
    + revision + '\n\nKind: correction\n\n<!-- reader-intake: '));
});

test('each book accepts only its own chapters and anchors, and unknown books are refused', async () => {
  const {post, issues, calls} = setup({book: 'lean4-compiler-verification', manifest: lean4Manifest});
  for (const bad of [{chapter: undefined, session: '03'},
    {anchor: 'ch03 s2'}, {anchor: '<b>'}, {book: 'unknown'}, {book: '__proto__'}, {book: 3}]) {
    assert.equal((await post(lean4(bad))).status, 400, JSON.stringify(bad));
  }
  assert.equal(calls.length, 0);
  // A PL session number names no chapter of this book.
  assert.equal((await post(lean4({chapter: '38'}))).status, 400);
  assert.equal(issues.length, 0);
});

test('the deep book accepts the 43 published chapter IDs and rejects other IDs', async () => {
  const {post, issues, calls} = setup({book: 'pl-deep-book', verify: {success: false}});
  const groups = [['w0', 8], ['m2-', 4], ['m3-', 6], ['m4-', 5], ['m5-', 6],
    ['m6-', 3], ['m7-', 3], ['m8-', 2], ['tb-', 6]];
  const {session: _session, ...payload} = submission({anchor: 'w01'});
  for (const [prefix, last] of groups) {
    for (let number = 0; number <= last + 1; number++) {
      const chapter = prefix + number;
      const before = calls.length;
      const response = await post({...payload, book: 'pl-deep-book', chapter});
      const allowed = number >= 1 && number <= last;
      assert.equal(response.status, allowed ? 403 : 400, chapter);
      assert.deepEqual(calls.slice(before), allowed ? ['/turnstile/v0/siteverify'] : [], chapter);
    }
  }
  for (const chapter of ['01', 'W01', 'm1-1', 'guide', 'tb-6\n']) {
    assert.equal((await post({...payload, book: 'pl-deep-book', chapter})).status, 400, chapter);
  }
  assert.equal(issues.length, 0);
});

test('the compiler verification book accepts exactly the two-digit chapters 00 to 10', async () => {
  const {post, issues, calls} = setup({
    book: 'lean4-compiler-verification', verify: {success: false},
  });
  for (let number = 0; number <= 99; number++) {
    const chapter = String(number).padStart(2, '0');
    const allowed = number <= 10;
    const before = calls.length;
    const response = await post(lean4({chapter, edition: 'en'}));
    assert.equal(response.status, allowed ? 403 : 400, chapter);
    assert.deepEqual(calls.slice(before), allowed ? ['/turnstile/v0/siteverify'] : [], chapter);
  }
  const before = calls.length;
  for (const chapter of ['0', '1', '9', '000', '010', '1A', 'A0', ' 00', '09 ', '09\n', '10\n',
    0, 9, 10, undefined]) {
    assert.equal((await post(lean4({chapter, edition: 'en'}))).status, 400, JSON.stringify(chapter));
  }
  assert.equal(calls.length, before);
  assert.equal(issues.length, 0);
});

test('the compiler verification book formats chapters 00, 09, and 10 for both editions', async () => {
  for (const chapter of ['00', '09', '10']) {
    for (const edition of ['en', 'ko']) {
      for (const mode of ['correction', 'question']) {
        const anchor = 'ch' + chapter + '-s1';
        const path = '/lean4-compiler-verification' + (edition === 'ko' ? '/ko' : '') + '/chapter-' + chapter + '/';
        const {post, issues, calls} = setup({
          book: 'lean4-compiler-verification',
          manifest: url => url.pathname === path + 'reader-location.json'
            ? Response.json({revision, anchors: [anchor]})
            : new Response(null, {status: 404}),
        });
        const response = await post(lean4({chapter, edition, mode, anchor}));
        assert.equal(response.status, 200, edition + ' ' + chapter + ' ' + mode);
        assert.deepEqual(await response.json(), {status: 'received', number: 1});
        assert.deepEqual(calls, [
          '/turnstile/v0/siteverify',
          path + 'reader-location.json',
          '/repos/Maokami/lean4-compiler-verification/issues',
        ]);
        const [issue] = issues;
        const heading = mode === 'question' ? '## 질문' : '## 수정 제안과 근거';
        assert.equal(issue.title, '[Chapter ' + chapter + '] 표기 정정');
        assert.ok(issue.body.startsWith('## 본문 위치\n\n' + origin + path + '#' + anchor
          + '\n\n> 원문의 식\n\n' + heading));
        assert.ok(issue.body.includes('\n\nChapter: ' + chapter + '\n\nEdition: ' + edition
          + '\n\nPassage: ' + anchor + '\n\nBook-Source-Commit: ' + revision
          + '\n\nKind: ' + mode + '\n\n<!-- reader-intake: '));
        assert.ok(!issue.body.includes('\n\nSession: '));
      }
    }
  }
});

test('books keep separate receipts, so the same ID in another book is a new request', async () => {
  const {post, issues, env} = setup({book: 'lean4-compiler-verification', manifest: lean4Manifest});
  const names = [];
  const getByName = env.INTAKE.getByName;
  env.INTAKE.getByName = name => (names.push(name), getByName(name));
  assert.equal((await post(lean4())).status, 200);
  assert.deepEqual(names, ['lean4-compiler-verification']);
  assert.equal(issues.length, 1);
});

test('the shared App token for another book is scoped to that repository', async () => {
  const {privateKey, publicKey} = await crypto.subtle.generateKey({
    name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256', modulusLength: 2048, publicExponent: Uint8Array.of(1, 0, 1),
  }, true, ['sign', 'verify']);
  const key = Buffer.from(await crypto.subtle.exportKey('pkcs8', privateKey)).toString('base64');
  const signingKey = {publicKey, pem: '-----BEGIN PRIVATE KEY-----\n' + key + '\n-----END PRIVATE KEY-----'};
  const good = setup({signingKey, book: 'lean4-compiler-verification', manifest: lean4Manifest});
  assert.equal((await good.post(lean4())).status, 200);
  assert.equal(good.issues.length, 1);
});

test('PL requests without a book name keep their Durable Object and response', async () => {
  const {post, env} = setup();
  const names = [];
  const getByName = env.INTAKE.getByName;
  env.INTAKE.getByName = name => (names.push(name), getByName(name));
  const response = await post(submission());
  assert.deepEqual(await response.json(),
    {status: 'received', number: 1, url: 'https://github.com/' + repository + '/issues/1'});
  assert.deepEqual(names, ['textbook']);
});

const dependentTypes = (chapter, edition, overrides) => {
  const {session: _session, ...rest} = submission({
    anchor: 'ch' + chapter + '-v2-s1-p-example', edition, ...overrides,
  });
  return {book: 'lean4-dependent-types', chapter, ...rest};
};

test('the dependent types book accepts exactly the two-digit chapters 01 to 11', async () => {
  const {post, issues, calls} = setup({
    book: 'lean4-dependent-types', verify: {success: false},
  });
  for (let number = 0; number <= 99; number++) {
    const chapter = String(number).padStart(2, '0');
    const allowed = number >= 1 && number <= 11;
    const before = calls.length;
    const response = await post(dependentTypes(chapter, 'en'));
    assert.equal(response.status, allowed ? 403 : 400, chapter);
    assert.deepEqual(calls.slice(before), allowed ? ['/turnstile/v0/siteverify'] : [], chapter);
  }
  const before = calls.length;
  for (const chapter of ['1', '010', ' 10', '11 ', '11\n', 10, undefined]) {
    assert.equal((await post(dependentTypes(chapter, 'en'))).status, 400, JSON.stringify(chapter));
  }
  assert.equal(calls.length, before);
  assert.equal(issues.length, 0);
});

for (const lastPublished of [9, 10, 11]) {
  test('dependent types publication through chapter ' + lastPublished + ' gates both editions', async () => {
    const published = new Map();
    const book = 'lean4-dependent-types';
    for (const edition of ['en', 'ko']) {
      for (const chapter of ['09', '10', '11']) {
        if (Number(chapter) > lastPublished) continue;
        const path = '/' + book + (edition === 'ko' ? '/ko' : '') + '/chapter-' + chapter + '/';
        published.set(path + 'reader-location.json', {
          revision, anchors: ['ch' + chapter + '-v2-s1-p-example'],
        });
      }
    }
    for (const edition of ['en', 'ko']) {
      for (const chapter of ['09', '10', '11']) {
        const {post, issues, calls} = setup({
          book, manifest: url => {
            const location = published.get(url.pathname);
            return location ? Response.json(location) : new Response(null, {status: 404});
          },
        });
        const path = '/' + book + (edition === 'ko' ? '/ko' : '') + '/chapter-' + chapter + '/';
        const manifestCall = ['/turnstile/v0/siteverify', path + 'reader-location.json'];
        const payload = dependentTypes(chapter, edition);
        const invalid = Number(chapter) > lastPublished ? [payload] : [
          dependentTypes(chapter, edition, {anchor: 'missing-paragraph'}),
          dependentTypes(chapter, edition, {revision: 'b'.repeat(40)}),
          dependentTypes(chapter, edition, {
            anchor: chapter === '09' ? 'ch10-v2-s1-p-example' : 'ch09-v2-s1-p-example',
          }),
        ];
        for (const request of invalid) {
          const before = calls.length;
          const issueCount = issues.length;
          const response = await post(request);
          assert.equal(response.status, 422, edition + ' ' + chapter);
          assert.deepEqual(await response.json(), {status: 'not_sent', reason: 'location'});
          assert.deepEqual(calls.slice(before), manifestCall);
          assert.equal(issues.length, issueCount);
        }
        if (Number(chapter) > lastPublished) continue;

        const before = calls.length;
        const response = await post(payload);
        assert.equal(issues.length, 1);
        const [issue] = issues;
        const issueURL = 'https://github.com/Maokami/lean4-dependent-types/issues/1';
        assert.equal(response.status, 200);
        assert.deepEqual(await response.json(), {status: 'received', number: 1, url: issueURL});
        assert.deepEqual(calls.slice(before), [...manifestCall, '/repos/Maokami/lean4-dependent-types/issues']);
        assert.equal(issue.html_url, issueURL);
        assert.equal(issue.title, '[Chapter ' + chapter + '] 표기 정정');
        assert.ok(issue.body.includes('\n\n' + origin + path + '#' + payload.anchor + '\n\nSession: ' + chapter
          + '\n\nEdition: ' + edition + '\n\nRevision: ' + revision + '\n\nKind: correction\n\n<!-- reader-intake: '));
      }
    }
  });
}

test('optional credit name is sanitized into a Credit line and omitted when blank', async () => {
  const {post, issues, object} = setup();
  object.takeSubmissionQuota = () => true;
  assert.equal((await post(submission({credit: '  홍길동 (KAIST)  '}))).status, 200);
  assert.match(issues.at(-1).body, /\n\nKind: correction\n\nCredit: 홍길동 \(KAIST\)\n\n<!-- reader-intake: [\w-]{43} -->$/);
  // Exact 40-code-point boundary succeeds (including multi-byte Hangul / emoji).
  const maxName = '가'.repeat(40);
  assert.equal((await post(submission({credit: maxName}))).status, 200);
  assert.ok(issues.at(-1).body.includes('\n\nCredit: ' + maxName + '\n\n<!-- reader-intake: '));
  // Blank, null, or omitted credit produces no Credit line.
  for (const credit of [undefined, null, '', '   ']) {
    const payload = submission();
    if (credit !== undefined) payload.credit = credit;
    assert.equal((await post(payload)).status, 200);
    assert.doesNotMatch(issues.at(-1).body, /\n\nCredit:/);
  }
  // Control chars, bidi overrides, and Markdown/HTML syntax are neutralized.
  assert.equal((await post(submission({credit: '<b>**Alice**\u202e\n[Kim]`x`</b>'}))).status, 200);
  assert.ok(issues.at(-1).body.includes('\n\nCredit: bAlice Kimx/b\n\n<!-- reader-intake: '));
  // Only-punctuation credit neutralizes to empty and omits the Credit line.
  assert.equal((await post(submission({credit: '***<>***'}))).status, 200);
  assert.doesNotMatch(issues.at(-1).body, /\n\nCredit:/);
});

test('overlong, non-string, link, mention, or autolink credit values are rejected with 400', async () => {
  const {post, issues, calls} = setup();
  const invalid = [
    '가'.repeat(41),
    'a'.repeat(41),
    123,
    ['Alice'],
    {name: 'Alice'},
    '@Maokami',
    'hi @reader',
    'user@example.com',
    'https://example.com',
    'http://evil.org/x',
    'www.example.com',
    'visit evil.io now',
    'foo.kr',
    'javascript:alert(1)',
    'mailto:a',
    'data:text/html,hi',
    'see #12',
    '#42',
    'evil\u200b.com',
    'http\u200b://evil.org',
    'evil**.io',
  ];
  for (const credit of invalid) {
    assert.equal((await post(submission({credit}))).status, 400, JSON.stringify(credit));
  }
  assert.equal(calls.length, 0);
  assert.equal(issues.length, 0);
});

test('credit works across shared books without breaking requests that omit credit', async () => {
  const cvManifest = () => Response.json({revision, anchors: ['ch00-s1', 'ch03-s2', 'ch09-s1', 'ch10-s1']});
  const cv = setup({book: 'lean4-compiler-verification', manifest: cvManifest});
  assert.equal((await cv.post(lean4({chapter: '00', anchor: 'ch00-s1', edition: 'en', credit: 'Minji Kim'}))).status, 200);
  assert.match(cv.issues[0].body, /\n\nChapter: 00\n\nEdition: en\n\nPassage: ch00-s1\n\nBook-Source-Commit: [a-f0-9]{40}\n\nKind: correction\n\nCredit: Minji Kim\n\n<!-- reader-intake: [\w-]{43} -->$/);
  // Request without credit keeps the exact existing layout without a Credit line (including chapter 09).
  assert.equal((await cv.post(lean4({chapter: '09', anchor: 'ch09-s1', edition: 'en'}))).status, 200);
  assert.doesNotMatch(cv.issues[1].body, /\n\nCredit:/);
  const cv10 = await cv.post(lean4({chapter: '10', anchor: 'ch10-s1', credit: '  홍길동  '}));
  assert.equal(cv10.status, 200);
  assert.deepEqual(await cv10.json(), {status: 'received', number: 3});
  assert.match(cv.issues[2].body, /\n\nKind: correction\n\nCredit: 홍길동\n\n<!-- reader-intake: [\w-]{43} -->$/);
  // Dependent types chapter 11 also supports optional credit cleanly.
  const dt = setup({book: 'lean4-dependent-types', manifest: () => Response.json({revision, anchors: ['ch11-v2-s1-p-example']})});
  assert.equal((await dt.post(dependentTypes('11', 'ko', {credit: '홍길동'}))).status, 200);
  assert.match(dt.issues[0].body, /\n\nKind: correction\n\nCredit: 홍길동\n\n<!-- reader-intake: [\w-]{43} -->$/);
});
