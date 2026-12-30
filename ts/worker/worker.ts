const SITE_ORIGIN = 'https://maokami.github.io';
const API = 'https://api.github.com';
const LABEL = 'textbook feedback';

export interface BookConfig {
  readonly repository: string;
  readonly site: string;
  readonly unit: 'session' | 'chapter';
  readonly units: RegExp;
  readonly title: 'Session' | 'Chapter';
  readonly anchors?: RegExp;
  readonly publicIssues: boolean;
  readonly format: 'notes' | 'correction-template';
  readonly object: string;
  readonly koAtRoot?: boolean;
}

const VLIW_CHAPTER_UNITS =
  /^(?:ch(?:0[1-9]|1[0-5])|ap[AB]|cheatsheet|0[0-9]|[1-3][0-9]|[Aa][1-9]|appendix-[Aa][1-9]|workbook-[a-z0-9]+(?:-[a-z0-9]+)*)$/;
const CTIC_SESSION_UNITS =
  /^(?:0[0-9]|[1-3][0-9]|[Aa][1-9]|appendix-[Aa][1-9]|workbook-[a-z0-9]+(?:-[a-z0-9]+)*|(?:pl\/)?[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*(?:\/[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*)*)$/;

// Textbooks that share this Worker, its Turnstile widget and the Issues-only App.
// A request names its book; requests without one come from the PL site. To add a
// book, install the App on its repository and add one row (docs/reader-intake.ko.md).
//   unit: request field and pattern of the chapter number; title: Issue title label.
//   publicIssues: whether the reader may see the Issue URL (false for private repos).
//   format: Issue body layout read by that repository's feedback automation.
//   object: Durable Object name; it keeps receipts and quotas per book.
export const BOOKS: Readonly<Record<string, BookConfig>> = {
  'programming-languages': {
    repository: 'Maokami/programming-languages',
    site: '/programming-languages',
    unit: 'session',
    units: /^(?:0[1-9]|[12][0-9]|3[0-8]|[Aa][1-7]|appendix-[Aa][1-7])$/,
    title: 'Session',
    publicIssues: true,
    format: 'notes',
    object: 'textbook',
  },
  'lean4-compiler-verification': {
    repository: 'Maokami/lean4-compiler-verification',
    site: '/lean4-compiler-verification',
    unit: 'chapter',
    units: /^(?:0[0-9]|10)$/,
    title: 'Chapter',
    anchors: /^[^\s<>]{1,240}$/,
    publicIssues: true,
    format: 'correction-template',
    object: 'lean4-compiler-verification',
  },
  'pl-deep-book': {
    repository: 'Maokami/pl-deep-book',
    site: '/pl-deep-book',
    unit: 'chapter',
    units:
      /^(?:w0[1-8]|m2-[1-4]|m3-[1-6]|m4-[1-5]|m5-[1-6]|m[67]-[1-3]|m8-[12]|tb-[1-6]|workbook-[a-z0-9]+(?:-[a-z0-9]+)*)$/,
    title: 'Chapter',
    publicIssues: true,
    format: 'notes',
    object: 'pl-deep-book',
  },
  'lean4-dependent-types': {
    repository: 'Maokami/lean4-dependent-types',
    site: '/lean4-dependent-types',
    unit: 'chapter',
    units: /^(0[1-9]|1[01])$/,
    title: 'Chapter',
    publicIssues: true,
    format: 'notes',
    object: 'lean4-dependent-types',
  },
  'vliw-compiler-book': {
    repository: 'Maokami/vliw-compiler-book',
    site: '/vliw-compiler-book',
    unit: 'chapter',
    units: VLIW_CHAPTER_UNITS,
    title: 'Chapter',
    anchors: /^[^\s<>]{1,240}$/,
    publicIssues: true,
    format: 'notes',
    object: 'vliw-compiler-book',
    koAtRoot: true,
  },
  'ctic-lean': {
    repository: 'Maokami/ctic-lean',
    site: '/ctic-lean',
    unit: 'chapter',
    units: CTIC_SESSION_UNITS,
    title: 'Chapter',
    anchors: /^[^\s<>]{1,240}$/,
    publicIssues: false,
    format: 'notes',
    object: 'ctic-lean',
    koAtRoot: true,
  },
};

const DEFAULT_BOOK = 'programming-languages';
const issuesAPI = (book: string): string => API + '/repos/' + BOOKS[book].repository + '/issues';
const issueURL = (book: string): string =>
  'https://github.com/' + BOOKS[book].repository + '/issues/';
const MAX_BYTES = 32 * 1024;
const MAX_CREDIT_LENGTH = 40;
const MINUTE = 60_000;
const DAY = 24 * 60 * MINUTE;
const CREDIT_LINK =
  /:\/\/|\bwww\.|\b(?:mailto|javascript|data):|\b[a-z0-9](?:[a-z0-9-]*[a-z0-9])?\.(?:com|org|net|io|dev|kr|edu|gov|co|me|ai|app|gg|xyz|info|biz|tv|cc|uk|jp|de|fr|cn|page|site|link|ly|to|sh|ac|or|re|go|ne)\b/i;
const CREDIT_AUTOLINK = /(?:^|[\s(\[{'".,:;!?/])#\d+\b/;
const APPENDIX_UNIT = /^(?:appendix-)?[Aa]([1-9])$/;

export type Fetcher = (input: string | URL | Request, init?: RequestInit) => Promise<Response>;

export interface WorkerEnv {
  TURNSTILE_SECRET?: string;
  GITHUB_APP_CLIENT_ID?: string;
  GITHUB_INSTALLATION_ID?: string;
  GITHUB_APP_SLUG?: string;
  GITHUB_APP_PRIVATE_KEY?: string;
  INTAKE_RATE: {
    limit(options: { key: string }): Promise<{ success: boolean }>;
  };
  INTAKE: {
    getByName(name: string): { fetch(request: Request): Promise<Response> };
  };
}

export interface SqlCursor<T = Record<string, unknown>> {
  toArray(): T[];
}

export interface SqlStorage {
  exec<T = Record<string, unknown>>(query: string, ...bindings: unknown[]): SqlCursor<T>;
}

export interface DurableState {
  storage: {
    sql: SqlStorage;
    sync(): Promise<void>;
  };
}

interface SubmissionRecord {
  id: string;
  fingerprint: string;
  started: number;
  number: number | null;
}

interface NormalizedSubmission {
  id: string;
  mode: 'question' | 'correction';
  edition: 'en' | 'ko';
  book?: string;
  unit?: string;
  session?: string;
  anchor: string;
  revision: string;
  title: string;
  text: string;
  quote: string;
  credit?: string;
}

type StoredSubmissionPayload = Omit<NormalizedSubmission, 'id'>;

interface GitHubIssue {
  number?: number;
  html_url?: string;
  pull_request?: unknown;
  user?: { login?: string; type?: string };
  labels?: Array<{ name?: string }>;
  body?: string;
}

export function sanitizeCredit(raw: unknown): string | null {
  if (raw === undefined || raw === null) return '';
  if (typeof raw !== 'string') return null;
  if ([...raw.trim()].length > MAX_CREDIT_LENGTH) return null;
  if (raw.includes('@') || CREDIT_LINK.test(raw) || CREDIT_AUTOLINK.test(raw)) return null;
  const cleaned = raw
    .replace(/[\r\n\t]+/g, ' ')
    .replace(/[\p{Cc}\p{Cf}]/gu, '')
    .replace(/[<>[\]`*_~\\|!#]/g, '')
    .replace(/\s+/g, ' ')
    .trim();
  if ([...cleaned].length > MAX_CREDIT_LENGTH) return null;
  if (CREDIT_LINK.test(cleaned) || CREDIT_AUTOLINK.test(cleaned)) return null;
  return cleaned;
}

function canonicalUnit(rawUnit: string): string {
  const appendix = APPENDIX_UNIT.exec(rawUnit);
  if (appendix) return 'A' + appendix[1];
  return rawUnit;
}

function unitDirectorySlug(book: string, unit: string): string {
  const appendix = APPENDIX_UNIT.exec(unit);
  if (appendix) return 'appendix-a' + appendix[1];
  if (book === 'pl-deep-book') {
    return unit.startsWith('workbook-') || unit.startsWith('chapter-') ? unit : 'chapter-' + unit;
  }
  if (/^\d+$/.test(unit)) return 'chapter-' + unit;
  return unit;
}

function unitTitleTag(config: BookConfig, unit: string): string {
  const appendix = APPENDIX_UNIT.exec(unit);
  if (appendix) return 'Appendix A.' + appendix[1];
  return config.title + ' ' + unit;
}

function result(status: string, code: number, detail: Record<string, unknown> = {}): Response {
  return Response.json({ status, ...detail }, { status: code });
}
const blocked = (code: number): Response => result('blocked', code);
const unsent = (code: number, reason: string): Response => result('not_sent', code, { reason });
const unknown = (): Response => result('unknown', 503);
const received = (book: string, number: number): Response =>
  result(
    'received',
    200,
    BOOKS[book].publicIssues ? { number, url: issueURL(book) + number } : { number },
  );

async function readSubmission(request: Request): Promise<Record<string, unknown> | null> {
  if (request.headers.get('Content-Type') !== 'application/json' || !request.body) return null;
  const reader = request.body.getReader();
  const decoder = new TextDecoder('utf-8', { fatal: true });
  let bytes = 0;
  let json = '';
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      bytes += value.byteLength;
      if (bytes > MAX_BYTES) {
        void reader.cancel().catch(() => {});
        return null;
      }
      json += decoder.decode(value, { stream: true });
    }
    const parsed: unknown = JSON.parse(json + decoder.decode());
    return parsed && typeof parsed === 'object' && !Array.isArray(parsed)
      ? (parsed as Record<string, unknown>)
      : null;
  } catch {
    return null;
  }
}

function normalize(input: Record<string, unknown> | null): NormalizedSubmission | null {
  if (!input || input.consent !== true) return null;
  const book = input.book ?? DEFAULT_BOOK;
  if (typeof book !== 'string' || !Object.hasOwn(BOOKS, book)) return null;
  const config = BOOKS[book];
  const rawUnit =
    input[config.unit] ??
    (book === 'ctic-lean' ? input.session : undefined);
  const { id, mode, edition, anchor, revision, title, text, quote, token } = input;
  if (
    typeof id !== 'string' ||
    !/^[a-f0-9]{8}-[a-f0-9]{4}-4[a-f0-9]{3}-[89ab][a-f0-9]{3}-[a-f0-9]{12}$/.test(id) ||
    (mode !== 'question' && mode !== 'correction') ||
    (edition !== 'en' && edition !== 'ko') ||
    typeof rawUnit !== 'string' ||
    !config.units.test(rawUnit) ||
    typeof anchor !== 'string' ||
    !anchor ||
    anchor.length > 240 ||
    (config.anchors && !config.anchors.test(anchor)) ||
    typeof revision !== 'string' ||
    !/^[a-f0-9]{40}$/.test(revision) ||
    typeof title !== 'string' ||
    !title.trim() ||
    /[\r\n]/.test(title) ||
    [...title.trim()].length > 120 ||
    typeof text !== 'string' ||
    !text.trim() ||
    text.length > 4000 ||
    typeof quote !== 'string' ||
    quote.length > 1500 ||
    typeof token !== 'string' ||
    !token ||
    token.length > 2048
  ) {
    return null;
  }
  const credit = sanitizeCredit(input.credit);
  if (credit === null) return null;
  const unit = canonicalUnit(rawUnit);
  // The PL book keeps its original submission shape so existing receipts still match.
  const located = book === DEFAULT_BOOK ? { session: unit } : { book, unit };
  return {
    id,
    mode,
    edition,
    ...located,
    anchor,
    revision,
    title: title.trim(),
    text: text.trim(),
    quote,
    ...(credit ? { credit } : {}),
  };
}

async function verifyChallenge(
  fetcher: Fetcher,
  secret: string,
  token: string,
  ip: string,
): Promise<boolean> {
  const response = await fetcher('https://challenges.cloudflare.com/turnstile/v0/siteverify', {
    method: 'POST',
    redirect: 'manual',
    signal: AbortSignal.timeout(6000),
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ secret, response: token, remoteip: ip }),
  });
  if (!response.ok) return false;
  const answer = (await response.json()) as {
    success?: boolean;
    hostname?: string;
    action?: string;
  };
  return (
    answer.success === true &&
    answer.hostname === 'maokami.github.io' &&
    answer.action === 'reader-feedback'
  );
}

export default {
  async fetch(
    request: Request,
    env: WorkerEnv,
    _context?: unknown,
    fetcher: Fetcher = fetch,
  ): Promise<Response> {
    const url = new URL(request.url);
    if (url.pathname !== '/submit') return blocked(404);
    if (request.headers.get('Origin') !== SITE_ORIGIN) return blocked(403);
    const headers: Record<string, string> = {
      'Access-Control-Allow-Origin': SITE_ORIGIN,
      'Cache-Control': 'no-store',
    };
    if (request.method === 'OPTIONS') {
      return new Response(null, {
        status: 204,
        headers: {
          ...headers,
          'Access-Control-Allow-Methods': 'POST',
          'Access-Control-Allow-Headers': 'Content-Type',
          'Access-Control-Max-Age': '600',
        },
      });
    }
    async function submit(): Promise<Response> {
      if (request.method !== 'POST') return blocked(405);
      const ip = request.headers.get('CF-Connecting-IP');
      if (!ip) return blocked(403);
      if (!(await env.INTAKE_RATE.limit({ key: ip })).success) return blocked(429);
      const input = await readSubmission(request);
      const submission = normalize(input);
      if (!submission || !input) return blocked(400);
      if (!env.TURNSTILE_SECRET) return blocked(503);
      try {
        if (
          !(await verifyChallenge(
            fetcher,
            env.TURNSTILE_SECRET,
            input.token as string,
            ip,
          ))
        ) {
          return blocked(403);
        }
      } catch {
        return blocked(503);
      }
      return env.INTAKE.getByName(BOOKS[submission.book ?? DEFAULT_BOOK].object).fetch(
        new Request('https://intake.internal/', {
          method: 'POST',
          body: JSON.stringify({ ...submission, retry: input.retry === true }),
        }),
      );
    }
    // A response lost between the object and the Worker may follow an Issue write.
    let response: Response;
    try {
      response = await submit();
    } catch {
      response = unknown();
    }
    return new Response(response.body, {
      status: response.status,
      headers: { ...Object.fromEntries(response.headers.entries()), ...headers },
    });
  },
};

function base64url(bytes: Uint8Array): string {
  return btoa(String.fromCharCode(...bytes))
    .replaceAll('+', '-')
    .replaceAll('/', '_')
    .replace(/=+$/, '');
}
const encoder = new TextEncoder();
async function digest(value: string): Promise<string> {
  return base64url(
    new Uint8Array(await crypto.subtle.digest('SHA-256', encoder.encode(value))),
  );
}

function github(token: string, options?: RequestInit): RequestInit {
  return {
    redirect: 'manual',
    signal: AbortSignal.timeout(8000),
    ...options,
    headers: {
      Authorization: 'Bearer ' + token,
      Accept: 'application/vnd.github+json',
      'X-GitHub-Api-Version': '2022-11-28',
      'User-Agent': 'pl-reader-intake',
      'Content-Type': 'application/json',
    },
  };
}

export type Authorizer = (
  env: WorkerEnv,
  fetcher: Fetcher,
  book?: string,
) => Promise<string>;

async function installationToken(
  env: WorkerEnv,
  fetcher: Fetcher,
  book = DEFAULT_BOOK,
): Promise<string> {
  if (!env.GITHUB_APP_CLIENT_ID || !/^[0-9]+$/.test(env.GITHUB_INSTALLATION_ID ?? '')) {
    throw new Error();
  }
  const pem = (env.GITHUB_APP_PRIVATE_KEY ?? '').match(
    /^\s*-----BEGIN PRIVATE KEY-----([\s\S]+)-----END PRIVATE KEY-----\s*$/,
  );
  if (!pem) throw new Error();
  const key = await crypto.subtle.importKey(
    'pkcs8',
    Uint8Array.from(atob(pem[1]), (c) => c.charCodeAt(0)),
    { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' },
    false,
    ['sign'],
  );
  const now = Math.floor(Date.now() / 1000);
  const claims = { iat: now - 60, exp: now + 540, iss: env.GITHUB_APP_CLIENT_ID };
  const unsigned = [JSON.stringify({ alg: 'RS256', typ: 'JWT' }), JSON.stringify(claims)]
    .map((value) => base64url(encoder.encode(value)))
    .join('.');
  const signature = await crypto.subtle.sign(
    'RSASSA-PKCS1-v1_5',
    key,
    encoder.encode(unsigned),
  );
  const response = await fetcher(
    API + '/app/installations/' + env.GITHUB_INSTALLATION_ID + '/access_tokens',
    github(unsigned + '.' + base64url(new Uint8Array(signature)), {
      method: 'POST',
      // Narrow every token to the one book's repository and Issues.
      body: JSON.stringify({
        repositories: [BOOKS[book].repository.split('/')[1]],
        permissions: { issues: 'write' },
      }),
    }),
  );
  if (response.status !== 201) throw new Error();
  const credentials = (await response.json()) as { token?: string };
  if (!credentials.token) throw new Error();
  return credentials.token;
}

const bookOf = (submission: StoredSubmissionPayload): string =>
  submission.book ?? DEFAULT_BOOK;
const unitOf = (submission: StoredSubmissionPayload): string =>
  (submission.unit ?? submission.session) || '';

function chapterURL(submission: StoredSubmissionPayload): URL {
  const book = bookOf(submission);
  const config = BOOKS[book];
  const raw = unitOf(submission);
  const site = SITE_ORIGIN + config.site;
  const slug = unitDirectorySlug(book, raw);
  const isLegacyNumbered = /^(?:\d+|[Aa][1-9]|appendix-[Aa][1-9])$/.test(raw);
  const prefix =
    submission.edition === 'ko' && !(config.koAtRoot && !isLegacyNumbered) ? '/ko' : '';
  return new URL(site + prefix + '/' + slug + '/');
}

function issuePayload(
  submission: StoredSubmissionPayload,
  marker: string,
): { title: string; body: string; labels: string[] } {
  const location = chapterURL(submission);
  location.hash = submission.anchor;
  const { text, quote, edition, anchor, revision, mode, title, credit } = submission;
  const config = BOOKS[bookOf(submission)];
  const unit = canonicalUnit(unitOf(submission));
  const quoted = quote ? '> ' + quote.replaceAll('\n', '\n> ') : '';
  const creditLine = credit ? 'Credit: ' + credit : '';
  const body =
    config.format === 'correction-template'
      ? // Follows that repository's .github/ISSUE_TEMPLATE/correction.md and ends with
        // fixed lines its reader-feedback intake parses.
        [
          '## 본문 위치',
          location.href,
          quoted,
          mode === 'question' ? '## 질문' : '## 수정 제안과 근거',
          text,
          '## 확인한 커밋',
          revision,
          'Chapter: ' + unit,
          'Edition: ' + edition,
          'Passage: ' + anchor,
          'Book-Source-Commit: ' + revision,
          'Kind: ' + mode,
          creditLine,
          marker,
        ]
      : [
          text,
          quoted,
          location.href,
          'Session: ' + unit,
          'Edition: ' + edition,
          'Revision: ' + revision,
          'Kind: ' + mode,
          creditLine,
          marker,
        ];
  return {
    title: '[' + unitTitleTag(config, unit) + '] ' + title,
    body: body.filter(Boolean).join('\n\n'),
    labels: [LABEL],
  };
}

const declined = new Set([400, 401, 403, 404, 410, 422, 429]);
// Positive numbers are GitHub receipts. Null reserves a write that may have happened.
const LOCATION_REJECTED = 0;

export class ReaderIntake {
  private readonly storage: DurableState['storage'];
  private readonly sql: SqlStorage;
  private readonly env: WorkerEnv;
  private readonly fetcher: Fetcher;
  private readonly authorize: Authorizer;

  constructor(
    state: DurableState,
    env: WorkerEnv,
    fetcher: Fetcher = fetch.bind(globalThis),
    authorize: Authorizer = installationToken,
  ) {
    this.storage = state.storage;
    this.sql = state.storage.sql;
    this.env = env;
    this.fetcher = fetcher;
    this.authorize = authorize;
    this.sql.exec(`CREATE TABLE IF NOT EXISTS submissions
      (id TEXT PRIMARY KEY, fingerprint TEXT NOT NULL, started INTEGER NOT NULL, number INTEGER)`);
    this.sql.exec(`CREATE TABLE IF NOT EXISTS quota
      (kind TEXT PRIMARY KEY, bucket INTEGER NOT NULL, count INTEGER NOT NULL)`);
  }

  takeQuota(kind: string, duration: number, limit: number): boolean {
    const bucket = Math.floor(Date.now() / duration);
    return (
      this.sql
        .exec(
          `
      INSERT INTO quota VALUES (?, ?, 1)
      ON CONFLICT(kind) DO UPDATE SET bucket = excluded.bucket,
      count = CASE WHEN quota.bucket = excluded.bucket THEN quota.count + 1 ELSE 1 END
      WHERE quota.bucket != excluded.bucket OR quota.count < ?
      RETURNING count`,
          kind,
          bucket,
          limit,
        )
        .toArray().length > 0
    );
  }

  takeSubmissionQuota(now: number): boolean {
    return (
      this.sql
        .exec(
          `
      WITH limits(kind, bucket, maximum) AS (VALUES ('minute', ?, 5), ('daily', ?, 40))
      INSERT INTO quota
      SELECT kind, bucket, 1 FROM limits
      WHERE NOT EXISTS (
        SELECT 1 FROM quota JOIN limits USING (kind, bucket) WHERE count >= maximum
      )
      ON CONFLICT(kind) DO UPDATE SET bucket = excluded.bucket,
      count = CASE WHEN quota.bucket = excluded.bucket THEN quota.count + 1 ELSE 1 END
      RETURNING kind`,
          Math.floor(now / MINUTE),
          Math.floor(now / DAY),
        )
        .toArray().length > 0
    );
  }

  confirmed(
    book: string,
    issue: GitHubIssue | null | undefined,
    marker: string,
  ): issue is GitHubIssue & { number: number } {
    return Boolean(
      issue &&
        typeof issue.number === 'number' &&
        Number.isSafeInteger(issue.number) &&
        issue.number > 0 &&
        issue.html_url === issueURL(book) + issue.number &&
        !issue.pull_request &&
        issue.user?.login === (this.env.GITHUB_APP_SLUG ?? '') + '[bot]' &&
        issue.user?.type === 'Bot' &&
        issue.labels?.some((label) => label.name === LABEL) &&
        issue.body?.endsWith('\n\n' + marker),
    );
  }

  async recover(
    book: string,
    row: SubmissionRecord,
    id: string,
    marker: string,
  ): Promise<Response> {
    if (!this.takeQuota('lookup', DAY, 120)) return unknown();
    const token = await this.authorize(this.env, this.fetcher, book);
    const since = new Date(row.started - MINUTE).toISOString();
    const url =
      issuesAPI(book) +
      '?state=all&sort=created&direction=desc&per_page=100&since=' +
      encodeURIComponent(since);
    const response = await this.fetcher(url, github(token));
    if (!response.ok) return unknown();
    const items = (await response.json()) as GitHubIssue[];
    const issue = items.find((item) => this.confirmed(book, item, marker));
    // Absence (including out-of-page results) never authorizes another create.
    if (!issue) return unknown();
    this.sql.exec('UPDATE submissions SET number = ? WHERE id = ?', issue.number, id);
    return received(book, issue.number);
  }

  rejectLocation(id: string): Response {
    // Keep the rejection so a late copy of this request cannot create an Issue.
    this.sql.exec('UPDATE submissions SET number = ? WHERE id = ?', LOCATION_REJECTED, id);
    return unsent(422, 'location');
  }

  async fetch(request: Request): Promise<Response> {
    const payload = (await request.json()) as NormalizedSubmission & { retry?: boolean };
    const { id, retry, ...submission } = payload;
    const book = bookOf(submission);
    const fingerprint = await digest(JSON.stringify(submission));
    const marker = '<!-- reader-intake: ' + (await digest(id + ':' + fingerprint)) + ' -->';
    try {
      const [row] = this.sql
        .exec<SubmissionRecord>('SELECT * FROM submissions WHERE id = ?', id)
        .toArray();
      if (row) {
        if (row.fingerprint !== fingerprint) return result('conflict', 409);
        if (row.number === LOCATION_REJECTED) return unsent(422, 'location');
        return row.number ? received(book, row.number) : await this.recover(book, row, id, marker);
      }
      // An earlier request can still be waiting at Siteverify when a recheck arrives.
      const declinedAttempt = (code: number, reason: string): Response =>
        retry ? unknown() : unsent(code, reason);
      const started = Date.now();
      // Keep the lookup, quota check and reservation synchronous in the same object.
      if (!this.takeSubmissionQuota(started)) return declinedAttempt(429, 'limit');
      this.sql.exec(
        'INSERT INTO submissions (id, fingerprint, started) VALUES (?, ?, ?)',
        id,
        fingerprint,
        started,
      );
      const reject = (code: number, reason: string): Response => {
        this.sql.exec('DELETE FROM submissions WHERE id = ?', id);
        return declinedAttempt(code, reason);
      };
      let token: string;
      try {
        const location = await this.fetcher(
          new URL('reader-location.json', chapterURL(submission)),
          {
            cache: 'no-store',
            redirect: 'manual',
            signal: AbortSignal.timeout(6000),
          },
        );
        if (location.status === 404) return this.rejectLocation(id);
        if (!location.ok) return reject(503, 'location-unavailable');
        const { revision, anchors } = (await location.json()) as {
          revision?: string;
          anchors?: string[];
        };
        if (revision !== submission.revision || !Array.isArray(anchors) || !anchors.includes(submission.anchor)) {
          return this.rejectLocation(id);
        }
        if (!this.env.GITHUB_APP_SLUG) return reject(503, 'github');
        token = await this.authorize(this.env, this.fetcher, book);
      } catch {
        return reject(503, 'service');
      }
      // The reservation must be durable before GitHub can create an Issue.
      await this.storage.sync();
      const response = await this.fetcher(
        issuesAPI(book),
        github(token, {
          method: 'POST',
          body: JSON.stringify(issuePayload(submission, marker)),
        }),
      );
      if (declined.has(response.status)) {
        const limit =
          response.status === 429 ||
          (response.status === 403 &&
            Boolean(
              response.headers.get('Retry-After') ||
                response.headers.get('X-RateLimit-Remaining') === '0',
            ));
        return reject(limit ? 429 : 503, limit ? 'limit' : 'github');
      }
      if (response.status !== 201) return unknown();
      const issue = (await response.json()) as GitHubIssue;
      if (!this.confirmed(book, issue, marker)) return unknown();
      this.sql.exec('UPDATE submissions SET number = ? WHERE id = ?', issue.number, id);
      return received(book, issue.number);
    } catch {
      return unknown();
    }
  }
}
