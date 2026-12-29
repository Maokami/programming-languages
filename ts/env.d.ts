// Ambient DOM, browser global, and minimal Node test/build declarations for strict TypeScript.

interface StudyMathApi {
  typeset(element: HTMLElement, tex: string, displayMode?: boolean): void;
  render(element: Element, source: string, withLinks?: boolean): string[];
}

interface AnnotationCommandItem {
  title: string;
  href?: string;
  open?: () => void;
}

interface ReaderAnnotationsApi {
  mount(tools: HTMLElement, lane: HTMLElement | null): void;
  note(block: HTMLElement): void;
  commands(query: string): AnnotationCommandItem[];
}

interface TurnstileRenderOptions {
  sitekey: string;
  action?: string;
  language?: string;
  size?: 'normal' | 'compact' | 'flexible';
  theme?: 'light' | 'dark' | 'auto';
  callback?: (token: string) => void;
  'expired-callback'?: () => void;
  'error-callback'?: () => void;
}

interface TurnstileApi {
  render(container: HTMLElement | string, options: TurnstileRenderOptions): string;
  reset(widgetId?: string): void;
  remove(widgetId: string): void;
}

interface KatexApi {
  render(
    tex: string,
    element: HTMLElement,
    options?: {
      displayMode?: boolean;
      throwOnError?: boolean;
      trust?: boolean;
      maxSize?: number;
    },
  ): void;
}

interface ChapterRedirectRule {
  target: string;
  from: string;
  to: string;
  fromNum?: string;
  toNum?: string;
  sections?: string[];
  retired?: boolean;
}

interface HistoricalRedirectConfig {
  translated?: string[];
  chapters?: Record<string, ChapterRedirectRule>;
  fragments?: Record<string, Record<string, [string, string]>>;
}

interface RedirectOptions {
  slug: string;
  hash?: string;
  hasElement?: (id: string) => boolean;
  isKorean?: boolean;
  pathname?: string;
  protocol?: string;
  baseURI?: string;
}

interface HistoricalRedirectsApi {
  resolveHistoricalRedirect(config: HistoricalRedirectConfig | null | undefined, options: RedirectOptions | null | undefined): string | null;
  check(): boolean;
}

interface Window {
  studyMath?: StudyMathApi;
  readerAnnotations?: ReaderAnnotationsApi;
  turnstile?: TurnstileApi;
  katex: KatexApi;
}

declare var studyMath: StudyMathApi;
declare var PL_HISTORICAL_REDIRECTS: HistoricalRedirectConfig | undefined;
declare var plHistoricalRedirects: HistoricalRedirectsApi | undefined;

declare var module: { exports?: unknown } | undefined;

interface CSSStyleDeclaration {
  zoom: string;
}

interface PromiseConstructor {
  withResolvers<T = void>(): {
    promise: Promise<T>;
    resolve: (value: T | PromiseLike<T>) => void;
    reject: (reason?: unknown) => void;
  };
}

declare const Buffer: {
  from(input: string, encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): Uint8Array<ArrayBuffer> & {
    toString(encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): string;
    equals(other: Uint8Array): boolean;
  };
  from(input: ArrayBuffer | ArrayLike<number>): Uint8Array<ArrayBuffer> & {
    toString(encoding?: 'utf8' | 'utf-8' | 'base64' | 'base64url' | 'hex'): string;
    equals(other: Uint8Array): boolean;
  };
};

declare const process: {
  argv: string[];
  env: Record<string, string | undefined>;
  cwd(): string;
  exit(code?: number): never;
  stderr: { write(chunk: string): boolean };
  stdout: { write(chunk: string): boolean };
};

declare module 'node:assert/strict' {
  function ok(value: unknown, message?: string | Error): asserts value;
  function equal<T>(actual: unknown, expected: T, message?: string | Error): asserts actual is T;
  function notEqual(actual: unknown, expected: unknown, message?: string | Error): void;
  function deepEqual<T>(actual: unknown, expected: T, message?: string | Error): asserts actual is T;
  function match(string: string, regexp: RegExp, message?: string | Error): void;
  function doesNotMatch(string: string, regexp: RegExp, message?: string | Error): void;
  function throws(block: () => unknown, error?: RegExp | Error | ((err: unknown) => boolean), message?: string): void;
  function rejects(block: (() => Promise<unknown>) | Promise<unknown>, error?: RegExp | Error, message?: string): Promise<void>;
  const assert: {
    (value: unknown, message?: string | Error): asserts value;
    ok: typeof ok;
    equal: typeof equal;
    notEqual: typeof notEqual;
    deepEqual: typeof deepEqual;
    match: typeof match;
    doesNotMatch: typeof doesNotMatch;
    throws: typeof throws;
    rejects: typeof rejects;
  };
  export default assert;
}

declare module 'node:child_process' {
  export interface ExecFileSyncOptions {
    cwd?: string;
    input?: string | Uint8Array;
    encoding?: 'utf-8' | 'utf8';
    stdio?: 'pipe' | 'inherit' | Array<'pipe' | 'inherit' | 'ignore'>;
    env?: Record<string, string | undefined>;
  }
  export function execFileSync(file: string, args?: readonly string[], options?: ExecFileSyncOptions & { encoding: 'utf-8' | 'utf8' }): string;
  export function execFileSync(file: string, args?: readonly string[], options?: ExecFileSyncOptions): Uint8Array;
}

declare module 'node:fs' {
  export function existsSync(path: string): boolean;
  export function mkdirSync(path: string, options?: { recursive?: boolean }): string | undefined;
  export function readFileSync(path: string, encoding: 'utf-8' | 'utf8'): string;
  export function readFileSync(path: string): Uint8Array & { equals(other: Uint8Array): boolean };
  export function writeFileSync(path: string, data: string | Uint8Array, encoding?: 'utf-8' | 'utf8'): void;
}

declare module 'node:module' {
  export function createRequire(filename: string | URL): (id: string) => unknown;
}

declare module 'node:path' {
  export function dirname(p: string): string;
  export function join(...paths: string[]): string;
  export function resolve(...paths: string[]): string;
  export function relative(from: string, to: string): string;
  const path: {
    dirname: typeof dirname;
    join: typeof join;
    resolve: typeof resolve;
    relative: typeof relative;
  };
  export default path;
}

declare module 'node:sqlite' {
  export interface StatementSync {
    columns(): Array<{ name: string }>;
    all(...bindings: unknown[]): Array<Record<string, unknown>>;
    get(...bindings: unknown[]): Record<string, unknown> | undefined;
    run(...bindings: unknown[]): { changes: number | bigint; lastInsertRowid: number | bigint };
  }
  export class DatabaseSync {
    constructor(location: string);
    prepare(sql: string): StatementSync;
    exec(sql: string): void;
    close(): void;
  }
}

declare module 'node:test' {
  export interface TestContext {
    mock: {
      method<T extends object, K extends keyof T>(
        object: T,
        methodName: K,
        implementation: (...args: never[]) => unknown,
      ): void;
    };
  }
  export function test(name: string, fn: (t: TestContext) => void | Promise<void>): Promise<void>;
  export default test;
}

declare module 'node:url' {
  export function fileURLToPath(url: string | URL): string;
}

declare module 'node:vm' {
  export type Context = Record<string, unknown>;
  export function createContext(sandbox?: Context): Context;
  export function runInContext(code: string, contextifiedObject: Context): unknown;
  export function runInNewContext(code: string, sandbox?: Context): unknown;
}
