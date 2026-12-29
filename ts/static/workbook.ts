// Sessions 01-06 use only Lean core and the workbook's pinned IMP and Labs modules.
(() => {
  interface SessionSpec {
    firstTheorem: string;
    kind: 'proof' | 'practice';
    imports: string[];
  }

  interface SessionFileEntry {
    path: string;
    expectedImports: string[];
  }

  interface ExerciseTarget {
    theoremLine: number | null;
    sorryLine: number | null;
  }

  interface WorkbookUrlOptions {
    playgroundUrl?: string;
    playgroundProject?: string;
  }

  interface LoadedWorkbook {
    source: string;
    url: string;
    officialUrl: string;
    target: ExerciseTarget;
  }

  type FetchLike = (url: string) => Promise<{ ok: boolean; text(): Promise<string> }>;
  type OpenTabHandle = {
    opener?: unknown;
    location?: { href: string };
    close?: () => void;
  } | null;
  type OpenLike = (url: string, target?: string) => OpenTabHandle;

  const LEAN_WEB_PROJECT = 'lean-v4.35.0';
  const RAW_LAB_BASE = 'https://raw.githubusercontent.com/Maokami/pl-semantics-labs/';
  const IFRAME_SLOW_MS = 25000;

  const MODULE_DEPS: Record<string, string[]> = {
    'PLBook.IMP.Language': [],
    'Labs.Evaluation': ['PLBook.IMP.Language'],
    'Labs.Paths': ['PLBook.IMP.Language'],
    'Labs.Equivalence': ['PLBook.IMP.Language'],
  };

  const SESSIONS: Record<string, SessionSpec> = {
    '01': { firstTheorem: 'plusFour', kind: 'proof', imports: ['Labs.Evaluation'] },
    '02': { firstTheorem: 'sequenceRun', kind: 'proof', imports: ['PLBook.IMP.Language'] },
    '03': { firstTheorem: 'assignmentResult', kind: 'proof', imports: ['PLBook.IMP.Language'] },
    '04': { firstTheorem: 'threeStepPath', kind: 'proof', imports: ['PLBook.IMP.Language'] },
    '05': { firstTheorem: 'stepInContext', kind: 'proof', imports: ['Labs.Paths'] },
    '06': { firstTheorem: 'equivalentProperties', kind: 'proof', imports: ['Labs.Equivalence'] },
  };

  function modulePath(name: string): string {
    return name.replace(/\./g, '/') + '.lean';
  }

  function getSession(session: string | undefined): SessionSpec | null {
    return session !== undefined && Object.hasOwn(SESSIONS, session) ? SESSIONS[session] : null;
  }

  function startButtonLabel(spec: SessionSpec | null, ko: boolean): string {
    if (spec && spec.kind === 'proof') {
      return ko ? '증명 연습 시작' : 'Start proof practice';
    }
    return ko ? '실습 시작' : 'Start practice';
  }

  function resolveModules(
    rootImports: readonly string[],
    depsMap: Record<string, readonly string[]> = MODULE_DEPS,
  ): string[] {
    const ordered: string[] = [];
    const seen = new Set<string>();
    const visiting = new Set<string>();
    function visit(name: string): void {
      if (seen.has(name)) return;
      if (visiting.has(name)) throw new Error('Cyclic workbook module dependency: ' + name);
      if (!Object.hasOwn(depsMap, name)) throw new Error('Unknown workbook module: ' + name);
      visiting.add(name);
      for (const dep of depsMap[name]) visit(dep);
      visiting.delete(name);
      seen.add(name);
      ordered.push(name);
    }
    for (const mod of rootImports) visit(mod);
    return ordered;
  }

  function sessionFiles(session: string): SessionFileEntry[] {
    const spec = getSession(session);
    if (!spec) throw new Error('Unknown workbook session: ' + session);
    const deps = resolveModules(spec.imports);
    return [
      ...deps.map((name: string) => ({ path: modulePath(name), expectedImports: MODULE_DEPS[name] })),
      { path: 'Exercises/Session' + session + '.lean', expectedImports: spec.imports },
    ];
  }

  function stripExpectedImports(text: string, expectedImports: readonly string[]): string {
    let remaining = text.replace(/\r\n/g, '\n');
    for (const mod of expectedImports) {
      const line = 'import ' + mod + '\n';
      if (!remaining.startsWith(line)) {
        throw new Error('Unexpected workbook import: expected ' + mod);
      }
      remaining = remaining.slice(line.length);
    }
    if (/^import\s+/m.test(remaining)) {
      throw new Error('Unexpected extra workbook import');
    }
    return remaining;
  }

  async function assembleWorkbookSource(
    session: string,
    loadText: (path: string) => Promise<string>,
  ): Promise<string> {
    const spec = getSession(session);
    if (!spec) throw new Error('Unknown workbook session: ' + session);
    const files = sessionFiles(session);
    const parts = await Promise.all(
      files.map(async ({ path, expectedImports }: SessionFileEntry) => {
        const text = await loadText(path);
        return stripExpectedImports(text, expectedImports);
      }),
    );
    return '-- Workbook ' + session + ': find theorem ' + spec.firstTheorem + ' below.\n' + parts.join('\n');
  }

  function findExerciseTarget(
    source: string | null | undefined,
    firstTheorem?: string | null,
  ): ExerciseTarget {
    if (!source || typeof source !== 'string') {
      return { theoremLine: null, sorryLine: null };
    }
    const lines = source.split('\n');
    const escaped = String(firstTheorem || '').replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const declRe = escaped
      ? new RegExp(
          '^(?:@\\[[^\\]]+\\]\\s*)*(?:(?:private|protected|noncomputable)\\s+)*' +
            '(?:theorem|lemma|def|abbrev|example)\\s+' +
            escaped +
            '\\b',
        )
      : null;

    let theoremLine: number | null = null;
    if (declRe) {
      for (let i = 0; i < lines.length; i++) {
        if (declRe.test(lines[i])) {
          theoremLine = i + 1;
          break;
        }
      }
    }

    let firstSorryOverall: number | null = null;
    let sorryAfterTheorem: number | null = null;
    for (let i = 0; i < lines.length; i++) {
      const codePart = lines[i].split('--')[0];
      if (/\bsorry\b/.test(codePart)) {
        const lineNo = i + 1;
        if (firstSorryOverall === null) firstSorryOverall = lineNo;
        if (theoremLine !== null && lineNo >= theoremLine) {
          sorryAfterTheorem = lineNo;
          break;
        }
      }
    }

    return {
      theoremLine,
      sorryLine: sorryAfterTheorem !== null ? sorryAfterTheorem : firstSorryOverall,
    };
  }

  function workbookEditorUrl(source: string, options?: WorkbookUrlOptions): string {
    const encoded = encodeURIComponent(source);
    const customBase = ((options && options.playgroundUrl) || '').trim().replace(/\/+$/, '');
    if (customBase) {
      const project = encodeURIComponent(
        ((options && options.playgroundProject) || 'PLBook').trim() || 'PLBook',
      );
      return customBase + '/#project=' + project + '&code=' + encoded;
    }
    return 'https://live.lean-lang.org/#project=' + LEAN_WEB_PROJECT + '&code=' + encoded;
  }

  function initWorkbook(doc: Document | null | undefined, fetchImpl: FetchLike, openImpl?: OpenLike): void {
    if (!doc) return;
    const d: Document = doc;
    const labEl = d.querySelector<HTMLElement>('.lean-lab');
    if (!labEl) return;
    const lab: HTMLElement = labEl;
    const { session, revision, playgroundUrl, playgroundProject } = lab.dataset;
    const foundSpec = getSession(session);
    if (!foundSpec || !session || !revision) return;
    const spec: SessionSpec = foundSpec;
    const sessionCode: string = session;
    const ko = d.documentElement.lang === 'ko';
    const base = RAW_LAB_BASE + revision + '/';
    const btnEl = lab.querySelector<HTMLButtonElement>('.lab-start');
    const statusEl = lab.querySelector<HTMLElement>('.lab-status');
    const instructionEl = lab.querySelector<HTMLElement>('.lab-instruction');
    const hint = lab.querySelector<HTMLElement>('.lab-hint');
    let newTabControl =
      lab.querySelector<HTMLButtonElement | HTMLAnchorElement>('.lab-new-tab-btn') ||
      lab.querySelector<HTMLButtonElement | HTMLAnchorElement>('.lab-new-tab');
    if (!btnEl || !statusEl || !instructionEl) return;
    const button: HTMLButtonElement = btnEl;
    const status: HTMLElement = statusEl;
    const instruction: HTMLElement = instructionEl;

    button.textContent = startButtonLabel(spec, ko);
    button.hidden = false;
    if (newTabControl) {
      newTabControl.textContent = ko ? '새 탭에서 시작 ↗' : 'Start in new tab ↗';
      newTabControl.hidden = false;
    }

    const theoremCode = d.createElement('code');
    theoremCode.textContent = spec.firstTheorem;
    const sorryCode = d.createElement('code');
    sorryCode.textContent = 'sorry';
    if (ko) {
      instruction.replaceChildren(
        theoremCode,
        '의 ',
        sorryCode,
        '를 증명으로 채워 보세요. 코드를 바꾸면 Lean이 바로 검사합니다.',
      );
    } else {
      instruction.replaceChildren(
        'Replace ',
        sorryCode,
        ' in ',
        theoremCode,
        ' with a proof. Lean checks your edits automatically.',
      );
    }

    if (hint) {
      hint.textContent = ko
        ? '넓은 화면이 필요하면 풀기 전에 ‘새 탭에서 시작’을 고르세요. 새 탭은 초기 코드를 열며 아래 편집기의 수정 내용은 옮겨지지 않습니다.'
        : 'Want a full window? Choose “Start in new tab” before editing—a new tab opens the starter code and does not copy edits from the inline editor.';
      hint.hidden = false;
    }

    let cachedLoad: Promise<LoadedWorkbook> | null = null;
    let editorPanel: HTMLDivElement | null = null;
    let standaloneJump: HTMLDivElement | null = null;

    async function loadText(path: string): Promise<string> {
      const response = await fetchImpl(base + path);
      if (!response.ok) throw new Error(path);
      return response.text();
    }

    function loadWorkbook(): Promise<LoadedWorkbook> {
      if (!cachedLoad) {
        cachedLoad = assembleWorkbookSource(sessionCode, loadText)
          .then((source: string) => ({
            source,
            url: workbookEditorUrl(source, { playgroundUrl, playgroundProject }),
            officialUrl: workbookEditorUrl(source),
            target: findExerciseTarget(source, spec.firstTheorem),
          }))
          .catch((err: unknown) => {
            cachedLoad = null;
            throw err;
          });
      }
      return cachedLoad;
    }

    function makeFallbackLink(officialUrl: string): HTMLAnchorElement {
      const fallback = d.createElement('a');
      fallback.href = officialUrl;
      fallback.target = '_blank';
      fallback.rel = 'noopener noreferrer';
      fallback.className = 'lab-fallback';
      fallback.textContent = ko
        ? '공식 Lean Playground에서 열기 ↗'
        : 'open in official Lean Playground ↗';
      return fallback;
    }

    function renderStatus(
      mode: 'ready' | 'slow' | 'error' | 'newtab' | 'popup-blocked',
      officialUrl: string,
      url: string,
    ): void {
      const hasFallback = url !== officialUrl;
      if (mode === 'ready') {
        if (hasFallback) {
          status.replaceChildren(
            ko
              ? '편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다. 연결이 지연되면 '
              : 'Use the editor’s download option to keep your work. If the editor is slow to connect, ',
            makeFallbackLink(officialUrl),
            ko ? '를 이용하세요.' : '.',
          );
        } else {
          status.textContent = ko
            ? '편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다.'
            : 'Use the editor’s download option to keep your work.';
        }
        return;
      }

      if (mode === 'slow') {
        if (hasFallback) {
          status.replaceChildren(
            ko
              ? '편집기 연결이 오래 걸리고 있습니다. 잠시 기다리거나 ‘초기 코드 새 탭 ↗’ 또는 '
              : 'The editor is taking longer than usual to connect. Wait a moment, try “Starter code in new tab ↗”, or ',
            makeFallbackLink(officialUrl),
            ko ? '를 이용하세요.' : '.',
          );
        } else {
          status.textContent = ko
            ? '편집기 연결이 오래 걸리고 있습니다. 잠시 기다리거나 ‘초기 코드 새 탭 ↗’을 이용하세요.'
            : 'The editor is taking longer than usual to connect. Wait a moment or try “Starter code in new tab ↗”.';
        }
        return;
      }

      if (mode === 'error') {
        if (hasFallback) {
          status.replaceChildren(
            ko
              ? '편집기를 불러오지 못했습니다. ‘초기 코드 새 탭 ↗’ 또는 '
              : 'The embedded editor could not load. Open “Starter code in new tab ↗” or ',
            makeFallbackLink(officialUrl),
            ko ? '로 열어 보세요.' : '.',
          );
        } else {
          status.textContent = ko
            ? '편집기를 불러오지 못했습니다. ‘초기 코드 새 탭 ↗’으로 열어 보세요.'
            : 'The embedded editor could not load. Open “Starter code in new tab ↗” instead.';
        }
        return;
      }

      if (mode === 'newtab') {
        if (hasFallback) {
          status.replaceChildren(
            ko
              ? '새 탭에서 초기 코드를 열었습니다. 편집기의 다운로드 기능으로 풀이를 저장할 수 있으며, 연결이 지연되면 '
              : 'Opened the starter code in a new tab. Use the editor’s download option to keep your work, or if slow, ',
            makeFallbackLink(officialUrl),
            ko ? '를 이용하세요.' : '.',
          );
        } else {
          status.textContent = ko
            ? '새 탭에서 초기 코드를 열었습니다. 편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다.'
            : 'Opened the starter code in a new tab. Use the editor’s download option to keep your work.';
        }
        return;
      }

      if (mode === 'popup-blocked') {
        if (hasFallback) {
          status.replaceChildren(
            ko
              ? '브라우저가 새 탭을 막았습니다. 위의 ‘초기 코드 새 탭 ↗’을 눌러 열거나 '
              : 'Your browser blocked the new tab. Click “Starter code in new tab ↗” above, or ',
            makeFallbackLink(officialUrl),
            ko ? '를 이용하세요.' : '.',
          );
        } else {
          status.textContent = ko
            ? '브라우저가 새 탭을 막았습니다. 위의 ‘초기 코드 새 탭 ↗’을 눌러 열어 주세요.'
            : 'Your browser blocked the new tab. Click “Starter code in new tab ↗” above.';
        }
      }
    }

    function shouldRestoreFocus(wasFocused: boolean, control: Element | null): boolean {
      if (!wasFocused) return false;
      const active = d.activeElement;
      return !active || active === d.body || active === control;
    }

    function promoteNewTabLink(
      url: string,
      options?: { preserveFocus?: boolean },
    ): HTMLAnchorElement {
      const label = ko ? '초기 코드 새 탭 ↗' : 'Starter code in new tab ↗';
      const tooltip = ko
        ? '최초 실습 코드를 새 탭에서 엽니다(현재 편집기 수정 내용은 복사되지 않습니다).'
        : 'Opens the starter code in a new tab (edits in the inline editor are not copied).';
      if (newTabControl && newTabControl.tagName === 'A') {
        const existingLink = newTabControl as HTMLAnchorElement;
        existingLink.href = url;
        existingLink.textContent = label;
        existingLink.title = tooltip;
        return existingLink;
      }
      const shouldFocus = Boolean((options && options.preserveFocus) || d.activeElement === newTabControl);
      const link = d.createElement('a');
      link.href = url;
      link.target = '_blank';
      link.rel = 'noopener noreferrer';
      link.className = 'lab-new-tab';
      link.textContent = label;
      link.title = tooltip;
      if (newTabControl && typeof newTabControl.replaceWith === 'function') {
        newTabControl.replaceWith(link);
      } else {
        button.after(link);
      }
      newTabControl = link;
      if (shouldFocus && typeof link.focus === 'function') {
        link.focus();
      }
      return link;
    }

    function buildJumpBar(target: ExerciseTarget | null): HTMLDivElement {
      const bar = d.createElement('div');
      bar.className = 'lab-jump';

      const nameEl = d.createElement('code');
      nameEl.textContent = spec.firstTheorem;
      const sorryEl = d.createElement('code');
      sorryEl.textContent = 'sorry';
      const kbdFind = d.createElement('kbd');
      kbdFind.textContent = 'Ctrl/⌘+F';
      const kbdGoto = d.createElement('kbd');
      kbdGoto.textContent = 'Ctrl+G';

      const nodes: Array<Node | string> = [];
      if (ko) {
        nodes.push('첫 과제 위치: ', nameEl);
        if (target && target.theoremLine) {
          nodes.push(' (' + target.theoremLine + '행');
          if (target.sorryLine) {
            nodes.push(' · 첫 ', sorryEl, ' ' + target.sorryLine + '행');
          }
          nodes.push(')');
        }
        nodes.push(' — 편집기에서 ', kbdFind, '로 찾거나 ', kbdGoto, '로 이동하세요. ');
      } else {
        nodes.push('First exercise: ', nameEl);
        if (target && target.theoremLine) {
          nodes.push(' (line ' + target.theoremLine);
          if (target.sorryLine) {
            nodes.push(' · first ', sorryEl, ' line ' + target.sorryLine);
          }
          nodes.push(')');
        }
        nodes.push(' — press ', kbdFind, ' to find or ', kbdGoto, ' to jump. ');
      }

      const copyBtn = d.createElement('button');
      copyBtn.type = 'button';
      copyBtn.className = 'lab-copy-btn';
      const defaultCopy = ko ? '이름 복사' : 'Copy name';
      copyBtn.textContent = defaultCopy;
      copyBtn.addEventListener('click', async () => {
        const clip = typeof navigator !== 'undefined' && navigator.clipboard;
        if (clip && typeof clip.writeText === 'function') {
          try {
            await clip.writeText(spec.firstTheorem);
            copyBtn.textContent = ko ? '복사됨' : 'Copied';
            if (typeof setTimeout === 'function') {
              const t = setTimeout(() => {
                copyBtn.textContent = defaultCopy;
              }, 1800) as unknown as { unref?: () => void };
              if (t && typeof t.unref === 'function') t.unref();
            }
          } catch {
            // Clipboard access denied; keep the code name visible for manual copy.
          }
        }
      });
      nodes.push(copyBtn);
      bar.append(...nodes);
      return bar;
    }

    if (newTabControl && newTabControl.tagName === 'BUTTON') {
      const initialBtn = newTabControl as HTMLButtonElement;
      initialBtn.addEventListener('click', async () => {
        const opener: OpenLike | null =
          openImpl ||
          (typeof window !== 'undefined' && typeof window.open === 'function'
            ? (window.open.bind(window) as unknown as OpenLike)
            : null);
        const tab = opener ? opener('', '_blank') : null;
        if (tab) {
          try {
            tab.opener = null;
          } catch {
            // Ignore read-only opener implementations.
          }
        }
        const wasFocused = d.activeElement === newTabControl;
        initialBtn.disabled = true;
        lab.setAttribute('aria-busy', 'true');
        status.textContent = ko
          ? '새 탭에서 열 실습 파일을 불러오는 중…'
          : 'Preparing workbook for a new tab…';
        try {
          const { url, officialUrl, target } = await loadWorkbook();
          promoteNewTabLink(url, { preserveFocus: shouldRestoreFocus(wasFocused, newTabControl) });
          if (!editorPanel && !standaloneJump) {
            standaloneJump = buildJumpBar(target);
            lab.append(standaloneJump);
          }
          if (tab && tab.location) {
            tab.location.href = url;
            renderStatus('newtab', officialUrl, url);
          } else {
            renderStatus('popup-blocked', officialUrl, url);
          }
          lab.removeAttribute('aria-busy');
        } catch {
          if (tab && typeof tab.close === 'function') {
            try {
              tab.close();
            } catch {
              // Ignore close errors.
            }
          }
          lab.removeAttribute('aria-busy');
          if (newTabControl && newTabControl.tagName === 'BUTTON') {
            (newTabControl as HTMLButtonElement).disabled = false;
            if (
              shouldRestoreFocus(wasFocused, newTabControl) &&
              typeof newTabControl.focus === 'function'
            ) {
              newTabControl.focus();
            }
          }
          status.textContent = ko
            ? '실습 파일을 불러올 수 없습니다. 다시 시도하거나 실습 원본을 여세요.'
            : 'The browser editor could not load the workbook. Retry or open the workbook source.';
        }
      });
    }

    button.addEventListener('click', async () => {
      if (editorPanel) {
        editorPanel.hidden = !editorPanel.hidden;
        button.textContent = editorPanel.hidden
          ? ko
            ? '편집기 다시 열기'
            : 'Show editor'
          : ko
            ? '편집기 접기'
            : 'Hide editor';
        button.setAttribute('aria-expanded', String(!editorPanel.hidden));
        return;
      }

      const wasFocused = d.activeElement === button;
      button.disabled = true;
      lab.setAttribute('aria-busy', 'true');
      status.textContent = ko ? '실습 파일을 불러오는 중…' : 'Loading the workbook…';
      try {
        const { url, officialUrl, target } = await loadWorkbook();
        promoteNewTabLink(url);
        if (standaloneJump && typeof standaloneJump.remove === 'function') {
          standaloneJump.remove();
        }
        standaloneJump = null;

        editorPanel = d.createElement('div');
        editorPanel.id = 'workbook-editor';
        editorPanel.className = 'lab-editor-panel';

        const jumpBar = buildJumpBar(target);
        const frameWrap = d.createElement('div');
        frameWrap.className = 'lab-frame-wrap is-loading';
        frameWrap.dataset.state = 'loading';

        const loadingNote = d.createElement('p');
        loadingNote.className = 'lab-frame-loading';
        loadingNote.setAttribute('aria-live', 'polite');
        loadingNote.textContent = ko
          ? 'Lean 편집기를 불러오는 중입니다… (처음 연결 시 몇 초 걸릴 수 있습니다)'
          : 'Loading the Lean editor… (initial connection may take a few seconds)';

        const frame = d.createElement('iframe');
        frame.src = url;
        frame.title = ko
          ? 'Lean 증명 연습 편집기, ' + Number(sessionCode) + '장'
          : 'Interactive Lean proof workbook, Session ' + sessionCode;

        let settled = false;
        let slowTimer: ReturnType<typeof setTimeout> | null = null;
        if (typeof setTimeout === 'function') {
          slowTimer = setTimeout(() => {
            if (settled) return;
            frameWrap.dataset.state = 'slow';
            lab.removeAttribute('aria-busy');
            renderStatus('slow', officialUrl, url);
          }, IFRAME_SLOW_MS);
          const unrefable = slowTimer as unknown as { unref?: () => void };
          if (unrefable && typeof unrefable.unref === 'function') unrefable.unref();
        }

        frame.addEventListener('load', () => {
          settled = true;
          if (slowTimer !== null && typeof clearTimeout === 'function') clearTimeout(slowTimer);
          frameWrap.classList.remove('is-loading');
          frameWrap.dataset.state = 'loaded';
          loadingNote.hidden = true;
          lab.removeAttribute('aria-busy');
          renderStatus('ready', officialUrl, url);
        });

        frame.addEventListener('error', () => {
          settled = true;
          if (slowTimer !== null && typeof clearTimeout === 'function') clearTimeout(slowTimer);
          frameWrap.classList.remove('is-loading');
          frameWrap.dataset.state = 'error';
          loadingNote.hidden = true;
          lab.removeAttribute('aria-busy');
          renderStatus('error', officialUrl, url);
        });

        frameWrap.append(loadingNote, frame);
        editorPanel.append(jumpBar, frameWrap);
        lab.append(editorPanel);

        button.disabled = false;
        button.textContent = ko ? '편집기 접기' : 'Hide editor';
        button.setAttribute('aria-controls', editorPanel.id);
        button.setAttribute('aria-expanded', 'true');
        if (shouldRestoreFocus(wasFocused, button) && typeof button.focus === 'function') {
          button.focus();
        }
        if (hint) {
          hint.textContent = ko
            ? '‘초기 코드 새 탭 ↗’은 최초 코드를 열며 이 편집기에서 수정한 내용은 옮겨지지 않습니다.'
            : '“Starter code in new tab ↗” opens the initial code and does not copy edits from this editor.';
        }
        status.textContent = ko
          ? 'Lean 편집기를 불러오는 중입니다…'
          : 'Loading the Lean editor…';
      } catch {
        lab.removeAttribute('aria-busy');
        status.textContent = ko
          ? '실습 파일을 불러올 수 없습니다. 다시 시도하거나 실습 원본을 여세요.'
          : 'The browser editor could not load the workbook. Retry or open the workbook source.';
        button.disabled = false;
        if (shouldRestoreFocus(wasFocused, button) && typeof button.focus === 'function') {
          button.focus();
        }
      }
    });
  }

  const api = {
    LEAN_WEB_PROJECT,
    RAW_LAB_BASE,
    MODULE_DEPS,
    SESSIONS,
    resolveModules,
    sessionFiles,
    stripExpectedImports,
    assembleWorkbookSource,
    findExerciseTarget,
    workbookEditorUrl,
    initWorkbook,
  };

  if (typeof module !== 'undefined' && module.exports) {
    module.exports = api;
  }
  if (typeof document !== 'undefined' && typeof fetch !== 'undefined') {
    initWorkbook(document, fetch.bind(globalThis));
  }
})();
