// Sessions 01-06 use only Lean core and the workbook's pinned IMP and Labs modules.
(() => {
  const LEAN_WEB_PROJECT = 'lean-v4.35.0';
  const RAW_LAB_BASE = 'https://raw.githubusercontent.com/Maokami/pl-semantics-labs/';

  const MODULE_DEPS = {
    'PLBook.IMP.Language': [],
    'Labs.Evaluation': ['PLBook.IMP.Language'],
    'Labs.Paths': ['PLBook.IMP.Language'],
    'Labs.Equivalence': ['PLBook.IMP.Language'],
  };

  const SESSIONS = {
    '01': { firstTheorem: 'plusFour', imports: ['Labs.Evaluation'] },
    '02': { firstTheorem: 'sequenceRun', imports: ['PLBook.IMP.Language'] },
    '03': { firstTheorem: 'assignmentResult', imports: ['PLBook.IMP.Language'] },
    '04': { firstTheorem: 'threeStepPath', imports: ['PLBook.IMP.Language'] },
    '05': { firstTheorem: 'stepInContext', imports: ['Labs.Paths'] },
    '06': { firstTheorem: 'equivalentProperties', imports: ['Labs.Equivalence'] },
  };

  function modulePath(name) {
    return name.replace(/\./g, '/') + '.lean';
  }

  function getSession(session) {
    return Object.hasOwn(SESSIONS, session) ? SESSIONS[session] : null;
  }

  function resolveModules(rootImports, depsMap = MODULE_DEPS) {
    const ordered = [];
    const seen = new Set();
    const visiting = new Set();
    function visit(name) {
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

  function sessionFiles(session) {
    const spec = getSession(session);
    if (!spec) throw new Error('Unknown workbook session: ' + session);
    const deps = resolveModules(spec.imports);
    return [
      ...deps.map(name => ({ path: modulePath(name), expectedImports: MODULE_DEPS[name] })),
      { path: 'Exercises/Session' + session + '.lean', expectedImports: spec.imports },
    ];
  }

  function stripExpectedImports(text, expectedImports) {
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

  async function assembleWorkbookSource(session, loadText) {
    const spec = getSession(session);
    if (!spec) throw new Error('Unknown workbook session: ' + session);
    const files = sessionFiles(session);
    const parts = await Promise.all(
      files.map(async ({ path, expectedImports }) => {
        const text = await loadText(path);
        return stripExpectedImports(text, expectedImports);
      })
    );
    return '-- Workbook ' + session + ': find theorem ' + spec.firstTheorem + ' below.\n' + parts.join('\n');
  }

  function workbookEditorUrl(source, options) {
    const encoded = encodeURIComponent(source);
    const customBase = (options && options.playgroundUrl || '').trim().replace(/\/+$/, '');
    if (customBase) {
      const project = encodeURIComponent((options && options.playgroundProject || 'PLBook').trim() || 'PLBook');
      return customBase + '/#project=' + project + '&code=' + encoded;
    }
    return 'https://live.lean-lang.org/#project=' + LEAN_WEB_PROJECT + '&code=' + encoded;
  }

  function initWorkbook(doc, fetchImpl) {
    if (!doc) return;
    const lab = doc.querySelector('.lean-lab');
    if (!lab) return;
    const { session, revision, playgroundUrl, playgroundProject } = lab.dataset;
    const spec = getSession(session);
    if (!spec || !revision) return;
    const ko = doc.documentElement.lang === 'ko';
    const base = RAW_LAB_BASE + revision + '/';
    const button = lab.querySelector('.lab-start');
    const status = lab.querySelector('.lab-status');
    button.hidden = false;
    const theorem = doc.createElement('code');
    theorem.textContent = spec.firstTheorem;
    lab.querySelector('.lab-instruction').replaceChildren(
      ko ? '' : 'Fill in the proof of ',
      theorem,
      ko
        ? '의 빈칸 증명을 직접 완성해 보세요 (본문 정리의 Playground는 완성된 증명을 바로 실행합니다).'
        : ' (theorem Playground buttons open completed proofs).'
    );

    async function loadText(path) {
      const response = await fetchImpl(base + path);
      if (!response.ok) throw new Error(path);
      return response.text();
    }

    button.addEventListener('click', async () => {
      button.disabled = true;
      status.textContent = (ko ? '실습 파일을 불러오는 중…' : 'Loading the workbook…');
      try {
        const source = await assembleWorkbookSource(session, loadText);
        const url = workbookEditorUrl(source, { playgroundUrl, playgroundProject });
        const officialUrl = workbookEditorUrl(source);
        const fullScreen = doc.createElement('a');
        fullScreen.href = url;
        fullScreen.target = '_blank';
        fullScreen.rel = 'noopener noreferrer';
        fullScreen.className = 'lab-new-tab';
        fullScreen.textContent = (ko ? '새 탭 ↗' : 'New tab ↗');
        button.after(fullScreen);
        const frame = doc.createElement('iframe');
        frame.src = url;
        frame.title = 'Interactive Lean workbook, Session ' + session;
        lab.append(frame);
        frame.id = 'workbook-editor';
        const toggle = doc.createElement('button');
        toggle.type = 'button';
        toggle.className = 'lab-start';
        toggle.textContent = (ko ? '편집기 접기' : 'Hide editor');
        toggle.setAttribute('aria-controls', frame.id);
        toggle.setAttribute('aria-expanded', 'true');
        toggle.onclick = () => {
          frame.hidden = !frame.hidden;
          toggle.textContent = frame.hidden
            ? (ko ? '편집기 열기' : 'Open editor')
            : (ko ? '편집기 접기' : 'Hide editor');
          toggle.setAttribute('aria-expanded', String(!frame.hidden));
        };
        button.replaceWith(toggle);
        if (url !== officialUrl) {
          const fallback = doc.createElement('a');
          fallback.href = officialUrl;
          fallback.target = '_blank';
          fallback.rel = 'noopener noreferrer';
          fallback.className = 'lab-fallback';
          fallback.textContent = (ko ? '공식 Lean Playground에서 열기 ↗' : 'open in official Lean Playground ↗');
          status.replaceChildren(
            ko
              ? '편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다. 연결이 지연되면 '
              : 'Use the editor’s download option to keep your work. If the editor is slow to connect, ',
            fallback,
            ko ? '를 이용하세요.' : '.'
          );
        } else {
          status.textContent = (ko
            ? '편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다.'
            : 'Use the editor’s download option to keep your work.');
        }
      } catch {
        status.textContent = (ko
          ? '실습 파일을 불러올 수 없습니다. 다시 시도하거나 실습 원본을 여세요.'
          : 'The browser editor could not load the workbook. Retry or open the workbook source.');
        button.disabled = false;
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
