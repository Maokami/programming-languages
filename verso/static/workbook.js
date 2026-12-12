// These pilot sheets use only Lean core and the workbook's pinned IMP modules.
(() => {
  const lab = document.querySelector('.lean-lab');
  if (!lab) return;
  const {session, revision, playgroundUrl, playgroundProject} = lab.dataset;
  const ko = document.documentElement.lang === 'ko';
  const firstTheorem = {'01': 'plusFour', '02': 'sequenceRun', '03': 'assignmentResult'}[session];
  const base = 'https://raw.githubusercontent.com/Maokami/pl-semantics-labs/' + revision + '/';
  const button = lab.querySelector('.lab-start');
  const status = lab.querySelector('.lab-status');
  button.hidden = false;
  const theorem = document.createElement('code');
  theorem.textContent = firstTheorem;
  lab.querySelector('.lab-instruction').replaceChildren(
    ko ? '' : 'Fill in the proof of ',
    theorem,
    ko
      ? '의 빈칸 증명을 직접 완성해 보세요 (본문 정리의 Playground는 완성된 증명을 바로 실행합니다).'
      : ' (theorem Playground buttons open completed proofs).'
  );

  function buildOfficialUrl(encodedSource) {
    return 'https://live.lean-lang.org/#project=lean-v4.35.0&code=' + encodedSource;
  }

  function buildPlaygroundUrl(encodedSource) {
    const customBase = (playgroundUrl || '').trim().replace(/\/+$/, '');
    if (customBase) {
      const project = encodeURIComponent((playgroundProject || 'PLBook').trim() || 'PLBook');
      return customBase + '/#project=' + project + '&code=' + encodedSource;
    }
    return buildOfficialUrl(encodedSource);
  }

  async function loadFile(path, expectedImport) {
    const response = await fetch(base + path);
    if (!response.ok) throw new Error(path);
    const text = await response.text();
    if (!expectedImport) return text;
    const firstLine = 'import ' + expectedImport + '\n';
    if (!text.startsWith(firstLine)) throw new Error('Unexpected workbook import');
    return text.slice(firstLine.length);
  }

  button.addEventListener('click', async () => {
    button.disabled = true;
    status.textContent = (ko ? '실습 파일을 불러오는 중…' : 'Loading the workbook…');
    try {
      const files = [loadFile('PLBook/IMP/Language.lean')];
      if (session === '01') files.push(loadFile('Labs/Evaluation.lean', 'PLBook.IMP.Language'));
      files.push(loadFile('Exercises/Session' + session + '.lean', session === '01' ? 'Labs.Evaluation' : 'PLBook.IMP.Language'));
      const source = '-- Workbook ' + session + ': find theorem ' + firstTheorem + ' below.\n' + (await Promise.all(files)).join('\n');
      const encoded = encodeURIComponent(source);
      const url = buildPlaygroundUrl(encoded);
      const officialUrl = buildOfficialUrl(encoded);
      const fullScreen = document.createElement('a');
      fullScreen.href = url;
      fullScreen.target = '_blank';
      fullScreen.rel = 'noopener noreferrer';
      fullScreen.className = 'lab-new-tab';
      fullScreen.textContent = (ko ? '새 탭 ↗' : 'New tab ↗');
      button.after(fullScreen);
      const frame = document.createElement('iframe');
      frame.src = url;
      frame.title = 'Interactive Lean workbook, Session ' + session;
      lab.append(frame);
      frame.id = 'workbook-editor';
      const toggle = document.createElement('button');
      toggle.type = 'button';
      toggle.className = 'lab-start';
      toggle.textContent = (ko ? '편집기 접기' : 'Hide editor');
      toggle.setAttribute('aria-controls', frame.id);
      toggle.setAttribute('aria-expanded', 'true');
      toggle.onclick = () => {
        frame.hidden = !frame.hidden;
        toggle.textContent = frame.hidden ? (ko ? '편집기 열기' : 'Open editor') : (ko ? '편집기 접기' : 'Hide editor');
        toggle.setAttribute('aria-expanded', String(!frame.hidden));
      };
      button.replaceWith(toggle);
      if (url !== officialUrl) {
        const fallback = document.createElement('a');
        fallback.href = officialUrl;
        fallback.target = '_blank';
        fallback.rel = 'noopener noreferrer';
        fallback.className = 'lab-fallback';
        fallback.textContent = (ko ? '공식 Lean Playground에서 열기 ↗' : 'open in official Lean Playground ↗');
        status.replaceChildren(
          ko ? '편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다. 연결이 지연되면 ' : 'Use the editor’s download option to keep your work. If the editor is slow to connect, ',
          fallback,
          ko ? '를 이용하세요.' : '.'
        );
      } else {
        status.textContent = (ko ? '편집기의 다운로드 기능으로 풀이를 저장할 수 있습니다.' : 'Use the editor’s download option to keep your work.');
      }
    } catch {
      status.textContent = (ko ? '실습 파일을 불러올 수 없습니다. 다시 시도하거나 실습 원본을 여세요.' : 'The browser editor could not load the workbook. Retry or open the workbook source.');
      button.disabled = false;
    }
  });
})();
