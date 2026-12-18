(() => {
  const panel = document.querySelector('main .study');
  if (!panel) return;
  const {session, thread, revision, intakeEndpoint} = panel.dataset;
  const chapterSlug = panel.dataset.slug || ('chapter-' + session);
  const korean = document.documentElement.lang === 'ko';
  const t = (en, ko) => korean ? ko : en;
  const edition = korean ? 'ko/' : '';
  const main = panel.closest('main');
  const url = new URL(location.href);
  const headings = [...main.querySelectorAll('h1[id],h2[id],h3[id]')].filter(h => !panel.contains(h));
  const title = h => h.textContent.replace(/🔗/g, '').trim();
  const tag = panel.dataset.tag || ('Session ' + session);
  const repo = 'https://github.com/Maokami/programming-languages';
  const link = (text, href) => Object.assign(document.createElement('a'), {textContent: text, href});
  function sectionAt(node) {
    return headings.filter(h => h.contains(node) || (h.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING)).pop() || headings[0];
  }
  const comments = panel.querySelector('.comments');
  const api = 'https://api.github.com/repos/Maokami/programming-languages/discussions';
  const requested = url.searchParams.get('question');
  function discussionURL(number) {
    const dest = new URL(location.pathname, location.href);
    if (number) dest.searchParams.set('question', number);
    dest.hash = 'chapter-discussion';
    return dest.href;
  }
  function belongsToChapter(item) {
    const location = /\n\nSession: (\d{2})\n\nEdition: (?:en|ko)\n\nRevision: [a-f0-9]{40}\n\nKind: (?:question|correction)(?:\n\nCredit: [^\n]+)?\n\n<!-- reader-intake: [\w-]{43} -->$/.exec(item.body || '');
    if (location) return location[1] === session;
    const field = /^Session:\s*(\d{1,2})\s*$/im.exec(item.body || '');
    if (field) return Number(field[1]) === Number(session);
    const chapter = '/' + chapterSlug + '/';
    const roots = ['https://maokami.github.io/programming-languages', 'https://maokami.github.io/pl-semantics-seminar'];
    return item.title.startsWith('[' + tag + ']') || roots.some(root =>
      [root + chapter, root + '/ko' + chapter].some(url => (item.body || '').includes(url)));
  }
  function isChapterQuestion(q) {
    return q.category?.slug === 'q-a' && belongsToChapter(q);
  }
  function questionTitle(q) {
    return q.title.startsWith('[' + tag + ']') ? q.title.slice(tag.length + 2).trim() || q.title : q.title;
  }
  const feed = panel.querySelector('.question-feed');
  const refresh = panel.querySelector('.refresh-questions');
  let listRequest = 0;
  async function loadQuestions() {
    const request = ++listRequest;
    refresh.hidden = false;
    refresh.disabled = true;
    feed.setAttribute('aria-busy', 'true');
    if (!feed.textContent) feed.textContent = t('Loading recent questions…', '질문을 불러오는 중…');
    try {
      const questions = [];
      for (let page = 1; questions.length < 6; page++) {
        const response = await fetch(api + '?per_page=100&sort=updated&direction=desc&page=' + page);
        if (!response.ok) throw new Error();
        const discussions = await response.json();
        if (request !== listRequest) return;
        questions.push(...discussions.filter(q => isChapterQuestion(q) && (q.state === 'open' || q.answer_chosen_at)));
        if (discussions.length < 100) break;
      }
      const list = document.createElement('ul');
      for (const q of questions.slice(0, 6)) {
        const li = document.createElement('li');
        const status = document.createElement('small');
        status.textContent = q.answer_chosen_at ? t('Answered', '답변 완료') : korean ? '답글 ' + q.comments + '개' : q.comments === 1 ? '1 reply' : q.comments + ' replies';
        li.append(link(questionTitle(q), discussionURL(q.number)), ' ', status);
        list.append(li);
      }
      if (list.children.length) feed.replaceChildren(list);
      else feed.textContent = t('No open or answered questions for this chapter yet.', '아직 질문이 없습니다.');
    } catch {
      if (request === listRequest) feed.textContent = t('Recent questions could not be loaded. Try Refresh or open All chapter questions.', '질문을 불러올 수 없습니다. 새로고침하거나 GitHub에서 확인하세요.');
    } finally {
      if (request === listRequest) {
        refresh.disabled = false;
        feed.setAttribute('aria-busy', 'false');
      }
    }
  }
  const correctionFeed = panel.querySelector('.correction-feed');
  let correctionRequest = 0;
  async function loadCorrections() {
    if (!correctionFeed) return;
    const request = ++correctionRequest;
    correctionFeed.setAttribute('aria-busy', 'true');
    if (!correctionFeed.textContent) correctionFeed.textContent = t('Loading feedback…', '의견 기록을 불러오는 중…');
    try {
      const items = [];
      for (let page = 1; items.length < 6; page++) {
        const response = await fetch('https://api.github.com/repos/Maokami/programming-languages/issues?state=all&labels=textbook%20feedback&sort=updated&direction=desc&per_page=100&page=' + page);
        if (!response.ok) throw new Error();
        const issues = await response.json();
        if (request !== correctionRequest) return;
        items.push(...issues.filter(item => !item.pull_request && belongsToChapter(item)
          && !panel.querySelector('[data-review-source="issues/' + item.number + '"]')));
        if (issues.length < 100) break;
      }
      const list = document.createElement('ul');
      for (const issue of items.slice(0, 6)) {
        const row = document.createElement('li');
        const status = document.createElement('small');
        status.textContent = issue.state === 'open' ? (korean ? '검토 중' : 'Open')
          : issue.state_reason === 'not_planned' ? (korean ? '종료 · 결정 보기' : 'Closed · see decision') : (korean ? '종료' : 'Closed');
        row.append(link(questionTitle(issue), issue.html_url), ' ', status);
        list.append(row);
      }
      if (list.children.length) correctionFeed.replaceChildren(list);
      else correctionFeed.textContent = panel.querySelector('.published-reviews') ? ''
        : korean ? '아직 의견 기록이 없습니다.' : 'No feedback yet.';
    } catch {
      if (request === correctionRequest) correctionFeed.textContent = t('Feedback could not be loaded. Open All chapter feedback to check on GitHub.', '의견 기록을 불러올 수 없습니다. GitHub에서 확인하세요.');
    } finally {
      if (request === correctionRequest) correctionFeed.setAttribute('aria-busy', 'false');
    }
  }
  const history = panel.querySelector('.feedback-progress');
  history.addEventListener('toggle', () => {
    if (history.open && !correctionRequest) loadCorrections();
  });
  refresh.onclick = loadQuestions;

  // Returning from GitHub can leave the same document alive, including in the back/forward cache.
  let away = false;
  function resume() {
    if (!away || document.hidden) return;
    away = false;
    if (discussion.open && listRequest) loadQuestions();
    if (history.open && correctionRequest) loadCorrections();
  }
  window.addEventListener('blur', () => { away = true; });
  window.addEventListener('focus', resume);
  document.addEventListener('visibilitychange', () => { if (document.hidden) away = true; else resume(); });
  window.addEventListener('pageshow', event => { if (event.persisted) { away = true; resume(); } });


  async function loadComments() {
    const help = comments.querySelector('.discussion-help');
    let number = thread, category = 'General', categoryId = 'DIC_kwDOV5jDy84DMBZ9';
    if (requested !== null) {
      const back = link(t('Back to chapter discussion', '장 토론으로'), discussionURL());
      try {
        if (!/^[1-9]\d{0,9}$/.test(requested)) throw new Error();
        const response = await fetch(api + '/' + requested + '?_=' + Date.now(), {cache:'no-store'});
        if (!response.ok) throw new Error();
        const q = await response.json();
        if (!isChapterQuestion(q)) throw new Error();
        number = String(q.number);
        category = q.category.name;
        categoryId = q.category.node_id;
        comments.querySelector('h3').textContent = questionTitle(q);
        const body = document.createElement('blockquote');
        body.className = 'question-body';
        studyMath.render(body, q.body || '', true);
        help.before(body);
        help.replaceChildren(back, ' · ', link(t('View question on GitHub ↗', 'GitHub에서 질문 보기'), q.html_url),
          t(' · Sign in with GitHub to reply here.', ' · GitHub 계정으로 로그인하면 답글을 쓸 수 있습니다.'));
      } catch {
        help.replaceChildren(t('This question could not be loaded for this chapter. ', '이 장의 질문을 불러올 수 없습니다. '), back);
        return;
      }
    }
    const s = document.createElement('script');
    s.src = 'https://giscus.app/client.js'; s.crossOrigin = 'anonymous'; s.async = true;
    Object.assign(s.dataset, {repo:'Maokami/programming-languages', repoId:'R_kgDOV5jDyw',
      category, categoryId, mapping:number ? 'number' : 'specific',
      term:number || tag + ' · ' + (panel.dataset.englishTitle || title(headings[0])), strict:'1', reactionsEnabled:'0',
      inputPosition:'top',theme:'light',lang:korean ? 'ko' : 'en'});
    s.onerror = () => help.append(t(' The embedded comments could not load. Use the GitHub link above.', ' 댓글창을 불러올 수 없습니다. 위의 GitHub 링크를 이용하세요.'));
    comments.querySelector('.giscus').append(s);
  }
  const discussion = panel.querySelector('.discussion-panel');
  if (requested !== null) discussion.open = true;
  let commentsStarted = false;
  function showDiscussion() {
    if (!discussion.open) return;
    if (!listRequest) loadQuestions();
    if (!commentsStarted) {
      commentsStarted = true;
      loadComments();
    }
  }
  discussion.addEventListener('toggle', showDiscussion);
  showDiscussion();

  const key = 'pl-study-notes:' + edition + session;
  const saved = panel.querySelector('.saved div');
  let notes = [];
  try { notes = JSON.parse(localStorage.getItem(key)) || []; } catch {}
  function persist(next) {
    try { localStorage.setItem(key, JSON.stringify(next)); notes = next; draw(); return true; }
    catch { announce(t('This browser could not save the reading note.', '이 브라우저에서 문단을 저장하지 못했습니다.')); return false; }
  }
  function draw() {
    saved.replaceChildren();
    const details = saved.closest('details');
    details.hidden = !notes.length;
    details.querySelector('summary').textContent = t('Saved on this device (', '이 기기에 저장한 문단 (') + notes.length + ')';
    if (!notes.length) saved.textContent = t('Select a passage to save it on this device.', '이 기기에 저장할 문단을 선택하세요.');
    for (const [i, note] of notes.entries()) {
      const row = document.createElement('p');
      const remove = Object.assign(document.createElement('button'), {textContent: t('Remove', '삭제'), type: 'button'});
      remove.onclick = () => persist(notes.filter((_, j) => j !== i));
      const u = new URL(url); u.hash = note.passage || note.id;
      row.append(link(note.quote, u.href), ' ', remove); saved.append(row);
    }
  }
  draw();
  const menu = document.createElement('div');
  menu.className = 'study-selection';
  menu.hidden = true;
  menu.setAttribute('role', 'group');
  menu.setAttribute('aria-label', t('Share selected passage', '선택한 문단 공유'));
  const button = label => Object.assign(document.createElement('button'), {type:'button', textContent:label});
  const copy = link(korean ? '문단 링크 복사' : 'Copy passage link', '#');
  const compose = label => intakeEndpoint ? button(label) : link(label, '#');
  const ask = compose(t('Ask a question', '질문하기'));
  const propose = compose(t('Suggest a correction', '정정 제안'));
  const discuss = button(korean ? '장 토론에 인용할 문장 복사' : 'Copy quote for chapter discussion');
  const save = button(korean ? '이 기기에 저장' : 'Save on this device');
  const close = button(korean ? '닫기' : 'Close');
  menu.append(copy, ask, propose, discuss, save, close);
  const status = document.createElement('div');
  status.className = 'passage-status';
  status.setAttribute('role', 'status');
  document.body.append(menu, status);
  let selected, trigger, timer;
  function announce(text) {
    clearTimeout(timer);
    status.textContent = text;
    timer = setTimeout(() => { status.textContent = ''; }, 5500);
  }
  async function write(text) {
    try { await navigator.clipboard.writeText(text); return true; }
    catch { return window.prompt(t('Copy the text below, then choose OK.', '아래 내용을 복사한 뒤 확인을 누르세요.'), text) !== null; }
  }
  function hide() {
    menu.hidden = true;
    if (trigger?.isConnected) trigger.focus({preventScroll:true});
    trigger = null;
  }
  copy.onclick = async event => {
    event.preventDefault();
    if (await write(copy.href)) { hide(); announce(t('Passage link copied.', '문단 링크를 복사했습니다.')); }
  };
  discuss.onclick = async () => {
    const text = markdownQuote(selected.quote) + '\n\n[' + tag + ' · passage](' + copy.href + ')';
    if (!await write(text)) return;
    hide();
    if (requested !== null) { location.assign(discussionURL()); return; }
    discussion.open = true;
    comments.focus({preventScroll:true});
    comments.scrollIntoView({block:'center'});
    announce(t('Quote and link copied. Paste them into your chapter comment.', '인용문과 링크를 복사했습니다. 장 토론의 댓글에 붙여 넣으세요.'));
  };
  for (const [control, mode] of [[ask, 'question'], [propose, 'correction']]) {
    control.onclick = event => {
      event.preventDefault();
      hide();
      panel.dispatchEvent(new CustomEvent('compose', {detail:{mode, selected}}));
    };
  }
  save.onclick = () => {
    const exists = notes.some(note => note.passage === selected.passage && note.quote === selected.quote);
    if (!exists && !persist([...notes, selected])) return;
    hide();
    announce(exists ? t('Already saved on this device.', '이미 이 기기에 저장한 문단입니다.') : t('Passage saved on this device.', '이 기기에 문단을 저장했습니다.'));
  };
  close.onclick = hide;
  const markdownQuote = text => text.split('\n').map(line => '> ' + line).join('\n');

  function choose(block, quote) {
    status.textContent = '';
    const h = sectionAt(block);
    selected = {id:h.id, passage:block.id, quote};
    const u = new URL('https://maokami.github.io/programming-languages/' + edition + chapterSlug + '/');
    u.hash = block.id;
    copy.href = u.href;
    if (!intakeEndpoint) {
      const context = markdownQuote(quote) + '\n\n' + u.href + '\nRevision: ' + revision;
      const draft = (path, fields) => repo + path + '?' + new URLSearchParams({
        ...fields, title:'[' + tag + '] ', body:context,
      });
      ask.href = draft('/discussions/new', {category:'q-a'});
      propose.href = draft('/issues/new', {template:'correction.md'});
    }
    menu.hidden = false;
  }
  function blockOf(node) {
    return (node.nodeType === Node.ELEMENT_NODE ? node : node.parentElement)?.closest('[data-passage]');
  }
  function quoteOf(fragment) {
    // KaTeX renders both visual and accessible copies of a formula.
    for (const math of fragment.querySelectorAll('.katex')) {
      const tex = math.querySelector('annotation')?.textContent;
      if (tex) math.replaceWith('$' + tex + '$');
    }
    for (const br of fragment.querySelectorAll('br')) br.replaceWith('\n');
    for (const block of fragment.querySelectorAll('p,pre,li')) block.append('\n');
    return fragment.textContent.trim();
  }
  function selectionChanged() {
    const sel = getSelection();
    if (!sel.rangeCount || sel.isCollapsed) {
      if (!trigger && !menu.matches(':focus-within,:hover')) menu.hidden = true;
      return;
    }
    const range = sel.getRangeAt(0).cloneRange();
    // A selection ending inside KaTeX's visual tree still quotes the whole formula.
    const formulaAt = node => (node.nodeType === Node.ELEMENT_NODE ? node : node.parentElement)?.closest('.katex');
    const firstMath = formulaAt(range.startContainer), lastMath = formulaAt(range.endContainer);
    if (firstMath) range.setStartBefore(firstMath);
    if (lastMath) range.setEndAfter(lastMath);
    const block = blockOf(range.startContainer);
    if (!block || !blockOf(range.endContainer)) {
      if (!trigger) menu.hidden = true;
      return;
    }
    const quote = quoteOf(range.cloneContents());
    if (quote) { trigger = null; choose(block, quote); }
  }
  document.addEventListener('selectionchange', selectionChanged);

  // A picker works with a tap or keyboard when dragging over typeset math is difficult.
  const picker = panel.querySelector('.passage-picker');
  const blocks = [...main.querySelectorAll('[data-passage]')];
  let picking = false;
  function stopPicking() {
    picking = false;
    main.classList.remove('picking-passage');
    for (const block of blocks) block.removeAttribute('tabindex');
  }
  picker.onclick = () => {
    picking = true;
    main.classList.add('picking-passage');
    for (const block of blocks) block.tabIndex = 0;
    blocks[0].focus();
    announce(t('Choose a passage. Use Tab and Enter, or tap a paragraph. Escape cancels.', '문단을 누르거나 Tab으로 이동해 Enter를 누르세요. Esc로 취소합니다.'));
  };
  function pick(event) {
    if (!picking || (event.type === 'keydown' && event.key !== 'Enter' && event.key !== ' ')) return;
    const block = blockOf(event.target);
    if (!block) return;
    event.preventDefault();
    stopPicking();
    block.tabIndex = -1;
    trigger = block;
    choose(block, quoteOf(block.cloneNode(true)));
    copy.focus({preventScroll:true});
  }
  main.addEventListener('click', pick, true);
  main.addEventListener('keydown', pick);
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') {
      if (picking) { stopPicking(); status.textContent = ''; picker.focus(); }
      if (!menu.hidden) hide();
    }
  });

})();
