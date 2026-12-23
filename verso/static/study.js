(() => {
  const panel = document.querySelector('main .study');
  if (!panel) return;
  const {session, thread} = panel.dataset;
  const chapterSlug = panel.dataset.slug || ('chapter-' + session);
  const korean = document.documentElement.lang === 'ko';
  const t = (en, ko) => korean ? ko : en;
  const edition = korean ? 'ko/' : '';
  const main = panel.closest('main');
  const url = new URL(location.href);
  url.searchParams.delete('question');
  url.searchParams.delete('note');
  const headings = [...main.querySelectorAll('h1[id],h2[id],h3[id]')].filter(h => !panel.contains(h));
  const title = h => h.textContent.replace(/🔗/g, '').trim();
  const tag = panel.dataset.tag || ('Session ' + session);
  const link = (text, href) => Object.assign(document.createElement('a'), {textContent: text, href});
  function sectionAt(node) {
    return headings.filter(h => h.contains(node) || (h.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING)).pop() || headings[0];
  }
  const discussion = panel.querySelector('.discussion-panel');
  const comments = panel.querySelector('.comments');
  function loadComments() {
    const help = comments.querySelector('.discussion-help');
    const number = thread;
    const s = document.createElement('script');
    s.src = 'https://giscus.app/client.js'; s.crossOrigin = 'anonymous'; s.async = true;
    Object.assign(s.dataset, {repo:'Maokami/programming-languages', repoId:'R_kgDOV5jDyw',
      category:'General', categoryId:'DIC_kwDOV5jDy84DMBZ9', mapping:number ? 'number' : 'specific',
      term:number || tag + ' · ' + (panel.dataset.englishTitle || title(headings[0])), strict:'1', reactionsEnabled:'0',
      inputPosition:'top',theme:document.documentElement.hasAttribute('data-textbook-dark') ? 'dark' : 'light',lang:korean ? 'ko' : 'en'});
    s.onerror = () => help.append(t(' The embedded comments could not load. Use the GitHub link above.', ' 댓글창을 불러올 수 없습니다. 위의 GitHub 링크를 이용하세요.'));
    comments.querySelector('.giscus').append(s);
  }
  let commentsStarted = false;
  function showDiscussion() {
    if (!discussion.open || document.documentElement.dataset.printExpand) return;
    if (!commentsStarted) {
      commentsStarted = true;
      loadComments();
    }
  }
  function revealChapterDiscussion() {
    if (location.hash !== '#chapter-discussion' || new URLSearchParams(location.search).has('question')) return;
    discussion.open = true;
    showDiscussion();
  }
  discussion.addEventListener('toggle', showDiscussion);
  showDiscussion();
  revealChapterDiscussion();
  window.addEventListener('hashchange', revealChapterDiscussion);
  document.addEventListener('click', event => {
    if (event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    // A link to the current fragment does not fire hashchange.
    const anchor = event.target.closest('a[href]');
    if (anchor?.href === location.href && (!anchor.target || anchor.target === '_self') &&
        !anchor.hasAttribute('download')) revealChapterDiscussion();
  });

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
  const ask = button(t('Ask a question', '질문 남기기'));
  const propose = button(t('Suggest a correction', '정정 제안'));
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
    discussion.open = true;
    const destination = document.getElementById('chapter-discussion');
    destination.focus({preventScroll:true});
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
  picker.hidden = false;
  const blocks = [...main.querySelectorAll('[data-passage]')];
  let picking = false;
  function stopPicking() {
    picking = false;
    main.classList.remove('picking-passage');
    for (const block of blocks) block.removeAttribute('tabindex');
  }
  panel.addEventListener('passage-action', event => {
    const {block, action} = event.detail;
    if (picking || !blocks.includes(block)) return;
    block.tabIndex = -1;
    trigger = block;
    choose(block, quoteOf(block.cloneNode(true)));
    if (action === 'copy') copy.click();
    else ask.focus({preventScroll:true});
  });
  picker.onclick = () => {
    document.dispatchEvent(new Event('reader-dismiss'));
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
    if (e.key === 'Escape' && !e.defaultPrevented && !document.querySelector('dialog[open]')) {
      if (picking) { stopPicking(); status.textContent = ''; picker.focus(); }
      if (!menu.hidden) hide();
    }
  });

})();
