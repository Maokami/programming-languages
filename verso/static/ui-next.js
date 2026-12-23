// Reader controls live outside the addressable manuscript.
(() => {
  const root = document.documentElement;
  const main = document.querySelector('main');
  const editions = main?.querySelector('.edition-switch');
  if (!editions || main.querySelector('.reader-tools')) return;
  const ko = root.lang === 'ko';
  const lang = ko ? 'ko' : 'en';
  const t = (en, kr) => ko ? kr : en;
  const unit = main.querySelector('.study')?.dataset.slug;
  const element = (tag, textContent = '', className = '') =>
    Object.assign(document.createElement(tag), {textContent, className});
  const button = (text, className) => element('button', text, className);
  const tools = element('div', '', 'reader-tools');
  editions.after(tools);
  function read(key) {
    try { return JSON.parse(localStorage.getItem('pl-reader:' + key)); } catch { return null; }
  }
  function save(key, value) {
    try { localStorage.setItem('pl-reader:' + key, JSON.stringify(value)); return true; }
    catch { return false; }
  }
  function themeControl() {
    const modes = ['system', 'light', 'dark'];
    const labels = [t('System', '시스템'), t('Light', '라이트'), t('Dark', '다크')];
    const toggle = button('', 'reader-theme');
    const dark = matchMedia('(prefers-color-scheme: dark)');
    const forced = matchMedia('(forced-colors: active)');
    let mode = read('theme');
    if (!modes.includes(mode)) mode = 'system';
    function apply() {
      const enabled = !forced.matches && (mode === 'dark' || (mode === 'system' && dark.matches));
      root.toggleAttribute('data-textbook-dark', enabled);
      toggle.textContent = t('Theme · ', '테마 · ') + labels[modes.indexOf(mode)];
      toggle.title = t('Switch to ', '다음 테마 · ') + labels[(modes.indexOf(mode) + 1) % modes.length];
      document.querySelector('.giscus-frame')?.contentWindow?.postMessage(
        {giscus: {setConfig: {theme: enabled ? 'dark' : 'light'}}}, 'https://giscus.app');
    }
    toggle.onclick = () => {
      mode = modes[(modes.indexOf(mode) + 1) % modes.length];
      save('theme', mode);
      apply();
    };
    dark.addEventListener('change', apply);
    forced.addEventListener('change', apply);
    tools.append(toggle);
    apply();
  }

  function commandPalette() {
    const launch = button(t('Search ⌘K', '검색 ⌘K'), 'command-launch');
    launch.setAttribute('aria-keyshortcuts', 'Control+k Meta+k');
    launch.setAttribute('aria-haspopup', 'dialog');
    tools.append(launch);
    const dialog = element('dialog', '', 'command-palette');
    const title = t('Search chapters, terms, results and Lean', '장·절, 용어, 정의·정리, Lean 검색');
    dialog.setAttribute('aria-label', title);
    const input = element('input');
    input.type = 'search';
    input.placeholder = title;
    input.setAttribute('aria-label', title);
    input.setAttribute('role', 'combobox');
    input.setAttribute('aria-controls', 'command-results');
    input.setAttribute('aria-expanded', 'true');
    const close = button(t('Close', '닫기'));
    close.onclick = () => dialog.close();
    const list = element('div');
    list.id = 'command-results';
    list.setAttribute('role', 'listbox');
    const status = element('div');
    status.setAttribute('role', 'status');
    dialog.append(input, close, status, list);
    document.body.append(dialog);
    const normalize = text => text.normalize().toLowerCase().replace(/\s+/g, ' ').trim();
    const kinds = {section:t('Section', '절'), term:t('Term', '용어'), result:t('Result', '정의·정리'), lean:'Lean'};
    let rows, current, previous;
    function select(index) {
      if (!list.children.length) return;
      current = (index + list.children.length) % list.children.length;
      const active = list.children[current];
      for (const item of list.children) item.setAttribute('aria-selected', String(item === active));
      input.setAttribute('aria-activedescendant', active.id);
      active.scrollIntoView({block:'nearest'});
    }
    function search() {
      if (!rows) return;
      const query = normalize(input.value);
      const words = query.split(' ');
      const found = rows.filter(row => words.every(word => row.text.includes(word)));
      const rank = row => row.number === query || row.names.includes(query) ? 0 :
        row.names.some(name => name.startsWith(query)) ? 1 : 2;
      found.sort((a, b) => rank(a) - rank(b));
      list.replaceChildren();
      input.removeAttribute('aria-activedescendant');
      status.textContent = found.length ? '' : t('No matches', '검색 결과가 없습니다');
      for (const row of found.slice(0, 30)) {
        const item = element('a', kinds[row.kind] + ' · ' + (row[lang] || row.en));
        item.href = (ko && row.ko && row.kind !== 'lean' ? 'ko/' : '') + row.href;
        item.id = 'command-' + list.children.length;
        item.tabIndex = -1;
        item.setAttribute('role', 'option');
        item.onclick = () => dialog.close();
        list.append(item);
      }
      select(0);
    }
    // Dismissing a transient control hides the focused button. Keep its
    // manuscript trigger before the layer clears its active state.
    function returnTarget(active) {
      if (active.closest('.passage-actions')) {
        const passage = main.querySelector('.passage-active');
        if (passage && !passage.hasAttribute('tabindex')) passage.tabIndex = -1;
        return passage;
      }
      if (active.closest('.term-popover')) return main.querySelector('.term-ref[aria-expanded=true]');
      if (active.closest('.reader-note-card')) return active.closest('.reader-notes').querySelector('.reader-note-marker');
      return active;
    }
    async function open() {
      if (document.querySelector('dialog[open]')) return;
      previous = returnTarget(document.activeElement);
      document.dispatchEvent(new Event('reader-dismiss'));
      dialog.showModal();
      input.focus();
      input.select();
      if (rows) return;
      status.textContent = t('Loading…', '불러오는 중…');
      try {
        const response = await fetch('static/command-index.json');
        rows = (await response.json()).map(row => {
          const names = [row.en, row.ko].filter(Boolean).map(normalize);
          return {...row, names, text:names.join(' ')};
        });
        search();
      } catch {
        status.textContent = t('Index unavailable. Use the book search.', '색인을 불러올 수 없습니다. 기존 검색을 이용하세요.');
      }
    }
    launch.onclick = open;
    dialog.onclose = () => {
      if (dialog.open) return;
      (previous?.getClientRects().length && previous !== document.body ? previous : launch).focus({preventScroll:true});
    };
    input.oninput = search;
    dialog.onkeydown = event => {
      if (event.isComposing) return;
      if (event.key === 'Escape') dialog.close();
      else if (event.target !== input) return;
      else if (event.key === 'Enter') list.children[current]?.click();
      else if (event.key === 'ArrowDown') select(current + 1);
      else if (event.key === 'ArrowUp') select(current - 1);
      else return;
      event.preventDefault();
    };
    document.addEventListener('keydown', event => {
      if (event.defaultPrevented || event.isComposing || !(event.metaKey || event.ctrlKey) ||
          event.key.toLowerCase() !== 'k' || event.target.isContentEditable ||
          event.target.closest?.('input,textarea,select,.lean-lab,.monaco-editor,.cm-editor,dialog')) return;
      event.preventDefault();
      open();
    });
  }

  function readingPosition() {
    const key = 'recent:' + lang;
    const recent = read(key);
    if (!location.hash && recent?.edition === lang && /^(chapter-\d+|appendix-a\d)$/.test(recent.unit) &&
        (unit === recent.unit || main.querySelector('.titlepage'))) {
      const resume = element('a', t('Continue reading: §', '이어 읽기: §') + recent.title, 'reader-resume');
      resume.href = (ko ? 'ko/' : '') + recent.unit + '/index.html#' + encodeURIComponent(recent.sectionId);
      tools.after(resume);
    }
    if (!unit) return;
    const headings = [...main.querySelectorAll('h2[id],h3[id]')].filter(h => !h.closest('.study'));
    if (!headings.length) return;
    const label = t('On this page', '이 장의 절');
    const lane = element('nav', '', 'context-lane');
    lane.setAttribute('aria-label', label);
    lane.append(element('strong', label));
    const links = headings.map(h => {
      const link = element('a', h.textContent.replace(/🔗/g, '').trim(), h.localName);
      link.href = new URL('#' + h.id, location.href);
      lane.append(link);
      return link;
    });
    main.append(lane);
    let active, frame, lastSaved;
    function update() {
      frame = 0;
      const line = (document.querySelector('header')?.getBoundingClientRect().bottom || 0) + 32;
      let index = -1;
      headings.forEach((h, i) => {
        if (h.getClientRects().length && h.getBoundingClientRect().top <= line) index = i;
      });
      const next = links[Math.max(index, 0)];
      if (active !== next) {
        active?.removeAttribute('aria-current');
        active = next;
        active.setAttribute('aria-current', 'location');
        lane.scrollTop = active.offsetTop - lane.clientHeight / 2;
      }
      if (index >= 0 && active !== lastSaved) {
        save(key, {edition:lang, unit, sectionId:headings[index].id, title:active.textContent});
        lastSaved = active;
      }
    }
    function schedule() {
      if (!frame) frame = requestAnimationFrame(update);
    }
    if ('IntersectionObserver' in window) {
      const observer = new IntersectionObserver(schedule);
      headings.forEach(h => observer.observe(h));
    }
    window.addEventListener('scroll', schedule, {passive:true});
    window.addEventListener('resize', schedule);
    document.addEventListener('toggle', schedule, true);
    update();
  }

  function previews() {
    const card = element('aside', '', 'xref-preview');
    card.setAttribute('role', 'tooltip');
    card.id = 'xref-preview';
    card.hidden = true;
    document.body.append(card);
    const base = new URL('.', document.baseURI);
    let index, active, timer;
    function close() {
      clearTimeout(timer);
      active?.removeAttribute('aria-describedby');
      active = null;
      card.hidden = true;
    }
    function position() {
      if (card.hidden) return;
      const rect = active.getBoundingClientRect();
      card.style.left = Math.max(8, Math.min(rect.left, root.clientWidth - card.offsetWidth - 8)) + 'px';
      const above = rect.top - card.offsetHeight;
      card.style.top = Math.max(8, rect.bottom + card.offsetHeight < innerHeight ? rect.bottom : above) + 'px';
    }
    async function show(link, href) {
      index ??= fetch('static/xref-index.json').then(response => response.json()).catch(() => ({}));
      const entries = await index;
      if (active !== link || main.classList.contains('picking-passage')) return;
      let entry = entries[href];
      if (!entry) {
        const [page, section] = href.split('#');
        // A section number alone does not identify a numbered result.
        const result = link.textContent.match(
          /(?:Definition|Lemma|Theorem|Proposition|Corollary|Example|정의|보조정리|따름정리|정리|명제|예제?)\s+((?:A\.)?\d+(?:\.\d+)+)/i);
        const matches = Object.entries(entries).filter(([key, row]) =>
          key.startsWith(page + '#') && row.section === section && (!result || result[1] === row.number));
        if (matches.length !== 1) return;
        entry = matches[0][1];
      }
      document.dispatchEvent(new Event('reader-dismiss'));
      active = link;
      link.setAttribute('aria-describedby', card.id);
      const head = element('strong', entry.title);
      const body = element('div', entry.summary);
      card.replaceChildren(head, body);
      window.studyMath?.render(head, entry.title);
      window.studyMath?.render(body, entry.summary);
      card.hidden = false;
      position();
    }
    function enter(event) {
      const link = event.target.closest('a[href]');
      if (!link || event.defaultPrevented || main.classList.contains('picking-passage') ||
          !link.closest('[data-passage]') || !link.hash || !link.href.startsWith(base.href) ||
          link.contains(event.relatedTarget)) return;
      close();
      active = link;
      const href = link.href.slice(base.href.length).replace('/#', '/index.html#');
      timer = setTimeout(() => show(link, href), 200);
    }
    function leave() {
      clearTimeout(timer);
      if (card.hidden) close();
      else timer = setTimeout(close, 200);
    }
    main.addEventListener('mouseover', enter);
    main.addEventListener('focusin', enter);
    main.addEventListener('mouseout', event => {
      if (active?.contains(event.target) && !active.contains(event.relatedTarget)) leave();
    });
    main.addEventListener('focusout', event => { if (event.target === active) close(); });
    card.onmouseenter = () => clearTimeout(timer);
    card.onmouseleave = leave;
    document.addEventListener('reader-dismiss', close);
    document.addEventListener('click', close);
    document.addEventListener('keydown', event => {
      if (event.key !== 'Escape' || !active) return;
      if (!card.hidden) event.preventDefault();
      close();
    });
    window.addEventListener('resize', position);
    window.addEventListener('scroll', position, {passive:true});
  }

  function passageActions() {
    const panel = main.querySelector('.study');
    const start = button(t('Passage actions', '문단 도구'), 'passage-launch');
    tools.append(start);
    const bar = element('div', '', 'passage-actions');
    bar.hidden = true;
    bar.setAttribute('role', 'group');
    bar.setAttribute('aria-label', start.textContent);
    const ask = button(t('💬 Ask / correct', '💬 질문/정정'));
    const confused = button(t('🤔 Confused', '🤔 헷갈려요'));
    const copy = button('¶');
    copy.title = t('Copy passage link', '문단 링크 복사');
    copy.setAttribute('aria-label', copy.title);
    const hint = element('div');
    hint.setAttribute('role', 'status');
    bar.append(ask, confused, copy, hint);
    document.body.append(bar);
    let block, timer, key;
    function hide() {
      clearTimeout(timer);
      bar.hidden = true;
      block?.classList.remove('passage-active');
    }
    function position() {
      if (bar.hidden) return;
      const rect = block.getBoundingClientRect();
      if (rect.bottom < 0 || rect.top > innerHeight) return hide();
      bar.style.left = Math.max(6, Math.min(rect.right - bar.offsetWidth, root.clientWidth - bar.offsetWidth - 6)) + 'px';
      bar.style.top = (rect.top > bar.offsetHeight + 52 ? rect.top - bar.offsetHeight :
        Math.min(rect.bottom, innerHeight - bar.offsetHeight - 6)) + 'px';
    }
    function show(target) {
      if (!target || main.classList.contains('picking-passage') || !getSelection().isCollapsed ||
          document.querySelector('dialog[open],.study-selection:not([hidden]),.reader-note-card:not([hidden]),.term-popover:not([hidden]),.xref-preview:not([hidden])')) return;
      block?.classList.remove('passage-active');
      block = target;
      block.classList.add('passage-active');
      key = 'confused:' + lang + ':' + block.id;
      confused.setAttribute('aria-pressed', String(!!read(key)));
      hint.textContent = '';
      bar.hidden = false;
      position();
    }
    function later() {
      clearTimeout(timer);
      if (!bar.matches(':focus-within')) timer = setTimeout(hide, 250);
    }
    main.addEventListener('pointerover', event => {
      const target = event.target.closest('[data-passage]');
      if (!target || bar.matches(':focus-within') || event.pointerType === 'touch' ||
          target.contains(event.relatedTarget)) return;
      clearTimeout(timer);
      timer = setTimeout(() => show(target), 300);
    });
    main.addEventListener('pointerout', event => {
      const target = event.target.closest('[data-passage]');
      if (target && !target.contains(event.relatedTarget)) later();
    });
    main.addEventListener('focusin', event => {
      const target = event.target.closest('[data-passage]');
      if (target && !event.target.closest('a,button,.term-ref')) show(target);
      else hide();
    });
    main.addEventListener('focusout', event => {
      if (event.target === block && !bar.contains(event.relatedTarget)) hide();
    });
    bar.onpointerenter = () => clearTimeout(timer);
    bar.onpointerleave = later;
    bar.addEventListener('focusout', event => { if (!bar.contains(event.relatedTarget)) hide(); });
    start.onclick = () => {
      const first = [...main.querySelectorAll('[data-passage]')].find(p => p.getClientRects().length &&
        p.getBoundingClientRect().bottom > 56);
      first?.scrollIntoView({block:'nearest'});
      show(first);
      ask.focus({preventScroll:true});
    };
    bar.onkeydown = event => {
      if (!['ArrowUp', 'ArrowDown'].includes(event.key)) return;
      event.preventDefault();
      const blocks = [...main.querySelectorAll('[data-passage]')].filter(p => p.getClientRects().length);
      const next = blocks[blocks.indexOf(block) + (event.key === 'ArrowDown' ? 1 : -1)];
      if (!next) return;
      next.scrollIntoView({block:'center'});
      show(next);
    };
    document.addEventListener('keydown', event => {
      if (!event.defaultPrevented && event.key === 'Escape' && !bar.hidden) {
        event.preventDefault();
        if (bar.contains(document.activeElement)) {
          block.tabIndex = -1;
          block.focus({preventScroll:true});
        }
        hide();
      }
    });
    for (const [control, action] of [[ask, 'ask'], [copy, 'copy']]) {
      control.onclick = () => {
        hide();
        panel.dispatchEvent(new CustomEvent('passage-action', {detail:{block, action}}));
      };
    }
    confused.onclick = () => {
      const on = confused.getAttribute('aria-pressed') !== 'true';
      if (!save(key, on)) {
        hint.textContent = t('Device storage unavailable', '기기에 저장할 수 없습니다');
      } else {
        confused.setAttribute('aria-pressed', String(on));
        const term = block.querySelector('.term-ref') || block.closest('section')?.querySelector('.term-ref');
        hint.textContent = on ? t('Ask a question with 💬', '💬 질문 남기기') : '';
        if (on && term) {
          const review = element('a', t('Review · ', '복습 · ') + term.textContent);
          review.href = (ko ? 'ko/' : '') + 'glossary/index.html#term-' + term.dataset.termId;
          hint.replaceChildren(review);
        }
      }
      position();
    };
    document.addEventListener('selectionchange', () => { if (!getSelection().isCollapsed) hide(); });
    document.addEventListener('reader-dismiss', hide);
    window.addEventListener('scroll', position, {passive:true});
    window.addEventListener('resize', position);
  }

  commandPalette();
  themeControl();
  readingPosition();
  if (unit) {
    previews();
    passageActions();
    const print = button(t('Print', '인쇄'));
    print.onclick = () => window.print();
    const label = element('label');
    const expand = element('input', '', 'print-expand');
    expand.type = 'checkbox';
    label.append(expand, t('Include solutions & sources', '해답·출처 포함'));
    tools.append(print, label);
  }
})();
