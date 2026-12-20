// Verso links to directory indexes. Browsers require the filename on file: URLs.
if (location.protocol === 'file:') {
  document.addEventListener('DOMContentLoaded', () => {
    for (const link of document.querySelectorAll('a[href]')) {
      const url = new URL(link.href);
      if (url.protocol === 'file:' && url.pathname.endsWith('/')) {
        url.pathname += 'index.html';
        link.href = url.href;
      }
    }
  });
}

// Verso's mobile drawer uses a label and a hidden checkbox.
(() => {
  const toggle = document.getElementById('toggle-toc-click');
  const checkbox = document.getElementById('toggle-toc');
  if (!toggle || !checkbox) return;
  toggle.tabIndex = 0;
  toggle.setAttribute('role', 'button');
  toggle.setAttribute('aria-label', document.documentElement.lang === 'ko' ? '차례' : 'Table of contents');
  toggle.setAttribute('aria-controls', 'toc');
  const sync = () => toggle.setAttribute('aria-expanded', String(checkbox.checked));
  sync();
  checkbox.addEventListener('change', sync);
  toggle.addEventListener('keydown', event => {
    if (event.key === 'Enter' || event.key === ' ') {
      event.preventDefault();
      toggle.click();
    }
  });
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && checkbox.checked && toggle.getClientRects().length) {
      toggle.click();
      toggle.focus();
    }
  });
})();

// Keep the original sections, IDs and permalink links available to the table of contents.
(() => {
  const disclosures = [...document.querySelectorAll('.chapter-appendix, main .reading-detail')];
  const hasStudy = Boolean(document.querySelector('main .study'));
  if (!hasStudy && !disclosures.length) return;
  if (hasStudy) {
    const alternate = document.querySelector('a.edition-link');
    function updateAlternate() {
      if (!alternate || alternate.pathname.endsWith('/ko/index.html')) return;
      const url = new URL(alternate.href);
      const question = new URL(location.href).searchParams.get('question');
      if (question) url.searchParams.set('question', question);
      const passage = document.getElementById(location.hash.slice(1));
      url.hash = passage?.dataset.currentPassage || location.hash;
      alternate.href = url.href;
    }
    updateAlternate();
    window.addEventListener('hashchange', updateAlternate);
    const seminar = document.querySelector('[data-kind="seminar"]');
    for (const label of seminar?.querySelectorAll(':scope > p > strong:first-child') || []) {
      if (/·\s*\d+\s*(?:minutes?|분)\./i.test(label.textContent)) label.classList.add('agenda-label');
      else if (/^(?:Facilitator[’']s hint|진행자 힌트)/i.test(label.textContent)) label.parentElement.classList.add('facilitator-hint');
    }
  }
  function reveal(hash) {
    let id;
    try { id = decodeURIComponent(hash.slice(1)); } catch { return; }
    let target = document.getElementById(id);
    if (hasStudy && !target && globalThis.plHistoricalRedirects?.check()) return;
    if (hasStudy && target?.dataset.currentPassage) {
      const current = new URL(location.href);
      current.hash = target.dataset.currentPassage;
      location.replace(current.href);
      return;
    }
    if (hasStudy && !target && id.includes('-p-')) {
      const section = document.getElementById(id.split('-p-')[0]);
      if (section) {
        target = section;
        let notice = document.querySelector('.passage-moved');
        if (!notice) {
          notice = document.createElement('p');
          notice.className = 'passage-moved';
          notice.setAttribute('role', 'status');
        }
        notice.textContent = document.documentElement.lang === 'ko'
          ? '문단이 변경되어 해당 절의 처음으로 이동했습니다.'
          : 'This passage has changed. The link opens its section.';
        section.after(notice);
        section.scrollIntoView();
      }
    }
    if (target?.closest('details')) {
      for (let details = target.closest('details'); details; details = details.parentElement.closest('details')) {
        details.open = true;
      }
      target.scrollIntoView();
    }
  }
  reveal(location.hash);
  window.addEventListener('hashchange', () => reveal(location.hash));
  document.addEventListener('click', event => {
    const a = event.target.closest('a[href]');
    if (!a) return;
    const url = new URL(a.href);
    if (url.pathname === location.pathname && url.origin === location.origin && url.hash === location.hash) reveal(url.hash);
  });
  let closed = [];
  window.addEventListener('beforeprint', () => {
    closed = disclosures.filter(d => !d.open);
    closed.forEach(d => { d.open = true; });
  });
  window.addEventListener('afterprint', () => closed.forEach(d => { d.open = false; }));
})();

// Side-margin open reader question notes (desktop right rail, mobile inline card).
(() => {
  const noteBlocks = [...document.querySelectorAll('main .reader-notes[data-notes-for]')];
  if (!noteBlocks.length) return;
  const main = document.querySelector('main');
  const container = main?.querySelector('.content-wrapper') || main;
  if (!main || !container) return;

  main.dataset.readerNotesReady = 'true';

  const isKo = document.documentElement.lang === 'ko';
  const timeFmt = typeof Intl !== 'undefined'
    ? new Intl.DateTimeFormat(isKo ? 'ko-KR' : 'en-US', {
        year: 'numeric', month: '2-digit', day: '2-digit',
        hour: '2-digit', minute: '2-digit', hour12: false,
      })
    : null;
  for (const el of document.querySelectorAll('main .reader-notes time.reader-note-time[datetime]')) {
    const dt = new Date(el.getAttribute('datetime'));
    if (timeFmt && !Number.isNaN(dt.getTime())) el.textContent = timeFmt.format(dt);
  }

  const entries = noteBlocks.map(block => {
    const anchor = block.dataset.notesFor;
    const target = anchor ? document.getElementById(anchor) : null;
    const marker = block.querySelector('.reader-note-marker');
    const card = block.querySelector('.reader-note-card');
    const closeBtn = block.querySelector('.reader-note-close');
    return { block, target, marker, card, closeBtn };
  }).filter(e => e.marker && e.card);

  // Server HTML renders cards open for no-JS readability; collapse them on JS startup.
  for (const entry of entries) {
    entry.card.hidden = true;
    entry.marker.setAttribute('aria-expanded', 'false');
  }

  let active = null;

  function setOpen(entry, open, { restoreFocus = false } = {}) {
    if (open && active && active !== entry) setOpen(active, false);
    entry.card.hidden = !open;
    entry.marker.setAttribute('aria-expanded', String(open));
    entry.block.classList.toggle('is-open', open);
    entry.target?.classList.toggle('reader-note-target-active', open);
    if (open) {
      active = entry;
    } else if (active === entry) {
      active = null;
      if (restoreFocus) entry.marker.focus();
    }
  }

  for (const entry of entries) {
    entry.marker.addEventListener('click', () => {
      const willOpen = entry.marker.getAttribute('aria-expanded') !== 'true';
      setOpen(entry, willOpen);
    });
    entry.closeBtn?.addEventListener('click', () => {
      setOpen(entry, false, { restoreFocus: true });
    });
  }

  document.addEventListener('keydown', event => {
    if (event.key !== 'Escape' || event.defaultPrevented || !active) return;
    if (document.querySelector('dialog[open]')) return;
    const focusInside = active.block.contains(document.activeElement);
    setOpen(active, false, { restoreFocus: focusInside });
    event.preventDefault();
  });

  document.addEventListener('click', event => {
    if (!active || !active.block.classList.contains('is-side')) return;
    if (active.block.contains(event.target)) return;
    setOpen(active, false);
  });

  const wideQuery = window.matchMedia('(min-width: 1120px)');

  function layout() {
    const side = wideQuery.matches && main.getBoundingClientRect().width >= 760;
    main.classList.toggle('reader-notes-side', side);
    const containerRect = container.getBoundingClientRect();
    let prevBottom = -Infinity;
    for (const entry of entries) {
      if (!side) {
        entry.block.classList.remove('is-side');
        entry.block.style.removeProperty('--note-top');
        entry.block.hidden = false;
        continue;
      }
      if (!entry.target || entry.target.getClientRects().length === 0) {
        if (active === entry) setOpen(entry, false);
        entry.block.hidden = true;
        continue;
      }
      entry.block.hidden = false;
      entry.block.classList.add('is-side');
      const targetTop = Math.max(0, entry.target.getBoundingClientRect().top - containerRect.top);
      const placedTop = Math.max(targetTop, prevBottom + 6);
      entry.block.style.setProperty('--note-top', `${Math.round(placedTop)}px`);
      const markerHeight = entry.marker.getBoundingClientRect().height || 28;
      prevBottom = placedTop + markerHeight;
    }
  }

  let rafId = 0;
  function scheduleLayout() {
    if (rafId) cancelAnimationFrame(rafId);
    rafId = requestAnimationFrame(() => {
      rafId = 0;
      layout();
    });
  }

  layout();
  if (typeof wideQuery.addEventListener === 'function') {
    wideQuery.addEventListener('change', scheduleLayout);
  }
  window.addEventListener('resize', scheduleLayout, { passive: true });
  document.addEventListener('toggle', scheduleLayout, true);
  if (typeof ResizeObserver === 'function') {
    const observer = new ResizeObserver(scheduleLayout);
    observer.observe(main);
    if (container !== main) observer.observe(container);
  }
  document.fonts?.ready?.then(scheduleLayout);
})();
