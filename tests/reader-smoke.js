// Runs on the generated chapter, with external requests disabled by the test server.
window.addEventListener('load', async () => {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  function report(result, details = {}) {
    const body = JSON.stringify({result, viewport: innerWidth, viewportHeight: innerHeight, ...details});
    void fetch('/__reader-smoke-result', {method: 'POST', body});
  }
  if (location.search === '?ui-pdf') return checkPrintedPage(check, report);
  if (location.search === '?margin-markers' || location.search.startsWith('?column')) {
    try {
      const measure = location.search === '?margin-markers' ? measureMarginMarkers : measureChapterColumn;
      report('passed', measure(check));
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (location.search === '?annotations') {
    try {
      await checkAnnotations(check);
      report('passed');
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (location.search.startsWith('?ui')) {
    try {
      report('passed', await checkReaderTools(check));
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (location.search.startsWith('?terms')) {
    try {
      await checkTerms(check);
      report('passed');
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (location.search === '?glossary-fragment') {
    const alternate = document.querySelector('main .edition-link');
    report(alternate?.hash === '#glossary-part-2' ? 'passed' : 'Glossary edition link lost its fragment');
    return;
  }
  if (location.search === '?chapter-bottom') {
    try {
      report('passed', await checkChapterBottom(check));
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (location.search === '?workbook-draft') {
    try {
      if (await checkWorkbookDraft(check)) report('passed');
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (/^\?(one-note|multiple-notes|popover-fallback|table-note)$/.test(location.search)) {
    try {
      if (location.search === '?table-note') {
        checkTableNote(check);
        report('passed');
      } else {
        report('passed', await checkSideNotes(check));
      }
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (location.search === '?unplaced-note') {
    try {
      const time = document.querySelector('.chapter-questions #reader-note-issues-990001 time');
      check(time && !document.querySelector('.reader-notes[data-notes-for]'), 'Missing unplaced-only note fixture');
      const expected = new Intl.DateTimeFormat('ko-KR', {
        year: 'numeric', month: '2-digit', day: '2-digit',
        hour: '2-digit', minute: '2-digit', hour12: false,
      }).format(new Date('2026-12-17T00:34:40Z'));
      check(time.textContent === expected, 'Unplaced note time was not localized');
      report('passed', {time: time.textContent});
    } catch (error) {
      report(error.message);
    }
    return;
  }
  const legacy = new URLSearchParams(location.search).get('question');
  if (legacy) {
    try {
      // reader.js also handles load. Let all listeners complete before checking the card.
      await new Promise(resolve => requestAnimationFrame(resolve));
      report('passed', await checkLegacyQuestion(check, legacy));
    } catch (error) {
      report(error.message);
    }
    return;
  }
  if (location.hash === '#chapter-discussion') {
    try {
      checkPublicQuestionsLink(check);
      report('passed');
    } catch (error) {
      report(error.message);
    }
    return;
  }
  const dialog = document.querySelector('.reader-composer');
  const menu = document.querySelector('.study-selection');
  const blocks = document.querySelectorAll('main [data-passage]');
  function pick(block) {
    document.querySelector('.passage-picker').click();
    block.click();
  }
  const message = dialog.querySelector('textarea');
  const subject = dialog.querySelector('input[name=subject]');
  const credit = dialog.querySelector('input[name=credit]');
  const close = () => {
    if (!dialog.querySelector('.composer-receipt').hidden) {
      dialog.querySelector('.acknowledge-receipt').click();
      return;
    }
    dialog.querySelector('.cancel').click();
    if (!dialog.querySelector('.composer-close-guard').hidden) dialog.querySelector('.save-draft').click();
  };
  try {
    const expected = 'ch01-s4-p-example-1-2-equation-1';
    check(location.hash === '#' + expected && document.getElementById(expected).querySelector('code.math'),
          'Historical feedback link did not resolve to the derivation');
    check(document.querySelector('[data-review-source="issues/13"] a:last-child').hash === '#' + expected,
          'Published decision lost its passage');
    check(document.querySelector('.reader-credit[data-credit-for="' + expected + '"] a[href$="/issues/13"]'),
          'Inline reader credit missing below revised passage');
    const language = document.querySelector('main .edition-switch');
    check(language.previousElementSibling.matches('h1[id]') && !document.querySelector('header .edition-link'), 'Language switch placement');
    check(language.querySelector('[aria-current]').lang === document.documentElement.lang, 'Language switch lost the edition');
    const alternate = language.querySelector('a');
    let pendingTranslation = null;
    if (document.documentElement.lang === 'en') {
      // The build renders a notice at the Korean chapter URL for a stale translation.
      const response = await fetch('ko/chapter-01/index.html');
      check(response.ok, 'Could not load the Korean chapter');
      const koreanChapter = new DOMParser().parseFromString(await response.text(), 'text/html');
      if (koreanChapter.title === '번역 갱신 대기') pendingTranslation = koreanChapter;
    }
    if (pendingTranslation) {
      check(alternate.href === new URL('ko/index.html#ch01', document.baseURI).href,
        'Language switch lost the Korean contents link');
      check(pendingTranslation.querySelector('#original')?.getAttribute('href') === '../../chapter-01/index.html'
        && pendingTranslation.querySelector('a[href="../index.html"]')?.textContent === '한국어판 목차',
        'Pending translation lost its original or contents link');
    } else {
      check(alternate.hash === '#' + expected, 'Language switch lost the passage');
    }
    check(!document.querySelector('.feedback-progress').open, 'Chapter footer should start compact');
    checkNoChapterDiscussion(check);
    const proof = document.getElementById('ch01-s3').parentElement.querySelector('.reading-detail');
    const extra = document.getElementById('ch01-s4').parentElement.querySelector('.reading-detail');
    check(proof && !proof.open && extra && !extra.open, 'Optional arguments should start folded');
    check(!document.getElementById(expected).closest('details'), 'The worked derivation should be visible on first reading');
    const exercise = document.getElementById('board-exercise');
    const exercises = exercise.closest('details[data-kind="exercises"]');
    const solutions = document.querySelector('details[data-kind="solutions"]');
    const hint = exercise.querySelector('details');
    check(exercises && exercises.open && hint && !hint.open && solutions && !solutions.open,
          'Exercises should start expanded while hints and solutions stay folded');
    const follow = async id => {
      const changed = new Promise(done => window.addEventListener('hashchange', done, {once:true}));
      location.hash = id;
      await changed;
    };
    await follow(proof.querySelector('[data-passage]').id);
    check(proof.open, 'Shared proof passage stayed hidden');
    await follow(hint.querySelector('[data-passage]').id);
    check(exercises.open && hint.open, 'Shared hint stayed hidden');
    await follow(expected);
    pick(blocks[0]);
    const rect = menu.getBoundingClientRect();
    check(rect.width > 0 && rect.left >= 0 && rect.right <= innerWidth + 1, 'Passage menu overflow');
    menu.children[1].click();
    subject.value = 'First passage';
    message.value = 'A question about the first passage';
    message.dispatchEvent(new Event('input'));
    close();
    pick(blocks[1]);
    menu.children[1].click();
    check(message.value === '' && subject.value === '', 'Question draft leaked into another passage');
    close();
    pick(blocks[0]);
    menu.children[1].click();
    check(subject.value === 'First passage' && message.value === 'A question about the first passage', 'Returning to the original passage lost its draft');
    close();
    pick(blocks[0]);
    menu.children[3].click();
    pick(blocks[0]);
    menu.children[3].click();
    check(document.querySelectorAll('.saved div > p').length === 1, 'Duplicate bookmark');
    pick(blocks[1]);
    menu.children[4].click();
    check(menu.hidden && document.activeElement === blocks[1], 'Close lost the reading position');
    // A real DOM range exercises the drag path, which does not use the picker.
    const range = document.createRange();
    range.selectNodeContents(blocks[0]);
    getSelection().removeAllRanges();
    getSelection().addRange(range);
    document.dispatchEvent(new Event('selectionchange'));
    check(!menu.hidden && menu.children[0].hash === '#' + blocks[0].id, 'Selected text lost its passage');
    menu.children[1].click();
    const closed = new Promise(done => dialog.addEventListener('close', done, {once:true}));
    close();
    await closed;
    check(document.activeElement === blocks[0], 'Closing the composer lost the selected passage');
    getSelection().removeAllRanges();
    const korean = document.documentElement.lang === 'ko';
    const publicPath = (korean ? '/ko' : '') + '/chapter-01/';
    let clipboard = '';
    Object.defineProperty(navigator, 'clipboard', {value: {writeText: async text => { clipboard = text; }}});
    const equation = document.getElementById(expected);
    pick(equation);
    await menu.children[0].onclick(new Event('click'));
    check(clipboard.endsWith(publicPath + '#' + expected), 'Copy lost the edition or passage');
    const inline = Boolean(document.querySelector('.study').dataset.intakeEndpoint);
    if (inline) {
      const requests = [];
      let answer;
      const fetchOriginal = fetch;
      window.fetch = async (url, init) => {
        if (url !== '/mock-intake') return fetchOriginal(url, init);
        requests.push(JSON.parse(init.body));
        return answer();
      };
      const originalLocation = location.href;
      let opened = 0;
      window.open = () => { opened++; };
      const form = dialog.querySelector('form');
      const submit = dialog.querySelector('[type=submit]');
      const consent = form.elements.consent;
      const receipt = dialog.querySelector('.composer-receipt');
      const progress = dialog.querySelector('[role=progressbar]');
      const guard = dialog.querySelector('.composer-close-guard');
      const received = number => !receipt.hidden && receipt.querySelector('h2').textContent.includes('#' + number);
      const enter = () => form.onsubmit(new Event('submit'));
      function fill(title) {
        subject.value = title;
        message.value = 'A proposed change on the selected passage.';
        message.dispatchEvent(new Event('input'));
      }
      const chapterQuestion = document.querySelector('a[data-compose=question]');
      const issue = chapterQuestion && new URL(chapterQuestion.href);
      check(issue?.pathname.endsWith('/issues/new') && issue.searchParams.get('template') === 'question.md',
        'Chapter action lost its Question Issue fallback');
      const navigates = chapterQuestion.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true}));
      check(!navigates && dialog.open && originalLocation === location.href,
        'Worker composer did not intercept the Question Issue link');
      fill('Chapter question');
      check(submit.disabled && !progress.hidden && dialog.querySelector('.composer-hint').textContent,
        'Delayed Turnstile did not show progress and the disabled-button reason');
      await enter();
      dialog.querySelector('.cancel').click();
      check(dialog.open && !guard.hidden && guard.querySelector('strong').textContent.includes(
        korean ? '전송되지 않았습니다' : 'has not been sent'), 'Closing an unsent draft skipped its warning');
      guard.querySelector('.save-draft').click();
      check(requests.length === 0, 'An unconfirmed or closed draft was sent');
      const chapterDraft = 'pl-composer:' + (korean ? 'ko/' : '') + '01:question';
      sessionStorage.removeItem(chapterDraft + ':chapter');
      localStorage.removeItem(chapterDraft + ':chapter');
      sessionStorage.setItem(chapterDraft, JSON.stringify({subject: 'Legacy question', text: 'Saved before the upgrade.'}));
      chapterQuestion.click();
      check(subject.value === 'Legacy question' && message.value, 'Legacy draft was not restored');
      consent.click();
      check(submit.disabled && !progress.hidden, 'Consent bypassed the pending Turnstile challenge');
      window.readerChallenge.callback('challenge-token');
      answer = () => Response.json({status: 'blocked'}, {status: 503});
      await enter();
      check(!subject.disabled && message.value, 'Initial verification outage locked the draft');
      answer = () => Response.json({status: 'received', number: 240,
        url: 'https://github.com/Maokami/programming-languages/issues/240'});
      await enter();
      check(received(240), 'Legacy draft lacked its receipt');
      close();
      chapterQuestion.click();
      check(!subject.value && !message.value, 'Submitted legacy draft was restored again');
      close();
      for (const [action, mode] of [[1, 'question'], [2, 'correction']]) {
        pick(equation);
        check(menu.children[action].tagName === 'BUTTON', 'Passage action could navigate away');
        menu.children[action].click();
        fill('Clarify the terminology');
        check(dialog.querySelector('.public-consent').getBoundingClientRect().height > 0,
          'Public notice was hidden');
        check(credit && dialog.querySelector('.credit-notice')?.getBoundingClientRect().height > 0,
          'Credit field or privacy notice was hidden');
        credit.value = mode === 'question' ? '홍길동' : '';
        credit.dispatchEvent(new Event('input'));
        const terms = dialog.querySelector('.contribution-terms');
        check(terms.getBoundingClientRect().height > 0 && terms.textContent.includes('CC BY 4.0') &&
          terms.textContent.includes('Apache-2.0'), 'Contribution terms were hidden');
        consent.click();
        let confirm;
        const count = requests.length;
        answer = () => new Promise(resolve => { confirm = resolve; });
        const sending = enter();
        await enter();
        check(requests.length === count + 1 && submit.disabled && receipt.hidden, 'Duplicate or optimistic submit');
        check(!progress.hidden && progress.getBoundingClientRect().bottom <= innerHeight,
          'Sending progress was outside the viewport');
        dialog.querySelector('.dismiss').click();
        check(dialog.open && !dialog.querySelector('.composer-busy-close').hidden, 'Sending allowed the editor to close');
        check(requests.at(-1).anchor === expected && requests.at(-1).mode === mode &&
          requests.at(-1).edition === (korean ? 'ko' : 'en') && requests.at(-1).quote &&
          requests.at(-1).consent && requests.at(-1).title === 'Clarify the terminology' &&
          (mode === 'question' ? requests.at(-1).credit === '홍길동' : !('credit' in requests.at(-1))),
          'Passage, edition, credit or consent lost');
        const number = mode === 'question' ? 990091 : 990092;
        confirm(Response.json({status: 'received', number,
          url: 'https://github.com/Maokami/programming-languages/issues/' + number}));
        await sending;
        check(received(number), 'Confirmed receipt did not display issue number');
        check(document.querySelector(`.reader-local-notes[data-notes-for="${expected}"] a[href$="/${number}"]`),
          'The confirmed receipt was missing from the original passage');
        close();
        pick(equation);
        menu.children[action].click();
        check(!subject.value && !message.value, 'Confirmed draft was not cleared');
        close();
      }
      const frame = document.createElement('iframe');
      frame.hidden = true;
      document.body.append(frame);
      const loadEdition = async query => {
        const loaded = new Promise(resolve => frame.addEventListener('load', resolve, {once: true}));
        frame.src = location.pathname + '?' + query;
        await loaded;
        return frame.contentDocument;
      };
      const receiptKey = 'pl-receipt:' + (korean ? 'ko' : 'en') + ':01:990091';
      check(JSON.parse(localStorage.getItem(receiptKey)).anchor === expected, 'Receipt lost its original ID on storage');
      const revisedEdition = await loadEdition('receipt-alias');
      check(revisedEdition.querySelector('#new-passage + .reader-local-notes a[href$="/990091"]'),
        'Receipt anchor did not follow the new edition alias');
      const publishedEdition = await loadEdition('receipt-published');
      check(publishedEdition.querySelector('[data-review-source="issues/990091"]') &&
        !publishedEdition.querySelector('.reader-local-receipt a[href$="/990091"]') && !localStorage.getItem(receiptKey),
        'Published correction did not retire the local receipt');
      frame.remove();
      pick(equation);
      menu.children[2].click();
      fill('Failure recovery');
      consent.click();
      answer = () => Response.json({status: 'not_sent', reason: 'limit'}, {status: 429});
      await enter();
      check(receipt.hidden && !subject.disabled && message.value, 'Explicit rejection did not retain an editable draft');
      answer = () => { throw new Error('lost response'); };
      await enter();
      const pendingId = requests.at(-1).id;
      check(receipt.hidden && subject.disabled && message.value, 'Unknown outcome did not preserve the request');
      dialog.dispatchEvent(new Event('cancel', {cancelable: true}));
      check(!guard.hidden && guard.querySelector('strong').textContent.includes(
        korean ? '중복 등록될 수 있습니다' : 'duplicate submission'), 'Unknown outcome was described as unsent');
      guard.querySelector('.discard-draft').click();
      check(dialog.open && JSON.parse(localStorage.getItem(chapterDraft.replace(':question', ':correction') + ':' + expected))
        ?.attempt?.id === pendingId, 'One click discarded an uncertain submission ID');
      guard.querySelector('.save-draft').click();
      pick(equation);
      menu.children[2].click();
      check(subject.value === 'Failure recovery', 'Pending draft was lost after closing');
      answer = () => Response.json({status: 'blocked'}, {status: 403});
      await enter();
      check(requests.at(-1).id === pendingId && subject.disabled, 'Failed verification discarded the uncertain request');
      answer = () => Response.json({status: 'not_sent', reason: 'location-unavailable'}, {status: 503});
      await enter();
      check(requests.at(-1).retry === true && requests.at(-1).id === pendingId && subject.disabled,
        'An unsent recheck discarded the original uncertain ID');
      answer = () => Response.json({status: 'received', number: 242,
        url: 'https://github.com/Maokami/programming-languages/issues/242'});
      await enter();
      check(requests.at(-1).id === pendingId && received(242),
        'Recovered submission lost its original ID or receipt');
      close();
      const oldId = crypto.randomUUID();
      const oldRevision = 'b'.repeat(40);
      const currentRevision = document.querySelector('.study').dataset.revision;
      const edition = korean ? 'ko' : 'en';
      const oldQuote = 'Quote from the previous edition';
      const oldDraft = {subject:'Draft from an older revision', text:'Keep this feedback.', quote:oldQuote, passage:expected};
      sessionStorage.setItem('pl-composer:' + (korean ? 'ko/' : '') + '01:correction:' + expected,
        JSON.stringify({...oldDraft, attempt:{id:oldId, edition, mode:'correction', session:'01', revision:oldRevision,
          anchor:expected, title:oldDraft.subject, text:oldDraft.text, quote:oldQuote, consent:true}}));
      pick(equation);
      menu.children[2].click();
      check(subject.disabled && subject.value === oldDraft.subject, 'Restoring an old request allowed edits before its outcome was known');
      answer = () => Response.json({status: 'not_sent', reason: 'location'}, {status: 422});
      await enter();
      check(requests.at(-1).id === oldId && requests.at(-1).revision === oldRevision &&
        requests.at(-1).retry && !subject.disabled && message.value === oldDraft.text,
        'Definitive rejection failed to restore the old draft for editing');
      check(!consent.checked && submit.disabled, 'Updated passage was not shown for confirmation before a new submission');
      consent.click();
      answer = () => Response.json({status: 'received', number: 243,
        url: 'https://github.com/Maokami/programming-languages/issues/243'});
      await enter();
      check(requests.at(-1).id !== oldId && !requests.at(-1).retry && requests.at(-1).revision === currentRevision &&
        requests.at(-1).anchor === expected && requests.at(-1).quote && requests.at(-1).quote !== oldQuote &&
        requests.at(-1).text === oldDraft.text && received(243),
        'Resubmission did not bind the restored draft to the current passage and revision');
      close();
      check(opened === 0 && location.href === originalLocation, 'Submitting feedback navigated away');

    } else for (const action of [1, 2]) {
      pick(equation);
      menu.children[action].click();
      subject.value = 'Clarify the terminology';
      message.value = 'A detailed account of the proposed change. '.repeat(5);
      message.dispatchEvent(new Event('input'));
      let destination;
      window.open = target => { destination = new URL(target); };
      dialog.querySelector('form').requestSubmit();
      check(destination.pathname.endsWith('/issues/new')
        && destination.searchParams.get('template') === (action === 1 ? 'question.md' : 'correction.md')
        && destination.searchParams.get('body').includes('Kind: ' + (action === 1 ? 'question' : 'correction'))
        && destination.searchParams.get('title') === '[Session 01] Clarify the terminology'
        && destination.searchParams.get('body').includes(message.value.trim())
        && destination.searchParams.get('body').includes(publicPath + '#' + expected),
        'GitHub handoff lost its edition or intent');
      close();
    }
    document.body.dataset.readerTest = 'passed';
  } catch (error) {
    document.body.dataset.readerTest = error.message;
  } finally {
    report(document.body.dataset.readerTest);
  }
});

function checkTableNote(check) {
  const target = document.querySelector('table [data-passage][id="ch03-bridge-p-e300c57fcadb"]');
  const scrollBox = target?.closest('.table-scroll');
  const block = target?.nextElementSibling;
  check(scrollBox && block?.dataset.notesFor === target.id, 'Missing table cell note fixture');
  const overflow = scrollBox.scrollWidth - scrollBox.clientWidth;
  check(!block.classList.contains('is-side') && overflow <= 0,
    `Table note must stay inline without overflow (side: ${block.classList.contains('is-side')}, overflow: ${overflow}px)`);
}

function measureContent(doc) {
  const wrapper = doc.querySelector('.content-wrapper');
  const {paddingLeft, paddingRight, maxWidth} = doc.defaultView.getComputedStyle(wrapper);
  return {
    width: wrapper.getBoundingClientRect().width - parseFloat(paddingLeft) - parseFloat(paddingRight),
    paddingLeft, paddingRight, maxWidth,
  };
}

function measureMarginMarkers(check) {
  const markers = [...document.querySelectorAll('.reader-notes .reader-note-marker')];
  const side = markers.filter(marker => marker.closest('.reader-notes.is-side'));
  check(markers.length > 0 && side.length === markers.length,
    `Expected all markers in the margin, got ${side.length}/${markers.length}`);
  const lane = document.querySelector('.context-lane');
  check(lane && getComputedStyle(lane).position === 'fixed', 'Missing fixed chapter rail');
  const bounds = lane.getBoundingClientRect();
  const markerBounds = side.map(marker => marker.getBoundingClientRect());
  check(bounds.width && markerBounds.every(rect => rect.width && rect.height),
    'Chapter rail and margin markers must be visible');
  const gap = Math.min(...markerBounds.map(rect => bounds.left - rect.right));
  check(gap >= 0, `Margin marker overlaps the chapter rail by ${-gap}px`);
  return {side: side.length, total: markers.length, gap};
}

function measureChapterColumn(check) {
  const chapter = document.querySelector('main .content-wrapper');
  const heading = chapter.querySelector('h1').getBoundingClientRect();
  const print = matchMedia('print').matches;
  const rem = parseFloat(getComputedStyle(document.documentElement).fontSize);
  const width = Math.min(measureContent(document).width,
    print ? Infinity : Math.max(48 * rem, Math.min(innerWidth * .55, 55 * rem)));
  const center = chapter.getBoundingClientRect().left
    + parseFloat(getComputedStyle(chapter).paddingLeft) + measureContent(document).width / 2;
  check(Math.abs(heading.width - width) <= 1 && Math.abs(heading.left + heading.width / 2 - center) <= 1,
    `Chapter title does not use the centered column: ${heading.left}, ${heading.width}`);
  const exact = !print && [1440, 1920].includes(innerWidth)
    && location.pathname.endsWith('/ko/chapter-01/index.html');
  let maxDeviation = 0;
  for (const block of chapter.querySelectorAll('.content-wrapper > :not(section), section > :not(section)')) {
    if (block.parentElement.closest('aside, details, figure, .math-block, .table-scroll, blockquote, .lean-lab')) continue;
    const {position, display} = getComputedStyle(block);
    const {left, right, width, height} = block.getBoundingClientRect();
    if (!width || !height || ['absolute', 'fixed'].includes(position) || display === 'inline') continue;
    const deviation = Math.max(Math.abs(left - heading.left), Math.abs(right - heading.right));
    maxDeviation = Math.max(maxDeviation, deviation);
    check(deviation <= (exact ? 0 : 1),
      `${block.tagName} ${block.className} is outside the column: ${left}–${right}`);
  }
  for (const child of chapter.querySelectorAll('figure > figcaption, .math-block > .reader-credit')) {
    const rect = child.getBoundingClientRect();
    if (!rect.width) continue;
    const parent = child.parentElement;
    const bounds = parent.getBoundingClientRect();
    const style = getComputedStyle(parent);
    const left = bounds.left + parseFloat(style.borderLeftWidth) + parseFloat(style.paddingLeft);
    const right = bounds.right - parseFloat(style.borderRightWidth) - parseFloat(style.paddingRight);
    check(Math.abs(rect.left - left) <= 1 && Math.abs(rect.right - right) <= 1,
      `${child.tagName} ${child.className} is outside the card content: ${rect.left}–${rect.right}`);
  }
  const rows = {};
  for (const selector of [
    'h1', '.reader-tools', '.chapter-guide', '.lean-meta', '.key-terms', 'p', 'ol', 'ul',
    'blockquote', '.math-block', '.annotated-formula', 'figure', '.syntax-figure', '.pl-figure',
    '.table-scroll', '.math.display', 'pre', '.hl.lean.block', '.reader-notes', '.reading-detail',
    '.chapter-appendix', '.lean-lab', 'aside.study', '.prev-next-buttons', '.chapter-pager',
    '.edition-switch', '.reader-credit', 'table',
  ]) {
    for (const block of chapter.querySelectorAll(selector)) {
      const parent = block.parentElement;
      const chapterBlock = parent.matches('.content-wrapper, section') &&
        !parent.closest('aside, details, figure, .lean-lab, .table-scroll, blockquote');
      const appendixLab = block.matches('.lean-lab') && parent.matches('.chapter-appendix');
      if (!chapterBlock && !appendixLab) continue;
      const {left, right, width} = block.getBoundingClientRect();
      if (!width) continue;
      check(Math.abs(left - heading.left) <= 1 && Math.abs(right - heading.right) <= 1,
        `${selector} is outside the chapter column: ${left}, ${width}; expected ${heading.left}, ${heading.width}`);
      const row = rows[selector] ??= {left, width, count: 0};
      row.count++;
    }
  }
  const overflow = document.documentElement.scrollWidth - document.documentElement.clientWidth;
  check(overflow <= 0, `Chapter viewport overflows by ${overflow}px`);
  return {rows, overflow, maxDeviation};
}

function checkNoChapterDiscussion(check) {
  check(!document.querySelector('.discussion-panel, .giscus, script[src*="giscus.app"]'),
    'Removed chapter discussion is still present');
  check(document.querySelector('.study-selection').children.length === 5,
    'Passage menu must offer only copy, question, correction, save and close');
}

function checkPublicQuestionsLink(check) {
  checkNoChapterDiscussion(check);
  const fragment = document.querySelector('.study #chapter-discussion');
  check(fragment && fragment.getBoundingClientRect().top < innerHeight
    && fragment.getBoundingClientRect().bottom >= 0, 'Legacy fragment did not navigate to public questions');
  if (document.documentElement.lang === 'ko') {
    const feed = fragment.querySelector('.chapter-questions');
    check(feed?.querySelector('h3')?.textContent.startsWith('이 장의 공개 질문')
      && [67, 68].every(number => feed.querySelector(`a[href$="/discussions/${number}"]`)),
      'Historical public questions are missing');
  }
  for (const mode of ['question', 'correction']) {
    check(document.querySelector(`.study-actions [data-compose="${mode}"]`),
      'Missing issue entry point: ' + mode);
  }
}

async function checkLegacyQuestion(check, number) {
  const anchors = {'67': 'ch01-s1-p-14b00bae71aa', '68': 'ch01-s2-p-definition-1-3'};
  const item = document.getElementById('reader-note-discussions-' + number);
  const card = item?.closest('.reader-note-card');
  const block = card?.closest('.reader-notes');
  const target = document.getElementById(anchors[number]);
  check(block?.dataset.notesFor === target?.id && Boolean(target?.matches('[data-passage]')), 'Wrong Q&A passage');
  if (number === '68') {
    check(document.getElementById('ch01-s2-p-4c593034b40f')?.dataset.currentPassage === target.id,
      'Original Discussion #68 quotation alias no longer maps to Definition 1.3');
  }
  check(!card.hidden && target.classList.contains('reader-note-target-active'), 'Legacy URL did not open the card');
  check(item.querySelector('.reader-note-badge')?.textContent === '답변 완료'
    && item.querySelector('.reader-note-answer')?.textContent.includes('@Maokami')
    && item.querySelector('.reader-note-author')?.textContent === '@DStheG'
    && item.querySelector('a[href$="#discussioncomment-2009624' + (number === '67' ? '5' : '6') + '"]'),
    'Accepted answer or source metadata missing');
  const answer = item.querySelector('.reader-note-answer');
  check(getComputedStyle(answer).borderTopStyle === 'solid', 'Accepted answer divider is missing');
  checkNoChapterDiscussion(check);
  const width = measureContent(document).width;
  block.querySelector('.reader-note-close').click();
  check(card.hidden && width === measureContent(document).width, 'Closing the card changed the width');
  if (number === '67') {
    for (const path of ['/chapter-01/index.html?control', '/ko/chapter-03/index.html?control']) {
      const frame = document.createElement('iframe');
      frame.style.cssText = `position:fixed;visibility:hidden;border:0;inset:0;width:${innerWidth}px;height:${innerHeight}px`;
      frame.sandbox = 'allow-same-origin';
      const ready = new Promise(resolve => { frame.onload = resolve; });
      frame.src = path;
      document.body.append(frame);
      await ready;
      const other = measureContent(frame.contentDocument).width;
      check(width === other, `Body width ${width} vs ${other} at ${path}`);
      frame.remove();
    }
  }
  const indexLink = document.querySelector('[data-reader-note-link][href$="#' + item.id + '"]');
  indexLink.click();
  check(!card.hidden && location.hash === '#' + item.id && !location.search, 'Static index did not open the card');
  return {width, question: number};
}

async function checkSideNotes(check) {
  const frame = document.createElement('iframe');
  frame.style.cssText = `position:fixed;visibility:hidden;border:0;inset:0;width:${innerWidth}px;height:${innerHeight}px`;
  frame.sandbox = 'allow-same-origin';
  const loadFrame = path => new Promise(resolve => {
    frame.onload = () => resolve(frame.contentDocument);
    frame.src = path;
  });
  const prefix = location.pathname.startsWith('/ko/') ? '/ko' : '';
  const control = loadFrame(prefix + '/chapter-01/index.html?control');
  document.body.append(frame);
  const controlDocument = await control;
  const equal = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const checkWidth = () => {
    const plain = measureContent(controlDocument), notes = measureContent(document);
    check(equal(plain, notes), `Content width differs: chapter 1 ${JSON.stringify(plain)}, chapter 3 ${JSON.stringify(notes)}`);
    return notes.width;
  };
  const width = checkWidth();
  const block = document.querySelector('.reader-notes');
  check(block, 'Missing Chapter 3 note fixture');
  const target = document.getElementById(block.dataset.notesFor);
  const marker = block.querySelector('.reader-note-marker');
  const card = block.querySelector('.reader-note-card');
  const close = card.querySelector('.reader-note-close');
  const back = card.querySelector('.reader-note-return');
  const count = location.search === '?multiple-notes' ? 2 : 1;
  const drawer = document.getElementById('toggle-toc');
  const drawerButton = document.getElementById('toggle-toc-click');
  const nextFrame = () => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
  const escape = () => document.activeElement.dispatchEvent(
    new KeyboardEvent('keydown', {key: 'Escape', cancelable: true, bubbles: true}));
  target.scrollIntoView({block: 'center'});
  await nextFrame();

  check(card.hidden && marker.getAttribute('aria-expanded') === 'false' &&
    marker.getAttribute('aria-controls') === card.id, 'Closed marker accessibility state');
  check(card.querySelectorAll('.reader-note-item').length === count &&
    Number(marker.querySelector('.reader-note-count').textContent) === count, 'Incorrect note count');

  const paragraph = () => {
    const rect = target.getBoundingClientRect();
    const range = document.createRange();
    range.selectNodeContents(target);
    return {
      width: rect.width,
      height: rect.height,
      lines: [...range.getClientRects()].map(item => [item.left - rect.left, item.top - rect.top, item.width]),
      overflow: document.documentElement.scrollWidth - document.documentElement.clientWidth,
    };
  };
  const closed = paragraph();
  const checkLayout = () => {
    checkWidth();
    const current = paragraph();
    const summary = ({width, height, lines, overflow}) => JSON.stringify({width, height, fragments: lines.length, overflow});
    check(closed.overflow === 0 && equal(closed, current),
      `Note changed paragraph layout: ${summary(closed)} -> ${summary(current)}`);
  };
  function openCard() {
    marker.click();
    check(!card.hidden && marker.getAttribute('aria-expanded') === 'true' && document.activeElement === close,
      'Opening did not expose and focus the card');
    check(card.hasAttribute('popover') === (location.search !== '?popover-fallback'),
      'Unexpected Popover API mode');
    const {paddingTop, paddingLeft, paddingRight} = getComputedStyle(card);
    check(paddingTop === '0px' && paddingLeft === '0px' && paddingRight === '0px',
      `Overlay retained browser padding: ${paddingTop}, ${paddingLeft}, ${paddingRight}`);
    checkLayout();
    const rect = card.getBoundingClientRect();
    check(rect.top >= 0 && rect.left >= 0 && rect.right <= innerWidth && rect.bottom <= innerHeight,
      'Open card overflowed the viewport');
    if (innerWidth <= 768) {
      check(rect.bottom === innerHeight && rect.height <= innerHeight * .8 && back.getClientRects().length,
        'Mobile bottom sheet or passage return missing');
    } else {
      check(rect.width === Math.min(360, innerWidth - 32), 'Incorrect desktop overlay width');
    }
  }

  openCard();
  await checkPaletteReturn(check, marker);
  openCard();
  close.click();
  check(card.hidden && document.activeElement === marker, 'Close button did not restore marker focus');
  checkLayout();

  const chapterQuestion = document.querySelector('.study [data-compose="question"]');
  const dialog = document.querySelector('.reader-composer');
  check(chapterQuestion && dialog, 'Composer fixture missing');
  const outsideLink = target.querySelector('a[href]');
  check(outsideLink, 'Missing passage link for external Escape focus');
  openCard();
  outsideLink.focus({preventScroll: true});
  check(document.activeElement === outsideLink && !escape() && card.hidden &&
    document.activeElement === outsideLink, 'Escape stole focus from the passage link');

  openCard();
  chapterQuestion.click();
  check(dialog.open && !card.hidden, 'Composer did not open above the card');
  dialog.querySelector('.cancel').click();
  check(!dialog.open && !card.hidden, 'Canceling the composer closed the open reader note');
  close.click();

  const hasDrawer = Boolean(drawerButton.getClientRects().length);
  if (hasDrawer) drawerButton.click();
  marker.click();
  chapterQuestion.click();
  check(dialog.open && !card.hidden, 'Composer did not open above the card');
  check(escape() && !card.hidden && (!hasDrawer || drawer.checked), 'Escape was consumed beneath the composer');
  dialog.close();
  check(!escape() && card.hidden && document.activeElement === marker, 'Escape did not close the card and restore focus');
  if (hasDrawer) {
    check(drawer.checked, 'Card Escape also dismissed the drawer');
    check(!escape() && !drawer.checked && document.activeElement === drawerButton, 'Drawer did not close last');
  }
  checkLayout();
  if (innerWidth <= 768) {
    openCard();
    back.click();
    check(card.hidden && document.activeElement === target, 'Passage return did not restore passage focus');
  }

  openCard();
  const outside = document.createElement('button');
  document.body.append(outside);
  outside.focus({preventScroll: true});
  outside.click();
  check(card.hidden && document.activeElement === outside, 'Outside click stole focus');
  outside.remove();
  checkLayout();

  if (innerWidth >= 1024) {
    const root = document.documentElement;
    const controlRoot = controlDocument.documentElement;
    const toc = document.getElementById('toc');
    const tocWidth = toc.getBoundingClientRect().width;
    for (const element of [root, controlRoot]) element.style.setProperty('--verso-toc-user-width', '580px');
    await nextFrame();
    check(toc.getBoundingClientRect().width > tocWidth, 'TOC width did not change');
    checkWidth();
    // With a capped prose measure even a wide TOC can leave room. Force a full row.
    target.style.maxWidth = '100%';
    await nextFrame();
    check(!block.classList.contains('is-side'), 'Marker did not fall back when the gutter was too narrow');
    for (const element of [root, controlRoot]) element.style.removeProperty('--verso-toc-user-width');

    // Centered prose splits the spare width. Leave 100px on each side.
    target.style.maxWidth = 'calc(100% - 200px)';
    await nextFrame();
    const markerRect = marker.getBoundingClientRect();
    check(block.classList.contains('is-side') && markerRect.width >= 44 && markerRect.height >= 44 &&
      markerRect.left >= target.getBoundingClientRect().right && markerRect.right <= innerWidth,
      'Marker did not use the available gutter');
    const code = document.createElement('pre');
    code.style.cssText = `position:fixed;left:${markerRect.left}px;top:${markerRect.top}px;width:44px;height:44px;margin:0`;
    document.querySelector('main').append(code);
    window.dispatchEvent(new Event('resize'));
    await nextFrame();
    check(!block.classList.contains('is-side'), 'Gutter marker overlapped a nearby code block');
    code.remove();
    target.style.removeProperty('max-width');
    await nextFrame();
  }

  const disclosure = document.createElement('details');
  disclosure.open = true;
  target.before(disclosure);
  disclosure.append(target, block);
  marker.click();
  check(!card.hidden, 'Note did not open inside a disclosure');
  // The reader schedules its layout from the asynchronous toggle event.
  const toggled = new Promise(resolve => disclosure.addEventListener('toggle', resolve, {once:true}));
  disclosure.open = false;
  await toggled;
  await nextFrame();
  check(card.hidden && marker.getAttribute('aria-expanded') === 'false',
    'Closing a disclosure left its open note on screen');
  disclosure.replaceWith(target, block);
  target.scrollIntoView({block: 'center'});
  await nextFrame();

  openCard();
  // Activate the actual print declarations in this screen-only runner.
  const printRules = [...document.styleSheets].flatMap(sheet => [...sheet.cssRules])
    .filter(rule => rule instanceof CSSMediaRule && rule.conditionText === 'print');
  for (const rule of printRules) rule.media.mediaText = 'all';
  const targetStyle = getComputedStyle(target);
  check(!marker.getClientRects().length && !card.getClientRects().length &&
    targetStyle.backgroundColor === 'rgba(0, 0, 0, 0)' && targetStyle.boxShadow === 'none',
    'Print styles exposed the marker, card, or highlight');
  for (const rule of printRules) rule.media.mediaText = 'print';

  const staticDocument = await loadFrame(location.pathname + '?no-js');
  const staticBlock = staticDocument.querySelector('.reader-notes');
  const staticCard = staticBlock.querySelector('.reader-note-card');
  check(!staticDocument.querySelector('main').hasAttribute('data-reader-notes-ready') &&
    staticCard.getClientRects().length && staticCard.querySelector('.reader-note-meta a').href.includes('/issues/') &&
    !staticBlock.querySelector('.reader-note-marker').getClientRects().length,
    'No-JS mode lost the static note or exposed an inactive button');
  frame.remove();
  return {chapter1: width, chapter3: width, notes: count};
}

async function checkChapterBottom(check) {
  const ko = document.documentElement.lang === 'ko';
  const lab = document.querySelector('.lean-lab');
  const chapterOne = location.pathname.includes('/chapter-01/');
  const chapterSeven = location.pathname.includes('/chapter-07/');
  const hasLab = chapterOne || chapterSeven;
  check(Boolean(lab) === hasLab, 'Incorrect workbook availability');
  check(!document.querySelector('.chapter-appendix[data-kind="seminar"]'),
    'Unexpected seminar section');
  const appendix = ['solutions', 'sources'].map(kind =>
    document.querySelector(`.chapter-appendix[data-kind="${kind}"]`));
  const study = document.querySelector('.study');
  const pager = document.querySelector('.chapter-pager');
  const footer = document.querySelector('.license-notice');
  const sequence = [...(lab ? [lab] : []), ...appendix, study, pager, footer];
  check(sequence.every((item, index) => item && (!index ||
    sequence[index - 1].compareDocumentPosition(item) & Node.DOCUMENT_POSITION_FOLLOWING)),
  'Incorrect chapter-bottom order');

  if (lab) {
    const start = lab.querySelector('.workbook-launch button');
    const links = [...lab.querySelectorAll('.workbook-launch a')];
    check(start?.textContent === (ko ? '여기서 실습 시작' : 'Start practice here') &&
      links.length === 2 && links.every(link => link.target === '_blank'),
    'Workbook launch actions missing');
    check(!lab.querySelector('[role="status"]').getClientRects().length, 'Idle workbook shows a status');
    if (innerWidth <= 600) {
      check(start.getBoundingClientRect().bottom <= links[0].getBoundingClientRect().top &&
        links[0].getBoundingClientRect().top === links[1].getBoundingClientRect().top,
      'Mobile workbook actions should use two rows');
    }
  }

  const previewText = appendix.map(details => details.querySelector('.appendix-preview')?.textContent);
  if (chapterOne) {
    check(JSON.stringify(previewText) === JSON.stringify(ko
      ? ['해답 4개 · 더 읽을거리', '참고 문헌 · Lean · Arithmetic']
      : ['4 solutions · Further reading', 'References · Lean · Arithmetic']),
    'Chapter 1 previews differ from the manuscript');
  } else if (chapterSeven) {
    const expected = ['해답 6개 · 더 읽을거리', '참고 문헌 · Lean · Denotation'];
    check(previewText.every((value, index) => value === expected[index]),
      'Chapter 7 previews differ from the manuscript');
  }
  for (const details of appendix) {
    const preview = details.querySelector('summary .appendix-preview');
    check(!details.open && preview?.getClientRects().length, 'Closed section preview missing');
    details.querySelector('summary').click();
    check(details.open && !preview.getClientRects().length, 'Open section preview still visible');
    details.open = false;
  }

  const links = [...pager.querySelectorAll('a')];
  check(links.length === 2 && links[0].rel === 'prev' && links[1].rel === 'next', 'Pager rel or order changed');
  const rem = parseFloat(getComputedStyle(document.documentElement).fontSize);
  check(Math.abs(parseFloat(getComputedStyle(pager).marginTop) - 1.35 * rem) < .01,
    'Chapter pager margin must be 1.35rem');
  for (const link of links) {
    check(getComputedStyle(link).minBlockSize === '54px', 'Pager minimum block size must be 54px');
    const label = link.querySelector('.pager-direction');
    const title = link.querySelector('.where');
    check(label?.textContent.trim() && title?.textContent.trim() &&
      label.getBoundingClientRect().bottom <= title.getBoundingClientRect().top &&
      link.getBoundingClientRect().height >= 54, 'Pager must have two layers and 54px minimum height');
  }
  if (innerWidth < 720) {
    check(links[0].getBoundingClientRect().bottom <= links[1].getBoundingClientRect().top,
      'Mobile pager did not stack');
  } else {
    check(links[0].offsetHeight === links[1].offsetHeight, 'Pager heights differ');
    const next = links[1];
    const rightEdge = next.getBoundingClientRect().right;
    links[0].remove();
    try {
      check(next.getBoundingClientRect().left >= pager.getBoundingClientRect().left + pager.offsetWidth / 2 &&
        next.getBoundingClientRect().right === rightEdge && getComputedStyle(next).textAlign === 'end',
      'A lone next link must stay in the right column and align to its end');
    } finally {
      pager.prepend(links[0]);
    }
  }

  const solutionHeading = appendix[0].querySelector('h2');
  const hash = '#' + solutionHeading.id;
  const toc = [...document.querySelectorAll('#toc a')].find(link => link.hash === hash);
  check(toc, 'Solutions TOC entry missing');
  // Use the TOC's directory-index URL, retaining the smoke selector in the query.
  history.replaceState(null, '', toc.pathname + location.search);
  toc.search = location.search;
  const changed = () => new Promise(resolve => window.addEventListener('hashchange', resolve, {once: true}));
  let navigation = changed();
  toc.click();
  await navigation;
  check(location.hash === hash && appendix[0].open, 'TOC did not reveal solutions');
  appendix[0].open = false;
  toc.click();
  check(appendix[0].open, 'Same-hash TOC click did not reopen solutions');
  navigation = changed();
  history.back();
  await navigation;
  check(!location.hash, 'Back did not restore the prior URL');
  navigation = changed();
  history.forward();
  appendix[0].open = false;
  await navigation;
  check(location.hash === hash && appendix[0].open, 'Forward did not reveal solutions');
  await new Promise(resolve => requestAnimationFrame(resolve));
  check(solutionHeading.getBoundingClientRect().top >= document.querySelector('header').getBoundingClientRect().bottom,
    'Scrolled heading hidden behind the fixed header');

  const license = footer.querySelector('a[href$="THIRD-PARTY-NOTICES.txt"]');
  check(license && (await fetch(license.href)).ok, 'License notices link is broken');
  license.focus();
  window.scrollTo(0, document.documentElement.scrollHeight);
  await new Promise(resolve => requestAnimationFrame(resolve));
  const rect = license.getBoundingClientRect();
  check(document.activeElement === license && rect.top >= 0 && rect.bottom <= innerHeight &&
    rect.left >= 0 && rect.right <= innerWidth, 'License link clipped or unfocusable');
  check(document.documentElement.scrollWidth === innerWidth, 'Chapter overflows horizontally');
  check(Math.abs(footer.getBoundingClientRect().left - pager.getBoundingClientRect().left) < 1,
    'License footer inset differs from the chapter');
  return {width: measureContent(document).width};
}

async function checkWorkbookDraft(check) {
  const root = document.querySelector('[data-workbook-descriptor]');
  const start = root.querySelector('.workbook-launch button');
  const tab = new URL(root.querySelector('.workbook-launch a').href);
  const descriptorUrl = new URL(root.dataset.workbookDescriptor, location.href);
  check(tab.searchParams.get('exercise') === descriptorUrl.pathname, 'New tab points to a different descriptor');
  async function until(predicate, message) {
    const deadline = performance.now() + 5000;
    while (!predicate() && performance.now() < deadline) {
      await new Promise(resolve => setTimeout(resolve, 25));
    }
    check(predicate(), message);
  }
  const status = root.querySelector('[role="status"]');
  const descriptor = await (await fetch(descriptorUrl)).json();
  const pinnedLab = location.pathname === '/ko/chapter-01/index.html';
  check(descriptor.fallbackProject === (pinnedLab ? 'lean-v4.35.0' : undefined),
    'Unexpected official Playground project for this chapter');
  if (!pinnedLab) check(descriptor.revision === '1', 'Unexpected book workbook revision');
  const checkOfficialLinks = container => {
    const links = container.querySelectorAll('a[href^="https://live.lean-lang.org/"]');
    check(links.length === (pinnedLab ? 1 : 0), 'Unexpected official Playground link count');
  };
  const starter = await (await fetch(new URL(descriptor.starter, descriptorUrl))).text();
  if (descriptor.chapter.startsWith('chapter-')) {
    const source = [...root.querySelectorAll('.workbook-launch a')].find(link => link.href.endsWith('.lean'));
    check(source?.href === new URL(descriptor.starter, descriptorUrl).href,
      'Workbook source link does not resolve to the published starter');
  }
  const draft = starter + '\n-- reader smoke draft';
  const savedLabel = '이 브라우저에 저장됨';
  const autosaveLabel = '자동 저장 사용 중';
  const editor = doc => doc?.querySelector('.workbook-frame')?.contentDocument?.querySelector('textarea');
  const warns = () => {
    const event = new Event('beforeunload', {cancelable: true});
    window.dispatchEvent(event);
    return event.defaultPrevented;
  };

  if (!sessionStorage.getItem('workbook-draft-smoke')) {
    start.click();
    await until(() => status.textContent === autosaveLabel, 'Workbook editor did not initialize');
    checkOfficialLinks(root);
    const input = editor(document);
    check(input.value === starter, 'Editor did not receive the committed starter');
    input.value = draft;
    input.dispatchEvent(new Event('input'));
    await until(() => status.textContent === '저장 중…', 'Dirty edit was not tracked');
    check(warns(), 'Unsaved edit did not register an exit warning');
    input.ownerDocument.defaultView.flushDraft();
    await until(() => input.dataset.savedSequence === '1' && status.textContent === savedLabel,
      'Autosave did not acknowledge the edited source');
    check(!warns(), 'Saved edit kept the exit warning');
    sessionStorage.setItem('workbook-draft-smoke', 'saved');
    location.reload();
    return false;
  }

  await until(() => start.textContent === '이어서 열기', 'Compatible draft did not offer resume');
  start.click();
  await until(() => status.textContent === savedLabel && editor(document)?.value === draft,
    'Reopened inline editor did not receive the saved source');
  const frame = root.querySelector('.workbook-frame');
  check(frame.getClientRects().length && status.getClientRects().length, 'Open editor or status missing');

  const fullscreen = window.open(tab.href, '_blank');
  check(fullscreen, 'Could not open the standalone workbook tab');
  try {
    const fullscreenStatus = () => fullscreen.document.querySelector('[role="status"]')?.textContent;
    await until(() => fullscreenStatus() === savedLabel && editor(fullscreen.document)?.value === draft,
      'Standalone workbook did not restore the inline draft');
    checkOfficialLinks(fullscreen.document);
    const reset = fullscreen.document.querySelector('.workbook-actions button');
    check(reset.textContent === '초기 코드로 되돌리기' && !reset.disabled, 'Reset is unavailable');
    fullscreen.confirm = () => true;
    reset.click();
    await until(() => fullscreenStatus() === autosaveLabel && editor(fullscreen.document)?.value === starter,
      'Reset did not restore the starter in the standalone tab');
    await until(() => status.textContent === autosaveLabel && editor(document)?.value === starter,
      'Reset did not propagate to the inline editor');
  } finally {
    fullscreen.close();
  }

  // Reopening after reset exercises storage again, rather than only the live editor state.
  const reopened = window.open(tab.href, '_blank');
  check(reopened, 'Could not reopen the standalone workbook tab');
  try {
    await until(() => reopened.document.querySelector('[role="status"]')?.textContent === autosaveLabel &&
      editor(reopened.document)?.value === starter, 'Reopening after reset restored an old draft');
  } finally {
    reopened.close();
  }
  start.click();
  check(!frame.getClientRects().length && !status.getClientRects().length, 'Collapsed editor leaves its status visible');
  return true;
}

async function checkTerms(check) {
  const wait = ms => new Promise(resolve => setTimeout(resolve, ms));
  // The Hoare triple has escaped braces in the Verso source.
  const glossaryCheck = location.search === '?terms-glossary';
  const ref = document.querySelector(glossaryCheck ? '.term-ref[data-term-id="hoare-triple"]' : '.term-ref--recall');
  check(ref && document.querySelector('.term-ref--new'), 'Missing first-use terms');
  for (let i = 0; i < 100 && !ref.hasAttribute('role'); i++) await wait(30);
  check(ref.tabIndex === 0 && ref.getAttribute('role') === 'button' &&
    ref.getAttribute('aria-haspopup') === 'dialog', 'Missing term keyboard controls');
  const dialog = document.querySelector('#term-popover');
  const key = key => document.activeElement.dispatchEvent(
    new KeyboardEvent('keydown', {key, bubbles: true, cancelable: true}));
  ref.scrollIntoView({block: 'center'});
  ref.focus();
  key('Enter');
  check(!dialog.hidden && ref.getAttribute('aria-expanded') === 'true', 'Term did not open');
  if (location.search === '?terms-print') {
    check(matchMedia('print').matches && getComputedStyle(dialog).display === 'none' &&
      ref.getClientRects().length && getComputedStyle(ref).textDecorationLine === 'none',
      'Printed term or popover visibility');
    return;
  }
  const korean = document.documentElement.lang === 'ko';
  const glossaryLink = dialog.querySelector('a[href$="#term-' + ref.dataset.termId + '"]');
  const target = (korean ? 'ko/' : '') + 'glossary/index.html#term-' + ref.dataset.termId;
  check(glossaryLink?.getAttribute('href') === target &&
    dialog.textContent.includes(korean ? '용어집' : 'Glossary'), 'Missing localized term links');
  if (glossaryCheck) {
    check(korean, 'Expected a Korean chapter');
    const page = await (await fetch(glossaryLink.href)).text();
    const glossary = new DOMParser().parseFromString(page, 'text/html');
    const row = glossary.getElementById(glossaryLink.hash.slice(1));
    check(row?.cells[2].textContent.trim() === dialog.querySelector('div').textContent.trim(),
      'Korean definition differs from the linked glossary row');
    return;
  }
  if (location.search === '?terms-dark') {
    const light = getComputedStyle(dialog).backgroundColor;
    document.documentElement.setAttribute('data-textbook-dark', '');
    check(getComputedStyle(dialog).backgroundColor !== light, 'Missing dark popover style');
  }
  const box = dialog.getBoundingClientRect();
  check(box.width > 0 && box.left >= 0 && box.right <= innerWidth && box.top >= 0 &&
    box.bottom <= innerHeight, 'Term dialog overflows viewport');
  if (innerWidth <= 768) {
    const close = dialog.querySelector('button').getBoundingClientRect();
    check(close.width >= 44 && close.height >= 44 && box.bottom === innerHeight, 'Term sheet layout');
  }
  key('Escape');
  check(dialog.hidden && document.activeElement === ref && ref.getAttribute('aria-expanded') === 'false',
    'Escape must close term and return focus');
  if (innerWidth > 768) {
    ref.dispatchEvent(new MouseEvent('mouseenter'));
    await wait(320);
    check(!dialog.hidden, 'Missing term preview');
    ref.dispatchEvent(new MouseEvent('mouseleave'));
    dialog.dispatchEvent(new MouseEvent('mouseenter'));
    await wait(320);
    check(!dialog.hidden, 'Term preview disappeared under pointer');
    key('Escape');
  }
  key(' ');
  check(!dialog.hidden, 'Space must open term');
  // A placeholder anchor without href is ordinary background, not a link.
  const background = document.createElement('a');
  document.body.append(background);
  background.click();
  check(dialog.hidden && document.activeElement === ref, 'Background must return term focus');
  background.remove();
  for (const tag of ['button', 'a']) {
    const outside = document.createElement(tag);
    if (tag === 'a') outside.href = '#';
    outside.addEventListener('click', event => event.preventDefault());
    document.body.append(outside);
    ref.click();
    outside.focus();
    outside.click();
    check(dialog.hidden && document.activeElement === outside, 'Term stole focus from ' + tag);
    outside.remove();
  }
  ref.click();
  const marker = document.querySelector('.reader-note-marker');
  marker.click();
  check(dialog.hidden && marker.getAttribute('aria-expanded') === 'true', 'Note must dismiss term');
  check(document.activeElement === document.querySelector('.reader-note-card:not([hidden]) .reader-note-close'),
    'Term stole focus from reader note');
  ref.click();
  check(!dialog.hidden && marker.getAttribute('aria-expanded') === 'false', 'Term must dismiss note');
  dialog.querySelector('button').click();
  check(dialog.hidden && document.activeElement === ref, 'Term close button must return focus');

  document.querySelector('.passage-picker').click();
  ref.dispatchEvent(new MouseEvent('mouseenter'));
  ref.click();
  await wait(320);
  const copy = document.querySelector('.study-selection:not([hidden]) a');
  check(dialog.hidden && document.activeElement === copy && copy.hash === '#' + ref.closest('[data-passage]').id,
    'Term must leave the selected passage and focus on its copy link');
  ref.focus();
  ref.addEventListener('keydown', event => event.preventDefault(), {capture: true, once: true});
  key('Enter');
  check(dialog.hidden, 'A canceled keydown must not activate the term');
}

// Check Chromium's actual A4 page box. Emulating print CSS alone skips shrink-to-fit.
async function checkPrintedPage(check, report) {
  await document.fonts.ready;
  const content = [...document.querySelectorAll('.math.display > .katex-display, .table-scroll > table')];
  const styles = content.map(el => el.getAttribute('style'));
  let pageWidth, points, overflow;
  matchMedia('print').addEventListener('change', event => {
    if (!event.matches) return;
    pageWidth = document.body.getBoundingClientRect().width;
    const normal = document.querySelector('main p[data-passage]');
    const printable = (210 - 2 * 18) * 96 / 25.4;
    points = parseFloat(getComputedStyle(normal).fontSize) * 72 / 96 * printable / pageWidth;
    overflow = Math.max(0, ...content.map(el => el.getBoundingClientRect().width - el.parentElement.clientWidth));
  });
  window.addEventListener('afterprint', () => {
    try {
      check(Math.abs(points - 10.5) < .1, 'A4 prose shrank to ' + points + 'pt at ' + pageWidth + 'px');
      check(overflow <= 1, 'Clipped print content by ' + overflow + 'px');
      check(content.every((el, i) => el.getAttribute('style') === styles[i]), 'Print retained scaling');
      report('passed', {points, pageWidth, overflow});
    } catch (error) {
      report(error.message);
    }
  }, {once:true});
  report('print-ready');
}

function checkDarkHints(check) {
  const luminance = color => {
    const [r, g, b] = color.match(/[\d.]+/g).slice(0, 3).map(channel => {
      const c = Number(channel) / 255;
      return c <= .04045 ? c / 12.92 : ((c + .055) / 1.055) ** 2.4;
    });
    return .2126 * r + .7152 * g + .0722 * b;
  };
  const opened = [...document.querySelectorAll('main details:not([open])')];
  opened.forEach(el => { el.open = true; });
  const hints = document.querySelectorAll('.reading-detail[open] p[data-passage], .facilitator-hint');
  if (location.pathname.includes('chapter-02')) check(hints.length, 'Missing hint fixture');
  const labels = document.querySelectorAll('.reading-detail > summary, .chapter-appendix > summary h2, ' +
    '.chapter-guide p, .math-block > p:first-child > strong:first-child, .agenda-label');
  for (const hint of [...hints, ...labels]) {
    let surface = hint;
    while (getComputedStyle(surface).backgroundColor === 'rgba(0, 0, 0, 0)') surface = surface.parentElement;
    const bg = getComputedStyle(surface).backgroundColor;
    check(bg.startsWith('rgb('), 'Expected an opaque hint surface, got ' + bg);
    const a = luminance(getComputedStyle(hint).color);
    const b = luminance(bg);
    const contrast = (Math.max(a, b) + .05) / (Math.min(a, b) + .05);
    check(contrast >= 4.5, 'Dark hint contrast ' + contrast + ' for ' + hint.id);
  }
  opened.forEach(el => { el.open = false; });
}

async function checkPaletteReturn(check, trigger) {
  const key = name => document.activeElement.dispatchEvent(
    new KeyboardEvent('keydown', {key:name, ctrlKey:name === 'k', bubbles:true, cancelable:true}));
  key('k');
  check(document.activeElement.matches('.command-palette input'), 'Palette did not take focus');
  const closed = new Promise(resolve =>
    document.querySelector('.command-palette').addEventListener('close', resolve, {once:true}));
  key('Escape');
  await closed;
  check(document.activeElement === trigger, 'Palette lost focus from ' + (trigger.id || trigger.className));
}

async function checkReaderTools(check) {
  const root = document.documentElement;
  const passage = document.querySelector('main section > p[data-passage]:not(.lean-meta)');
  const width = passage.getBoundingClientRect().width;
  if (location.search === '?ui-print') {
    document.querySelector('.reader-theme').click();
    document.querySelector('.reader-theme').click();
    check(root.hasAttribute('data-textbook-dark') && matchMedia('print').matches &&
      getComputedStyle(document.body).backgroundColor === 'rgb(255, 255, 255)' &&
      getComputedStyle(document.body).colorScheme === 'light',
      'Missing light print palette');
    for (const selector of ['header', '#toc', '.reader-tools', '.context-lane', '.study', '.chapter-pager']) {
      check(getComputedStyle(document.querySelector(selector)).display === 'none', 'Print shows ' + selector);
    }
    const wrapper = document.createElement('div');
    wrapper.className = 'table-scroll';
    wrapper.innerHTML = '<table style="min-width:2000px"><tr><td>Wide</td></tr></table>';
    document.body.append(wrapper);
    const table = wrapper.firstChild;
    window.dispatchEvent(new Event('beforeprint'));
    check(table.getBoundingClientRect().width <= wrapper.clientWidth + 1, 'Wide table overflow');
    window.dispatchEvent(new Event('afterprint'));
    check(table.getAttribute('style') === 'min-width:2000px', 'Table style changed after print');
    wrapper.remove();
    return;
  }
  if (innerWidth === 1440) {
    check(width >= 760 && width <= 820, 'Prose width ' + width);
  }
  check(root.scrollWidth <= innerWidth, 'Page overflow ' + (root.scrollWidth - innerWidth));
  const wait = ms => new Promise(resolve => setTimeout(resolve, ms));
  const key = (key, mods = {}) => document.activeElement.dispatchEvent(
    new KeyboardEvent('keydown', {key, bubbles:true, cancelable:true, ...mods}));
  const ko = root.lang === 'ko';
  const lane = document.querySelector('.context-lane');
  check(!!lane.offsetWidth === (innerWidth === 1440), 'Unexpected rail visibility');
  if (innerWidth === 390) check(Math.abs(width - 360) < 1, 'Mobile inset changed');
  const theme = document.querySelector('.reader-theme');
  for (const dark of [false, true, matchMedia('(prefers-color-scheme: dark)').matches]) {
    theme.click();
    if (dark) checkDarkHints(check);
    check(root.hasAttribute('data-textbook-dark') === dark, 'Theme cycle');
  }
  const details = [...document.querySelectorAll('details')];
  const initial = details.map(d => d.open);
  const restored = () => details.every((d, i) => d.open === initial[i]);
  check(initial.includes(false) && initial.includes(true), 'Need mixed print fixture');
  window.dispatchEvent(new Event('beforeprint'));
  check(restored(), 'Default print disclosed answers');
  window.dispatchEvent(new Event('afterprint'));
  document.querySelector('.print-expand').checked = true;
  window.dispatchEvent(new Event('beforeprint'));
  window.dispatchEvent(new Event('beforeprint'));
  check(details.every(d => d.open), 'Missing expanded content');
  window.dispatchEvent(new Event('afterprint'));
  check(restored(), 'Print did not restore disclosures');

  const prior = history.length;
  const heading = document.querySelectorAll('main h2[id]')[1];
  heading.scrollIntoView();
  await wait(150);
  const current = lane.querySelectorAll('[aria-current=location]');
  check(current.length === 1 && current[0].hash === '#' + heading.id && history.length === prior,
    'Scroll position or history changed');
  check(JSON.parse(localStorage.getItem('pl-reader:recent:' + root.lang)).sectionId === heading.id,
    'Reading location missing');

  if (location.pathname.includes('chapter-04')) {
    const link = document.querySelector('[data-passage] a[href$="chapter-02/index.html#ch02-s1"]');
    const card = document.querySelector('.xref-preview');
    const term = document.querySelector('.term-ref[role=button]');
    link.focus();
    for (let i = 0; i < 60 && card.hidden; i++) await wait(40);
    check(!card.hidden && card.textContent.includes('2.2') && !card.querySelector('[id]'),
      'Incorrect result in a section with two definitions');
    term.click();
    check(card.hidden && !document.querySelector('.term-popover').hidden, 'Term must dismiss result');
    await checkPaletteReturn(check, term);
    term.click();
    link.dispatchEvent(new MouseEvent('mouseover', {bubbles:true}));
    await wait(270);
    check(!card.hidden && document.querySelector('.term-popover').hidden, 'Result must dismiss term');
    key('Escape');
    check(card.hidden, 'Escape left result open');
    document.querySelector('.passage-picker').click();
    link.dispatchEvent(new MouseEvent('mouseover', {bubbles:true}));
    link.click();
    await wait(270);
    check(card.hidden && !document.querySelector('.study-selection').hidden, 'Picker lost to result');
    key('Escape');
  }
  if (location.pathname.includes('chapter-02')) {
    const palette = document.querySelector('.command-palette');
    const input = palette.querySelector('input');
    const results = palette.querySelector('[role=listbox]');
    theme.focus();
    key('k', {ctrlKey:true, isComposing:true});
    check(!palette.open, 'IME shortcut');
    key('k', {metaKey:true});
    check(palette.open && document.activeElement === input, 'Meta-K focus');
    key('Escape');
    await wait(80);
    check(!palette.open && document.activeElement === theme, 'Palette focus restoration');
    key('k', {ctrlKey:true});
    check(palette.open, 'Ctrl-K');
    for (let i = 0; i < 60 && !results.children.length; i++) await wait(40);
    const prefix = ko ? 'ko/' : '';
    const lemma = prefix + 'chapter-02/index.html#ch02-s3-p-lemma-2-6';
    for (const [query, expected] of [
      ['sequenceExecution', 'lean/Determinacy.html#sequenceExecution'],
      [ko ? 'abstract syntax' : '추상 구문', prefix + 'glossary/index.html#term-abstract-syntax'],
      [ko ? 'sequence inversion' : '순차 역전', lemma], ['2.6', lemma],
    ]) {
      input.value = query;
      input.dispatchEvent(new Event('input'));
      check(results.firstChild?.getAttribute('href') === expected, 'Wrong destination for ' + query);
    }
    key('ArrowDown');
    check(results.children[1]?.getAttribute('aria-selected') === 'true', 'ArrowDown');
    key('ArrowUp');
    let destination;
    results.addEventListener('click', event => {
      event.preventDefault();
      destination = event.target.getAttribute('href');
    }, {once:true});
    key('Enter');
    check(!palette.open && destination === lemma, 'Enter destination');
    await wait(80);
  }
  passage.scrollIntoView({block:'center'});
  const before = passage.textContent;
  const start = document.querySelector('.passage-launch');
  start.click();
  check(document.activeElement.closest('.passage-actions'), 'Keyboard action focus');
  const outside = document.createElement('button');
  document.body.append(outside);
  outside.focus({preventScroll:true});
  check(document.querySelector('.passage-actions').hidden, 'Passage actions remained after focus left');
  outside.remove();
  start.click();
  key('ArrowDown');
  await checkPaletteReturn(check, document.querySelector('.passage-active'));
  start.click();
  key('ArrowDown');
  key('Escape');
  check(document.activeElement.matches('[data-passage]'), 'Keyboard passage return');
  passage.scrollIntoView({block:'center'});
  const bar = document.querySelector('.passage-actions');
  passage.dispatchEvent(new PointerEvent('pointerover', {bubbles:true}));
  await wait(380);
  check(!bar.hidden && !bar.closest('[data-passage]') && before === passage.textContent, 'Passage bar');
  const text = passage.getBoundingClientRect(), actions = bar.getBoundingClientRect();
  check(text.width === width && root.scrollWidth === root.clientWidth, 'Passage layout shifted');
  check(innerWidth === 390 ? actions.top >= text.bottom :
    actions.left >= text.right && actions.right <= lane.getBoundingClientRect().left,
    'Passage actions outside their gutter');
  bar.querySelector('[aria-pressed]').click();
  check(bar.querySelector('[aria-pressed=true]') && bar.querySelector('[role=status]').textContent,
    'Missing local hint');
  bar.querySelector('button').click();
  const menu = document.querySelector('.study-selection');
  check(!menu.hidden && menu.querySelector('a').hash === '#' + passage.id, 'Wrong selected passage');
  menu.querySelector('button').click();
  check(document.querySelector('.reader-composer[open] blockquote:not([hidden])'), 'Composer missing quote');
  return {width};
}

async function checkAnnotations(check) {
  const [old, moved] = document.querySelectorAll('main section > p[data-passage][id]:not(.lean-meta)');
  const exactQuote = 'the original derivation';
  const prefix = 'We will revisit ';
  const suffix = ' after the exercise.';
  old.textContent = 'Unrelated [' + exactQuote + ']!';
  moved.textContent = prefix + exactQuote + suffix;
  const key = 'pl-reader:annotations:v1';
  const startOffset = prefix.length;
  const endOffset = startOffset + exactQuote.length;
  const now = new Date().toISOString();
  const item = {id: 'reader-smoke', unitPath: 'chapter-01/', passageId: old.id, exactQuote, prefix, suffix,
    startOffset, endOffset, color: 'amber', note: 'Review this derivation', createdAt: now, updatedAt: now};
  const seeded = JSON.stringify({version: 1, items: [item]});
  try {
    localStorage.setItem(key, seeded);
    window.dispatchEvent(new StorageEvent('storage', {key, newValue: seeded, storageArea: localStorage}));
    const mark = moved.querySelector('mark.pl-user-highlight');
    check(mark?.textContent === exactQuote && !old.querySelector('mark.pl-user-highlight'),
      'Annotation did not follow the strongest context');
    const range = document.createRange();
    range.selectNodeContents(mark.firstChild);
    const selection = getSelection();
    selection.removeAllRanges();
    selection.addRange(range);
    document.dispatchEvent(new Event('selectionchange'));
    await new Promise(resolve => requestAnimationFrame(resolve));
    const mint = document.querySelector('.pl-highlight-toolbar:not([hidden]) button[data-hl-color="mint"]');
    check(mint, 'Annotation selection toolbar missing');
    mint.click();
    const {items} = JSON.parse(localStorage.getItem(key));
    check(items.length === 1 && items[0].id === item.id && items[0].color === 'mint' && items[0].note === item.note,
      'Identical selection did not update the restored annotation');
  } finally {
    localStorage.removeItem(key);
  }
}
