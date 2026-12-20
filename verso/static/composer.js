(() => {
  const panel = document.querySelector('.study');
  if (!panel) return;
  const edition = document.documentElement.lang === 'ko' ? 'ko/' : '';
  const t = (en, ko) => edition ? ko : en;
  const {session, revision, intakeEndpoint, intakeSitekey} = panel.dataset;
  const chapterSlug = panel.dataset.slug || ('chapter-' + session);
  const chapterTag = panel.dataset.tag || ('Session ' + session);
  const intake = Boolean(intakeEndpoint && intakeSitekey);
  const sections = [...panel.closest('main').querySelectorAll('h1[id], h2[id], h3[id]')].filter(h => !panel.contains(h));
  const root = 'https://github.com/Maokami/programming-languages';
  const nameOf = h => h.textContent.replace(/🔗/g, '').trim();
  const dialog = document.createElement('dialog');
  dialog.className = 'reader-composer'; dialog.lang = document.documentElement.lang;
  dialog.setAttribute('aria-labelledby', 'composer-title');
  dialog.innerHTML = `<form>
    <div class="composer-heading"><div><small></small><h2 id="composer-title"></h2></div><button type="button" class="dismiss" aria-label="${t('Close editor', '작성 창 닫기')}">×</button></div>
    <label>${t('Link to', '연결 위치')}<select name="section"></select></label>
    <blockquote hidden></blockquote>
    <label>${t('Title (one line, up to 120 characters)', '제목 (한 줄, 120자 이내)')}<input name="subject" required></label>
    <label><span class="prompt"></span><textarea name="message" rows="5" required></textarea></label>
    <label>${t('Name to credit in the book (optional)', '책에 표시할 이름 (선택)')}<input name="credit" maxlength="40" autocomplete="off" placeholder="${t('Leave blank for Anonymous reader', '비워 두면 익명 독자로 표시')}"></label>
    <p class="credit-notice">${t('The name you enter will be published in the book. Leave blank to appear as “Anonymous reader”. Links and @mentions are not allowed.', '입력한 이름은 책에 공개됩니다. 비워 두면 ‘익명 독자’로 표시됩니다. 링크와 @멘션은 넣을 수 없습니다.')}</p>
    <details class="math-help"><summary>${t('Insert a formula', '수식 넣기')}</summary>
      <div class="quote-choices"><span>${t('From this passage', '이 문단의 수식')}</span><div></div></div>
      <span>${t('Common notation', '자주 쓰는 표기')}</span><div class="math-examples"></div>
      <p>${t('Choose a formula and edit its letters, or type LaTeX between <code>$</code> signs. Use <code>$$</code> on separate lines for display math.', '수식을 골라 수정하거나 <code>$</code> 사이에 LaTeX를 입력하세요. 여러 줄 수식은 앞뒤 줄에 <code>$$</code>를 씁니다.')}</p>
    </details>
    <div class="math-preview" hidden><small>${t('Math preview', '수식 미리보기')}</small><div></div></div>
    <p>${t('Submitting creates a public GitHub Issue. Leave out personal information.', '제출하면 공개 GitHub Issue에 등록됩니다. 개인정보는 넣지 마세요.')}</p>
    <p class="handoff" ${intake ? 'hidden' : ''}>${t('Write in English or Korean. Sign in to GitHub to review and post publicly.', 'GitHub에서 내용을 확인한 뒤 공개 글로 게시합니다.')}</p>
    <label class="public-consent" ${intake ? '' : 'hidden'}><input type="checkbox" name="consent"> ${t('Publish this text and its passage link as a public GitHub issue under the textbook bot’s name. Leave out personal information. Only maintainers can edit it after submission.', '작성한 내용과 문단 링크가 교재 봇 이름으로 공개 GitHub 이슈에 게시됩니다. 개인정보는 넣지 마세요. 접수 후에는 관리자만 수정할 수 있습니다.')}</label>
    <div class="intake-challenge" ${intake ? '' : 'hidden'}></div>
    <p class="intake-status" role="status"></p>
    <p class="long-draft" hidden>${t('This draft and its quote are too long for the GitHub link. Copy them and paste into the GitHub form.', '초안과 인용이 GitHub 링크에 담기에는 깁니다. 복사한 뒤 GitHub 입력란에 붙여 넣으세요.')} <button type="button" class="copy">${t('Copy draft', '초안 복사')}</button></p>
    <p class="contribution-terms">${t("By submitting a contribution (a pull request, a feedback issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.", '기여(PR, 의견 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다.')}</p>
    <footer><button type="button" class="cancel">${t('Close', '닫기')}</button><button type="submit" class="primary">${t('Review on GitHub ↗', 'GitHub에서 확인')}</button></footer>
  </form>`;
  document.body.append(dialog);
  const form = dialog.querySelector('form');
  const subject = form.elements.subject;
  const select = form.elements.section, message = form.elements.message;
  const credit = form.elements.credit;
  const consent = form.elements.consent;
  const CREDIT_LINK = /:\/\/|\bwww\.|\b(?:mailto|javascript|data):|\b[a-z0-9](?:[a-z0-9-]*[a-z0-9])?\.(?:com|org|net|io|dev|kr|edu|gov|co|me|ai|app|gg|xyz|info|biz|tv|cc|uk|jp|de|fr|cn|page|site|link|ly|to|sh|ac|or|re|go|ne)\b/i;
  const CREDIT_AUTOLINK = /(?:^|[\s(\[{'".,:;!?/])#\d+\b/;
  const submit = dialog.querySelector('.primary');
  const status = dialog.querySelector('.intake-status');
  const quoteBox = dialog.querySelector('blockquote');
  const help = dialog.querySelector('.math-help');
  const choices = help.querySelector('.quote-choices');
  const preview = dialog.querySelector('.math-preview');
  function formulaButton(tex, label) {
    const button = document.createElement('button');
    button.type = 'button';
    button.setAttribute('aria-label', 'Insert ' + label);
    button.title = label;
    studyMath.typeset(button, tex);
    button.onclick = () => {
      message.setRangeText('$' + tex + '$', message.selectionStart, message.selectionEnd, 'end');
      message.focus();
      update();
    };
    return button;
  }
  for (const [label, tex] of [
    ['evaluation judgment', String.raw`\sigma \vdash e \Downarrow v`],
    ['one transition', String.raw`\langle c,\sigma\rangle \to \langle c',\sigma'\rangle`],
    ['state update', String.raw`\sigma[x \mapsto v]`],
    ['typing judgment', String.raw`\Gamma \vdash t : T`],
    ['lambda abstraction', String.raw`\lambda x.\,t`],
  ]) help.querySelector('.math-examples').append(formulaButton(tex, label));
  function showQuote() {
    passageOption.hidden = !passage;
    passageOption.disabled = !passage;
    passageOption.value = passage || '';
    if (passage) select.value = passage;
    const formulas = studyMath.render(quoteBox, quoted);
    quoteBox.hidden = !quoted;
    choices.hidden = !formulas.length;
    choices.querySelector('div').replaceChildren(...formulas.map(tex => formulaButton(tex, tex)));
  }
  for (const [index, h] of sections.entries()) {
    select.add(new Option(index === 0 ? t('This whole chapter', '이 장 전체') : nameOf(h), h.id));
  }
  const passageOption = new Option(t('Linked passage', '문단 연결'));
  passageOption.hidden = true;
  select.add(passageOption);
  const publicChapter = new URL("https://maokami.github.io/programming-languages/" + edition + chapterSlug + "/");
  let copiedBody;
  let mode, quoted, passage, focusOrigin, draftScope, currentSelection;
  let attempt, busy, done, widget, challengeToken, challengeLoader;
  const legacyDraftKey = () => 'pl-composer:' + edition + session + ':' + mode;
  const draftKey = () => legacyDraftKey() + ':' + draftScope;
  function legacyDraft() {
    try {
      const draft = JSON.parse(sessionStorage.getItem(legacyDraftKey()));
      if (draft && (draft.passage || 'chapter') === draftScope) return draft;
    } catch {}
    return null;
  }
  function storeDraft() {
    if (done) return;
    try {
      sessionStorage.setItem(draftKey(), JSON.stringify({subject:subject.value, text:message.value, credit:credit.value, section:select.value, quote:quoted, passage, attempt}));
      return true;
    } catch { return false; }
  }
  function open(modeName, selection) {
    if (dialog.open) return;
    focusOrigin = (selection && document.getElementById(selection.passage)) || document.activeElement;
    if (selection && focusOrigin.matches('[data-passage]')) focusOrigin.tabIndex = -1;
    mode = modeName;
    currentSelection = selection;
    draftScope = selection?.passage || 'chapter';
    let draft;
    try {
      draft = JSON.parse(sessionStorage.getItem(draftKey()));
    } catch {}
    draft ??= legacyDraft() ?? {};
    select.value = selection?.id || draft.section || sections[0].id;
    if (select.selectedIndex < 0) select.selectedIndex = 0;
    quoted = (draft.attempt ? draft.quote : selection?.quote || draft.quote) || '';
    passage = draft.attempt ? draft.passage : selection ? selection.passage : draft.passage;
    subject.value = draft.subject || '';
    message.value = draft.text || '';
    credit.value = draft.credit || '';
    attempt = draft.attempt;
    done = false;
    consent.checked = Boolean(attempt);
    status.textContent = attempt ? pendingMessage : '';
    help.open = false;
    showQuote();
    quoteBox.scrollTop = 0;
    const question = mode === 'question';
    submit.textContent = t('Continue to GitHub Issue ↗', 'GitHub Issue에서 확인 ↗');
    dialog.querySelector('small').textContent = nameOf(sections[0]);
    dialog.querySelector('h2').textContent = question ? t('Ask a question', '질문 남기기') : t('Suggest a correction', '정정 제안');
    dialog.querySelector('.prompt').textContent = question ? t('What would you like to ask?', '무엇이 궁금한가요?') : t('What would you change?', '어디를 고치면 좋을까요?');
    message.placeholder = question ? t('Which step is unclear?', '어느 단계에서 막혔나요?') : t('Describe the change and why it would help.', '바꾸려는 내용과 이유를 적어 주세요.');
    subject.placeholder = question ? t('What is your question about?', '어떤 내용에 대한 질문인가요?') : t('Briefly name the correction', '예: 정의 1.1에서 ‘산술식’과 ‘식’의 관계 설명');
    dialog.showModal(); (subject.value ? message : subject).focus();
    update();
    if (intake) void prepareChallenge();
  }
  function payload() {
    const sectionURL = new URL(publicChapter); sectionURL.hash = passage || select.value;
    const creditName = credit.value.trim();
    const body = [message.value.trim(), quoted && '> ' + quoted.replaceAll('\n', '\n> '),
      sectionURL.href, 'Session: ' + session, 'Edition: ' + (edition ? 'ko' : 'en'), 'Revision: ' + revision,
      'Kind: ' + mode, creditName && 'Credit: ' + creditName].filter(Boolean).join('\n\n');
    const target = new URL(root + '/issues/new');
    target.searchParams.set('template', mode + '.md');
    target.searchParams.set('title', '[' + chapterTag + '] ' + subject.value.trim());
    target.searchParams.set('body', body);
    return {target, body};
  }
  function creditError() {
    const value = credit.value.trim();
    if (!value) return '';
    if (Array.from(value).length > 40) return t('Keep the credit name within 40 characters.', '표시 이름은 40자 이내로 입력해 주세요.');
    if (value.includes('@') || CREDIT_LINK.test(value) || CREDIT_AUTOLINK.test(value)) {
      return t('Links, @mentions, and issue numbers (#12) are not allowed in the credit name.', '표시 이름에는 링크, @멘션, 이슈 번호(#12)를 넣을 수 없습니다.');
    }
    return '';
  }
  function update() {
    const tooLong = Array.from(subject.value.trim()).length > 120;
    subject.setCustomValidity(tooLong ? t('Shorten the title to 120 characters.', '제목을 120자 이내로 줄여 주세요.') : '');
    const badCredit = creditError();
    credit.setCustomValidity(badCredit);
    const formulas = studyMath.render(preview.lastElementChild, message.value);
    preview.hidden = !formulas.length;
    if (intake || attempt) {
      subject.disabled = message.disabled = select.disabled = credit.disabled = Boolean(attempt || busy || done);
      for (const button of help.querySelectorAll('button')) button.disabled = message.disabled;
      consent.disabled = busy || done;
      submit.textContent = attempt ? t('Check this submission again', '이 접수 다시 확인') : t('Submit feedback', '의견 보내기');
      submit.disabled = !intake || busy || done || !consent.checked || !challengeToken
        || !subject.value.trim() || !message.value.trim() || tooLong || Boolean(badCredit)
        || message.value.length > 4000 || quoted.length > 1500;
      if (badCredit) {
        status.textContent = badCredit;
        status.dataset.validationError = '1';
      } else if (message.value.length > 4000 || quoted.length > 1500) {
        status.textContent = t('Use up to 4,000 characters of feedback and 1,500 characters of quoted text. Choose a section or a shorter passage to reduce the quote.', '의견은 4,000자, 인용은 1,500자까지 가능합니다. 절을 선택하거나 더 짧은 문단을 인용해 주세요.');
        status.dataset.validationError = '1';
      } else if (status.dataset.validationError) {
        status.textContent = attempt ? pendingMessage : '';
        delete status.dataset.validationError;
      }
      dialog.querySelector('.long-draft').hidden = true;
      storeDraft();
      return;
    }
    const {target, body} = payload();
    const needsCopy = target.href.length >= 7000;
    dialog.querySelector('.long-draft').hidden = !needsCopy;
    dialog.querySelector('.copy').textContent = copiedBody === body ? t('Copied', '복사됨') : t('Copy draft', '초안 복사');
    dialog.querySelector('.primary').disabled = !subject.value.trim() || !message.value.trim() || Boolean(badCredit) || (needsCopy && copiedBody !== body);
    storeDraft();
  }
  subject.addEventListener('input', update);
  message.addEventListener('input', update);
  credit.addEventListener('input', update);
  consent.addEventListener('change', update);
  select.onchange = () => { quoted = ''; passage = ''; showQuote(); update(); };
  dialog.querySelector('.copy').onclick = async () => {
    const {body} = payload();
    try { await navigator.clipboard.writeText(body); }
    catch { if (window.prompt(t('Copy the full draft, then choose OK.', '초안을 복사한 뒤 확인을 누르세요.'), body) === null) return; }
    copiedBody = body;
    update();
  };
  const pendingMessage = t('The result is unknown. Your draft is saved. Check this submission again to avoid creating a duplicate.', '접수 결과를 확인하지 못했습니다. 초안이 저장되었습니다. 중복 제출을 피하려면 이 접수를 다시 확인해 주세요.');
  async function prepareChallenge() {
    if (widget !== undefined) return;
    try {
      if (!window.turnstile) {
        challengeLoader ??= new Promise((resolve, reject) => {
          const script = document.createElement('script');
          script.src = 'https://challenges.cloudflare.com/turnstile/v0/api.js?render=explicit';
          script.onload = resolve;
          script.onerror = () => { script.remove(); reject(new Error()); };
          document.head.append(script);
        });
        await challengeLoader;
      }
      if (!dialog.open || widget !== undefined) return;
      widget = window.turnstile.render(dialog.querySelector('.intake-challenge'), {
        sitekey: intakeSitekey, action: 'reader-feedback', language: edition ? 'ko' : 'en', size: 'compact',
        callback: token => { challengeToken = token; update(); },
        'expired-callback': () => { challengeToken = ''; update(); },
        'error-callback': () => {
          challengeToken = '';
          if (!attempt) status.textContent = t('Verification is unavailable. Your draft is saved.', '제출 확인을 불러올 수 없습니다. 초안이 저장되었습니다.');
          update();
        },
      });
    } catch {
      challengeLoader = undefined;
      if (!attempt) status.textContent = t('Verification is unavailable. Close and reopen the form to retry. Your draft is saved.', '제출 확인을 불러올 수 없습니다. 작성 창을 닫았다가 다시 열어 주세요. 초안이 저장되었습니다.');
    }
  }

  async function send() {
    const previouslyUncertain = Boolean(attempt);
    if (!navigator.onLine) {
      status.textContent = attempt ? pendingMessage : t('Offline. Nothing was sent. Your draft is saved.', '오프라인입니다. 전송되지 않았으며 초안이 저장되었습니다.');
      return;
    }
    const creditName = credit.value.trim();
    attempt ??= {
      id: crypto.randomUUID(), mode, edition: edition ? 'ko' : 'en', session, revision,
      anchor: passage || select.value, quote: quoted, title: subject.value.trim(), text: message.value.trim(),
      consent: true, ...(creditName ? {credit: creditName} : {}),
    };
    if (!storeDraft()) {
      if (!previouslyUncertain) attempt = undefined;
      status.textContent = t('This tab could not save the draft for a safe retry. Nothing was sent by this attempt.', '이 탭에 재시도용 초안을 저장할 수 없어 이번 시도는 전송하지 않았습니다.');
      return;
    }
    busy = true;
    update();
    status.textContent = t('Checking submission…', '접수 확인 중…');
    const token = challengeToken;
    challengeToken = '';
    try {
      const response = await fetch(intakeEndpoint, {
        method: 'POST', credentials: 'omit', redirect: 'error',
        headers: {'Content-Type': 'application/json'}, signal: AbortSignal.timeout(22000),
        body: JSON.stringify({...attempt, token, retry: previouslyUncertain}),
      });
      const reply = await response.json();
      if (response.ok && reply.status === 'received' && Number.isSafeInteger(reply.number) && reply.number > 0
          && reply.url === root + '/issues/' + reply.number) {
        done = true;
        attempt = undefined;
        try {
          if (legacyDraft()) sessionStorage.removeItem(legacyDraftKey());
          sessionStorage.removeItem(draftKey());
        } catch {}
        const link = document.createElement('a');
        link.href = reply.url;
        link.textContent = '#' + reply.number;
        status.replaceChildren(t('Received · Public notes appear after review', '접수됨 · 공개 메모는 검토 후 표시'), ' ', link);
      } else if (response.status === 422 && reply.status === 'not_sent' && reply.reason === 'location') {
        const fromOlderRevision = attempt.revision !== revision;
        attempt = undefined;
        consent.checked = false;
        if (fromOlderRevision) {
          quoted = currentSelection?.quote || '';
          passage = currentSelection?.passage || '';
          if (!passage && select.value === passageOption.value) select.selectedIndex = 0;
          showQuote();
        }
        status.textContent = fromOlderRevision
          ? t('The earlier draft was not sent. Review the current passage before submitting.', '이전 초안은 전송되지 않았습니다. 현재 문단을 확인한 뒤 제출해 주세요.')
          : t('Nothing was sent. Reload the chapter to update the passage location. Your draft is saved.', '전송되지 않았습니다. 초안은 저장되었습니다. 장을 새로고침해 문단 위치를 갱신하세요.');
      } else if (!previouslyUncertain && (reply.status === 'not_sent' || reply.status === 'blocked')) {
        attempt = undefined;
        status.textContent = response.status === 429
            ? t('Nothing was sent. The submission limit was reached. Try again later.', '전송되지 않았습니다. 접수 한도에 도달했습니다. 나중에 다시 시도해 주세요.')
            : t('Nothing was sent. Your draft is saved. Verify and try again.', '전송되지 않았습니다. 초안이 저장되었습니다. 제출 확인 후 다시 시도해 주세요.');
      } else {
        status.textContent = pendingMessage;
      }
    } catch {
      status.textContent = pendingMessage;
    } finally {
      busy = false;
      update();
      if (widget !== undefined) window.turnstile.reset(widget);
    }
  }

  form.onsubmit = async e => {
    e.preventDefault();
    if (submit.disabled) return;
    if (intake) { await send(); return; }
    const {target} = payload();
    if (target.href.length >= 7000) target.searchParams.delete('body');
    window.open(target.href, '_blank', 'noopener,noreferrer');
  };
  for (const b of dialog.querySelectorAll('.cancel,.dismiss')) b.onclick = () => { if (!busy) dialog.close(); };
  dialog.addEventListener('cancel', event => { if (busy) event.preventDefault(); });
  dialog.addEventListener('close', () => {
    if (!dialog.open) focusOrigin?.focus?.({preventScroll:true});
  });
  panel.addEventListener('click', event => {
    const el = event.target.closest('[data-compose]');
    if (!el || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey || !dialog.showModal) return;
    event.preventDefault();
    open(el.dataset.compose);
  });
  panel.addEventListener('compose', e => open(e.detail.mode, e.detail.selected));
})();
