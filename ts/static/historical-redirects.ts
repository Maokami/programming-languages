(() => {
  const RESULT_KEY = /(-p-(?:definition|lemma|theorem|proposition|corollary|example|exercise)-)([^-]+)-(\d+.*)$/;
  const PATH_SLUG = /\/(chapter-\d\d|appendix-a[1-7])(?:\/(?:index\.html)?)?$/;

  function resolveHistoricalRedirect(
    config: HistoricalRedirectConfig | null | undefined,
    options: RedirectOptions | null | undefined,
  ): string | null {
    if (!config || !options || !options.slug) return null;
    const {
      slug,
      hash = '',
      hasElement = () => false,
      isKorean = false,
      pathname = '',
      protocol = '',
      baseURI = '',
    } = options;
    const rule = config.chapters && config.chapters[slug];
    const retired = Boolean(rule && rule.retired);
    const translated = new Set(config.translated || []);
    const useIndexFile = protocol === 'file:' || pathname.endsWith('/index.html');

    function formatTarget(targetSlug: string, targetHash: string): string {
      const edition = isKorean && translated.has(targetSlug) ? 'ko/' : '';
      const file = useIndexFile ? 'index.html' : '';
      const suffix = targetHash ? '#' + targetHash : '';
      const relative = edition + targetSlug + '/' + file + suffix;
      return baseURI ? new URL(relative, baseURI).href : relative;
    }

    let anchor = '';
    if (hash) {
      try {
        anchor = decodeURIComponent(hash.startsWith('#') ? hash.slice(1) : hash);
      } catch {
        return retired && rule ? formatTarget(rule.target, '') : null;
      }
    }

    if (!anchor) {
      return retired && rule ? formatTarget(rule.target, '') : null;
    }

    if (!retired && hasElement(anchor)) {
      return null;
    }

    const exact = config.fragments && config.fragments[slug] && config.fragments[slug][anchor];
    if (exact) {
      return formatTarget(exact[0], exact[1]);
    }

    if (!rule) {
      return null;
    }

    const oldPrefix = rule.from;
    const newPrefix = rule.to;
    if (anchor === oldPrefix) {
      return retired ? formatTarget(rule.target, newPrefix) : null;
    }

    if (anchor.startsWith(oldPrefix + '-')) {
      let rewritten = newPrefix + anchor.slice(oldPrefix.length);
      const match = RESULT_KEY.exec(rewritten);
      if (match && match[2] === rule.fromNum && rule.toNum) {
        rewritten = rewritten.slice(0, match.index) + match[1] + rule.toNum + '-' + match[3];
      }
      const sections = rule.sections || [];
      if (!retired && sections.length > 0) {
        const sectionId = rewritten.split('-p-', 1)[0];
        if (!sections.includes(sectionId)) {
          return null;
        }
      }
      return formatTarget(rule.target, rewritten);
    }

    return retired ? formatTarget(rule.target, anchor) : null;
  }

  function detectSlug(doc: Document, loc: Location): string {
    const meta = doc.querySelector<HTMLMetaElement>('meta[name="historical-redirect-slug"]');
    if (meta && meta.content) return meta.content;
    const panel = doc.querySelector<HTMLElement>('main .study');
    if (panel && panel.dataset && panel.dataset.slug) return panel.dataset.slug;
    const match = PATH_SLUG.exec(loc.pathname || '');
    return match ? match[1] : '';
  }

  function checkAndRedirect(
    doc: Document | null,
    loc: Location | null,
    config: HistoricalRedirectConfig | undefined,
  ): boolean {
    if (!doc || !loc || !config) return false;
    const slug = detectSlug(doc, loc);
    if (!slug) return false;
    const isKorean =
      doc.documentElement.lang === 'ko' ||
      /\/ko\/(?:chapter-\d\d|appendix-a[1-7])(?:\/|$)/.test(loc.pathname || '');
    const target = resolveHistoricalRedirect(config, {
      slug,
      hash: loc.hash || '',
      hasElement: (id: string) => Boolean(doc.getElementById(id)),
      isKorean,
      pathname: loc.pathname || '',
      protocol: loc.protocol || '',
      baseURI: doc.baseURI || '',
    });
    if (target && target !== loc.href) {
      loc.replace(target);
      return true;
    }
    return false;
  }

  const api: HistoricalRedirectsApi = {
    resolveHistoricalRedirect,
    check: () =>
      checkAndRedirect(
        typeof document !== 'undefined' ? document : null,
        typeof location !== 'undefined' ? location : null,
        globalThis.PL_HISTORICAL_REDIRECTS,
      ),
  };
  globalThis.plHistoricalRedirects = api;
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = api;
  }

  if (typeof window !== 'undefined' && typeof document !== 'undefined' && typeof location !== 'undefined') {
    api.check();
    window.addEventListener('hashchange', () => {
      api.check();
    });
  }
})();
