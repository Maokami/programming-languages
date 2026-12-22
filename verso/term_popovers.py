"""Add glossary targets and mark terms after passage addressing and KO alignment."""
import json
import re
from collections import Counter
from html import escape, unescape
from html.parser import HTMLParser

from editions import ALL_UNITS, unit_slug
from translation import KOREAN, ROW, terms


def forms(name):
    return re.sub(r" \([^)]*\)$", "", name).split(" / ")


def slugify(name):
    return re.sub("[^a-z0-9]+", "-", name.lower()).strip("-")


def term_slug(name):
    return slugify(forms(name)[0])


def glossary_index(translation=KOREAN / "Glossary.lean"):
    translated = {}
    if translation.is_file():
        translated = {en: meaning for en, _, meaning, _ in ROW.findall(translation.read_text())}
    # Qualify homonyms with their original scope, independently of table order.
    counts = Counter(map(term_slug, terms()))
    entries = {}
    for name, row in terms().items():
        slug = term_slug(name)
        if counts[slug] > 1:
            slug = slugify(name)
        if not slug or slug in entries:
            raise ValueError(f"Ambiguous glossary slug: {name}")
        first = row["first_use"]
        unit = first.split(" · ")[0]
        chapter = int(unit.split()[1]) if unit.startswith("Chapter ") else unit.replace("Appendix A.", "A")
        href = f"glossary/index.html#term-{slug}"
        aliases = forms(name) + row.get("source_aliases", [])
        entries[slug] = {
            "en": name, "ko": row["ko"], "aliases_en": aliases, "aliases_ko": forms(row["ko"]),
            "meaning_en": row["meaning"], "meaning_ko": translated.get(name), "symbol": None,
            "first_chapter": chapter, "first_href": re.findall(r"\]\(([^)]+)\)", first)[0],
            "glossary_href": href, "glossary_href_ko": "ko/" + href if name in translated else None,
        }
    return {"schema_version": 1, "terms": entries}


def plain_text(fragment):
    return unescape(re.sub("<[^>]+>", "", fragment)).strip()


def anchor_rows(page, entries):
    remaining = {row["en"]: slug for slug, row in entries.items()}

    def anchor(match):
        name = plain_text(match[1])
        slug = remaining.pop(name)
        return f'<tr id="term-{slug}"><td>{match[1]}</td>'

    page = re.sub(r"<tr><td>(.*?)</td>", anchor, page, flags=re.DOTALL)
    if remaining:
        raise ValueError(f"Missing glossary rows: {remaining.keys()}")
    return page


def card_terms(page):
    """Read the symbol and intuition from a rendered four-column card."""
    cards = {}
    for card in re.findall(r'<aside class="key-terms"[^>]*>(.*?)</aside>', page, re.DOTALL):
        for row in re.findall(r"<tr>(.*?)</tr>", card, re.DOTALL):
            cells = re.findall(r"<td>(.*?)</td>", row, re.DOTALL)
            if len(cells) == 4 and (link := re.search(r'#term-([\w-]+)"', cells[0])):
                math = re.search(r'<code class="math inline">(.*?)</code>', cells[1], re.DOTALL)
                intuition = re.sub(r'<code class="math inline">(.*?)</code>', r'$\1$', cells[2], flags=re.DOTALL)
                cards[link[1]] = (plain_text(math[1]) if math else None, plain_text(intuition))
    return cards


# Match whole Korean nouns, including common case particles and copula endings.
KO_END = r"(?=(?:들)?(?:은|는|이|가|을|를|에|에서|의|로|으로|와|과|도|만|처럼|부터|까지|이다|다|이며|이고|인|라고|이라고|란|이란|라는|이라는)?(?!\w))"
SKIP_TAGS = {"h1", "h2", "h3", "h4", "h5", "h6", "a", "button", "code", "pre", "figure", "summary", "table", "script", "style", "svg", "textarea"}
SKIP_CLASSES = {"chapter-guide", "key-terms", "chapter-appendix", "study", "katex", "math", "term-ref", "reader-notes", "lean-meta"}
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}


class FirstTerms(HTMLParser):
    def __init__(self, entries, unit, ko, page):
        super().__init__(convert_charrefs=False)
        # Prefer the most recent applicable sense, then the longest phrase.
        self.lookup = {}
        self.new = set()
        for slug, row in sorted(entries.items(), key=lambda item: ALL_UNITS.index(item[1]["first_chapter"])):
            if row["first_chapter"] == unit:
                self.new.add(slug)
            elif ALL_UNITS.index(row["first_chapter"]) > ALL_UNITS.index(unit):
                break
            for alias in row["aliases_ko" if ko else "aliases_en"]:
                self.lookup[alias.lower()] = slug
        phrases = sorted(self.lookup, key=len, reverse=True)
        end = KO_END if ko else r"(?:es|s)?(?!\w)"
        self.pattern = re.compile(r"(?<!\w)(" + "|".join(map(re.escape, phrases)) + ")" + end, re.IGNORECASE)
        self.cards = card_terms(page) if ko else {}
        self.seen = set()
        self.recalls = 0
        self.stack = []
        self.lines = [0] + [m.end() for m in re.finditer("\n", page)]
        self.edits = []

    def handle_starttag(self, tag, attrs):
        if tag not in VOID:
            classes = dict(attrs).get("class", "").split()
            self.stack.append((tag, tag in SKIP_TAGS or not SKIP_CLASSES.isdisjoint(classes)))

    def handle_endtag(self, tag):
        # HTML allows omitted </td> and </tr>. Unwind to the matching parent
        # so a navigation table cannot suppress the rest of the chapter.
        for i in reversed(range(len(self.stack))):
            if self.stack[i][0] == tag:
                del self.stack[i:]
                break

    def handle_data(self, data):
        if not data.strip():
            return
        tags = [tag for tag, _ in self.stack]
        if "main" not in tags or "section" not in tags or any(skip for _, skip in self.stack):
            return
        for match in self.pattern.finditer(data):
            slug = self.lookup[match[1].lower()]
            new = slug in self.new
            if slug in self.seen or (not new and self.recalls >= 12):
                continue
            self.seen.add(slug)
            if not new:
                self.recalls += 1
            tag, kind = ("dfn", "new") if new else ("span", "recall")
            _, gloss = self.cards.get(slug, (None, None))
            extra = f' data-gloss="{escape(gloss)}"' if gloss else ""
            markup = (f'<{tag} class="term-ref term-ref--{kind}" data-term-id="{slug}"{extra}>'
                      f'{match[0]}</{tag}>')
            line, col = self.getpos()
            offset = self.lines[line - 1] + col
            self.edits.append((offset + match.start(), offset + match.end(), markup))


def annotate_page(page, entries, unit, ko):
    # Splice into the original source to preserve entities, markup and passage IDs exactly.
    parser = FirstTerms(entries, unit, ko, page)
    parser.feed(page)
    parser.close()
    for start, end, markup in reversed(parser.edits):
        page = page[:start] + markup + page[end:]
    return page


def annotate_first_terms(stage):
    index = glossary_index()
    entries = index["terms"]
    for prefix in ("", "ko/"):
        glossary = stage / prefix / "glossary/index.html"
        if glossary.is_file():
            glossary.write_text(anchor_rows(glossary.read_text(), entries))
        for unit in ALL_UNITS:
            path = stage / prefix / unit_slug(unit) / "index.html"
            if not path.is_file():
                continue
            page = path.read_text()
            if not prefix:
                for slug, (symbol, _) in card_terms(page).items():
                    if slug in entries and entries[slug]["first_chapter"] == unit:
                        entries[slug]["symbol"] = symbol
            page = annotate_page(page, entries, unit, bool(prefix))
            if 'data-term-id="' in page:
                script = '<script defer="defer" src="static/term-popover.js"></script>'
                path.write_text(page.replace("</head>", script + "</head>", 1))
    (stage / "static/glossary-index.json").write_text(json.dumps(index, ensure_ascii=False, indent=2) + "\n")
