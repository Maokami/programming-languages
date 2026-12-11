"""Check that published study links match the rendered session."""
import json
from urllib.parse import urlsplit
from pathlib import Path
from html.parser import HTMLParser

from translation import state
from study import ReaderLocations

ROOT = Path(__file__).resolve().parent / "site/html-multi"


class Chapter(HTMLParser):
    def __init__(self):
        super().__init__()
        self.passages = []
        self.panels = []
        self.links = []
        self.scripts = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "data-passage" in a:
            self.passages.append(a["id"])
        if tag == "aside" and "data-session" in a:
            self.panels.append(a)
        if tag == "script":
            self.scripts.append(a.get("src"))
        if tag == "a" and "href" in a:
            self.links.append(a["href"])


served_revision = json.loads((ROOT / 'release.json').read_text())['source_commit']
for i in range(1, 39):
    chapter = Chapter()
    page = (ROOT / f"chapter-{i:02}/index.html").read_text()
    chapter.feed(page)
    assert page.index('<div class="split-toc">') < page.index('<div class="split-toc book">'), i
    assert len(chapter.passages) == len(set(chapter.passages)) >= 10, i
    assert all(anchor.startswith(f"ch{i:02}") for anchor in chapter.passages), i
    assert page.count('class="passage-picker"') == 1
    assert page.count('id="chapter-discussion"') == 1 and '<details class="comments">' not in page
    assert page.index('class="chapter-questions"') < page.index('id="chapter-discussion"'), i
    assert page.count('class="giscus"') == page.count('class="question-feed"') == 1
    assert "docs/reader-guide.ko.md" in page
    if i == 1:
        assert 'ch01-s1-p-definition-1-2' in chapter.passages
    assert len(chapter.panels) == 1 and chapter.panels[0]["data-session"] == f"{i:02}"
    assert any("programming-languages/issues/new?" in link for link in chapter.links) == (
        'data-intake-endpoint' not in chapter.panels[0])
    revision = chapter.panels[0]["data-revision"]
    composer = f"static/composer.js?rev={revision}"
    assert chapter.scripts.count(composer) == chapter.scripts.count(f"static/study.js?rev={revision}") == 1
    assert chapter.scripts.index("static/study-math.js") < chapter.scripts.index(composer)
    assert ("static/workbook.js" in chapter.scripts) == (i <= 3)
    for section_name in ("Exercises", "Reading for the Seminar", "Solutions and Further Reading", "Sources and Formalization"):
        assert section_name in page, (i, section_name)
    assert page.count('id="study-together"') == 1
    assert page.index('id="study-together"') > page.rindex('<nav class="prev-next-buttons">')
    for action in ("question", "correction"):
        assert page.count(f'data-compose="{action}"') == 1
    revision = chapter.panels[0]["data-revision"]
    assert any(link.endswith(f"/blob/{revision}/verso/PLBook/Ch{i:02}.lean") for link in chapter.links)
    assert page.count('class="correction-feed"') == 1
    assert 'Chapter review decisions' in page and '<details class="feedback-progress">' in page
    assert 'docs/feedback-maintenance.ko.md' in page
    assert page.count('id="board-exercise"') == 1, i
    assert '<strong>In this session.</strong>' not in page and 'Board case.</' not in page, i
    exercise = page.index('id="board-exercise"')
    assert 'Exercises<span' in page[page.rindex('<h2 ', 0, exercise):exercise], i
    assert exercise < page.index('class="reading-detail"', exercise) < page.index('</section>', exercise), i
    assert (f'Exercises/Session{i:02}.lean' in page) == (i <= 3)
    assert ('class="lean-lab"' in page) == (i <= 3)
    assert [page.index(f'data-kind="{kind}"') for kind in ('exercises', 'solutions', 'seminar', 'sources')] == sorted(
        page.index(f'data-kind="{kind}"') for kind in ('exercises', 'solutions', 'seminar', 'sources')), i
    assert page.index('<nav class="edition-switch"') > page.index(f'<h1 id="ch{i:02}"'), i
    if i <= 3:
        assert exercise < page.index('class="lean-lab"') < page.index('data-kind="solutions"'), i
    thread = chapter.panels[0]["data-thread"]
    if thread:
        assert any(link.endswith("/discussions/" + thread) for link in chapter.links)
    for edition in ('', 'ko'):
        path = ROOT / edition / f'chapter-{i:02}/index.html'
        if not path.exists():
            continue
        localized = path.read_text()
        registry = path.with_name('reader-location.json')
        if '<main>' not in localized:
            assert not registry.exists(), path
            continue
        locations = ReaderLocations()
        locations.feed(localized[localized.index('<main>'):localized.index('</main>')])
        data = json.loads(registry.read_text())
        assert data['revision'] == served_revision, path
        assert f'ch{i:02}' in data['anchors'] and len(data['anchors']) >= 10, path
        assert set(data['anchors']).issubset(locations.anchors), path
for asset in ("study.js", "study-math.js", "composer.js", "composer.css", "workbook.js"):
    assert (ROOT / "static" / asset).is_file(), asset

# Old reader bookmarks must still select the same result in both languages.
HISTORICAL_BOOKMARKS = (
    (1, (
        ("ch01-s2-p-example-1-1", "Example 1.4", "예 1.4"),
        ("ch01-s2-p-example-1-1-equation-1", "eval", "eval"),
        ("ch01-s4-p-definition-1-5", "Definition 1.5", "정의 1.5"),
        ("ch01-s4-p-example-1-2", "Example 1.6", "예 1.6"),
        ("ch01-s4-p-example-1-2-equation-1", "Downarrow", "Downarrow"),
        ("ch01-s5-p-theorem-1-3", "Theorem 1.7 (Correspondence)", "정리 1.7 (대응)"),
        ("ch01-notes-p-corollary-1-2", "Arithmetic.html#updateIrrelevant", "Arithmetic.html#updateIrrelevant"),
        ("ch01-notes-p-corollary-1-4", "Arithmetic.html#uniqueValue", "Arithmetic.html#uniqueValue"),
    )),
    (2, (
        ("ch02-s2-p-definition-2-1", "Definition 2.3", "정의 2.3"),
        ("ch02-s3-p-proposition-2-2", "Lemma 2.6", "보조정리 2.6"),
        ("ch02-notes-p-proposition-2-2", "Determinacy.html#sequenceExecution", "Determinacy.html#sequenceExecution"),
    )),
    (3, (
        ("ch03-s2-p-lemma-3-1", "Lemma 3.4", "보조정리 3.4"),
        ("ch03-notes-p-lemma-3-1", "Determinacy.html#assignmentResult", "Determinacy.html#assignmentResult"),
        ("ch03-s2-p-theorem-3-2", "Theorem 3.7", "정리 3.7"),
        ("ch03-notes-p-theorem-3-2", "Determinacy.html#deterministic", "Determinacy.html#deterministic"),
    )),
    (7, (
        ("ch07-s3-p-theorem-7-5", "Theorem 7.8", "정리 7.8"),
        ("ch07-notes-p-theorem-7-5", "Denotation.html#sequencingAssoc", "Denotation.html#sequencingAssoc"),
        ("ch07-s4-p-lemma-7-10", "Lemma 7.17", "보조정리 7.17"),
        ("ch07-s4-p-proposition-7-11", "Theorem 7.19", "정리 7.19"),
    )),
    (8, (
        ("ch08-s1-p-definition-8-1", "Definition 8.1", "정의 8.1"),
        ("ch08-s2-p-lemma-8-2", "Lemma 8.7", "보조정리 8.7"),
        ("ch08-notes-p-lemma-8-2", "Denotation.html#unfoldMono", "Denotation.html#unfoldMono"),
        ("ch08-s3-p-theorem-8-5", "Theorem 8.13", "정리 8.13"),
        ("ch08-notes-p-theorem-8-5", "Denotation.html#whileDenotationLeastFixed", "Denotation.html#whileDenotationLeastFixed"),
    )),
    (9, (
        ("ch09-s1-p-lemma-9-1", "Lemma 9.4", "보조정리 9.4"),
        ("ch09-s1-p-theorem-9-2", "Theorem 9.6", "정리 9.6"),
        ("ch09-notes-p-theorem-9-2", "Correspondence.html#executionIffDenotation", "Correspondence.html#executionIffDenotation"),
        ("ch09-s4-p-corollary-9-3", "Corollary 9.7", "따름정리 9.7"),
    )),
    (10, (
        ("ch10-s1-p-definition-10-1", "Definition 10.1", "정의 10.1"),
        ("ch10-s1-p-lemma-10-3", "Lemma 10.3", "보조정리 10.3"),
        ("ch10-s2-p-definition-10-4", "Definition 10.4", "정의 10.4"),
        ("ch10-s3-p-definition-10-5", "Definition 10.8", "정의 10.8"),
        ("ch10-s3-p-theorem-10-7", "Theorem 10.10", "정리 10.10"),
        ("ch10-notes-p-theorem-10-7", "Hoare.html#assignmentValid", "Hoare.html#assignmentValid"),
        ("ch10-notes-p-proposition-10-8", "Hoare.html#assignmentPrecondition", "Hoare.html#assignmentPrecondition"),
        ("ch10-notes-p-proposition-10-9", "Hoare.html#validSequence", "Hoare.html#validSequence"),
    )),
    (11, (
        ("ch11-s1-p-definition-11-1", "Definition 11.2", "정의 11.2"),
        ("ch11-s2-p-definition-11-2", "Definition 11.4", "정의 11.4"),
        ("ch11-s3-p-theorem-11-3", "Theorem 11.6", "정리 11.6"),
        ("ch11-notes-p-theorem-11-3", "Hoare.html#hoareSound", "Hoare.html#hoareSound"),
    )),
    (12, (
        ("ch12-s1-p-definition-12-1", "Definition 12.1", "정의 12.1"),
        ("ch12-s2-p-definition-12-2", "Definition 12.4", "정의 12.4"),
        ("ch12-s3-p-theorem-12-3", "Theorem 12.7", "정리 12.7"),
        ("ch12-notes-p-theorem-12-3", "Hoare.html#totalHoareSound", "Hoare.html#totalHoareSound"),
    )),
    (21, (
        ("ch21-s1-p-theorem-6-2", "Theorem 5.8", "Theorem 5.8"),
        ("ch21-notes-p-theorem-6-2", "Theorem 5.8", "Theorem 5.8"),
        ("ch21-s1-p-theorem-10-2", "Theorem 9.6", "Theorem 9.6"),
        ("ch21-notes-p-theorem-10-2", "Theorem 9.6", "Theorem 9.6"),
        ("ch21-s1-p-theorem-9-2", "Theorem 9.6", "Theorem 9.6"),
        ("ch21-notes-p-theorem-9-2", "Theorem 9.6", "Theorem 9.6"),
    )),
)
for chapter_num, checks in HISTORICAL_BOOKMARKS:
    translation_state = state(chapter_num)
    slug = f"chapter-{chapter_num:02}"
    editions = ("", "ko") if translation_state in ("current", "stale") else ("",)
    for edition in editions:
        page = (ROOT / edition / f"{slug}/index.html").read_text()
        if edition == "ko" and translation_state == "stale":
            assert '<title>번역 갱신 대기</title>' in page
            assert f'id="original" href="../../{slug}/index.html"' in page
            assert 'href="../index.html">한국어판 목차</a>' in page
            assert 'document.querySelector("#original").hash=location.hash' in page
            continue
        for anchor, en_result, ko_result in checks:
            expected = ko_result if edition == "ko" else en_result
            assert page.count(f'id="{anchor}"') == 1, (edition, slug, anchor)
            paragraph = page.split(f'id="{anchor}"', 1)[1].split("</p>", 1)[0]
            assert expected in paragraph, (edition, slug, anchor, expected)
print("38 chapters checked, including the three Lean exercises, discussion threads, and preserved historical bookmarks.")

for number in range(1, 39):
    slug = f'chapter-{number:02}'
    english = (ROOT / slug / 'index.html').read_text()
    if state(number) != 'current':
        assert f'ko/index.html#ch{number:02}' in english
        continue
    korean = (ROOT / 'ko' / slug / 'index.html').read_text()
    assert f'href="ko/{slug}/index.html">한국어</a>' in english
    assert f'href="{slug}/index.html">English</a>' in korean
    assert '<html lang="ko">' in korean and '<base href="../../">' in korean
    en, ko = Chapter(), Chapter()
    en.feed(english)
    ko.feed(korean)
    assert '<strong>이번 시간에 다룰 내용.</strong>' not in korean
    assert korean.count('id="board-exercise"') == 1
    assert english.count('class="reading-detail"') == korean.count('class="reading-detail"')
    assert en.passages == ko.passages, (slug, 'bilingual passage IDs')
    assert en.panels[0]['data-thread'] == ko.panels[0]['data-thread']
    assert en.panels[0]['data-revision'] == ko.panels[0]['data-revision']
    assert any(f'/PLBook/Translations/Ch{number:02}.lean' in url for url in ko.links)
print('Korean edition links, passage parity, source revisions and discussion mappings checked.')

# Both language choices should open the same book UI, including when the sidebar is collapsed.
for relative, alternate in [('index.html', 'ko/index.html'), ('ko/index.html', 'index.html')]:
    home = (ROOT / relative).read_text()
    for element in ('<header>', 'id="toggle-toc"', 'class="split-toc book"', 'class="titlepage"',
                    'class="prev-next-buttons"', 'href="book.css"', 'class="edition-switch"'):
        assert element in home, (relative, element)
    assert f'href="{alternate}"' in home.split('class="edition-switch"', 1)[1].split('</nav>', 1)[0]
ko_home = (ROOT / 'ko/index.html').read_text()
assert '<base href="../">' in ko_home
for n in range(1, 39):
    assert ko_home.count(f'id="ch{n:02}"') == 1, n
print('Both homepages share the reader layout, edition switch and chapter targets.')


# Published Korean search results must point to a real passage in this edition.
search = json.loads((ROOT / 'ko/search-passages.json').read_text())
assert search and any(href.startswith('ko/index.html#preface-') for _, href, _ in search)
pages = {}
for _, href, snippet in search:
    dest = urlsplit(href)
    assert dest.path.startswith('ko/') and dest.fragment and snippet
    if dest.path not in pages:
        pages[dest.path] = (ROOT / dest.path).read_text()
    assert f'id="{dest.fragment}"' in pages[dest.path], href
for name in ('index.html', 'ko/index.html', 'chapter-01/index.html', 'ko/chapter-01/index.html'):
    assert 'maximum-scale=1' not in (ROOT / name).read_text(), name
