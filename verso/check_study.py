"""Check that published study links match the rendered session."""
import json
import re
from urllib.parse import urlsplit
from pathlib import Path

from diagram_ids import DiagramParser
from editions import (
    ALL_UNITS,
    REFERENCE_CARDS,
    is_appendix,
    unit_module,
    unit_session,
    unit_slug,
    unit_tag,
)
from passages import RETIRED_CHAPTER_REDIRECTS
from translation import state, terms
from study import (
    BOOK_WORKBOOK_CHAPTERS, LAB_MAX_SESSION, ReaderLocations, has_lab_workbook,
    workbook_revision, workbook_stem,
)
from review_index import REPOSITORY, load_discussion_notes, resolved_issues

ROOT = Path(__file__).resolve().parent / "site/html-multi"


PREVIEW_KINDS = ('solutions', 'seminar', 'sources')
PREVIEW_LABELS = (
    ('Further reading', '더 읽을거리'),
    ('Preparation', '세미나 전 준비'),
    ('Discussion question', '토론 질문'),
    ('References', '참고 문헌'),
    ('Paper proofs', '종이 증명'),
)


def appendix_previews(page, slug):
    previews = {}
    for kind in PREVIEW_KINDS:
        if kind == 'seminar' and 'data-kind="seminar"' not in page:
            continue
        summary = re.search(
            rf'<details class="chapter-appendix" data-kind="{kind}"><summary>(.*?)</summary>',
            page, re.DOTALL,
        )
        assert summary, (slug, kind, 'missing appendix summary')
        preview = re.search(r'<span class="appendix-preview">([^<]+)</span>', summary[1])
        assert preview and preview[1].strip(), (slug, kind, 'missing preview')
        previews[kind] = preview[1]
    return previews


def preview_facts(preview, ko):
    # Agenda wording can vary by edition. Compare the counts and named categories.
    return (re.findall(r'\d+', preview), bool(re.search(r'\bLean\b', preview)),
            tuple(labels[ko] in preview for labels in PREVIEW_LABELS))


index = json.loads((ROOT / 'static/glossary-index.json').read_text())
assert index['schema_version'] == 1
entries = index['terms']
assert len(entries) == len(terms()) and {v['en'] for v in entries.values()} == set(terms())
for slug, entry in entries.items():
    assert re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*', slug), slug
    assert entry['first_chapter'] in ALL_UNITS
    assert entry['symbol'] is None or isinstance(entry['symbol'], str)
    assert entry['glossary_href'] == f'glossary/index.html#term-{slug}'
    for field in ('en', 'ko', 'meaning_en', 'first_href'):
        assert isinstance(entry[field], str) and entry[field], (slug, field)
    for field in ('aliases_en', 'aliases_ko'):
        assert isinstance(entry[field], list) and entry[field]
        assert all(isinstance(alias, str) and alias for alias in entry[field])
    if entry['meaning_ko'] is None:
        assert entry['glossary_href_ko'] is None
    else:
        assert isinstance(entry['meaning_ko'], str) and entry['meaning_ko']
        assert entry['glossary_href_ko'] == 'ko/' + entry['glossary_href']


class Chapter(DiagramParser):
    def __init__(self):
        super().__init__()
        self.passages = []
        self.ids = []
        self.panels = []
        self.links = []
        self.scripts = []
        self.term_refs = []
        self.in_card = False

    def handle_endtag(self, tag):
        super().handle_endtag(tag)
        if tag == 'aside':
            self.in_card = False

    def handle_starttag(self, tag, attrs):
        super().handle_starttag(tag, attrs)
        a = dict(attrs)
        classes = a.get('class', '').split()
        if tag == 'aside' and 'key-terms' in classes:
            self.in_card = True
        if tag == 'a' and self.in_card and 'glossary/' in a['href']:
            href = a['href'].removeprefix('ko/')
            if href != 'glossary/index.html':
                assert href in {e['glossary_href'] for e in entries.values()}, href
        if 'term-ref' in classes:
            assert a['data-term-id'] in entries, a
            self.term_refs.append(a['data-term-id'])
        if "id" in a and a["id"]:
            self.ids.append(a["id"])
        if "data-passage" in a:
            self.passages.append(a["id"])
        if tag == "aside" and "data-session" in a:
            self.panels.append(a)
        if tag == "script":
            self.scripts.append(a.get("src"))
        if tag == "a" and "href" in a:
            self.links.append(a["href"])


served_revision = json.loads((ROOT / 'release.json').read_text())['source_commit']
for u in ALL_UNITS:
    chapter = Chapter()
    slug = unit_slug(u)
    tag = unit_tag(u)
    session = unit_session(u)
    module = unit_module(u)
    page = (ROOT / f"{slug}/index.html").read_text()
    chapter.feed(page)
    assert page.index('<div class="split-toc">') < page.index('<div class="split-toc book">'), u
    assert len(chapter.ids) == len(set(chapter.ids)), (u, 'duplicate HTML IDs')
    assert len(chapter.passages) == len(set(chapter.passages)) >= 10, u
    assert all(anchor.startswith(tag) for anchor in chapter.passages), u
    assert page.count('class="passage-picker"') == 1
    assert page.count('id="chapter-discussion"') == 1 and '<details class="comments">' not in page
    assert page.count('class="giscus"') == 1
    assert "docs/reader-guide.ko.md" in page
    if u == 1:
        assert 'ch01-s1-p-definition-1-2' in chapter.passages
        assert 'class="pl-figure syntax-figure"' in page, 'EN ch01 missing syntax figure'
        assert ('role="img"' in page
                and '<title id="ch01-syntax-fig-title">Concrete syntax strings and abstract syntax trees</title>' in page), (
            'EN ch01 missing English syntax diagram title'
        )
    assert len(chapter.panels) == 1 and chapter.panels[0]["data-session"] == session
    assert chapter.panels[0]["data-slug"] == slug
    for template in ("question.md", "correction.md"):
        assert any("/issues/new?" in link and f"template={template}" in link for link in chapter.links)
    assert not any("/discussions/new" in link for link in chapter.links)
    revision = chapter.panels[0]["data-revision"]
    composer = f"static/composer.js?rev={revision}"
    assert chapter.scripts.count(composer) == chapter.scripts.count(f"static/study.js?rev={revision}") == 1
    assert chapter.scripts.index("static/study-math.js") < chapter.scripts.index(composer)
    is_lab_chapter = has_lab_workbook(u)
    assert ("static/workbook-views.mjs" in chapter.scripts) == is_lab_chapter
    assert "static/workbook.js" not in chapter.scripts
    assert ('href="static/workbook-views.css"' in page) == is_lab_chapter
    section_names = ["Exercises", "Solutions and Further Reading", "Sources and Formalization"]
    if 'data-kind="seminar"' in page:
        section_names.append("Reading for the Seminar")
    for section_name in section_names:
        assert section_name in page, (u, section_name)
    assert page.count('id="study-together"') == 1
    bottom = [page.index(marker) for marker in ('data-kind="sources"', 'id="study-together"',
                                                   'class="prev-next-buttons chapter-pager"', 'class="license-notice"')]
    assert bottom == sorted(bottom), (u, 'chapter-bottom order')
    for action in ("question", "correction"):
        assert page.count(f'data-compose="{action}"') == 1
    assert any(link.endswith(f"/blob/{revision}/verso/PLBook/{module}.lean") for link in chapter.links)
    assert 'Chapter review decisions' in page and '<details class="feedback-progress">' in page
    assert 'docs/feedback-maintenance.ko.md' in page
    assert page.count('id="board-exercise"') == 1, u
    assert '<strong>In this session.</strong>' not in page and 'Board case.</' not in page, u
    exercise = page.index('id="board-exercise"')
    assert 'Exercises<span' in page[page.rindex('<h2 ', 0, exercise):exercise], u
    assert exercise < page.index('class="reading-detail"', exercise) < page.index('</section>', exercise), u
    assert (f'Exercises/Session{session}.lean' in page) == (is_lab_chapter and u <= LAB_MAX_SESSION)
    assert ('class="lean-lab"' in page) == is_lab_chapter
    previews = appendix_previews(page, slug)
    positions = [page.index(f'data-kind="{kind}"') for kind in ('exercises', *previews)]
    assert positions == sorted(positions), u
    assert '<details class="chapter-appendix" data-kind="exercises" open>' in page, (u, 'exercises must default open')
    assert 'Open project workspace' not in page and '프로젝트 열기' not in page, (u, 'redundant lab link')
    assert page.index('<nav class="edition-switch"') > page.index(f'<h1 id="{tag}"'), u
    assert 'Run in Playground ↗' not in page and 'Playground에서 실행 ↗' not in page, (u, 'legacy playground wording')
    if is_lab_chapter:
        assert exercise < page.index('class="lean-lab"') < page.index('data-kind="solutions"'), u
        assert f'data-workbook-descriptor="../workbooks/{workbook_stem(u)}-en.json"' in page, (u, 'EN workbook descriptor')
        assert 'class="lab-start"' not in page and 'class="lab-new-tab-btn"' not in page, (u, 'legacy lab buttons')
    thread = chapter.panels[0]["data-thread"]
    if thread:
        assert any(link.endswith("/discussions/" + thread) for link in chapter.links)
    for edition in ('', 'ko'):
        path = ROOT / edition / f'{slug}/index.html'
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
        assert tag in data['anchors'] and len(data['anchors']) >= 10, path
        assert set(data['anchors']).issubset(locations.anchors), path
for asset in ("study.js", "study-math.js", "composer.js", "composer.css", "workbook.js",
              "workbook-drafts.mjs", "workbook-views.mjs", "workbook-views.css", "workbook.html",
              "historical-redirects.js", "historical-redirects-data.js"):
    assert (ROOT / "static" / asset).is_file(), asset

# Check workbook descriptors and self-contained starter files for Sessions 01-06.
for session_num in range(1, 7):
    sess = f"{session_num:02}"
    starter_path = ROOT / "workbooks" / f"session-{sess}.lean"
    assert starter_path.is_file(), starter_path
    starter_text = starter_path.read_text(encoding="utf-8")
    assert starter_text.startswith(f"-- Workbook {sess}: "), starter_path
    assert not re.search(r"(?m)^import\s+", starter_text), starter_path
    for edition in ("en", "ko"):
        desc_path = ROOT / "workbooks" / f"session-{sess}-{edition}.json"
        assert desc_path.is_file(), desc_path
        desc = json.loads(desc_path.read_text(encoding="utf-8"))
        assert desc["book"] == "programming-languages", desc_path
        assert desc["edition"] == edition, desc_path
        assert desc["chapter"] == f"session-{sess}", desc_path
        assert desc["exercise"] == "workbook", desc_path
        assert desc["starter"] == f"./session-{sess}.lean", desc_path
        assert (desc_path.parent / desc["starter"]).resolve() == starter_path.resolve(), desc_path
        assert desc["editor"].startswith("https://") and desc["editor"].endswith("/"), desc_path
        assert desc["project"] == "PLBook", desc_path
        assert desc["fallbackProject"] == "lean-v4.35.0", desc_path

# The chapter starters require the book project and have no standalone fallback.
for number in BOOK_WORKBOOK_CHAPTERS:
    stem = f"chapter-{number:02}"
    starter = ROOT / "workbooks" / f"{stem}.lean"
    assert starter.read_bytes() == (Path(__file__).parent / "workbooks" / starter.name).read_bytes()
    for edition in ("en", "ko"):
        desc_path = starter.with_name(f"{stem}-{edition}.json")
        desc = json.loads(desc_path.read_text(encoding="utf-8"))
        assert desc["chapter"] == stem and desc["edition"] == edition, desc_path
        assert desc["revision"] == workbook_revision(number), desc_path
        assert desc["starter"] == f"./{starter.name}", desc_path
        assert desc["editor"].startswith("https://") and desc["editor"].endswith("/"), desc_path
        assert desc["project"] == "PLBook" and "fallbackProject" not in desc, desc_path

# Reused chapters must load the historical redirect layer before reader.js, and retired chapters must serve redirect stubs.
for u in ALL_UNITS:
    slug = unit_slug(u)
    for edition in ('', 'ko'):
        page_path = ROOT / edition / f'{slug}/index.html'
        if not page_path.is_file():
            continue
        html = page_path.read_text()
        if '<main>' not in html:
            continue
        assert html.index('static/historical-redirects-data.js') < html.index('static/historical-redirects.js') < html.index('static/reader.js'), page_path

for old_slug, (target_slug, *_rest) in RETIRED_CHAPTER_REDIRECTS.items():
    for edition in ('', 'ko'):
        stub_path = ROOT / edition / f'{old_slug}/index.html'
        assert stub_path.is_file(), stub_path
        stub = stub_path.read_text()
        assert f'name="historical-redirect-slug" content="{old_slug}"' in stub, stub_path
        assert 'http-equiv="refresh"' in stub, stub_path
        assert f'{target_slug}/index.html' in stub, stub_path
        assert 'static/historical-redirects-data.js' in stub and 'static/historical-redirects.js' in stub, stub_path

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
    (13, (
        ("ch21-s1-p-theorem-6-2", "Theorem 13.2", "정리 13.2"),
        ("ch21-notes-p-theorem-6-2", "Paths.html#terminatingEquivalence", "Paths.html#terminatingEquivalence"),
        ("ch21-s1-p-theorem-10-2", "Theorem 13.3", "정리 13.3"),
        ("ch21-notes-p-theorem-10-2", "Correspondence.html#executionIffDenotation", "Correspondence.html#executionIffDenotation"),
        ("ch21-s1-p-theorem-9-2", "Theorem 13.3", "정리 13.3"),
        ("ch21-notes-p-theorem-9-2", "Correspondence.html#executionIffDenotation", "Correspondence.html#executionIffDenotation"),
        ("ch21-s1-p-theorem-16-2", "Theorem 13.11", "정리 13.11"),
        ("ch21-s1-p-theorem-20-2", "Theorem 13.16", "정리 13.16"),
    )),
    (14, (
        ("ch22-s3-p-corollary-22-4", "Corollary 14.12", "따름정리 14.12"),
        ("ch14-s3-p-theorem-14-3", "Theorem 14.10", "정리 14.10"),
    )),
    (15, (
        ("ch23-s2-p-theorem-23-1", "Theorem 15.8", "정리 15.8"),
        ("ch23-s3-p-proposition-23-4", "Theorem 15.11", "정리 15.11"),
    )),
    (17, (
        ("ch17-s2-p-lemma-17-1", "Lemma 17.5", "보조정리 17.5"),
        ("ch17-notes-p-lemma-17-1", "ArithSafety.html#inversion_ite", "ArithSafety.html#inversion_ite"),
        ("ch17-s2-p-lemma-17-2", "Lemma 17.6", "보조정리 17.6"),
        ("ch17-notes-p-lemma-17-2", "ArithSafety.html#canonical_bool", "ArithSafety.html#canonical_bool"),
        ("ch17-s3-p-theorem-17-3", "Theorem 17.7", "정리 17.7"),
        ("ch17-s3-p-theorem-17-4", "Theorem 17.8", "정리 17.8"),
        ("ch17-s4-p-corollary-17-5", "Theorem 17.9", "정리 17.9"),
        ("ch24-s3-p-theorem-24-3", "Theorem 17.7", "정리 17.7"),
    )),
    (18, (
        ("ch18-s1-p-lemma-18-1", "Lemma 18.4", "보조정리 18.4"),
        ("ch18-notes-p-lemma-18-1", "STLC.html#hasType_closedAt", "STLC.html#hasType_closedAt"),
        ("ch18-s2-p-lemma-18-2", "Lemma 18.7", "보조정리 18.7"),
        ("ch18-notes-p-lemma-18-2", "STLC.html#rename_typing", "STLC.html#rename_typing"),
        ("ch18-s2-p-lemma-18-3", "Lemma 18.8", "보조정리 18.8"),
        ("ch18-notes-p-lemma-18-3", "Lemma 18.8", "보조정리 18.8"),
        ("ch18-s2-p-lemma-18-4", "Lemma 18.9", "보조정리 18.9"),
        ("ch18-notes-p-lemma-18-4", "STLC.html#weakening", "STLC.html#weakening"),
        ("ch18-s3-p-theorem-18-5", "Theorem 18.11", "정리 18.11"),
        ("ch18-notes-p-theorem-18-5", "STLC.html#subst_preserves_typing", "STLC.html#subst_preserves_typing"),
    )),
    (19, (
        ("ch19-s1-p-lemma-19-1", "Lemma 19.6", "보조정리 19.6"),
        ("ch19-notes-p-lemma-19-1", "Lemma 19.6", "보조정리 19.6"),
        ("ch19-s2-p-lemma-19-2", "Lemma 19.7", "보조정리 19.7"),
        ("ch19-notes-p-lemma-19-2", "STLC.html#canonical_arrow", "STLC.html#canonical_arrow"),
        ("ch19-s2-p-theorem-19-3", "Theorem 19.8", "정리 19.8"),
        ("ch19-s3-p-theorem-19-3", "Theorem 19.8", "정리 19.8"),
        ("ch19-s4-p-theorem-19-4", "Theorem 19.8", "정리 19.8"),
        ("ch19-s4-p-corollary-19-4", "Corollary 19.10", "따름정리 19.10"),
        ("ch19-notes-p-corollary-19-4", "STLC.html#safety", "STLC.html#safety"),
        ("ch26-s3-p-theorem-26-3", "Theorem 19.8", "정리 19.8"),
    )),
    (20, (
        ("ch20-s1-p-lemma-20-1", "Lemma 20.6", "보조정리 20.6"),
        ("ch20-notes-p-lemma-20-1", "Lemma 20.6", "보조정리 20.6"),
        ("ch20-s2-p-lemma-20-2", "Lemma 20.8", "보조정리 20.8"),
        ("ch20-notes-p-lemma-20-2", "STLC.html#canonical_prod", "STLC.html#canonical_prod"),
        ("ch20-s3-p-lemma-20-4", "Lemma 20.9", "보조정리 20.9"),
        ("ch20-notes-p-lemma-20-4", "STLC.html#rename_typing", "STLC.html#rename_typing"),
        ("ch20-s2-p-theorem-20-3", "Theorem 20.10", "정리 20.10"),
        ("ch20-notes-p-theorem-20-3", "STLC.html#progress", "STLC.html#progress"),
        ("ch20-s3-p-theorem-20-5", "Theorem 20.10", "정리 20.10"),
        ("ch27-s3-p-theorem-27-5", "Theorem 20.10", "정리 20.10"),
    )),
    (22, (
        ("ch22-s1-p-proposition-22-2", "Theorem 22.2", "정리 22.2"),
        ("ch22-s3-p-lemma-22-4", "Lemma 22.7", "보조정리 22.7"),
        ("ch22-notes-p-lemma-22-4", "Unify.html#solved_var", "Unify.html#solved_var"),
        ("ch22-s3-p-theorem-22-3", "Theorem 22.8", "정리 22.8"),
        ("ch22-notes-p-theorem-22-3", "Unify.html#unify_complete", "Unify.html#unify_complete"),
        ("ch22-s4-p-proposition-22-5", "Theorem 22.9", "정리 22.9"),
        ("ch22-s4-p-corollary-22-6", "Corollary 22.10", "따름정리 22.10"),
    )),
    (23, (
        ("ch23-s1-p-proposition-23-1", "Theorem 23.3", "정리 23.3"),
        ("ch23-s3-p-lemma-23-2", "Lemma 23.8", "보조정리 23.8"),
        ("ch23-s3-p-theorem-23-3", "Theorem 23.9", "정리 23.9"),
        ("ch23-notes-p-theorem-23-3", "Theorem 23.9", "정리 23.9"),
        ("ch23-s3-p-proposition-23-4-letpoly", "Theorem 23.10", "정리 23.10"),
    )),
    (25, (
        ("ch24-s2-p-lemma-24-2", "Lemma 25.6", "보조정리 25.6"),
        ("ch24-s3-p-theorem-24-5", "Theorem 25.9", "정리 25.9"),
        ("ch24-s3-p-theorem-24-6", "Theorem 25.10", "정리 25.10"),
        ("ch24-s5-p-proposition-24-7", "Theorem 25.12", "정리 25.12"),
        ("ch30-s3-p-theorem-30-6", "Theorem 25.10", "정리 25.10"),
    )),
    (26, (
        ("ch25-s1-p-proposition-25-1", "Example 26.5", "예 26.5"),
        ("ch25-s3-p-proposition-25-3", "Theorem 26.9", "정리 26.9"),
        ("ch25-s3-p-lemma-25-4", "Lemma 26.11", "보조정리 26.11"),
        ("ch25-s3-p-theorem-25-5", "Theorem 26.12", "정리 26.12"),
        ("ch31-s3-p-theorem-31-5", "Theorem 26.12", "정리 26.12"),
    )),
    (29, (
        ("ch27-s1-p-theorem-25-9", "Theorem 29.2", "정리 29.2"),
        ("ch27-notes-p-theorem-25-9", "Theorem 29.2", "정리 29.2"),
        ("ch27-s1-p-theorem-25-10", "Theorem 29.3", "정리 29.3"),
        ("ch27-notes-p-theorem-25-10", "Theorem 29.3", "정리 29.3"),
    )),
    (31, (
        ("ch30-s1-p-proposition-30-2", "Lemma 31.3", "보조정리 31.3"),
        ("ch30-notes-p-proposition-30-2", "CounterClients.html#simulation", "CounterClients.html#simulation"),
        ("ch30-s3-p-theorem-30-6-fundamental", "Theorem 31.8", "정리 31.8"),
        ("ch30-notes-p-theorem-30-6-fundamental", "TypedCounter.html#fundamental", "TypedCounter.html#fundamental"),
        ("ch30-s4-p-corollary-30-7", "Corollary 31.9", "따름정리 31.9"),
        ("ch30-notes-p-corollary-30-7", "TypedCounter.html#repIndep", "TypedCounter.html#repIndep"),
    )),
    (32, (
        ("ch31-s2-p-theorem-31-1", "Theorem 32.4", "정리 32.4"),
        ("ch31-notes-p-theorem-31-1", "Fold.html#uniqueFold", "Fold.html#uniqueFold"),
        ("ch29-s2-p-theorem-29-1", "Theorem 32.4", "정리 32.4"),
        ("ch28-s2-p-theorem-28-1", "Theorem 32.4", "정리 32.4"),
        ("ch27-s2-p-theorem-27-1", "Theorem 32.4", "정리 32.4"),
        ("ch26-s2-p-theorem-26-1", "Theorem 32.4", "정리 32.4"),
        ("ch13-s2-p-theorem-13-1", "Theorem 32.4", "정리 32.4"),
        ("ch13-notes-p-theorem-13-1", "Fold.html#uniqueFold", "Fold.html#uniqueFold"),
    )),
    (33, (
        ("ch33-s1-p-proposition-33-4", "Theorem 33.5", "정리 33.5"),
        ("ch33-notes-p-proposition-33-4", "Theorem 33.5", "정리 33.5"),
        ("ch33-s2-p-proposition-33-5", "Theorem 33.6", "정리 33.6"),
        ("ch33-s3-p-theorem-33-8", "Theorem 33.10", "정리 33.10"),
        ("ch33-notes-p-theorem-33-8", "Theorem 33.10", "정리 33.10"),
        ("ch33-s3-p-proposition-33-9", "Lemma 33.11", "보조정리 33.11"),
    )),
    (34, (
        ("ch34-s1-p-definition-34-3", "Definition 34.4", "정의 34.4"),
        ("ch34-s3-p-definition-34-5", "Definition 34.8", "정의 34.8"),
        ("ch34-s3-p-proposition-34-6", "Lemma 34.9", "보조정리 34.9"),
        ("ch34-s4-p-lemma-34-7", "Lemma 34.10", "보조정리 34.10"),
        ("ch34-s4-p-theorem-34-8", "Theorem 34.11", "정리 34.11"),
        ("ch34-notes-p-theorem-34-8", "Theorem 34.11", "정리 34.11"),
    )),
    (35, (
        ("ch35-s1-p-theorem-34-8", "Theorem 34.11", "정리 34.11"),
        ("ch35-s1-p-theorem-35-1", "Theorem 35.2", "정리 35.2"),
        ("ch35-notes-p-theorem-35-1", "Theorem 35.2", "정리 35.2"),
        ("ch35-s2-p-definition-35-2", "Definition 35.6", "정의 35.6"),
        ("ch35-s3-p-lemma-35-3", "Lemma 35.8", "보조정리 35.8"),
        ("ch35-s3-p-lemma-35-4", "Lemma 35.9", "보조정리 35.9"),
    )),
    (36, (
        ("ch36-s1-p-definition-36-1", "Definition 36.2", "정의 36.2"),
        ("ch36-s1-p-theorem-36-2", "Theorem 36.6", "정리 36.6"),
        ("ch36-notes-p-theorem-36-2", "Theorem 36.6", "정리 36.6"),
    )),
    (37, (
        ("ch37-s1-p-theorem-35-1", "Theorem 37.1", "정리 37.1"),
        ("ch37-s1-p-lemma-37-1", "Lemma 37.4", "보조정리 37.4"),
        ("ch37-notes-p-lemma-37-1", "Lemma 37.4", "보조정리 37.4"),
        ("ch37-s2-p-corollary-37-2", "Corollary 37.5", "따름정리 37.5"),
        ("ch37-notes-p-corollary-37-2", "Corollary 37.5", "따름정리 37.5"),
    )),
    ("A1", (
        ("ch14-s3-p-corollary-14-4", "Corollary A.1.4", "따름정리 A.1.4"),
        ("ch14-notes-p-corollary-14-4", "Corollary A.1.4", "따름정리 A.1.4"),
    )),
    ("A3", (
        ("ch16-s2-p-theorem-16-2", "Theorem A.3.2", "정리 A.3.2"),
        ("ch16-notes-p-theorem-16-2", "Theorem A.3.2", "정리 A.3.2"),
    )),
    ("A7", (
        ("ch20-s2-p-theorem-20-2", "Theorem A.7.2", "정리 A.7.2"),
        ("ch20-notes-p-theorem-20-2", "Theorem A.7.2", "정리 A.7.2"),
    )),
)
for chapter_unit, checks in HISTORICAL_BOOKMARKS:
    translation_state = state(chapter_unit)
    slug = unit_slug(chapter_unit)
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
print("37 chapters and 7 Appendix A chapters checked, including Lean exercises, discussion threads, and preserved historical bookmarks.")

for u in ALL_UNITS:
    slug = unit_slug(u)
    tag = unit_tag(u)
    module = unit_module(u)
    english = (ROOT / slug / 'index.html').read_text()
    if state(u) != 'current':
        assert f'ko/index.html#{tag}' in english, (u, tag)
        continue
    korean = (ROOT / 'ko' / slug / 'index.html').read_text()
    assert f'href="ko/{slug}/index.html">한국어</a>' in english
    assert f'href="{slug}/index.html">English</a>' in korean
    assert '<html lang="ko">' in korean and '<base href="../../">' in korean
    en, ko = Chapter(), Chapter()
    en.feed(english)
    ko.feed(korean)
    assert len(ko.ids) == len(set(ko.ids)), (slug, 'duplicate Korean HTML IDs')
    assert '<strong>이번 시간에 다룰 내용.</strong>' not in korean
    assert korean.count('id="board-exercise"') == 1
    en_previews = appendix_previews(english, slug)
    ko_previews = appendix_previews(korean, f'ko/{slug}')
    assert en_previews.keys() == ko_previews.keys(), (slug, 'bilingual appendix parity')
    for kind in en_previews:
        assert preview_facts(en_previews[kind], False) == preview_facts(ko_previews[kind], True), (
            slug, kind, en_previews[kind], ko_previews[kind],
        )
    assert english.count('class="reading-detail"') == korean.count('class="reading-detail"')
    assert english.count('data-detail-kind="lean"') == korean.count('data-detail-kind="lean"'), (slug, 'bilingual lean card parity')
    assert 'Playground에서 실행 ↗' not in korean and 'Run in Playground ↗' not in korean, (slug, 'legacy playground wording')
    if has_lab_workbook(u):
        assert f'data-workbook-descriptor="../../workbooks/{workbook_stem(u)}-ko.json"' in korean, (slug, 'KO workbook descriptor')
        assert 'href="static/workbook-views.css"' in korean, (slug, 'KO workbook CSS')
        assert 'static/workbook-views.mjs' in ko.scripts, (slug, 'KO workbook module')
        assert 'static/workbook.js' not in ko.scripts, (slug, 'legacy KO workbook.js')
        assert 'class="lab-start"' not in korean and 'class="lab-new-tab-btn"' not in korean, (slug, 'legacy KO lab buttons')
    assert en.passages == ko.passages, (slug, 'bilingual passage IDs')
    if u == 1:
        assert 'class="pl-figure syntax-figure"' in korean, 'KO ch01 missing syntax figure'
        assert ('role="img"' in korean
                and '<title id="ch01-syntax-fig-title">구체 구문 문자열과 추상 구문 트리</title>' in korean), (
            'KO ch01 missing Korean syntax diagram title'
        )
    assert en.panels[0]['data-thread'] == ko.panels[0]['data-thread']
    assert en.panels[0]['data-revision'] == ko.panels[0]['data-revision']
    assert any(f'/PLBook/Translations/{module}.lean' in url for url in ko.links)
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
for u in ALL_UNITS:
    tag = unit_tag(u)
    assert ko_home.count(f'id="{tag}"') == 1, u
print('Both homepages share the reader layout, edition switch and chapter/appendix targets.')

# Check zero broken internal relative links across all published book pages.
page_ids = {}
for html_file in sorted(ROOT.rglob('index.html')):
    if 'slides/' in html_file.relative_to(ROOT).as_posix():
        continue
    text = html_file.read_text()
    parser = Chapter()
    parser.feed(text)
    page_ids[html_file.resolve()] = set(parser.ids)
    if parser.passages and html_file.parent.name.startswith(('chapter-', 'appendix-')):
        assert parser.term_refs and len(parser.term_refs) == len(set(parser.term_refs)), html_file
        assert text.count('class="term-ref term-ref--recall"') <= 12, html_file
        assert parser.scripts.count('static/term-popover.js') == 1, html_file
    if html_file.parent.name == 'glossary':
        targets = re.findall(r'<tr id="term-([^"]+)">', text)
        assert len(targets) == len(entries) and set(targets) == set(entries), html_file

for entry in entries.values():
    for field in ('glossary_href', 'glossary_href_ko', 'first_href'):
        if entry[field]:
            dest = urlsplit(entry[field])
            assert dest.fragment in page_ids[ROOT / dest.path], (field, entry[field])

for html_file in sorted(ROOT.rglob('index.html')):
    rel = html_file.relative_to(ROOT).as_posix()
    if 'slides/' in rel:
        continue
    text = html_file.read_text()
    base_match = re.search(r'<base href="([^"]*)"', text)
    origin = (html_file.parent / (base_match[1] if base_match else '')).resolve()
    parser = Chapter()
    parser.feed(text)
    for href in parser.links:
        if not href or href.startswith(('http://', 'https://', 'mailto:', 'javascript:', '#')):
            continue
        parsed = urlsplit(href)
        if parsed.path.startswith('find/') or parsed.path == '':
            continue
        target = (origin / parsed.path).resolve()
        if target.is_dir():
            target = target / 'index.html'
        assert target.is_file(), f'Broken internal link in {rel}: {href} -> {target}'
        if parsed.fragment and target in page_ids and not parsed.fragment.startswith('/'):
            assert parsed.fragment in page_ids[target], f'Broken fragment in {rel}: {href}'
print('All internal links and fragments across published HTML pages resolved cleanly.')

# Historical redirect fragments must never be shadowed on their old page and must exist on their target page.
redirect_payload = (ROOT / 'static/historical-redirects-data.js').read_text(encoding='utf-8')
assert redirect_payload.startswith('globalThis.PL_HISTORICAL_REDIRECTS = ')
redirect_config = json.loads(redirect_payload.split('=', 1)[1].rstrip().rstrip(';'))
translated_slugs = set(redirect_config['translated'])
for old_slug, fragment_map in redirect_config['fragments'].items():
    for old_anchor, (target_slug, target_anchor) in fragment_map.items():
        for src in (ROOT / old_slug / 'index.html', ROOT / 'ko' / old_slug / 'index.html'):
            if src in page_ids:
                assert old_anchor not in page_ids[src], (
                    f'Historical redirect anchor #{old_anchor} on {old_slug} is shadowed by a live ID on {src.relative_to(ROOT)}'
                )
        en_target = ROOT / target_slug / 'index.html'
        assert en_target in page_ids and target_anchor in page_ids[en_target], (
            f'Historical redirect target {target_slug}#{target_anchor} missing on {en_target.relative_to(ROOT)}'
        )
        if target_slug in translated_slugs:
            ko_target = ROOT / 'ko' / target_slug / 'index.html'
            assert ko_target in page_ids and target_anchor in page_ids[ko_target], (
                f'Historical redirect target ko/{target_slug}#{target_anchor} missing on {ko_target.relative_to(ROOT)}'
            )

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
for name in ('index.html', 'ko/index.html', 'chapter-01/index.html', 'ko/chapter-01/index.html',
             'chapter-13/index.html', 'ko/chapter-13/index.html', 'appendix-a1/index.html'):
    assert 'maximum-scale=1' not in (ROOT / name).read_text(), name

# Verify 1-A, 2-A/2-C, and 3-A layout & wording regressions.
import re as _re
for home_name in ('index.html', 'ko/index.html'):
    home = (ROOT / home_name).read_text()
    assert '<blockquote>' not in home, (home_name, 'unexpected blockquote in home')
    assert 'v2.0' not in home, (home_name, 'stale internal v2.0 label in home')
    for legacy in ('Map position.', '지도 위치.', '앞선 전제.', '다음 장 연결.'):
        assert legacy not in home, (home_name, legacy)
    assert home.count('<div class="table-scroll"><table class="tabular">') == home.count('<table class="tabular">'), home_name
    main_html = home[home.index('<main>'):home.index('</main>')]
    toc_heading = '<h2>차례</h2>' if home_name.startswith('ko/') else 'Contents</h2>'
    assert main_html.index('class="lean-env-banner"') < main_html.index(toc_heading), (home_name, 'banner must precede TOC heading')
    assert main_html.count('<table class="tabular">') == 2, (home_name, 'homepage must keep exactly 2 core tables')
    assert '<details class="reading-detail"' not in main_html, (home_name, 'homepage should not carry folded migration tables')
    assert ('href="ko/part-1/index.html"' if home_name.startswith('ko/') else 'href="part-1/index.html"') in main_html, home_name
    assert ('href="ko/part-2/index.html"' if home_name.startswith('ko/') else 'href="part-2/index.html"') in main_html, home_name
    assert ('href="ko/part-3/index.html"' if home_name.startswith('ko/') else 'href="part-3/index.html"') in main_html, home_name
    if home_name.startswith('ko/'):
        toc_part = main_html[main_html.index('<div class="course-toc">'):]
        before_toc = main_html[main_html.index('<h2>차례</h2>'):main_html.index('<div class="course-toc">')]
        assert 'ko/terms.json' not in before_toc, 'terms.json should move out of TOC intro paragraph'
        assert 'ko/terms.json' in toc_part, 'terms.json should live in reference materials'
        assert '</a> · 번역 대기' not in toc_part, 'pending status must use inline chip inside row link'
        assert 'class="toc-status"' in toc_part, 'missing toc-status pill chips'
for part_slug, prev_href, next_href in (
    ('part-1', 'index.html', 'chapter-01/index.html'),
    ('part-2', 'chapter-13/index.html', 'chapter-14/index.html'),
    ('part-3', 'chapter-29/index.html', 'chapter-30/index.html'),
):
    for edition in ('', 'ko'):
        page_path = ROOT / edition / part_slug / 'index.html'
        assert page_path.is_file(), page_path
        page = page_path.read_text()
        assert 'v2.0' not in page, (edition, part_slug, 'stale v2.0 in part intro')
        assert page.count('<aside class="chapter-guide">') == 1, (edition, part_slug)
        assert page.index('<div class="split-toc">') < page.index('<div class="split-toc book">'), (edition, part_slug)
        assert page.count('<div class="table-scroll"><table class="tabular">') == page.count('<table class="tabular">'), (edition, part_slug)
        expected_prev = ('ko/' + prev_href) if edition == 'ko' else prev_href
        expected_next = ('ko/' + next_href) if edition == 'ko' else next_href
        assert f'rel="prev" href="{expected_prev}"' in page, (edition, part_slug, expected_prev)
        assert f'rel="next" href="{expected_next}"' in page, (edition, part_slug, expected_next)
        alt = f'{part_slug}/index.html' if edition == 'ko' else f'ko/{part_slug}/index.html'
        assert f'href="{alt}"' in page.split('class="edition-switch"', 1)[1].split('</nav>', 1)[0], (edition, part_slug)
for card_slug, _, _, _ in REFERENCE_CARDS:
    en_path = ROOT / card_slug / 'index.html'
    ko_path = ROOT / 'ko' / card_slug / 'index.html'
    assert en_path.is_file() and ko_path.is_file(), (en_path, ko_path)
    en_page, ko_page = en_path.read_text(), ko_path.read_text()
    assert '<html lang="ko">' in ko_page and '<base href="../../">' in ko_page, card_slug
    assert f'href="ko/{card_slug}/index.html"' in en_page.split('class="edition-switch"', 1)[1].split('</nav>', 1)[0], card_slug
    assert f'href="{card_slug}/index.html"' in ko_page.split('class="edition-switch"', 1)[1].split('</nav>', 1)[0], card_slug
    en_parser, ko_parser = Chapter(), Chapter()
    en_parser.feed(en_page)
    ko_parser.feed(ko_page)
    assert len(en_parser.ids) == len(set(en_parser.ids)), (card_slug, 'duplicate EN HTML IDs')
    assert len(ko_parser.ids) == len(set(ko_parser.ids)), (card_slug, 'duplicate KO HTML IDs')
    en_main_parser, ko_main_parser = Chapter(), Chapter()
    en_main_parser.feed(en_page[en_page.index('<main>'):en_page.index('</main>')])
    ko_main_parser.feed(ko_page[ko_page.index('<main>'):ko_page.index('</main>')])
    assert en_main_parser.ids == ko_main_parser.ids, (card_slug, 'bilingual card anchor/paragraph ID parity')
    assert any(anchor.startswith(f'{card_slug}-p-') for anchor in ko_main_parser.ids), card_slug
    assert any(href.startswith(f'ko/{card_slug}/index.html#') for _, href, _ in search), (card_slug, 'missing in Korean search')
    ko_pagers = re.findall(r'<nav class="prev-next-buttons">.*?</nav>', ko_page, re.S)
    assert ko_pagers, (card_slug, 'missing Korean card pager')
    for ko_pager in ko_pagers:
        for _, _, english_card_title, _ in REFERENCE_CARDS:
            assert f'>{english_card_title}<' not in ko_pager, (card_slug, f'unlocalized pager label {english_card_title}')
for slug, direction, target in (
    ('lambda-card', 'next', 'glossary'),
    ('glossary', 'prev', 'lambda-card'),
):
    page = (ROOT / 'ko' / slug / 'index.html').read_text()
    for pager in re.findall(r'<nav class="prev-next-buttons">.*?</nav>', page, re.S):
        assert re.search(rf'<a\b[^>]*href="ko/{target}/#{target}"[^>]*rel="{direction}"', pager), (
            slug, direction, target
        )
for ko_file in sorted((ROOT / 'ko').rglob('index.html')):
    ko_rel = ko_file.relative_to(ROOT).as_posix()
    ko_text = ko_file.read_text()
    if '<main>' not in ko_text:
        continue
    # Strip the English edition-switch link before checking that card links stay inside ko/.
    stripped = re.sub(r'<nav class="edition-switch".*?</nav>', '', ko_text, count=1, flags=re.S)
    for card_slug, _, _, _ in REFERENCE_CARDS:
        assert f'href="{card_slug}/' not in stripped, (ko_rel, f'unlocalized {card_slug} link')
print('Bilingual references, anchor/paragraph ID parity, and Korean reference links checked.')
for n in range(1, 38):
    for edition in ('', 'ko'):
        page = (ROOT / edition / f'chapter-{n:02}/index.html').read_text()
        assert 'v2.0' not in page, (edition, n, 'stale internal v2.0 label in chapter')
        assert page.count('<aside class="chapter-guide">') == 1, (edition, n, 'chapter-guide')
        assert page.count('class="lean-meta"') == 1, (edition, n, 'lean-meta')
        for legacy in ('Map position.', 'Link to what follows.', '지도 위치.', '앞선 전제.', '다음 장과의 연결.', '<strong>다음 장 연결.</strong>'):
            assert legacy not in page, (edition, n, legacy)
        for summary in _re.findall(r'<details class="reading-detail"[^>]*><summary>(.*?)</summary>', page, _re.S):
            assert '(Checked in Lean)' not in summary and '(Lean으로 검사됨)' not in summary, (edition, n, summary)
        app_pos = page.index('<details class="chapter-appendix"')
        assert 'math-block--' in page[:app_pos], (edition, n, 'missing math-block')
        assert 'math-block--' not in page[app_pos:], (edition, n, 'math-block leaked into appendix')
        assert page.count('<div class="table-scroll"><table class="tabular">') == page.count('<table class="tabular">'), (edition, n)
    en_kinds = _re.findall(r'class="math-block math-block--(theorem|definition|example)"',
                           (ROOT / f'chapter-{n:02}/index.html').read_text())
    ko_kinds = _re.findall(r'class="math-block math-block--(theorem|definition|example)"',
                           (ROOT / f'ko/chapter-{n:02}/index.html').read_text())
    assert en_kinds == ko_kinds, (n, 'bilingual math-block parity')
for app_n in range(1, 8):
    page = (ROOT / f'appendix-a{app_n}/index.html').read_text()
    assert page.count('<aside class="chapter-guide">') == 1, (f'appendix-a{app_n}', 'chapter-guide')
    for legacy in ('Map position.', 'Where it leads.'):
        assert legacy not in page, (f'appendix-a{app_n}', legacy)
    app_pos = page.index('<details class="chapter-appendix"')
    assert 'math-block--' in page[:app_pos], (f'appendix-a{app_n}', 'missing math-block')
    assert 'math-block--' not in page[app_pos:], (f'appendix-a{app_n}', 'math-block leaked into appendix')
    assert page.count('<div class="table-scroll"><table class="tabular">') == page.count('<table class="tabular">'), f'appendix-a{app_n}'
assert (ROOT / 'lean/CEK.html').is_file(), 'missing lean/CEK.html'
assert (ROOT / 'lean/ArithSafety.html').is_file(), 'missing lean/ArithSafety.html'
assert (ROOT / 'lean/STLC.html').is_file(), 'missing lean/STLC.html'
assert (ROOT / 'lean/Unify.html').is_file(), 'missing lean/Unify.html'
assert (ROOT / 'lean/Subtyping.html').is_file(), 'missing lean/Subtyping.html'
assert (ROOT / 'lean/Safety.html').is_file(), 'missing lean/Safety.html'
assert (ROOT / 'lean/CounterClients.html').is_file(), 'missing lean/CounterClients.html'
assert (ROOT / 'lean/TypedCounter.html').is_file(), 'missing lean/TypedCounter.html'
assert (ROOT / 'lean/Fold.html').is_file(), 'missing lean/Fold.html'
assert (ROOT / 'lean/Algebra.html').is_file(), 'missing lean/Algebra.html'
print('Chapter guides, quiet Lean metadata, statement blocks, and table wrappers checked.')

# Inline reader credits and bilingual Reader contributions chapter.
for edition in ('', 'ko'):
    ch1 = (ROOT / edition / 'chapter-01/index.html').read_text()
    if '<main>' in ch1:
        assert 'class="reader-credit"' in ch1, (edition, 'missing inline reader credit on chapter 1')
        assert '@Maokami' in ch1, (edition, 'missing @Maokami credit on chapter 1')
for rel, lang, base, title, alternate in (
    ('contributions/index.html', 'en', './../', 'Reader contributions', 'ko/contributions/index.html'),
    ('ko/contributions/index.html', 'ko', '../../', '독자 기여', 'contributions/index.html'),
):
    page = (ROOT / rel).read_text()
    assert f'<html lang="{lang}">' in page and f'<base href="{base}">' in page, rel
    assert f'<h1 id="contributions">{title}</h1>' in page, rel
    assert f'href="{alternate}"' in page.split('class="edition-switch"', 1)[1].split('</nav>', 1)[0], rel
    assert 'class="contributions-table"' in page and '@Maokami' in page, rel
    assert ('익명 독자' if lang == 'ko' else 'Anonymous reader') in page, rel
open_notes = json.loads((ROOT / 'open-notes.json').read_text())
assert open_notes.get('schema_version') == 1 and isinstance(open_notes.get('notes'), list)
print('Inline reader credits, open notes snapshot, and bilingual contributions chapter checked.')

reader_notes = json.loads((ROOT / 'reader-notes.json').read_text())
assert reader_notes.get('schema_version') == 1 and reader_notes.get('repository') == REPOSITORY
assert isinstance(reader_notes.get('notes'), list)
expected_notes = {('issues', note['number']) for note in open_notes['notes']}
for note in resolved_issues():
    expected_notes.add(('issues', note['number']))
    assert note in reader_notes['notes']
expected_notes.update(('discussions', note['number']) for note in load_discussion_notes())
actual_notes = [(note['kind'], note['number']) for note in reader_notes['notes']]
assert len(actual_notes) == len(expected_notes) and set(actual_notes) == expected_notes
print('Combined reader notes snapshot matches the approved Issue and Discussion sources.')
