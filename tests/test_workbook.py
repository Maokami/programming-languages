import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))
import editions
import study

EXPECTED_LAB_REVISION = "d435b67527d49b5f9afb01ea7a48eca454ed5b4b"
EXPECTED_SESSIONS = {
    "01": {
        "firstTheorem": "plusFour",
        "files": [
            "PLBook/IMP/Language.lean",
            "Labs/Evaluation.lean",
            "Exercises/Session01.lean",
        ],
    },
    "02": {
        "firstTheorem": "sequenceRun",
        "files": [
            "PLBook/IMP/Language.lean",
            "Exercises/Session02.lean",
        ],
    },
    "03": {
        "firstTheorem": "assignmentResult",
        "files": [
            "PLBook/IMP/Language.lean",
            "Exercises/Session03.lean",
        ],
    },
    "04": {
        "firstTheorem": "threeStepPath",
        "files": [
            "PLBook/IMP/Language.lean",
            "Exercises/Session04.lean",
        ],
    },
    "05": {
        "firstTheorem": "stepInContext",
        "files": [
            "PLBook/IMP/Language.lean",
            "Labs/Paths.lean",
            "Exercises/Session05.lean",
        ],
    },
    "06": {
        "firstTheorem": "equivalentProperties",
        "files": [
            "PLBook/IMP/Language.lean",
            "Labs/Equivalence.lean",
            "Exercises/Session06.lean",
        ],
    },
}


def run_node_json(js_code, payload=None):
    env = os.environ.copy()
    if payload is not None:
        env["WORKBOOK_TEST_PAYLOAD"] = json.dumps(payload)
    result = subprocess.run(
        ["node", "-e", js_code],
        cwd=ROOT,
        env=env,
        text=True,
        capture_output=True,
    )
    if result.returncode != 0:
        raise AssertionError(
            f"Node script failed (rc={result.returncode}):\nSTDOUT:\n{result.stdout}\nSTDERR:\n{result.stderr}"
        )
    return json.loads(result.stdout)


def find_lean_command():
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    # Prefer direct `lean` over `lake env lean` so offline checkouts without `.lake`
    # do not fetch Lake dependencies and elaboration stays strictly Lean-core-only.
    lean = shutil.which("lean", path=env["PATH"])
    if lean:
        return [lean], env
    lake = shutil.which("lake", path=env["PATH"])
    if lake:
        return [lake, "env", "lean"], env
    return None, env


def find_local_labs_repo(revision, *, explicit_only=False):
    candidates = []
    if os.environ.get("PL_SEMANTICS_LABS_DIR"):
        candidates.append(Path(os.environ["PL_SEMANTICS_LABS_DIR"]))
    if not explicit_only:
        direct_sibling = ROOT.parent / "pl-semantics-labs"
        if direct_sibling.is_dir():
            candidates.append(direct_sibling)
        sibling_dir = ROOT.parent.parent / "pl-semantics-labs"
        if sibling_dir.is_dir():
            candidates.extend(sorted(p for p in sibling_dir.iterdir() if p.is_dir()))
    for candidate in candidates:
        if not (candidate / ".git").exists():
            continue
        check = subprocess.run(
            ["git", "-C", str(candidate), "cat-file", "-e", f"{revision}^{{commit}}"],
            check=False,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if check.returncode == 0:
            return candidate
    return None


def sample_chapter_page(ko, seminar=True):
    labels = (
        ("연습문제", "해답과 더 읽을거리", "세미나 읽기", "출처와 형식화")
        if ko
        else ("Exercises", "Solutions and Further Reading", "Reading for the Seminar", "Sources and Formalization")
    )
    sections = []
    for idx, label in enumerate(labels, 1):
        if idx == 3 and not seminar:
            continue
        sections.append(
            f'<section><h2 id="s{idx}">{label}<span class="permalink-widget">#</span></h2>'
            f"<p>Body {idx}</p></section>"
        )
    return "<main>" + "".join(sections) + "</main>"


EXPECTED_BOOK_IMPORTS = {
    7: ("IMP.Denotation",),
    8: ("IMP.Denotation",),
    9: ("IMP.Correspondence", "IMP.Denotation"),
    10: ("IMP.Hoare",),
    11: ("IMP.Hoare",),
    12: ("IMP.Hoare",),
    16: ("Lambda.CEK",),
    17: ("Lambda.ArithSafety",),
    18: ("Lambda.STLC",),
    19: ("Lambda.STLC",),
    20: ("Lambda.STLC",),
    22: ("Lambda.Unify",),
    24: ("Lambda.Subtyping",),
    29: ("Lambda.Safety",),
    31: (),
    32: ("IMP.Fold", "Category.Algebra"),
}


class StudyWorkbookTests(unittest.TestCase):
    def test_pinned_lab_revision_and_range(self):
        self.assertEqual(study.LAB_REVISION, EXPECTED_LAB_REVISION)
        self.assertEqual(study.LAB_MAX_SESSION, 6)
        for u in (*range(1, 7), *EXPECTED_BOOK_IMPORTS):
            self.assertTrue(study.has_lab_workbook(u), u)
        for u in (-1, 0, 13, 30, *range(33, 38), "A1", "A7"):
            self.assertFalse(study.has_lab_workbook(u), u)

    def test_practice_and_chapter_tools_across_all_units(self):
        rev = "a" * 40
        for u in editions.ALL_UNITS:
            expected_lab = u in range(1, 7) or u in EXPECTED_BOOK_IMPORTS
            for ko in (False, True):
                with self.subTest(unit=u, ko=ko):
                    widget = study.practice(u, ko)
                    tools = study.chapter_tools(u, f"Title {u}", rev, "", ko, f"Title {u}", None)
                    if expected_lab:
                        session = f"{u:02}"
                        edition = "ko" if ko else "en"
                        prefix = "../../" if ko else "../"
                        self.assertIn(f'class="lean-lab" data-session="{session}"', widget)
                        stem = f"session-{session}" if u <= 6 else f"chapter-{session}"
                        revision = EXPECTED_LAB_REVISION if u <= 6 else "1"
                        self.assertIn(f'data-revision="{revision}"', widget)
                        self.assertIn(f'data-workbook-descriptor="{prefix}workbooks/{stem}-{edition}.json"', widget)
                        if u <= 6:
                            self.assertIn(
                                f"{study.LAB_REPO}/blob/{EXPECTED_LAB_REVISION}/Exercises/Session{session}.lean",
                                widget,
                            )
                        self.assertNotIn("https://codespaces.new/Maokami/pl-semantics-labs?quickstart=1", widget)
                        self.assertIn("Lean 실습" if ko else "Lean practice", widget)
                        self.assertNotIn('class="lab-start"', widget)
                        self.assertNotIn('class="lab-new-tab-btn"', widget)
                        self.assertIn("원본 보기 ↗" if ko else "View source ↗", widget)
                        self.assertIn('<link rel="stylesheet" href="static/workbook-views.css">', tools)
                        self.assertIn('<script type="module" src="static/workbook-views.mjs"></script>', tools)
                        self.assertNotIn("static/workbook.js", tools)
                    else:
                        self.assertEqual(widget, "")
                        self.assertNotIn("static/workbook.js", tools)
                        self.assertNotIn("static/workbook-views.mjs", tools)
                        self.assertNotIn("static/workbook-views.css", tools)

    def test_book_workbooks_publish_imports_and_descriptors(self):
        with TemporaryDirectory() as tmp:
            site = Path(tmp)
            study.write_workbooks(site)
            for number, modules in EXPECTED_BOOK_IMPORTS.items():
                name = f"chapter-{number:02}"
                starter = site / "workbooks" / f"{name}.lean"
                with self.subTest(chapter=number):
                    self.assertTrue(starter.is_file(), starter)
                    self.assertEqual(starter.read_bytes(), (ROOT / "verso/workbooks" / starter.name).read_bytes())
                    text = starter.read_text(encoding="utf-8")
                    self.assertEqual(re.findall(r"(?m)^import (.+)$", text),
                                     [f"PLBook.{module}" for module in modules])
                    if number in (31, 32):
                        self.assertEqual(len(re.findall(r"(?m)^  sorry$", text)), 3)
                    elif modules and modules[0].startswith("Lambda."):
                        self.assertIn(len(re.findall(r"(?m)^  sorry$", text)), range(2, 5))
                    for edition, prefix in (("en", "../"), ("ko", "../../")):
                        descriptor = f"workbooks/{name}-{edition}.json"
                        panel = study.practice(number, edition == "ko")
                        self.assertIn(f'data-workbook-descriptor="{prefix}{descriptor}"', panel)
                        self.assertIn(f'href="workbooks/{name}.lean"', panel)
                        self.assertIn('class="workbook-intro"', panel)
                        self.assertEqual(json.loads((site / descriptor).read_text()), {
                            "book": "programming-languages", "edition": edition,
                            "chapter": name, "exercise": "workbook", "revision": "1",
                            "starter": f"./{name}.lean", "editor": "https://plbook-lean.duckdns.org/",
                            "project": "PLBook",
                        })

    def test_korean_workbook_goals_use_glossary_terms(self):
        goals = {
            10: ("Hoare 삼중항", "최약 자유 사전 조건"),
            11: ("루프 불변식",),
            12: ("변량", "종료", "전체 정확성"),
            16: ("클로저", "연속", "결정성"),
            17: ("타입 판단의 역전", "정준형", "타입 안전성"),
            18: ("타입 문맥", "약화", "타입 보존 항 치환 보조정리"),
            19: ("정준형", "진행", "보존"),
            20: ("곱 타입", "합 타입", "정준형", "사영", "case 항", "가지"),
            22: ("출현 검사", "단일화", "단일화자"),
            24: ("반변", "공변", "알고리즘적 서브타이핑"),
            29: ("저장소 타입", "타입 안전성", "진행", "보존"),
            31: ("논리 관계", "표현 독립성"),
            32: ("초기 대수", "접기", "접기 융합"),
        }
        for number, terms in goals.items():
            panel = study.practice(number, True)
            for term in terms:
                with self.subTest(chapter=number, term=term):
                    self.assertIn(term, panel)

    def test_practice_rejects_nonpositive_chapter_numbers(self):
        for bad in (-5, 0):
            for ko in (False, True):
                self.assertEqual(study.practice(bad, ko), "")
                tools = study.chapter_tools(bad, "Bad", "a" * 40, "", ko, "Bad", None)
                self.assertNotIn("static/workbook.js", tools)
                self.assertNotIn("static/workbook-views.mjs", tools)

    def test_workbook_descriptor_and_write_workbooks(self):
        with patch.dict(os.environ, {}, clear=False):
            os.environ.pop("LEAN_PLAYGROUND_URL", None)
            os.environ.pop("LEAN_PLAYGROUND_PROJECT", None)
            en_desc = study.workbook_descriptor(1, False)
            ko_desc = study.workbook_descriptor(6, True)
        self.assertEqual(
            en_desc,
            {
                "book": "programming-languages",
                "edition": "en",
                "chapter": "session-01",
                "exercise": "workbook",
                "revision": EXPECTED_LAB_REVISION,
                "starter": "./session-01.lean",
                "editor": "https://plbook-lean.duckdns.org/",
                "project": "PLBook",
                "fallbackProject": "lean-v4.35.0",
            },
        )
        self.assertEqual(ko_desc["edition"], "ko")
        self.assertEqual(ko_desc["chapter"], "session-06")
        self.assertEqual(ko_desc["starter"], "./session-06.lean")
        with self.assertRaises(ValueError):
            study.workbook_descriptor(13, False)
        with self.assertRaises(ValueError):
            study.workbook_descriptor(0, False)
        with self.assertRaises(ValueError):
            study.workbook_descriptor(1, False, editor="http://insecure.example/")
        with self.assertRaises(ValueError):
            study.workbook_descriptor(1, False, project="../bad")

        with patch.dict(os.environ, {}, clear=True), TemporaryDirectory() as tmp:
            site = Path(tmp)
            study.write_workbooks(site)
            wb_dir = site / "workbooks"
            for n in range(1, 7):
                session = f"{n:02}"
                starter = wb_dir / f"session-{session}.lean"
                self.assertTrue(starter.is_file(), starter)
                text = starter.read_text(encoding="utf-8")
                self.assertTrue(
                    text.startswith(
                        f"-- Workbook {session}: find theorem {EXPECTED_SESSIONS[session]['firstTheorem']} below.\n"
                    ),
                    session,
                )
                self.assertNotRegex(text, r"(?m)^import\s+")
                for edition in ("en", "ko"):
                    desc_path = wb_dir / f"session-{session}-{edition}.json"
                    self.assertTrue(desc_path.is_file(), desc_path)
                    desc = json.loads(desc_path.read_text(encoding="utf-8"))
                    self.assertEqual(desc["edition"], edition)
                    self.assertEqual(desc["chapter"], f"session-{session}")
                    self.assertEqual(desc["starter"], f"./session-{session}.lean")
                    self.assertEqual(desc["editor"], "https://plbook-lean.duckdns.org/")
                    self.assertEqual(desc["project"], "PLBook")
                    self.assertEqual(desc["fallbackProject"], "lean-v4.35.0")

        with TemporaryDirectory() as empty_src, TemporaryDirectory() as tmp, self.assertRaises(FileNotFoundError):
            study.write_workbooks(Path(tmp), source_dir=Path(empty_src))

    def test_workbook_env_reaches_the_chapter_descriptors(self):
        env = {
            "LEAN_PLAYGROUND_URL": " https://editor.example/lean/ ",
            "LEAN_PLAYGROUND_PROJECT": " Course.v2-IMP_1 ",
        }
        with patch.dict(os.environ, env, clear=True), TemporaryDirectory() as tmp:
            site = Path(tmp)
            study.write_workbooks(site)
            for ko, edition, prefix in ((False, "en", "../"), (True, "ko", "../../")):
                with self.subTest(edition=edition):
                    page = study.practice(2, ko)
                    href = f"workbooks/session-02-{edition}.json"
                    self.assertIn(f'data-workbook-descriptor="{prefix}{href}"', page)
                    descriptor = json.loads((site / href).read_text(encoding="utf-8"))
                    self.assertEqual(descriptor["editor"], "https://editor.example/lean/")
                    self.assertEqual(descriptor["project"], "Course.v2-IMP_1")
                    self.assertEqual(descriptor["edition"], edition)
                    self.assertEqual(descriptor["chapter"], "session-02")
                    self.assertEqual(descriptor["revision"], EXPECTED_LAB_REVISION)
                    self.assertEqual(descriptor["starter"], "./session-02.lean")

    def test_workbook_env_blank_values_and_loopback_editor(self):
        for raw in ("", " \t "):
            with self.subTest(raw=raw), patch.dict(os.environ, {
                "LEAN_PLAYGROUND_URL": raw, "LEAN_PLAYGROUND_PROJECT": raw,
            }, clear=True):
                descriptor = study.workbook_descriptor(1, False)
                self.assertEqual(descriptor["editor"], "https://plbook-lean.duckdns.org/")
                self.assertEqual(descriptor["project"], "PLBook")
        with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": "http://127.0.0.1:8000/editor"}, clear=True):
            descriptor = study.workbook_descriptor(1, False)
            self.assertEqual(descriptor["editor"], "http://127.0.0.1:8000/editor/")
            self.assertEqual(descriptor["project"], "PLBook")

    def test_workbook_env_rejects_invalid_editor_urls_and_projects(self):
        for url in ("http://editor.example/", "//editor.example/", "https:///path",
                    "https://editor.example/?project=PLBook", "https://editor.example/#PLBook"):
            with (
                self.subTest(url=url),
                patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": url}, clear=True),
                self.assertRaisesRegex(ValueError, "Invalid LEAN_PLAYGROUND_URL"),
            ):
                study.workbook_descriptor(1, False)
        for project in ("../PLBook", "PL Book", "a" * 129):
            with (
                self.subTest(project=project),
                patch.dict(os.environ, {"LEAN_PLAYGROUND_PROJECT": project}, clear=True),
                self.assertRaisesRegex(ValueError, "Invalid workbook project name"),
            ):
                study.workbook_descriptor(1, False)

    def test_reading_materials_places_workbooks_in_supported_chapters(self):
        for u in (1, 4, 6, 7, 10, 12):
            for ko in (False, True):
                rendered = study.reading_materials(sample_chapter_page(ko), u, ko)
                self.assertIn(f'class="lean-lab" data-session="{u:02}"', rendered)
                self.assertLess(
                    rendered.index('data-kind="exercises"'),
                    rendered.index('class="lean-lab"'),
                )
                self.assertLess(
                    rendered.index('class="lean-lab"'),
                    rendered.index('data-kind="solutions"'),
                )
        for u in (13, "A1"):
            for ko in (False, True):
                rendered = study.reading_materials(sample_chapter_page(ko), u, ko)
                self.assertNotIn('class="lean-lab"', rendered)

    def test_reading_materials_without_seminar_preserves_appendix_ids_and_defaults(self):
        for ko in (False, True):
            with self.subTest(ko=ko):
                rendered = study.reading_materials(sample_chapter_page(ko, seminar=False), 22, ko)
                self.assertNotIn('data-kind="seminar"', rendered)
                for kind, anchor in (('solutions', 's2'), ('sources', 's4')):
                    self.assertIn(f'data-kind="{kind}"><summary><h2 id="{anchor}">', rendered)


class WorkbookJsTests(unittest.TestCase):
    def test_workbook_js_sessions_and_toolchain_match(self):
        toolchain = (ROOT / "verso/lean-toolchain").read_text(encoding="utf-8").strip()
        expected_version = toolchain.split(":", 1)[1]
        data = run_node_json(
            """
            const wb = require('./verso/static/workbook.js');
            const out = {
              project: wb.LEAN_WEB_PROJECT,
              sessions: Object.keys(wb.SESSIONS).sort(),
              details: {},
            };
            for (const s of out.sessions) {
              out.details[s] = {
                firstTheorem: wb.SESSIONS[s].firstTheorem,
                files: wb.sessionFiles(s).map(f => f.path),
              };
            }
            console.log(JSON.stringify(out));
            """
        )
        self.assertEqual(data["project"], f"lean-{expected_version}")
        self.assertEqual(data["sessions"], sorted(EXPECTED_SESSIONS))
        for session, expected in EXPECTED_SESSIONS.items():
            self.assertEqual(data["details"][session], expected, session)

    def test_workbook_js_deduplication_and_import_validation(self):
        data = run_node_json(
            """
            const wb = require('./verso/static/workbook.js');
            const results = {};

            // Unknown session and prototype keys must throw cleanly.
            try {
              wb.sessionFiles('07');
              results.unknownSessionError = null;
            } catch (e) {
              results.unknownSessionError = e.message;
            }
            try {
              wb.sessionFiles('constructor');
              results.protoSessionError = null;
            } catch (e) {
              results.protoSessionError = e.message;
            }
            try {
              wb.resolveModules(['constructor']);
              results.protoModuleError = null;
            } catch (e) {
              results.protoModuleError = e.message;
            }

            // Cyclic dependency must throw cleanly instead of returning a partial order.
            try {
              wb.resolveModules(['A'], { 'A': ['B'], 'B': ['A'] });
              results.cycleError = null;
            } catch (e) {
              results.cycleError = e.message;
            }

            // Diamond dependency deduplication via resolveModules.
            const diamondDeps = {
              'A': [],
              'B': ['A'],
              'C': ['A'],
              'D': ['B', 'C'],
            };
            results.diamond = wb.resolveModules(['D'], diamondDeps);

            // Exact import stripping (including CRLF normalization).
            results.stripped = wb.stripExpectedImports(
              'import PLBook.IMP.Language\\r\\nnamespace X\\r\\nend X\\r\\n',
              ['PLBook.IMP.Language']
            );

            // Mismatched expected import must throw.
            try {
              wb.stripExpectedImports('import Wrong.Mod\\n', ['PLBook.IMP.Language']);
              results.mismatchError = null;
            } catch (e) {
              results.mismatchError = e.message;
            }

            // Unexpected extra import must throw.
            try {
              wb.stripExpectedImports('import PLBook.IMP.Language\\nimport Extra.Mod\\n', ['PLBook.IMP.Language']);
              results.extraImportError = null;
            } catch (e) {
              results.extraImportError = e.message;
            }

            // URL encoding roundtrip.
            const sample = '-- Workbook 04: find theorem threeStepPath below.\\n#check 1';
            results.url = wb.workbookEditorUrl(sample);

            // Target line & sorry line lookup (ignores commented sorry and prefers sorry after target theorem).
            const targetSample = [
              '-- header with sorry in comment',
              'def preHelper : Nat := sorry',
              '-- another sorry comment',
              'theorem assignmentResult : True := by',
              '  -- inline sorry comment',
              '  sorry',
              'theorem deterministic : True := by',
              '  sorry',
            ].join('\\n');
            results.target = wb.findExerciseTarget(targetSample, 'assignmentResult');
            results.missingTarget = wb.findExerciseTarget(targetSample, 'nonExistent');
            console.log(JSON.stringify(results));
            """
        )
        self.assertIsNotNone(data["unknownSessionError"])
        self.assertIn("Unknown workbook session", data["protoSessionError"])
        self.assertIn("Unknown workbook module", data["protoModuleError"])
        self.assertIn("Cyclic workbook module dependency", data["cycleError"])
        self.assertEqual(data["diamond"], ["A", "B", "C", "D"])
        self.assertEqual(data["stripped"], "namespace X\nend X\n")
        self.assertIsNotNone(data["mismatchError"])
        self.assertIsNotNone(data["extraImportError"])
        self.assertTrue(data["url"].startswith("https://live.lean-lang.org/#project=lean-v4.35.0&code="))
        self.assertEqual(
            unquote(data["url"].split("&code=", 1)[1]),
            "-- Workbook 04: find theorem threeStepPath below.\n#check 1",
        )
        self.assertEqual(data["target"], {"theoremLine": 4, "sorryLine": 6})
        self.assertEqual(data["missingTarget"], {"theoremLine": None, "sorryLine": 2})

    def test_workbook_js_dom_interaction_and_error_recovery(self):
        data = run_node_json(
            """
            const wb = require('./verso/static/workbook.js');

            function makeEl(tag) {
              const classSet = new Set();
              const el = {
                tagName: tag.toUpperCase(),
                hidden: false,
                disabled: false,
                textContent: '',
                title: '',
                get className() { return [...classSet].join(' '); },
                set className(v) {
                  classSet.clear();
                  for (const c of String(v || '').split(/\\s+/).filter(Boolean)) classSet.add(c);
                },
                classList: {
                  add(...cls) { for (const c of cls) classSet.add(c); },
                  remove(...cls) { for (const c of cls) classSet.delete(c); },
                  contains(c) { return classSet.has(c); },
                },
                dataset: {},
                attrs: {},
                children: [],
                listeners: {},
                afterNode: null,
                replacedBy: null,
                focused: false,
                removed: false,
                parent: null,
                focus() { this.focused = true; },
                remove() {
                  this.removed = true;
                  if (this.parent) {
                    const idx = this.parent.children.indexOf(this);
                    if (idx !== -1) this.parent.children.splice(idx, 1);
                  }
                },
                setAttribute(k, v) { this.attrs[k] = String(v); },
                removeAttribute(k) { delete this.attrs[k]; },
                getAttribute(k) { return this.attrs[k] ?? null; },
                replaceChildren(...nodes) {
                  this.children = nodes;
                  for (const n of nodes) if (n && typeof n === 'object') n.parent = this;
                },
                append(...nodes) {
                  for (const n of nodes) {
                    if (n && typeof n === 'object') n.parent = this;
                    this.children.push(n);
                  }
                },
                after(node) { this.afterNode = node; },
                replaceWith(node) {
                  this.replacedBy = node;
                  if (this.parent) {
                    const idx = this.parent.children.indexOf(this);
                    if (idx !== -1) {
                      if (node && typeof node === 'object') node.parent = this.parent;
                      this.parent.children[idx] = node;
                    }
                  }
                },
                addEventListener(ev, fn) {
                  if (!this.listeners[ev]) this.listeners[ev] = [];
                  this.listeners[ev].push(fn);
                },
                dispatch(ev) {
                  for (const fn of (this.listeners[ev] || [])) fn();
                },
                querySelectorAll(sel) {
                  const found = [];
                  const walk = (nodes) => {
                    for (const n of nodes) {
                      if (!n || typeof n === 'string') continue;
                      if ((sel.startsWith('.') && n.classList.contains(sel.slice(1))) || sel.toUpperCase() === n.tagName) {
                        found.push(n);
                      }
                      walk(n.children || []);
                    }
                  };
                  walk(this.children);
                  return found;
                },
                querySelector(sel) {
                  return this.querySelectorAll(sel)[0] || null;
                },
              };
              return el;
            }

            async function runScenario({
              session,
              revision = 'rev123',
              lang,
              failFetch,
              playgroundUrl,
              playgroundProject,
              action = 'start',
              blockPopup = false,
              triggerFrameEvent = 'load',
              moveFocusWhilePending = false,
            }) {
              const body = makeEl('body');
              const otherControl = makeEl('button');
              otherControl.className = 'other-control';
              const button = makeEl('button');
              button.className = 'lab-start';
              button.hidden = true;
              const newTabBtn = makeEl('button');
              newTabBtn.className = 'lab-new-tab-btn';
              newTabBtn.hidden = true;
              const actions = makeEl('div');
              actions.className = 'lab-actions';
              actions.append(button, newTabBtn);
              const status = makeEl('p');
              status.className = 'lab-status';
              const instruction = makeEl('p');
              instruction.className = 'lab-instruction';
              const hint = makeEl('p');
              hint.className = 'lab-hint';
              hint.hidden = true;
              const lab = makeEl('div');
              lab.dataset = { session };
              if (revision !== undefined) lab.dataset.revision = revision;
              if (playgroundUrl !== undefined) lab.dataset.playgroundUrl = playgroundUrl;
              if (playgroundProject !== undefined) lab.dataset.playgroundProject = playgroundProject;
              lab.append(instruction, actions, hint, status);
              const doc = {
                documentElement: { lang },
                body,
                activeElement: action === 'newtab' || action === 'newtab-then-start' ? newTabBtn : button,
                querySelector: (sel) => sel === '.lean-lab' ? lab : null,
                createElement: (tag) => {
                  const el = makeEl(tag);
                  el.focus = () => { el.focused = true; doc.activeElement = el; };
                  return el;
                },
              };
              for (const ctrl of [button, newTabBtn, otherControl]) {
                ctrl.focus = () => { ctrl.focused = true; doc.activeElement = ctrl; };
              }
              const origSetTimeout = globalThis.setTimeout;
              const timers = [];
              if (triggerFrameEvent === 'slow') {
                globalThis.setTimeout = (fn, ms) => {
                  const id = timers.push({ fn, ms, cleared: false });
                  return { id, unref() {} };
                };
              }
              const fetched = [];
              const fakeFiles = {
                'PLBook/IMP/Language.lean': 'namespace PLBook.IMP\\nend PLBook.IMP\\n',
                'Labs/Paths.lean': 'import PLBook.IMP.Language\\nnamespace PLBook.IMP\\nend PLBook.IMP\\n',
                'Exercises/Session05.lean': 'import Labs.Paths\\ntheorem stepInContext : True := by\\n  sorry\\n',
              };
              const fakeFetch = async (url) => {
                fetched.push(url);
                // Simulate real browser behavior where disabling the active button blurs to document.body,
                // or the reader moves focus to another control while fetch is in flight.
                if (moveFocusWhilePending) {
                  doc.activeElement = otherControl;
                } else if (doc.activeElement && doc.activeElement.disabled) {
                  doc.activeElement = body;
                }
                if (failFetch) return { ok: false, text: async () => '' };
                const prefix = 'https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/';
                const rel = url.startsWith(prefix) ? url.slice(prefix.length) : '';
                if (!(rel in fakeFiles)) return { ok: false, text: async () => '' };
                return { ok: true, text: async () => fakeFiles[rel] };
              };
              const openedTabs = [];
              const fakeOpen = (url, target) => {
                if (blockPopup) return null;
                const tab = { opener: 'parent', closed: false, location: { href: url }, target, close() { this.closed = true; } };
                openedTabs.push(tab);
                return tab;
              };
              wb.initWorkbook(doc, fakeFetch, fakeOpen);
              const beforeClick = {
                buttonHidden: button.hidden,
                buttonText: button.textContent,
                newTabHidden: newTabBtn.hidden,
                hintHidden: hint.hidden,
                hintText: hint.textContent,
                instructionTexts: instruction.children.map(c => typeof c === 'string' ? c : c.textContent),
              };
              if (action === 'start' && button.listeners.click && button.listeners.click[0]) {
                await button.listeners.click[0]();
              } else if (action === 'newtab' && newTabBtn.listeners.click && newTabBtn.listeners.click[0]) {
                await newTabBtn.listeners.click[0]();
              } else if (action === 'newtab-then-start') {
                await newTabBtn.listeners.click[0]();
                await button.listeners.click[0]();
              }
              const panel = lab.querySelector('.lab-editor-panel');
              const frame = lab.querySelector('iframe');
              const frameWrap = lab.querySelector('.lab-frame-wrap');
              const jump = lab.querySelector('.lab-jump');
              const jumpCount = lab.querySelectorAll('.lab-jump').length;
              const loadingBeforeEvent = frameWrap ? frameWrap.classList.contains('is-loading') : false;
              if (triggerFrameEvent === 'slow') {
                for (const t of timers) t.fn();
                globalThis.setTimeout = origSetTimeout;
              } else if (frame && triggerFrameEvent) {
                frame.dispatch(triggerFrameEvent);
              }
              const loadingAfterEvent = frameWrap ? frameWrap.classList.contains('is-loading') : false;
              const frameStateAfterEvent = frameWrap ? frameWrap.dataset.state : null;
              const toggleInitial = panel ? {
                sameButton: button.replacedBy === null,
                focused: button.focused,
                label: button.textContent,
                expanded: button.attrs['aria-expanded'],
                controls: button.attrs['aria-controls'],
              } : null;
              let toggleAfterHide = null;
              let toggleAfterShow = null;
              if (panel && button.listeners.click && button.listeners.click[0]) {
                await button.listeners.click[0]();
                toggleAfterHide = {
                  panelHidden: panel.hidden,
                  frameHidden: frame ? frame.hidden : null,
                  label: button.textContent,
                  expanded: button.attrs['aria-expanded'],
                };
                await button.listeners.click[0]();
                toggleAfterShow = {
                  panelHidden: panel.hidden,
                  frameHidden: frame ? frame.hidden : null,
                  label: button.textContent,
                  expanded: button.attrs['aria-expanded'],
                };
              }
              const replacedNewTab = newTabBtn.replacedBy;
              return {
                beforeClick,
                fetched,
                openedTabs,
                buttonDisabled: button.disabled,
                newTabBtnDisabled: newTabBtn.disabled,
                newTabBtnFocused: newTabBtn.focused,
                activeClass: doc.activeElement ? doc.activeElement.className : null,
                busyAttr: lab.attrs['aria-busy'] ?? null,
                statusText: status.textContent,
                statusChildren: status.children.map(c => typeof c === 'string' ? c : { text: c.textContent, href: c.href, className: c.className }),
                newTabHref: replacedNewTab ? replacedNewTab.href : null,
                newTabText: replacedNewTab ? replacedNewTab.textContent : null,
                newTabLinkFocused: replacedNewTab ? replacedNewTab.focused : false,
                frameTitle: frame ? frame.title : null,
                frameStateAfterEvent,
                jumpCount,
                jumpText: jump ? jump.children.map(c => typeof c === 'string' ? c : c.textContent).join('') : null,
                loadingBeforeEvent,
                loadingAfterEvent,
                toggleInitial,
                toggleAfterHide,
                toggleAfterShow,
              };
            }

            (async () => {
              const out = {
                enSuccess: await runScenario({ session: '05', lang: 'en', failFetch: false }),
                koSuccess: await runScenario({ session: '05', lang: 'ko', failFetch: false }),
                koCustomPg: await runScenario({ session: '05', lang: 'ko', failFetch: false, playgroundUrl: 'https://plbook-lean.duckdns.org/', playgroundProject: 'PLBook' }),
                koSlow: await runScenario({ session: '05', lang: 'ko', failFetch: false, playgroundUrl: 'https://plbook-lean.duckdns.org/', playgroundProject: 'PLBook', triggerFrameEvent: 'slow' }),
                koFrameError: await runScenario({ session: '05', lang: 'ko', failFetch: false, playgroundUrl: 'https://plbook-lean.duckdns.org/', playgroundProject: 'PLBook', triggerFrameEvent: 'error' }),
                koNewTabFirst: await runScenario({ session: '05', lang: 'ko', failFetch: false, playgroundUrl: 'https://plbook-lean.duckdns.org/', playgroundProject: 'PLBook', action: 'newtab' }),
                koNewTabThenStart: await runScenario({ session: '05', lang: 'ko', failFetch: false, playgroundUrl: 'https://plbook-lean.duckdns.org/', playgroundProject: 'PLBook', action: 'newtab-then-start' }),
                koNewTabBlocked: await runScenario({ session: '05', lang: 'ko', failFetch: false, playgroundUrl: 'https://plbook-lean.duckdns.org/', playgroundProject: 'PLBook', action: 'newtab', blockPopup: true }),
                koNewTabFail: await runScenario({ session: '05', lang: 'ko', failFetch: true, action: 'newtab' }),
                koNewTabMovedOk: await runScenario({ session: '05', lang: 'ko', failFetch: false, playgroundUrl: 'https://plbook-lean.duckdns.org/', playgroundProject: 'PLBook', action: 'newtab', blockPopup: true, moveFocusWhilePending: true }),
                koNewTabMovedFail: await runScenario({ session: '05', lang: 'ko', failFetch: true, action: 'newtab', moveFocusWhilePending: true }),
                koStartMovedOk: await runScenario({ session: '05', lang: 'ko', failFetch: false, action: 'start', moveFocusWhilePending: true }),
                koStartMovedFail: await runScenario({ session: '05', lang: 'ko', failFetch: true, action: 'start', moveFocusWhilePending: true }),
                koFail: await runScenario({ session: '05', lang: 'ko', failFetch: true }),
                missingRevision: await runScenario({ session: '05', revision: '', lang: 'en', failFetch: false }),
                protoKey: await runScenario({ session: 'constructor', lang: 'en', failFetch: false }),
                unknown: await runScenario({ session: '99', lang: 'en', failFetch: false }),
              };
              console.log(JSON.stringify(out));
            })();
            """
        )
        en = data["enSuccess"]
        self.assertFalse(en["beforeClick"]["buttonHidden"])
        self.assertEqual(en["beforeClick"]["buttonText"], "Start proof practice")
        self.assertFalse(en["beforeClick"]["newTabHidden"])
        self.assertFalse(en["beforeClick"]["hintHidden"])
        self.assertIn("does not copy edits", en["beforeClick"]["hintText"])
        self.assertEqual(
            en["beforeClick"]["instructionTexts"],
            ["Replace ", "sorry", " in ", "stepInContext", " with a proof. Lean checks your edits automatically."],
        )
        self.assertEqual(
            en["fetched"],
            [
                "https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/PLBook/IMP/Language.lean",
                "https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/Labs/Paths.lean",
                "https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/Exercises/Session05.lean",
            ],
        )
        self.assertTrue(en["newTabHref"].startswith("https://live.lean-lang.org/#project=lean-v4.35.0&code="))
        self.assertEqual(en["newTabText"], "Starter code in new tab ↗")
        self.assertEqual(en["frameTitle"], "Interactive Lean proof workbook, Session 05")
        self.assertIn("stepInContext", en["jumpText"])
        self.assertIn("line 8", en["jumpText"])
        self.assertIn("line 9", en["jumpText"])
        self.assertTrue(en["loadingBeforeEvent"])
        self.assertFalse(en["loadingAfterEvent"])
        self.assertEqual(
            en["toggleInitial"],
            {"sameButton": True, "focused": True, "label": "Hide editor", "expanded": "true", "controls": "workbook-editor"},
        )
        self.assertEqual(en["toggleAfterHide"], {"panelHidden": True, "frameHidden": False, "label": "Show editor", "expanded": "false"})
        self.assertEqual(en["toggleAfterShow"], {"panelHidden": False, "frameHidden": False, "label": "Hide editor", "expanded": "true"})

        ko = data["koSuccess"]
        self.assertFalse(ko["beforeClick"]["buttonHidden"])
        self.assertEqual(ko["beforeClick"]["buttonText"], "증명 연습 시작")
        self.assertFalse(ko["beforeClick"]["newTabHidden"])
        self.assertIn("수정 내용은 옮겨지지 않습니다", ko["beforeClick"]["hintText"])
        self.assertEqual(
            ko["beforeClick"]["instructionTexts"],
            ["stepInContext", "의 ", "sorry", "를 증명으로 채워 보세요. 코드를 바꾸면 Lean이 바로 검사합니다."],
        )
        self.assertEqual(ko["newTabText"], "초기 코드 새 탭 ↗")
        self.assertEqual(ko["frameTitle"], "Lean 증명 연습 편집기, 5장")
        self.assertEqual(
            ko["toggleInitial"],
            {"sameButton": True, "focused": True, "label": "편집기 접기", "expanded": "true", "controls": "workbook-editor"},
        )
        self.assertEqual(ko["toggleAfterHide"], {"panelHidden": True, "frameHidden": False, "label": "편집기 다시 열기", "expanded": "false"})
        self.assertEqual(ko["toggleAfterShow"], {"panelHidden": False, "frameHidden": False, "label": "편집기 접기", "expanded": "true"})
        self.assertIn("다운로드 기능", ko["statusText"])

        ko_pg = data["koCustomPg"]
        self.assertTrue(ko_pg["newTabHref"].startswith("https://plbook-lean.duckdns.org/#project=PLBook&code="))
        fallback_links = [c for c in ko_pg["statusChildren"] if isinstance(c, dict) and c.get("className") == "lab-fallback"]
        self.assertEqual(len(fallback_links), 1)
        self.assertTrue(fallback_links[0]["href"].startswith("https://live.lean-lang.org/#project=lean-v4.35.0&code="))

        ko_slow = data["koSlow"]
        self.assertEqual(ko_slow["frameStateAfterEvent"], "slow")
        self.assertIsNone(ko_slow["busyAttr"])
        slow_joined = "".join(c if isinstance(c, str) else c["text"] for c in ko_slow["statusChildren"])
        self.assertIn("오래 걸리고 있습니다", slow_joined)
        self.assertIn("공식 Lean Playground에서 열기 ↗", slow_joined)

        ko_err = data["koFrameError"]
        self.assertFalse(ko_err["loadingAfterEvent"])
        self.assertEqual(ko_err["frameStateAfterEvent"], "error")
        err_fallbacks = [c for c in ko_err["statusChildren"] if isinstance(c, dict) and c.get("className") == "lab-fallback"]
        self.assertEqual(len(err_fallbacks), 1)

        ko_nt = data["koNewTabFirst"]
        self.assertEqual(len(ko_nt["openedTabs"]), 1)
        self.assertIsNone(ko_nt["openedTabs"][0]["opener"])
        self.assertTrue(ko_nt["openedTabs"][0]["location"]["href"].startswith("https://plbook-lean.duckdns.org/#project=PLBook&code="))
        self.assertIsNone(ko_nt["frameTitle"])  # Did not open inline iframe unnecessarily
        self.assertEqual(ko_nt["newTabText"], "초기 코드 새 탭 ↗")
        self.assertTrue(ko_nt["newTabLinkFocused"])  # D2: focus stays on promoted link
        self.assertEqual(ko_nt["jumpCount"], 1)
        nt_joined = "".join(c if isinstance(c, str) else c["text"] for c in ko_nt["statusChildren"])
        self.assertIn("새 탭에서 초기 코드를 열었습니다", nt_joined)

        ko_nt_start = data["koNewTabThenStart"]
        # Reuses cached fetch (3 files, not 6) and replaces standalone jump bar so only 1 remains.
        self.assertEqual(len(ko_nt_start["fetched"]), 3)
        self.assertEqual(ko_nt_start["jumpCount"], 1)

        ko_nt_blk = data["koNewTabBlocked"]
        self.assertEqual(len(ko_nt_blk["openedTabs"]), 0)
        self.assertTrue(ko_nt_blk["newTabHref"].startswith("https://plbook-lean.duckdns.org/#project=PLBook&code="))
        self.assertTrue(ko_nt_blk["newTabLinkFocused"])
        blk_joined = "".join(c if isinstance(c, str) else c["text"] for c in ko_nt_blk["statusChildren"])
        self.assertIn("브라우저가 새 탭을 막았습니다", blk_joined)
        self.assertNotIn("새 탭에서 초기 코드를 열었습니다", blk_joined)

        ko_nt_fail = data["koNewTabFail"]
        self.assertEqual(len(ko_nt_fail["openedTabs"]), 1)
        self.assertTrue(ko_nt_fail["openedTabs"][0]["closed"])
        self.assertFalse(ko_nt_fail["newTabBtnDisabled"])
        self.assertTrue(ko_nt_fail["newTabBtnFocused"])
        self.assertIn("불러올 수 없습니다", ko_nt_fail["statusText"])

        # When the reader moves focus to another control while fetch is pending,
        # neither success nor failure should steal focus back.
        for moved_key in ("koNewTabMovedOk", "koNewTabMovedFail", "koStartMovedOk", "koStartMovedFail"):
            with self.subTest(scenario=moved_key):
                sc = data[moved_key]
                self.assertEqual(sc["activeClass"], "other-control")
                self.assertFalse(sc["newTabLinkFocused"])
                self.assertFalse(sc["newTabBtnFocused"])

        ko_fail = data["koFail"]
        self.assertFalse(ko_fail["buttonDisabled"])
        self.assertIn("불러올 수 없습니다", ko_fail["statusText"])

        for key in ("missingRevision", "protoKey", "unknown"):
            with self.subTest(scenario=key):
                sc = data[key]
                self.assertTrue(sc["beforeClick"]["buttonHidden"])
                self.assertTrue(sc["beforeClick"]["newTabHidden"])
                self.assertEqual(sc["beforeClick"]["instructionTexts"], [])
                self.assertEqual(sc["fetched"], [])

    def test_reader_css_preserves_hidden_for_workbook_buttons(self):
        css = (ROOT / "verso/static/reader.css").read_text(encoding="utf-8")
        self.assertIn(".lean-lab .lab-start[hidden]", css)
        self.assertIn(".lean-lab .lab-new-tab-btn[hidden]", css)


class WorkbookLeanElaborationTests(unittest.TestCase):
    def _check_lean_source(self, lean_cmd, env, source, label):
        result = subprocess.run(
            [*lean_cmd, "--json", "--stdin"],
            cwd=ROOT / "verso",
            env=env,
            input=source,
            text=True,
            capture_output=True,
        )
        rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
        errors = [r for r in rows if r.get("severity") == "error"]
        non_sorry_warnings = [
            r for r in rows if r.get("severity") == "warning" and r.get("kind") != "hasSorry"
        ]
        self.assertEqual(
            result.returncode,
            0,
            f"{label}: Lean exited {result.returncode}: errors={errors} stderr={result.stderr}",
        )
        self.assertEqual(errors, [], f"{label}: unexpected errors: {errors}")
        self.assertEqual(non_sorry_warnings, [], f"{label}: unexpected warnings: {non_sorry_warnings}")

    def test_assembled_offline_stubs_typecheck_with_lean(self):
        lean_cmd, env = find_lean_command()
        if not lean_cmd:
            self.skipTest("Lean toolchain not available in PATH")

        language_lean = (ROOT / "verso/PLBook/IMP/Language.lean").read_text(encoding="utf-8")
        stubs = {
            "PLBook/IMP/Language.lean": language_lean,
            "Labs/Evaluation.lean": "import PLBook.IMP.Language\nnamespace PLBook.IMP\ndef evalStub := 1\nend PLBook.IMP\n",
            "Labs/Paths.lean": "import PLBook.IMP.Language\nnamespace PLBook.IMP\ndef pathsStub := 1\nend PLBook.IMP\n",
            "Labs/Equivalence.lean": "import PLBook.IMP.Language\nnamespace PLBook.IMP\ndef eqStub := 1\nend PLBook.IMP\n",
            "Exercises/Session01.lean": "import Labs.Evaluation\nnamespace Lab01\nopen PLBook.IMP\ntheorem plusFour : evalStub = 1 := by sorry\nend Lab01\n",
            "Exercises/Session02.lean": "import PLBook.IMP.Language\nnamespace Lab02\nopen PLBook.IMP\ntheorem sequenceRun : aeval (fun _ => 0) (.CONST 0) = 0 := by sorry\nend Lab02\n",
            "Exercises/Session03.lean": "import PLBook.IMP.Language\nnamespace Lab03\nopen PLBook.IMP\ntheorem assignmentResult : True := by sorry\nend Lab03\n",
            "Exercises/Session04.lean": "import PLBook.IMP.Language\nnamespace Lab04\nopen PLBook.IMP\ntheorem threeStepPath : True := by sorry\nend Lab04\n",
            "Exercises/Session05.lean": "import Labs.Paths\nnamespace Lab05\nopen PLBook.IMP\ntheorem stepInContext : pathsStub = 1 := by sorry\nend Lab05\n",
            "Exercises/Session06.lean": "import Labs.Equivalence\nnamespace Lab06\nopen PLBook.IMP\ntheorem equivalentProperties : eqStub = 1 := by sorry\nend Lab06\n",
        }
        assembled = run_node_json(
            """
            const wb = require('./verso/static/workbook.js');
            const files = JSON.parse(process.env.WORKBOOK_TEST_PAYLOAD);
            (async () => {
              const out = {};
              for (const session of Object.keys(wb.SESSIONS).sort()) {
                out[session] = await wb.assembleWorkbookSource(session, async (path) => files[path]);
              }
              console.log(JSON.stringify(out));
            })();
            """,
            payload=stubs,
        )
        for session, source in assembled.items():
            with self.subTest(session=session):
                self.assertNotRegex(source, r"(?m)^import\s+")
                self._check_lean_source(lean_cmd, env, source, f"stub-session-{session}")

    def test_real_pl_semantics_labs_sessions_01_to_06_match_starters(self):
        lean_cmd, env = find_lean_command()

        required = os.environ.get("PL_WORKBOOK_REQUIRE_PINNED_LABS") == "1"
        lab_repo = find_local_labs_repo(study.LAB_REVISION, explicit_only=required)
        if required:
            self.assertIsNotNone(
                lab_repo, f"PL_SEMANTICS_LABS_DIR must contain commit {study.LAB_REVISION}"
            )
        if lab_repo is None and os.environ.get("PL_WORKBOOK_FETCH") != "1":
            self.skipTest(
                f"Local pl-semantics-labs checkout with {study.LAB_REVISION[:8]} not found "
                "(set PL_SEMANTICS_LABS_DIR or PL_WORKBOOK_FETCH=1)"
            )

        required_paths = sorted({p for spec in EXPECTED_SESSIONS.values() for p in spec["files"]})
        files = {}
        if lab_repo is not None:
            for rel in required_paths:
                files[rel] = subprocess.check_output(
                    ["git", "-C", str(lab_repo), "show", f"{study.LAB_REVISION}:{rel}"],
                    text=True,
                )
        else:
            from urllib.request import urlopen

            base = f"https://raw.githubusercontent.com/Maokami/pl-semantics-labs/{study.LAB_REVISION}/"
            for rel in required_paths:
                with urlopen(base + rel, timeout=15) as resp:
                    files[rel] = resp.read().decode("utf-8")

        assembled = run_node_json(
            """
            const wb = require('./verso/static/workbook.js');
            const files = JSON.parse(process.env.WORKBOOK_TEST_PAYLOAD);
            (async () => {
              const out = {};
              for (const session of Object.keys(wb.SESSIONS).sort()) {
                out[session] = await wb.assembleWorkbookSource(session, async (path) => files[path]);
              }
              console.log(JSON.stringify(out));
            })();
            """,
            payload=files,
        )
        self.assertEqual(sorted(assembled), sorted(EXPECTED_SESSIONS))
        for session, expected in EXPECTED_SESSIONS.items():
            source = assembled[session]
            with self.subTest(session=session):
                self.assertTrue(
                    source.startswith(
                        f"-- Workbook {session}: find theorem {expected['firstTheorem']} below.\n"
                    )
                )
                self.assertRegex(source, rf"(?m)^theorem {re.escape(expected['firstTheorem'])}\b")
                self.assertNotRegex(source, r"(?m)^import\s+")
                committed = (ROOT / "verso/workbooks" / f"session-{session}.lean").read_text(encoding="utf-8")
                self.assertEqual(committed, source, f"verso/workbooks/session-{session}.lean drifted from pl-semantics-labs")
                if lean_cmd:
                    self._check_lean_source(lean_cmd, env, source, f"real-session-{session}")

    def test_committed_workbook_starters_typecheck_with_lean(self):
        lean_cmd, env = find_lean_command()
        if not lean_cmd:
            self.skipTest("Lean toolchain not available in PATH")
        for session, expected in EXPECTED_SESSIONS.items():
            starter = ROOT / "verso/workbooks" / f"session-{session}.lean"
            with self.subTest(session=session):
                self.assertTrue(starter.is_file(), starter)
                source = starter.read_text(encoding="utf-8")
                self.assertTrue(
                    source.startswith(
                        f"-- Workbook {session}: find theorem {expected['firstTheorem']} below.\n"
                    )
                )
                self.assertRegex(source, rf"(?m)^theorem {re.escape(expected['firstTheorem'])}\b")
                self.assertNotRegex(source, r"(?m)^import\s+")
                self._check_lean_source(lean_cmd, env, source, f"committed-session-{session}")


class WorkbookDocsTests(unittest.TestCase):
    def test_reader_guide_and_readme_reflect_workbook_support(self):
        guide = (ROOT / "docs/reader-guide.ko.md").read_text(encoding="utf-8")
        self.assertIn("1–12장, 16–20장, 22장, 24장, 29장, 31–32장에서는 **연습문제 → 여기서 실습 시작**", guide)

        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("Chapters 1–12, 16–20, 22, 24, and 29 also include a **Lean workbook**.", readme)
        self.assertNotIn("Sessions 1–3 also include a **Lean workbook**.", readme)


class ChapterBottomTests(unittest.TestCase):
    def test_appendix_preview_uses_only_confirmed_metadata(self):
        cases = [
            ('solutions', False, '<p><strong>Exercise 21.2:</strong> <code>answer</code></p>'
             '<p><strong>21.2.</strong> continued</p>', '1 solution'),
            ('solutions', True, '<p><strong>더 읽을거리.</strong> 참고</p>', '더 읽을거리'),
            ('seminar', True, '<li><p><strong>세미나 전 준비:</strong> 예제</p></li>'
             '<li><p><strong>토론 질문:</strong> 질문</p></li>', '세미나 전 준비 · 토론 질문'),
            ('seminar', False, '<p><strong>Proof · 20 minutes.</strong> Text</p>'
             '<p>Read for 10 minutes before the meeting.</p>', '20 min · Proof'),
            ('seminar', False, '<p><span id="old" data-current-passage="new"></span>'
             '<span id="older" data-current-passage="new"></span>'
             '<strong>Definitions · 10 minutes.</strong></p>'
             '<p><strong>Joint proof · 30 minutes.</strong></p>'
             '<p><span id="earlier" data-current-passage="current"></span>'
             '<strong>Proof review · 20 minutes.</strong></p>', '60 min · Joint proof'),
            ('seminar', True, '<p><span id="old" data-current-passage="new"></span>'
             '<strong>정의 · 10분.</strong></p>'
             '<p><strong>공동 증명 · 30분.</strong></p>'
             '<p><span id="earlier" data-current-passage="current"></span>'
             '<strong>증명 검토 · 20분.</strong></p>', '60분 · 공동 증명'),
            ('sources', True, '<p><a href="lean/Arithmetic.html">Lean</a>. 종이 증명만.</p>', '종이 증명'),
            ('sources', False, '<p><a href="lean/Arithmetic.html#eval">Lean</a></p>'
             '<p><a href="lean/Arithmetic.html#example">Lean</a></p>', 'Lean · Arithmetic'),
            ('solutions', False, '<p>Unnumbered material.</p>', ''),
        ]
        for kind, ko, body, expected in cases:
            with self.subTest(kind=kind, ko=ko, expected=expected):
                self.assertEqual(study.appendix_preview(kind, body, ko),
                                 f'<span class="appendix-preview">{expected}</span>' if expected else '')

    def test_chapter_pager_keeps_a_lone_next_link_and_its_title(self):
        original = ('<nav class="prev-next-buttons"><a class="local-button" rel="next" href="next/index.html">'
                    '<span class="where">Part 2 &amp; beyond</span><span class="arrow">→</span></a></nav>')
        for ko, name, direction in ((False, 'Reading navigation', 'Next →'), (True, '읽기 이동', '다음 읽기 →')):
            with self.subTest(ko=ko):
                self.assertEqual(study.chapter_pager(original, ko),
                                 f'<nav class="prev-next-buttons chapter-pager" aria-label="{name}">'
                                 '<a class="local-button" rel="next" href="next/index.html">'
                                 f'<span class="pager-direction">{direction}</span>'
                                 '<span class="where">Part 2 &amp; beyond</span></a></nav>')


if __name__ == "__main__":
    unittest.main()
