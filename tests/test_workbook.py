import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import unittest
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


def find_local_labs_repo(revision):
    candidates = []
    if os.environ.get("PL_SEMANTICS_LABS_DIR"):
        candidates.append(Path(os.environ["PL_SEMANTICS_LABS_DIR"]))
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
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if check.returncode == 0:
            return candidate
    return None


def sample_chapter_page(ko):
    labels = (
        ("연습문제", "해답과 더 읽을거리", "세미나 읽기", "출처와 형식화")
        if ko
        else ("Exercises", "Solutions and Further Reading", "Reading for the Seminar", "Sources and Formalization")
    )
    sections = []
    for idx, label in enumerate(labels, 1):
        sections.append(
            f'<section><h2 id="s{idx}">{label}<span class="permalink-widget">#</span></h2>'
            f"<p>Body {idx}</p></section>"
        )
    return "<main>" + "".join(sections) + "</main>"


class StudyWorkbookTests(unittest.TestCase):
    def test_pinned_lab_revision_and_range(self):
        self.assertEqual(study.LAB_REVISION, EXPECTED_LAB_REVISION)
        self.assertEqual(study.LAB_MAX_SESSION, 6)
        for u in range(1, 7):
            self.assertTrue(study.has_lab_workbook(u), u)
        for u in (-1, 0, 7, 13, 36, "A1", "A7"):
            self.assertFalse(study.has_lab_workbook(u), u)

    def test_practice_and_chapter_tools_across_all_units(self):
        rev = "a" * 40
        for u in editions.ALL_UNITS:
            expected_lab = (not editions.is_appendix(u)) and 1 <= u <= 6
            for ko in (False, True):
                with self.subTest(unit=u, ko=ko):
                    widget = study.practice(u, ko)
                    tools = study.chapter_tools(u, f"Title {u}", rev, "", ko, f"Title {u}", None)
                    if expected_lab:
                        session = f"{u:02}"
                        self.assertIn(f'class="lean-lab" data-session="{session}"', widget)
                        self.assertIn(f'data-revision="{EXPECTED_LAB_REVISION}"', widget)
                        self.assertIn(
                            f"{study.LAB_REPO}/blob/{EXPECTED_LAB_REVISION}/Exercises/Session{session}.lean",
                            widget,
                        )
                        self.assertNotIn("https://codespaces.new/Maokami/pl-semantics-labs?quickstart=1", widget)
                        self.assertIn("Lean 실습" if ko else "Lean workbook", widget)
                        self.assertIn("편집기 열기" if ko else "Open editor", widget)
                        self.assertIn('<script defer src="static/workbook.js"></script>', tools)
                    else:
                        self.assertEqual(widget, "")
                        self.assertNotIn("static/workbook.js", tools)

    def test_practice_rejects_nonpositive_chapter_numbers(self):
        for bad in (-5, 0):
            for ko in (False, True):
                self.assertEqual(study.practice(bad, ko), "")
                tools = study.chapter_tools(bad, "Bad", "a" * 40, "", ko, "Bad", None)
                self.assertNotIn("static/workbook.js", tools)

    def test_reading_materials_places_lab_in_exercises_for_sessions_1_to_6_only(self):
        for u in (1, 4, 6):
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
        for u in (7, "A1"):
            for ko in (False, True):
                rendered = study.reading_materials(sample_chapter_page(ko), u, ko)
                self.assertNotIn('class="lean-lab"', rendered)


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

    def test_workbook_js_dom_interaction_and_error_recovery(self):
        data = run_node_json(
            """
            const wb = require('./verso/static/workbook.js');

            function makeEl(tag) {
              const el = {
                tagName: tag.toUpperCase(),
                hidden: false,
                disabled: false,
                textContent: '',
                className: '',
                dataset: {},
                attrs: {},
                children: [],
                listeners: {},
                afterNode: null,
                replacedBy: null,
                setAttribute(k, v) { this.attrs[k] = v; },
                replaceChildren(...nodes) { this.children = nodes; },
                append(...nodes) { this.children.push(...nodes); },
                after(node) { this.afterNode = node; },
                replaceWith(node) { this.replacedBy = node; },
                addEventListener(ev, fn) { this.listeners[ev] = fn; },
              };
              return el;
            }

            async function runScenario({ session, revision = 'rev123', lang, failFetch, playgroundUrl, playgroundProject }) {
              const button = makeEl('button');
              button.hidden = true;
              const status = makeEl('p');
              const instruction = makeEl('p');
              const lab = makeEl('div');
              lab.dataset = { session };
              if (revision !== undefined) lab.dataset.revision = revision;
              if (playgroundUrl !== undefined) lab.dataset.playgroundUrl = playgroundUrl;
              if (playgroundProject !== undefined) lab.dataset.playgroundProject = playgroundProject;
              lab.querySelector = (sel) => ({
                '.lab-start': button,
                '.lab-status': status,
                '.lab-instruction': instruction,
              })[sel] || null;
              const doc = {
                documentElement: { lang },
                querySelector: (sel) => sel === '.lean-lab' ? lab : null,
                createElement: (tag) => makeEl(tag),
              };
              const fetched = [];
              const fakeFiles = {
                'PLBook/IMP/Language.lean': 'namespace PLBook.IMP\\nend PLBook.IMP\\n',
                'Labs/Paths.lean': 'import PLBook.IMP.Language\\nnamespace PLBook.IMP\\nend PLBook.IMP\\n',
                'Exercises/Session05.lean': 'import Labs.Paths\\ntheorem stepInContext : True := trivial\\n',
              };
              const fakeFetch = async (url) => {
                fetched.push(url);
                if (failFetch) return { ok: false, text: async () => '' };
                const prefix = 'https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/';
                const rel = url.startsWith(prefix) ? url.slice(prefix.length) : '';
                if (!(rel in fakeFiles)) return { ok: false, text: async () => '' };
                return { ok: true, text: async () => fakeFiles[rel] };
              };
              wb.initWorkbook(doc, fakeFetch);
              const beforeClick = {
                buttonHidden: button.hidden,
                instructionTexts: instruction.children.map(c => typeof c === 'string' ? c : c.textContent),
              };
              if (button.listeners.click) {
                await button.listeners.click();
              }
              const toggle = button.replacedBy;
              const toggleInitial = toggle ? {
                label: toggle.textContent,
                expanded: toggle.attrs['aria-expanded'],
              } : null;
              let toggleAfterHide = null;
              let toggleAfterShow = null;
              if (toggle && toggle.onclick) {
                toggle.onclick();
                toggleAfterHide = {
                  frameHidden: lab.children[0].hidden,
                  label: toggle.textContent,
                  expanded: toggle.attrs['aria-expanded'],
                };
                toggle.onclick();
                toggleAfterShow = {
                  frameHidden: lab.children[0].hidden,
                  label: toggle.textContent,
                  expanded: toggle.attrs['aria-expanded'],
                };
              }
              return {
                beforeClick,
                fetched,
                buttonDisabled: button.disabled,
                statusText: status.textContent,
                statusChildren: status.children.map(c => typeof c === 'string' ? c : { text: c.textContent, href: c.href, className: c.className }),
                fullScreenHref: button.afterNode ? button.afterNode.href : null,
                fullScreenText: button.afterNode ? button.afterNode.textContent : null,
                frameTitle: lab.children[0] ? lab.children[0].title : null,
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
        self.assertEqual(
            en["beforeClick"]["instructionTexts"],
            ["Fill in the proof of ", "stepInContext", " (theorem Playground buttons open completed proofs)."],
        )
        self.assertEqual(
            en["fetched"],
            [
                "https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/PLBook/IMP/Language.lean",
                "https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/Labs/Paths.lean",
                "https://raw.githubusercontent.com/Maokami/pl-semantics-labs/rev123/Exercises/Session05.lean",
            ],
        )
        self.assertTrue(en["fullScreenHref"].startswith("https://live.lean-lang.org/#project=lean-v4.35.0&code="))
        self.assertEqual(en["fullScreenText"], "New tab ↗")
        self.assertEqual(en["frameTitle"], "Interactive Lean workbook, Session 05")
        self.assertEqual(en["toggleInitial"], {"label": "Hide editor", "expanded": "true"})
        self.assertEqual(en["toggleAfterHide"], {"frameHidden": True, "label": "Open editor", "expanded": "false"})
        self.assertEqual(en["toggleAfterShow"], {"frameHidden": False, "label": "Hide editor", "expanded": "true"})

        ko = data["koSuccess"]
        self.assertFalse(ko["beforeClick"]["buttonHidden"])
        self.assertEqual(
            ko["beforeClick"]["instructionTexts"],
            ["", "stepInContext", "의 빈칸 증명을 직접 완성해 보세요 (본문 정리의 Playground는 완성된 증명을 바로 실행합니다)."],
        )
        self.assertEqual(ko["fullScreenText"], "새 탭 ↗")
        self.assertEqual(ko["toggleInitial"], {"label": "편집기 접기", "expanded": "true"})
        self.assertEqual(ko["toggleAfterHide"], {"frameHidden": True, "label": "편집기 열기", "expanded": "false"})
        self.assertEqual(ko["toggleAfterShow"], {"frameHidden": False, "label": "편집기 접기", "expanded": "true"})
        self.assertIn("다운로드 기능", ko["statusText"])

        ko_pg = data["koCustomPg"]
        self.assertTrue(ko_pg["fullScreenHref"].startswith("https://plbook-lean.duckdns.org/#project=PLBook&code="))
        fallback_links = [c for c in ko_pg["statusChildren"] if isinstance(c, dict) and c.get("className") == "lab-fallback"]
        self.assertEqual(len(fallback_links), 1)
        self.assertTrue(fallback_links[0]["href"].startswith("https://live.lean-lang.org/#project=lean-v4.35.0&code="))

        ko_fail = data["koFail"]
        self.assertFalse(ko_fail["buttonDisabled"])
        self.assertIn("불러올 수 없습니다", ko_fail["statusText"])

        for key in ("missingRevision", "protoKey", "unknown"):
            with self.subTest(scenario=key):
                sc = data[key]
                self.assertTrue(sc["beforeClick"]["buttonHidden"])
                self.assertEqual(sc["beforeClick"]["instructionTexts"], [])
                self.assertEqual(sc["fetched"], [])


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

    def test_real_pl_semantics_labs_sessions_01_to_06_typecheck_with_lean(self):
        lean_cmd, env = find_lean_command()
        if not lean_cmd:
            self.skipTest("Lean toolchain not available in PATH")

        lab_repo = find_local_labs_repo(study.LAB_REVISION)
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
                self._check_lean_source(lean_cmd, env, source, f"real-session-{session}")


class WorkbookDocsTests(unittest.TestCase):
    def test_reader_guide_and_readme_reflect_sessions_1_to_6(self):
        guide = (ROOT / "docs/reader-guide.ko.md").read_text(encoding="utf-8")
        self.assertIn("1–6회에는 **Exercises → Open Lean editor**가 있습니다.", guide)
        self.assertNotIn("1–3회에는 **Exercises → Open Lean editor**", guide)

        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("Sessions 1–6 also include a **Lean workbook**.", readme)
        self.assertNotIn("Sessions 1–3 also include a **Lean workbook**.", readme)


if __name__ == "__main__":
    unittest.main()
