import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))
import lean_playground


SAMPLE_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>PLBook.IMP.Arithmetic · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>PLBook.IMP.Arithmetic</h1><pre><code>import PLBook.IMP.Language
<span id="correspondence">theorem correspondence : True := trivial</span>
</code></pre></main></body></html>
"""

SAMPLE_INLINE_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Session 31 · CounterClients · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>Session 31 · CounterClients</h1><pre><code>namespace CounterClients
<span id="simulation">theorem simulation : True := trivial</span>
end CounterClients
</code></pre></main></body></html>
"""

SAMPLE_ALGEBRA_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>PLBook.Category.Algebra · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>PLBook.Category.Algebra</h1><pre><code>namespace PLBook.Category
<span id="lambek">theorem lambek : True := trivial</span>
end PLBook.Category
</code></pre></main></body></html>
"""

SAMPLE_UNIFY_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>PLBook.Lambda.Unify · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>PLBook.Lambda.Unify</h1><pre><code>namespace PLBook.Lambda.Unify
<span id="unify_sound">theorem unify_sound : True := trivial</span>
end PLBook.Lambda.Unify
</code></pre></main></body></html>
"""

SAMPLE_SUBTYPING_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>PLBook.Lambda.Subtyping · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>PLBook.Lambda.Subtyping</h1><pre><code>namespace PLBook.Lambda.Subtyping
<span id="SubA.trans">theorem SubA.trans : True := trivial</span>
end PLBook.Lambda.Subtyping
</code></pre></main></body></html>
"""

SAMPLE_SAFETY_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>PLBook.Lambda.Safety · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>PLBook.Lambda.Safety</h1><pre><code>namespace PLBook.Lambda.Safety
<span id="safety">theorem safety : True := trivial</span>
end PLBook.Lambda.Safety
</code></pre></main></body></html>
"""

SAMPLE_STLC_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>PLBook.Lambda.STLC · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>PLBook.Lambda.STLC</h1><pre><code>namespace PLBook.Lambda.STLC
<span id="safety">theorem safety : True := trivial</span>
end PLBook.Lambda.STLC
</code></pre></main></body></html>
"""

SAMPLE_CEK_LEAN_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>PLBook.Lambda.CEK · Lean sources</title>
<link rel="stylesheet" href="source.css"></head>
<body><nav><a href="../index.html">Programming Languages</a> · <a href="index.html">Lean sources</a></nav>
<main><h1>PLBook.Lambda.CEK</h1><pre><code>namespace PLBook.CEK
<span id="step_det">theorem step_det : True := trivial</span>
end PLBook.CEK
</code></pre></main></body></html>
"""

SAMPLE_LEAN_INDEX_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Lean 4 sources · Programming Languages</title>
<link rel="stylesheet" href="source.css"></head>
<body><header class="lean-header"><div class="lean-header-inner">
<nav class="lean-nav"><a class="lean-brand" href="../index.html">Programming Languages</a></nav>
<div class="lean-editions"><a href="../index.html">English</a><a href="../ko/index.html">한국어판</a></div>
</div></header>
<main><h1>Lean 4 sources</h1><section class="lean-group" id="group-part-1"><h2>Part 1 · IMP</h2>
<ul class="lean-module-list">
<li class="lean-module-row" data-lean-module="Arithmetic"><a class="lean-module-link" href="Arithmetic.html">PLBook.IMP.Arithmetic</a></li>
<li class="lean-module-row" data-lean-module="CounterClients"><a class="lean-module-link" href="CounterClients.html">Session 31 · CounterClients</a></li>
</ul></section></main></body></html>
"""

SAMPLE_HOME_HTML = """<!doctype html>
<html lang="{lang}"><head><base href="{base}"><title>Book</title></head>
<body><nav id="toc"><div class="course-toc">sidebar</div></nav>
<main><div class="titlepage"><h1>Book</h1><p>Preface</p></div>
<div class="course-toc"><section><h3>Part 1</h3></section></div></main></body></html>
"""

SAMPLE_CHAPTER_HTML = """<!doctype html>
<html lang="{lang}"><head><base href="{base}"><title>Ch 1</title></head>
<body><main><section>
<h1 id="ch01">Arithmetic</h1>
<details class="reading-detail"><summary>Optional proof</summary><p>Math only.</p></details>
<details class="reading-detail"><summary>Hint and check</summary>
<p>Compare with <a href="lean/CEK.html#admin_measure_decreases">admin_measure_decreases</a>.</p>
</details>
<details class="reading-detail" data-detail-kind="lean"><summary>{lean_summary}</summary>
<p id="ch01-s5-p-12" data-passage>Proof summary. <a href="lean/Arithmetic.html#correspondence">{proof_link}</a></p>
</details>
<details class="reading-detail" data-detail-kind="lean"><summary>{multi_summary}</summary>
<p>Two theorems: <a href="lean/Arithmetic.html#correspondence">correspondence</a> · <a href="lean/Arithmetic.html#uniqueValue">uniqueValue</a></p>
</details>
<section><details class="chapter-appendix" data-kind="exercises" open><summary><h2>Exercises</h2></summary>
<div class="lean-lab" data-session="01" data-revision="abc"><button class="lab-start" type="button" hidden>Open</button></div>
</details></section>
<section><details class="chapter-appendix" data-kind="sources"><summary><h2>Sources</h2></summary>
<p>Checked in <a href="lean/Arithmetic.html#correspondence">Arithmetic.lean</a>.</p>
</details></section>
</section></main></body></html>
"""


def build_fixture_site(root):
    lean_dir = root / "lean"
    lean_dir.mkdir(parents=True)
    (lean_dir / "Arithmetic.html").write_text(SAMPLE_LEAN_HTML, encoding="utf-8")
    (lean_dir / "CEK.html").write_text(SAMPLE_CEK_LEAN_HTML, encoding="utf-8")
    (lean_dir / "STLC.html").write_text(SAMPLE_STLC_LEAN_HTML, encoding="utf-8")
    (lean_dir / "Unify.html").write_text(SAMPLE_UNIFY_LEAN_HTML, encoding="utf-8")
    (lean_dir / "Subtyping.html").write_text(SAMPLE_SUBTYPING_LEAN_HTML, encoding="utf-8")
    (lean_dir / "Safety.html").write_text(SAMPLE_SAFETY_LEAN_HTML, encoding="utf-8")
    (lean_dir / "Algebra.html").write_text(SAMPLE_ALGEBRA_LEAN_HTML, encoding="utf-8")
    (lean_dir / "CounterClients.html").write_text(SAMPLE_INLINE_LEAN_HTML, encoding="utf-8")
    (lean_dir / "index.html").write_text(SAMPLE_LEAN_INDEX_HTML, encoding="utf-8")

    (root / "index.html").write_text(SAMPLE_HOME_HTML.format(lang="en", base="./"), encoding="utf-8")
    (root / "ko").mkdir()
    (root / "ko/index.html").write_text(SAMPLE_HOME_HTML.format(lang="ko", base="../"), encoding="utf-8")

    (root / "chapter-01").mkdir()
    (root / "chapter-01/index.html").write_text(
        SAMPLE_CHAPTER_HTML.format(
            lang="en",
            base="./../",
            lean_summary="Lean 4 formalization · correspondence",
            multi_summary="Lean 4 formalization · pair",
            proof_link="View full proof in Arithmetic.lean",
        ),
        encoding="utf-8",
    )
    (root / "ko/chapter-01").mkdir(parents=True)
    (root / "ko/chapter-01/index.html").write_text(
        SAMPLE_CHAPTER_HTML.format(
            lang="ko",
            base="../../",
            lean_summary="Lean 4 형식화 · correspondence",
            multi_summary="Lean 4 형식화 · 쌍",
            proof_link="Arithmetic.lean에서 전체 증명 보기",
        ),
        encoding="utf-8",
    )


class PlaygroundConfigTests(unittest.TestCase):
    def test_default_static_config_is_valid_and_disabled(self):
        with patch.dict(os.environ, {}, clear=False):
            os.environ.pop("LEAN_PLAYGROUND_URL", None)
            os.environ.pop("LEAN_PLAYGROUND_PROJECT", None)
            os.environ.pop("LEAN_PLAYGROUND_CONFIG", None)
            url, project = lean_playground.playground_config()
        self.assertIsNone(url)
        self.assertEqual(project, "PLBook")

    def test_env_var_overrides_static_config_and_strips_slash(self):
        with TemporaryDirectory() as d:
            cfg = Path(d) / "cfg.json"
            cfg.write_text(json.dumps({"playground_url": "https://from-file.example", "project": "PLBook"}))
            with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": "https://lean.example.com/"}, clear=False):
                url, project = lean_playground.playground_config(cfg)
        self.assertEqual(url, "https://lean.example.com")
        self.assertEqual(project, "PLBook")

    def test_static_config_used_when_env_empty(self):
        with TemporaryDirectory() as d:
            cfg = Path(d) / "cfg.json"
            cfg.write_text(json.dumps({"playground_url": "https://from-file.example/", "project": "PLBook"}))
            with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": ""}, clear=False):
                url, project = lean_playground.playground_config(cfg)
        self.assertEqual(url, "https://from-file.example")
        self.assertEqual(project, "PLBook")

    def test_invalid_playground_urls_rejected(self):
        for bad in (
            "http://lean.example.com",
            "javascript:alert(1)",
            "https://lean.example.com/?x=1",
            "https://lean.example.com/#project=PLBook",
            "https://lean.example.com /bad",
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    lean_playground.validate_playground_url(bad)

    def test_localhost_http_allowed_for_local_dev(self):
        self.assertEqual(
            lean_playground.validate_playground_url("http://127.0.0.1:8080/"),
            "http://127.0.0.1:8080",
        )


class PlaygroundEnhancementTests(unittest.TestCase):
    def test_fallback_without_playground_url_has_codespaces_and_no_broken_links(self):
        with TemporaryDirectory() as d:
            site = Path(d)
            build_fixture_site(site)
            with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": ""}, clear=False):
                lean_playground.enhance_lean_playground(site)

            arith = (site / "lean/Arithmetic.html").read_text(encoding="utf-8")
            self.assertIn('class="lean-toolbar"', arith)
            self.assertIn(lean_playground.CODESPACES_URL, arith)
            self.assertIn("/blob/main/verso/PLBook/IMP/Arithmetic.lean", arith)
            self.assertIn("../static/lean-playground.css", arith)
            self.assertIn("../static/lean-playground.js", arith)
            self.assertIn('class="lean-target-badge"', arith)
            self.assertNotIn("lean-playground-btn", arith)
            self.assertNotIn("#project=PLBook", arith)

            lean_idx = (site / "lean/index.html").read_text(encoding="utf-8")
            self.assertIn(lean_playground.CODESPACES_URL, lean_idx)
            self.assertIn("/tree/main/verso/PLBook", lean_idx)
            self.assertNotIn("lean-playground-btn", lean_idx)
            self.assertNotIn("lean-row-playground", lean_idx)

            en_ch = (site / "chapter-01/index.html").read_text(encoding="utf-8")
            ko_ch = (site / "ko/chapter-01/index.html").read_text(encoding="utf-8")
            self.assertNotIn("lean-card-actions", en_ch)
            self.assertNotIn("lean-card-actions", ko_ch)
            self.assertNotIn("Open Lean file", en_ch)
            self.assertNotIn("Lean 파일 열기", ko_ch)
            self.assertNotIn("Open Lean workspace", en_ch)
            self.assertNotIn("Lean 작업 공간 열기", ko_ch)
            self.assertNotIn("Open Arithmetic.lean", en_ch)
            self.assertNotIn("Arithmetic.lean 파일 열기", ko_ch)
            self.assertNotIn("data-playground-url", en_ch)
            self.assertNotIn("data-playground-url", ko_ch)
            self.assertIn('class="lean-env-links"', en_ch)
            self.assertIn("Open in GitHub Codespaces", en_ch)
            self.assertIn("GitHub Codespaces에서 열기", ko_ch)
            # Existing chapter 1-6 lean-lab workbook must remain intact.
            self.assertIn('class="lean-lab" data-session="01"', en_ch)

            en_home = (site / "index.html").read_text(encoding="utf-8")
            ko_home = (site / "ko/index.html").read_text(encoding="utf-8")
            self.assertIn('class="lean-env-banner"', en_home)
            self.assertIn('class="lean-env-banner"', ko_home)
            self.assertIn(lean_playground.CODESPACES_URL, en_home)
            self.assertIn(lean_playground.CODESPACES_URL, ko_home)
            self.assertNotIn("lean-playground-btn", en_home)
            self.assertNotIn("lean-playground-btn", ko_home)
            # Banner must appear inside <main>, not inside sidebar #toc.
            self.assertGreater(en_home.index('class="lean-env-banner"'), en_home.index("<main>"))

    def test_enabled_playground_url_adds_expected_links_everywhere(self):
        with TemporaryDirectory() as d:
            site = Path(d)
            build_fixture_site(site)
            with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": "https://lean.example.com/"}, clear=False):
                lean_playground.enhance_lean_playground(site)
                # Running twice must be idempotent.
                lean_playground.enhance_lean_playground(site)

            expected_arith_url = (
                "https://lean.example.com/#project=PLBook&amp;url="
                "https%3A%2F%2Fraw.githubusercontent.com%2FMaokami%2Fprogramming-languages"
                "%2Fmain%2Fverso%2FPLBook%2FIMP%2FArithmetic.lean"
            )
            arith = (site / "lean/Arithmetic.html").read_text(encoding="utf-8")
            self.assertEqual(arith.count('class="lean-toolbar"'), 1)
            self.assertIn(expected_arith_url, arith)
            self.assertIn("Open Lean file ↗", arith)

            # Inline Session 31 module falls back to #project=PLBook&code=... and links Ch31.lean
            inline_page = (site / "lean/CounterClients.html").read_text(encoding="utf-8")
            self.assertIn("https://lean.example.com/#project=PLBook&amp;code=", inline_page)
            self.assertIn("/blob/main/verso/PLBook/Ch31.lean", inline_page)
            self.assertIn("CounterClients", inline_page)

            # Category Algebra module links verso/PLBook/Category/Algebra.lean on GitHub and Playground
            algebra_page = (site / "lean/Algebra.html").read_text(encoding="utf-8")
            self.assertIn("/blob/main/verso/PLBook/Category/Algebra.lean", algebra_page)
            self.assertIn("%2Fverso%2FPLBook%2FCategory%2FAlgebra.lean", algebra_page)

            # Lambda CEK, STLC, Unify, Subtyping, and Safety modules link verso/PLBook/Lambda/*.lean on GitHub and Playground
            cek_page = (site / "lean/CEK.html").read_text(encoding="utf-8")
            self.assertIn("/blob/main/verso/PLBook/Lambda/CEK.lean", cek_page)
            self.assertIn("%2Fverso%2FPLBook%2FLambda%2FCEK.lean", cek_page)
            stlc_page = (site / "lean/STLC.html").read_text(encoding="utf-8")
            self.assertIn("/blob/main/verso/PLBook/Lambda/STLC.lean", stlc_page)
            self.assertIn("%2Fverso%2FPLBook%2FLambda%2FSTLC.lean", stlc_page)
            unify_page = (site / "lean/Unify.html").read_text(encoding="utf-8")
            self.assertIn("/blob/main/verso/PLBook/Lambda/Unify.lean", unify_page)
            self.assertIn("%2Fverso%2FPLBook%2FLambda%2FUnify.lean", unify_page)
            subtyping_page = (site / "lean/Subtyping.html").read_text(encoding="utf-8")
            self.assertIn("/blob/main/verso/PLBook/Lambda/Subtyping.lean", subtyping_page)
            self.assertIn("%2Fverso%2FPLBook%2FLambda%2FSubtyping.lean", subtyping_page)
            safety_page = (site / "lean/Safety.html").read_text(encoding="utf-8")
            self.assertIn("/blob/main/verso/PLBook/Lambda/Safety.lean", safety_page)
            self.assertIn("%2Fverso%2FPLBook%2FLambda%2FSafety.lean", safety_page)

            en_ch = (site / "chapter-01/index.html").read_text(encoding="utf-8")
            ko_ch = (site / "ko/chapter-01/index.html").read_text(encoding="utf-8")
            # Only data-detail-kind="lean" disclosures get .lean-card-actions (not math notes or exercise hints).
            self.assertEqual(en_ch.count('class="lean-card-actions"'), 2)
            self.assertEqual(ko_ch.count('class="lean-card-actions"'), 2)
            # Exercise hint linking CEK.html must NOT receive a Playground card footer.
            hint_block = en_ch.split("<summary>Hint and check</summary>", 1)[1].split("</details>", 1)[0]
            self.assertNotIn("lean-card-actions", hint_block)
            # Single-declaration card promotes its inline link into a 2-button footer (1 View full proof + 1 Open Lean file).
            self.assertEqual(en_ch.count("View full proof"), 1)
            self.assertIn(expected_arith_url, en_ch)
            self.assertEqual(en_ch.count("Open Lean file ↗"), 2)  # 2 cards
            # SAMPLE_CHAPTER_HTML references both CEK (in hint) and Arithmetic, so footer opens the workspace.
            self.assertEqual(en_ch.count("Open Lean workspace ↗"), 1)
            self.assertNotIn("Run in Playground ↗", en_ch)
            self.assertNotIn("View full proof in Arithmetic.lean", en_ch)
            # Multi-declaration card keeps both inline links and omits a biased/duplicate View full proof button.
            self.assertIn('href="lean/Arithmetic.html#uniqueValue">uniqueValue</a>', en_ch)
            self.assertEqual(ko_ch.count("전체 증명 보기"), 1)
            self.assertIn(expected_arith_url, ko_ch)
            self.assertEqual(ko_ch.count("Lean 파일 열기 ↗"), 2)  # 2 cards
            self.assertEqual(ko_ch.count("Lean 작업 공간 열기 ↗"), 1)
            self.assertNotIn("Playground에서 실행 ↗", ko_ch)
            self.assertNotIn("Arithmetic.lean에서 전체 증명 보기", ko_ch)
            # Workbook widget gets OCI Playground URL & project attributes.
            self.assertIn('data-playground-url="https://lean.example.com"', en_ch)
            self.assertIn('data-playground-project="PLBook"', en_ch)
            self.assertIn('data-playground-url="https://lean.example.com"', ko_ch)
            self.assertIn('data-playground-project="PLBook"', ko_ch)

            # lean/index.html gets workspace toolbar link and row-level file chips.
            lean_idx = (site / "lean/index.html").read_text(encoding="utf-8")
            self.assertIn("Open Lean workspace ↗", lean_idx)
            self.assertEqual(lean_idx.count('class="lean-row-playground"'), 2)
            self.assertIn("Open file ↗", lean_idx)
            self.assertIn(expected_arith_url, lean_idx)
            self.assertIn("https://lean.example.com/#project=PLBook&amp;code=", lean_idx)

            en_home = (site / "index.html").read_text(encoding="utf-8")
            ko_home = (site / "ko/index.html").read_text(encoding="utf-8")
            self.assertEqual(en_home.count('class="lean-env-banner"'), 1)
            self.assertIn("https://lean.example.com/#project=PLBook", en_home)
            self.assertIn("Open Lean workspace ↗", en_home)
            self.assertIn("https://lean.example.com/#project=PLBook", ko_home)
            self.assertIn("Lean 작업 공간 열기 ↗", ko_home)

    def test_single_vs_multi_module_footer_labels_and_non_lean_chapter(self):
        single_en = (
            '<!doctype html><html lang="en"><head><title>Ch 1</title></head><body><main><section>'
            '<details class="reading-detail" data-detail-kind="lean"><summary>Lean 4 formalization · correspondence</summary>'
            '<p>Proof. <a href="lean/Arithmetic.html#correspondence">View full proof in Arithmetic.lean</a></p></details>'
            '<section><details class="chapter-appendix" data-kind="sources"><summary><h2>Sources</h2></summary>'
            '<p>Checked in <a href="lean/Arithmetic.html#correspondence">Arithmetic.lean</a>.</p>'
            '</details></section></section></main></body></html>'
        )
        single_ko = single_en.replace('<html lang="en">', '<html lang="ko">').replace(
            "View full proof in Arithmetic.lean", "Arithmetic.lean에서 전체 증명 보기"
        )
        multi_en = (
            '<!doctype html><html lang="en"><head><title>Ch 3</title></head><body><main><section>'
            '<details class="reading-detail" data-detail-kind="lean"><summary>Lean 4 formalization · pair</summary>'
            '<p>See <a href="lean/Arithmetic.html#correspondence">Arithmetic</a> and '
            '<a href="lean/CEK.html#step_det">CEK</a>.</p></details>'
            '<section><details class="chapter-appendix" data-kind="sources"><summary><h2>Sources</h2></summary>'
            '<p>Modules: <a href="lean/Arithmetic.html">Arithmetic</a>, <a href="lean/CEK.html">CEK</a>.</p>'
            '</details></section></section></main></body></html>'
        )
        multi_ko = multi_en.replace('<html lang="en">', '<html lang="ko">')
        no_lean_en = (
            '<!doctype html><html lang="en"><head><title>Ch 15</title></head><body><main><section>'
            '<p>Paper proof only.</p>'
            '<section><details class="chapter-appendix" data-kind="sources"><summary><h2>Sources</h2></summary>'
            '<p>No Lean module cited.</p></details></section></section></main></body></html>'
        )
        known = lean_playground.lean_module_paths()
        s_en = lean_playground.enhance_chapter_page(single_en, "https://lean.example.com", "PLBook", known, {})
        s_ko = lean_playground.enhance_chapter_page(single_ko, "https://lean.example.com", "PLBook", known, {})
        out_en = lean_playground.enhance_chapter_page(multi_en, "https://lean.example.com", "PLBook", known, {})
        out_ko = lean_playground.enhance_chapter_page(multi_ko, "https://lean.example.com", "PLBook", known, {})
        out_none = lean_playground.enhance_chapter_page(no_lean_en, "https://lean.example.com", "PLBook", known, {})

        # Single-module chapter: card says Open Lean file; footer names the exact file.
        self.assertEqual(s_en.count("Open Lean file ↗"), 1)
        self.assertEqual(s_en.count("Open Arithmetic.lean ↗"), 1)
        self.assertNotIn("Open Lean workspace ↗", s_en)
        self.assertEqual(s_ko.count("Lean 파일 열기 ↗"), 1)
        self.assertEqual(s_ko.count("Arithmetic.lean 파일 열기 ↗"), 1)
        self.assertNotIn("Lean 작업 공간 열기 ↗", s_ko)

        # Multi-module card names each file; footer points to workspace with workspace label.
        self.assertIn("Open Arithmetic.lean ↗", out_en)
        self.assertIn("Open CEK.lean ↗", out_en)
        self.assertIn("Open Lean workspace ↗", out_en)
        self.assertIn('href="https://lean.example.com/#project=PLBook"', out_en)
        self.assertIn("Arithmetic.lean 파일 열기 ↗", out_ko)
        self.assertIn("CEK.lean 파일 열기 ↗", out_ko)
        self.assertIn("Lean 작업 공간 열기 ↗", out_ko)
        # Non-Lean chapter receives neither card actions nor footer workspace links.
        self.assertNotIn("lean-card-actions", out_none)
        self.assertNotIn("lean-env-links", out_none)
        self.assertNotIn("lean-playground.css", out_none)

    def test_home_banner_placed_before_contents_heading(self):
        en_html = (
            '<!doctype html><html lang="en"><head><base href="./"><title>Book</title></head>'
            '<body><nav id="toc"><div class="course-toc">sidebar</div></nav>'
            '<main><section><div class="titlepage"><h1>Book</h1><p>Preface</p></div>'
            '<section><h2>\n  Contents</h2><div class="course-toc"><section><h3>Part 1</h3></section></div></section>'
            '</section></main></body></html>'
        )
        ko_html = (
            '<!doctype html><html lang="ko"><head><base href="../"><title>Book</title></head>'
            '<body><nav id="toc"><div class="course-toc">sidebar</div></nav>'
            '<main><section><div class="titlepage"><h1>책</h1><p>서문</p></div>'
            '<section><section id="book-search" hidden></section>'
            '<script defer src="static/korean-search.js"></script><h2>차례</h2>'
            '<p class="toc-note">안내</p><div class="course-toc"><section><h3>1부</h3></section></div></section>'
            '</section></main></body></html>'
        )
        en_out = lean_playground.enhance_home_page(en_html, None, "PLBook")
        ko_out = lean_playground.enhance_home_page(ko_html, None, "PLBook")
        self.assertLess(en_out.index('class="lean-env-banner"'), en_out.index("Contents</h2>"))
        self.assertGreater(en_out.index('class="lean-env-banner"'), en_out.index("</p></div>"))
        self.assertLess(ko_out.index('class="lean-env-banner"'), ko_out.index('id="book-search"'))
        self.assertLess(ko_out.index('class="lean-env-banner"'), ko_out.index("<h2>차례</h2>"))
        self.assertIn("checked Lean 4 proofs", en_out)
        self.assertIn("검증된 Lean 4 증명 소스", ko_out)
        self.assertNotIn("checked IMP proofs", en_out)
        self.assertNotIn("검증된 IMP 증명 소스", ko_out)
        self.assertIn('class="lean-pdf-links"', en_out)
        self.assertIn('class="lean-pdf-links"', ko_out)
        self.assertIn("https://maokami.github.io/", en_out)
        self.assertIn("https://maokami.github.io/", ko_out)
        for vol in ("book", "part1", "part2", "part3", "appendix-a"):
            self.assertIn(f"releases/download/pdf-latest/pl-{vol}-en.pdf", en_out)
            self.assertIn(f"releases/download/pdf-latest/pl-{vol}-ko.pdf", ko_out)

    def test_home_banner_recognizes_ko_with_data_book_id(self):
        ko_html = (
            '<!doctype html><html lang="ko" data-book-id="programming-languages">'
            '<head><base href="../"><title>Book</title></head>'
            '<body><main><div class="titlepage"><h1>책</h1><p>서문</p></div>'
            '<h2>차례</h2><div class="course-toc"><section><h3>1부</h3></section></div>'
            '</main></body></html>'
        )
        ko_out = lean_playground.enhance_home_page(ko_html, None, "PLBook")
        self.assertIn("PDF 다운로드:", ko_out)
        self.assertIn("pl-book-ko.pdf", ko_out)

    def test_lean_sources_and_playground_css_support_manual_dark_mode(self):
        import lean_sources
        import lean_sources_ui
        pg_css = (ROOT / "verso/static/lean-playground.css").read_text(encoding="utf-8")
        for selector in (".lean-toolbar", ".lean-target-badge", ".lean-env-banner", ".lean-card-actions"):
            self.assertIn(f"html[data-textbook-dark] {selector}" if selector != ".lean-target-badge"
                          else "html[data-textbook-dark] .lean-toolbar .lean-target-badge", pg_css)
        self.assertNotIn("prefers-color-scheme: dark", pg_css)
        for mod in (lean_sources, lean_sources_ui):
            self.assertNotIn("prefers-color-scheme: dark", mod.SOURCE_CSS)
            self.assertIn("@media screen and (forced-colors: none)", mod.SOURCE_CSS)
        with TemporaryDirectory() as d:
            site = Path(d)
            lean_sources.write_lean_sources(site)
            for html_page in (site / "lean/index.html", site / "lean/Arithmetic.html"):
                text = html_page.read_text(encoding="utf-8")
                self.assertIn("textbook-reader:theme", text)
                self.assertIn("pl-reader:theme", text)
                self.assertIn("data-textbook-dark", text)

    def test_target_highlight_css_and_js_present(self):
        css = (ROOT / "verso/static/lean-playground.css").read_text(encoding="utf-8")
        js = (ROOT / "verso/static/lean-playground.js").read_text(encoding="utf-8")
        self.assertIn("span[id]:target", css)
        self.assertIn(".lean-target-active", css)
        self.assertIn("scroll-margin-top", css)
        self.assertIn("hashchange", js)
        self.assertIn("lean-target-active", js)


class DevcontainerAndInfraTests(unittest.TestCase):
    def test_devcontainer_json_and_setup_script(self):
        devcontainer_path = ROOT / ".devcontainer/devcontainer.json"
        setup_script = ROOT / ".devcontainer/setup.sh"
        data = json.loads(devcontainer_path.read_text(encoding="utf-8"))
        self.assertIn("leanprover.lean4", data["customizations"]["vscode"]["extensions"])
        self.assertIn(".elan/bin", data["remoteEnv"]["PATH"])
        self.assertIn("setup.sh", data["updateContentCommand"])
        self.assertEqual(
            data["features"]["ghcr.io/devcontainers/features/python:1"],
            {"version": "os-provided", "installTools": False},
        )
        self.assertGreaterEqual(data["hostRequirements"]["cpus"], 2)

        script_text = setup_script.read_text(encoding="utf-8")
        self.assertIn("verso/lean-toolchain", script_text)
        self.assertIn("lake build", script_text)
        subprocess.run(["bash", "-n", str(setup_script)], check=True)

    def test_oci_lean4web_kit_scripts_and_hardening(self):
        infra = ROOT / "infra/lean4web"
        for name in ("README.md", "setup.sh", "update-plbook.sh", "lean4web.service",
                     "lean4web-update.service", "lean4web-update.timer", "Caddyfile.template"):
            self.assertTrue((infra / name).is_file(), f"Missing {name}")

        for script in ("setup.sh", "update-plbook.sh"):
            subprocess.run(["bash", "-n", str(infra / script)], check=True)

        service = (infra / "lean4web.service").read_text(encoding="utf-8")
        self.assertIn("MemoryMax=", service)
        self.assertIn("TasksMax=", service)
        self.assertIn("CPUQuota=", service)
        self.assertIn("User=__LEAN4WEB_USER__", service)
        self.assertIn("PROJECTS_BASE_PATH=Projects-PLBook", service)
        self.assertNotIn("Environment=NO_BWRAP=true", service)

        setup_text = (infra / "setup.sh").read_text(encoding="utf-8")
        self.assertIn("bubblewrap", setup_text)
        self.assertIn("bwrap", setup_text)
        self.assertIn("--symlink usr/lib64 /lib64", setup_text)
        self.assertIn("DUCKDNS_SUBDOMAIN", setup_text)
        self.assertIn("INSTALL_DIR='$INSTALL_DIR' PL_REPO_BRANCH='$PL_REPO_BRANCH'", setup_text)
        self.assertIn("s|__PL_REPO_BRANCH__|$PL_REPO_BRANCH|g", setup_text)
        self.assertIn("mkdir -p /var/log/caddy", setup_text)
        self.assertIn("chown -R caddy:caddy /var/log/caddy", setup_text)
        self.assertIn("runuser -u caddy -- caddy validate --config /etc/caddy/Caddyfile", setup_text)
        self.assertNotIn("NO_BWRAP=true", setup_text)

        update_text = (infra / "update-plbook.sh").read_text(encoding="utf-8")
        self.assertIn('excluded_dirs = {"Translations", "Ko"}', update_text)
        self.assertIn("Lambda", update_text)
        self.assertIn("Category", update_text)
        self.assertIn('STAGING_PARENT="$(dirname "$PROJECTS_DIR")"', update_text)
        self.assertIn("MANIFEST_SIG=", update_text)
        self.assertIn('part3_overrides = {"IMP/Fold.lean"}', update_text)
        self.assertLess(
            update_text.index('(cd "$STAGING_DIR" && lake build)'),
            update_text.index('leanweb-config.json'),
        )

        update_service = (infra / "lean4web-update.service").read_text(encoding="utf-8")
        self.assertIn("Environment=PL_REPO_BRANCH=__PL_REPO_BRANCH__", update_service)

        readme_text = (infra / "README.md").read_text(encoding="utf-8")
        self.assertIn("duckdns.org", readme_text)
        self.assertIn("PAYG", readme_text)
        self.assertIn("picluster", readme_text)
        self.assertIn("--symlink usr/lib64 /lib64", readme_text)
        self.assertIn("install -o lean4web -g lean4web -m 0755", readme_text)
        self.assertIn("Lean 파일 열기 ↗", readme_text)
        self.assertIn("Lean 작업 공간 열기 ↗", readme_text)
        self.assertNotIn("Playground에서 실행 ↗", readme_text)

    def test_workbook_js_prefers_custom_playground_with_runtime_fallback(self):
        wb = (ROOT / "verso/static/workbook.js").read_text(encoding="utf-8")
        self.assertIn("playgroundUrl", wb)
        self.assertIn("playgroundProject", wb)
        self.assertIn("/#project=", wb)
        self.assertIn("https://live.lean-lang.org/#project=", wb)
        self.assertIn("LEAN_WEB_PROJECT", wb)
        self.assertIn("새 탭에서 시작 ↗", wb)
        self.assertIn("Start in new tab ↗", wb)
        self.assertIn("초기 코드 새 탭 ↗", wb)
        self.assertIn("Starter code in new tab ↗", wb)
        self.assertIn("lab-fallback", wb)
        self.assertIn("공식 Lean Playground에서 열기 ↗", wb)
        self.assertIn("findExerciseTarget", wb)

    def test_composer_css_does_not_override_reader_tier4_study_panel(self):
        composer_css = (ROOT / "verso/static/composer.css").read_text(encoding="utf-8")
        self.assertNotIn(".study {", composer_css)
        self.assertNotIn(".study details {", composer_css)
        self.assertNotIn(".study summary {", composer_css)
        self.assertNotIn(".study #study-together {", composer_css)
        reader_css = (ROOT / "verso/static/reader.css").read_text(encoding="utf-8")
        self.assertIn('main:has(.study, h1[id^="part-"])', reader_css)
        self.assertIn("min-width: 10.5rem;", reader_css)
        self.assertIn("overflow-y: hidden;", reader_css)
        self.assertIn("html[lang=ko] #toc .course-toc summary", reader_css)
        self.assertIn("html[lang=ko] #toc .course-toc li a", reader_css)

    def test_table_p1_concise_noun_labels_and_consistent_cells(self):
        en_book = (ROOT / "verso/PLBook.lean").read_text(encoding="utf-8")
        for label in ("Defined object", "Main results", "Strengths", "Limits"):
            self.assertIn(f"  * {label}\n", en_book)
        ko_home = (ROOT / "verso/PLBook/Translations/home.html").read_text(encoding="utf-8")
        for label in ("정의 대상", "주요 정리", "장점", "한계"):
            self.assertIn(f"<td><p>{label}</p></td>", ko_home)
        self.assertNotIn("무엇을 정의하는가", ko_home)
        self.assertNotIn("무엇을 증명하는가", ko_home)
        self.assertNotIn(" (2장)", ko_home)
        self.assertNotIn(" (3장)", ko_home)
        self.assertNotIn(" (3부)", ko_home)
        part1_ko = (ROOT / "verso/PLBook/Translations/Part1Intro.lean").read_text(encoding="utf-8")
        self.assertNotIn("기술한다:", part1_ko)

        # Table P.2 Part titles must match TOC (editions.PARTS) identically in both EN and KO.
        import editions
        for idx, (first, _last, ko_label, en_label) in enumerate(editions.PARTS, 1):
            expected_ko = ko_label if editions.is_appendix(first) else f"{idx}부 · {ko_label}"
            self.assertIn(f"  * {en_label}\n", en_book)
            self.assertIn(f"<td><p>{expected_ko}</p></td>", ko_home)

    def test_lean_sources_writes_grouped_index_with_bilingual_header(self):
        import lean_sources
        with TemporaryDirectory() as d:
            site = Path(d)
            lean_sources.write_lean_sources(site)
            idx = (site / "lean/index.html").read_text(encoding="utf-8")
            self.assertIn('class="lean-header"', idx)
            self.assertIn("← English book", idx)
            self.assertIn("← 한국어판 목차", idx)
            self.assertNotIn("Session 31 ·", idx)
            self.assertIn("Ch. 31 · CounterClients", idx)
            for gid in ("group-part-1", "group-part-2", "group-part-3"):
                self.assertIn(f'id="{gid}"', idx)
            self.assertEqual(idx.count('class="lean-module-row"'), 18)
            arith_page = (site / "lean/Arithmetic.html").read_text(encoding="utf-8")
            self.assertIn('href="../chapter-01/index.html"', arith_page)
            self.assertIn('href="../ko/chapter-01/index.html"', arith_page)
            css = (site / "lean/source.css").read_text(encoding="utf-8")
            self.assertIn("min-height: 2.25rem;", css)
            with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": "https://plbook-lean.duckdns.org"}, clear=False):
                lean_playground.enhance_lean_playground(site)
            idx_pg = (site / "lean/index.html").read_text(encoding="utf-8")
            self.assertEqual(idx_pg.count('class="lean-row-playground"'), 18)
            self.assertIn("https://plbook-lean.duckdns.org/#project=PLBook", idx_pg)


if __name__ == "__main__":
    unittest.main()
