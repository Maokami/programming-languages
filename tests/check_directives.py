"""Render sample Verso blocks outside the published manuscripts after the Lake build."""
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1] / "verso"
sys.path.insert(0, str(ROOT))
from diagram_ids import DiagramParser
from term_popovers import card_terms
from translation import check_pair

SOURCE = r"""import PLBook.Disclosure
open Verso.Genre Manual

#doc (Manual) "Fixture" =>

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * Where
*
  * [command](glossary/index.html#term-command)
  * $`c`
  * Changes a state
  * [Chapter 2](chapter-02/index.html#ch02-s1)
:::

:::annotatedFormula
*Execution*

$$`\sigma \vdash c \Downarrow \sigma'`

* $`c` is a command.
* $`\sigma` is the input.
:::

:::figureDiagram "ch01-syntax"
Syntax
:::

:::figureDiagram "ch01-syntax"
Syntax
:::
"""
MAIN = """import Fixture
open Verso Verso.Genre Verso.Genre.Manual
def main := manualMain (%doc Fixture) (config := { emitHtmlMulti := .immediately })
"""

TRANSLATED = SOURCE
for english, korean in [
    ('"Fixture"', '"예제"'), ('  * Term', '  * 용어'), ('Symbol', '기호'), ('Meaning', '뜻'),
    ('Where', '위치'), ('[command]', '[명령]'), ('Changes a state', '상태를 바꾼다'),
    ('Chapter 2', '2장'), ('Execution', '실행'), ('is a command.', '명령이다.'),
    ('is the input.', '입력이다.'), ('Syntax', '구문'),
]:
    TRANSLATED = TRANSLATED.replace(english, korean)
check_pair(SOURCE, TRANSLATED)

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    (work / "Render.lean").write_text(MAIN)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    for ko in (False, True):
        text = TRANSLATED if ko else SOURCE
        (work / "Fixture.lean").write_text(text)
        env = dict(os.environ, LEAN_PATH=tmp + ":" + paths.strip())
        subprocess.run(["lake", "env", "lean", f"--root={work}", "-o", work / "Fixture.olean",
                        work / "Fixture.lean"], cwd=ROOT, check=True)
        out = work / str(ko)
        subprocess.run(["lean", "--run", work / "Render.lean", "--output", out],
                       cwd=ROOT, env=env, check=True)
        page = (out / "html-multi/index.html").read_text()
        blocks = re.findall(r'<(?:aside|figure) class="(?:key-terms|annotated-formula|pl-figure)[^"]*".*?</(?:aside|figure)>', page, re.DOTALL)
        assert len(blocks) == 4 and not re.search(r"<(?:p|pre)\b", "".join(blocks))
        assert ("전체 용어집" if ko else "Full glossary") in blocks[0] and "<td>" in blocks[0]
        assert card_terms(page)["command"] == ("c", "상태를 바꾼다" if ko else "Changes a state")
        for block in blocks[:2]:
            heading = re.findall(r'aria-labelledby="([^"]+)"', block)[0]
            assert block.count(f'id="{heading}"') == 1
        assert blocks[1].count('class="af-badge"') == 2 and "math display" in blocks[1]
        assert ("추상 구문 트리" if ko else "abstract syntax trees") in blocks[2]
        ids = re.findall(r' id="([^"]+)"', "".join(blocks))
        assert len(ids) == len(set(ids)), ids
        assert 'id="ch01-syn-arrow"' in blocks[2].split("<svg")[0]
        assert 'id="ch01-syn-arrow"' not in blocks[3]
        DiagramParser().feed("".join(blocks[2:]))
        for diagram in blocks[2:]:
            svg = diagram.split("<svg")[1].split("</svg>")[0]
            labels = re.findall(r'aria-labelledby="([^"]+)"', svg)[0].split()
            targets = re.findall(r'url\(#([^)]+)\)', svg)
            assert len(labels) == 2 and targets
            assert all(f'id="{target}"' in svg for target in labels + targets)
