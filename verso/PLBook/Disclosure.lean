import VersoManual

open Verso Doc Elab Genre.Manual

namespace Verso.Genre.Manual

/- The first paragraph names the disclosure; the remaining blocks are its contents. -/
block_extension Block.disclosure where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun inlineHtml blockHtml _ _ blocks => do
      let some (Lean.Doc.Block.para title) := blocks[0]? | pure .empty
      pure {{<details class="reading-detail"><summary>{{← title.mapM inlineHtml}}</summary>{{← (blocks.extract 1 blocks.size).mapM blockHtml}}</details>}}

@[directive]
meta def disclosure : DirectiveExpanderOf Unit
  | (), blocks => do
    unless blocks.size >= 2 && blocks[0]!.raw.isOfKind ``Lean.Doc.Syntax.para do
      Lean.throwError "Expected a title paragraph followed by disclosure content"
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.disclosure #[$[$args],*])

block_extension Block.proofExercise where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun _ render _ _ blocks => do
      pure {{<div id="board-exercise">{{← blocks.mapM render}}</div>}}

@[directive]
meta def proofExercise : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.proofExercise #[$[$args],*])

block_extension Block.chapterGuide where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun _ render _ _ blocks => do
      pure {{<aside class="chapter-guide">{{← blocks.mapM render}}</aside>}}

@[directive]
meta def chapterGuide : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.chapterGuide #[$[$args],*])

private def hasHangulStr (s : String) : Bool :=
  s.toList.any fun c => 0xAC00 ≤ c.toNat && c.toNat ≤ 0xD7A3

private partial def hasHangulHtml : Verso.Output.Html → Bool
  | Verso.Output.Html.text _ s => hasHangulStr s
  | Verso.Output.Html.tag _ _ c => hasHangulHtml c
  | Verso.Output.Html.seq xs => xs.any hasHangulHtml

private def ch01SyntaxSvg (ko : Bool) : String :=
  let titleText := if ko then "구체 구문 문자열과 추상 구문 트리" else "Concrete syntax strings and abstract syntax trees"
  let descText :=
    if ko then
      "위쪽 패널: 서로 다른 구체 구문 문자열 x+4, x + 4, (x+4)는 모두 같은 추상 구문 트리 add(var(x), lit(4))로 파싱된다. 아래쪽 패널: 묶음 괄호 위치를 바꾸면 (x - 4) + 1과 x - (4 + 1)은 뿌리가 각각 add와 sub인 서로 다른 추상 구문 트리가 되며 x = 3일 때 값도 0과 -2로 달라진다."
    else
      "Top panel: three concrete strings x+4, x + 4, and (x+4) all parse to the same abstract syntax tree add(var(x), lit(4)). Bottom panel: moving grouping parentheses turns (x - 4) + 1 into x - (4 + 1), producing two distinct abstract syntax trees with roots add and sub (values 0 and -2 when x = 3)."
  let h1 := if ko then "1. 다른 구체 구문 표기 → 하나의 추상 구문 트리" else "1. Different concrete spellings → one abstract syntax tree"
  let c1 := if ko then "구체 구문 (문자열)" else "Concrete syntax"
  let c2 := if ko then "추상 구문 트리" else "Abstract syntax tree"
  let parseLbl := if ko then "파싱" else "parse"
  let drop1 := if ko then "공백과 괄호는" else "spaces &amp; parens"
  let drop2 := if ko then "트리에 남지 않음" else "drop out"
  let h2 := if ko then "2. 묶음을 정하는 괄호는 서로 다른 트리와 값을 고른다" else "2. Grouping parentheses choose different trees (and values)"
  let vLeft := if ko then "x = 3일 때 0" else "at x = 3: 0"
  let vRight := if ko then "x = 3일 때 −2" else "at x = 3: −2"
  "<svg class=\"syntax-diagram\" viewBox=\"0 0 600 420\" role=\"img\" aria-labelledby=\"ch01-syntax-fig-title ch01-syntax-fig-desc\" xmlns=\"http://www.w3.org/2000/svg\">" ++
  "<title id=\"ch01-syntax-fig-title\">" ++ titleText ++ "</title>" ++
  "<desc id=\"ch01-syntax-fig-desc\">" ++ descText ++ "</desc>" ++
  "<defs><marker id=\"ch01-syn-arrow\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto-start-reverse\">" ++
  "<path d=\"M 0 1 L 10 5 L 0 9 z\" class=\"syn-arrow-head\"/></marker></defs>" ++
  "<style>" ++
  ".syn-panel{fill:var(--syn-panel-bg,#ffffff);stroke:var(--syn-panel-border,#d8e2e6);stroke-width:1.1}" ++
  ".syn-hdr{font:600 13.5px/1.2 var(--verso-structure-font-family,system-ui,-apple-system,sans-serif);fill:var(--syn-accent,#1d5046)}" ++
  ".syn-col{font:600 12px/1.2 var(--verso-structure-font-family,system-ui,-apple-system,sans-serif);fill:var(--syn-muted,#4b5d6b)}" ++
  ".syn-muted{font:500 12.8px/1.2 var(--verso-structure-font-family,system-ui,-apple-system,sans-serif);fill:var(--syn-muted,#4b5d6b)}" ++
  ".syn-parse{font:600 12.5px/1.2 var(--verso-structure-font-family,system-ui,-apple-system,sans-serif);fill:var(--syn-accent,#1d5046)}" ++
  ".syn-pill{fill:var(--syn-pill-bg,#f5f8fa);stroke:var(--syn-pill-border,#b6c6d0);stroke-width:1.1}" ++
  ".syn-code{font:600 14.5px/1 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;fill:var(--syn-ink,#1f2933)}" ++
  ".syn-paren{fill:var(--syn-paren,#b45309);font-weight:700}" ++
  ".syn-op{fill:var(--syn-op-bg,#eaf3f0);stroke:var(--syn-op-border,#20554a);stroke-width:1.4}" ++
  ".syn-leaf{fill:var(--syn-leaf-bg,#ffffff);stroke:var(--syn-leaf-border,#8495a3);stroke-width:1.2}" ++
  ".syn-node-txt{font:600 13.5px/1 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;fill:var(--syn-ink,#1f2933)}" ++
  ".syn-edge{stroke:var(--syn-edge,#6f8290);stroke-width:1.4;fill:none;stroke-linecap:round}" ++
  ".syn-arrow{stroke:var(--syn-accent,#1d5046);stroke-width:1.6;fill:none;stroke-linecap:round;stroke-linejoin:round}" ++
  ".syn-arrow-head{fill:var(--syn-accent,#1d5046)}" ++
  ".syn-div{stroke:var(--syn-divider,#cbd6dc);stroke-width:1.1;stroke-dasharray:4 4}" ++
  "</style>" ++
  -- Panel A
  "<rect x=\"10\" y=\"10\" width=\"580\" height=\"168\" rx=\"8\" class=\"syn-panel\"/>" ++
  "<text x=\"24\" y=\"32\" class=\"syn-hdr\">" ++ h1 ++ "</text>" ++
  "<text x=\"105\" y=\"54\" text-anchor=\"middle\" class=\"syn-col\">" ++ c1 ++ "</text>" ++
  "<text x=\"462\" y=\"54\" text-anchor=\"middle\" class=\"syn-col\">" ++ c2 ++ "</text>" ++
  -- Concrete syntax pills
  "<rect x=\"43\" y=\"64\" width=\"124\" height=\"27\" rx=\"6\" class=\"syn-pill\"/>" ++
  "<text x=\"105\" y=\"82\" text-anchor=\"middle\" class=\"syn-code\">x+4</text>" ++
  "<rect x=\"43\" y=\"98\" width=\"124\" height=\"27\" rx=\"6\" class=\"syn-pill\"/>" ++
  "<text x=\"105\" y=\"116\" text-anchor=\"middle\" class=\"syn-code\">x + 4</text>" ++
  "<rect x=\"43\" y=\"132\" width=\"124\" height=\"27\" rx=\"6\" class=\"syn-pill\"/>" ++
  "<text x=\"105\" y=\"150\" text-anchor=\"middle\" class=\"syn-code\"><tspan class=\"syn-paren\">(</tspan>x+4<tspan class=\"syn-paren\">)</tspan></text>" ++
  -- Converging parse arrow
  "<path d=\"M 167 77.5 L 194 77.5 Q 204 77.5 204 87.5 L 204 111.5 M 167 145.5 L 194 145.5 Q 204 145.5 204 135.5 L 204 111.5 M 167 111.5 L 332 111.5\" class=\"syn-arrow\" marker-end=\"url(#ch01-syn-arrow)\"/>" ++
  "<text x=\"268\" y=\"99\" text-anchor=\"middle\" class=\"syn-parse\">" ++ parseLbl ++ "</text>" ++
  "<text x=\"268\" y=\"130\" text-anchor=\"middle\" class=\"syn-muted\">" ++ drop1 ++ "</text>" ++
  "<text x=\"268\" y=\"147\" text-anchor=\"middle\" class=\"syn-muted\">" ++ drop2 ++ "</text>" ++
  -- Panel A AST
  "<line x1=\"448\" y1=\"100\" x2=\"408\" y2=\"132\" class=\"syn-edge\"/>" ++
  "<line x1=\"476\" y1=\"100\" x2=\"516\" y2=\"132\" class=\"syn-edge\"/>" ++
  "<rect x=\"430\" y=\"72\" width=\"64\" height=\"28\" rx=\"14\" class=\"syn-op\"/>" ++
  "<text x=\"462\" y=\"91\" text-anchor=\"middle\" class=\"syn-node-txt\">add</text>" ++
  "<rect x=\"366\" y=\"132\" width=\"76\" height=\"28\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"404\" y=\"151\" text-anchor=\"middle\" class=\"syn-node-txt\">var(x)</text>" ++
  "<rect x=\"482\" y=\"132\" width=\"76\" height=\"28\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"520\" y=\"151\" text-anchor=\"middle\" class=\"syn-node-txt\">lit(4)</text>" ++
  -- Panel B
  "<rect x=\"10\" y=\"192\" width=\"580\" height=\"218\" rx=\"8\" class=\"syn-panel\"/>" ++
  "<text x=\"24\" y=\"214\" class=\"syn-hdr\">" ++ h2 ++ "</text>" ++
  "<line x1=\"300\" y1=\"226\" x2=\"300\" y2=\"400\" class=\"syn-div\"/>" ++
  -- Panel B Left: (x - 4) + 1
  "<rect x=\"83\" y=\"228\" width=\"144\" height=\"28\" rx=\"6\" class=\"syn-pill\"/>" ++
  "<text x=\"155\" y=\"247\" text-anchor=\"middle\" class=\"syn-code\"><tspan class=\"syn-paren\">(</tspan>x - 4<tspan class=\"syn-paren\">)</tspan> + 1</text>" ++
  "<line x1=\"155\" y1=\"256\" x2=\"155\" y2=\"271\" class=\"syn-arrow\" marker-end=\"url(#ch01-syn-arrow)\"/>" ++
  "<line x1=\"140\" y1=\"302\" x2=\"108\" y2=\"326\" class=\"syn-edge\"/>" ++
  "<line x1=\"170\" y1=\"302\" x2=\"210\" y2=\"326\" class=\"syn-edge\"/>" ++
  "<line x1=\"90\" y1=\"352\" x2=\"66\" y2=\"372\" class=\"syn-edge\"/>" ++
  "<line x1=\"118\" y1=\"352\" x2=\"142\" y2=\"372\" class=\"syn-edge\"/>" ++
  "<rect x=\"125\" y=\"276\" width=\"60\" height=\"26\" rx=\"13\" class=\"syn-op\"/>" ++
  "<text x=\"155\" y=\"294\" text-anchor=\"middle\" class=\"syn-node-txt\">add</text>" ++
  "<rect x=\"74\" y=\"326\" width=\"60\" height=\"26\" rx=\"13\" class=\"syn-op\"/>" ++
  "<text x=\"104\" y=\"344\" text-anchor=\"middle\" class=\"syn-node-txt\">sub</text>" ++
  "<rect x=\"180\" y=\"326\" width=\"68\" height=\"26\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"214\" y=\"344\" text-anchor=\"middle\" class=\"syn-node-txt\">lit(1)</text>" ++
  "<rect x=\"26\" y=\"372\" width=\"72\" height=\"26\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"62\" y=\"390\" text-anchor=\"middle\" class=\"syn-node-txt\">var(x)</text>" ++
  "<rect x=\"112\" y=\"372\" width=\"68\" height=\"26\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"146\" y=\"390\" text-anchor=\"middle\" class=\"syn-node-txt\">lit(4)</text>" ++
  "<text x=\"240\" y=\"390\" text-anchor=\"middle\" class=\"syn-muted\">" ++ vLeft ++ "</text>" ++
  -- Panel B Right: x - (4 + 1)
  "<rect x=\"373\" y=\"228\" width=\"144\" height=\"28\" rx=\"6\" class=\"syn-pill\"/>" ++
  "<text x=\"445\" y=\"247\" text-anchor=\"middle\" class=\"syn-code\">x - <tspan class=\"syn-paren\">(</tspan>4 + 1<tspan class=\"syn-paren\">)</tspan></text>" ++
  "<line x1=\"445\" y1=\"256\" x2=\"445\" y2=\"271\" class=\"syn-arrow\" marker-end=\"url(#ch01-syn-arrow)\"/>" ++
  "<line x1=\"430\" y1=\"302\" x2=\"386\" y2=\"326\" class=\"syn-edge\"/>" ++
  "<line x1=\"460\" y1=\"302\" x2=\"492\" y2=\"326\" class=\"syn-edge\"/>" ++
  "<line x1=\"482\" y1=\"352\" x2=\"458\" y2=\"372\" class=\"syn-edge\"/>" ++
  "<line x1=\"510\" y1=\"352\" x2=\"534\" y2=\"372\" class=\"syn-edge\"/>" ++
  "<rect x=\"415\" y=\"276\" width=\"60\" height=\"26\" rx=\"13\" class=\"syn-op\"/>" ++
  "<text x=\"445\" y=\"294\" text-anchor=\"middle\" class=\"syn-node-txt\">sub</text>" ++
  "<rect x=\"346\" y=\"326\" width=\"72\" height=\"26\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"382\" y=\"344\" text-anchor=\"middle\" class=\"syn-node-txt\">var(x)</text>" ++
  "<rect x=\"466\" y=\"326\" width=\"60\" height=\"26\" rx=\"13\" class=\"syn-op\"/>" ++
  "<text x=\"496\" y=\"344\" text-anchor=\"middle\" class=\"syn-node-txt\">add</text>" ++
  "<rect x=\"420\" y=\"372\" width=\"68\" height=\"26\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"454\" y=\"390\" text-anchor=\"middle\" class=\"syn-node-txt\">lit(4)</text>" ++
  "<rect x=\"504\" y=\"372\" width=\"68\" height=\"26\" rx=\"6\" class=\"syn-leaf\"/>" ++
  "<text x=\"538\" y=\"390\" text-anchor=\"middle\" class=\"syn-node-txt\">lit(1)</text>" ++
  "<text x=\"360\" y=\"390\" text-anchor=\"middle\" class=\"syn-muted\">" ++ vRight ++ "</text>" ++
  "</svg>"

block_extension Block.ch01SyntaxFigure where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output in
    open Verso.Output.Html in
    some fun inlineHtml _ _ _ blocks => do
      let some (Lean.Doc.Block.para caption) := blocks[0]? | pure .empty
      let captionHtml ← caption.mapM inlineHtml
      let ko := hasHangulHtml (Html.seq captionHtml)
      pure {{<figure class="syntax-figure">{{Html.text false (ch01SyntaxSvg ko)}}<figcaption>{{captionHtml}}</figcaption></figure>}}

@[directive]
meta def ch01SyntaxFigure : DirectiveExpanderOf Unit
  | (), blocks => do
    unless blocks.size == 1 && blocks[0]!.raw.isOfKind ``Lean.Doc.Syntax.para do
      Lean.throwError "Expected a single caption paragraph inside ch01SyntaxFigure"
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.ch01SyntaxFigure #[$[$args],*])

end Verso.Genre.Manual
