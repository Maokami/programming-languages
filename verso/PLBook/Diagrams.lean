namespace Verso.Genre.Manual

private def ch01SyntaxSvg (scope : String) (ko : Bool) : String :=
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
  "<svg class=\"syntax-diagram\" viewBox=\"0 0 600 420\" role=\"img\" aria-labelledby=\"" ++ scope ++ "-fig-title " ++ scope ++ "-fig-desc\" xmlns=\"http://www.w3.org/2000/svg\">" ++
  "<title id=\"" ++ scope ++ "-fig-title\">" ++ titleText ++ "</title>" ++
  "<desc id=\"" ++ scope ++ "-fig-desc\">" ++ descText ++ "</desc>" ++
  "<defs><marker id=\"" ++ scope ++ "-arrow\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto-start-reverse\">" ++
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
  "<path d=\"M 167 77.5 L 194 77.5 Q 204 77.5 204 87.5 L 204 111.5 M 167 145.5 L 194 145.5 Q 204 145.5 204 135.5 L 204 111.5 M 167 111.5 L 332 111.5\" class=\"syn-arrow\" marker-end=\"url(#" ++ scope ++ "-arrow)\"/>" ++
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
  "<line x1=\"155\" y1=\"256\" x2=\"155\" y2=\"271\" class=\"syn-arrow\" marker-end=\"url(#" ++ scope ++ "-arrow)\"/>" ++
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
  "<line x1=\"445\" y1=\"256\" x2=\"445\" y2=\"271\" class=\"syn-arrow\" marker-end=\"url(#" ++ scope ++ "-arrow)\"/>" ++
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

-- Diagram text is fixed manuscript markup. Use the instance scope for SVG
-- references and radio groups so two copies can be read independently.
private def panel (x y width height : Nat) (tone := "border") : String :=
  s!"<rect x=\"{x}\" y=\"{y}\" width=\"{width}\" height=\"{height}\" rx=\"9\" fill=\"var(--fig-panel)\" stroke=\"var(--fig-{tone})\" stroke-width=\"1.5\"/>"

private def labelAt (x y : Nat) (text : String) (tone := "ink") : String :=
  s!"<text x=\"{x}\" y=\"{y}\" fill=\"var(--fig-{tone})\">{text}</text>"

private def arrow (scope path : String) : String :=
  s!"<path d=\"{path}\" fill=\"none\" stroke=\"var(--fig-accent)\" stroke-width=\"1.8\" marker-end=\"url(#{scope}-arrow)\"/>"

private def diagram (scope title desc body : String) : String :=
  s!"<svg viewBox=\"0 0 600 450\" role=\"img\" aria-labelledby=\"{scope}-title {scope}-desc\" xmlns=\"http://www.w3.org/2000/svg\">" ++
  s!"<title id=\"{scope}-title\">{title}</title><desc id=\"{scope}-desc\">{desc}</desc>" ++
  s!"<defs><marker id=\"{scope}-arrow\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto\">" ++
  r#"<path d="M0 0 L10 5 L0 10 Z" fill="var(--fig-accent)"/></marker></defs>
  <style>
    .pl-figure:has(.pl-trace) {margin-inline:0;background:var(--fig-panel);border-radius:.5rem}
    .pl-figure:has(.pl-trace) figcaption {padding:.5rem;color:var(--fig-ink)}
    .pl-trace {min-width:0;margin:.6rem 0;padding:.5rem;border:1px solid var(--fig-border);border-radius:.5rem}
    .pl-trace legend {font-weight:600;color:var(--fig-accent)}
    .pl-trace-options {display:flex;flex-wrap:wrap;gap:.25rem}
    .pl-trace-options > label {display:flex;align-items:center;justify-content:center;gap:.25rem;
      cursor:pointer;min-height:44px;min-width:44px;padding-inline:.25rem;border-radius:.4rem}
    .pl-trace-options > label:has(:checked) {outline:2px solid var(--fig-accent);font-weight:bold}
    .pl-trace-options > div {order:1;flex:1 0 100%;min-width:0;margin-top:.4rem;
      background:var(--fig-surface);padding:.5rem;box-sizing:border-box;overflow-wrap:anywhere}
    @supports selector(label:has(:checked)) {
      .pl-trace-options > label:not(:has(:checked)) + div {display:none}
    }
    @media print {.pl-trace {display:none}}
  </style>
  <g font-family="system-ui,sans-serif" font-size="16" font-weight="500" text-anchor="middle">"# ++
  body ++ "</g></svg>"

-- Native radios provide direct selection and previous/next with arrow keys.
-- The static diagram and Table 16.B remain available in print.
private def traceChoices (name legend : String) (steps : List (String × String)) : String :=
  let options := steps.zipIdx.map fun ((label, content), i) =>
    let selected := if i == 0 then " checked" else ""
    s!"<label><input type=\"radio\" name=\"{name}\"{selected}/>{label}</label><div aria-live=\"polite\">{content}</div>"
  s!"<fieldset class=\"pl-trace\"><legend>{legend}</legend><div class=\"pl-trace-options\">" ++
    String.join options ++ "</div></fieldset>"

private def loopTrace (scope : String) (ko : Bool) : String :=
  let tests := [
    "0 &lt; 2 → true · (WhileT) · x := 0 + 1 → 1",
    "1 &lt; 2 → true · (WhileT) · x := 1 + 1 → 2",
    "2 &lt; 2 → false · (WhileF) · x = 2"]
  let starts := (List.range 3).map fun start =>
    let steps := (tests.drop start).zipIdx.map fun (test, i) => (toString (i+1), test)
    let height := (if ko then "유도 높이 " else "Height ") ++ toString (2-start)
    let legend := if ko then "가드 검사 순서" else "Guard test"
    (s!"x = {start}", height ++ traceChoices (scope ++ s!"-test-{start}") legend steps)
  traceChoices (scope ++ "-start") (if ko then "처음 x 값" else "Initial x") starts

private def bigStepFlow (scope : String) (ko : Bool) : String :=
  let title := if ko then "순차 실행과 반복 유도" else "Sequencing and loop derivations"
  let desc := if ko then
    "첫 대입이 남긴 x 값 1을 읽어 y에 4를 쓴다. 아래 반복문은 두 번 실행한 뒤 종료한다. 반면 Ω는 같은 판단의 더 작은 유도를 끝없이 요구한다."
    else "The second assignment reads 1 and stores 4. The loop below exits after two iterations. For Ω the same judgment would need ever smaller derivations."
  let body :=
    panel 3 3 594 194 ++
    labelAt 300 29 (if ko then "(Seq)   두 전제가 공유하는 중간 상태" else "(Seq)   One state shared by both premises") "accent" ++
    panel 20 55 122 58 ++ panel 239 55 122 58 "accent" ++ panel 458 55 122 58 ++
    labelAt 81 77 "σ" ++ labelAt 81 100 "{x↦8, y↦0}" ++
    labelAt 300 77 "σ₁" "accent" ++ labelAt 300 100 "{x↦1, y↦0}" "accent" ++
    labelAt 519 77 "σ′" ++ labelAt 519 100 "{x↦1, y↦4}" ++
    labelAt 190 73 "x := 1" ++ arrow scope "M145 85 H235" ++
    labelAt 410 73 "y := x + 3" ++ arrow scope "M364 85 H454" ++
    r#"<path d="M265 113 L238 129 M335 113 L362 129" stroke="var(--fig-accent)" stroke-dasharray="4 3"/>
       <path d="M85 155 H515" stroke="var(--fig-ink)" stroke-width="1.5"/>"# ++
    labelAt 181 145 "σ ⊢ x := 1 ⇓ σ₁" "accent" ++
    labelAt 426 145 "σ₁ ⊢ y := x + 3 ⇓ σ′" "accent" ++
    labelAt 300 181 "σ ⊢ (x := 1 ; y := x + 3) ⇓ σ′" ++
    panel 3 208 594 239 ++
    labelAt 300 236 (if ko then "재귀 전제를 따라가면 어디서 끝날까?" else "Where does the recursive premise end?") "accent" ++
    r#"<path d="M300 251 V429" stroke="var(--fig-border)"/>"# ++
    labelAt 152 270 "while x &lt; 2 do x := x + 1" ++
    labelAt 152 306 "x = 0    (WhileT)    h = 2" ++ arrow scope "M152 312 V329" ++
    labelAt 152 347 "x = 1    (WhileT)    h = 1" ++ arrow scope "M152 353 V370" ++
    labelAt 152 388 "x = 2    (WhileF)    h = 0" ++
    labelAt 152 426 (if ko then "본체 2회 · 검사 3회 · 높이 2" else "2 iterations · 3 tests · height 2") "accent" ++
    labelAt 449 270 "Ω = while true do skip" ++
    labelAt 449 306 "σ ⊢ Ω ⇓ σ′   (WhileT)" ++ arrow scope "M449 312 V329" ++
    labelAt 449 347 "σ ⊢ Ω ⇓ σ′    h′ &lt; h" ++
    labelAt 449 388 "h &gt; h′ &gt; h″ &gt; ⋯" "warn" ++
    labelAt 449 426 (if ko then "같은 판단 · 유한 트리 불가능" else "Same judgment · no finite tree") "warn"
  diagram scope title desc body ++ loopTrace scope ko

-- Each row describes the state BEFORE its named transition, as in Table 16.B.
private def cekTrace (scope : String) (ko : Bool) : String :=
  let eval := if ko then "평가" else "Eval"
  let ret := if ko then "반환" else "Return"
  let rows := [
    (eval, "(K id) d, ∅", "halt", "M-App"),
    (eval, "K id, ∅", "arg(d, ∅, halt)", "M-App"),
    (eval, "K, ∅", "arg(id, ∅, κ₁)", "M-Abs"),
    (ret, "c_K", "arg(id, ∅, κ₁)", "M-Arg"),
    (eval, "id, ∅", "fn(c_K, κ₁)", "M-Abs"),
    (ret, "c_id", "fn(c_K, κ₁)", "M-Call"),
    (eval, "λy.x, ρ₁", "κ₁", "M-Abs"),
    (ret, "c₁", "arg(d, ∅, halt)", "M-Arg"),
    (eval, "d, ∅", "fn(c₁, halt)", "M-Abs"),
    (ret, "c_d", "fn(c₁, halt)", "M-Call"),
    (eval, "x, ρ₁[y↦c_d]", "halt", "M-Var"),
    (ret, "c_id", "halt", "")]
  let steps := rows.zipIdx.map fun ((mode, control, stack, rule), i) =>
    let next := if rule.isEmpty then (if ko then "종료" else "Final") else
      rule ++ (if ko then " · 치환 " else " · Substitution steps: ") ++
      (if rule == "M-Call" then "1" else "0") ++ (if ko then "걸음" else "")
    let key := if i < 6 then "κ₁ = arg(d, ∅, halt)" else
      if i == 6 then "ρ₁ = [x↦c_id] · κ₁ = arg(d, ∅, halt)" else "ρ₁ = [x↦c_id] · c₁ = ⟨λy.x, ρ₁⟩"
    (toString i, s!"<strong>{mode}</strong> · {control}<br/>κ = {stack}<br/>{next}<br/><small>{key}</small>")
  let legend := if ko then "표 16.B · 현재 행과 다음 규칙" else "Table 16.B · Current row and next rule"
  traceChoices (scope ++ "-row") legend steps

private def cekMachine (scope : String) (ko : Bool) : String :=
  let title := if ko then "CEK 상태 전이와 정적 유효 범위" else "CEK transitions and static scoping"
  let desc := if ko then
    "평가한 값을 반환하면 연속에 따라 인자나 함수 본체를 평가하거나 종료한다. 함수는 정의할 때의 x 값 1을 써서 3을 돌려준다. 호출자의 99를 쓰면 오답 101이 나온다."
    else "The continuation selects the argument, the function body or the final result. Using the saved x of 1 gives 3. The caller’s 99 would give 101."
  let body :=
    panel 3 3 594 242 ++
    labelAt 150 30 (if ko then "M-App · arg 쌓기" else "M-App · push arg") "accent" ++
    arrow scope "M78 79 V46 H160 V76" ++
    panel 31 80 168 64 "accent" ++ panel 401 80 168 64 "alt" ++
    labelAt 115 105 (if ko then "평가" else "Eval") "accent" ++ labelAt 115 130 "⟨t, ρ, κ⟩" ++
    labelAt 485 105 (if ko then "반환" else "Return") "alt" ++ labelAt 485 130 "⟨⟨w, κ⟩⟩" ++
    labelAt 300 99 "M-Var / M-Abs" ++ arrow scope "M202 112 H397" ++
    arrow scope "M485 79 V49" ++ labelAt 471 32 (if ko then "κ = halt · 최종 값 w" else "κ = halt · final w") "alt" ++
    arrow scope "M437 146 V187 H162 V148" ++
    labelAt 300 178 (if ko then "M-Arg · arg를 fn으로 교체" else "M-Arg · replace arg with fn") ++
    arrow scope "M535 146 V230 H65 V148" ++
    labelAt 300 220 (if ko then "M-Call · 본체로 진입   ρ′[x↦w₂]" else "M-Call · enter body with ρ′[x↦w₂]") "accent" ++
    panel 3 255 594 192 ++
    labelAt 300 283 (if ko then "f의 본체는 어느 x를 읽을까?" else "Which x does the body of f read?") "accent" ++
    labelAt 300 313 "let x = 1 in let f = λy. x + y in let x = 99 in f 2" ++
    panel 17 330 274 103 "accent" ++ panel 309 330 274 103 "warn" ++
    labelAt 154 355 (if ko then "정의 시점 · 정적 유효 범위" else "Definition · static scope") "accent" ++
    labelAt 154 386 "ρ′ = [x↦1]" ++ labelAt 154 415 "1 + 2 = 3" "accent" ++
    labelAt 446 355 (if ko then "호출 시점 · 흔한 오해" else "Caller · wrong environment") "warn" ++
    labelAt 446 386 "ρ = [x↦99]" ++ labelAt 446 415 "99 + 2 = 101" "warn"
  diagram scope title desc body ++ cekTrace scope ko


def renderDiagram (id : String) (ko : Bool) (scope : String := id) : Option String :=
  match id with
  | "ch01-syntax" => some (ch01SyntaxSvg scope ko)
  | "ch02-bigstep-flow" => some (bigStepFlow scope ko)
  | "ch16-cek-machine" => some (cekMachine scope ko)
  | _ => none

end Verso.Genre.Manual
