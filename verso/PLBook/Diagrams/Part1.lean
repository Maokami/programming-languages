import PLBook.Diagrams.Style

namespace Verso.Genre.Manual.Diagrams

private def grouped (expr : String) : String :=
  "<tspan class=\"bad\">(</tspan>" ++ expr ++ "<tspan class=\"bad\">)</tspan>"

private def ch01SyntaxSvg (scope : String) (ko : Bool) : String :=
  let titleText := if ko then "구체 구문 문자열과 추상 구문 트리" else "Concrete syntax strings and abstract syntax trees"
  let descText :=
    if ko then
      "위쪽 패널: 서로 다른 구체 구문 문자열 x+4, x + 4, (x+4)는 모두 같은 추상 구문 트리 add(var(x), lit(4))로 파싱된다. 아래쪽 패널: 묶음 괄호 위치를 바꾸면 (x - 4) + 1과 x - (4 + 1)은 뿌리가 각각 add와 sub인 서로 다른 추상 구문 트리가 되며 x = 3일 때 값도 0과 -2로 달라진다."
    else
      "Top panel: three concrete strings x+4, x + 4, and (x+4) all parse to the same abstract syntax tree add(var(x), lit(4)). Bottom panel: moving grouping parentheses turns (x - 4) + 1 into x - (4 + 1), producing two distinct abstract syntax trees with roots add and sub (values 0 and -2 when x = 3)."
  let spellings :=
    panelCard 4 4 672 208 1 (if ko then "표기가 달라도 트리는 같다" else "Three spellings, one tree") ++
    labelAt 105 65 (if ko then "구체 구문" else "Concrete syntax") "good" ++
    labelAt 510 65 (if ko then "추상 구문 트리" else "Abstract syntax tree") "good" ++
    badgePill 105 96 140 "x+4" "soft" "code" ++
    badgePill 105 136 140 "x + 4" "soft" "code" ++
    badgePill 105 176 140 (grouped "x+4") "soft" "code" ++
    edge "M175 96 C223 96 199 136 249 136 M175 176 C223 176 199 136 249 136" ++
    curvedArrow scope "M175 136 H368 Q388 136 400 120 T435 105 H478" ++
    labelAt 300 110 (if ko then "파싱" else "Parse") "good" ++
    labelAt 300 158 (if ko then "공백과 겉괄호는" else "Spaces and outer") "label" ++
    labelAt 300 181 (if ko then "트리에 남지 않는다" else "parentheses disappear") "label" ++
    edge "M510 105 L446 172 M510 105 L574 172" ++
    opNode 510 105 "add" ++ leafNode 446 172 "var(x)" ++ leafNode 574 172 "lit(4)"
  let trees :=
    panelCard 4 226 672 336 2 (if ko then "묶는 위치를 바꾸면 뿌리와 값이 달라진다"
      else "Moving the parentheses changes the root and the value") ++
    labelAt 604 246 "σ(x) = 3" "code good" ++ edge "M340 280 V548" "divider" ++
    badgePill 172 298 180 (grouped "x - 4" ++ " + 1") "soft" "code key" ++
    curvedArrow scope "M172 312 V340" ++
    edge "M172 354 L124 414 M172 354 L248 414 M124 414 L76 474 M124 414 L172 474" ++
    opNode 172 354 "add" ++ opNode 124 414 "sub" ++
    leafNode 248 414 "lit(1)" ++ leafNode 76 474 "var(x)" ++ leafNode 172 474 "lit(4)" ++
    labelAt 54 414 "= −1" "code good" ++
    badgePill 172 528 212 "−1 + 1 = 0" "positive" "code key good" ++
    badgePill 508 298 180 ("x - " ++ grouped "4 + 1") "soft" "code key" ++
    curvedArrow scope "M508 312 V340" ++
    edge "M508 354 L432 414 M508 354 L556 414 M556 414 L508 474 M556 414 L604 474" ++
    opNode 508 354 "sub" ++ opNode 556 414 "add" ++
    leafNode 432 414 "var(x)" ++ leafNode 508 474 "lit(4)" ++ leafNode 604 474 "lit(1)" ++
    labelAt 626 414 "= 5" "code good" ++
    badgePill 508 528 212 "3 − 5 = −2" "positive" "code key good"
  diagram scope 566 titleText descText (spellings ++ trees) true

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

private def sequencing (scope : String) (ko : Bool) : String :=
  panelCard 4 4 672 282 1 (if ko then "(Seq) 첫 대입의 결과가 다음 대입의 입력이 된다"
    else "(Seq) The second assignment reads the state left by the first") ++
  stateBox 86 104 140 74 ++ stateBox 340 104 140 74 "positive" ++ stateBox 594 104 140 74 ++
  labelAt 86 87 "σ" "code key" ++ labelAt 86 119 "{x↦8, y↦0}" ++
  labeledArrow scope 156 270 111 88 "x := 1" ++
  labelAt 340 87 "σ₁" "code good key" ++
  labelAt 292 119 "{" ++ stateChip 318 119 36 "x↦1" ++ labelAt 366 119 ", y↦0}" ++
  labeledArrow scope 410 524 111 106 "y := x + 3" ++
  labelAt 594 87 "σ′" "code key" ++
  labelAt 566 119 "{x↦1," ++ stateChip 613 119 36 "y↦4" ++ labelAt 639 119 "}" ++
  edge "M262 172 Q340 117 418 172" ++
  labelAt 207 184 "σ ⊢ x := 1 ⇓ σ₁" ++ labelAt 488 184 "σ₁ ⊢ y := x + 3 ⇓ σ′" ++
  edge "M86 201 H594" ++ labelAt 340 221 "σ ⊢ (x := 1 ; y := x + 3) ⇓ σ′" ++
  verdict 174 258 268 true "σ₁(x) = 1 → 1 + 3 = 4" ++
  verdict 506 258 268 false "σ(x) = 8 → 8 + 3 = 11"

private def loopTrees (scope : String) (ko : Bool) : String :=
  panelCard 4 300 330 292 2 (if ko then "잎에서 쌓아 올린 유도" else "A derivation built from leaves") ++
  labelAt 169 366 "while x &lt; 2 do x := x + 1" ++
  -- The assignment premise is a leaf at each application of WhileT.
  edge "M218 456 L84 403 M218 456 L226 403 M136 510 L72 456 M136 510 L218 456" ++
  badgePill 84 403 110 "1→2 · h=0" "soft" "code" ++
  badgePill 236 403 176 "x=2 · WhileF · h=0" "soft" "code" ++
  badgePill 72 456 110 "0→1 · h=0" "soft" "code" ++
  badgePill 224 456 176 "x=1 · WhileT · h=1" "soft" "code" ++
  badgePill 136 510 184 "x=0 · WhileT · h=2" ++
  verdict 169 560 296 true (if ko then "검사 3회 · 본체 2회 · 높이 2" else "3 tests · 2 iterations · height 2") false ++
  panelCard 346 300 330 292 3 (if ko then formula "Ω" ++ "의 유도는 어디서 끝날까?"
    else "Where could " ++ formula "Ω" ++ " stop?") true ++
  labelAt 511 366 "Ω = while true do skip" ++
  badgePill 511 403 260 "σ ⊢ Ω ⇓ σ′    (WhileT)    h" "soft" "code" ++
  curvedArrow scope "M511 417 V440" ++
  badgePill 511 454 260 "σ ⊢ Ω ⇓ σ′    h′ &lt; h" "negative" "code bad" ++
  labelAt 511 493 (if ko then "같은 판단에 더 작은 유도가 필요하다" else "The same judgment needs a smaller tree") "label" ++
  labelAt 511 522 "h &gt; h′ &gt; h″ &gt; ⋯" "code bad" ++
  verdict 511 560 296 false (if ko then "유한한 유도 트리가 없다" else "No finite derivation tree") false

private def bigStepFlow (scope : String) (ko : Bool) : String :=
  let title := if ko then "순차 실행과 반복 유도" else "Sequencing and loop derivations"
  let desc := if ko then
    "첫 대입이 남긴 x 값 1을 읽어 y에 4를 쓴다. 아래 반복문은 두 번 실행한 뒤 종료한다. 반면 Ω는 같은 판단의 더 작은 유도를 끝없이 요구한다."
    else "The second assignment reads 1 and stores 4. The loop below exits after two iterations. For Ω the same judgment would need ever smaller derivations."
  diagram scope 596 title desc (sequencing scope ko ++ loopTrees scope ko) ++ loopTrace scope ko

def part1 : Registry := [("ch01-syntax", ch01SyntaxSvg), ("ch02-bigstep-flow", bigStepFlow)]

end Verso.Genre.Manual.Diagrams
