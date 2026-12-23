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

/-- Formula nodes and arrow paths share the v2 grid and figure-local marker. -/
private def formulaChip (x y width : Nat) (value : String) (tone := "soft") : String :=
  badgePill x y width value tone "formula"

private def prose (x y : Nat) (value : String) : String :=
  labelAt x y value "label"

private def mathLine (x y : Nat) (value : String) : String :=
  labelAt x y value "formula"

private def ch03Determinism (scope : String) (ko : Bool) : String :=
  let title := if ko then "두 큰걸음 유도의 결정성" else "Determinacy of two big-step derivations"
  let desc := if ko then "첫 명령의 유도에 귀납 가설을 적용하면 중간 상태가 일치한다. 반복문의 재귀 전제는 구문이 아니라 유도 높이가 줄어든다."
    else "Apply the induction hypothesis to the first command's derivations to identify the intermediate states. The recursive while premise decreases derivation height."
  diagram scope 398 title desc (
    panelCard 4 4 672 218 1 (if ko then "정리 3.7 · 순차 합성 유도를 비교하기" else "Theorem 3.7 · Compare sequence derivations") ++
    mathLine 170 74 "D₁: σ ⊢ c₁ ⇓ σ₁" ++ mathLine 500 74 "D₂: σ₁ ⊢ c₂ ⇓ σ′" ++
    mathLine 170 107 "E₁: σ ⊢ c₁ ⇓ σ₂" ++ mathLine 500 107 "E₂: σ₂ ⊢ c₂ ⇓ σ″" ++
    curvedArrow scope "M170 122 V143" ++ curvedArrow scope "M500 122 V143" ++
    verdict 170 157 188 true "σ₁ = σ₂" ++ verdict 500 157 188 true "σ′ = σ″" ++
    curvedArrow scope "M264 157 H406" ++
    prose 340 198 (if ko then "첫 귀납 가설로 중간 상태를 맞춘 뒤 둘째 귀납 가설을 적용한다." else "Match the intermediate states before applying the second hypothesis.") ++
    panelCard 4 234 672 160 2 (if ko then "예제 3.6 · 명령 구문에 대한 귀납" else "Example 3.6 · Induction on command syntax") true ++
    formulaChip 170 306 246 "σ₁ ⊢ W ⇓ σ′" ++ formulaChip 500 306 246 "σ ⊢ W ⇓ σ′" ++
    curvedArrow scope "M293 306 H377" ++
    verdict 340 363 530 false (if ko then "재귀 전제에도 같은 while 명령이 나온다." else "The recursive premise has the same while command.") false)

private def ch04SmallstepPaths (scope : String) (ko : Bool) : String :=
  let title := if ko then "종료하는 경로와 무한 경로" else "Terminating and infinite paths"
  let desc := if ko then "대입은 skip에 도달한다. 참인 가드의 반복은 반복 진입과 skip 제거를 번갈아 한다."
    else "An assignment reaches skip. A true skip loop alternates iteration and skip-discard forever."
  diagram scope 340 title desc (
    panelCard 4 4 672 132 1 (if ko then "유한 경로 · 대입 한 걸음" else "Finite path · One assignment step") ++
    formulaChip 162 91 204 "⟨x := 1, σ⟩" ++
    curvedArrow scope "M264 91 H400" ++ verdict 526 91 252 true "⟨skip, σ[x↦1]⟩" ++
    panelCard 4 148 672 188 2 (if ko then "예제 4.16 · 끝없이 되풀이되는 두 걸음" else "Example 4.16 · Two steps repeated forever") true ++
    mathLine 340 211 "Ω = while true do skip" ++
    formulaChip 162 259 204 "⟨Ω, σ⟩" ++ formulaChip 518 259 204 "⟨skip; Ω, σ⟩" ++
    curvedArrow scope "M264 253 Q340 225 416 253" ++
    curvedArrow scope "M416 265 Q340 293 264 265" ++
    verdict 340 309 400 false (if ko then "어느 구성도 종료 형식이 아니다." else "Neither configuration is terminal.") false)

private def ch05BigVsSmall (scope : String) (ko : Bool) : String :=
  let title := if ko then "작은걸음 경로를 순차 합성으로 올리기" else "Lifting a small-step path through a sequence"
  let desc := if ko then "첫 명령의 경로를 접미 명령 앞으로 올리고 skip을 제거한다. 큰걸음 유도와 종료 경로는 같은 최종 상태를 갖는다."
    else "Lift the first command's path before the suffix, then discard skip. The big-step derivation and terminating path reach the same state."
  diagram scope 358 title desc (
    panelCard 4 4 672 178 1 (if ko then "보조정리 5.6–5.7 · 접미 명령을 보존한 경로" else "Lemmas 5.6–5.7 · Keep the suffix during the prefix path") ++
    mathLine 340 72 "⟨c₁, σ⟩ ⟶* ⟨skip, σ₁⟩" ++
    curvedArrow scope "M340 88 V107" ++
    mathLine 340 125 "⟨c₁; c₂, σ⟩ ⟶* ⟨skip; c₂, σ₁⟩ ⟶ ⟨c₂, σ₁⟩" ++
    prose 340 156 (if ko then "마지막 한 걸음에서만 skip을 제거한다." else "Only the final step discards skip.") ++
    panelCard 4 194 672 160 2 (if ko then "정리 5.8 · 종료한 실행의 두 표현" else "Theorem 5.8 · Two views of a terminating run") ++
    formulaChip 145 263 212 "σ ⊢ c ⇓ σ′" ++ formulaChip 510 263 270 "⟨c, σ⟩ ⟶* ⟨skip, σ′⟩" ++
    mathLine 309 263 "⇔" ++
    verdict 340 323 340 true (if ko then "같은 최종 상태" else "Same final state") false)

private def ch06ContextualEquiv (scope : String) (ko : Bool) : String :=
  let title := if ko then "접미 문맥이 관찰하는 상태" else "The state observed by a suffix context"
  let desc := if ko then "전체 상태에 대해 동치라면 접미 명령 앞에서 교체할 수 있다. x만 관찰하면 숨겨졌던 y의 차이가 대입 후 x에 나타난다."
    else "Equivalence on entire states permits replacement before a suffix. Observing only x initially hides the difference in y that assignment exposes."
  diagram scope 366 title desc (
    panelCard 4 4 672 132 1 (if ko then "보조정리 6.9 · 전체 상태를 관찰하면" else "Lemma 6.9 · Observe the whole state") ++
    verdict 340 88 420 true "c ≡ d ⇒ (c; a) ≡ (d; a)" ++
    panelCard 4 148 672 214 2 (if ko then "관찰을 x로 좁히면 접미 명령이 차이를 드러낸다" else "A suffix exposes what observing x alone hides") true ++
    mathLine 340 212 "C[·] = · ; x := y" ++
    formulaChip 130 254 180 "y := 1" ++ formulaChip 130 296 180 "y := 2" ++
    curvedArrow scope "M220 254 H457" ++ curvedArrow scope "M220 296 H457" ++
    formulaChip 535 254 156 "x = 1" "negative" ++ formulaChip 535 296 156 "x = 2" "negative" ++
    verdict 340 335 340 false (if ko then "접미 문맥에서 관찰값이 다르다." else "The context distinguishes the results.") false)

private def ch07DomainCpo (scope : String) (ko : Bool) : String :=
  let title := if ko then "평탄한 정보 순서와 최소 상계" else "Flat information order and least upper bounds"
  let desc := if ko then "바닥은 모든 상태 아래에 있고 서로 다른 상태는 비교할 수 없다. 증가 사슬과 증가하지 않는 수열을 대조한다."
    else "Bottom lies below every state. Distinct states are incomparable, so an increasing sequence cannot switch between them."
  diagram scope 376 title desc (
    panelCard 4 4 672 150 1 (if ko then "결과의 정보 순서" else "Information order on outcomes") ++
    formulaChip 204 71 100 "σ′" ++ formulaChip 476 71 100 "σ″" ++
    formulaChip 340 127 120 "⊥ ∈ Σ⊥" "positive" ++
    curvedArrow scope "M294 113 L224 85" ++ curvedArrow scope "M386 113 L456 85" ++
    panelCard 4 166 672 206 2 (if ko then "예제 7.16 · 한 번 얻은 결과가 유지되는가?" else "Example 7.16 · Does the result remain known?") ++
    verdict 340 233 410 true "⊥ ⊑ ⊥ ⊑ σ′ ⊑ σ′ ⊑ ⋯" ++
    prose 340 264 (if ko then "최소 상계는 처음 알려진 상태다." else "The least upper bound is the first known state.") ++
    verdict 340 306 410 false "σ′ ⊑ σ″    (σ′ ≠ σ″)" ++
    prose 340 337 (if ko then "서로 다른 상태 사이에는 정보 순서가 없다." else "Distinct states are incomparable."))

private def ch08DenotationalImp (scope : String) (ko : Bool) : String :=
  let title := if ko then "상태 변환기의 합성과 반복 근사" else "Composing state transformers and approximating a loop"
  let desc := if ko then "앞 명령의 결과에 뒤 명령의 엄격 확장을 적용한다. 반복문의 의미는 펼침 연산자로 만든 증가 근사들의 최소 상계다."
    else "Pass the first result to the strict extension of the second transformer. The loop meaning is the least upper bound of its unfolding stages."
  diagram scope 362 title desc (
    panelCard 4 4 672 132 1 (if ko then "순차 합성 · 앞 명령의 결과를 넘긴다" else "Sequencing · Pass along the first result") ++
    formulaChip 102 96 116 "σ" ++ formulaChip 340 96 148 "f_c₁(σ)" ++ formulaChip 576 96 140 "f_c₁;c₂(σ)" ++
    labeledArrow scope 160 266 96 64 (formula "f_c₁") ++ labeledArrow scope 414 506 96 72 (formula "f_c₂†") ++
    panelCard 4 148 672 210 2 (if ko then "정리 8.13 · 펼침 단계의 최소 상계" else "Theorem 8.13 · Least upper bound of the unfoldings") ++
    formulaChip 100 251 116 "w₀" ++ formulaChip 260 251 116 "w₁" ++ formulaChip 420 251 116 "w₂" ++
    formulaChip 580 251 116 "⋯" ++
    labeledArrow scope 158 202 251 34 (formula "F") ++ labeledArrow scope 318 362 251 34 (formula "F") ++
    labeledArrow scope 478 522 251 34 (formula "F") ++
    mathLine 340 295 "w₀(σ) = ⊥     wₙ₊₁ = F(wₙ)" ++
    verdict 340 329 330 true "f_W = lub(w₀, w₁, w₂, …)")

private def ch09OperationalDenotational (scope : String) (ko : Bool) : String :=
  let title := if ko then "실행과 표시 의미의 대응" else "Operational and denotational correspondence"
  let desc := if ko then "종료 유도의 최종 상태가 표시 의미의 결과와 일치한다. 발산에는 유한 종료 유도가 없으며 표시 결과는 바닥이다."
    else "A terminating derivation and the denotation give the same final state. Divergence has no finite terminating derivation and denotes bottom."
  diagram scope 354 title desc (
    panelCard 4 4 672 180 1 (if ko then "정리 9.6 · 종료 결과를 두 방식으로 읽기" else "Theorem 9.6 · Two ways to obtain the final state") ++
    formulaChip 145 86 220 "σ ⊢ c ⇓ σ′" "positive" ++ formulaChip 535 86 220 "f_c(σ) = σ′" "positive" ++
    mathLine 340 86 "⇔" ++
    curvedArrow scope "M145 102 L276 139" ++ curvedArrow scope "M535 102 L404 139" ++
    verdict 340 148 128 true "σ′ ∈ Σ" ++
    panelCard 4 196 672 154 2 (if ko then "따름정리 9.7 · 종료 결과가 없을 때" else "Corollary 9.7 · When there is no final state") true ++
    prose 162 272 (if ko then "유한 종료 유도 없음" else "No finite terminating derivation") ++
    mathLine 340 272 "⇔" ++ formulaChip 530 272 204 "f_c(σ) = ⊥" "negative" ++
    verdict 340 319 250 false (if ko then "바닥은 상태가 아니다." else "Bottom is outside the state set.") false)

private def ch10HoareTriples (scope : String) (ko : Bool) : String :=
  let title := if ko then "Hoare 삼중항과 대입의 역방향 치환" else "Hoare triples and backward assignment substitution"
  let desc := if ko then "종료하는 실행에서 사후 조건을 보장하려면 사후 조건의 x 자리에 대입식을 넣어 사전 조건을 얻는다."
    else "To guarantee the postcondition of a terminating assignment, substitute the right-hand expression for x in the postcondition."
  diagram scope 374 title desc (
    panelCard 4 4 672 188 1 (if ko then "정리 10.10 · 사후 조건에서 사전 조건으로" else "Theorem 10.10 · From postcondition to precondition") ++
    mathLine 340 69 "⊨ {Q[e/x]} x := e {Q}" ++
    verdict 126 117 200 true "x + 3 = 8" ++ formulaChip 555 117 166 "x = 8" ++
    labeledArrow scope 472 226 125 96 (formula "Q[e/x]") ++
    prose 340 165 (if ko then "사전 조건이 성립하면 종료 상태에서 사후 조건이 성립한다." else "If the precondition holds, a terminating run satisfies the postcondition.") ++
    panelCard 4 204 672 166 2 (if ko then "사전 조건에 같은 치환을 하면?" else "What if we apply the same substitution to the precondition?") true ++
    formulaChip 126 286 176 "x = 5" ++ verdict 550 286 190 false "x + 3 = 5" ++
    labeledArrow scope 214 455 293 110 (formula "[x + 3/x]") ++
    prose 340 341 (if ko then "대입 뒤의 실제 값은 8이다." else "The actual value after the assignment is 8."))

private def ch11LoopInvariant (scope : String) (ko : Bool) : String :=
  let title := if ko then "루프 불변식의 보존과 탈출" else "Preserving and exiting with a loop invariant"
  let desc := if ko then "가드가 참이면 본체가 불변식을 보존하고 가드가 거짓이면 불변식과 가드의 부정으로 사후 조건을 증명한다."
    else "The body preserves the invariant under a true guard. At exit the invariant and the false guard must entail the postcondition."
  diagram scope 356 title desc (
    panelCard 4 4 672 160 1 (if ko then "H-while · 보존과 탈출" else "H-while · Preservation and exit") ++
    formulaChip 113 106 128 "I" ++ formulaChip 340 106 160 "I ∧ T_b" ++ verdict 565 106 160 true "I ∧ F_b" ++
    curvedArrow scope "M177 106 H260" ++
    curvedArrow scope "M177 112 Q250 157 450 144 Q485 140 499 120" ++
    curvedArrow scope "M340 92 C340 58 113 58 113 92" ++
    panelCard 4 176 672 176 2 (if ko then "연습문제 11.1 · 탈출 조건에 필요한 상계" else "Exercise 11.1 · The exit condition needs an upper bound") true ++
    mathLine 340 239 "b: i &lt; n     Q: 2a = n(n + 1)" ++
    verdict 340 279 490 true "2a = i(i + 1) ∧ i ≤ n ∧ F_b ⇒ Q" ++
    verdict 340 321 490 false "2a = i(i + 1) ∧ F_b ⇏ Q")

private def ch12VcgWlp (scope : String) (ko : Bool) : String :=
  let title := if ko then "최약 사전 조건을 뒤에서부터 계산하기" else "Computing weakest preconditions backwards"
  let desc := if ko then "루프 없는 순차 합성은 뒤 명령부터 계산한다. wlp는 부분 정확성을 검사하고 wp에는 종료 요구도 포함된다."
    else "For a loop-free sequence, compute the suffix first. The wlp tests partial correctness, while wp also requires termination."
  diagram scope 356 title desc (
    panelCard 4 4 672 180 1 (if ko then "예제 12.12 · 뒤에서 앞으로 계산" else "Example 12.12 · Calculate from right to left") ++
    formulaChip 110 92 150 "T(c₁; c₂, Q)" ++ formulaChip 345 92 160 "T(c₂, Q)" ++ formulaChip 574 92 100 "Q" ++
    labeledArrow scope 265 185 95 56 (formula "c₁") ++ labeledArrow scope 524 425 95 56 (formula "c₂") ++
    verdict 340 148 430 true "P ⇒ wlp(c₁; c₂, Q)" ++
    panelCard 4 196 672 156 2 (if ko then "보조정리 12.11 · 종료 요구를 더하기" else "Lemma 12.11 · Add the termination requirement") ++
    mathLine 340 260 "wp(c,Q)(σ) ⇔ wlp(c,Q)(σ) ∧ (∃σ′, σ ⊢ c ⇓ σ′)" ++
    verdict 340 314 492 false (if ko then "발산하는 입력은 wp를 만족하지 않는다." else "A diverging input cannot satisfy wp.") false)

private def ch13HoareSoundComplete (scope : String) (ko : Bool) : String :=
  let title := if ko then "Hoare 논리의 건전성과 상대적 완전성" else "Soundness and relative completeness of Hoare logic"
  let desc := if ko then "건전성은 유도로부터 타당성을 얻는다. 역방향은 wlp를 표현할 수 있는 단언 언어와 타당한 함의를 판정하는 오라클을 전제한다."
    else "Soundness takes derivations to validity. The reverse direction assumes expressive assertions and access to valid implications."
  diagram scope 352 title desc (
    panelCard 4 4 672 134 1 (if ko then "정리 13.5 · 건전성" else "Theorem 13.5 · Soundness") ++
    formulaChip 144 93 208 "⊢H {P} c {Q}" ++ curvedArrow scope "M248 93 H415" ++
    verdict 533 93 236 true "⊨ {P} c {Q}" ++
    panelCard 4 150 672 198 2 (if ko then "12.7절 · 상대적 완전성" else "Section 12.7 · Relative completeness") ++
    formulaChip 144 220 208 "⊢H {P} c {Q}" ++ curvedArrow scope "M415 220 H248" ++
    formulaChip 533 220 236 "⊨ {P} c {Q}" ++
    prose 340 267 (if ko then "wlp를 단언으로 표현하고 타당한 함의를 이용할 수 있어야 한다."
      else "Requires expressible wlp and access to valid implications.") ++
    verdict 340 314 490 false (if ko then "표현 가능성을 가정하지 않으면 역방향을 보장할 수 없다."
      else "Dropping expressibility loses the guarantee.") false)

def part1 : Registry :=
  [("ch01-syntax", ch01SyntaxSvg),
   ("ch02-bigstep-flow", bigStepFlow),
   ("ch03-determinism", ch03Determinism),
   ("ch04-smallstep-paths", ch04SmallstepPaths),
   ("ch05-big-vs-small", ch05BigVsSmall),
   ("ch06-contextual-equiv", ch06ContextualEquiv),
   ("ch07-information-order", ch07DomainCpo),
   ("ch08-denotational-imp", ch08DenotationalImp),
   ("ch09-operational-denotational", ch09OperationalDenotational),
   ("ch10-hoare-triples", ch10HoareTriples),
   ("ch11-loop-invariant", ch11LoopInvariant),
   ("ch12-weakest-preconditions", ch12VcgWlp),
   ("ch13-hoare-sound-complete", ch13HoareSoundComplete)]

end Verso.Genre.Manual.Diagrams
