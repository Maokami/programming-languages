import PLBook.Diagrams.Style

namespace Verso.Genre.Manual.Diagrams

private def mathAt (x y : Nat) (value : String) : String :=
  labelAt x y (formula value) "label"

private def mathBox (x y width : Nat) (value : String) (tone := "soft") : String :=
  stateBox x y width 34 tone ++ mathAt x y value

private def contrastCard (title : String) : String :=
  panelCard 4 212 672 114 2 title true

private def stackFold (scope : String) (ko : Bool) : String :=
  let title := if ko then "두 경로가 같은 값을 스택에 얹는다" else "Two paths push the same value"
  let desc := if ko then
    "x가 8일 때 x+1의 컴파일 결과는 스택 위에 8과 1을 밀어 넣고 더한다. 원천에서 평가한 9를 바로 넣어도 같은 스택이다."
    else "With x equal to eight, compiled x+1 pushes eight and one, then adds. Direct source evaluation pushes nine onto the same initial stack."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 84 113 100 "[11]" ++ mathBox 596 113 116 "[9,11]" "positive" ++
    curvedArrow scope "M134 109 Q186 77 248 77" ++ curvedArrow scope "M432 77 Q494 77 538 109" ++
    curvedArrow scope "M134 117 Q186 151 210 151" ++ curvedArrow scope "M470 151 Q494 151 538 117" ++
    mathBox 340 77 184 "eval(x+1,σ) = 9" ++
    mathBox 340 151 260 "[load(x),push(1),plus]" ++
    contrastCard (if ko then "정리 A.1.2: 기존 스택은 보존된다" else "Theorem A.1.2: the incoming stack is preserved") ++
    verdict 175 283 270 true "eval(e,σ)::S" ++ verdict 505 283 270 false "[eval(e,σ)]")

private def branchExits (scope : String) (ko : Bool) : String :=
  let title := if ko then "조건식 코드의 두 출구" else "Two exits from compiled guard code"
  let desc := if ko then
    "정리 A.2.2에서 조건식의 값이 두 출구 중 하나를 고른다. 두 오프셋은 블록 끝을 기준으로 하고 스택과 상태는 그대로다."
    else "Theorem A.2.2 selects an exit according to the guard value. Both offsets are relative to the end of the block, and the stack and state are preserved."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 133 114 210 "⟨pc,S,σ⟩" ++ mathBox 547 78 210 "pc+|K|+d₁" "positive" ++
    mathBox 547 150 210 "pc+|K|+d₀" "positive" ++
    curvedArrow scope "M238 114 Q340 114 442 78" ++
    curvedArrow scope "M238 114 Q340 114 442 150" ++
    mathAt 339 74 "B(b,σ) = true" ++ mathAt 339 157 "B(b,σ) = false" ++
    mathAt 547 114 "S, σ" ++
    contrastCard (if ko then "출구 위치의 기준" else "The reference point for exit addresses") ++
    verdict 175 283 270 true "pc+|K|+d₁" ++ verdict 505 283 270 false "pc+d₁")

private def commandContract (scope : String) (ko : Bool) : String :=
  let title := if ko then "원천 실행과 명령 코드의 계약" else "Source execution and the compiled command contract"
  let desc := if ko then
    "정리 A.3.2는 종료 유도를 기계 경로로 옮긴다. 임의의 주변 코드에 놓인 블록을 실행하면 블록 끝에 도착하고 원천 최종 상태와 원래 스택을 얻는다."
    else "Theorem A.3.2 turns a terminating source derivation into a machine path. Embedded in arbitrary code, the block reaches its end with the source final state and the incoming stack."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 154 77 118 "σ" ++ mathBox 526 77 118 "σ′" ++
    curvedArrow scope "M213 77 H467" ++ mathAt 340 61 "σ ⊢ c ⇓ σ′" ++
    curvedArrow scope "M154 94 V143" ++ curvedArrow scope "M526 94 V143" ++
    mathBox 154 160 204 "⟨pc,S,σ⟩" ++ mathBox 526 160 246 "⟨pc+|ccom(c)|,S,σ′⟩" "positive" ++
    curvedArrow scope "M256 160 H403" ++ mathAt 330 135 "ccom(c)" ++
    contrastCard (if ko then "경로의 양 끝에서 비교할 것" else "What the endpoints guarantee") ++
    verdict 175 283 290 true (if ko then "같은 스택, 원천의 최종 상태" else "Same stack, source final state") false ++
    verdict 505 283 290 false (if ko then "원천 유도와 기계 걸음 수 일치" else "Match source and machine step counts") false)

private def abstractJoin (scope : String) (ko : Bool) : String :=
  let title := if ko then "추상 합류는 공통 항목을 남긴다" else "Abstract join retains common entries"
  let desc := if ko then
    "x가 7이라는 사실은 두 분기에서 공통이지만 z 값은 다르다. 합류는 x만 남기므로 실제 분기에서 얻지 못한 z 값도 허용한다."
    else "Both branches record x as seven but disagree on z. Joining retains only x, so the result allows z values produced by neither branch."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 160 82 240 "{x↦7,z↦0}" ++ mathBox 520 82 240 "{x↦7,z↦1}" ++
    curvedArrow scope "M160 99 Q160 151 242 151" ++ curvedArrow scope "M520 99 Q520 151 438 151" ++
    mathBox 340 151 196 "{x↦7}" "positive" ++ mathAt 340 108 "⊔" ++
    contrastCard (if ko then "보조정리 A.4.3: 구체화의 범위" else "Lemma A.4.3: what concretization allows") ++
    verdict 175 283 278 true (if ko then "두 분기의 모든 상태 포함" else "Includes both branch results") false ++
    verdict 505 283 278 false (if ko then "두 분기 결과만 포함" else "Includes only branch results") false)

private def constantPropagation (scope : String) (ko : Bool) : String :=
  let title := if ko then "알려진 값으로 치환하고 단순화" else "Substitute a known value and simplify"
  let desc := if ko then
    "추상 상태가 x를 4로 기록하면 x+3은 7로 바뀐다. 보조정리 A.5.2의 값 보존은 구체 상태가 그 기록을 만족할 때 적용된다."
    else "An abstract state recording x as four rewrites x+3 to seven. Lemma A.5.2 preserves the value when the concrete state satisfies that abstract state."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathAt 340 70 "A = {x↦4}" ++
    mathBox 130 129 160 "x+3" ++ mathBox 340 129 142 "4+3" ++
    mathBox 550 129 160 "7" "positive" ++
    curvedArrow scope "M210 129 H269" ++ curvedArrow scope "M411 129 H470" ++
    mathAt 340 172 "σ ∈ γ(A)" ++
    contrastCard (if ko then "보조정리 A.5.2: 언제 값이 보존되는가" else "Lemma A.5.2: when values are preserved") ++
    verdict 175 283 278 true "σ(x)=4 : 7 = 7" ++ verdict 505 283 278 false "σ(x)=5 : 8 = 7")

private def loopLiveness (scope : String) (ko : Bool) : String :=
  let title := if ko then "루프 머리에서 필요한 세 집합" else "Three requirements at a loop head"
  let desc := if ko then
    "머리 집합 H는 가드의 이름, 종료 뒤 관찰할 이름, 본체 실행 전 필요한 이름을 모두 담는다. 포함 방향을 뒤집으면 필요한 이름을 놓칠 수 있다."
    else "The head set H contains the guard variables, the observed exit variables and the names needed before executing the body. Reversing the stopping test can miss a required name."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 120 80 166 "FV(b)" ++ mathBox 340 80 166 "L" ++
    mathBox 560 80 166 "live(c,H)" ++
    curvedArrow scope "M120 97 Q120 144 244 144" ++ curvedArrow scope "M340 97 V127" ++
    curvedArrow scope "M560 97 Q560 144 436 144" ++
    mathBox 340 144 192 "F(H) ⊆ H" "positive" ++
    contrastCard (if ko then "정의 A.6.3: 반복의 정지 조건" else "Definition A.6.3: when iteration may stop") ++
    verdict 175 283 270 true "F(X) ⊆ X" ++ verdict 505 283 270 false "X ⊆ F(X)")

private def deadAssignment (scope : String) (ko : Bool) : String :=
  let title := if ko then "죽은 대입을 지워도 관찰값은 같다" else "Eliminating a dead write preserves the observation"
  let desc := if ko then
    "두 실행은 차례로 x에서 4, y에서 5, z에서 7에 동의한다. 마지막 x 대입을 지우면 최종 x는 달라지지만 관찰 집합의 z는 같다."
    else "Both runs agree on x equal to four, y equal to five, then z equal to seven. Dropping the final write to x changes the final x but preserves the observed z."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 114 92 158 "x = 4" ++ mathBox 340 92 158 "y = 5" ++ mathBox 566 92 158 "z = 7" ++
    curvedArrow scope "M193 92 H261" ++ curvedArrow scope "M419 92 H487" ++
    mathAt 227 66 "y:=x+1" ++ mathAt 453 66 "z:=y+2" ++
    mathBox 340 155 226 "x ∉ {z}" "positive" ++
    mathAt 150 155 "x:=w" ++ mathAt 530 155 "skip" ++
    curvedArrow scope "M192 155 H227" ++ curvedArrow scope "M453 155 H493" ++
    contrastCard (if ko then "정리 A.7.2: 최종 상태의 관찰" else "Theorem A.7.2: observations of final states") ++
    verdict 175 283 278 true "σ′|_L = σ′′′|_L" ++
    verdict 505 283 278 false "σ′ = σ′′′")

def appendixA : Registry := [
  ("app-a1-stack-fold", stackFold),
  ("app-a2-branch-exits", branchExits),
  ("app-a3-command-contract", commandContract),
  ("app-a4-abstract-join", abstractJoin),
  ("app-a5-constant-propagation", constantPropagation),
  ("app-a6-loop-liveness", loopLiveness),
  ("app-a7-dead-assignment", deadAssignment)]

end Verso.Genre.Manual.Diagrams
