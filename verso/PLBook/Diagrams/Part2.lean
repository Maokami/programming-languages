import PLBook.Diagrams.Style

namespace Verso.Genre.Manual.Diagrams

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

private def transitions (scope : String) (ko : Bool) : String :=
  panelCard 4 4 672 314 1 (if ko then "반환 상태에서는 연속의 맨 위 프레임이 다음 전이를 결정한다"
    else "In a Return state, the top continuation frame selects the next transition") ++
  labelAt 132 67 (if ko then "M-App · arg 쌓기" else "M-App · push arg") "good" ++
  curvedArrow scope "M76 112 V98 Q76 86 88 86 H176 Q188 86 188 98 V112" ++
  stateBox 132 146 184 68 "positive" ++
  labelAt 132 133 "Eval" "code key good" ++ labelAt 132 159 "⟨t, ρ, κ⟩" ++
  labeledArrow scope 224 456 154 162 "M-Var / M-Abs" ++
  stateBox 548 146 184 68 "positive" ++
  labelAt 548 133 "Return" "code key good" ++ labelAt 548 159 "⟨⟨w, κ⟩⟩" ++
  curvedArrow scope "M548 112 V86" ++
  labelAt 548 67 (formula "κ = halt" ++ (if ko then " · 최종 값 " else " · final value ") ++ formula "w") "good" ++
  curvedArrow scope "M494 180 V207 Q494 219 482 219 H198 Q186 219 186 207 V180" ++
  labelAt 340 202 (if ko then "M-Arg · arg를 fn으로 교체" else "M-Arg · replace arg with fn") "label" ++
  curvedArrow scope "M604 180 V253 Q604 265 592 265 H88 Q76 265 76 253 V180" ++
  labelAt 340 247 (if ko then "M-Call · fn을 꺼내고 " ++ formula "ρ′[x↦w₂]" ++ "에서 본체 평가"
    else "M-Call · pop fn and evaluate the body in " ++ formula "ρ′[x↦w₂]") "good" ++
  badgePill 340 292 366 "κ = arg(t₂, ρ) :: … :: halt" "soft" "code"

private def closure (scope : String) (ko : Bool) : String :=
  panelCard 4 332 672 266 2 (if ko then "f 2를 호출하면 본체는 어느 x를 읽을까?"
    else "Which x does the body read in f 2?") ++
  labelAt 340 396 "let x = 1 in let f = λy. x + y in let x = 99 in f 2" ++
  labelAt 172 431 (if ko then "정의할 때 저장한 환경" else "Environment saved at definition") "good" ++
  labelAt 508 431 (if ko then "호출자 환경을 쓰는 오해" else "Mistake: using the caller’s environment") "bad" ++
  stateBox 172 469 294 44 "positive" 22 ++
  labelAt 125 469 "⟨λy. x + y," ++ stateChip 233 469 110 "ρ′ = [x↦1]" ++ labelAt 297 469 "⟩" ++
  stateBox 508 469 294 44 "negative" 22 ++ labelAt 508 469 "ρ = [x↦99]" "code bad" ++
  edge "M340 420 V580" "divider" ++
  curvedArrow scope "M172 491 V514" ++
  labelAt 172 531 "M-Call · ρ′[y↦2]" "code good" ++
  edge "M508 491 V514" "divider" ++
  labelAt 508 531 ((if ko then "동적 유효 범위 · " else "Dynamic scope · ") ++ formula "ρ[y↦2]") "bad" ++
  verdict 172 568 204 true "1 + 2 = 3" ++ verdict 508 568 204 false "99 + 2 = 101"

private def cekMachine (scope : String) (ko : Bool) : String :=
  let title := if ko then "CEK 상태 전이와 정적 유효 범위" else "CEK transitions and static scoping"
  let desc := if ko then
    "평가한 값을 반환하면 연속에 따라 인자나 함수 본체를 평가하거나 종료한다. 함수는 정의할 때의 x 값 1을 써서 3을 돌려준다. 호출자의 99를 쓰면 오답 101이 나온다."
    else "The continuation selects the argument, the function body or the final result. Using the saved x of 1 gives 3. The caller’s 99 would give 101."
  diagram scope 602 title desc (transitions scope ko ++ closure scope ko) ++ cekTrace scope ko

def part2 : Registry := [("ch16-cek-machine", cekMachine)]

end Verso.Genre.Manual.Diagrams
