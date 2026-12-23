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

private def equation (x y : Nat) (value : String) : String :=
  labelAt x y (formula value) "label"

private def outcome (x y width : Nat) (ok : Bool) (message : String) : String :=
  let sign := if ok then "✓" else "✗"
  badgePill x y width (formula sign ++ " " ++ message)
    (if ok then "positive" else "negative") (if ok then "key good" else "key bad")

private def substitutionCapture (scope : String) (ko : Bool) : String :=
  diagram scope 222
    (if ko then "포획 회피 치환" else "Capture-avoiding substitution")
    (if ko then "예 14.7에서 바인더를 먼저 바꾸면 대입한 y가 자유롭게 남는다."
      else "In Example 14.7, renaming the binder first leaves the inserted y free.") (
    panelCard 4 4 672 78 1 (if ko then "예 14.7 · 자유 변수 대입" else "Example 14.7 · Insert a free variable") ++
    equation 340 62 "[x↦y](λy.x y)" ++
    curvedArrow scope "M340 82 V90 H171 V99" ++
    curvedArrow scope "M340 90 H509 V99" ++
    panelCard 4 99 330 119 2 (if ko then "그대로 치환" else "Substitute directly") true ++
    equation 169 157 "λy.y y" ++
    outcome 169 194 284 false (if ko then "대입한 변수가 포획됨" else "Inserted variable is captured") ++
    panelCard 346 99 330 119 2 (if ko then "먼저 이름 바꾸기" else "Rename the binder first") ++
    equation 511 157 "λz.x z  ⇒  λz.y z" ++
    outcome 511 194 284 true (if ko then "대입한 변수가 자유로움" else "Inserted variable stays free"))

private def evaluationStrategies (scope : String) (ko : Bool) : String :=
  diagram scope 234
    (if ko then "값 호출과 이름 호출" else "Call by value and call by name")
    (if ko then "정리 15.11의 항은 값 호출에서 반복하고 이름 호출에서 항등 함수에 도달한다."
      else "Theorem 15.11: the same term loops under call by value and reaches the identity under call by name.") (
    panelCard 4 4 672 78 1 (if ko then "정리 15.11 · 쓰이지 않는 인자" else "Theorem 15.11 · An unused operand") ++
    equation 340 62 "u = (λy.λz.z) Ω id" ++
    panelCard 4 94 330 136 2 (if ko then "값 호출 · 인자를 먼저 평가" else "Call by value · Evaluate operand first") true ++
    equation 169 146 "Ω → Ω" ++
    equation 169 174 "u → u" ++
    outcome 169 207 290 false (if ko then "값에 도달하지 못함" else "No value is reached") ++
    panelCard 346 94 330 136 2 (if ko then "이름 호출 · 미평가 인자 치환" else "Call by name · Substitute first") ++
    equation 511 146 "u →ₙ (λz.z) id" ++
    equation 511 174 "(λz.z) id →ₙ id" ++
    outcome 511 207 290 true (if ko then "쓰이지 않는 인자를 버림" else "The unused operand is discarded"))

private def arithmeticSafety (scope : String) (ko : Bool) : String :=
  diagram scope 224
    (if ko then "산술과 불리언의 타입 안전성" else "Type safety for arithmetic and booleans")
    (if ko then "정리 17.7과 17.8을 반복 적용하면 타입이 맞는 항에서 막힌 항에 도달할 수 없다."
      else "Progress and preservation ensure that evaluation of a well-typed term cannot reach a stuck term.") (
    panelCard 4 4 672 117 1 (if ko then "정리 17.9 · 진행과 보존" else "Theorem 17.9 · Progress and preservation") ++
    equation 169 66 "⊢ pred (succ 0) : Nat" ++
    equation 511 66 "⊢ 0 : Nat" ++
    labeledArrow scope 277 403 88 114 "E-PredSucc" ++
    labelAt 169 100 (if ko then "진행 · 한 걸음 가능" else "Progress · Can step") "label good" ++
    outcome 511 100 243 true (if ko then "보존 · 같은 타입의 값" else "Same type at the value") ++
    panelCard 4 133 672 87 2 (if ko then "예 17.2 · 막힌 항" else "Example 17.2 · A stuck term") true ++
    equation 177 193 "pred (succ false)" ++
    outcome 477 193 346 false
      ((if ko then "필요한 인자 타입은 " else "Expected operand type ") ++ formula "Nat"))

private def debruijnShifting (scope : String) (ko : Bool) : String :=
  diagram scope 227
    (if ko then "드 브루인 인덱스와 시프팅" else "De Bruijn indices and shifting")
    (if ko then "새 바인더 아래에서 기존 인덱스를 올려야 같은 문맥 항목을 가리킨다."
      else "Entering a new binder requires lifting the old index to keep its original referent.") (
    panelCard 4 4 672 84 1 (if ko then "인덱스는 가장 가까운 바인더부터 센다" else "Count indices from the nearest binder") ++
    equation 165 64 "0 ↦ n : Nat" ++
    labeledArrow scope 243 428 74 114 (formula "λ:Bool") ++
    equation 548 64 "0 ↦ b, 1 ↦ n" ++
    panelCard 4 100 330 123 2 (if ko then "새 바인더 아래로 치환 올리기" else "Lift substitution under the binder") ++
    equation 169 157 "↑0 = 1    λ:Bool. 1" ++
    outcome 169 199 286 true ((if ko then "기존 " else "Still refers to ") ++ formula "n" ++
      (if ko then "을 가리킴" else "")) ++
    panelCard 346 100 330 123 2 (if ko then "시프팅 누락" else "Omit the shift") true ++
    equation 511 157 "λ:Bool. 0" ++
    outcome 511 199 286 false ((if ko then "새 변수 " else "Refers to the new ") ++ formula "b" ++
      (if ko then "를 가리킴" else "")))

private def stlcSafety (scope : String) (ko : Bool) : String :=
  diagram scope 224
    (if ko then "함수의 진행과 보존" else "Progress and preservation for functions")
    (if ko then "함수 적용의 마지막 걸음은 인자를 치환하고 Nat 타입을 보존한다. true는 함수가 아니다."
      else "The last application step substitutes the argument and preserves Nat. A boolean cannot serve as the operator.") (
    panelCard 4 4 672 116 1 (if ko then "따름정리 19.10 · 함수 적용의 안전성" else "Corollary 19.10 · Safe function application") ++
    equation 162 64 "inc = λz:Nat. succ z" ++
    equation 489 64 "inc 0 → succ 0" ++
    outcome 162 100 268 true (if ko then "진행 · 함수와 인자가 값" else "Progress · Both are values") ++
    outcome 489 100 330 true ((if ko then "보존 · 치환 뒤에도 " else "Preservation · Still ") ++ formula "Nat") ++
    panelCard 4 132 672 88 2 (if ko then "함수가 아닌 연산자" else "An operator without a function type") true ++
    equation 175 192 "true 0" ++
    outcome 453 192 366 false ((if ko then "T-App의 함수 타입 전제가 성립하지 않음"
      else "T-App requires a function type")))

private def productsSums (scope : String) (ko : Bool) : String :=
  diagram scope 263
    (if ko then "곱의 투영과 합의 태그 분기" else "Project a product and branch on a sum")
    (if ko then "곱 값에는 두 필드가 있고, 합 값에는 태그가 하나 있다. T-Case는 양쪽 가지를 검사한다."
      else "A product value has both fields. A sum value has one tag, and T-Case checks both branches.") (
    panelCard 4 4 672 89 1 ((if ko then "곱 · 두 필드" else "Product · Both fields") ++ " · " ++ formula "Nat × Bool") ++
    equation 170 69 "{0, true}.1 → 0" ++
    equation 510 69 "{0, true}.2 → true" ++
    panelCard 4 105 672 154 2 ((if ko then "합 · 태그 두 가지" else "Sum · Two possible tags") ++
      " · " ++ formula "Nat + Bool") ++
    equation 169 163 "inl 0 as Nat + Bool" ++
    equation 511 163 "inr true as Nat + Bool" ++
    curvedArrow scope "M169 175 V185" ++
    curvedArrow scope "M511 175 V185" ++
    equation 169 200 "inl x ⇒ {x, iszero x}" ++
    equation 511 200 "inr y ⇒ {0, y}" ++
    outcome 169 237 287 true (if ko then "두 가지 모두 검사" else "Both branches checked") ++
    outcome 511 237 287 false ((formula "inr") ++
      (if ko then " 가지 누락 시 T-Case 실패" else " omitted: T-Case fails")))

private def fixPatterns (scope : String) (ko : Bool) : String :=
  diagram scope 358
    (if ko then "재귀의 펼침과 패턴 매칭의 완전성" else "Recursive unfolding and pattern exhaustiveness")
    (if ko then "E-FixBeta는 재귀 항을 대입한다. 리스트 패턴에는 Nil과 Cons가 모두 필요하다."
      else "E-FixBeta substitutes the recursive term. List patterns must cover both Nil and Cons.") (
    panelCard 4 4 672 145 1 (if ko then "E-FixBeta · 한 겹 펼치기" else "E-FixBeta · Unfold one layer") ++
    equation 155 72 "fix (λx:T₁.t₂)" ++
    curvedArrow scope "M240 72 H340" ++
    equation 500 72 "[x↦fix (λx:T₁.t₂)]t₂" ++
    labelAt 175 118 (if ko then "재귀 항을 본체에 대입" else "Substitute into the body") "label good" ++
    outcome 496 118 321 false (formula "Ω_T → Ω_T" ++ (if ko then " · 종료 보장 없음" else " · May run forever")) ++
    panelCard 4 161 672 193 2 (if ko then "리스트를 펼친 뒤 두 태그 검사"
      else "Unfold the list and check both tags") ++
    labelAt 130 220 (if ko then "생성자" else "Constructor") "label" ++
    labelAt 325 220 (if ko then "합의 태그" else "Sum tag") "label" ++
    labelAt 541 220 (if ko then "선택한 가지의 결과" else "Branch result") "label" ++
    stateBox 340 249 622 27 "soft" ++
    equation 130 249 "Nil" ++ equation 325 249 "inl u" ++ equation 541 249 "0" ++
    stateBox 340 282 622 27 "soft" ++
    equation 130 282 "Cons(n, xs)" ++ equation 325 282 "inr p" ++ equation 541 282 "p.1" ++
    outcome 169 325 270 true (if ko then "두 생성자를 모두 처리" else "Both constructors covered") ++
    outcome 505 325 302 false (formula "Cons(0, Nil)" ++
      (if ko then " · Cons 가지 누락의 증인" else " · Witness if Cons is omitted")))

def part2 : Registry := [
  ("ch14-substitution-capture", substitutionCapture),
  ("ch15-cbv-vs-cbn", evaluationStrategies),
  ("ch16-cek-machine", cekMachine),
  ("ch17-arithmetic-type-safety", arithmeticSafety),
  ("ch18-debruijn-shifting", debruijnShifting),
  ("ch19-stlc-type-safety", stlcSafety),
  ("ch20-products-sums", productsSums),
  ("ch21-fix-patterns", fixPatterns)]

end Verso.Genre.Manual.Diagrams
