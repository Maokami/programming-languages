import PLBook.Diagrams.Style

namespace Verso.Genre.Manual.Diagrams

private def mathAt (x y : Nat) (value : String) : String :=
  labelAt x y (formula value) "label"

private def mathBox (x y width : Nat) (value : String) (tone := "soft") : String :=
  stateBox x y width 34 tone ++ mathAt x y value

private def contrastCard (title : String) : String :=
  panelCard 4 212 672 114 2 title true

private def normalization (scope : String) (ko : Bool) : String :=
  let title := if ko then "환원 가능성에서 강정규화로" else "From reducibility to strong normalization"
  let desc := if ko then
    "기본 보조정리 30.13을 항등 치환에 적용하고 CR1로 강정규화를 얻는다. 비타입 항의 예는 강정규화만으로 적용을 처리할 수 없음을 보여 준다."
    else "Apply Lemma 30.13 with the identity substitution and use CR1. The untyped example shows why strong normalization alone does not handle application."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 112 94 172 "Γ ⊢ t : T" ++ mathBox 340 94 190 "γ(t) ∈ R_T" ++
    mathBox 570 94 150 "t ∈ SN" "positive" ++
    curvedArrow scope "M198 94 H245" ++ curvedArrow scope "M435 94 H495" ++
    mathAt 221 68 "30.13" ++ mathAt 465 68 "CR1" ++
    mathAt 340 134 "γ ⊨ Γ" ++
    labelAt 340 166 (if ko then "변수가 환원 가능하므로 항등 치환을 고를 수 있다"
      else "Variables are reducible, so choose the identity substitution") "good" ++
    contrastCard (if ko then "반례 30.1: 강정규화 항의 적용" else "Example 30.1: application of SN terms") ++
    verdict 175 283 232 true "δ = λx.x x ∈ SN" ++
    verdict 505 283 232 false "δ δ ∈ SN")

private def counterRepresentations (scope : String) (ko : Bool) : String :=
  let title := if ko then "두 카운터의 표현 독립성" else "Representation independence of two counters"
  let desc := if ko then
    "자연수와 쌍의 첫 성분을 대응시키면 시작과 증가가 관계를 보존하고 읽기는 같은 수를 낸다. 둘째 성분의 일치는 관계의 조건이 아니다."
    else "Relate the natural counter to the first component of the pair. Increment preserves that relation, and reading returns equal numbers regardless of the second component."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 140 91 138 "0" ++ mathBox 540 91 138 "(0,0)" ++
    mathBox 140 151 138 "1" ++ mathBox 540 151 138 "(1,1)" ++
    curvedArrow scope "M140 108 V134" ++ curvedArrow scope "M540 108 V134" ++
    edge "M209 91 H289 M391 91 H471 M209 151 H289 M391 151 H471" "divider" ++
    mathAt 340 91 "n ≈ (a,b)" ++ mathAt 340 121 "n = a" ++
    mathAt 340 151 "1 ≈ (1,1)" ++
    contrastCard (if ko then "따름정리 31.9: 클라이언트가 읽는 값" else "Corollary 31.9: what clients can read") ++
    verdict 175 283 290 true (if ko then "읽기는 모두 1" else "Both reads return 1") false ++
    verdict 505 283 290 false (if ko then "둘째 성분까지 비교" else "Compare the second component") false)

private def initialAlgebra (scope : String) (ko : Bool) : String :=
  let title := if ko then "시작 대수와 접기의 합성" else "Initial algebra and fold fusion"
  let desc := if ko then
    "트리 대수 E에서 A와 B로 가는 접기는 각각 유일하다. A에서 B로 가는 준동형을 접기 뒤에 합성하면 B로 가는 접기와 같다."
    else "There is a unique fold from the tree algebra E to each target algebra. Following the fold to A with a homomorphism to B gives the fold to B."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 340 77 90 "E" ++ mathBox 150 162 90 "A" ++
    mathBox 530 162 90 "B" "positive" ++
    curvedArrow scope "M295 80 L150 145" ++ curvedArrow scope "M385 80 L530 145" ++
    curvedArrow scope "M195 162 H485" ++
    mathAt 201 104 "h_A" ++ mathAt 479 104 "h_B" ++ mathAt 340 140 "φ" ++
    contrastCard (if ko then "보조정리 32.8: 융합에 필요한 가정" else "Lemma 32.8: the condition for fusion") ++
    mathAt 340 268 "φ ∘ h_A = h_B" ++
    verdict 175 302 278 true (if ko then "준동형" else "Homomorphism") false ++
    verdict 505 302 278 false (if ko then "임의의 함수" else "Arbitrary function") false)

private def scottInduction (scope : String) (ko : Bool) : String :=
  let title := if ko then "근사 사슬과 Scott 귀납" else "Approximation chain and Scott induction"
  let desc := if ko then
    "연속 함수 f의 반복은 밑에서 시작한다. 허용 가능한 성질이 각 단계에서 보존되면 사슬의 최소 상계인 최소 고정점에서도 성립한다."
    else "Iteration of a continuous f starts at bottom. An admissible property preserved by f holds at the least upper bound, which is the least fixed point."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 100 86 110 "⊥" ++ mathBox 255 86 118 "f(⊥)" ++
    mathBox 415 86 124 "f²(⊥)" ++ mathAt 570 86 "⋯" ++
    curvedArrow scope "M155 86 H196" ++ curvedArrow scope "M314 86 H353" ++
    curvedArrow scope "M477 86 H545" ++
    edge "M28 120 H652" "divider" ++
    mathAt 174 159 "P(⊥),   P(d) ⇒ P(f(d))" ++
    mathBox 487 159 276 "⊔ₙ fⁿ(⊥) = lfp(f)" "positive" ++
    contrastCard (if ko then "정리 33.10: 극한으로 넘기기" else "Theorem 33.10: passing to the limit") ++
    verdict 175 283 272 true (if ko then "사슬의 최소 상계에도 성립" else "Closed under chain suprema") false ++
    verdict 505 283 272 false (if ko then "유한 단계만 확인" else "Check finite stages alone") false)

private def pcfSoundness (scope : String) (ko : Bool) : String :=
  let title := if ko then "PCF 평가와 의미의 일치" else "PCF evaluation preserves meaning"
  let desc := if ko then
    "정리 34.11은 닫힌 타입 있는 항의 평가 결과가 같은 의미를 가진다고 말한다. 함수 타입에서는 같은 의미를 가진 값이 서로 다른 구문일 수 있다."
    else "Theorem 34.11 sends every evaluation of a closed typed term to equality of meanings. At function types, different values can have the same meaning."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 145 79 130 "t" ++ mathBox 535 79 130 "v" ++
    curvedArrow scope "M210 79 H470" ++ mathAt 340 61 "t ⇓ v" ++
    curvedArrow scope "M145 96 V144" ++ curvedArrow scope "M535 96 V144" ++
    mathBox 145 161 130 "⟦t⟧" ++ mathBox 535 161 130 "⟦v⟧" ++
    stateBox 340 161 192 34 "positive" ++ mathAt 340 161 "⟦t⟧ = ⟦v⟧" ++
    contrastCard (if ko then "예 34.13: 함수 타입에서 역방향" else "Example 34.13: the converse at function types") ++
    verdict 340 283 530 false (if ko then "같은 의미만으로 같은 함수 값으로 평가된다고 결론" else
      "Equal meanings imply evaluation to the same function value") false)

private def formalApproximation (scope : String) (ko : Bool) : String :=
  let title := if ko then "형식 근사: 함수와 인자의 관계" else "Formal approximation tests functions on related inputs"
  let desc := if ko then
    "정의 35.6의 화살표 절은 모든 관계된 인자 쌍을 검사한다. 항상 1인 함수와 항등 항은 인자 2에서 서로 다른 결과를 내므로 관계되지 않는다."
    else "The arrow clause tests every related input pair. The constant-one function and the identity term fail on input two, where they produce different results."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 160 92 166 "f ◁_(T→S) t" ++ mathBox 520 92 166 "d ◁_T u" ++
    curvedArrow scope "M160 109 Q160 152 235 152" ++
    curvedArrow scope "M520 109 Q520 152 445 152" ++
    mathBox 340 152 210 "f(d) ◁_S t u" "positive" ++
    contrastCard (if ko then "예 35.7: 인자 하나로 관계 반박" else "Example 35.7: one input refutes the relation") ++
    verdict 175 283 280 true "2 ◁_Nat 2̅" ++ verdict 505 283 280 false "1 ◁_Nat I 2̅")

private def adequacyFixedPoint (scope : String) (ko : Bool) : String :=
  let title := if ko then "고정점 경우: 오른쪽 항을 고정한다" else "The fixed-point case keeps the term fixed"
  let desc := if ko then
    "정리 36.6의 T-Fix 경우에서 화살표 절을 적용한다. B-Fix로 얻은 평가 포함을 보조정리 35.9에 써서 고정된 항에 대한 관계를 보존하고, Scott 귀납으로 최소 고정점을 얻는다."
    else "In the T-Fix case of Theorem 36.6, apply the arrow clause. Lemma 35.9 uses the evaluation implication given by B-Fix to preserve the relation for the fixed term. Scott induction gives the least fixed point."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 106 94 162 "d ◁_T w" ++ mathBox 340 94 188 "f(d) ◁_T h w" ++
    mathBox 574 94 162 "f(d) ◁_T w" "positive" ++
    curvedArrow scope "M187 94 H246" ++ curvedArrow scope "M434 94 H493" ++
    mathAt 216 64 "f ◁_(T→T) h" ++
    labelAt 464 64 (if ko then "보조정리 35.9" else "Lemma 35.9") "label" ++
    mathAt 132 132 "w = fix h" ++
    mathAt 464 132 "B-Fix · h w ⇓ v ⇒ w ⇓ v" ++
    stateBox 340 166 216 32 "positive" ++
    mathAt 340 166 "lfp(f) ◁_T w" ++
    contrastCard (if ko then "보조정리 36.4: 허용 가능성의 범위" else "Lemma 36.4: the scope of admissibility") ++
    verdict 175 283 285 true (if ko then "같은 항에 대한 사슬" else "Chain for a fixed term") false ++
    verdict 505 283 285 false (if ko then "단계마다 다른 항" else "Change the term at each stage") false)

private def fullAbstraction (scope : String) (ko : Bool) : String :=
  let title := if ko then "문맥 동치와 완전 추상화" else "Contextual equivalence and full abstraction"
  let desc := if ko then
    "정리 37.9는 의미의 같음에서 문맥 동치를 얻는다. 정리 37.11의 두 항은 PCF 문맥으로 구별할 수 없지만 의미 영역에서 병렬 논리합을 넣으면 구별된다."
    else "Theorem 37.9 implies contextual equivalence from equal meanings. The two terms in Theorem 37.11 are contextually equivalent but differ when their meanings are applied to parallel or."
  diagram scope 330 title desc (
    panelCard 4 4 672 196 1 title ++
    mathBox 155 105 208 "⟦t⟧ = ⟦t′⟧" ++ mathBox 525 105 208 "t ≅ t′" "positive" ++
    curvedArrow scope "M259 105 H421" ++ mathAt 340 80 "37.9" ++
    edge "M525 125 V150 H155 V125" "divider" ++
    verdict 340 170 248 false (if ko then "역방향은 성립하지 않음" else "Converse fails") false ++
    contrastCard (if ko then "정리 37.11: 병렬 논리합으로 구별" else "Theorem 37.11: parallel or distinguishes") ++
    mathBox 175 283 240 "T₀ ≅ T₁" "positive" ++
    mathBox 505 283 240 "⟦T₀⟧(por) ≠ ⟦T₁⟧(por)" "negative")

def part3 : Registry := [
  ("ch30-logical-relations", normalization),
  ("ch31-counter-representations", counterRepresentations),
  ("ch32-initial-algebra", initialAlgebra),
  ("ch33-scott-induction", scottInduction),
  ("ch34-pcf-soundness", pcfSoundness),
  ("ch35-formal-approximation", formalApproximation),
  ("ch36-adequacy-fixed-point", adequacyFixedPoint),
  ("ch37-full-abstraction", fullAbstraction)]

end Verso.Genre.Manual.Diagrams
