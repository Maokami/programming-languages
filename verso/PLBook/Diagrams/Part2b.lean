import PLBook.Diagrams.Style

namespace Verso.Genre.Manual.Diagrams.Part2b

private def localize (ko : Bool) (en kr : String) : String :=
  if ko then kr else en

private def captionAt (x y : Nat) (value : String) : String :=
  labelAt x y value "label"

private def expression (x y : Nat) (value : String) : String :=
  labelAt x y value "formula"

private def node (x y width : Nat) (value : String) (tone := "soft") : String :=
  stateBox x y width 32 tone ++ expression x y value

private def down (scope : String) (x top bottom : Nat) : String :=
  curvedArrow scope s!"M{x} {top} V{bottom}"

private def cards (height : Nat) (left right : String) (warning := true) : String :=
  panelCard 14 8 320 height 1 left ++ panelCard 346 8 320 height 2 right warning

-- A narrow browser print preview needs larger text than the physical A4 layout.
private def figure (scope : String) (height : Nat) (title desc body : String) : String :=
  diagram scope height title desc
    ("<style>@media print and (max-width:480px){.dv2 .part2b-body text{font-size:18.5px}}</style>" ++
     "<g class=\"part2b-body\">" ++ body ++ "</g>")

private def bidirectional (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 350 (tr "Two directions of type information" "타입 정보의 두 방향")
    (tr "Synthesis produces a type from a term. Checking an abstraction passes its expected domain type into the body. Unification can infer a type for the bare abstraction."
        "합성은 항에서 타입을 얻는다. 추상화를 검사할 때는 기대 함수 타입의 정의역을 몸체에 전달한다. 단일화로는 주석 없는 추상화의 타입을 추론할 수 있다.")
    (cards 230 (tr "Synthesis" "합성") (tr "Checking" "검사") false ++
     node 174 179 284 "x:A ∈ Γ" ++
     curvedArrow scope "M174 163 V126" ++
     captionAt 235 145 (tr "Variable" "변수 규칙") ++
     node 174 110 284 "Γ ⊢ x ⇒ A" "positive" ++
     expression 174 67 "Γ ⊢ t ⇒ T" ++
     node 506 83 284 "Γ ⊢ λx.t ⇐ A → B" ++
     down scope 506 99 144 ++
     captionAt 575 121 (tr "Abstraction" "추상화 규칙") ++
     node 506 160 284 "Γ, x:A ⊢ t ⇐ B" "positive" ++
     verdict 174 213 284 false (tr "Abstraction cannot synthesize" "추상화의 합성 규칙 없음") false ++
     verdict 506 213 284 true (tr "No parameter annotation" "매개변수 주석 없이 검사") false ++
     stateBox 340 294 652 92 "soft" ++
     captionAt 340 264 (tr "Constraint inference can infer the identity independently" "제약 추론으로 항등 함수의 타입을 별도로 추론") ++
     expression 340 292 "unify({X=Y}) = [X ↦ Y]" ++
     expression 340 320 "λx.x : X → X")

private def letPolymorphism (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 294 (tr "One let scheme, two instances" "한 let 스킴의 두 인스턴스")
    (tr "Generalize the identity and instantiate each use independently. Applying this to an allocated reference would give incompatible views of the same cell."
        "항등 함수를 일반화하고 사용처마다 독립적으로 인스턴스화한다. 할당된 참조에 같은 방식을 적용하면 한 셀에 서로 다른 타입을 부여하게 된다.")
    (cards 278 (tr "Generalize a value" "값을 일반화") (tr "Value restriction" "값 제한") ++
     node 174 75 284 "let id = λx.x" ++
     down scope 174 91 121 ++
     captionAt 236 106 "T-LetGen" ++
     node 174 137 284 "∀X.X → X" "positive" ++
     curvedArrow scope "M174 153 V180 H100 V208" ++
     curvedArrow scope "M174 180 H248 V208" ++
     captionAt 174 194 "T-VarInst" ++
     node 100 224 132 "id 0 : Nat" ++
     node 248 224 132 "id true : Bool" ++
     verdict 174 260 284 true (tr "Independent instances" "독립적인 인스턴스") false ++
     node 506 75 284 "let r = ref (λx.x)" ++
     down scope 506 91 121 ++
     captionAt 578 107 (tr "One cell" "셀 하나") ++
     node 506 137 284 "r := f" ++
     expression 506 165 "f : Nat → Nat" ++
     node 506 210 284 "!r : Bool → Bool" "negative" ++
     verdict 506 260 284 false (tr "Generalizing the cell is unsound" "셀을 일반화하면 건전성 실패") false)

private def variance (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 288 (tr "The function subtyping contract" "함수 서브타이핑의 계약")
    (tr "The promised argument type is a subtype of the accepted argument type. Reversing that premise admits a stuck projection."
        "약속한 인자 타입은 함수가 받을 수 있는 인자 타입의 하위 타입이다. 이 전제를 뒤집으면 멈춘 투영을 허용하게 된다.")
    ("<g class=\"s-arrow\">" ++
     panelCard 14 8 320 272 1 "S-Arrow" ++
     node 174 81 284 "S₁ → S₂" ++
     node 174 173 284 "T₁ → T₂" ++
     curvedArrow scope "M67 157 V97" ++
     down scope 281 97 157 ++
     expression 115 126 "T₁ &lt;: S₁" ++
     expression 233 126 "S₂ &lt;: T₂" ++
     captionAt 100 205 (tr "Contravariant" "인자 반변") ++
     captionAt 248 205 (tr "Covariant" "결과 공변") ++
     verdict 174 248 284 true "S₁ → S₂ &lt;: T₁ → T₂" ++ "</g>" ++
     panelCard 346 8 320 272 2 (tr "Bad domain (Ex. 24.9)" "인자 공변 (예 24.9)") true ++
     node 506 81 284 "g = λr:{x:Nat}.r.x" ++
     captionAt 506 114 (tr "The wrong rule would admit" "잘못된 규칙이 허용하는 관계") ++
     node 506 147 284 "{x:Nat} → Nat &lt;: {} → Nat" "negative" ++
     expression 506 194 "g {} → {}.x" ++
     verdict 506 248 284 false (tr "Missing field: stuck" "필드가 없어 멈춤") false)

private def references (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 318 (tr "Shared location, fixed cell type" "공유 위치에 고정된 셀 타입")
    (tr "Allocation extends store typing. A copied reference shares the location, so a write and a read reach the same cell. An update must preserve its type."
        "할당은 저장소 타입을 확장한다. 복사한 참조는 위치를 공유하므로 쓰기와 읽기가 같은 셀에 도달한다. 갱신은 해당 셀의 타입을 보존해야 한다.")
    (cards 302 (tr "Share (Ex. 25.2)" "할당과 공유 (예 25.2)") (tr "Monotone store typing" "단조 저장소 타입") false ++
     node 174 78 284 "ref 0 | ∅ → l | (l ↦ 0)" ++
     down scope 174 94 119 ++
     node 174 135 284 "l := succ 0" ++
     down scope 174 151 176 ++
     node 174 192 284 "μ = (l ↦ succ 0)" "positive" ++
     down scope 174 208 233 ++
     node 174 249 284 "!l → succ 0" ++
     captionAt 174 285 (tr "Aliases share one location" "두 별칭이 같은 위치에 도달") ++
     node 506 78 284 "Σ ⊆ Σ′" "positive" ++
     captionAt 506 113 (tr "Allocation adds a fresh binding" "할당은 새 위치의 타입을 추가") ++
     expression 506 144 "Σ′ = (Σ, l:Nat)" ++
     verdict 506 192 284 true "Σ′(l) = Nat" ++
     verdict 506 249 284 false "l := true" ++
     captionAt 506 285 (tr "Writes keep the cell type" "쓰기는 셀 타입을 바꿀 수 없음"))

private def packages (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 366 (tr "The counter package and its scope" "카운터 패키지와 타입의 범위")
    (tr "The package hides Nat behind an abstract type X. The read operation returns Nat, but exporting the state would let X escape."
        "패키지는 추상 타입 X 뒤에 Nat을 숨긴다. 읽기 연산은 Nat을 돌려주지만 상태를 반환하면 X가 범위를 벗어난다.")
    (stateBox 340 49 652 82 "soft" ++
     captionAt 340 26 (tr "System F: T-Pack hides the representation" "System F: T-Pack으로 표현 타입 숨기기") ++
     expression 340 52 "counter = {*Nat, v₀} as Counter" ++
     expression 340 75 "Counter = {∃X, T_c}" ++
     down scope 340 90 113 ++
     stateBox 340 131 384 36 "positive" ++
     expression 340 131 "let {X,c} = counter in …" ++
     edge "M174 159 H506" ++
     curvedArrow scope "M340 149 V159 H174 V180" ++
     curvedArrow scope "M340 159 H506 V180" ++
     panelCard 14 182 320 176 1 (tr "Read (Ex. 26.8)" "카운터 읽기 (예 26.8)") ++
     panelCard 346 182 320 176 2 (tr "Leak (Thm. 26.9)" "상태 반환 (정리 26.9)") true ++
     node 174 250 284 "c.2.2 (c.2.1 c.1) : Nat" ++
     node 506 250 284 "c.1 : X" ++
     expression 174 291 "X ∉ FV(Nat)" ++
     expression 506 291 "X ∈ FV(X)" ++
     verdict 174 331 284 true "T-Unpack" ++
     verdict 506 331 284 false (tr "Abstract type escapes" "추상 타입이 범위를 벗어남") false)

private def effects (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 441 (tr "Control transfer and the state a handler sees" "제어 이동과 핸들러가 보는 상태")
    (tr "An exception discards frames up to the nearest handler. An invoked continuation resumes the captured computation. With state and exceptions, retaining or omitting the exceptional state changes what the handler observes."
        "예외는 가장 가까운 핸들러까지 프레임을 버린다. 연속을 호출하면 포착한 계산이 재개된다. 예외 결과에 상태가 담기는지에 따라 핸들러가 읽는 값이 달라진다.")
    (cards 220 (tr "Exception frames" "예외 프레임") (tr "Capture with call/cc" "call/cc로 연속 포착") false ++
     node 174 73 284 "f[raise v] →ₕ raise v" ++
     captionAt 174 106 (tr "E-Prop drops one handler-free frame" "E-Prop은 핸들러 없는 프레임을 제거") ++
     node 174 141 284 "try raise v with h → h v" "positive" ++
     captionAt 174 174 (tr "E-TryRaise takes the nearest handler" "E-TryRaise는 가장 가까운 핸들러 사용") ++
     expression 174 205 "try v with h → v" ++
     node 506 73 284 "callcc t" ++
     down scope 506 89 122 ++
     captionAt 575 105 (tr "Capture" "연속 포착") ++
     node 506 138 284 "λa.λk′.k a" "positive" ++
     down scope 506 154 190 ++
     captionAt 580 172 (tr "Invoke" "연속 호출") ++
     expression 506 205 "k a" ++
     stateBox 340 332 652 202 "paper" ++
     captionAt 340 249 (tr "State and exceptions" "상태와 예외") ++
     expression 340 275 "r := 1; raise 7" ++
     curvedArrow scope "M340 286 V295 H174 V315" ++
     curvedArrow scope "M340 295 H506 V315" ++
     node 174 331 284 "S → (A + E) × S" ++
     node 506 331 284 "S → (A × S) + E" ++
     expression 174 366 "(inr 7, 1)" ++
     expression 506 366 "inr 7" ++
     captionAt 174 392 (tr "Mutation remains" "변경된 상태 유지") ++
     captionAt 506 392 (tr "Handler restores entry state" "핸들러가 진입 상태 복원") ++
     expression 174 418 "!r = 1" ++
     expression 506 418 "!r = 0")

private def resources (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 371 (tr "How many times may a resource be used?" "자원을 몇 번 쓸 수 있는가?")
    (tr "In both panels x has type Unit in the resource context Γ, where the disjoint split rules out copying. An unrestricted binding in Δ can be copied. Affine weakening permits dropping x."
        "두 패널에서 x는 자원 문맥 Γ에 Unit 타입으로 묶인다. 서로소 분할 때문에 이 바인딩은 복사할 수 없다. 무제한 문맥 Δ의 바인딩은 복사할 수 있고, 아핀 약화는 x를 버릴 수 있게 한다.")
    (node 340 30 652 "x : Unit ∈ Γ" ++
     "<g transform=\"translate(0 58)\">" ++
     cards 297 (tr "Linear: exactly once" "선형: 정확히 한 번") (tr "Affine: at most once" "아핀: 최대 한 번") false ++
     node 174 74 284 "Γ = Γ₁ ⊎ Γ₂" ++
     captionAt 174 106 (tr "L-If shares the branch context" "L-If는 두 분기에 같은 몫을 부여") ++
     node 174 139 284 "if true then x else x" "positive" ++
     verdict 174 175 284 true (tr "Either branch uses x once" "어느 분기든 x를 한 번 사용") false ++
     node 174 223 284 "if true then x else unit" "negative" ++
     verdict 174 272 284 false (tr "Else branch drops x" "else 분기가 x를 버림") false ++
     node 506 74 284 "S-Weak" ++
     captionAt 506 106 (tr "Weakening permits dropping" "약화는 미사용 바인딩을 허용") ++
     node 506 139 284 "if true then x else unit" "positive" ++
     verdict 506 175 284 true (tr "Zero uses are allowed" "사용하지 않아도 됨") false ++
     node 506 223 284 "{x,x}" "negative" ++
     verdict 506 272 284 false (tr "Resource split forbids copying" "자원 문맥 분할로 복사 금지") false ++ "</g>")

private def safety (scope : String) (ko : Bool) : String :=
  let tr := localize ko
  figure scope 306 (tr "Two steps preserve the type of the configuration" "두 걸음 동안 구성의 타입 보존")
    (tr "Allocation changes the term, store and store typing. Case selection changes only the term. Without the well-typed store premise, the resulting dereference can get stuck."
        "할당은 항과 저장소, 저장소 타입을 바꾼다. 분기 선택은 항만 바꾼다. 올바른 저장소 타입 전제를 빼면 역참조에서 멈출 수 있다.")
    (stateBox 340 32 652 44 "soft" ++
     expression 340 32 "∅ | Σ ⊢ t : Nat × Ref Nat" ++
     panelCard 14 68 320 174 1 (tr "Allocate in the scrutinee" "case 분석 대상에서 할당") ++
     panelCard 346 68 320 174 2 (tr "Select the right branch" "오른쪽 분기 선택") ++
     expression 174 128 "u | μ₀ → u′ | μ₁" ++
     expression 506 128 "u′ | μ₁ → {!l, l} | μ₁" ++
     curvedArrow scope "M318 130 H362" ++
     node 174 168 284 "μ₁ = (l ↦ 0)" ++
     node 506 168 284 "E-CaseInr" ++
     verdict 174 213 284 true "Σ₀ ⊆ Σ₁ = (l:Nat)" ++
     verdict 506 213 284 true (tr "Same store typing" "저장소 타입 유지") false ++
     stateBox 340 275 652 32 "negative" ++
     labelAt 224 275 "✗ {!l, l} | ∅" "formula bad" ++
     labelAt 430 275 (tr "Missing cell" "위치에 셀이 없음") "bad")

private def registry : Registry :=
  [("ch22-bidirectional-typing", bidirectional),
   ("ch23-let-polymorphism", letPolymorphism),
   ("ch24-subtyping-variance", variance),
   ("ch25-mutable-references", references),
   ("ch26-existential-packages", packages),
   ("ch27-control-and-effects", effects),
   ("ch28-linear-affine-types", resources),
   ("ch29-safety-composition", safety)]

def renderDiagram (name : String) (ko : Bool) (scope : String) : Option String :=
  (registry.lookup name).map fun draw => draw scope ko

end Verso.Genre.Manual.Diagrams.Part2b
