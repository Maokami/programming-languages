import PLBook.Lambda.ArithSafety
import PLBook.Lambda.STLC

namespace PLBook.Lambda.Safety

/-- Reflexive-transitive closure of a one-step relation `step : Cfg → Cfg → Prop`. -/
inductive Steps {Cfg : Type} (step : Cfg → Cfg → Prop) : Cfg → Cfg → Prop where
  | refl {c} : Steps step c c
  | tail {c₁ c₂ c₃} : step c₁ c₂ → Steps step c₂ c₃ → Steps step c₁ c₃

/-- Indexed `n`-step paths `c →ⁿ c'`, matching the path-length induction in Theorem 29.4. -/
inductive NSteps {Cfg : Type} (step : Cfg → Cfg → Prop) : Nat → Cfg → Cfg → Prop where
  | zero {c} : NSteps step 0 c c
  | succ {n c₁ c₂ c₃} : NSteps step n c₁ c₂ → step c₂ c₃ → NSteps step (n + 1) c₁ c₃

/-- Appending a single step to the end of a `Steps` path. -/
theorem Steps.snoc {Cfg : Type} {step : Cfg → Cfg → Prop} {c₁ c₂ c₃ : Cfg}
    (hs : Steps step c₁ c₂) (hstep : step c₂ c₃) : Steps step c₁ c₃ := by
  induction hs with
  | refl => exact .tail hstep .refl
  | tail h₁₂ _ ih => exact .tail h₁₂ (ih hstep)

/-- Transitivity of `Steps`. -/
theorem Steps.trans {Cfg : Type} {step : Cfg → Cfg → Prop} {c₁ c₂ c₃ : Cfg}
    (h₁₂ : Steps step c₁ c₂) (h₂₃ : Steps step c₂ c₃) : Steps step c₁ c₃ := by
  induction h₁₂ with
  | refl => exact h₂₃
  | tail h _ ih => exact .tail h (ih h₂₃)

/-- Every `n`-step path induces a `Steps` path. -/
theorem NSteps.toSteps {Cfg : Type} {step : Cfg → Cfg → Prop} {n : Nat} {c c' : Cfg}
    (h : NSteps step n c c') : Steps step c c' := by
  induction h with
  | zero => exact .refl
  | succ _ hstep ih => exact ih.snoc hstep

/-- Prepending a single step to an `n`-step path produces an `(n + 1)`-step path. -/
theorem NSteps.cons {Cfg : Type} {step : Cfg → Cfg → Prop} {n : Nat} {c₁ c₂ c₃ : Cfg}
    (hstep : step c₁ c₂) (hs : NSteps step n c₂ c₃) : NSteps step (n + 1) c₁ c₃ := by
  induction hs with
  | zero => exact .succ .zero hstep
  | succ _ hlast ih => exact .succ (ih hstep) hlast

/-- Every `Steps` path has a finite length `n`. -/
theorem Steps.toNSteps {Cfg : Type} {step : Cfg → Cfg → Prop} {c c' : Cfg}
    (hs : Steps step c c') : ∃ n, NSteps step n c c' := by
  induction hs with
  | refl => exact ⟨0, .zero⟩
  | tail hstep _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, hn.cons hstep⟩

/-- Multi-step preservation with monotone store-typing extension along `Steps`
    (Theorem 29.4(a) and the second proof exercise of Chapter 29). -/
theorem safety_invariant
    {Cfg Ty StTy : Type}
    {step : Cfg → Cfg → Prop}
    {typed : StTy → Cfg → Ty → Prop}
    {le : StTy → StTy → Prop}
    (le_refl : ∀ a, le a a)
    (le_trans : ∀ a b c, le a b → le b c → le a c)
    (preservation : ∀ st c c' T, typed st c T → step c c' →
        ∃ st', le st st' ∧ typed st' c' T)
    {st : StTy} {c c' : Cfg} {T : Ty}
    (h : typed st c T) (hs : Steps step c c') :
    ∃ st', le st st' ∧ typed st' c' T := by
  induction hs generalizing st with
  | refl => exact ⟨st, le_refl st, h⟩
  | tail hstep _ ih =>
    rcases preservation st _ _ T h hstep with ⟨st₁, hle₁, h₁⟩
    rcases ih h₁ with ⟨st₂, hle₂, h₂⟩
    exact ⟨st₂, le_trans st st₁ st₂ hle₁ hle₂, h₂⟩

/-- Multi-step preservation by induction on path length `n`
    (Theorem 29.4(a), matching the numbered proof in §29.2). -/
theorem safety_invariant_nsteps
    {Cfg Ty StTy : Type}
    {step : Cfg → Cfg → Prop}
    {typed : StTy → Cfg → Ty → Prop}
    {le : StTy → StTy → Prop}
    (le_refl : ∀ a, le a a)
    (le_trans : ∀ a b c, le a b → le b c → le a c)
    (preservation : ∀ st c c' T, typed st c T → step c c' →
        ∃ st', le st st' ∧ typed st' c' T)
    {st : StTy} {c c' : Cfg} {T : Ty} {n : Nat}
    (h : typed st c T) (hs : NSteps step n c c') :
    ∃ st', le st st' ∧ typed st' c' T := by
  induction hs with
  | zero => exact ⟨st, le_refl st, h⟩
  | succ _ hstep ih =>
    rcases ih h with ⟨st₁, hle₁, h₁⟩
    rcases preservation st₁ _ _ T h₁ hstep with ⟨st₂, hle₂, h₂⟩
    exact ⟨st₂, le_trans st st₁ st₂ hle₁ hle₂, h₂⟩

/-- General multi-step type safety from abstract progress, preservation, and a preorder on
    store typings (Theorem 29.4). The predicate `isFinal` accommodates values alone
    (Chapters 17–26) as well as values or uncaught exceptions `raise v` (Chapter 27). -/
theorem safety
    {Cfg Ty StTy : Type}
    {step : Cfg → Cfg → Prop}
    {typed : StTy → Cfg → Ty → Prop}
    {le : StTy → StTy → Prop}
    {isFinal : Cfg → Prop}
    (le_refl : ∀ a, le a a)
    (le_trans : ∀ a b c, le a b → le b c → le a c)
    (progress : ∀ st c T, typed st c T → isFinal c ∨ ∃ c', step c c')
    (preservation : ∀ st c c' T, typed st c T → step c c' →
        ∃ st', le st st' ∧ typed st' c' T)
    {st : StTy} {c c' : Cfg} {T : Ty}
    (h : typed st c T) (hs : Steps step c c') :
    (∃ st', le st st' ∧ typed st' c' T) ∧ (isFinal c' ∨ ∃ c'', step c' c'') := by
  have hinv := safety_invariant le_refl le_trans preservation h hs
  rcases hinv with ⟨st', hle, ht'⟩
  exact ⟨⟨st', hle, ht'⟩, progress st' c' T ht'⟩

/-- Path-length version of `safety` (Theorem 29.4(a)–(b)). -/
theorem safety_nsteps
    {Cfg Ty StTy : Type}
    {step : Cfg → Cfg → Prop}
    {typed : StTy → Cfg → Ty → Prop}
    {le : StTy → StTy → Prop}
    {isFinal : Cfg → Prop}
    (le_refl : ∀ a, le a a)
    (le_trans : ∀ a b c, le a b → le b c → le a c)
    (progress : ∀ st c T, typed st c T → isFinal c ∨ ∃ c', step c c')
    (preservation : ∀ st c c' T, typed st c T → step c c' →
        ∃ st', le st st' ∧ typed st' c' T)
    {st : StTy} {c c' : Cfg} {T : Ty} {n : Nat}
    (h : typed st c T) (hs : NSteps step n c c') :
    (∃ st', le st st' ∧ typed st' c' T) ∧ (isFinal c' ∨ ∃ c'', step c' c'') := by
  have hinv := safety_invariant_nsteps le_refl le_trans preservation h hs
  rcases hinv with ⟨st', hle, ht'⟩
  exact ⟨⟨st', hle, ht'⟩, progress st' c' T ht'⟩

/-- Convert `PLBook.Lambda.Arith.Steps` (Chapter 17) into generic `Steps`. -/
theorem arith_steps_to_generic {t t' : PLBook.Lambda.Arith.Tm}
    (hs : PLBook.Lambda.Arith.Steps t t') :
    Steps PLBook.Lambda.Arith.Step t t' := by
  induction hs with
  | refl => exact .refl
  | tail hstep _ ih => exact .tail hstep ih

/-- Chapter 17 (Bool/Nat, Row 1) safety recovered as an instance of generic `safety`. -/
theorem arith_safety_from_generic {t t' : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (ht : PLBook.Lambda.Arith.HasType t T)
    (hs : PLBook.Lambda.Arith.Steps t t') :
    PLBook.Lambda.Arith.HasType t' T ∧
      (PLBook.Lambda.Arith.Value t' ∨ ∃ t'', PLBook.Lambda.Arith.Step t' t'') := by
  have h := safety
    (StTy := Unit)
    (step := PLBook.Lambda.Arith.Step)
    (typed := fun _ tm ty => PLBook.Lambda.Arith.HasType tm ty)
    (le := fun _ _ => True)
    (isFinal := PLBook.Lambda.Arith.Value)
    (fun _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ hty => PLBook.Lambda.Arith.progress hty)
    (fun _ _ _ _ hty hstep => ⟨(), trivial, PLBook.Lambda.Arith.preservation hty hstep⟩)
    (st := ()) ht (arith_steps_to_generic hs)
  rcases h with ⟨⟨_, _, ht'⟩, hprog⟩
  exact ⟨ht', hprog⟩

/-- Convert `PLBook.Lambda.STLC.Steps` (Chapters 19–20) into generic `Steps`. -/
theorem stlc_steps_to_generic {t t' : PLBook.Lambda.STLC.Tm}
    (hs : PLBook.Lambda.STLC.Steps t t') :
    Steps PLBook.Lambda.STLC.Step t t' := by
  induction hs with
  | refl => exact .refl
  | tail hstep _ ih => exact .tail hstep ih

/-- Chapters 19–20 (STLC with Bool, Nat, Unit, functions, products, sums, Empty; Rows 1–3)
    safety recovered as an instance of generic `safety`. -/
theorem stlc_safety_from_generic {t t' : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T)
    (hs : PLBook.Lambda.STLC.Steps t t') :
    PLBook.Lambda.STLC.HasType [] t' T ∧
      (PLBook.Lambda.STLC.Value t' ∨ ∃ t'', PLBook.Lambda.STLC.Step t' t'') := by
  have h := safety
    (StTy := Unit)
    (step := PLBook.Lambda.STLC.Step)
    (typed := fun _ tm ty => PLBook.Lambda.STLC.HasType [] tm ty)
    (le := fun _ _ => True)
    (isFinal := PLBook.Lambda.STLC.Value)
    (fun _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ hty => PLBook.Lambda.STLC.progress hty)
    (fun _ _ _ _ hty hstep => ⟨(), trivial, PLBook.Lambda.STLC.preservation hty hstep⟩)
    (st := ()) ht (stlc_steps_to_generic hs)
  rcases h with ⟨⟨_, _, ht'⟩, hprog⟩
  exact ⟨ht', hprog⟩

end PLBook.Lambda.Safety
