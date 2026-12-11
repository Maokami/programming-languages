namespace PLBook.Lambda.Arith

/-- Types of the Boolean and natural-number language (C.2, Definition 17.4). -/
inductive Ty where
  | bool
  | nat
  deriving DecidableEq, Repr

/-- Terms of the Boolean and natural-number language (C.2, Definition 17.3). -/
inductive Tm where
  | tru
  | fls
  | ite (c t e : Tm)
  | zero
  | succ (t : Tm)
  | pred (t : Tm)
  | iszero (t : Tm)
  deriving DecidableEq, Repr

/-- Numeric values `nv ::= 0 | succ nv` (Definition 17.3). -/
inductive NumVal : Tm → Prop where
  | zero : NumVal .zero
  | succ {t} : NumVal t → NumVal (.succ t)

/-- Values `v ::= true | false | nv` (Definition 17.3). -/
inductive Value : Tm → Prop where
  | tru : Value .tru
  | fls : Value .fls
  | num {t} : NumVal t → Value t

/-- One-step small-step evaluation `t → t'` (C.2, Definition 17.3). -/
inductive Step : Tm → Tm → Prop where
  | ifTrue {t e} : Step (.ite .tru t e) t
  | ifFalse {t e} : Step (.ite .fls t e) e
  | ite {c c' t e} : Step c c' → Step (.ite c t e) (.ite c' t e)
  | succ {t t'} : Step t t' → Step (.succ t) (.succ t')
  | predZero : Step (.pred .zero) .zero
  | predSucc {v} : NumVal v → Step (.pred (.succ v)) v
  | pred {t t'} : Step t t' → Step (.pred t) (.pred t')
  | iszeroZero : Step (.iszero .zero) .tru
  | iszeroSucc {v} : NumVal v → Step (.iszero (.succ v)) .fls
  | iszero {t t'} : Step t t' → Step (.iszero t) (.iszero t')

/-- Multi-step evaluation `t →* t'`, reflexive-transitive closure of `Step`. -/
inductive Steps : Tm → Tm → Prop where
  | refl {t} : Steps t t
  | tail {t₁ t₂ t₃} : Step t₁ t₂ → Steps t₂ t₃ → Steps t₁ t₃

/-- Typing relation `⊢ t : T` (C.2, Definition 17.4). -/
inductive HasType : Tm → Ty → Prop where
  | tru : HasType .tru .bool
  | fls : HasType .fls .bool
  | ite {c t e T} : HasType c .bool → HasType t T → HasType e T → HasType (.ite c t e) T
  | zero : HasType .zero .nat
  | succ {t} : HasType t .nat → HasType (.succ t) .nat
  | pred {t} : HasType t .nat → HasType (.pred t) .nat
  | iszero {t} : HasType t .nat → HasType (.iszero t) .bool

/-- Inversion of typing for conditionals (Lemma 17.5(b)). -/
theorem inversion_ite {c t e : Tm} {T : Ty}
    (h : HasType (.ite c t e) T) : HasType c .bool ∧ HasType t T ∧ HasType e T := by
  cases h with
  | ite hc ht he => exact ⟨hc, ht, he⟩

/-- Inversion of typing for `succ` (Lemma 17.5(d)). -/
theorem inversion_succ {t : Tm} {T : Ty}
    (h : HasType (.succ t) T) : T = .nat ∧ HasType t .nat := by
  cases h with
  | succ ht => exact ⟨rfl, ht⟩

/-- Inversion of typing for `pred` (Lemma 17.5(d)). -/
theorem inversion_pred {t : Tm} {T : Ty}
    (h : HasType (.pred t) T) : T = .nat ∧ HasType t .nat := by
  cases h with
  | pred ht => exact ⟨rfl, ht⟩

/-- Inversion of typing for `iszero` (Lemma 17.5(e)). -/
theorem inversion_iszero {t : Tm} {T : Ty}
    (h : HasType (.iszero t) T) : T = .bool ∧ HasType t .nat := by
  cases h with
  | iszero ht => exact ⟨rfl, ht⟩

/-- Canonical forms for `Bool` (Lemma 17.6(a)). -/
theorem canonical_bool {v : Tm}
    (hv : Value v) (ht : HasType v .bool) : v = .tru ∨ v = .fls := by
  cases hv with
  | tru => exact Or.inl rfl
  | fls => exact Or.inr rfl
  | num hnv =>
    cases hnv <;> cases ht

/-- Canonical forms for `Nat` (Lemma 17.6(b)). -/
theorem canonical_nat {v : Tm}
    (hv : Value v) (ht : HasType v .nat) : NumVal v := by
  cases hv with
  | tru => cases ht
  | fls => cases ht
  | num hnv => exact hnv

/-- Progress: every well-typed term is a value or can take a step (Theorem 17.7). -/
theorem progress {t : Tm} {T : Ty}
    (ht : HasType t T) : Value t ∨ ∃ t', Step t t' := by
  induction ht with
  | tru => exact Or.inl .tru
  | fls => exact Or.inl .fls
  | zero => exact Or.inl (.num .zero)
  | ite hc _ _ ihc _ _ =>
    right
    cases ihc with
    | inl hv =>
      cases canonical_bool hv hc with
      | inl h => subst h; exact ⟨_, .ifTrue⟩
      | inr h => subst h; exact ⟨_, .ifFalse⟩
    | inr hstep =>
      rcases hstep with ⟨c', hc'⟩
      exact ⟨_, .ite hc'⟩
  | succ ht₁ ih =>
    cases ih with
    | inl hv => exact Or.inl (.num (.succ (canonical_nat hv ht₁)))
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact Or.inr ⟨_, .succ ht₁'⟩
  | pred ht₁ ih =>
    right
    cases ih with
    | inl hv =>
      cases canonical_nat hv ht₁ with
      | zero => exact ⟨_, .predZero⟩
      | succ hnv => exact ⟨_, .predSucc hnv⟩
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .pred ht₁'⟩
  | iszero ht₁ ih =>
    right
    cases ih with
    | inl hv =>
      cases canonical_nat hv ht₁ with
      | zero => exact ⟨_, .iszeroZero⟩
      | succ hnv => exact ⟨_, .iszeroSucc hnv⟩
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .iszero ht₁'⟩

/-- Preservation: one evaluation step preserves the type (Theorem 17.8). -/
theorem preservation {t t' : Tm} {T : Ty}
    (ht : HasType t T) (hstep : Step t t') : HasType t' T := by
  induction hstep generalizing T with
  | ifTrue =>
    cases ht with
    | ite _ ht₂ _ => exact ht₂
  | ifFalse =>
    cases ht with
    | ite _ _ ht₃ => exact ht₃
  | ite _ ih =>
    cases ht with
    | ite hc ht₂ ht₃ => exact .ite (ih hc) ht₂ ht₃
  | succ _ ih =>
    cases ht with
    | succ ht₁ => exact .succ (ih ht₁)
  | predZero =>
    cases ht with
    | pred _ => exact .zero
  | predSucc _ =>
    cases ht with
    | pred hsucc =>
      cases hsucc with
      | succ hv => exact hv
  | pred _ ih =>
    cases ht with
    | pred ht₁ => exact .pred (ih ht₁)
  | iszeroZero =>
    cases ht with
    | iszero _ => exact .tru
  | iszeroSucc _ =>
    cases ht with
    | iszero _ => exact .fls
  | iszero _ ih =>
    cases ht with
    | iszero ht₁ => exact .iszero (ih ht₁)

/-- Multi-step preservation along any evaluation path. -/
theorem preservation_steps {t t' : Tm} {T : Ty}
    (ht : HasType t T) (hsteps : Steps t t') : HasType t' T := by
  induction hsteps with
  | refl => exact ht
  | tail hstep _ ih => exact ih (preservation ht hstep)

/-- Type safety: no term reachable from a well-typed term is stuck (Theorem 17.9). -/
theorem safety {t t' : Tm} {T : Ty}
    (ht : HasType t T) (hsteps : Steps t t') :
    HasType t' T ∧ (Value t' ∨ ∃ t'', Step t' t'') := by
  have ht' := preservation_steps ht hsteps
  exact ⟨ht', progress ht'⟩

end PLBook.Lambda.Arith
