namespace PLBook.Lambda.STLC

/-- Types of the simply typed lambda calculus with Bool, Nat, Unit, products, sums, and Empty (C.2–C.4, Ch. 18–20). -/
inductive Ty where
  | bool
  | nat
  | unit
  | empty
  | arrow (T₁ T₂ : Ty)
  | prod (T₁ T₂ : Ty)
  | sum (T₁ T₂ : Ty)
  deriving DecidableEq, Repr

/-- Typing contexts in de Bruijn representation: index `0` is the head of the list. -/
abbrev Ctx := List Ty

/-- Terms in de Bruijn index representation covering C.2–C.4 and `Empty`/`abort` (Ch. 18–20). -/
inductive Tm where
  | var (n : Nat)
  | abs (T : Ty) (t : Tm)
  | app (t₁ t₂ : Tm)
  | tru
  | fls
  | ite (c t e : Tm)
  | zero
  | succ (t : Tm)
  | pred (t : Tm)
  | iszero (t : Tm)
  | unit
  | pair (t₁ t₂ : Tm)
  | fst (t : Tm)
  | snd (t : Tm)
  | inl (t : Tm) (T : Ty)
  | inr (t : Tm) (T : Ty)
  | case (t₀ t₁ t₂ : Tm)
  | abort (T : Ty) (t : Tm)
  deriving DecidableEq, Repr

/-- Lift a variable renaming under one binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Apply a variable renaming to a term. -/
def Tm.rename (ρ : Nat → Nat) : Tm → Tm
  | .var n => .var (ρ n)
  | .abs T t => .abs T (t.rename (liftRen ρ))
  | .app t₁ t₂ => .app (t₁.rename ρ) (t₂.rename ρ)
  | .tru => .tru
  | .fls => .fls
  | .ite c t e => .ite (c.rename ρ) (t.rename ρ) (e.rename ρ)
  | .zero => .zero
  | .succ t => .succ (t.rename ρ)
  | .pred t => .pred (t.rename ρ)
  | .iszero t => .iszero (t.rename ρ)
  | .unit => .unit
  | .pair t₁ t₂ => .pair (t₁.rename ρ) (t₂.rename ρ)
  | .fst t => .fst (t.rename ρ)
  | .snd t => .snd (t.rename ρ)
  | .inl t T => .inl (t.rename ρ) T
  | .inr t T => .inr (t.rename ρ) T
  | .case t₀ t₁ t₂ => .case (t₀.rename ρ) (t₁.rename (liftRen ρ)) (t₂.rename (liftRen ρ))
  | .abort T t => .abort T (t.rename ρ)

/-- Shift all free de Bruijn indices up by 1 (weakening by a new binder at index 0). -/
def Tm.shift (t : Tm) : Tm :=
  t.rename (· + 1)

/-- Swap the two innermost de Bruijn indices `0` and `1` (context exchange). -/
def swap0 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

/-- Lift a parallel substitution under one binder. -/
def liftSubst (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | n + 1 => (σ n).shift

/-- Apply a parallel capture-avoiding substitution to a term. -/
def Tm.subst (σ : Nat → Tm) : Tm → Tm
  | .var n => σ n
  | .abs T t => .abs T (t.subst (liftSubst σ))
  | .app t₁ t₂ => .app (t₁.subst σ) (t₂.subst σ)
  | .tru => .tru
  | .fls => .fls
  | .ite c t e => .ite (c.subst σ) (t.subst σ) (e.subst σ)
  | .zero => .zero
  | .succ t => .succ (t.subst σ)
  | .pred t => .pred (t.subst σ)
  | .iszero t => .iszero (t.subst σ)
  | .unit => .unit
  | .pair t₁ t₂ => .pair (t₁.subst σ) (t₂.subst σ)
  | .fst t => .fst (t.subst σ)
  | .snd t => .snd (t.subst σ)
  | .inl t T => .inl (t.subst σ) T
  | .inr t T => .inr (t.subst σ) T
  | .case t₀ t₁ t₂ => .case (t₀.subst σ) (t₁.subst (liftSubst σ)) (t₂.subst (liftSubst σ))
  | .abort T t => .abort T (t.subst σ)

/-- Substitute `s` for de Bruijn index `0` in `t` and shift remaining free indices down by 1. -/
def Tm.subst0 (t s : Tm) : Tm :=
  t.subst fun
    | 0 => s
    | n + 1 => .var n

/-- Numeric values `nv ::= 0 | succ nv`. -/
inductive NumVal : Tm → Prop where
  | zero : NumVal .zero
  | succ {t} : NumVal t → NumVal (.succ t)

/-- Values of the extended STLC (Definitions 19.1 and 20.2). -/
inductive Value : Tm → Prop where
  | tru : Value .tru
  | fls : Value .fls
  | num {t} : NumVal t → Value t
  | abs {T t} : Value (.abs T t)
  | unit : Value .unit
  | pair {v₁ v₂} : Value v₁ → Value v₂ → Value (.pair v₁ v₂)
  | inl {v T} : Value v → Value (.inl v T)
  | inr {v T} : Value v → Value (.inr v T)

/-- Call-by-value small-step evaluation `t → t'` (C.2–C.4 and Definition 20.13). -/
inductive Step : Tm → Tm → Prop where
  | appAbs {T t₁₂ v₂} : Value v₂ → Step (.app (.abs T t₁₂) v₂) (t₁₂.subst0 v₂)
  | app1 {t₁ t₁' t₂} : Step t₁ t₁' → Step (.app t₁ t₂) (.app t₁' t₂)
  | app2 {v₁ t₂ t₂'} : Value v₁ → Step t₂ t₂' → Step (.app v₁ t₂) (.app v₁ t₂')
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
  | pairBeta1 {v₁ v₂} : Value v₁ → Value v₂ → Step (.fst (.pair v₁ v₂)) v₁
  | pairBeta2 {v₁ v₂} : Value v₁ → Value v₂ → Step (.snd (.pair v₁ v₂)) v₂
  | proj1 {t t'} : Step t t' → Step (.fst t) (.fst t')
  | proj2 {t t'} : Step t t' → Step (.snd t) (.snd t')
  | pair1 {t₁ t₁' t₂} : Step t₁ t₁' → Step (.pair t₁ t₂) (.pair t₁' t₂)
  | pair2 {v₁ t₂ t₂'} : Value v₁ → Step t₂ t₂' → Step (.pair v₁ t₂) (.pair v₁ t₂')
  | caseInl {v₀ T₀ t₁ t₂} : Value v₀ → Step (.case (.inl v₀ T₀) t₁ t₂) (t₁.subst0 v₀)
  | caseInr {v₀ T₀ t₁ t₂} : Value v₀ → Step (.case (.inr v₀ T₀) t₁ t₂) (t₂.subst0 v₀)
  | case {t₀ t₀' t₁ t₂} : Step t₀ t₀' → Step (.case t₀ t₁ t₂) (.case t₀' t₁ t₂)
  | inl {t t' T} : Step t t' → Step (.inl t T) (.inl t' T)
  | inr {t t' T} : Step t t' → Step (.inr t T) (.inr t' T)
  | abort {T t t'} : Step t t' → Step (.abort T t) (.abort T t')

/-- Multi-step evaluation `t →* t'`, reflexive-transitive closure of `Step`. -/
inductive Steps : Tm → Tm → Prop where
  | refl {t} : Steps t t
  | tail {t₁ t₂ t₃} : Step t₁ t₂ → Steps t₂ t₃ → Steps t₁ t₃

/-- Typing relation `Γ ⊢ t : T` (C.2–C.4 and Definition 20.13). -/
inductive HasType : Ctx → Tm → Ty → Prop where
  | var {Γ n T} : Γ[n]? = some T → HasType Γ (.var n) T
  | abs {Γ T₁ T₂ t} : HasType (T₁ :: Γ) t T₂ → HasType Γ (.abs T₁ t) (.arrow T₁ T₂)
  | app {Γ t₁ t₂ T₁ T₂} :
      HasType Γ t₁ (.arrow T₁ T₂) → HasType Γ t₂ T₁ → HasType Γ (.app t₁ t₂) T₂
  | tru {Γ} : HasType Γ .tru .bool
  | fls {Γ} : HasType Γ .fls .bool
  | ite {Γ c t e T} :
      HasType Γ c .bool → HasType Γ t T → HasType Γ e T → HasType Γ (.ite c t e) T
  | zero {Γ} : HasType Γ .zero .nat
  | succ {Γ t} : HasType Γ t .nat → HasType Γ (.succ t) .nat
  | pred {Γ t} : HasType Γ t .nat → HasType Γ (.pred t) .nat
  | iszero {Γ t} : HasType Γ t .nat → HasType Γ (.iszero t) .bool
  | unit {Γ} : HasType Γ .unit .unit
  | pair {Γ t₁ t₂ T₁ T₂} :
      HasType Γ t₁ T₁ → HasType Γ t₂ T₂ → HasType Γ (.pair t₁ t₂) (.prod T₁ T₂)
  | fst {Γ t T₁ T₂} : HasType Γ t (.prod T₁ T₂) → HasType Γ (.fst t) T₁
  | snd {Γ t T₁ T₂} : HasType Γ t (.prod T₁ T₂) → HasType Γ (.snd t) T₂
  | inl {Γ t T₁ T₂} : HasType Γ t T₁ → HasType Γ (.inl t (.sum T₁ T₂)) (.sum T₁ T₂)
  | inr {Γ t T₁ T₂} : HasType Γ t T₂ → HasType Γ (.inr t (.sum T₁ T₂)) (.sum T₁ T₂)
  | case {Γ t₀ t₁ t₂ T₁ T₂ T} :
      HasType Γ t₀ (.sum T₁ T₂) →
      HasType (T₁ :: Γ) t₁ T →
      HasType (T₂ :: Γ) t₂ T →
      HasType Γ (.case t₀ t₁ t₂) T
  | abort {Γ t T} : HasType Γ t .empty → HasType Γ (.abort T t) T

/-- Every free de Bruijn index in `t` is strictly less than `k`. -/
def Tm.closedAt (k : Nat) : Tm → Prop
  | .var n => n < k
  | .abs _ t => t.closedAt (k + 1)
  | .app t₁ t₂ => t₁.closedAt k ∧ t₂.closedAt k
  | .tru | .fls | .zero | .unit => True
  | .ite c t e => c.closedAt k ∧ t.closedAt k ∧ e.closedAt k
  | .succ t | .pred t | .iszero t | .fst t | .snd t | .inl t _ | .inr t _ | .abort _ t =>
      t.closedAt k
  | .pair t₁ t₂ => t₁.closedAt k ∧ t₂.closedAt k
  | .case t₀ t₁ t₂ => t₀.closedAt k ∧ t₁.closedAt (k + 1) ∧ t₂.closedAt (k + 1)

/-- Every index looked up in `Γ` lies within `Γ.length`. -/
theorem lookup_lt_length {Γ : Ctx} {n : Nat} {T : Ty}
    (h : Γ[n]? = some T) : n < Γ.length := by
  induction Γ generalizing n with
  | nil => simp at h
  | cons _ _ ih =>
    cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ m => exact Nat.succ_lt_succ (ih h)

/-- Free variables of a well-typed term lie in the domain of its context (Lemma 18.4). -/
theorem hasType_closedAt {Γ : Ctx} {t : Tm} {T : Ty}
    (ht : HasType Γ t T) : t.closedAt Γ.length := by
  induction ht with
  | var h => exact lookup_lt_length h
  | abs _ ih => exact ih
  | app _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tru | fls | zero | unit => trivial
  | ite _ _ _ ihc iht ihe => exact ⟨ihc, iht, ihe⟩
  | succ _ ih | pred _ ih | iszero _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | abort _ ih =>
      exact ih
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | case _ _ _ ih₀ ih₁ ih₂ => exact ⟨ih₀, ih₁, ih₂⟩

/-- A term typable in the empty context is closed (Corollary 18.5). -/
theorem closed_of_empty_ctx {t : Tm} {T : Ty}
    (ht : HasType [] t T) : t.closedAt 0 :=
  hasType_closedAt ht

/-- Lifting a well-typed renaming preserves context lookup under one binder. -/
theorem liftRen_preserves {Γ Δ : Ctx} {ρ : Nat → Nat} {S : Ty}
    (hρ : ∀ x U, Γ[x]? = some U → Δ[ρ x]? = some U) :
    ∀ x U, (S :: Γ)[x]? = some U → (S :: Δ)[liftRen ρ x]? = some U := by
  intro x U hx
  cases x with
  | zero => exact hx
  | succ n => exact hρ n U hx

/-- General context renaming preserves typing (subsumes permutation and weakening, Ch. 18). -/
theorem rename_typing {Γ Δ : Ctx} {ρ : Nat → Nat} {t : Tm} {T : Ty}
    (hρ : ∀ x U, Γ[x]? = some U → Δ[ρ x]? = some U)
    (ht : HasType Γ t T) : HasType Δ (t.rename ρ) T := by
  induction ht generalizing Δ ρ with
  | var h => exact .var (hρ _ _ h)
  | abs _ ih => exact .abs (ih (liftRen_preserves hρ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hρ) (ih₂ hρ)
  | tru => exact .tru
  | fls => exact .fls
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hρ) (iht hρ) (ihe hρ)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hρ)
  | pred _ ih => exact .pred (ih hρ)
  | iszero _ ih => exact .iszero (ih hρ)
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hρ) (ih₂ hρ)
  | fst _ ih => exact .fst (ih hρ)
  | snd _ ih => exact .snd (ih hρ)
  | inl _ ih => exact .inl (ih hρ)
  | inr _ ih => exact .inr (ih hρ)
  | case _ _ _ ih₀ ih₁ ih₂ =>
    exact .case (ih₀ hρ) (ih₁ (liftRen_preserves hρ)) (ih₂ (liftRen_preserves hρ))
  | abort _ ih => exact .abort (ih hρ)

/-- Exchange (context permutation of the top two bindings, Lemma 18.7). -/
theorem exchange {Γ : Ctx} {A B T : Ty} {t : Tm}
    (ht : HasType (A :: B :: Γ) t T) : HasType (B :: A :: Γ) (t.rename swap0) T := by
  apply rename_typing _ ht
  intro x U hx
  match x with
  | 0 => exact hx
  | 1 => exact hx
  | n + 2 => exact hx

/-- Weakening: prepending a new binding preserves typing (Lemma 18.9). -/
theorem weakening {Γ : Ctx} {U T : Ty} {t : Tm}
    (ht : HasType Γ t T) : HasType (U :: Γ) t.shift T := by
  exact rename_typing (fun _ _ h => h) ht

/-- Lifting a well-typed substitution preserves typing under one binder. -/
theorem liftSubst_preserves {Γ Δ : Ctx} {σ : Nat → Tm} {S : Ty}
    (hσ : ∀ x U, Γ[x]? = some U → HasType Δ (σ x) U) :
    ∀ x U, (S :: Γ)[x]? = some U → HasType (S :: Δ) (liftSubst σ x) U := by
  intro x U hx
  cases x with
  | zero => exact .var hx
  | succ n => exact weakening (hσ n U hx)

/-- Parallel substitution preserves typing. -/
theorem subst_typing {Γ Δ : Ctx} {σ : Nat → Tm} {t : Tm} {T : Ty}
    (hσ : ∀ x U, Γ[x]? = some U → HasType Δ (σ x) U)
    (ht : HasType Γ t T) : HasType Δ (t.subst σ) T := by
  induction ht generalizing Δ σ with
  | var h => exact hσ _ _ h
  | abs _ ih => exact .abs (ih (liftSubst_preserves hσ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hσ) (ih₂ hσ)
  | tru => exact .tru
  | fls => exact .fls
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hσ) (iht hσ) (ihe hσ)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hσ)
  | pred _ ih => exact .pred (ih hσ)
  | iszero _ ih => exact .iszero (ih hσ)
  | unit => exact .unit
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hσ) (ih₂ hσ)
  | fst _ ih => exact .fst (ih hσ)
  | snd _ ih => exact .snd (ih hσ)
  | inl _ ih => exact .inl (ih hσ)
  | inr _ ih => exact .inr (ih hσ)
  | case _ _ _ ih₀ ih₁ ih₂ =>
    exact .case (ih₀ hσ) (ih₁ (liftSubst_preserves hσ)) (ih₂ (liftSubst_preserves hσ))
  | abort _ ih => exact .abort (ih hσ)

/-- Substitution lemma: substituting a well-typed term for index `0` preserves typing (Theorem 18.11, Lemma 20.9). -/
theorem subst_preserves_typing {Γ : Ctx} {S T : Ty} {t s : Tm}
    (ht : HasType (S :: Γ) t T) (hs : HasType Γ s S) :
    HasType Γ (t.subst0 s) T := by
  apply subst_typing _ ht
  intro x U hx
  cases x with
  | zero =>
    simp at hx
    subst hx
    exact hs
  | succ n =>
    exact .var hx

/-- Substitution of a closed term (Corollary 18.12). -/
theorem subst_closed {S T : Ty} {t s : Tm}
    (ht : HasType [S] t T) (hs : HasType [] s S) :
    HasType [] (t.subst0 s) T :=
  subst_preserves_typing ht hs

/-- Canonical forms for `Bool` (Lemma 19.7(c)). -/
theorem canonical_bool {v : Tm}
    (hv : Value v) (ht : HasType [] v .bool) : v = .tru ∨ v = .fls := by
  cases hv with
  | tru => exact Or.inl rfl
  | fls => exact Or.inr rfl
  | num hnv => cases hnv <;> cases ht
  | abs => cases ht
  | unit => cases ht
  | pair _ _ => cases ht
  | inl _ => cases ht
  | inr _ => cases ht

/-- Canonical forms for `Nat` (Lemma 19.7(c)). -/
theorem canonical_nat {v : Tm}
    (hv : Value v) (ht : HasType [] v .nat) : NumVal v := by
  cases hv with
  | num hnv => exact hnv
  | tru => cases ht
  | fls => cases ht
  | abs => cases ht
  | unit => cases ht
  | pair _ _ => cases ht
  | inl _ => cases ht
  | inr _ => cases ht

/-- Canonical forms for `Unit` (Lemma 19.7(b)). -/
theorem canonical_unit {v : Tm}
    (hv : Value v) (ht : HasType [] v .unit) : v = .unit := by
  cases hv with
  | unit => rfl
  | tru => cases ht
  | fls => cases ht
  | num hnv => cases hnv <;> cases ht
  | abs => cases ht
  | pair _ _ => cases ht
  | inl _ => cases ht
  | inr _ => cases ht

/-- Canonical forms for function types (Lemma 19.7(a)). -/
theorem canonical_arrow {v : Tm} {T₁ T₂ : Ty}
    (hv : Value v) (ht : HasType [] v (.arrow T₁ T₂)) :
    ∃ t, v = .abs T₁ t := by
  cases hv with
  | abs =>
    cases ht with
    | abs _ => exact ⟨_, rfl⟩
  | tru => cases ht
  | fls => cases ht
  | num hnv => cases hnv <;> cases ht
  | unit => cases ht
  | pair _ _ => cases ht
  | inl _ => cases ht
  | inr _ => cases ht

/-- Canonical forms for product types (Lemma 20.8(a)). -/
theorem canonical_prod {v : Tm} {T₁ T₂ : Ty}
    (hv : Value v) (ht : HasType [] v (.prod T₁ T₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ Value v₁ ∧ Value v₂ := by
  cases hv with
  | pair hv₁ hv₂ => exact ⟨_, _, rfl, hv₁, hv₂⟩
  | tru => cases ht
  | fls => cases ht
  | num hnv => cases hnv <;> cases ht
  | abs => cases ht
  | unit => cases ht
  | inl _ => cases ht
  | inr _ => cases ht

/-- Canonical forms for sum types (Lemma 20.8(b)). -/
theorem canonical_sum {v : Tm} {T₁ T₂ : Ty}
    (hv : Value v) (ht : HasType [] v (.sum T₁ T₂)) :
    (∃ v₁, v = .inl v₁ (.sum T₁ T₂) ∧ Value v₁) ∨
    (∃ v₂, v = .inr v₂ (.sum T₁ T₂) ∧ Value v₂) := by
  cases hv with
  | inl hv₁ =>
    cases ht with
    | inl _ => exact Or.inl ⟨_, rfl, hv₁⟩
  | inr hv₂ =>
    cases ht with
    | inr _ => exact Or.inr ⟨_, rfl, hv₂⟩
  | tru => cases ht
  | fls => cases ht
  | num hnv => cases hnv <;> cases ht
  | abs => cases ht
  | unit => cases ht
  | pair _ _ => cases ht

/-- No closed value has the empty type `Empty` (Lemma 20.14). -/
theorem no_empty_value {v : Tm}
    (hv : Value v) : ¬ HasType [] v .empty := by
  intro ht
  cases hv with
  | tru => cases ht
  | fls => cases ht
  | num hnv => cases hnv <;> cases ht
  | abs => cases ht
  | unit => cases ht
  | pair _ _ => cases ht
  | inl _ => cases ht
  | inr _ => cases ht

/-- Progress for the full STLC with Bool, Nat, Unit, products, sums, and Empty (Theorems 19.8(a), 20.10(a), Lemma 20.14). -/
theorem progress {t : Tm} {T : Ty}
    (ht : HasType [] t T) : Value t ∨ ∃ t', Step t t' := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | var h =>
    subst hΓ
    simp at h
  | abs _ => exact Or.inl .abs
  | tru => exact Or.inl .tru
  | fls => exact Or.inl .fls
  | zero => exact Or.inl (.num .zero)
  | unit => exact Or.inl .unit
  | app ht₁ ht₂ ih₁ ih₂ =>
    subst hΓ
    right
    cases ih₁ rfl with
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .app1 ht₁'⟩
    | inl hv₁ =>
      cases ih₂ rfl with
      | inr hstep =>
        rcases hstep with ⟨t₂', ht₂'⟩
        exact ⟨_, .app2 hv₁ ht₂'⟩
      | inl hv₂ =>
        rcases canonical_arrow hv₁ ht₁ with ⟨body, rfl⟩
        exact ⟨_, .appAbs hv₂⟩
  | ite hc _ _ ihc _ _ =>
    subst hΓ
    right
    cases ihc rfl with
    | inl hv =>
      cases canonical_bool hv hc with
      | inl h => subst h; exact ⟨_, .ifTrue⟩
      | inr h => subst h; exact ⟨_, .ifFalse⟩
    | inr hstep =>
      rcases hstep with ⟨c', hc'⟩
      exact ⟨_, .ite hc'⟩
  | succ ht₁ ih =>
    subst hΓ
    cases ih rfl with
    | inl hv => exact Or.inl (.num (.succ (canonical_nat hv ht₁)))
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact Or.inr ⟨_, .succ ht₁'⟩
  | pred ht₁ ih =>
    subst hΓ
    right
    cases ih rfl with
    | inl hv =>
      cases canonical_nat hv ht₁ with
      | zero => exact ⟨_, .predZero⟩
      | succ hnv => exact ⟨_, .predSucc hnv⟩
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .pred ht₁'⟩
  | iszero ht₁ ih =>
    subst hΓ
    right
    cases ih rfl with
    | inl hv =>
      cases canonical_nat hv ht₁ with
      | zero => exact ⟨_, .iszeroZero⟩
      | succ hnv => exact ⟨_, .iszeroSucc hnv⟩
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .iszero ht₁'⟩
  | pair _ _ ih₁ ih₂ =>
    subst hΓ
    cases ih₁ rfl with
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact Or.inr ⟨_, .pair1 ht₁'⟩
    | inl hv₁ =>
      cases ih₂ rfl with
      | inr hstep =>
        rcases hstep with ⟨t₂', ht₂'⟩
        exact Or.inr ⟨_, .pair2 hv₁ ht₂'⟩
      | inl hv₂ => exact Or.inl (.pair hv₁ hv₂)
  | fst ht₁ ih =>
    subst hΓ
    right
    cases ih rfl with
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .proj1 ht₁'⟩
    | inl hv =>
      rcases canonical_prod hv ht₁ with ⟨v₁, v₂, rfl, hv₁, hv₂⟩
      exact ⟨_, .pairBeta1 hv₁ hv₂⟩
  | snd ht₁ ih =>
    subst hΓ
    right
    cases ih rfl with
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .proj2 ht₁'⟩
    | inl hv =>
      rcases canonical_prod hv ht₁ with ⟨v₁, v₂, rfl, hv₁, hv₂⟩
      exact ⟨_, .pairBeta2 hv₁ hv₂⟩
  | inl _ ih =>
    subst hΓ
    cases ih rfl with
    | inl hv => exact Or.inl (.inl hv)
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact Or.inr ⟨_, .inl ht₁'⟩
  | inr _ ih =>
    subst hΓ
    cases ih rfl with
    | inl hv => exact Or.inl (.inr hv)
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact Or.inr ⟨_, .inr ht₁'⟩
  | case ht₀ _ _ ih₀ _ _ =>
    subst hΓ
    right
    cases ih₀ rfl with
    | inr hstep =>
      rcases hstep with ⟨t₀', ht₀'⟩
      exact ⟨_, .case ht₀'⟩
    | inl hv =>
      cases canonical_sum hv ht₀ with
      | inl h =>
        rcases h with ⟨v₁, rfl, hv₁⟩
        exact ⟨_, .caseInl hv₁⟩
      | inr h =>
        rcases h with ⟨v₂, rfl, hv₂⟩
        exact ⟨_, .caseInr hv₂⟩
  | abort ht₁ ih =>
    subst hΓ
    right
    cases ih rfl with
    | inl hv => exact False.elim (no_empty_value hv ht₁)
    | inr hstep =>
      rcases hstep with ⟨t₁', ht₁'⟩
      exact ⟨_, .abort ht₁'⟩

/-- Preservation for the full STLC with Bool, Nat, Unit, products, sums, and Empty (Theorems 19.8(b), 20.10(b), Lemma 20.14). -/
theorem preservation {Γ : Ctx} {t t' : Tm} {T : Ty}
    (ht : HasType Γ t T) (hstep : Step t t') : HasType Γ t' T := by
  induction hstep generalizing Γ T with
  | appAbs _ =>
    cases ht with
    | app hf ha =>
      cases hf with
      | abs hbody => exact subst_preserves_typing hbody ha
  | app1 _ ih =>
    cases ht with
    | app hf ha => exact .app (ih hf) ha
  | app2 _ _ ih =>
    cases ht with
    | app hf ha => exact .app hf (ih ha)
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
  | pairBeta1 _ _ =>
    cases ht with
    | fst hp =>
      cases hp with
      | pair ht₁ _ => exact ht₁
  | pairBeta2 _ _ =>
    cases ht with
    | snd hp =>
      cases hp with
      | pair _ ht₂ => exact ht₂
  | proj1 _ ih =>
    cases ht with
    | fst hp => exact .fst (ih hp)
  | proj2 _ ih =>
    cases ht with
    | snd hp => exact .snd (ih hp)
  | pair1 _ ih =>
    cases ht with
    | pair ht₁ ht₂ => exact .pair (ih ht₁) ht₂
  | pair2 _ _ ih =>
    cases ht with
    | pair ht₁ ht₂ => exact .pair ht₁ (ih ht₂)
  | caseInl _ =>
    cases ht with
    | case ht₀ ht₁ _ =>
      cases ht₀ with
      | inl hv₀ => exact subst_preserves_typing ht₁ hv₀
  | caseInr _ =>
    cases ht with
    | case ht₀ _ ht₂ =>
      cases ht₀ with
      | inr hv₀ => exact subst_preserves_typing ht₂ hv₀
  | case _ ih =>
    cases ht with
    | case ht₀ ht₁ ht₂ => exact .case (ih ht₀) ht₁ ht₂
  | inl _ ih =>
    cases ht with
    | inl ht₁ => exact .inl (ih ht₁)
  | inr _ ih =>
    cases ht with
    | inr ht₁ => exact .inr (ih ht₁)
  | abort _ ih =>
    cases ht with
    | abort ht₁ => exact .abort (ih ht₁)

/-- Multi-step preservation along any evaluation path. -/
theorem preservation_steps {Γ : Ctx} {t t' : Tm} {T : Ty}
    (ht : HasType Γ t T) (hsteps : Steps t t') : HasType Γ t' T := by
  induction hsteps with
  | refl => exact ht
  | tail hstep _ ih => exact ih (preservation ht hstep)

/-- Type safety for the full STLC: no reachable term is stuck (Corollaries 19.10, 20.11, Lemma 20.14). -/
theorem safety {t t' : Tm} {T : Ty}
    (ht : HasType [] t T) (hsteps : Steps t t') :
    HasType [] t' T ∧ (Value t' ∨ ∃ t'', Step t' t'') := by
  have ht' := preservation_steps ht hsteps
  exact ⟨ht', progress ht'⟩

end PLBook.Lambda.STLC
