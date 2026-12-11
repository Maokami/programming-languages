namespace PLBook.CEK

/-- Untyped lambda terms (Definition 16.2). -/
inductive Tm where
  | var (x : String)
  | lam (x : String) (b : Tm)
  | app (f a : Tm)
  deriving DecidableEq, Repr

/-- Number of nodes in the syntax tree of a term (Chapter 14, Definition 14.4). -/
def Tm.size : Tm → Nat
  | .var _ => 1
  | .lam _ b => 1 + b.size
  | .app f a => 1 + f.size + a.size

/-- Whether `y` occurs free in a term (Chapter 14, Definition 14.1). -/
def Tm.hasFree (y : String) : Tm → Bool
  | .var x => x == y
  | .lam x b => if x == y then false else b.hasFree y
  | .app f a => f.hasFree y || a.hasFree y

/- Machine values (closures) and environments defined simultaneously (Definition 16.3). -/
mutual
/-- A closure pairs a lambda abstraction with its defining environment. -/
inductive Clo where
  | mk (x : String) (b : Tm) (ρ : Env)
  deriving DecidableEq, Repr

/-- An environment is a finite association list from variable names to closures. -/
inductive Env where
  | nil
  | cons (x : String) (w : Clo) (ρ : Env)
  deriving DecidableEq, Repr
end

/-- Look up the most recent binding of `x` in an environment (shadowing earlier bindings). -/
def Env.lookup : Env → String → Option Clo
  | .nil, _ => none
  | .cons y w ρ, x => if x = y then some w else ρ.lookup x

/-- Membership in the domain of an environment. -/
def Env.inDom (ρ : Env) (x : String) : Prop :=
  (ρ.lookup x).isSome = true

/-- Continuations: evaluation contexts represented inside-out as a stack (Definition 16.9). -/
inductive Kont where
  | halt
  | arg (t : Tm) (ρ : Env) (k : Kont)
  | fn (w : Clo) (k : Kont)
  deriving DecidableEq, Repr

/-- CEK machine states: eval states `⟨t, ρ, κ⟩` and return states `⟪w, κ⟫` (Definition 16.10). -/
inductive State where
  | ev (t : Tm) (ρ : Env) (k : Kont)
  | ret (w : Clo) (k : Kont)
  deriving DecidableEq, Repr

/-- A final state has returned a closure to the empty continuation `halt`. -/
def State.isFinal : State → Prop
  | .ret _ .halt => True
  | _ => False

/- Simultaneous well-formedness of closures and environments (Definition 16.4). -/
mutual
/-- A closure is well formed when every free variable of its abstraction is bound in its environment. -/
inductive WFClo : Clo → Prop where
  | mk {x b ρ} :
      (∀ y, (Tm.lam x b).hasFree y = true → ρ.inDom y) →
      WFEnv ρ →
      WFClo (.mk x b ρ)

/-- An environment is well formed when every closure stored in it is well formed. -/
inductive WFEnv : Env → Prop where
  | nil : WFEnv .nil
  | cons {x w ρ} : WFClo w → WFEnv ρ → WFEnv (.cons x w ρ)
end

/-- Well-formedness of continuations. -/
inductive WFKont : Kont → Prop where
  | halt : WFKont .halt
  | arg {t ρ k} :
      (∀ y, t.hasFree y = true → ρ.inDom y) →
      WFEnv ρ →
      WFKont k →
      WFKont (.arg t ρ k)
  | fn {w k} :
      WFClo w →
      WFKont k →
      WFKont (.fn w k)

/-- Well-formedness of CEK machine states. -/
inductive WFState : State → Prop where
  | ev {t ρ k} :
      (∀ y, t.hasFree y = true → ρ.inDom y) →
      WFEnv ρ →
      WFKont k →
      WFState (.ev t ρ k)
  | ret {w k} :
      WFClo w →
      WFKont k →
      WFState (.ret w k)

/-- One-step CEK transition relation `⇒` (Definition 16.11). -/
inductive Step : State → State → Prop where
  | var {x ρ k w} : ρ.lookup x = some w → Step (.ev (.var x) ρ k) (.ret w k)
  | abs {x b ρ k} : Step (.ev (.lam x b) ρ k) (.ret (.mk x b ρ) k)
  | app {f a ρ k} : Step (.ev (.app f a) ρ k) (.ev f ρ (.arg a ρ k))
  | arg {w t ρ k} : Step (.ret w (.arg t ρ k)) (.ev t ρ (.fn w k))
  | call {w x b ρ k} : Step (.ret w (.fn (.mk x b ρ) k)) (.ev b (.cons x w ρ) k)

/-- Reflexive-transitive closure `⇒*` of CEK transitions. -/
inductive Star : State → State → Prop where
  | refl {s} : Star s s
  | tail {s₁ s₂ s₃} : Step s₁ s₂ → Star s₂ s₃ → Star s₁ s₃

/-- The four administrative CEK transitions (every rule except `M-Call`). -/
inductive AdminStep : State → State → Prop where
  | var {x ρ k w} : ρ.lookup x = some w → AdminStep (.ev (.var x) ρ k) (.ret w k)
  | abs {x b ρ k} : AdminStep (.ev (.lam x b) ρ k) (.ret (.mk x b ρ) k)
  | app {f a ρ k} : AdminStep (.ev (.app f a) ρ k) (.ev f ρ (.arg a ρ k))
  | arg {w t ρ k} : AdminStep (.ret w (.arg t ρ k)) (.ev t ρ (.fn w k))

/-- Weight of a continuation for the administrative termination measure. -/
def Kont.measure : Kont → Nat
  | .halt => 0
  | .arg t _ k => 2 * t.size + 1 + k.measure
  | .fn _ k => k.measure

/-- Measure on CEK states that strictly decreases on every administrative transition. -/
def State.measure : State → Nat
  | .ev t _ k => 2 * t.size + k.measure
  | .ret _ k => k.measure

/-- Every CEK transition is deterministic: each state has at most one successor. -/
theorem step_det {s s₁ s₂ : State} (h₁ : Step s s₁) (h₂ : Step s s₂) : s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- A final state has no outgoing transition. -/
theorem final_no_step {w : Clo} {s' : State} : ¬ Step (.ret w .halt) s' := by
  intro h
  cases h

/-- Multi-step CEK evaluation to a final state yields a unique closure. -/
theorem star_det_final : ∀ {s : State} {w₁ w₂ : Clo},
    Star s (.ret w₁ .halt) → Star s (.ret w₂ .halt) → w₁ = w₂ := by
  intro s w₁ w₂ h₁ h₂
  generalize heq₁ : State.ret w₁ .halt = t₁ at h₁
  induction h₁ generalizing w₁ w₂ with
  | refl =>
    subst heq₁
    cases h₂ with
    | refl => rfl
    | tail step _ => exact False.elim (final_no_step step)
  | tail step₁ _ ih =>
    cases h₂ with
    | refl => exact False.elim (final_no_step step₁)
    | tail step₂ rest₂ =>
      cases step_det step₁ step₂
      exact ih rest₂ heq₁

/-- Looking up a variable in a well-formed environment returns a well-formed closure. -/
theorem wfEnv_lookup {ρ : Env} {x : String} {w : Clo}
    (hρ : WFEnv ρ) (hl : ρ.lookup x = some w) : WFClo w := by
  match hρ with
  | .nil => simp [Env.lookup] at hl
  | .cons hw hρ' =>
    simp only [Env.lookup] at hl
    split at hl
    · cases hl; exact hw
    · exact wfEnv_lookup hρ' hl

/-- Every CEK transition preserves well-formedness (Theorem 16.17, step 1). -/
theorem wf_preservation {s s' : State} (hwf : WFState s) (hstep : Step s s') : WFState s' := by
  cases hstep with
  | var hl =>
    cases hwf with
    | ev _ hρ hk => exact .ret (wfEnv_lookup hρ hl) hk
  | abs =>
    cases hwf with
    | ev hfv hρ hk => exact .ret (.mk hfv hρ) hk
  | app =>
    cases hwf with
    | ev hfv hρ hk =>
      refine .ev ?_ hρ (.arg ?_ hρ hk)
      · intro y hy
        exact hfv y (by simp [Tm.hasFree, hy])
      · intro y hy
        exact hfv y (by simp [Tm.hasFree, hy])
  | arg =>
    cases hwf with
    | ret hw hk =>
      cases hk with
      | arg hfv hρ hk' => exact .ev hfv hρ (.fn hw hk')
  | @call w x b ρ k =>
    cases hwf with
    | ret hw hk =>
      cases hk with
      | fn hfn hk' =>
        cases hfn with
        | mk hfv hρ =>
          refine .ev ?_ (.cons hw hρ) hk'
          intro y hy
          by_cases hxy : y = x
          · subst hxy
            simp [Env.inDom, Env.lookup]
          · have hfree : (Tm.lam x b).hasFree y = true := by
              have hne : (x == y) = false := beq_false_of_ne (Ne.symm hxy)
              simp [Tm.hasFree, hne, hy]
            have hdom := hfv y hfree
            simp [Env.inDom, Env.lookup, hxy] at hdom ⊢
            exact hdom

/-- Every well-formed CEK state is either final or can take a step (Theorem 16.17, step 5). -/
theorem progress {s : State} (hwf : WFState s) : s.isFinal ∨ ∃ s', Step s s' := by
  cases hwf with
  | @ev t ρ k hfv hρ hk =>
    right
    cases t with
    | var x =>
      have hdom : ρ.inDom x := hfv x (by simp [Tm.hasFree])
      unfold Env.inDom at hdom
      cases hlookup : ρ.lookup x with
      | none => simp [hlookup] at hdom
      | some w => exact ⟨.ret w k, .var hlookup⟩
    | lam x b => exact ⟨.ret (.mk x b ρ) k, .abs⟩
    | app f a => exact ⟨.ev f ρ (.arg a ρ k), .app⟩
  | @ret w k hw hk =>
    cases hk with
    | halt => exact Or.inl trivial
    | @arg t ρ k' _ _ _ => exact Or.inr ⟨.ev t ρ (.fn w k'), .arg⟩
    | @fn wfn k' hfn _ =>
      cases wfn with
      | mk x b ρ => exact Or.inr ⟨.ev b (.cons x w ρ) k', .call⟩

/-- Every administrative step strictly decreases the state measure (Theorem 16.17, step 4). -/
theorem admin_measure_decreases {s s' : State} (h : AdminStep s s') :
    s'.measure < s.measure := by
  cases h with
  | var =>
    simp [State.measure, Tm.size]
  | abs =>
    simp [State.measure, Tm.size]
    omega
  | app =>
    simp [State.measure, Kont.measure, Tm.size]
    omega
  | arg =>
    simp [State.measure, Kont.measure]

/-- Closed initial state for a term with no free variables is well-formed. -/
theorem wf_initial {t : Tm} (hclosed : ∀ y, t.hasFree y = false) :
    WFState (.ev t .nil .halt) := by
  refine .ev ?_ .nil .halt
  intro y hy
  simp [hclosed y] at hy

/-- Worked trace of `t₀ = (K id) d` from Example 16.13 in 11 machine steps. -/
def tmK : Tm := .lam "x" (.lam "y" (.var "x"))
def tmId : Tm := .lam "z" (.var "z")
def tmD : Tm := .lam "u" (.app (.var "u") (.var "u"))
def tmT0 : Tm := .app (.app tmK tmId) tmD

theorem example_t0_trace :
    Star (.ev tmT0 .nil .halt) (.ret (.mk "z" (.var "z") .nil) .halt) := by
  apply Star.tail .app
  apply Star.tail .app
  apply Star.tail .abs
  apply Star.tail .arg
  apply Star.tail .abs
  apply Star.tail .call
  apply Star.tail .abs
  apply Star.tail .arg
  apply Star.tail .abs
  apply Star.tail .call
  apply Star.tail (.var (by rfl))
  exact .refl

end PLBook.CEK
