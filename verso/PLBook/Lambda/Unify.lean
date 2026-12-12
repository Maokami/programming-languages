namespace PLBook.Lambda.Unify

/-- Types of the Bool/Nat/arrow fragment with type variables (C.5, §22.2). -/
inductive Ty where
  | var (n : Nat)
  | bool
  | nat
  | arr (a b : Ty)
  deriving DecidableEq, Repr

/-- A type substitution maps each type variable to a type (Definition 22.5(a)). -/
abbrev Subst := Nat → Ty

/-- The identity substitution `[]`. -/
def Subst.id : Subst := Ty.var

/-- Apply a substitution to a type (Definition 22.5(a)). -/
def Ty.subst (σ : Subst) : Ty → Ty
  | .var n => σ n
  | .bool => .bool
  | .nat => .nat
  | .arr a b => .arr (a.subst σ) (b.subst σ)

/-- Composition of substitutions: `(σ ∘ γ) T = σ (γ T)` (Definition 22.5(a)). -/
def Subst.comp (σ γ : Subst) : Subst :=
  fun n => (γ n).subst σ

/-- Single-variable substitution `[x ↦ T]`. -/
def Subst.single (x : Nat) (T : Ty) : Subst :=
  fun n => if n == x then T else .var n

/-- Occurs check: `true` iff `x ∈ FV(T)` (Definition 22.5(c)). -/
def Ty.occurs (x : Nat) : Ty → Bool
  | .var n => n == x
  | .bool => false
  | .nat => false
  | .arr a b => a.occurs x || b.occurs x

/-- Size of a type: number of syntax-tree nodes (§22.3). -/
def Ty.size : Ty → Nat
  | .var _ => 1
  | .bool => 1
  | .nat => 1
  | .arr a b => 1 + a.size + b.size

/-- List of type variables occurring in a type. -/
def Ty.vars : Ty → List Nat
  | .var n => [n]
  | .bool => []
  | .nat => []
  | .arr a b => a.vars ++ b.vars

/-- List of all type variables occurring in a constraint list. -/
def constraintVars : List (Ty × Ty) → List Nat
  | [] => []
  | (s, t) :: rest => s.vars ++ t.vars ++ constraintVars rest

/-- Total size of a constraint list (§22.3). -/
def constraintSize : List (Ty × Ty) → Nat
  | [] => 0
  | (s, t) :: rest => s.size + t.size + constraintSize rest

/-- Apply a substitution to every equation in a constraint list. -/
def substConstraints (σ : Subst) (C : List (Ty × Ty)) : List (Ty × Ty) :=
  C.map fun (s, t) => (s.subst σ, t.subst σ)

/-- `σ` unifies `C` when `σ S = σ T` for every `(S, T) ∈ C` (Definition 22.5(a)). -/
def Unifies (σ : Subst) (C : List (Ty × Ty)) : Prop :=
  ∀ p ∈ C, p.1.subst σ = p.2.subst σ

/-- `σ` is more general than `σ'` (`σ ⊑ σ'`) when `σ' = γ ∘ σ` for some `γ` (Definition 22.5(b)). -/
def MoreGeneral (σ σ' : Subst) : Prop :=
  ∃ γ : Subst, ∀ n, σ' n = (σ n).subst γ

/-! ### Basic properties of substitutions and variables -/

@[simp] theorem Ty.subst_id (T : Ty) : T.subst Subst.id = T := by
  induction T with
  | var _ => rfl
  | bool => rfl
  | nat => rfl
  | arr a b iha ihb => simp [Ty.subst, iha, ihb]

theorem Ty.subst_comp (σ γ : Subst) (T : Ty) :
    T.subst (Subst.comp σ γ) = (T.subst γ).subst σ := by
  induction T with
  | var _ => rfl
  | bool => rfl
  | nat => rfl
  | arr a b iha ihb => simp [Ty.subst, iha, ihb]

theorem Ty.subst_ext {σ₁ σ₂ : Subst} (h : ∀ n, σ₁ n = σ₂ n) (T : Ty) :
    T.subst σ₁ = T.subst σ₂ := by
  induction T with
  | var n => exact h n
  | bool => rfl
  | nat => rfl
  | arr a b iha ihb => simp [Ty.subst, iha, ihb]

theorem Ty.occurs_iff_mem_vars (x : Nat) (T : Ty) :
    T.occurs x = true ↔ x ∈ T.vars := by
  induction T with
  | var n =>
    simp only [Ty.occurs, Ty.vars, List.mem_singleton, beq_iff_eq]
    exact eq_comm
  | bool => simp [Ty.occurs, Ty.vars]
  | nat => simp [Ty.occurs, Ty.vars]
  | arr a b iha ihb => simp [Ty.occurs, Ty.vars, iha, ihb]

theorem Ty.subst_single_of_not_occurs {x : Nat} {S T : Ty} (h : T.occurs x = false) :
    T.subst (Subst.single x S) = T := by
  induction T with
  | var n =>
    simp [Ty.occurs] at h
    simp [Ty.subst, Subst.single, h]
  | bool => rfl
  | nat => rfl
  | arr a b iha ihb =>
    simp [Ty.occurs] at h
    simp [Ty.subst, iha h.1, ihb h.2]

theorem Ty.size_pos (T : Ty) : 0 < T.size := by
  cases T <;> simp [Ty.size] <;> omega

theorem Ty.size_le_subst (σ : Subst) (T : Ty) :
    ∀ x, T.occurs x = true → (σ x).size ≤ (T.subst σ).size := by
  induction T with
  | var n =>
    intro x hx
    simp [Ty.occurs] at hx
    subst hx
    exact Nat.le_refl _
  | bool => intro x hx; cases hx
  | nat => intro x hx; cases hx
  | arr a b iha ihb =>
    intro x hx
    simp [Ty.occurs] at hx
    cases hx with
    | inl ha =>
      have := iha x ha
      simp [Ty.subst, Ty.size]
      omega
    | inr hb =>
      have := ihb x hb
      simp [Ty.subst, Ty.size]
      omega

theorem Ty.size_lt_subst_of_occurs_ne (σ : Subst) {x : Nat} {T : Ty}
    (hocc : T.occurs x = true) (hne : T ≠ .var x) :
    (σ x).size < (T.subst σ).size := by
  cases T with
  | var n =>
    simp [Ty.occurs] at hocc
    subst hocc
    exact absurd rfl hne
  | bool => cases hocc
  | nat => cases hocc
  | arr a b =>
    simp [Ty.occurs] at hocc
    simp [Ty.subst, Ty.size]
    cases hocc with
    | inl ha =>
      have := a.size_le_subst σ x ha
      have := (b.subst σ).size_pos
      omega
    | inr hb =>
      have := b.size_le_subst σ x hb
      have := (a.subst σ).size_pos
      omega

/-! ### Solved-variable lemma (Lemma 22.7) -/

/-- Solved variable (Lemma 22.7): if `σ' X = σ' T`, then `σ' ([X ↦ T] U) = σ' U`. -/
theorem solved_var (σ' : Subst) (x : Nat) (T U : Ty)
    (h : σ' x = T.subst σ') :
    (U.subst (Subst.single x T)).subst σ' = U.subst σ' := by
  induction U with
  | var n =>
    by_cases hnx : n = x
    · subst hnx
      simp [Ty.subst, Subst.single, h]
    · simp [Ty.subst, Subst.single, hnx]
  | bool => rfl
  | nat => rfl
  | arr a b iha ihb =>
    simp [Ty.subst, iha, ihb]

/-! ### Lexicographic termination measure `(|FV(C)|, size(C))` (Theorem 22.8(a)) -/

private def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

private theorem mem_dedup {x : Nat} {l : List Nat} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    split
    · next h =>
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        cases List.mem_cons.mp hx with
        | inl hxa => subst hxa; exact h
        | inr hxs => exact hxs
    · simp [ih]

private theorem nodup_dedup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a as ih =>
    simp only [dedup]
    split
    · exact ih
    · next h =>
      rw [List.nodup_cons]
      exact ⟨fun hmem => h (mem_dedup.mp hmem), ih⟩

private theorem length_le_of_subset_nodup :
    ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := length_le_of_subset_nodup hnd.2 hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      rw [List.length_erase_of_mem ha]
      omega
    simp only [List.length_cons]
    omega

private theorem length_lt_of_ssubset_nodup {l₁ l₂ : List Nat}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (b : Nat) (hb₂ : b ∈ l₂) (hb₁ : b ∉ l₁) :
    l₁.length < l₂.length := by
  have hsub' : ∀ x ∈ l₁, x ∈ l₂.erase b := by
    intro x hx
    have hne : x ≠ b := fun h => hb₁ (h ▸ hx)
    exact (List.mem_erase_of_ne hne).mpr (hsub x hx)
  have hle := length_le_of_subset_nodup hnd hsub'
  have hpos : 0 < l₂.length := List.length_pos_of_mem hb₂
  rw [List.length_erase_of_mem hb₂] at hle
  omega

/-- Number of distinct type variables `|FV(C)|` occurring in `C`. -/
def numVars (C : List (Ty × Ty)) : Nat :=
  (dedup (constraintVars C)).length

private theorem mem_vars_subst_single {x y : Nat} {S U : Ty}
    (hy : y ∈ (U.subst (Subst.single x S)).vars) :
    (y ∈ U.vars ∨ y ∈ S.vars) ∧ (S.occurs x = false → y ≠ x) := by
  induction U with
  | var n =>
    by_cases hnx : n = x
    · subst hnx
      simp [Ty.subst, Subst.single] at hy
      refine ⟨Or.inr hy, fun hocc hyx => ?_⟩
      subst hyx
      have := (Ty.occurs_iff_mem_vars y S).mpr hy
      rw [hocc] at this
      cases this
    · simp [Ty.subst, Subst.single, hnx, Ty.vars] at hy
      subst hy
      exact ⟨Or.inl (by simp [Ty.vars]), fun _ => hnx⟩
  | bool => simp [Ty.subst, Ty.vars] at hy
  | nat => simp [Ty.subst, Ty.vars] at hy
  | arr a b iha ihb =>
    simp [Ty.subst, Ty.vars] at hy
    cases hy with
    | inl hya =>
      have ⟨h1, h2⟩ := iha hya
      exact ⟨h1.elim (fun h => Or.inl (by simp [Ty.vars, h])) Or.inr, h2⟩
    | inr hyb =>
      have ⟨h1, h2⟩ := ihb hyb
      exact ⟨h1.elim (fun h => Or.inl (by simp [Ty.vars, h])) Or.inr, h2⟩

private theorem mem_constraintVars_subst_single {x y : Nat} {S : Ty} {C : List (Ty × Ty)}
    (hy : y ∈ constraintVars (substConstraints (Subst.single x S) C)) :
    (y ∈ constraintVars C ∨ y ∈ S.vars) ∧ (S.occurs x = false → y ≠ x) := by
  induction C with
  | nil => simp [substConstraints, constraintVars] at hy
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp [substConstraints, constraintVars] at hy
    rcases hy with hyu | hyv | hyr
    · have ⟨h1, h2⟩ := mem_vars_subst_single hyu
      exact ⟨h1.elim (fun h => Or.inl (by simp [constraintVars, h])) Or.inr, h2⟩
    · have ⟨h1, h2⟩ := mem_vars_subst_single hyv
      exact ⟨h1.elim (fun h => Or.inl (by simp [constraintVars, h])) Or.inr, h2⟩
    · have ⟨h1, h2⟩ := ih hyr
      exact ⟨h1.elim (fun h => Or.inl (by simp [constraintVars, h])) Or.inr, h2⟩

private theorem numVars_subst_lt_left {x : Nat} {t : Ty} {rest : List (Ty × Ty)}
    (hocc : t.occurs x = false) :
    numVars (substConstraints (Subst.single x t) rest) < numVars ((.var x, t) :: rest) := by
  apply length_lt_of_ssubset_nodup (nodup_dedup _) _ x
  · rw [mem_dedup]
    simp [constraintVars, Ty.vars]
  · intro hx
    rw [mem_dedup] at hx
    exact (mem_constraintVars_subst_single hx).2 hocc rfl
  · intro y hy
    rw [mem_dedup] at hy ⊢
    have ⟨hmem, _⟩ := mem_constraintVars_subst_single hy
    simp [constraintVars, Ty.vars]
    cases hmem with
    | inl h => exact Or.inr (Or.inr h)
    | inr h => exact Or.inr (Or.inl h)

private theorem numVars_subst_lt_right {x : Nat} {s : Ty} {rest : List (Ty × Ty)}
    (hocc : s.occurs x = false) :
    numVars (substConstraints (Subst.single x s) rest) < numVars ((s, .var x) :: rest) := by
  apply length_lt_of_ssubset_nodup (nodup_dedup _) _ x
  · rw [mem_dedup]
    simp [constraintVars, Ty.vars]
  · intro hx
    rw [mem_dedup] at hx
    exact (mem_constraintVars_subst_single hx).2 hocc rfl
  · intro y hy
    rw [mem_dedup] at hy ⊢
    have ⟨hmem, _⟩ := mem_constraintVars_subst_single hy
    simp [constraintVars, Ty.vars]
    cases hmem with
    | inl h => exact Or.inr (Or.inr h)
    | inr h => exact Or.inl h

private theorem numVars_tail_le (p : Ty × Ty) (rest : List (Ty × Ty)) :
    numVars rest ≤ numVars (p :: rest) := by
  apply length_le_of_subset_nodup (nodup_dedup _)
  intro y hy
  rw [mem_dedup] at hy ⊢
  rcases p with ⟨s, t⟩
  simp [constraintVars, hy]

private theorem numVars_arr_le (s₁ s₂ t₁ t₂ : Ty) (rest : List (Ty × Ty)) :
    numVars ((s₁, t₁) :: (s₂, t₂) :: rest) ≤ numVars ((.arr s₁ s₂, .arr t₁ t₂) :: rest) := by
  apply length_le_of_subset_nodup (nodup_dedup _)
  intro y hy
  rw [mem_dedup] at hy ⊢
  simp [constraintVars, Ty.vars] at hy ⊢
  rcases hy with h | h | h | h | h <;> simp [h]

/-! ### The unification algorithm (Definition 22.5(c), Theorem 22.8(a)) -/

/-- Unification algorithm returning a principal unifier or `none` (Definition 22.5(c)).
    Termination (Theorem 22.8(a)) is certified by the lexicographic degree `(numVars C, constraintSize C)`. -/
def unify : List (Ty × Ty) → Option Subst
  | [] => some Subst.id
  | (s, t) :: rest =>
    if s = t then
      unify rest
    else
      match s, t with
      | .var x, t =>
        if t.occurs x then
          none
        else
          (unify (substConstraints (Subst.single x t) rest)).map
            (fun σ₁ => Subst.comp σ₁ (Subst.single x t))
      | s, .var x =>
        if s.occurs x then
          none
        else
          (unify (substConstraints (Subst.single x s) rest)).map
            (fun σ₁ => Subst.comp σ₁ (Subst.single x s))
      | .arr s₁ s₂, .arr t₁ t₂ =>
        unify ((s₁, t₁) :: (s₂, t₂) :: rest)
      | _, _ => none
termination_by C => (numVars C, constraintSize C)
decreasing_by
  · have hle := numVars_tail_le (s, t) rest
    have hs := s.size_pos
    have ht := t.size_pos
    exact Prod.Lex.right' _ hle (by simp [constraintSize]; omega)
  · have hocc' : t.occurs x = false := by cases h : t.occurs x <;> simp_all
    exact Prod.Lex.left _ _ (numVars_subst_lt_left hocc')
  · have hocc' : s.occurs x = false := by cases h : s.occurs x <;> simp_all
    exact Prod.Lex.left _ _ (numVars_subst_lt_right hocc')
  · have hle := numVars_arr_le s₁ s₂ t₁ t₂ rest
    exact Prod.Lex.right' _ hle (by simp [constraintSize, Ty.size]; omega)

/-! ### Soundness and completeness (Theorem 22.8(b)–(c)) -/

/-- Soundness of unification (Theorem 22.8(b)): if `unify C = some σ`, then `σ` unifies `C`. -/
theorem unify_sound {C : List (Ty × Ty)} {σ : Subst}
    (h : unify C = some σ) : Unifies σ C := by
  fun_induction unify C generalizing σ with
  | case1 =>
    intro p hp; cases hp
  | case2 rest s ih =>
    have hrest := ih h
    intro p hp
    cases List.mem_cons.mp hp with
    | inl hp0 => subst hp0; rfl
    | inr hpr => exact hrest p hpr
  | case3 => simp at h
  | case4 rest x t hocc hne ih =>
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨σ₁, hunif, rfl⟩
    have hrest := ih hunif
    have hocc' : t.occurs x = false := by cases h : t.occurs x <;> simp_all
    intro p hp
    cases List.mem_cons.mp hp with
    | inl hp0 =>
      subst hp0
      rw [Ty.subst_comp, Ty.subst_comp]
      simp [Ty.subst, Subst.single, Ty.subst_single_of_not_occurs hocc']
    | inr hpr =>
      rw [Ty.subst_comp, Ty.subst_comp]
      have hmem : (p.1.subst (Subst.single x t), p.2.subst (Subst.single x t)) ∈
          substConstraints (Subst.single x t) rest :=
        List.mem_map.mpr ⟨p, hpr, rfl⟩
      exact hrest _ hmem
  | case5 => simp at h
  | case6 rest s x _ hocc hne ih =>
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨σ₁, hunif, rfl⟩
    have hrest := ih hunif
    have hocc' : s.occurs x = false := by cases h : s.occurs x <;> simp_all
    intro p hp
    cases List.mem_cons.mp hp with
    | inl hp0 =>
      subst hp0
      rw [Ty.subst_comp, Ty.subst_comp]
      simp [Ty.subst, Subst.single, Ty.subst_single_of_not_occurs hocc']
    | inr hpr =>
      rw [Ty.subst_comp, Ty.subst_comp]
      have hmem : (p.1.subst (Subst.single x s), p.2.subst (Subst.single x s)) ∈
          substConstraints (Subst.single x s) rest :=
        List.mem_map.mpr ⟨p, hpr, rfl⟩
      exact hrest _ hmem
  | case7 rest s₁ s₂ t₁ t₂ hne ih =>
    have hrest := ih h
    intro p hp
    cases List.mem_cons.mp hp with
    | inl hp0 =>
      subst hp0
      have h1 := hrest (s₁, t₁) (List.mem_cons_self ..)
      have h2 := hrest (s₂, t₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp [Ty.subst, h1, h2]
    | inr hpr =>
      exact hrest p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpr))
  | case8 => simp at h

/-- Completeness and principality of unification (Theorem 22.8(c)):
    if `σ'` unifies `C`, then `unify C` succeeds with some `σ ⊑ σ'`. -/
theorem unify_complete {C : List (Ty × Ty)} {σ' : Subst}
    (h : Unifies σ' C) :
    ∃ σ, unify C = some σ ∧ MoreGeneral σ σ' := by
  fun_induction unify C generalizing σ' with
  | case1 =>
    refine ⟨Subst.id, rfl, σ', fun _ => rfl⟩
  | case2 rest s ih =>
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
  | case3 rest x t hocc hne =>
    have hhead : σ' x = t.subst σ' := h (.var x, t) (List.mem_cons_self ..)
    have htne : t ≠ .var x := fun he => hne he.symm
    have hlt := Ty.size_lt_subst_of_occurs_ne σ' hocc htne
    rw [hhead] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  | case4 rest x t hocc hne ih =>
    have hhead : σ' x = t.subst σ' := h (.var x, t) (List.mem_cons_self ..)
    have hrest' : Unifies σ' (substConstraints (Subst.single x t) rest) := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨⟨u, v⟩, huv, rfl⟩
      rw [solved_var σ' x t u hhead, solved_var σ' x t v hhead]
      exact h (u, v) (List.mem_cons_of_mem _ huv)
    rcases ih hrest' with ⟨σ₁, hunif, γ, hγ⟩
    refine ⟨Subst.comp σ₁ (Subst.single x t), by simp [hunif], γ, fun z => ?_⟩
    by_cases hzx : z = x
    · subst hzx
      simp only [Subst.comp, Subst.single, beq_self_eq_true, ↓reduceIte]
      rw [← Ty.subst_comp]
      rw [Ty.subst_ext (σ₁ := Subst.comp γ σ₁) (σ₂ := σ') (fun n => (hγ n).symm)]
      exact hhead
    · simp only [Subst.comp, Subst.single, beq_iff_eq, hzx, ↓reduceIte, Ty.subst]
      exact hγ z
  | case5 rest s x _ hocc hne =>
    have hhead : s.subst σ' = σ' x := h (s, .var x) (List.mem_cons_self ..)
    have hlt := Ty.size_lt_subst_of_occurs_ne σ' hocc hne
    rw [← hhead] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  | case6 rest s x _ hocc hne ih =>
    have hhead : σ' x = s.subst σ' := (h (s, .var x) (List.mem_cons_self ..)).symm
    have hrest' : Unifies σ' (substConstraints (Subst.single x s) rest) := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨⟨u, v⟩, huv, rfl⟩
      rw [solved_var σ' x s u hhead, solved_var σ' x s v hhead]
      exact h (u, v) (List.mem_cons_of_mem _ huv)
    rcases ih hrest' with ⟨σ₁, hunif, γ, hγ⟩
    refine ⟨Subst.comp σ₁ (Subst.single x s), by simp [hunif], γ, fun z => ?_⟩
    by_cases hzx : z = x
    · subst hzx
      simp only [Subst.comp, Subst.single, beq_self_eq_true, ↓reduceIte]
      rw [← Ty.subst_comp]
      rw [Ty.subst_ext (σ₁ := Subst.comp γ σ₁) (σ₂ := σ') (fun n => (hγ n).symm)]
      exact hhead
    · simp only [Subst.comp, Subst.single, beq_iff_eq, hzx, ↓reduceIte, Ty.subst]
      exact hγ z
  | case7 rest s₁ s₂ t₁ t₂ hne ih =>
    have hhead : (Ty.arr s₁ s₂).subst σ' = (Ty.arr t₁ t₂).subst σ' :=
      h (.arr s₁ s₂, .arr t₁ t₂) (List.mem_cons_self ..)
    simp [Ty.subst] at hhead
    have hrest' : Unifies σ' ((s₁, t₁) :: (s₂, t₂) :: rest) := by
      intro p hp
      cases List.mem_cons.mp hp with
      | inl hp1 => subst hp1; exact hhead.1
      | inr hp' =>
        cases List.mem_cons.mp hp' with
        | inl hp2 => subst hp2; exact hhead.2
        | inr hpr => exact h p (List.mem_cons_of_mem _ hpr)
    exact ih hrest'
  | case8 s t rest hne hno1 hno2 hno3 =>
    have hhead : s.subst σ' = t.subst σ' := h (s, t) (List.mem_cons_self ..)
    cases s with
    | var x => exact absurd rfl (hno1 x)
    | bool =>
      cases t with
      | var x => exact absurd rfl (hno2 x)
      | bool => exact absurd rfl hne
      | nat => cases hhead
      | arr _ _ => cases hhead
    | nat =>
      cases t with
      | var x => exact absurd rfl (hno2 x)
      | bool => cases hhead
      | nat => exact absurd rfl hne
      | arr _ _ => cases hhead
    | arr s₁ s₂ =>
      cases t with
      | var x => exact absurd rfl (hno2 x)
      | bool => cases hhead
      | nat => cases hhead
      | arr t₁ t₂ => exact absurd rfl (hno3 s₁ s₂ t₁ t₂ rfl)

end PLBook.Lambda.Unify
