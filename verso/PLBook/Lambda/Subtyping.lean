namespace PLBook.Lambda.Subtyping

/-- Types for the subtyping calculus: base types, `Top`, functions, and records (Definition 24.1). -/
inductive Ty where
  | bool
  | nat
  | unit
  | top
  | arrow (T₁ T₂ : Ty)
  | rcd (fs : List (String × Ty))
  deriving Repr

/-- Size of a type, used as the induction measure for algorithmic transitivity (Exercise 24.5). -/
def Ty.size : Ty → Nat
  | .bool => 1
  | .nat => 1
  | .unit => 1
  | .top => 1
  | .arrow T₁ T₂ => 1 + T₁.size + T₂.size
  | .rcd fs => 1 + fieldsSize fs
where
  fieldsSize : List (String × Ty) → Nat
  | [] => 0
  | (_, T) :: rest => 1 + T.size + fieldsSize rest

private theorem size_lt_fieldsSize {l : String} {T : Ty} {fs : List (String × Ty)}
    (h : (l, T) ∈ fs) : T.size < Ty.size.fieldsSize fs := by
  induction fs with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, U⟩
    simp only [Ty.size.fieldsSize]
    cases List.mem_cons.mp h with
    | inl hEq => cases hEq; omega
    | inr hMem => have := ih hMem; omega

private theorem size_lt_rcd {l : String} {T : Ty} {fs : List (String × Ty)}
    (h : (l, T) ∈ fs) : T.size < (Ty.rcd fs).size := by
  have := size_lt_fieldsSize h
  simp only [Ty.size]
  omega

/-- Well-formedness of record labels: every record type has pairwise distinct labels (Definition 24.1). -/
def Ty.DistinctLabels : Ty → Prop
  | .bool => True
  | .nat => True
  | .unit => True
  | .top => True
  | .arrow T₁ T₂ => T₁.DistinctLabels ∧ T₂.DistinctLabels
  | .rcd fs => (fs.map Prod.fst).Nodup ∧ ∀ l T, (l, T) ∈ fs → T.DistinctLabels
termination_by T => T.size
decreasing_by
  · simp [Ty.size]; omega
  · simp [Ty.size]; omega
  · exact size_lt_rcd ‹_›

/-- Algorithmic subtyping `⊢ₐ S <: T` (Definition 24.19). -/
def SubA : Ty → Ty → Prop
  | _, .top => True
  | .bool, .bool => True
  | .nat, .nat => True
  | .unit, .unit => True
  | .arrow S₁ S₂, .arrow T₁ T₂ => SubA T₁ S₁ ∧ SubA S₂ T₂
  | .rcd fs, .rcd gs => ∀ l T, (l, T) ∈ gs → ∃ S, ∃ (_ : (l, S) ∈ fs), SubA S T
  | _, _ => False
termination_by S T => S.size + T.size
decreasing_by
  · simp [Ty.size]; omega
  · simp [Ty.size]; omega
  · have h1 := size_lt_rcd ‹(l, S) ∈ fs›
    have h2 := size_lt_rcd ‹(l, T) ∈ gs›
    omega

mutual
/-- Declarative subtyping `S <: T` (Definition 24.5). -/
inductive Sub : Ty → Ty → Prop where
  | refl (S : Ty) : Sub S S
  | trans {S U T : Ty} : Sub S U → Sub U T → Sub S T
  | top (S : Ty) : Sub S .top
  | arrow {S₁ S₂ T₁ T₂ : Ty} :
      Sub T₁ S₁ → Sub S₂ T₂ → Sub (.arrow S₁ S₂) (.arrow T₁ T₂)
  | rcdWidth (fs extra : List (String × Ty)) :
      Sub (.rcd (fs ++ extra)) (.rcd fs)
  | rcdDepth {fs gs : List (String × Ty)} :
      SubFields fs gs → Sub (.rcd fs) (.rcd gs)
  | rcdPerm {fs gs : List (String × Ty)} :
      fs.Perm gs → Sub (.rcd fs) (.rcd gs)

/-- Pointwise field subtyping for `S-RcdDepth` (Definition 24.5). -/
inductive SubFields : List (String × Ty) → List (String × Ty) → Prop where
  | nil : SubFields [] []
  | cons {l : String} {S T : Ty} {fs gs : List (String × Ty)} :
      Sub S T → SubFields fs gs → SubFields ((l, S) :: fs) ((l, T) :: gs)
end

/-- Reflexivity of algorithmic subtyping (Theorem 24.20, step 3 / Exercise 24.4). -/
theorem SubA.refl (S : Ty) : SubA S S := by
  match S with
  | .bool => simp [SubA]
  | .nat => simp [SubA]
  | .unit => simp [SubA]
  | .top => simp [SubA]
  | .arrow T₁ T₂ =>
    rw [SubA]
    exact ⟨SubA.refl T₁, SubA.refl T₂⟩
  | .rcd fs =>
    rw [SubA]
    intro l T hMem
    exact ⟨T, hMem, SubA.refl T⟩
termination_by S.size
decreasing_by
  · simp [Ty.size]; omega
  · simp [Ty.size]; omega
  · exact size_lt_rcd hMem

/-- Transitivity of algorithmic subtyping (Theorem 24.20, step 4 / Exercise 24.5),
    proved by well-founded induction on the size of the middle type `U`. -/
theorem SubA.trans {S U T : Ty} (hSU : SubA S U) (hUT : SubA U T) : SubA S T := by
  match U, T with
  | _, .top => simp [SubA]
  | .bool, .bool =>
    cases S <;> simp [SubA] at hSU ⊢
  | .nat, .nat =>
    cases S <;> simp [SubA] at hSU ⊢
  | .unit, .unit =>
    cases S <;> simp [SubA] at hSU ⊢
  | .arrow U₁ U₂, .arrow T₁ T₂ =>
    cases S with
    | arrow S₁ S₂ =>
      rw [SubA] at hSU hUT ⊢
      exact ⟨SubA.trans hUT.1 hSU.1, SubA.trans hSU.2 hUT.2⟩
    | _ => simp [SubA] at hSU
  | .rcd us, .rcd ts =>
    cases S with
    | rcd ss =>
      rw [SubA] at hSU hUT ⊢
      intro l Tᵢ hTᵢ
      rcases hUT l Tᵢ hTᵢ with ⟨Uᵢ, hUᵢ, hUᵢTᵢ⟩
      rcases hSU l Uᵢ hUᵢ with ⟨Sᵢ, hSᵢ, hSᵢUᵢ⟩
      exact ⟨Sᵢ, hSᵢ, SubA.trans hSᵢUᵢ hUᵢTᵢ⟩
    | _ => simp [SubA] at hSU
  | .bool, .nat | .bool, .unit | .bool, .arrow _ _ | .bool, .rcd _
  | .nat, .bool | .nat, .unit | .nat, .arrow _ _ | .nat, .rcd _
  | .unit, .bool | .unit, .nat | .unit, .arrow _ _ | .unit, .rcd _
  | .top, .bool | .top, .nat | .top, .unit | .top, .arrow _ _ | .top, .rcd _
  | .arrow _ _, .bool | .arrow _ _, .nat | .arrow _ _, .unit | .arrow _ _, .rcd _
  | .rcd _, .bool | .rcd _, .nat | .rcd _, .unit | .rcd _, .arrow _ _ =>
    simp [SubA] at hUT
termination_by U.size
decreasing_by
  · simp [Ty.size]; omega
  · simp [Ty.size]; omega
  · exact size_lt_rcd hUᵢ

mutual
/-- Completeness of algorithmic subtyping (Theorem 24.20, `⇒`):
    every declarative derivation `S <: T` has an algorithmic derivation `⊢ₐ S <: T`. -/
theorem sub_to_subA {S T : Ty} : Sub S T → SubA S T
  | .refl S => SubA.refl S
  | .trans h₁ h₂ => SubA.trans (sub_to_subA h₁) (sub_to_subA h₂)
  | .top _ => by simp [SubA]
  | .arrow h₁ h₂ => by
    rw [SubA]
    exact ⟨sub_to_subA h₁, sub_to_subA h₂⟩
  | .rcdWidth fs extra => by
    rw [SubA]
    intro l T hMem
    exact ⟨T, List.mem_append_left extra hMem, SubA.refl T⟩
  | .rcdDepth hAll => by
    rw [SubA]
    exact subFields_to_subA hAll
  | .rcdPerm hPerm => by
    rw [SubA]
    intro l T hMem
    exact ⟨T, hPerm.mem_iff.mpr hMem, SubA.refl T⟩

private theorem subFields_to_subA {fs gs : List (String × Ty)} :
    SubFields fs gs → ∀ l T, (l, T) ∈ gs → ∃ S, ∃ (_ : (l, S) ∈ fs), SubA S T
  | .nil, _, _, hMem => nomatch hMem
  | .cons hST hRest, l', T', hMem =>
    match List.mem_cons.mp hMem with
    | Or.inl hEq =>
      have ⟨hl, hT⟩ := Prod.mk.inj hEq
      hl ▸ hT ▸ ⟨_, List.mem_cons_self .., sub_to_subA hST⟩
    | Or.inr hIn =>
        let ⟨Sᵢ, hSᵢ, hSub⟩ := subFields_to_subA hRest l' T' hIn
        ⟨Sᵢ, List.mem_cons_of_mem _ hSᵢ, hSub⟩
end

private theorem perm_pull_prefix :
    ∀ {gs fs : List (String × Ty)},
      (gs.map Prod.fst).Nodup →
      (∀ l T, (l, T) ∈ gs → ∃ S, (l, S) ∈ fs ∧ Sub S T) →
      ∃ pre extra, fs.Perm (pre ++ extra) ∧ SubFields pre gs
  | [], fs, _, _ => ⟨[], fs, List.Perm.refl fs, SubFields.nil⟩
  | (l, T) :: gs', fs, hnd, hmatch => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hmatch l T (List.mem_cons_self ..) with ⟨S, hSin, hST⟩
    rcases List.append_of_mem hSin with ⟨l₁, l₂, rfl⟩
    have hperm1 : (l₁ ++ (l, S) :: l₂).Perm ((l, S) :: (l₁ ++ l₂)) :=
      List.perm_middle
    have hmatch' : ∀ l' T', (l', T') ∈ gs' → ∃ S', (l', S') ∈ l₁ ++ l₂ ∧ Sub S' T' := by
      intro l' T' hmem'
      rcases hmatch l' T' (List.mem_cons_of_mem _ hmem') with ⟨S', hS'in, hS'T'⟩
      have hne_l : l' ≠ l := by
        intro heq
        subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(l', T'), hmem', rfl⟩)
      simp only [List.mem_append, List.mem_cons] at hS'in ⊢
      rcases hS'in with h1 | hEq | h2
      · exact ⟨S', Or.inl h1, hS'T'⟩
      · exact absurd (congrArg Prod.fst hEq) hne_l
      · exact ⟨S', Or.inr h2, hS'T'⟩
    rcases perm_pull_prefix hnd.2 hmatch' with ⟨pre', extra', hperm2, hFields'⟩
    refine ⟨(l, S) :: pre', extra', ?_, SubFields.cons hST hFields'⟩
    exact hperm1.trans (List.Perm.cons (l, S) hperm2)

/-- Soundness of algorithmic subtyping (Theorem 24.20, `⇐`):
    for types with distinct record labels, every algorithmic derivation `⊢ₐ S <: T`
    yields a declarative derivation `S <: T`. -/
theorem subA_to_sub {S T : Ty} (h : SubA S T)
    (hS : S.DistinctLabels) (hT : T.DistinctLabels) : Sub S T := by
  match S, T with
  | s, .top => exact .top s
  | .bool, .bool => exact .refl .bool
  | .nat, .nat => exact .refl .nat
  | .unit, .unit => exact .refl .unit
  | .arrow S₁ S₂, .arrow T₁ T₂ =>
    rw [SubA] at h
    rw [Ty.DistinctLabels] at hS hT
    exact .arrow (subA_to_sub h.1 hT.1 hS.1) (subA_to_sub h.2 hS.2 hT.2)
  | .rcd fs, .rcd gs =>
    rw [SubA] at h
    rw [Ty.DistinctLabels] at hS hT
    have hmatch : ∀ l U, (l, U) ∈ gs → ∃ V, (l, V) ∈ fs ∧ Sub V U := by
      intro l U hU
      rcases h l U hU with ⟨V, hV, hVU⟩
      exact ⟨V, hV, subA_to_sub hVU (hS.2 l V hV) (hT.2 l U hU)⟩
    rcases perm_pull_prefix hT.1 hmatch with ⟨pre, extra, hperm, hFields⟩
    exact Sub.trans (.rcdPerm hperm) (Sub.trans (.rcdWidth pre extra) (.rcdDepth hFields))
  | .bool, .nat | .bool, .unit | .bool, .arrow _ _ | .bool, .rcd _
  | .nat, .bool | .nat, .unit | .nat, .arrow _ _ | .nat, .rcd _
  | .unit, .bool | .unit, .nat | .unit, .arrow _ _ | .unit, .rcd _
  | .top, .bool | .top, .nat | .top, .unit | .top, .arrow _ _ | .top, .rcd _
  | .arrow _ _, .bool | .arrow _ _, .nat | .arrow _ _, .unit | .arrow _ _, .rcd _
  | .rcd _, .bool | .rcd _, .nat | .rcd _, .unit | .rcd _, .arrow _ _ =>
    simp [SubA] at h
termination_by S.size + T.size
decreasing_by
  · simp [Ty.size]; omega
  · simp [Ty.size]; omega
  · have h1 := size_lt_rcd hV
    have h2 := size_lt_rcd hU
    omega

/-- Equivalence of declarative and algorithmic subtyping (Theorem 24.20):
    on well-formed types (distinct record labels), `S <: T ↔ ⊢ₐ S <: T`. -/
theorem sub_iff_subA {S T : Ty}
    (hS : S.DistinctLabels) (hT : T.DistinctLabels) :
    Sub S T ↔ SubA S T :=
  ⟨sub_to_subA, fun h => subA_to_sub h hS hT⟩

end PLBook.Lambda.Subtyping
