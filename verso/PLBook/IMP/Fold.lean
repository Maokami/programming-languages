import PLBook.IMP.Language

namespace PLBook.IMP

structure Operations (A : Type u) where
  literal : Int → A
  variableName : ident → A
  add : A → A → A
  subtract : A → A → A

def fold (ops : Operations A) : aexp → A
  | .CONST n => ops.literal n
  | .VAR x => ops.variableName x
  | .PLUS a b => ops.add (fold ops a) (fold ops b)
  | .MINUS a b => ops.subtract (fold ops a) (fold ops b)

def constructorEquations (ops : Operations A) (f : aexp → A) : Prop :=
  (∀ n, f (.CONST n) = ops.literal n) ∧
  (∀ x, f (.VAR x) = ops.variableName x) ∧
  (∀ a b, f (.PLUS a b) = ops.add (f a) (f b)) ∧
  (∀ a b, f (.MINUS a b) = ops.subtract (f a) (f b))

/-- Existence and uniqueness for the four shared constructors (Theorem 32.4). -/
theorem uniqueFold (ops : Operations A) :
    ∃ h, constructorEquations ops h ∧ ∀ g, constructorEquations ops g → g = h := by
  refine ⟨fold ops, ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  intro g ⟨hl, hv, ha, hs⟩
  funext e
  induction e with
  | CONST n => exact hl n
  | VAR x => exact hv x
  | PLUS a b ih₁ ih₂ => simp only [ha, fold, ih₁, ih₂]
  | MINUS a b ih₁ ih₂ => simp only [hs, fold, ih₁, ih₂]

/-- Homomorphism between two expression algebras (Definition 32.6). -/
def Operations.Hom (A : Operations α) (B : Operations β) (φ : α → β) : Prop :=
  (∀ n, φ (A.literal n) = B.literal n) ∧
  (∀ x, φ (A.variableName x) = B.variableName x) ∧
  (∀ a b, φ (A.add a b) = B.add (φ a) (φ b)) ∧
  (∀ a b, φ (A.subtract a b) = B.subtract (φ a) (φ b))

/-- Fusion for expression folds (Lemma 32.8): a homomorphism after a fold is a fold. -/
theorem foldFusion (A : Operations α) (B : Operations β) (φ : α → β)
    (hφ : A.Hom B φ) : φ ∘ fold A = fold B := by
  obtain ⟨hl, hv, ha, hs⟩ := hφ
  obtain ⟨h, hh, huniq⟩ := uniqueFold B
  have hcomp : constructorEquations B (φ ∘ fold A) :=
    ⟨hl, hv, fun a b => ha (fold A a) (fold A b), fun a b => hs (fold A a) (fold A b)⟩
  have hfoldB : constructorEquations B (fold B) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact (huniq (φ ∘ fold A) hcomp).trans (huniq (fold B) hfoldB).symm

end PLBook.IMP
