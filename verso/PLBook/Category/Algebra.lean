namespace PLBook.Category

/-- An `F`-algebra for an endofunctor `F` (Definition 32.10). -/
structure FAlg (F : Type u → Type u) [Functor F] where
  carrier : Type u
  alg : F carrier → carrier

/-- An `F`-algebra homomorphism `φ : A → B` (Definition 32.10). -/
def FAlg.IsHom {F : Type u → Type u} [Functor F] (A B : FAlg F)
    (φ : A.carrier → B.carrier) : Prop :=
  ∀ x, φ (A.alg x) = B.alg (φ <$> x)

/-- The identity function is an `F`-algebra homomorphism. -/
theorem FAlg.isHom_id {F : Type u → Type u} [Functor F] [LawfulFunctor F]
    (A : FAlg F) : A.IsHom A id := by
  intro x
  simp [id_map]

/-- Composition of `F`-algebra homomorphisms is an `F`-algebra homomorphism. -/
theorem FAlg.isHom_comp {F : Type u → Type u} [Functor F] [LawfulFunctor F]
    {A B C : FAlg F} {φ : A.carrier → B.carrier} {ψ : B.carrier → C.carrier}
    (hφ : A.IsHom B φ) (hψ : B.IsHom C ψ) : A.IsHom C (ψ ∘ φ) := by
  intro x
  simp only [Function.comp_apply, hφ x, hψ (φ <$> x), comp_map]

/-- An `F`-algebra `I` is initial when every `F`-algebra admits a unique homomorphism from `I` (Definition 32.10). -/
def IsInitial {F : Type u → Type u} [Functor F] (I : FAlg F) : Prop :=
  ∀ A : FAlg F, ∃ h, I.IsHom A h ∧ ∀ g, I.IsHom A g → g = h

/-- Lambek's lemma (Lemma 32.13): the structure map of an initial `F`-algebra is a bijection. -/
theorem lambek {F : Type u → Type u} [Functor F] [LawfulFunctor F]
    (I : FAlg F) (hI : IsInitial I) :
    ∃ out : I.carrier → F I.carrier,
      (∀ x, I.alg (out x) = x) ∧ (∀ y, out (I.alg y) = y) := by
  let FI : FAlg F := ⟨F I.carrier, fun y => I.alg <$> y⟩
  obtain ⟨out, hout, _⟩ := hI FI
  have hin : FI.IsHom I I.alg := fun _ => rfl
  have hcomp : I.IsHom I (I.alg ∘ out) := FAlg.isHom_comp hout hin
  obtain ⟨u, _, huniq⟩ := hI I
  have h_in_out : I.alg ∘ out = id :=
    (huniq (I.alg ∘ out) hcomp).trans (huniq id (FAlg.isHom_id I)).symm
  refine ⟨out, fun x => congrFun h_in_out x, fun y => ?_⟩
  calc
    out (I.alg y) = I.alg <$> (out <$> y) := hout y
    _ = (I.alg ∘ out) <$> y := (comp_map out I.alg y).symm
    _ = id <$> y := by rw [h_in_out]
    _ = y := id_map y

end PLBook.Category
