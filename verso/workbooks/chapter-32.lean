-- Chapter 32 workbook: fold uniqueness, fusion, and initiality (§§32.2–32.4).
import PLBook.IMP.Fold
import PLBook.Category.Algebra

open PLBook.IMP PLBook.Category

namespace Chapter32Workbook

-- 1. Both g and fold ops satisfy the constructor equations.
-- Use the uniqueness witness from uniqueFold to compare them.
theorem eqFold (ops : Operations A) (g : aexp → A)
    (hg : constructorEquations ops g) : g = fold ops := by
  sorry

-- 2. Show that applying φ after the first fold satisfies the target
-- constructor equations, then use eqFold.
example (A : Operations α) (B : Operations β) (φ : α → β)
    (hφ : A.Hom B φ) : φ ∘ fold A = fold B := by
  sorry

-- 3. Recover one step of Lambek's lemma: the composite of out and the
-- structure map agrees with the identity by initiality.
example {F : Type u → Type u} [Functor F] [LawfulFunctor F]
    (I : FAlg F) (hI : IsInitial I)
    (out : I.carrier → F I.carrier)
    (hout : I.IsHom ⟨F I.carrier, fun y => I.alg <$> y⟩ out) :
    I.alg ∘ out = id := by
  sorry

end Chapter32Workbook
