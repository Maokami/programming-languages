-- Chapter 20 workbook: products and sums (§20.3–§20.5).
import PLBook.Lambda.STLC

open PLBook.Lambda.STLC

-- 1. Use the canonical form for a product value to justify a first projection.
example {p : Tm} {A B : Ty} (hv : Value p) (ht : HasType [] p (.prod A B)) :
    ∃ first, Step (.fst p) first := by
  sorry

-- 2. Use the canonical form for a sum value to select the branch that can step.
example {s left right : Tm} {A B : Ty} (hv : Value s) (ht : HasType [] s (.sum A B)) :
    ∃ next, Step (.case s left right) next := by
  sorry

-- 3. In the left branch, apply the substitution lemma to the selected payload.
example {Γ : Ctx} {A B : Ty} {payload left : Tm}
    (hp : HasType Γ payload A) (hl : HasType (A :: Γ) left B) :
    HasType Γ (left.subst0 payload) B := by
  sorry
