-- Chapter 22 workbook: substitutions and unification (§22.3–§22.4).
import PLBook.Lambda.Unify

open PLBook.Lambda.Unify

-- 1. Check whether variable 0 occurs inside the following arrow type.
example : (Ty.arr .nat (.var 0)).occurs 0 = true := by
  sorry

-- 2. Show that the substitution [0 ↦ Nat] solves the single constraint.
example : Unifies (Subst.single 0 .nat) [(Ty.var 0, Ty.nat)] := by
  sorry

-- 3. If a constraint set has any unifier, get a successful solver result
--    that is more general than the given unifier and itself solves the constraints.
example {constraints : List (Ty × Ty)} {solution : Subst}
    (h : Unifies solution constraints) :
    ∃ σ, unify constraints = some σ ∧ Unifies σ constraints ∧ MoreGeneral σ solution := by
  sorry
