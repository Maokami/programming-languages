-- Chapter 19 workbook: STLC progress and preservation (§19.2–§19.4).
import PLBook.Lambda.STLC

open PLBook.Lambda.STLC

-- 1. Read the shape of a closed function value from its arrow type.
example {v : Tm} {A B : Ty} (hv : Value v) (ht : HasType [] v (.arrow A B)) :
    ∃ body, v = .abs A body := by
  sorry

-- 2. In the application case, use the function's canonical form to
--    exhibit a beta step when both the function and the argument are values.
example {f arg : Tm} {A B : Ty}
    (hf : HasType [] f (.arrow A B)) (vf : Value f) (va : Value arg) :
    ∃ next, Step (.app f arg) next := by
  sorry

-- 3. After a step, combine preservation and progress at the new term.
example {t t' : Tm} {T : Ty} (ht : HasType [] t T) (hs : Step t t') :
    HasType [] t' T ∧ (Value t' ∨ ∃ next, Step t' next) := by
  sorry
