-- Chapter 18 workbook: contexts and substitution (§18.1–§18.3).
import PLBook.Lambda.STLC

open PLBook.Lambda.STLC

-- 1. In the de Bruijn representation index 0 refers to the head of the context.
example (A B : Ty) : HasType [A, B] (.var 0) A := by
  sorry

-- 2. Weaken the judgment from exercise 1 by adding a new head binding.
example (A B C : Ty) : HasType [C, A, B] (.var 1) A := by
  sorry

-- 3. A closed replacement for index 0 yields a judgment in the empty context.
--     Use the closed form of the substitution lemma.
example {A B : Ty} {body arg : Tm}
    (hbody : HasType [A] body B) (harg : HasType [] arg A) :
    HasType [] (body.subst0 arg) B := by
  sorry
