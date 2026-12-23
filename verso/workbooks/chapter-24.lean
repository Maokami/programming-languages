-- Chapter 24 workbook: variance and algorithmic subtyping (§24.3, §24.7).
import PLBook.Lambda.Subtyping

open PLBook.Lambda.Subtyping

-- 1. The arrow rule reverses the domain premise and keeps the codomain premise.
example {A B : Ty} :
    Sub (.arrow .top B) (.arrow A .top) := by
  sorry

-- 2. Use the declarative arrow rule and convert the result to algorithmic subtyping.
example {A B : Ty} :
    SubA (.arrow .top B) (.arrow A .top) := by
  sorry

-- 3. Compose two declarative judgments via algorithmic transitivity.
--    Convert the result back using the distinct-label conditions from Theorem 24.20.
example {A B C : Ty} (hAB : Sub A B) (hBC : Sub B C)
    (hA : A.DistinctLabels) (hC : C.DistinctLabels) : Sub A C := by
  sorry
