import PLBook.IMP.Correspondence
import PLBook.IMP.Denotation

open PLBook.IMP

-- 1. Inspect the correspondence theorem. Which side mentions a derivation?
#check executionIffDenotation

-- 2. Soundness: construct an execution and transport it to a denotation.
example (s : store) : denote (.SEQ .SKIP .SKIP) s = some s := by
  apply (executionIffDenotation _ _ _).mp
  exact .cexec_seq .cexec_skip .cexec_skip

-- 3. Completeness: compute the denotation of an assignment, then obtain a derivation.
-- Hint: use the reverse implication and close the resulting equality with rfl.
example (s : store) : cexec s (.ASSIGN "x" (.CONST 5)) (update "x" 5 s) := by
  sorry

-- 4. A missing denotational result rules out every terminating execution.
-- Hint: convert the alleged execution to a some result and rewrite with h.
example (c : com) (s : store) (h : denote c s = none) :
    ¬ ∃ t, cexec s c t := by
  sorry
