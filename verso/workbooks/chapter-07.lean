import PLBook.IMP.Denotation

open PLBook.IMP

-- 1. Warm-up: predict the value of x after updating the zero store.
def zeroStore07 : store := fun _ => 0
#eval update "x" 3 zeroStore07 "x"

-- 2. Sequencing passes the first command's result to the second command.
-- The second assignment reads the updated x.
example :
    denote (.SEQ (.ASSIGN "x" (.CONST 3)) (.ASSIGN "y" (.VAR "x"))) zeroStore07 =
      some (update "y" 3 (update "x" 3 zeroStore07)) := by
  rfl

-- 3. Confirm that a failed first computation never calls the second.
-- Hint: unfold extend at none.
example (next : Meaning) : extend next none = none := by
  sorry

-- 4. Improve the second computation while keeping the first one fixed.
-- Hint: sequencingMono needs an order proof for each computation.
#check sequencingMono
example (first old new : Meaning) (improved : MeaningLe old new) :
    MeaningLe (extend old ∘ first) (extend new ∘ first) := by
  sorry
