import PLBook.IMP.Denotation

open PLBook.IMP

-- 1. Compare stages 0, 1, and 2 for a loop that clears x in one iteration.
-- A stage must also account for the final guard test.
def guard08 : bexp := NOTEQUAL (.VAR "x") (.CONST 0)
def clear08 : Meaning := fun s => some (update "x" 0 s)
def oneStore08 : store := fun _ => 1
#eval (approx guard08 clear08 0 oneStore08).map (fun s => s "x")
#eval (approx guard08 clear08 1 oneStore08).map (fun s => s "x")
#eval (approx guard08 clear08 2 oneStore08).map (fun s => s "x")

-- 2. Two more stages preserve all the information from stage n.
-- Hint: use transitivity with the two consecutive comparisons.
example (b : bexp) (body : Meaning) (n : Nat) :
    MeaningLe (approx b body n) (approx b body (n + 2)) := by
  sorry

-- 3. Continuity lets unfolding commute with the supremum of this chain.
#check unfoldContinuous
example (b : bexp) (body : Meaning) :
    unfoldLoop b body (loopMeaning b body) =
      chainSup (fun n => unfoldLoop b body (approx b body n)) := by
  exact unfoldContinuous b body (approx b body) (approxIncreasing b body)

-- 4. Any fixed point lies above the least fixed point.
-- Hint: the second projection of loopLeastFixed states leastness.
example (b : bexp) (body candidate : Meaning) (fixed : unfoldLoop b body candidate = candidate) :
    MeaningLe (loopMeaning b body) candidate := by
  sorry
