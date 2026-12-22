import PLBook.IMP.Hoare

open PLBook.IMP

def invariant11 : Assertion := fun s => s "y" = 7
def guard11 : bexp := NOTEQUAL (.VAR "x") (.CONST 0)
def clearLoop11 : acom := .loop invariant11 guard11 (.assign "x" (.CONST 0))
def post11 : Assertion := fun s => s "y" = 7 ∧ beval s guard11 = false

-- 1. Inspect the computed precondition. The generator uses the supplied invariant.
#check pre
example : pre clearLoop11 post11 = invariant11 := rfl

-- 2. Prove the three VCs: preservation, the exit implication, and the body VC.
-- Hint: change the preservation goal to a claim about update; x and y are distinct.
theorem loopVC11 : vc clearLoop11 post11 := by
  sorry

-- 3. From the VCs, get partial validity and then the semantic precondition wlp.
-- Chapter 12 adds termination to obtain wp.
#check vcSoundValid
example (s : store) (hs : invariant11 s) : wlp clearLoop11.erase post11 s := by
  have valid := vcSoundValid invariant11 post11 clearLoop11 (fun _ h => h) loopVC11
  exact (validIffWlp _ _ _).mp valid s hs
