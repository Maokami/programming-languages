import PLBook.IMP.Hoare

open PLBook.IMP

def guard12 : bexp := NOTEQUAL (.VAR "x") (.CONST 0)
def clear12 : com := .ASSIGN "x" (.CONST 0)
def variant12 (s : store) : Nat := if beval s guard12 then 1 else 0
def always12 : Assertion := fun _ => True

-- 1. Predict the variant before and after one iteration.
def oneStore12 : store := fun _ => 1
#eval variant12 oneStore12
#eval variant12 (update "x" 0 oneStore12)

-- 2. Under the guard, the old variant is 1. The assignment changes it to 0.
-- Hint: use consequence with TotalHoare.assign; rewrite the old variant using the guard.
theorem clearDecreases12 (j : Nat) :
    TotalHoare (fun s => always12 s ∧ beval s guard12 = true ∧ variant12 s = j) clear12
      (fun t => always12 t ∧ variant12 t < j) := by
  sorry

-- 3. Apply the total loop rule and soundness to obtain an execution with the guard false.
theorem clearTerminates12 :
    TotalValid always12 (.WHILE guard12 clear12) (guarded always12 guard12 false) :=
  totalHoareSound (TotalHoare.loop variant12 clearDecreases12)

-- 4. Connect total validity to wp for this particular initial state.
-- Hint: totalValidIffWp gives an implication from always12 to wp.
example : wp (.WHILE guard12 clear12) (guarded always12 guard12 false) oneStore12 := by
  sorry
