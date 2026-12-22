import PLBook.IMP.Hoare

open PLBook.IMP

def xIsThree10 : Assertion := fun s => s "x" = 3

-- 1. Read the assignment rule backwards: the precondition checks the updated store.
#check Hoare.assign
example : Hoare (substAssertion xIsThree10 "x" (.CONST 3))
    (.ASSIGN "x" (.CONST 3)) xIsThree10 :=
  .assign

-- 2. Use consequence to start with True.
-- Hint: unfold substAssertion and show the updated x equals 3.
theorem setThree10 : Hoare (fun _ => True) (.ASSIGN "x" (.CONST 3)) xIsThree10 := by
  sorry

-- 3. Sequence the assignment with skip. The intermediate assertion is xIsThree10.
example : Hoare (fun _ => True) (.SEQ (.ASSIGN "x" (.CONST 3)) .SKIP) xIsThree10 :=
  .seq setThree10 .skip

-- 4. Both branches establish the same result. Each has an extra guard hypothesis.
-- Hint: use Hoare.cond and strengthen the precondition of setThree10 in each branch.
example (b : bexp) : Hoare (fun _ => True)
    (.IFTHENELSE b (.ASSIGN "x" (.CONST 3)) (.ASSIGN "x" (.CONST 3))) xIsThree10 := by
  sorry
