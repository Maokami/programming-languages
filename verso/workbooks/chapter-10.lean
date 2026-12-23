import PLBook.IMP.Hoare

open PLBook.IMP

def x10 : ident := "x"
def y10 : ident := "y"

-- 1. Substitution: replace x by 3 in x + 1, then evaluate.
def zeroStore10 : store := fun _ => 0
#eval aeval zeroStore10 (substExpr x10 (.CONST 3) (.PLUS (.VAR x10) (.CONST 1)))

-- evalSubst gives the same result by updating the store before evaluating.
example (s : store) :
    aeval s (substExpr x10 (.CONST 3) (.PLUS (.VAR x10) (.CONST 1))) =
      aeval (update x10 3 s) (.PLUS (.VAR x10) (.CONST 1)) :=
  evalSubst _ _ _ _

def xIsThree10 : Assertion := fun s => s x10 = 3
def yIsThree10 : Assertion := fun s => s y10 = 3

-- 2. Read the assignment triple backwards: substitute into its postcondition.
example : Valid (substAssertion yIsThree10 y10 (.VAR x10))
    (.ASSIGN y10 (.VAR x10)) yIsThree10 :=
  assignmentValid _ _ _

-- 3. Prove that setting x and then copying it to y establishes y = 3.
-- Hint: use validSequence with intermediate assertion xIsThree10.
-- For each assignment, adapt assignmentValid with validConsequence.
-- Unfolding the substituted assertions shows what each precondition must prove.
example : Valid (fun _ => True)
    (.SEQ (.ASSIGN x10 (.CONST 3)) (.ASSIGN y10 (.VAR x10))) yIsThree10 := by
  sorry

-- 4. Work backwards from y = 3 to calculate the sequence's wlp.
-- Hint: rewrite with wlpSeq, then apply wlpAssign to each assignment.
-- Unfolding the resulting assertions shows that every initial state suffices.
#check validIffWlp
example : wlp (.SEQ (.ASSIGN x10 (.CONST 3)) (.ASSIGN y10 (.VAR x10))) yIsThree10 =
    (fun _ => True) := by
  sorry
