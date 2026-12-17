-- Workbook 02: find theorem sequenceRun below.
/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Authors: Wojciech Różowski (Lean port of Xavier Leroy’s course).
LGPL-2.1, see PLBook/IMP/LICENSE.md. Adapted for this edition, 2026-11-25.
Definitions from Imp.lean and Sequences.lean at a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01.
Only the namespace, layout, comments and automation attributes have changed.
-/

namespace PLBook.IMP

def ident := String deriving BEq, Repr, Hashable

inductive aexp : Type where
  | CONST (n : Int)
  | VAR (x : ident)
  | PLUS (a1 : aexp) (a2 : aexp)
  | MINUS (a1 : aexp) (s2 : aexp)

def store : Type := ident → Int

def aeval (s : store) (a : aexp) : Int :=
  match a with
  | .CONST n => n
  | .VAR x => s x
  | .PLUS a1 a2 => aeval s a1 + aeval s a2
  | .MINUS a1 a2 => aeval s a1 - aeval s a2

inductive bexp : Type where
  | TRUE
  | FALSE
  | EQUAL (a1 : aexp) (a2 : aexp)
  | LESSEQUAL (a1 : aexp) (a2 : aexp)
  | NOT (b1 : bexp)
  | AND (b1 : bexp) (b2 : bexp)

def NOTEQUAL (a1 a2 : aexp) : bexp := .NOT (.EQUAL a1 a2)

def GREATEREQUAL (a1 a2 : aexp) : bexp := .LESSEQUAL a2 a1

def GREATER (a1 a2 : aexp) : bexp := .NOT (.LESSEQUAL a1 a2)

def LESS (a1 a2 : aexp) : bexp := GREATER a2 a1

def OR (b1 b2 : bexp) : bexp := .NOT (.AND (.NOT b1) (.NOT b2))

def beval (s : store) (b : bexp) : Bool :=
  match b with
  | .TRUE => true
  | .FALSE => false
  | .EQUAL a1 a2 => aeval s a1 = aeval s a2
  | .LESSEQUAL a1 a2 => aeval s a1 <= aeval s a2
  | .NOT b1 =>  !(beval s b1)
  | .AND b1 b2 => beval s b1 && beval s b2

inductive com : Type where
  | SKIP
  | ASSIGN (x : ident) (a : aexp)
  | SEQ (c1 : com) (c2 : com)
  | IFTHENELSE (b : bexp) (c1 : com) (c2 : com)
  | WHILE (b : bexp) (c1 : com)

def update (x : ident) (v : Int) (s : store) : store :=
  fun y => if x == y then v else s y

inductive cexec : store → com → store → Prop where
  | cexec_skip :
      cexec s .SKIP s
  | cexec_assign :
      cexec s (.ASSIGN x a) (update x (aeval s a) s)
  | cexec_seq :
      cexec s c1 s' -> cexec s' c2 s'' ->
      cexec s (.SEQ c1 c2) s''
  | cexec_ifthenelse :
      cexec s (if beval s b then c1 else c2) s' ->
      cexec s (.IFTHENELSE b c1 c2) s'
  | cexec_while_done :
      beval s b = false ->
      cexec s (.WHILE b c) s
  | cexec_while_loop :
      beval s b = true -> cexec s c s' -> cexec s' (.WHILE b c) s'' ->
      cexec s (.WHILE b c) s''

inductive red : com × store → com × store → Prop where
  | red_assign : ∀ x a s,
      red (.ASSIGN x a, s) (.SKIP, update x (aeval s a) s)
  | red_seq_done : ∀ c s,
      red (.SEQ .SKIP c, s) (c, s)
  | red_seq_step : ∀ c1 c s1 c2 s2,
      red (c1, s1) (c2, s2) →
      red (.SEQ c1 c, s1) (.SEQ c2 c, s2)
  | red_ifthenelse : ∀ b c1 c2 s,
      red (.IFTHENELSE b c1 c2, s) ((if beval s b then c1 else c2), s)
  | red_while_done : ∀ b c s,
      beval s b = false →
      red (.WHILE b c, s) (.SKIP, s)
  | red_while_loop : ∀ b c s,
      beval s b = true →
      red (.WHILE b c, s) (.SEQ c (.WHILE b c), s)

inductive star (R : α → α → Prop) : α → α → Prop where
  | star_refl : ∀ x : α, star R x x
  | star_step : ∀ {x y z}, R x y → star R y z → star R x z

def infseq_with_function (R : α → α → Prop) (a: α) : Prop :=
  ∃ f : Nat → α, f 0 = a ∧ ∀ i, R (f i) (f (1 + i))

def infseq {α} (R : α → α → Prop) : α → Prop :=
  λ x : α => ∃ y, R x y ∧ infseq R y
  coinductive_fixpoint

end PLBook.IMP


/-! # Lab 02 · Two assignments and an intermediate state

Read §§2.2–2.3 and Lemma 2.6. The program is `x := 1; y := x + 3`.
Predict the value of each variable before, between and after the assignments.
-/
namespace Lab02
open PLBook.IMP

def initial : store := fun _ => 0
def writeX : com := .ASSIGN "x" (.CONST 1)
def rhs : aexp := .PLUS (.VAR "x") (.CONST 3)
def writeY : com := .ASSIGN "y" rhs
def middle : store := update "x" 1 initial
def finish : store := update "y" 4 middle

#eval (aeval initial rhs, aeval middle rhs)
#check cexec.cexec_seq

-- Worked example: the assignment rule computes its own final state.
example : cexec initial writeX middle := cexec.cexec_assign

/-- 1. Supply the intermediate state, then justify both assignments.
Try using `initial` in place of `middle`. Which premise fails? -/
theorem sequenceRun : cexec initial (.SEQ writeX writeY) finish := by
  sorry

/-- 2. Now the execution is given. Recover its intermediate state and the evidence
for its two parts. Hint: inspect `run` with `cases`; the sequence constructor
has precisely two premise derivations. -/
theorem splitSequence (run : cexec σ (.SEQ c d) τ) :
    ∃ μ, cexec σ c μ ∧ cexec μ d τ := by
  sorry

/-- 3. Reverse the commands. Decide which integer replaces `k` in the final
update by choosing an existential witness. Prove that the resulting run ends
with 3 at y. Hint: name the state reached just after writeY. -/
theorem reversed : ∃ k : Int,
    cexec initial (.SEQ writeY writeX) (update "x" 1 (update "y" k initial)) ∧ k = 3 := by
  sorry

-- Discuss: what changes if y's right-hand side is the literal 4?
-- Why does splitSequence work for arbitrary commands and starting states?
end Lab02
