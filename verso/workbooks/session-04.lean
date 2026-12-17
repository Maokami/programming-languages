-- Workbook 04: find theorem threeStepPath below.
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


/-! # Lab 04 · Small-step semantics and infinite paths

Read §§4.1–4.4 (4.1–4.4절 · 구성과 단계 관계, 유한 경로와 종료, 진행과 한 걸음의 결정성, 무한 경로):
- https://maokami.github.io/programming-languages/chapter-04/#ch04-s1
- https://maokami.github.io/programming-languages/chapter-04/#ch04-s2
- https://maokami.github.io/programming-languages/chapter-04/#ch04-progress
- https://maokami.github.io/programming-languages/chapter-04/#ch04-s3
(Korean edition: https://maokami.github.io/programming-languages/ko/chapter-04/#ch04-progress)

Covers Definitions 4.3 & 4.5, Example 4.6, Lemmas 4.12 & 4.13, Example 4.16, and Corollary 4.17.
Place your cursor after each `#check` or tactic to inspect the residual command and state in the infoview.
-/
namespace Lab04
open PLBook.IMP

-- Example 4.6: `x := 2; y := x` starting from the all-zero store.
def σ0 : store := fun _ => 0
def writeX : com := .ASSIGN "x" (.CONST 2)
def copyY : com := .ASSIGN "y" (.VAR "x")
def σ1 : store := update "x" 2 σ0
def σ2 : store := update "y" 2 σ1

-- The diverging loop `while true do skip` (Example 4.16 / Corollary 4.17).
def omega : com := .WHILE .TRUE .SKIP

#check red.red_seq_step
#check star.star_step
#check infseq_with_function

-- Worked example: an assignment takes one step to `skip`, and `red_seq_step` lifts it
-- to the left of a sequence without touching `copyY`.
example : red (writeX, σ0) (.SKIP, σ1) := red.red_assign "x" (.CONST 2) σ0
example : red (.SEQ writeX copyY, σ0) (.SEQ .SKIP copyY, σ1) :=
  red.red_seq_step writeX copyY σ0 .SKIP σ1 (red.red_assign "x" (.CONST 2) σ0)

/-- 1. Warm-up (Example 4.6, §4.2). Build the complete three-step terminating path
for `x := 2; y := x` from `σ0` to `σ2`.
Hint: chain `star.star_step` with `red.red_seq_step`, `red.red_seq_done`, and `red.red_assign`,
then close the final configuration with `star.star_refl`. -/
theorem threeStepPath : star red (.SEQ writeX copyY, σ0) (.SKIP, σ2) := by
  sorry

/-- 2. Progress of commands (Lemma 4.12, §4.3). Every non-`skip` command can take a small step.
Place the cursor at each hole in the `SEQ` and `WHILE` cases to see `ih` and the guard value. -/
theorem progress (c : com) (s : store) :
    c = .SKIP ∨ ∃ d t, red (c, s) (d, t) := by
  induction c with
  | SKIP => exact .inl rfl
  | ASSIGN => exact .inr ⟨_, _, .red_assign _ _ _⟩
  | SEQ a b ih _ =>
    sorry
  | IFTHENELSE => exact .inr ⟨_, _, .red_ifthenelse _ _ _ _⟩
  | WHILE b a _ =>
    sorry

/-- 3. Determinacy of a step (Lemma 4.13, §4.3). Each configuration has at most one successor.
Complete the two sequence cases (Exercise 4.6). Why can `red_seq_done` and `red_seq_step`
never both apply to the same configuration? -/
theorem stepDeterminacy {p q r : com × store}
    (h₁ : red p q) (h₂ : red p r) : q = r := by
  induction h₁ generalizing r with
  | red_assign x a s =>
    cases h₂ with
    | red_assign => rfl
  | red_seq_done c s =>
    sorry
  | red_seq_step c1 c s1 c2 s2 hstep ih =>
    sorry
  | red_ifthenelse b c1 c2 s =>
    cases h₂ with
    | red_ifthenelse => rfl
  | red_while_done b c s hfalse =>
    cases h₂ with
    | red_while_done => rfl
    | red_while_loop _ _ _ htrue => simp_all
  | red_while_loop b c s htrue =>
    cases h₂ with
    | red_while_done _ _ _ hfalse => simp_all
    | red_while_loop => rfl

/-- 4. Infinite path for `omega` (Example 4.16, §4.4). Construct a `Nat`-indexed infinite
execution of `while true do skip` that alternates between `(omega, s)` and `(.SEQ .SKIP omega, s)`.
Hint: inspect `enter` and `repeatStep`, then split on `by_cases even : i % 2 = 0`. -/
theorem omegaInfinite (s : store) :
    infseq_with_function red (omega, s) := by
  let head : com × store := (omega, s)
  let body : com × store := (.SEQ .SKIP omega, s)
  have enter : red head body := .red_while_loop .TRUE .SKIP s rfl
  have repeatStep : red body head := .red_seq_done omega s
  refine ⟨fun i => if i % 2 = 0 then head else body, rfl, ?_⟩
  intro i
  sorry

/-- 5. Non-termination of `omega` (Corollary 4.17, §4.4). Show that `while true do skip`
never reaches `skip`.
Hint: use `stepDeterminacy` inside the invariant showing that every configuration reachable
from `(omega, s)` is either `(omega, s)` or `(.SEQ .SKIP omega, s)`. -/
theorem omegaNoTerminate (s t : store) :
    ¬ star red (omega, s) (.SKIP, t) := by
  have reachable : ∀ {p q : com × store}, star red p q →
      (p = (omega, s) ∨ p = (.SEQ .SKIP omega, s)) →
      (q = (omega, s) ∨ q = (.SEQ .SKIP omega, s)) := by
    intro p q path
    induction path with
    | star_refl => intro hp; exact hp
    | star_step edge _ ih =>
      intro hp
      sorry
  intro path
  sorry

-- Discuss: why can big-step semantics (Chapter 2) express `¬ cexec s omega t`, yet
-- still need small-step semantics to distinguish non-termination from a stuck state?
end Lab04
