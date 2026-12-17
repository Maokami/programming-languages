-- Workbook 06: find theorem equivalentProperties below.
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


namespace PLBook.IMP

/-- Program equivalence: two commands have the same terminating executions (Definition 6.2). -/
def Equivalent (c d : com) : Prop := ∀ s t, cexec s c t ↔ cexec s d t

/-- Single-hole command contexts for IMP (Definition 6.10). -/
inductive ccontext : Type where
  | hole
  | seqL (C : ccontext) (d : com)
  | seqR (d : com) (C : ccontext)
  | ifThen (b : bexp) (C : ccontext) (d : com)
  | ifElse (b : bexp) (d : com) (C : ccontext)
  | whileBody (b : bexp) (C : ccontext)

/-- Plugging a command into a single-hole command context (Definition 6.10). -/
def ccontext.plug : ccontext → com → com
  | .hole, c => c
  | .seqL C d, c => .SEQ (C.plug c) d
  | .seqR d C, c => .SEQ d (C.plug c)
  | .ifThen b C d, c => .IFTHENELSE b (C.plug c) d
  | .ifElse b d C, c => .IFTHENELSE b d (C.plug c)
  | .whileBody b C, c => .WHILE b (C.plug c)

end PLBook.IMP


/-! # Lab 06 · Program equivalence and congruence

Read §§6.1–6.4 (6.1–6.4절 · 두 프로그램은 언제 같은가?, 루프 펼침, 뒤에 오는 명령 앞에서의 교체, 합동성):
- https://maokami.github.io/programming-languages/chapter-06/#ch06-s1
- https://maokami.github.io/programming-languages/chapter-06/#ch06-s2
- https://maokami.github.io/programming-languages/chapter-06/#ch06-s3
- https://maokami.github.io/programming-languages/chapter-06/#ch06-s4
(Korean edition: https://maokami.github.io/programming-languages/ko/chapter-06/#ch06-s4)

Covers Definition 6.2, Theorem 6.7, Lemma 6.9, Definition 6.10, Lemmas 6.13–6.14, and Theorems 6.15–6.16.
Place your cursor after each `cases` or `induction` tactic to inspect how big-step
derivations are rebuilt on both sides of `Equivalent`.
-/
namespace Lab06
open PLBook.IMP

#check Equivalent
#check ccontext.plug

-- Worked example: program equivalence is reflexive because `↔` is reflexive (§6.1).
example (c : com) : Equivalent c c := fun _ _ => Iff.rfl

/-- 1. Warm-up (Definition 6.2, §6.1). Program equivalence is an equivalence relation:
reflexive, symmetric, and transitive.
Hint: unfold `Equivalent` by introducing states `s` and `t`, then use `Iff.rfl`, `.symm`, and `.trans`. -/
theorem equivalentProperties :
    (∀ c, Equivalent c c) ∧
    (∀ c d, Equivalent c d → Equivalent d c) ∧
    (∀ c d e, Equivalent c d → Equivalent d e → Equivalent c e) := by
  sorry

/-- 2. Concrete equivalence (§6.1). Prepending `skip` does not change terminating executions:
`skip; c ≡ c`.
Hint: in the forward direction, invert `cexec_seq` and then invert `cexec_skip`. -/
theorem skipSeqLeft (c : com) : Equivalent (.SEQ .SKIP c) c := by
  intro s t
  constructor
  ·
    sorry
  ·
    sorry

/-- 3. Loop unfolding (Theorem 6.7, §6.2). A `while` loop has the same terminating executions
as a one-step conditional unfolding `if b then (c; while b do c) else skip`.
Hint: split on the boolean guard with `cases guard : beval s b` in the backward direction. -/
theorem loopUnfolding (b : bexp) (c : com) :
    Equivalent (.WHILE b c) (.IFTHENELSE b (.SEQ c (.WHILE b c)) .SKIP) := by
  intro s t
  constructor
  · intro run
    sorry
  · intro run
    sorry

/-- 4. Replacement in the `then` branch (Lemma 6.14, §6.4). Replacing the `then` branch of a
conditional by an equivalent command preserves equivalence.
Hint: invert `cexec_ifthenelse`, then case-split on `g : beval s b` to apply `eq` only in the `true` branch. -/
theorem equivalentInThen (b : bexp) (c c' d : com) (eq : Equivalent c c') :
    Equivalent (.IFTHENELSE b c d) (.IFTHENELSE b c' d) := by
  intro s t
  constructor
  ·
    sorry
  ·
    sorry

-- Remaining one-layer congruence clauses (Lemmas 6.13, 6.14 else-branch, and Theorem 6.15).
private theorem equivalentAfterPrefix (a c d : com) (eq : Equivalent c d) :
    Equivalent (.SEQ a c) (.SEQ a d) := by
  intro s t
  constructor
  · intro h
    cases h with
    | cexec_seq h1 h2 => exact .cexec_seq h1 ((eq _ _).mp h2)
  · intro h
    cases h with
    | cexec_seq h1 h2 => exact .cexec_seq h1 ((eq _ _).mpr h2)

private theorem equivalentInElse (b : bexp) (c d d' : com) (eq : Equivalent d d') :
    Equivalent (.IFTHENELSE b c d) (.IFTHENELSE b c d') := by
  intro s t
  constructor
  · intro h
    cases h with
    | cexec_ifthenelse branch =>
      apply cexec.cexec_ifthenelse
      cases g : beval s b <;> simp [g] at branch ⊢
      · exact (eq s t).mp branch
      · exact branch
  · intro h
    cases h with
    | cexec_ifthenelse branch =>
      apply cexec.cexec_ifthenelse
      cases g : beval s b <;> simp [g] at branch ⊢
      · exact (eq s t).mpr branch
      · exact branch

private theorem whileBodySubset {b : bexp} {c c' : com} (eq : Equivalent c c') :
    ∀ {s t w}, cexec s w t → w = .WHILE b c → cexec s (.WHILE b c') t := by
  intro s t w h
  induction h with
  | cexec_while_done g =>
    intro e
    cases e
    exact .cexec_while_done g
  | cexec_while_loop g hc _ _ ih2 =>
    intro e
    cases e
    exact .cexec_while_loop g ((eq _ _).mp hc) (ih2 rfl)
  | _ =>
    intro e
    cases e

private theorem equivalentWhileBody (b : bexp) (c c' : com) (eq : Equivalent c c') :
    Equivalent (.WHILE b c) (.WHILE b c') := fun _ _ =>
  ⟨fun h => whileBodySubset eq h rfl,
   fun h => whileBodySubset (fun s' t' => (eq s' t').symm) h rfl⟩

/-- 5. Congruence across all command contexts (Lemma 6.9, Theorem 6.16, §6.3–6.4).
Complete the `seqL` (replacement before a suffix, Lemma 6.9) and `ifThen` cases of the
structural induction on `C : ccontext`. -/
theorem equivalentCongruence (C : ccontext) {c c' : com} (eq : Equivalent c c') :
    Equivalent (C.plug c) (C.plug c') := by
  induction C with
  | hole => exact eq
  | seqL C d ih =>
    sorry
  | seqR d C ih => exact equivalentAfterPrefix d _ _ ih
  | ifThen b C d ih =>
    sorry
  | ifElse b d C ih => exact equivalentInElse b d _ _ ih
  | whileBody b C ih => exact equivalentWhileBody b _ _ ih

-- Discuss: why can `loopUnfolding` be proved by case analysis alone, whereas
-- `equivalentWhileBody` (Theorem 6.15) requires induction on derivations?
end Lab06
