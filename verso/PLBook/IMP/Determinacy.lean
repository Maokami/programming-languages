import PLBook.IMP.Language

namespace PLBook.IMP

/-- Inversion and introduction for a sequence (Lemma 2.6, Lemma 3.3(2)). -/
theorem sequenceExecution : cexec s (.SEQ c d) t ↔ ∃ u, cexec s c u ∧ cexec u d t := by
  constructor
  · intro run
    cases run with
    | cexec_seq first second => exact ⟨_, first, second⟩
  · rintro ⟨_, first, second⟩
    exact .cexec_seq first second

/-- Inversion for skip (Lemma 3.3(1)). -/
theorem skipInversion (run : cexec s .SKIP t) : t = s := by
  cases run
  rfl

/-- Inversion for a conditional (Lemma 3.3(3)). -/
theorem ifInversion (run : cexec s (.IFTHENELSE b c d) t) :
    cexec s (if beval s b then c else d) t := by
  cases run with
  | cexec_ifthenelse branch => exact branch

/-- Inversion for a while loop (Lemma 3.3(4)). -/
theorem whileInversion (run : cexec s (.WHILE b c) t) :
    (beval s b = false ∧ t = s) ∨
      (beval s b = true ∧ ∃ u, cexec s c u ∧ cexec u (.WHILE b c) t) := by
  cases run with
  | cexec_while_done guard => exact Or.inl ⟨guard, rfl⟩
  | cexec_while_loop guard body rest => exact Or.inr ⟨guard, _, body, rest⟩

/-- The true specialization of the single conditional execution rule (Lemma 2.4). -/
theorem ifTrue (guard : beval s b = true) (branch : cexec s c t) :
    cexec s (.IFTHENELSE b c d) t :=
  .cexec_ifthenelse (by simpa [guard] using branch)

/-- The false specialization of the same rule (Lemma 2.4). -/
theorem ifFalse (guard : beval s b = false) (branch : cexec s d t) :
    cexec s (.IFTHENELSE b c d) t :=
  .cexec_ifthenelse (by simpa [guard] using branch)

/-- Inversion of an assignment determines the complete final state (Lemma 3.4). -/
theorem assignmentResult (run : cexec s (.ASSIGN x a) t) : t = update x (aeval s a) s := by
  cases run
  rfl

/-- Two finite executions from the same command and state have equal final states (Theorem 3.7). -/
theorem deterministic (first : cexec s c t) (other : cexec s c u) : t = u := by
  induction first generalizing u with
  | cexec_skip => cases other; rfl
  | cexec_assign => cases other; rfl
  | cexec_seq _ _ ihLeft ihRight =>
    cases other with
    | cexec_seq left right =>
      cases ihLeft left
      exact ihRight right
  | cexec_ifthenelse _ ih =>
    cases other with
    | cexec_ifthenelse branch => exact ih branch
  | cexec_while_done guard =>
    cases other with
    | cexec_while_done => rfl
    | cexec_while_loop guard' _ _ => simp_all
  | cexec_while_loop guard _ _ ihBody ihLoop =>
    cases other with
    | cexec_while_done guard' => simp_all
    | cexec_while_loop _ body rest =>
      cases ihBody body
      exact ihLoop rest

/-- Each command's execution relation is the graph of a partial function (Corollary 3.9). -/
theorem execPartialFunction (c : com) (s : store) :
    ∀ t u, cexec s c t → cexec s c u → t = u :=
  fun _ _ h1 h2 => deterministic h1 h2

/-- The loop `while true do skip` has no finite execution (Example 3.10). -/
theorem omegaNoRun (s t : store) :
    ¬ cexec s (.WHILE .TRUE .SKIP) t := by
  intro h
  generalize hc : com.WHILE .TRUE .SKIP = c at h
  induction h with
  | cexec_while_done guard =>
    cases hc
    simp [beval] at guard
  | cexec_while_loop _ _ _ _ ihLoop =>
    exact ihLoop hc
  | _ => cases hc

/-- Any finite execution of a while loop ends with the guard false (Exercise 3.4). -/
theorem whileExitGuard (h : cexec s (.WHILE b c) t) : beval t b = false := by
  generalize hc : com.WHILE b c = w at h
  induction h with
  | cexec_while_done guard =>
    cases hc
    exact guard
  | cexec_while_loop _ _ _ _ ihLoop =>
    exact ihLoop hc
  | _ => cases hc

end PLBook.IMP
