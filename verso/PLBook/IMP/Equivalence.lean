import PLBook.IMP.Determinacy

namespace PLBook.IMP

/-- Program equivalence: two commands have the same terminating executions (Definition 6.2). -/
def Equivalent (c d : com) : Prop := ∀ s t, cexec s c t ↔ cexec s d t

/-- Unfolding a loop preserves exactly its terminating executions (Theorem 6.7). -/
theorem loopUnfolding (b : bexp) (c : com) (s t : store) :
    cexec s (.WHILE b c) t ↔ cexec s (.IFTHENELSE b (.SEQ c (.WHILE b c)) .SKIP) t := by
  constructor
  · intro run
    cases run with
    | cexec_while_done guard => exact ifFalse guard .cexec_skip
    | cexec_while_loop guard body rest => exact ifTrue guard (.cexec_seq body rest)
  · intro run
    cases run with
    | cexec_ifthenelse branch =>
      cases guard : beval s b with
      | false =>
        simp [guard] at branch
        cases branch
        exact .cexec_while_done guard
      | true =>
        simp [guard] at branch
        obtain ⟨_, body, rest⟩ := sequenceExecution.mp branch
        exact .cexec_while_loop guard body rest

/-- Replacing a command before a suffix preserves equivalence (Lemma 6.9). -/
theorem equivalentBeforeSuffix (c d a : com) (eq : Equivalent c d) :
    Equivalent (.SEQ c a) (.SEQ d a) := by
  intro s t
  simp only [sequenceExecution, eq s]

/-- Replacing a command after a prefix preserves equivalence (Lemma 6.13). -/
theorem equivalentAfterPrefix (a c d : com) (eq : Equivalent c d) :
    Equivalent (.SEQ a c) (.SEQ a d) := by
  intro s t
  simp only [sequenceExecution]
  constructor
  · rintro ⟨u, h1, h2⟩
    exact ⟨u, h1, (eq u t).mp h2⟩
  · rintro ⟨u, h1, h2⟩
    exact ⟨u, h1, (eq u t).mpr h2⟩

/-- Replacing the `then` branch of a conditional preserves equivalence (Lemma 6.14). -/
theorem equivalentInThen (b : bexp) (c c' d : com) (eq : Equivalent c c') :
    Equivalent (.IFTHENELSE b c d) (.IFTHENELSE b c' d) := by
  intro s t
  constructor
  · intro h
    cases h with
    | cexec_ifthenelse branch =>
      apply cexec.cexec_ifthenelse
      cases g : beval s b <;> simp [g] at branch ⊢
      · exact branch
      · exact (eq s t).mp branch
  · intro h
    cases h with
    | cexec_ifthenelse branch =>
      apply cexec.cexec_ifthenelse
      cases g : beval s b <;> simp [g] at branch ⊢
      · exact branch
      · exact (eq s t).mpr branch

/-- Replacing the `else` branch of a conditional preserves equivalence (Lemma 6.14). -/
theorem equivalentInElse (b : bexp) (c d d' : com) (eq : Equivalent d d') :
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

/-- One inclusion for replacing a loop body, proved by induction on derivations (Theorem 6.15). -/
theorem whileBodySubset {b : bexp} {c c' : com} (eq : Equivalent c c') :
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

/-- Replacing a loop body by an equivalent command preserves equivalence (Theorem 6.15). -/
theorem equivalentWhileBody (b : bexp) (c c' : com) (eq : Equivalent c c') :
    Equivalent (.WHILE b c) (.WHILE b c') := fun _ _ =>
  ⟨fun h => whileBodySubset eq h rfl,
   fun h => whileBodySubset (fun s' t' => (eq s' t').symm) h rfl⟩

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

/-- Program equivalence is a congruence across all command contexts (Theorem 6.16). -/
theorem equivalentCongruence (C : ccontext) {c c' : com} (eq : Equivalent c c') :
    Equivalent (C.plug c) (C.plug c') := by
  induction C with
  | hole => exact eq
  | seqL C d ih => exact equivalentBeforeSuffix _ _ d ih
  | seqR d C ih => exact equivalentAfterPrefix d _ _ ih
  | ifThen b C d ih => exact equivalentInThen b _ _ d ih
  | ifElse b d C ih => exact equivalentInElse b d _ _ ih
  | whileBody b C ih => exact equivalentWhileBody b _ _ ih

end PLBook.IMP
