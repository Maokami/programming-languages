import PLBook.IMP.Determinacy

/-! Assertions, partial and total validity, weakest preconditions, VCG, and the proof systems of Chapters 10–12. -/

namespace PLBook.IMP

/-- Syntactic substitution in an arithmetic expression (Definition 10.1). -/
def substExpr (x : ident) (e : aexp) : aexp → aexp
  | .CONST n => .CONST n
  | .VAR y => if x == y then e else .VAR y
  | .PLUS a b => .PLUS (substExpr x e a) (substExpr x e b)
  | .MINUS a b => .MINUS (substExpr x e a) (substExpr x e b)

/-- Substitution lemma for arithmetic expressions (Lemma 10.3). -/
theorem evalSubst (a e : aexp) (x : ident) (s : store) :
    aeval s (substExpr x e a) = aeval (update x (aeval s e) s) a := by
  induction a with
  | CONST => rfl
  | VAR y =>
    simp only [substExpr, aeval, update]
    split <;> rfl
  | PLUS _ _ ha hb | MINUS _ _ ha hb => simp [substExpr, aeval, ha, hb]

/-- An assertion is a predicate on states (Definition 10.4). -/
abbrev Assertion := store → Prop

/-- Semantically substituted assertion (Definition 10.8). -/
def substAssertion (Q : Assertion) (x : ident) (e : aexp) : Assertion :=
  fun s ↦ Q (update x (aeval s e) s)

/-- An assertion written with expressions (Definition 10.4). -/
def written {j : Nat} (φ : (Fin j → Int) → Prop) (args : Fin j → aexp) : Assertion :=
  fun s ↦ φ (fun i ↦ aeval s (args i))

/-- Substitution in an assertion written with expressions (Lemma 10.9). -/
theorem writtenSubst {j : Nat} (φ : (Fin j → Int) → Prop) (args : Fin j → aexp)
    (x : ident) (e : aexp) :
    substAssertion (written φ args) x e = written φ (fun i ↦ substExpr x e (args i)) := by
  funext s
  simp only [substAssertion, written, evalSubst]

/-- Validity of a Hoare triple for partial correctness (Definition 10.5). -/
def Valid (P : Assertion) (c : com) (Q : Assertion) : Prop :=
  ∀ s t, P s → cexec s c t → Q t

/-- First clause of Theorem 10.10: validity of assignment triples. -/
theorem assignmentValid (Q : Assertion) (x : ident) (e : aexp) :
    Valid (substAssertion Q x e) (.ASSIGN x e) Q := by
  intro s t pre run
  exact assignmentResult run ▸ pre

/-- Second clause of Theorem 10.10, with any finite tuple of expressions. -/
theorem writtenAssignmentValid {j : Nat} (φ : (Fin j → Int) → Prop) (args : Fin j → aexp)
    (x : ident) (e : aexp) :
    Valid (written φ (fun i ↦ substExpr x e (args i))) (.ASSIGN x e) (written φ args) := by
  rw [← writtenSubst]
  exact assignmentValid _ _ _

/-- Characterization of valid preconditions for an assignment (Lemma 10.11). -/
theorem assignmentPrecondition (P Q : Assertion) (x : ident) (e : aexp) :
    Valid P (.ASSIGN x e) Q ↔ ∀ s, P s → substAssertion Q x e s := by
  constructor
  · exact fun h s pre ↦ h s _ pre .cexec_assign
  · exact fun h s t pre run ↦ assignmentValid Q x e s t (h s pre) run

/-- Validity of sequencing (Lemma 10.12(a)). -/
theorem validSequence (left : Valid P c R) (right : Valid R d Q) : Valid P (.SEQ c d) Q := by
  intro s t pre run
  obtain ⟨m, first, second⟩ := sequenceExecution.mp run
  exact right m t (left s m pre first) second

/-- Semantic consequence (Lemma 10.12(b)). -/
theorem validConsequence (before : ∀ s, P' s → P s) (triple : Valid P c Q)
    (after : ∀ t, Q t → Q' t) : Valid P' c Q' :=
  fun s t pre run ↦ after t (triple s t (before s pre) run)

/-- Weakest liberal precondition for partial correctness (Definition 10.14). -/
def wlp (c : com) (Q : Assertion) : Assertion :=
  fun s ↦ ∀ t, cexec s c t → Q t

/-- A partial-correctness triple is valid iff its precondition implies `wlp` (Theorem 10.15, Lemma 12.10(1)). -/
theorem validIffWlp (P Q : Assertion) (c : com) :
    Valid P c Q ↔ ∀ s, P s → wlp c Q s :=
  ⟨fun h s pre t run ↦ h s t pre run, fun h s t pre run ↦ h s pre t run⟩

/-- `wlp c Q` is itself a valid precondition (Corollary 10.16(a)). -/
theorem wlpValid (c : com) (Q : Assertion) : Valid (wlp c Q) c Q :=
  fun _ t pre run ↦ pre t run

/-- Monotonicity of `wlp` in the postcondition (Lemma 10.17). -/
theorem wlpMono {Q Q' : Assertion} (c : com) (h : ∀ s, Q s → Q' s) :
    ∀ s, wlp c Q s → wlp c Q' s :=
  fun _ hw t run ↦ h t (hw t run)

/-- Calculation rule for `wlp` of `skip` (Theorem 10.18(a)). -/
theorem wlpSkip (Q : Assertion) : wlp .SKIP Q = Q := by
  funext s
  apply propext
  constructor
  · intro h
    exact h s .cexec_skip
  · intro h t run
    cases run
    exact h

/-- Calculation rule for `wlp` of assignment (Theorem 10.18(b)). -/
theorem wlpAssign (Q : Assertion) (x : ident) (e : aexp) :
    wlp (.ASSIGN x e) Q = substAssertion Q x e := by
  funext s
  apply propext
  constructor
  · intro h
    exact h _ .cexec_assign
  · intro h t run
    exact assignmentValid Q x e s t h run

/-- Calculation rule for `wlp` of sequencing (Theorem 10.18(c)). -/
theorem wlpSeq (c d : com) (Q : Assertion) :
    wlp (.SEQ c d) Q = wlp c (wlp d Q) := by
  funext s
  apply propext
  constructor
  · intro h m first t second
    exact h t (.cexec_seq first second)
  · intro h t run
    obtain ⟨m, first, second⟩ := sequenceExecution.mp run
    exact h m first t second

/-- Calculation rule for `wlp` of a conditional (Theorem 10.18(d)). -/
theorem wlpIf (b : bexp) (c d : com) (Q : Assertion) (s : store) :
    wlp (.IFTHENELSE b c d) Q s ↔ wlp (if beval s b then c else d) Q s := by
  constructor
  · intro h t run
    exact h t (.cexec_ifthenelse run)
  · intro h t run
    cases run with
    | cexec_ifthenelse branch => exact h t branch

/-- Conjunction of an assertion with a guard assertion (Definition 11.1). -/
def guarded (P : Assertion) (b : bexp) (value : Bool) : Assertion :=
  fun s ↦ P s ∧ beval s b = value

/-- The six rules of the Hoare proof system (Definition 11.4). -/
inductive Hoare : Assertion → com → Assertion → Prop where
  | skip : Hoare P .SKIP P
  | assign : Hoare (substAssertion Q x e) (.ASSIGN x e) Q
  | seq : Hoare P c R → Hoare R d Q → Hoare P (.SEQ c d) Q
  | cond : Hoare (guarded P b true) c Q → Hoare (guarded P b false) d Q →
      Hoare P (.IFTHENELSE b c d) Q
  | loop : Hoare (guarded P b true) c P → Hoare P (.WHILE b c) (guarded P b false)
  | consequence : (∀ s, P s → P₁ s) → Hoare P₁ c Q₁ → (∀ t, Q₁ t → Q t) → Hoare P c Q

private theorem loopValid (P : Assertion) (b : bexp) (c : com)
    (body : Valid (guarded P b true) c P) : Valid P (.WHILE b c) (guarded P b false) := by
  intro s t pre run
  generalize eq : com.WHILE b c = cmd at run
  induction run with
  | cexec_while_done test => cases eq; exact ⟨pre, test⟩
  | cexec_while_loop test first _ _ ih =>
    cases eq
    exact ih (body _ _ ⟨pre, test⟩ first) rfl
  | _ => cases eq

/-- Soundness of the Hoare proof system (Theorem 11.6). -/
theorem hoareSound (derivation : Hoare P c Q) : Valid P c Q := by
  induction derivation with
  | skip => intro s t pre run; cases run; exact pre
  | assign => exact assignmentValid _ _ _
  | seq _ _ left right => exact validSequence left right
  | @cond P b c Q d _ _ yes no =>
    intro s t pre run
    cases run with
    | cexec_ifthenelse branch =>
      cases guard : beval s b with
      | false => exact no s t ⟨pre, guard⟩ (by simpa [guard] using branch)
      | true => exact yes s t ⟨pre, guard⟩ (by simpa [guard] using branch)
  | loop _ ih => exact loopValid _ _ _ ih
  | consequence before _ after ih => exact validConsequence before ih after

/-- Fixed-point equation for `wlp` of a `while` loop (Lemma 11.7). -/
theorem wlpWhile (b : bexp) (c : com) (Q : Assertion) (s : store) :
    wlp (.WHILE b c) Q s ↔
      (beval s b = true → wlp c (wlp (.WHILE b c) Q) s) ∧
      (beval s b = false → Q s) := by
  constructor
  · intro h
    constructor
    · intro gb m body t rest
      exact h t (.cexec_while_loop gb body rest)
    · intro gb
      exact h s (.cexec_while_done gb)
  · rintro ⟨hT, hF⟩ t run
    rcases whileInversion run with ⟨gb, rfl⟩ | ⟨gb, m, body, rest⟩
    · exact hF gb
    · exact hT gb m body t rest

/-- Every post-fixed point of the loop unfolding operator implies `wlp` (Corollary 11.8). -/
theorem invariantPostFixed (J Q : Assertion) (b : bexp) (c : com)
    (pres : ∀ s, J s → beval s b = true → wlp c J s)
    (exit : ∀ s, J s → beval s b = false → Q s) :
    ∀ s, J s → wlp (.WHILE b c) Q s := by
  refine (validIffWlp J Q (.WHILE b c)).mp ?_
  refine validConsequence (fun _ h ↦ h) (loopValid J b c ?_) (fun s ⟨hj, hf⟩ ↦ exit s hj hf)
  intro s t ⟨hj, ht⟩ run
  exact pres s hj ht t run

/-- Annotated commands with loop invariants (Definition 11.9). -/
inductive acom where
  | skip
  | assign (x : ident) (e : aexp)
  | seq (c d : acom)
  | ite (b : bexp) (c d : acom)
  | loop (I : Assertion) (b : bexp) (c : acom)

/-- Erasure of invariant annotations (Definition 11.9). -/
def acom.erase : acom → com
  | .skip => .SKIP
  | .assign x e => .ASSIGN x e
  | .seq c d => .SEQ c.erase d.erase
  | .ite b c d => .IFTHENELSE b c.erase d.erase
  | .loop _ b c => .WHILE b c.erase

/-- Syntactic precondition computed from an annotated command (Definition 11.10). -/
def pre : acom → Assertion → Assertion
  | .skip, Q => Q
  | .assign x e, Q => substAssertion Q x e
  | .seq c d, Q => pre c (pre d Q)
  | .ite b c d, Q => fun s ↦ (beval s b = true → pre c Q s) ∧ (beval s b = false → pre d Q s)
  | .loop I _ _, _ => I

/-- Verification conditions generated from an annotated command (Definition 11.10). -/
def vc : acom → Assertion → Prop
  | .skip, _ => True
  | .assign _ _, _ => True
  | .seq c d, Q => vc c (pre d Q) ∧ vc d Q
  | .ite _ c d, Q => vc c Q ∧ vc d Q
  | .loop I b c, Q =>
      (∀ s, guarded I b true s → pre c I s) ∧
      (∀ s, guarded I b false s → Q s) ∧
      vc c I

/-- Soundness of verification-condition generation (Theorem 11.11). -/
theorem vcSound (c : acom) : ∀ Q, vc c Q → Hoare (pre c Q) c.erase Q := by
  induction c with
  | skip => intro Q _; exact .skip
  | assign => intro Q _; exact .assign
  | seq c d ihc ihd =>
    intro Q ⟨h1, h2⟩
    exact .seq (ihc _ h1) (ihd _ h2)
  | ite b c d ihc ihd =>
    intro Q ⟨h1, h2⟩
    exact .cond
      (.consequence (fun _ h ↦ h.1.1 h.2) (ihc _ h1) (fun _ h ↦ h))
      (.consequence (fun _ h ↦ h.1.2 h.2) (ihd _ h2) (fun _ h ↦ h))
  | loop I b c ih =>
    intro Q ⟨pres, exit, hc⟩
    exact .consequence
      (fun _ h ↦ h)
      (.loop (.consequence pres (ih _ hc) (fun _ h ↦ h)))
      exit

/-- Semantic consequence of VCG soundness (Theorem 11.11). -/
theorem vcSoundValid (P Q : Assertion) (c : acom)
    (entry : ∀ s, P s → pre c Q s) (hvc : vc c Q) :
    Valid P c.erase Q :=
  hoareSound (.consequence entry (vcSound c Q hvc) (fun _ h ↦ h))

/-- Validity of a Hoare triple for total correctness (Definition 12.1). -/
def TotalValid (P : Assertion) (c : com) (Q : Assertion) : Prop :=
  ∀ s, P s → ∃ t, cexec s c t ∧ Q t

/-- Total-correctness proof system (Definition 12.4). The loop rule has one subderivation for each natural number. -/
inductive TotalHoare : Assertion → com → Assertion → Prop where
  | skip : TotalHoare P .SKIP P
  | assign : TotalHoare (substAssertion Q x e) (.ASSIGN x e) Q
  | seq : TotalHoare P c R → TotalHoare R d Q → TotalHoare P (.SEQ c d) Q
  | cond : TotalHoare (guarded P b true) c Q → TotalHoare (guarded P b false) d Q →
      TotalHoare P (.IFTHENELSE b c d) Q
  | loop (μ : store → Nat) :
      (∀ j, TotalHoare (fun s ↦ P s ∧ beval s b = true ∧ μ s = j) c
                       (fun t ↦ P t ∧ μ t < j)) →
      TotalHoare P (.WHILE b c) (guarded P b false)
  | consequence : (∀ s, P s → P₁ s) → TotalHoare P₁ c Q₁ → (∀ t, Q₁ t → Q t) → TotalHoare P c Q

private theorem totalLoopValid (P : Assertion) (b : bexp) (c : com) (μ : store → Nat)
    (body : ∀ j, TotalValid (fun s ↦ P s ∧ beval s b = true ∧ μ s = j) c
                            (fun t ↦ P t ∧ μ t < j)) :
    TotalValid P (.WHILE b c) (guarded P b false) := by
  intro s pre
  generalize eq : μ s = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases guard : beval s b with
    | false => exact ⟨s, .cexec_while_done guard, pre, guard⟩
    | true =>
      obtain ⟨m, first, inv, smaller⟩ := body n s ⟨pre, guard, eq⟩
      obtain ⟨t, rest, post⟩ := ih (μ m) smaller m inv rfl
      exact ⟨t, .cexec_while_loop guard first rest, post⟩

/-- Soundness of the total-correctness proof system (Theorem 12.7). -/
theorem totalHoareSound (derivation : TotalHoare P c Q) : TotalValid P c Q := by
  induction derivation with
  | skip => exact fun s pre ↦ ⟨s, .cexec_skip, pre⟩
  | assign => exact fun _ pre ↦ ⟨_, .cexec_assign, pre⟩
  | seq _ _ left right =>
    intro s pre
    obtain ⟨m, first, middle⟩ := left s pre
    obtain ⟨t, second, post⟩ := right m middle
    exact ⟨t, .cexec_seq first second, post⟩
  | @cond P b c Q d _ _ yes no =>
    intro s pre
    cases guard : beval s b with
    | false =>
      obtain ⟨t, run, post⟩ := no s ⟨pre, guard⟩
      exact ⟨t, ifFalse guard run, post⟩
    | true =>
      obtain ⟨t, run, post⟩ := yes s ⟨pre, guard⟩
      exact ⟨t, ifTrue guard run, post⟩
  | loop μ _ ih => exact totalLoopValid _ _ _ μ ih
  | consequence before _ after ih =>
    intro s pre
    obtain ⟨t, run, post⟩ := ih s (before s pre)
    exact ⟨t, run, after t post⟩

/-- Weakest precondition for total correctness (Definition 12.9). -/
def wp (c : com) (Q : Assertion) : Assertion :=
  fun s ↦ ∃ t, cexec s c t ∧ Q t

/-- A total-correctness triple is valid iff its precondition implies `wp` (Lemma 12.10(2)). -/
theorem totalValidIffWp (P Q : Assertion) (c : com) :
    TotalValid P c Q ↔ ∀ s, P s → wp c Q s :=
  Iff.rfl

/-- In deterministic IMP, total validity implies partial validity (Section 12.2, Exercise 12.1). -/
theorem totalValid_valid (h : TotalValid P c Q) : Valid P c Q := by
  intro s t pre run
  obtain ⟨t', run', qt'⟩ := h s pre
  cases deterministic run run'
  exact qt'

/-- In deterministic IMP, `wp` is `wlp` conjoined with termination (Lemma 12.11). -/
theorem wpIffWlpAndTerm (c : com) (Q : Assertion) (s : store) :
    wp c Q s ↔ wlp c Q s ∧ ∃ t, cexec s c t := by
  constructor
  · rintro ⟨t, run, qt⟩
    refine ⟨fun t' run' ↦ ?_, t, run⟩
    cases deterministic run run'
    exact qt
  · rintro ⟨hwlp, t, run⟩
    exact ⟨t, run, hwlp t run⟩

end PLBook.IMP
