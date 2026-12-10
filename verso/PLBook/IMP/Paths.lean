import PLBook.IMP.Determinacy

namespace PLBook.IMP

/-- Every non-skip command can take a small step (Lemma 4.12). -/
theorem progress (c : com) (s : store) :
    c = .SKIP ∨ ∃ d t, red (c,s) (d,t) := by
  induction c with
  | SKIP => exact .inl rfl
  | ASSIGN => exact .inr ⟨_, _, .red_assign _ _ _⟩
  | SEQ a b ih _ =>
    right
    rcases ih with rfl | ⟨d, t, edge⟩
    · exact ⟨_, _, .red_seq_done b s⟩
    · exact ⟨_, _, .red_seq_step a b s d t edge⟩
  | IFTHENELSE => exact .inr ⟨_, _, .red_ifthenelse _ _ _ _⟩
  | WHILE b a _ =>
    cases h : beval s b with
    | false => exact .inr ⟨_, _, .red_while_done b a s h⟩
    | true => exact .inr ⟨_, _, .red_while_loop b a s h⟩

/-- Each IMP configuration has at most one small-step successor (Lemma 4.13). -/
theorem stepDeterminacy {p q r : com × store}
    (h₁ : red p q) (h₂ : red p r) : q = r := by
  induction h₁ generalizing r with
  | red_assign x a s =>
    cases h₂ with
    | red_assign => rfl
  | red_seq_done c s =>
    cases h₂ with
    | red_seq_done => rfl
    | red_seq_step _ _ _ _ _ hskip => cases hskip
  | red_seq_step c1 c s1 c2 s2 hstep ih =>
    cases h₂ with
    | red_seq_done => cases hstep
    | red_seq_step _ _ _ c2' s2' hstep' =>
      have e := ih hstep'
      cases e
      rfl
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

/-- The loop `while true do skip` has an infinite path indexed by `Nat` (Example 4.16). -/
theorem skipLoopInfinite (s : store) :
    infseq_with_function red (.WHILE .TRUE .SKIP, s) := by
  let w := com.WHILE .TRUE .SKIP
  let head := (w, s)
  let body := (com.SEQ .SKIP w, s)
  have enter : red head body := .red_while_loop _ _ _ rfl
  have repeatStep : red body head := .red_seq_done _ _
  refine ⟨fun i ↦ if i % 2 = 0 then head else body, rfl, ?_⟩
  intro i
  by_cases even : i % 2 = 0
  · have odd : (1+i) % 2 ≠ 0 := by omega
    simpa only [ite_eq_left even, ite_eq_right odd] using enter
  · have nextEven : (1+i) % 2 = 0 := by omega
    simpa only [ite_eq_left nextEven, ite_eq_right even] using repeatStep

private theorem omegaReachable {s : store} :
    ∀ {p q : com × store}, star red p q →
      (p = (.WHILE .TRUE .SKIP, s) ∨ p = (.SEQ .SKIP (.WHILE .TRUE .SKIP), s)) →
      (q = (.WHILE .TRUE .SKIP, s) ∨ q = (.SEQ .SKIP (.WHILE .TRUE .SKIP), s)) := by
  intro p q path
  induction path with
  | star_refl => intro hp; exact hp
  | star_step edge _ ih =>
    intro hp
    rcases hp with rfl | rfl
    · have := stepDeterminacy edge (.red_while_loop .TRUE .SKIP s rfl)
      exact ih (.inr this)
    · have := stepDeterminacy edge (.red_seq_done (.WHILE .TRUE .SKIP) s)
      exact ih (.inl this)

/-- The loop `while true do skip` has no terminating small-step path (Corollary 4.17). -/
theorem omegaNoTerminate (s t : store) :
    ¬ star red (.WHILE .TRUE .SKIP, s) (.SKIP, t) := by
  intro path
  rcases omegaReachable path (.inl rfl) with h | h <;> cases h

/-- A finite sequence represented by its first edge and its tail (Definition 4.5). -/
inductive PathOfLength (R : α → α → Prop) : Nat → α → α → Prop where
  | stop : PathOfLength R 0 p p
  | next : R p q → PathOfLength R n q r → PathOfLength R (n+1) p r

/-- A finite path exists if and only if a counted path of some length exists (Lemma 4.7). -/
theorem finiteIffLength : star R p q ↔ ∃ n, PathOfLength R n p q := by
  constructor
  · intro path
    induction path with
    | star_refl => exact ⟨0, .stop⟩
    | star_step edge _ ih =>
      obtain ⟨n, tail⟩ := ih
      exact ⟨n+1, .next edge tail⟩
  · rintro ⟨_, path⟩
    induction path with
    | stop => exact .star_refl _
    | next edge _ ih => exact .star_step edge ih

/-- Evaluation contexts for IMP commands (Definition 5.2). -/
inductive ectx : Type where
  | hole
  | seqL (E : ectx) (k : com)

/-- Plugging a command into an IMP evaluation context (Definition 5.2). -/
def ectx.plug : ectx → com → com
  | .hole, c => c
  | .seqL E k, c => .SEQ (E.plug c) k

/-- A single small step lifts through any evaluation context (Lemma 5.3). -/
theorem stepInContext (E : ectx) (h : red (c, s) (c', s')) :
    red (E.plug c, s) (E.plug c', s') := by
  induction E with
  | hole => exact h
  | seqL E k ih => exact .red_seq_step _ _ _ _ _ ih

/-- Attaching a sequence suffix `k` to a configuration (Definition 5.1). -/
def withSuffix (k : com) (p : com × store) := (com.SEQ p.1 k, p.2)

/-- Path lifting through a sequence context preserves path length (Lemma 5.6). -/
theorem liftLength (k : com) (path : PathOfLength red n p q) :
    PathOfLength red n (withSuffix k p) (withSuffix k q) := by
  induction path with
  | stop => exact .stop
  | next edge _ ih => exact .next (.red_seq_step _ _ _ _ _ edge) ih

private theorem appendPath (first : star R p q) (second : star R q r) : star R p r := by
  induction first with
  | star_refl => exact second
  | star_step edge _ ih => exact .star_step edge (ih second)

/-- Composing a terminating path for `a` with a path for `b` yields a path for `a; b` (Lemma 5.7). -/
theorem sequencePath (left : star red (a,s) (.SKIP,m)) (right : star red (b,m) q) :
    star red (.SEQ a b,s) q := by
  obtain ⟨n, path⟩ := finiteIffLength.mp left
  exact appendPath (finiteIffLength.mpr ⟨n, liftLength b path⟩)
    (.star_step (.red_seq_done b m) right)

private theorem pathFromExecution (d : cexec s c t) : star red (c,s) (.SKIP,t) := by
  induction d with
  | cexec_skip => exact .star_refl _
  | cexec_assign => exact .star_step (.red_assign _ _ _) (.star_refl _)
  | cexec_seq _ _ left right => exact sequencePath left right
  | cexec_ifthenelse _ ih => exact .star_step (.red_ifthenelse _ _ _ _) ih
  | cexec_while_done guard => exact .star_step (.red_while_done _ _ _ guard) (.star_refl _)
  | cexec_while_loop guard _ _ body rest =>
    exact .star_step (.red_while_loop _ _ _ guard) (sequencePath body rest)

/-- Head expansion: an execution after one small step extends backward across that step (Lemma 5.10). -/
theorem executionBeforeStep (edge : red p q) (d : cexec q.2 q.1 t) : cexec p.2 p.1 t := by
  induction edge generalizing t with
  | red_assign => cases d; exact .cexec_assign
  | red_seq_done => exact .cexec_seq .cexec_skip d
  | red_seq_step _ _ _ _ _ _ ih =>
    cases d with
    | cexec_seq left right => exact .cexec_seq (ih left) right
  | red_ifthenelse => exact .cexec_ifthenelse d
  | red_while_done _ _ _ guard => cases d; exact .cexec_while_done guard
  | red_while_loop _ _ _ guard =>
    cases d with
    | cexec_seq body rest => exact .cexec_while_loop guard body rest

/-- Extending a big-step execution backward across a finite counted path (Lemma 5.11). -/
theorem executionBeforePath (path : PathOfLength red n p q) (d : cexec q.2 q.1 t) :
    cexec p.2 p.1 t := by
  induction path with
  | stop => exact d
  | next edge _ ih => exact executionBeforeStep edge (ih d)

/-- Big-step execution and terminating small-step paths agree (Theorem 5.8). -/
theorem terminatingEquivalence : cexec s c t ↔ star red (c,s) (.SKIP,t) := by
  refine ⟨pathFromExecution, ?_⟩
  intro path
  obtain ⟨_, counted⟩ := finiteIffLength.mp path
  exact executionBeforePath counted .cexec_skip

/-- Two terminating small-step paths from the same configuration end in the same state (Corollary 5.13). -/
theorem terminalUnique
    (h₁ : star red (c, s) (.SKIP, t)) (h₂ : star red (c, s) (.SKIP, t')) : t = t' :=
  deterministic (terminatingEquivalence.mpr h₁) (terminatingEquivalence.mpr h₂)

end PLBook.IMP
