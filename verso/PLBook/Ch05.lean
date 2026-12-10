import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Big-Step and Small-Step Semantics Agree" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

> *Map position.* Part 1 · operational semantics. This chapter joins the big-step semantics ([Chapters 2–3](chapter-02/index.html)) to the small-step semantics ([Chapter 4](chapter-04/index.html)).
>
> *Limit of Chapter 4.* [Chapter 4](chapter-04/index.html) describes a run as a path of transitions, but nothing yet guarantees that these paths end in exactly the states predicted by the execution trees of [Chapter 2](chapter-02/index.html).
>
> *Link to what follows.* Theorem 5.8 lets [Chapter 6](chapter-06/index.html) use whichever semantics is convenient. Its two-direction proof pattern returns in [Chapter 9](chapter-09/index.html) (denotational versus operational), in the compiler chapters ([Chapters 14–16](chapter-14/index.html), Appendix A in v2.0), and through evaluation contexts in the CEK machine (Chapter 16 in v2.0).

*Lean 4 verification:* 7 theorems checked in Lean (7/7 listed items) · [Browse Paths.lean](lean/Paths.html)

# Why prove that two semantics agree
%%%
tag := "ch05-s1"
%%%

We now have two definitions of what an IMP command does. [Chapter 2 (Definition 2.3)](chapter-02/index.html#ch02-s2) relates a command and an initial state to a final state by a finite execution tree, $`\sigma\vdash c\Downarrow\sigma'`. [Chapter 4 (Definition 4.3)](chapter-04/index.html#ch04-s1) describes the same run as a path of configurations $`\langle c,\sigma\rangle\to\langle c_1,\sigma_1\rangle\to\cdots`. Both sets of rules were written by hand, and nothing in their definitions forces them to describe the same language. Had we written a small-step rule that lets the right operand of a sequence move first, the paths would still look reasonable, yet some programs would end in different states. A semantics is a specification; two specifications of one language must be checked against each other.

The theorem of this chapter is that check. It says that a command started in $`\sigma` has a big-step execution to $`\sigma'` exactly when its small-step path from $`\langle c,\sigma\rangle` reaches $`\langle\mathsf{skip},\sigma'\rangle`. After it is proved, every fact about terminating runs can be established in the semantics where it is easiest and transported to the other. Big-step trees are convenient for induction over whole runs: determinacy ([Chapter 3](chapter-03/index.html)) and the soundness of Hoare logic ([Chapters 10–12](chapter-10/index.html)) are proved on trees. Small-step paths are convenient whenever intermediate states matter: nontermination ([Chapter 4](chapter-04/index.html)), abstract machines (Chapter 16 in v2.0) and compiled code ([Chapters 14–16](chapter-14/index.html), Appendix A in v2.0).

The theorem is also the first instance of a pattern that organizes much of this book. [Chapter 9](chapter-09/index.html) proves that the denotational meaning of a command agrees with its big-step execution. [Chapters 14–16](chapter-14/index.html) (Appendix A in v2.0) prove that the machine code produced by a compiler realizes every big-step execution of the source. Each time there are two descriptions of one behavior, two implications, and an induction on a different object in each direction. The present chapter is the simplest place to learn this pattern, because both sides belong to *operational semantics* and every case is short.

An engineering analogy may help. A reference interpreter and an optimized implementation are often compared by differential testing, which checks finitely many programs. An agreement theorem plays the same role for all programs at once. Its proof also tells us _why_ they agree: the two directions identify exactly which small-step edges correspond to which big-step rules.

The shapes of the two objects differ most for a sequence $`c_1;c_2`. A tree has one child per operand. A path executes $`c_1` while $`c_2` waits, unchanged, in the residual command. To relate them we need a precise account of executing a command _inside_ a larger one. §5.2 supplies it.

# Sequence contexts: the hole on the left
%%%
tag := "ch05-s2"
%%%

*Definition 5.1 (Sequence context).* For a command $`k`, the *sequence context* with suffix $`k` is the command with a hole on the left, written $`\square;k`. _Plugging_ a command $`c` into it gives $`(\square;k)[c]=c;k`. Here $`k` is an arbitrary command.

Only the left position of a sequence is a hole, because only the left operand of a sequence can move. Table 5.A shows how each small-step rule of [Chapter 4](chapter-04/index.html#ch04-s1) interacts with the context.

*Table 5.A (How small-step rules interact with $`\square;k`).*

:::table +header
*
  * Content of the hole
  * What happens to $`\langle c;k,\sigma\rangle`
  * Rule (Definition 4.3)
*
  * $`c\neq\mathsf{skip}` with $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`
  * the step happens inside the hole; the context $`\square;k` is unchanged
  * lifting rule
*
  * $`\mathsf{skip}`
  * the context dissolves: $`\langle\mathsf{skip};k,\sigma\rangle\to\langle k,\sigma\rangle`
  * skip-discarding rule
*
  * — (the suffix $`k`)
  * never steps while the hole is unfinished
  * no rule
:::

Following a command through the context $`\square;k` therefore has three stages:

$$`\langle c;k,\sigma\rangle \xrightarrow{\text{lifted step of }c} \langle c';k,\sigma'\rangle \xrightarrow{\text{more lifted steps}} \langle\mathsf{skip};k,\sigma_1\rangle \xrightarrow{\text{discard }\mathsf{skip}} \langle k,\sigma_1\rangle.`

Contexts nest. In $`(a;c);d` the active command $`a` sits in the hole of $`(\square;c);d`.

*Definition 5.2 (Evaluation context of IMP).* *Evaluation contexts* are generated by $`E::=\square\mid E;k`, with plugging $`\square[c]=c` and $`(E;k)[c]=E[c];k`.

*Lemma 5.3 (Steps in context).* If $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`, then $`\langle E[c],\sigma\rangle\to\langle E[c'],\sigma'\rangle` for every evaluation context $`E`.

*Proof.* Structural induction on $`E`.

1. For $`E=\square` the claim is the hypothesis.
2. For $`E=E_0;k` the induction hypothesis gives $`\langle E_0[c],\sigma\rangle\to\langle E_0[c'],\sigma'\rangle`; one application of the lifting rule with suffix $`k` gives the step of $`E_0[c];k`. $`\square`

:::disclosure
Lean 4 formalization · ectx, ectx.plug, stepInContext (Checked in Lean)

```signature
theorem PLBook.IMP.stepInContext
    {c : PLBook.IMP.com} {s : PLBook.IMP.store} {c' : PLBook.IMP.com} {s' : PLBook.IMP.store}
    (E : PLBook.IMP.ectx) (h : PLBook.IMP.red (c, s) (c', s')) :
    PLBook.IMP.red (E.plug c, s) (E.plug c', s')
```

`ectx` models $`E::=\square\mid E;k` with `ectx.plug`, and `stepInContext` inducts on `E`, returning `h` at `.hole` and wrapping the induction hypothesis in `red_seq_step` at `.seqL`. [View full proof in Paths.lean](lean/Paths.html#stepInContext)
:::

The same idea organizes Part 2. For call-by-value λ-terms, evaluation contexts $`E::=\square\mid E\,t\mid v\,E` (Chapter 16 in v2.0) pair with a single computation rule $`E[(\lambda x.t)\,v]\to E[[x\mapsto v]t]`; the CEK machine then stores $`E` as an explicit data structure, the continuation.

*Table 5.B (Evaluation contexts in IMP versus CBV λ-calculus).*

:::table +header
*
  * Aspect
  * IMP (this chapter)
  * CBV λ-calculus (v2.0 Ch. 16)
*
  * Contexts
  * $`E::=\square\mid E;k`
  * $`E::=\square\mid E\,t\mid v\,E`
*
  * Redexes in the hole
  * assignment, $`\mathsf{skip};k`, conditional, loop
  * $`(\lambda x.t)\,v`
*
  * Finished hole
  * $`\mathsf{skip}`
  * a value $`v`
*
  * Machine view
  * the suffixes waiting to run
  * the continuation K of CEK
:::

*Example 5.4 (Lifting one assignment).* Let $`\sigma_1=\sigma[x\mapsto2]` and fix the suffix `y := x`, with $`x\neq y`. The assignment step $`\langle x:=2,\sigma\rangle\to\langle\mathsf{skip},\sigma_1\rangle` lifts to $`\langle x:=2;\ y:=x,\sigma\rangle\to\langle\mathsf{skip};\ y:=x,\sigma_1\rangle`. At this point `y` still has its old value: no transition of the suffix has been used. Only after the skip is discarded does `y := x` read the updated `x`.

*Definition 5.5 (Path lifting).* Given a path $`\langle c_0,\sigma_0\rangle\to\cdots\to\langle c_n,\sigma_n\rangle` and a suffix $`k`, its *path lifting* is the sequence $`\langle c_0;k,\sigma_0\rangle,\ldots,\langle c_n;k,\sigma_n\rangle`: every command is placed in the context $`\square;k` and every state is kept.

*Lemma 5.6 (Lifting).* If $`\langle c,\sigma\rangle\to^{n}\langle c',\sigma'\rangle`, then $`\langle c;k,\sigma\rangle\to^{n}\langle c';k,\sigma'\rangle`.

*Proof.* Induction on $`n`, for all starting configurations.

1. $`n=0`. Then $`c=c'` and $`\sigma=\sigma'`, so the lifted endpoints coincide and the zero-edge path suffices.
2. $`n=j+1`. Split off the first edge $`\langle c,\sigma\rangle\to\langle d,\tau\rangle` and a tail $`\langle d,\tau\rangle\to^{j}\langle c',\sigma'\rangle`.
3. The lifting rule turns the first edge into $`\langle c;k,\sigma\rangle\to\langle d;k,\tau\rangle`.
4. The induction hypothesis, applied at the new start $`\langle d,\tau\rangle`, gives $`\langle d;k,\tau\rangle\to^{j}\langle c';k,\sigma'\rangle`. Prepending the edge yields $`j+1` edges. $`\square`

:::disclosure
Lean 4 formalization · liftLength (Checked in Lean)

```signature
theorem PLBook.IMP.liftLength
    {n : Nat} {p q : PLBook.IMP.com × PLBook.IMP.store}
    (k : PLBook.IMP.com) (path : PLBook.IMP.PathOfLength PLBook.IMP.red n p q) :
    PLBook.IMP.PathOfLength PLBook.IMP.red n (PLBook.IMP.withSuffix k p) (PLBook.IMP.withSuffix k q)
```

Induction on `PathOfLength` maps `.stop` to `.stop` and wraps each edge with `red_seq_step`, preserving the exact edge count `n`. [View full proof in Paths.lean](lean/Paths.html#liftLength)
:::

When $`c'=\mathsf{skip}` the lifted path ends at $`\langle\mathsf{skip};k,\sigma'\rangle`, _not_ at $`\langle k,\sigma'\rangle`. One more edge, the skip-discarding rule, is needed. Forgetting it produces path segments whose endpoints do not meet. Lifting also respects concatenation: if a path is cut at $`\langle c'',\sigma''\rangle`, the two lifted pieces meet at $`\langle c'';k,\sigma''\rangle`, so steps may be grouped freely.

*Lemma 5.7 (Sequencing paths).* If $`\langle c_1,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle` and $`\langle c_2,\sigma_1\rangle\to^*q`, then $`\langle c_1;c_2,\sigma\rangle\to^*q`.

*Proof.*

1. By [Chapter 4, Lemma 4.7](chapter-04/index.html#ch04-s2) the first path has some length $`i`.
2. Lemma 5.6 with suffix $`c_2` gives $`\langle c_1;c_2,\sigma\rangle\to^{i}\langle\mathsf{skip};c_2,\sigma_1\rangle`.
3. The skip-discarding rule gives $`\langle\mathsf{skip};c_2,\sigma_1\rangle\to\langle c_2,\sigma_1\rangle`, the start of the second path.
4. Joining the three pieces (using [Lemma 4.7](chapter-04/index.html#ch04-s2) again) gives the claim. If $`c_1=\mathsf{skip}` then $`i=0`, and step 3 is still needed. $`\square`

:::disclosure
Lean 4 formalization · sequencePath (Checked in Lean)

```signature
theorem PLBook.IMP.sequencePath
    {a : PLBook.IMP.com} {s m : PLBook.IMP.store} {b : PLBook.IMP.com}
    {q : PLBook.IMP.com × PLBook.IMP.store}
    (left : PLBook.IMP.star PLBook.IMP.red (a, s) (.SKIP, m))
    (right : PLBook.IMP.star PLBook.IMP.red (b, m) q) :
    PLBook.IMP.star PLBook.IMP.red (.SEQ a b, s) q
```

Converts `left` via `finiteIffLength`, lifts it through `liftLength b`, and appends the `red_seq_done` edge followed by `right`. [View full proof in Paths.lean](lean/Paths.html#sequencePath)
:::

# The main theorem and the strategy of its proof
%%%
tag := "ch05-s3"
%%%

*Theorem 5.8 (Agreement on terminating executions).* For all $`c,\sigma,\sigma'`,

$$`\sigma\vdash c\Downarrow\sigma'\iff\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

:::disclosure
Lean 4 formalization · terminatingEquivalence (Checked in Lean)

```signature
theorem PLBook.IMP.terminatingEquivalence
    {s : PLBook.IMP.store} {c : PLBook.IMP.com} {t : PLBook.IMP.store} :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t)
```

Pairs forward induction on `cexec` (`pathFromExecution`, using `sequencePath`) with backward induction on counted path length (`finiteIffLength` + `executionBeforePath` starting from `.cexec_skip`). [View full proof in Paths.lean](lean/Paths.html#terminatingEquivalence)
:::

The two directions are proved by different inductions. The forward direction is given a tree, so it uses induction on derivations and assembles a path. The backward direction is given a path; it inducts on the path length and rebuilds a tree one edge at a time, starting from the end.

*Table 5.C (Comparison of the two directions of Theorem 5.8).*

:::table +header
*
  * Aspect
  * Big → Small (§5.4)
  * Small → Big (§5.5)
*
  * Given
  * derivation $`D:\sigma\vdash c\Downarrow\sigma'`
  * path $`\langle c,\sigma\rangle\to^{n}\langle\mathsf{skip},\sigma'\rangle`
*
  * Induction on
  * the derivation $`D` (induction on derivations)
  * the path length $`n`
*
  * Induction property
  * $`P(D)`: $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`
  * from a tree for the endpoint, a tree for the start (Lemma 5.11)
*
  * Key lemma
  * Lifting (5.6), Sequencing paths (5.7)
  * Execution before one step / head expansion (5.10)
*
  * Sequence case
  * lift left path, discard skip, append right path
  * invert the sequence tree, apply the induction hypothesis at the intermediate state
*
  * Generalization needed
  * none; endpoints come from $`D`
  * Lemma 5.10 quantifies the final state $`\sigma'`
*
  * What is built
  * a path, by concatenation
  * a tree, extended backwards
:::

The asymmetry is real. A tree already contains the intermediate state of every sequence, so the forward proof only has to arrange edges. A path does not mark where $`c_1` stops and $`c_2` starts; the backward proof recovers that boundary by inversion of a tree it has already rebuilt.

# From execution trees to paths
%%%
tag := "ch05-s4"
%%%

For $`D:\sigma\vdash c\Downarrow\sigma'` let $`P(D)\coloneqq\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`. We prove $`P(D)` by induction on derivations ([Chapter 3, Lemma 3.5](chapter-03/index.html#ch03-s1)), one case per rule of [Chapter 2, Definition 2.3](chapter-02/index.html#ch02-s2).

1. _Skip._ $`c=\mathsf{skip}`, $`\sigma'=\sigma`. Take the zero-edge path.
2. _Assignment._ $`c=(x:=e)`, $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. The small-step assignment rule gives one edge.
3. _Sequence._ $`c=c_1;c_2` with children $`D_1:\sigma\vdash c_1\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`. The induction hypotheses $`P(D_1)` and $`P(D_2)` are exactly the two premises of Lemma 5.7 (with $`q=\langle\mathsf{skip},\sigma'\rangle`). The resulting path is $`\langle c_1;c_2,\sigma\rangle\to^{i}\langle\mathsf{skip};c_2,\sigma_1\rangle\to\langle c_2,\sigma_1\rangle\to^{j}\langle\mathsf{skip},\sigma'\rangle`.
4. _Conditional._ The child derivation runs the branch $`k` selected by $`B(b,\sigma)` from $`\sigma` to $`\sigma'`. The conditional step $`\langle\mathsf{if}\ldots,\sigma\rangle\to\langle k,\sigma\rangle` followed by the path from the induction hypothesis works.
5. _Loop, false guard._ $`\sigma'=\sigma`; the loop exit rule gives one edge to $`\langle\mathsf{skip},\sigma\rangle`.
6. _Loop, true guard._ Write $`W=\mathsf{while}\ b\ \mathsf{do}\ a`. The children are $`D_a:\sigma\vdash a\Downarrow\sigma_1` and $`D_W:\sigma_1\vdash W\Downarrow\sigma'`. The iteration rule gives $`\langle W,\sigma\rangle\to\langle a;W,\sigma\rangle`; Lemma 5.7 applied to $`P(D_a)` and $`P(D_W)` continues from $`\langle a;W,\sigma\rangle` to $`\langle\mathsf{skip},\sigma'\rangle`.

The induction is legitimate in case 6 even though $`W` reappears: $`D_W` is a proper subtree of $`D`, so its induction hypothesis is available. Structural induction on $`c` would fail here, as [Chapter 3](chapter-03/index.html#ch03-s1) explained. $`\square` (forward direction)

*Example 5.9 (A loop, forwards).* Let $`W` be `while x < 1 do x := x + 1`, $`a` its body, $`\sigma(x)=0` and $`\sigma_1=\sigma[x\mapsto1]`. The big-step tree has the true-guard rule at its root, a left child $`\sigma\vdash a\Downarrow\sigma_1` (an assignment) and a right child $`\sigma_1\vdash W\Downarrow\sigma_1` (a false-guard exit). The construction yields

$$`\langle W,\sigma\rangle\to\langle a;W,\sigma\rangle\to\langle\mathsf{skip};W,\sigma_1\rangle\to\langle W,\sigma_1\rangle\to\langle\mathsf{skip},\sigma_1\rangle.`

The first edge is the iteration rule, the second is the left child lifted through $`\square;W`, the third discards skip, and the fourth is the right child.

# From paths to execution trees
%%%
tag := "ch05-s5"
%%%

A path is a list of edges, and its first edge is the one we can always inspect. Removing it leaves a shorter path, so induction on length gives a tree for $`\langle d,\sigma_1\rangle`, the configuration _after_ the first edge. We must extend that tree backwards over one edge. This is the head-expansion lemma.

*Lemma 5.10 (Execution before one step; head expansion).* If $`\langle c,\sigma\rangle\to\langle d,\sigma_1\rangle` and $`\sigma_1\vdash d\Downarrow\sigma'`, then $`\sigma\vdash c\Downarrow\sigma'`.

*Proof strategy.* We use induction on derivations of the step. Only the lifting rule has a step as premise, so only that case has an induction hypothesis. The final state must be quantified inside the induction property:

$$`H(\langle c,\sigma\rangle\to\langle d,\sigma_1\rangle)\coloneqq\forall\sigma'.\ (\sigma_1\vdash d\Downarrow\sigma')\Rightarrow(\sigma\vdash c\Downarrow\sigma').`

In the lifting case we shall apply the induction hypothesis at an _intermediate_ state, not at the final state of the whole command. This is the same move as the inner quantifier in the determinacy proof of [Chapter 3](chapter-03/index.html#ch03-s2).

*Proof.* Fix the step and assume $`\sigma_1\vdash d\Downarrow\sigma'`. There is one case per small-step rule.

1. _Assignment._ $`c=(x:=e)`, $`d=\mathsf{skip}`, $`\sigma_1=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. Inversion of $`\sigma_1\vdash\mathsf{skip}\Downarrow\sigma'` gives $`\sigma'=\sigma_1` ([Lemma 3.3(1)](chapter-03/index.html#ch03-inversion)); the big-step assignment rule gives $`\sigma\vdash x:=e\Downarrow\sigma_1`. No induction hypothesis is used.
2. _Discarding skip._ $`c=\mathsf{skip};k`, $`d=k`, $`\sigma_1=\sigma`. We have $`\sigma\vdash k\Downarrow\sigma'`, and the skip rule gives $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`. The sequence rule with intermediate state $`\sigma` gives $`\sigma\vdash\mathsf{skip};k\Downarrow\sigma'`. No induction hypothesis is used.
3. _Lifting._ $`c=c_1;k`, $`d=c_1';k`, with premise $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma_1\rangle` and induction hypothesis $`\forall\tau.\ (\sigma_1\vdash c_1'\Downarrow\tau)\Rightarrow(\sigma\vdash c_1\Downarrow\tau)`. Invert $`\sigma_1\vdash c_1';k\Downarrow\sigma'` ([Lemma 2.6](chapter-02/index.html#ch02-s3)): there is $`\sigma_2` with $`\sigma_1\vdash c_1'\Downarrow\sigma_2` and $`\sigma_2\vdash k\Downarrow\sigma'`. Apply the induction hypothesis at $`\tau=\sigma_2` to obtain $`\sigma\vdash c_1\Downarrow\sigma_2`—*this is the only use of the induction hypothesis, and it is used at $`\sigma_2`, not at $`\sigma'`*. The sequence rule joins this with $`\sigma_2\vdash k\Downarrow\sigma'` to yield $`\sigma\vdash c_1;k\Downarrow\sigma'`.
4. _Conditional._ $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`, $`d` is the branch selected by $`B(b,\sigma)`, $`\sigma_1=\sigma`. We have $`\sigma\vdash d\Downarrow\sigma'` for the selected branch, so the big-step conditional rule with the same guard value gives $`\sigma\vdash c\Downarrow\sigma'`.
5. _Loop exit._ $`c=W`, $`B(b,\sigma)=\mathsf{false}`, $`d=\mathsf{skip}`, $`\sigma_1=\sigma`. Inversion of $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'` gives $`\sigma'=\sigma`, and the big-step exit rule with the false guard gives $`\sigma\vdash W\Downarrow\sigma`.
6. _Loop iteration._ $`c=W=\mathsf{while}\ b\ \mathsf{do}\ a`, $`B(b,\sigma)=\mathsf{true}`, $`d=a;W`, $`\sigma_1=\sigma`. Invert $`\sigma\vdash a;W\Downarrow\sigma'`: there is $`\sigma_2` with $`\sigma\vdash a\Downarrow\sigma_2` and $`\sigma_2\vdash W\Downarrow\sigma'`. The big-step iteration rule takes the true guard (from the step) and these two derivations to give $`\sigma\vdash W\Downarrow\sigma'`.

The six cases exhaust the small-step rules. $`\square`

:::disclosure
Lean 4 formalization · executionBeforeStep (Checked in Lean)

```signature
theorem PLBook.IMP.executionBeforeStep
    {p q : PLBook.IMP.com × PLBook.IMP.store} {t : PLBook.IMP.store}
    (edge : PLBook.IMP.red p q) (d : PLBook.IMP.cexec q.2 q.1 t) :
    PLBook.IMP.cexec p.2 p.1 t
```

Runs `induction edge generalizing t`, keeping the final store quantified so `red_seq_step` can invert `d` into `cexec_seq left right` and apply `ih` to `left` at the intermediate store. [View full proof in Paths.lean](lean/Paths.html#executionBeforeStep)
:::

*Lemma 5.11 (Execution before a path).* If $`\langle c,\sigma\rangle\to^{n}\langle d,\tau\rangle` and $`\tau\vdash d\Downarrow\sigma'`, then $`\sigma\vdash c\Downarrow\sigma'`.

*Proof.* Induction on $`n`, for all starting configurations.

1. $`n=0`: the configurations coincide; return the given tree.
2. $`n=j+1`: split off $`\langle c,\sigma\rangle\to\langle d_1,\sigma_1\rangle`. The induction hypothesis on the tail of length $`j` gives $`\sigma_1\vdash d_1\Downarrow\sigma'`. Lemma 5.10 extends it over the first edge. $`\square`

:::disclosure
Lean 4 formalization · executionBeforePath (Checked in Lean)

```signature
theorem PLBook.IMP.executionBeforePath
    {n : Nat} {p q : PLBook.IMP.com × PLBook.IMP.store} {t : PLBook.IMP.store}
    (path : PLBook.IMP.PathOfLength PLBook.IMP.red n p q) (d : PLBook.IMP.cexec q.2 q.1 t) :
    PLBook.IMP.cexec p.2 p.1 t
```

Inducts on `path`: `.stop` returns `d`, and `.next edge _ ih` prepends `edge` via `executionBeforeStep`. [View full proof in Paths.lean](lean/Paths.html#executionBeforePath)
:::

*Completing Theorem 5.8 (backward direction).* Given $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`, [Chapter 4, Lemma 4.7](chapter-04/index.html#ch04-s2) gives a length $`n`. Apply Lemma 5.11 with $`d=\mathsf{skip}`, $`\tau=\sigma'` and the skip-rule tree $`\sigma'\vdash\mathsf{skip}\Downarrow\sigma'`. $`\square`

*Example 5.12 (The loop, backwards).* Rebuild the tree of Example 5.9 from the last edge to the first.

1. At $`\langle\mathsf{skip},\sigma_1\rangle` the skip rule gives $`\sigma_1\vdash\mathsf{skip}\Downarrow\sigma_1`.
2. Edge 4 (exit): case 5 gives $`\sigma_1\vdash W\Downarrow\sigma_1`.
3. Edge 3 (discard skip): case 2 gives $`\sigma_1\vdash\mathsf{skip};W\Downarrow\sigma_1`.
4. Edge 2 (lifted assignment): case 3. Inverting the sequence tree of step 3 yields middle state $`\sigma_1` (forced by its left skip); case 1 replaces the left child by $`\sigma\vdash a\Downarrow\sigma_1`. The result is $`\sigma\vdash a;W\Downarrow\sigma_1`, now in the _old_ state.
5. Edge 1 (iteration): case 6 rebuilds the root $`\sigma\vdash W\Downarrow\sigma_1`.

Each backward move keeps the same final state $`\sigma_1` and builds a new tree; none needs to undo the assignment’s state update. That is why Lemma 5.10 is stated for configurations with an arbitrary common final state.

# What the endpoints record
%%%
tag := "ch05-s6"
%%%

Theorem 5.8 identifies terminating final states and nothing more. Table 5.D separates what agrees from what does not.

*Table 5.D (What Theorem 5.8 relates).*

:::table +header
*
  * Aspect
  * Big-step tree
  * Small-step path
  * Related by Theorem 5.8?
*
  * Final state of a terminating run
  * root of the tree
  * state at $`\mathsf{skip}`
  * yes
*
  * Size measure
  * height ([Chapter 2, §2.4](chapter-02/index.html#ch02-s4))
  * number of edges
  * no
*
  * Intermediate states
  * only at sequence/loop boundaries
  * every configuration
  * no
*
  * Nontermination
  * absence of any tree
  * an infinite path ([Chapter 4](chapter-04/index.html#ch04-s3))
  * not by this theorem
:::

For `x := 1; y := 2` the tree has height 1 while the path has 3 edges (two writes and one skip disposal). Nor does the theorem build an infinite path when no tree exists; [Chapter 4](chapter-04/index.html#ch04-s3) gave an explicit witness for $`\Omega`.

Facts stated only through endpoints do transfer.

*Corollary 5.13 (Uniqueness of terminal results).* If $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle` and $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma''\rangle`, then $`\sigma'=\sigma''`.

*Proof.*

1. The backward direction of Theorem 5.8 gives $`\sigma\vdash c\Downarrow\sigma'` and $`\sigma\vdash c\Downarrow\sigma''`.
2. Determinacy ([Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2)) gives $`\sigma'=\sigma''`. $`\square`

:::disclosure
Lean 4 formalization · terminalUnique (Checked in Lean)

```signature
theorem PLBook.IMP.terminalUnique
    {c : PLBook.IMP.com} {s t t' : PLBook.IMP.store}
    (h₁ : PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t))
    (h₂ : PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t')) : t = t'
```

Converts both terminating small-step paths to big-step derivations via `terminatingEquivalence.mpr` and closes directly with Chapter 3’s `deterministic`. [View full proof in Paths.lean](lean/Paths.html#terminalUnique)
:::

This does not by itself imply that the first small step is unique. A different transition system could split into two routes that later rejoin with the same final state; uniqueness of a step is a separate fact ([Chapter 4, Lemma 4.13](chapter-04/index.html#ch04-progress)).

*Bridge.* [Chapter 6](chapter-06/index.html) defines program equivalence through final states, and Theorem 5.8 lets it argue with either semantics. [Chapter 9](chapter-09/index.html) repeats the two-direction pattern between operational and denotational meaning, and [Chapters 14–16](chapter-14/index.html) (Appendix A in v2.0) use the forward pattern (tree → machine path, with code placed in a larger program just as commands are placed in $`\square;k`). Chapter 16 in v2.0 generalizes Definition 5.2 to λ-terms.

# Exercises
%%%
tag := "ch05-s7"
number := false
%%%

*5.1.* Count the small steps for two assignments composed sequentially. Give the size of the corresponding big-step tree, counting rule applications.

*5.2.* In case 6 of Lemma 5.10, write the three premises needed by the big-step rule, with their states, and say where each comes from.

*5.3.* A proposed lifting lemma claims that $`\langle a,\sigma\rangle\to^{n}\langle\mathsf{skip},\sigma'\rangle` implies $`\langle a;k,\sigma\rangle\to^{n}\langle k,\sigma'\rangle`. Refute it at $`n=0` and repair it.

*5.4.* Show that every command $`c\neq\mathsf{skip}` can be written as $`E[r]` for exactly one evaluation context $`E` (Definition 5.2) and one _redex_ $`r`, where a redex is an assignment, a command $`\mathsf{skip};k`, a conditional or a loop.

*5.5.* Suppose Lemma 5.10 were proved with the final state $`\sigma'` fixed before the induction. Identify the step of case 3 that fails.

*Further problem.* Compare terminating paths of two transition systems _in both directions_. Replace the assignment transition by two transitions through a fresh residual command `pending(x,v)`: the first evaluates the expression in the current state and records its value `v`, the second writes `v` and goes to skip. For loop-free source commands, prove that a terminating path to $`\langle\mathsf{skip},\sigma'\rangle` exists in the old system if and only if one exists in the new, and compute the change in path length. Count assignments _executed_ along the path, not assignments written in the program.

::::proofExercise
Given an execution tree for $`c_1;c_2` with intermediate state $`\sigma_1`, construct its small-step path (Lemma 5.7). Mark the two configurations immediately before and after the skip-discarding edge between the two runs. Which of them is the starting configuration of the path for $`c_2`?

:::disclosure
Hint

Apply Lemma 5.6 to lift the path for $`c_1` through the sequence context $`\square;c_2`. Where does that lifted path stop?
:::

:::disclosure
Premises

The induction hypotheses give paths $`\langle c_1,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle` and $`\langle c_2,\sigma_1\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`.
:::

:::disclosure
Conclusion

Lifting reaches $`\langle\mathsf{skip};c_2,\sigma_1\rangle`; the skip-discarding edge moves to $`\langle c_2,\sigma_1\rangle`, which is the starting configuration of the path for $`c_2`. Both carry $`\sigma_1`; only the command changes.
:::

:::disclosure
Proof outline

From a tree, induct on the execution derivation (Theorem 5.8 forward). From a path ending at skip, induct on its length using Lemma 5.10 and Lemma 5.11 to reconstruct the execution backwards from the end.
:::
::::

# Reading for the Seminar
%%%
tag := "ch05-s8"
number := false
%%%

*Definitions · 10 minutes.* Draw a sequence tree with intermediate state $`\sigma_1` beside two finite paths of lengths $`i,j`, and review Table 5.C.

*Joint proof · 30 minutes.* Prove Lemma 5.6 (Lifting) for a path with two edges and then in general. Have a participant assemble Lemma 5.7 and label the skip-discarding edge.

*Proof review · 20 minutes.* Walk through case 3 of Lemma 5.10 (lifting) and Exercise 5.5 to see why $`\sigma'` must stay quantified. Check the zero-length case of Lemma 5.11 and state Corollary 5.13.

*Facilitator’s hint.* Cover the suffix in one configuration, do the left step, and restore the suffix. Compare the last residual to the desired start of the second path.

# Solutions and Further Reading
%%%
tag := "ch05-s9"
number := false
%%%

*5.1.* Two assignment edges plus one skip disposal: three edges. The tree has two assignment rules and one sequence rule: three applications. For `skip; skip` one edge suffices, yet the tree still has three rule applications.

*5.2.* $`B(b,\sigma)=\mathsf{true}` (from the step), $`\sigma\vdash a\Downarrow\sigma_2` and $`\sigma_2\vdash W\Downarrow\sigma'` (both, and $`\sigma_2`, from inversion of the residual sequence).

*5.3.* Take $`a=\mathsf{skip}`, $`\sigma=\sigma'`: the zero-edge path leaves $`\mathsf{skip};k` unchanged, which is not $`k`. Correct: $`\langle\mathsf{skip};k,\sigma'\rangle` in $`n` edges, or $`\langle k,\sigma'\rangle` in $`n+1` edges.

*5.4.* Existence by structural induction: for $`c_1;c_2` with $`c_1=\mathsf{skip}` take $`E=\square`, $`r=c`; otherwise decompose $`c_1=E_1[r]` and take $`E=E_1;c_2`. Uniqueness: a redex is never of the form $`E[r']` with $`E\neq\square`, because $`\mathsf{skip}` has no decomposition. The decomposition explains why each non-skip configuration has exactly one step.

*5.5.* In case 3 the induction hypothesis is needed at $`\sigma_2`, the state after $`c_1'`; with $`\sigma'` fixed it is available only at $`\sigma'`, which is the final state of $`c_1';k`, not of $`c_1'`.

*Further problem.* Old→new: replace every executed assignment edge, including lifted ones, by two edges through `pending`; lift both through the same context. Nothing else can run in between, since no rule lets the suffix move first. New→old: each reachable active `pending` arose from the preceding evaluation step and must write next; merge each pair. Endpoints agree in both directions. If the old path has length $`i` and executes $`j` assignments, the new has length $`i+j`; assignments in untaken branches contribute zero.

*Further reading · Counting steps.* The forward construction defines a cost on trees: 0 for skip, 1 for assignment, 1 + branch for a conditional, sum + 1 for a sequence, 1 for an exiting loop, and 1 + body + 1 + rest for an iterating loop. This is well founded because it recurses on finite subderivations.

*Further reading · Richer observations.* If assignments printed values, `skip` and `x := x` would agree on states but not on output; a strengthened theorem would need a big-step judgment carrying outputs.

*Further reading · Literature.* Evaluation contexts as a general method go back to Felleisen and Hieb’s work on syntactic theories of control and state; the CEK machine to Felleisen and Friedman. Nipkow and Klein, [_Concrete Semantics_](https://concrete-semantics.org/concrete-semantics.pdf), §7.3.1, prove the same endpoint equivalence.

# Sources and Formalization
%%%
tag := "ch05-notes"
number := false
%%%

Leroy proves the two implications for these IMP rules, with Lemma 5.10 as the key step of the reverse implication. Nipkow and Klein prove the same endpoint equivalence for their transition rules. [Source and proof references](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3.1](https://concrete-semantics.org/concrete-semantics.pdf)

* *Lemma 5.3.* Formulated in this book (with Definition 5.2). Checked in Lean ([`ectx`](lean/Paths.html#ectx), [`ectx.plug`](lean/Paths.html#ectx.plug), [`stepInContext`](lean/Paths.html#stepInContext) · [IMP card references](imp-card/index.html#imp-sources)).
* *Lemma 5.6.* Formulated in this book. Checked in Lean ([`liftLength`](lean/Paths.html#liftLength) · [IMP card references](imp-card/index.html#imp-sources)).
* *Lemma 5.7.* Formulated in this book. Checked in Lean ([`sequencePath`](lean/Paths.html#sequencePath) · [IMP card references](imp-card/index.html#imp-sources)).
* *Theorem 5.8.* Source: Leroy’s IMP; corresponds to CS Corollary 7.16. Checked in Lean ([`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence) · [IMP card references](imp-card/index.html#imp-sources)).
* *Lemma 5.10.* Source: Leroy’s IMP. Checked in Lean ([`executionBeforeStep`](lean/Paths.html#executionBeforeStep) · [IMP card references](imp-card/index.html#imp-sources)).
* *Lemma 5.11.* Formulated in this book. Checked in Lean ([`executionBeforePath`](lean/Paths.html#executionBeforePath) · [IMP card references](imp-card/index.html#imp-sources)).
* *Corollary 5.13.* Formulated in this book. Checked in Lean ([`terminalUnique`](lean/Paths.html#terminalUnique) · [IMP card references](imp-card/index.html#imp-sources)).
