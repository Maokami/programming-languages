import PLBook.Disclosure
import PLBook.IMP.Correspondence
import PLBook.IMP.Hoare
import PLBook.IMP.Fold

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "What Part 1 Establishes, and Where Compilers and Analyses Fit" =>
%%%
tag := "ch13"
file := "chapter-13"
%%%

:::chapterGuide
*In this chapter.* This chapter closes Part 1. It gathers the operational (big-step, small-step), denotational and axiomatic theorems of [Chapters 2–12](chapter-02/index.html) on one map and then summarizes [Appendix A](appendix-a1/index.html), which covers the IMP compiler and static analyses.

*Limit of the previous chapters.* Each chapter proved its own theorem. None of them set the theorems side by side to ask what each one compares and which premises it needs.

*Next.* [Chapter 14](chapter-14/index.html) leaves IMP for the lambda calculus. There functions are values, and substitution takes over the role of state update.
:::

*Lean 4* · [Paths.lean](lean/Paths.html), [Correspondence.lean](lean/Correspondence.html), [Hoare.lean](lean/Hoare.html), [Fold.lean](lean/Fold.html) (6 declarations; Appendix A results are externally checked in Leroy’s course)

Let $`x,y` be distinct names, let $`c=(y:=x+1;\ x:=0)`, and let $`\sigma` be a state with $`\sigma(x)=4`. The run of $`c` ends in a state $`\sigma'` with $`\sigma'(y)=5` and $`\sigma'(x)=0`. Suppose that afterwards we read only $`y`. An optimizer may then replace $`x:=0` by $`\mathsf{skip}`. The new program ends with $`y=5` as before, but $`x` keeps the value $`4`. Do the two programs agree? They agree at $`y` and differ at $`x`.

Part 1 contains many theorems of the form “these two things agree.” A one-line quotation hides two facts: what must be checked before the theorem applies, and which part of the result it compares. This chapter restores both for every main theorem of Part 1. It then runs the program $`c` above through all of them.

# The map of Part 1
%%%
tag := "ch13-s1"
%%%

Part 1 gives IMP commands meaning in three ways. Operational semantics describes execution, either as a whole run (big-step semantics) or step by step (small-step semantics). Denotational semantics assigns each command a mathematical function, a state transformer. Axiomatic semantics derives assertions about programs without mentioning runs. Table 13.A contrasts the four presentations.

*Table 13.A (Four presentations of the meaning of a command).*

:::table +header
*
  * Aspect
  * Big-step ([Ch. 2–3](chapter-02/index.html))
  * Small-step ([Ch. 4](chapter-04/index.html))
  * Denotational ([Ch. 7–8](chapter-07/index.html))
  * Axiomatic ([Ch. 10–12](chapter-10/index.html))
*
  * Basic judgment
  * $`\sigma\vdash c\Downarrow\sigma'`
  * $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`
  * $`f_c:\Sigma\to\Sigma_\bot`
  * $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`
*
  * Evidence for a run
  * a finite derivation tree
  * a finite path of transitions
  * the value $`f_c(\sigma)`
  * none; a derivation covers all runs
*
  * Nontermination
  * no derivation exists
  * an infinite path
  * $`f_c(\sigma)=\bot`
  * partial correctness ignores it; total correctness rules it out
*
  * Loops
  * the two while rules
  * guard test directly to $`\mathsf{skip}` or $`c;W`
  * least fixed point of the unfolding operator ([Ch. 8](chapter-08/index.html))
  * invariant ([Ch. 11](chapter-11/index.html)), variant ([Ch. 12](chapter-12/index.html))
*
  * Typical proof
  * induction on derivations
  * induction on path length
  * structural induction plus fixed-point reasoning
  * induction on Hoare derivations
:::

The theorems of Part 1 are the arrows linking these columns: big-step execution is deterministic ([Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2)); big-step and small-step paths agree on terminating runs (Theorem 13.2, from [Chapter 5](chapter-05/index.html)); big-step execution and denotational state transformers agree in both directions (Theorem 13.3 and Corollary 13.4, from [Chapter 9](chapter-09/index.html)); and Hoare logic is sound with respect to big-step execution (Theorem 13.5, from [Chapter 11](chapter-11/index.html)).

Big-step execution sits at the center. [Chapter 3](chapter-03/index.html) shows that it is deterministic: a terminating execution has exactly one final state. [Chapter 5](chapter-05/index.html) links it to small-step paths, [Chapter 9](chapter-09/index.html) to state transformers, and [Chapter 11](chapter-11/index.html) to Hoare derivations. [Chapter 6](chapter-06/index.html) compares commands by their big-step behavior, and the compiler and analysis theorems of [Appendix A](appendix-a1/index.html) start from big-step executions too.

# Reading a correctness theorem
%%%
tag := "ch13-s2"
%%%

*Definition 13.1 (Premises, observation, omission).* Consider a theorem of the form “for all $`\vec v`, if $`H(\vec v)` then $`R(\vec v)`” about runs of programs.

1. Its *premises* are the conjuncts of $`H`. They must be checked before the theorem applies.
2. Its *observation* is the part of the run that $`R` constrains, such as the final state, the final values of some names, or a final machine configuration. This extends the sense of [Chapter 6, §6.1](chapter-06/index.html#ch06-s1), where program equivalence observes the whole final state.
3. Its *omission* is everything about the run that $`R` does not constrain.

For a biconditional, each side serves as the premise for the other.

We restate the semantic theorems of Part 1 in this form. Their proofs remain in their own chapters.

*Theorem 13.2 (Equivalence of terminating executions; [Chapter 5, Theorem 5.8](chapter-05/index.html#ch05-s3)).* For every command $`c` and states $`\sigma,\sigma'`,

$$`\sigma\vdash c\Downarrow\sigma'\iff\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

:::disclosure
Lean 4 formalization · terminatingEquivalence

```signature
theorem PLBook.IMP.terminatingEquivalence
    {s : PLBook.IMP.store} {c : PLBook.IMP.com} {t : PLBook.IMP.store} :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t)
```

Pairs induction on `cexec` derivations (`pathFromExecution`) with induction on counted path length (`finiteIffLength` and `executionBeforePath`). [View full proof in Paths.lean](lean/Paths.html#terminatingEquivalence)
:::

*Theorem 13.3 (Correspondence; [Chapter 9, Theorem 9.6](chapter-09/index.html#ch09-s3)).* For every command $`c` and states $`\sigma,\sigma'\in\Sigma`,

$$`\sigma\vdash c\Downarrow\sigma'\iff f_c(\sigma)=\sigma'.`

*Corollary 13.4 (Bottom means no terminating execution; [Chapter 9, Corollary 9.7](chapter-09/index.html#ch09-s6)).* $`f_c(\sigma)=\bot` if and only if no state $`\sigma'` satisfies $`\sigma\vdash c\Downarrow\sigma'`.

:::disclosure
Lean 4 formalization · executionIffDenotation, graphAndDivergence, threeSemanticsAgreement

```signature
theorem PLBook.IMP.executionIffDenotation
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.denote c s = some t
```

```signature
theorem PLBook.IMP.graphAndDivergence (c : PLBook.IMP.com) :
    (fun p : PLBook.IMP.store × PLBook.IMP.store ↦ PLBook.IMP.denote c p.1 = some p.2) =
        (fun p ↦ PLBook.IMP.cexec p.1 c p.2) ∧
    ∀ s, PLBook.IMP.denote c s = none ↔ ¬ ∃ t, PLBook.IMP.cexec s c t
```

```signature
theorem PLBook.IMP.threeSemanticsAgreement
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    (PLBook.IMP.denote c s = some t ↔ PLBook.IMP.cexec s c t) ∧
    (PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t))
```

`executionIffDenotation` joins big-step derivations and denotational meanings; `graphAndDivergence` records the bottom characterization; `threeSemanticsAgreement` puts denotational, big-step, and small-step semantics in one statement. [View full proofs in Correspondence.lean](lean/Correspondence.html#threeSemanticsAgreement)
:::

*Theorem 13.5 (Soundness of Hoare logic; [Chapter 11, Theorem 11.6](chapter-11/index.html#ch11-s4)).* For all assertions $`P,Q` and every command $`c`, if $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}` then $`\models\{P\}\,c\,\{Q\}`. That is, for all states $`\sigma,\sigma'`, if $`\sigma` satisfies $`P` and $`\sigma\vdash c\Downarrow\sigma'`, then $`\sigma'` satisfies $`Q`.

:::disclosure
Lean 4 formalization · hoareSound

```signature
theorem PLBook.IMP.hoareSound
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (derivation : PLBook.IMP.Hoare P c Q) :
    PLBook.IMP.Valid P c Q
```

Inducts on the `Hoare` derivation, using an inner induction on `cexec` derivations (`loopValid`) in the while-loop case. [View full proof in Hoare.lean](lean/Hoare.html#hoareSound)
:::

*Premises in detail.* In Theorem 13.3 the final $`\sigma'` ranges over states and never equals $`\bot`. The meaning $`f_W` of a loop is the *least fixed point* of its unfolding operator ([Chapter 8](chapter-08/index.html#ch08-s5)). If any fixed point were allowed, the direction from meanings to derivations would fail in general. For $`W=\mathsf{while\ true\ do\ skip}` the unfolding operator sends each state transformer $`g` to $`g` itself, so every state transformer is a fixed point. Choosing the identity would make $`W` “terminate” in every state. Some loops, such as $`\mathsf{while\ false\ do\ skip}`, have only one fixed point, so the problem appears only for some loops. Least fixed points remove it for every loop at once ([Chapter 9, §9.6](chapter-09/index.html#ch09-s6)).

Theorem 13.5 begins with a different kind of evidence, namely a derivation in the Hoare proof system rather than a run. A single run can refute a triple by violating its postcondition. A successful run, however, never supplies a derivation of a triple about all initial states.

*Table 13.B (Semantic theorems of Part 1).*

:::table +header
*
  * Theorem
  * Premises
  * Observation
  * Omission
*
  * Theorem 13.2
  * either form of terminating execution
  * the final state, at the root of a derivation and beside $`\mathsf{skip}` at the end of a path
  * path length, derivation height, intermediate configurations; an infinite path when no derivation exists
*
  * Theorem 13.3
  * a derivation, or $`f_c(\sigma)=\sigma'` with $`\sigma'` a state; loops use the least fixed point
  * the outcome $`f_c(\sigma)` when it is a state
  * intermediate states, numbers of steps; by Corollary 13.4, $`f_c(\sigma)=\bot` says only that no terminating execution exists
*
  * Theorem 13.5
  * a Hoare derivation of $`\{P\}\,c\,\{Q\}`
  * every terminating run from a $`P`-state ends in a $`Q`-state
  * termination; derivability from validity
:::

# One program through the semantic theorems
%%%
tag := "ch13-s3"
%%%

*Example 13.6 (The running program).* Let $`c=(y:=x+1;\ x:=0)` and $`\sigma(x)=4` as in the motivation. Put $`\sigma_1=\sigma[y\mapsto5]` and $`\sigma'=\sigma_1[x\mapsto0]`.

*Proof strategy.* No induction is needed. Each theorem is used in three moves: instantiate its quantifiers, check its premises, and read off its conclusion. The runs are computed with the rules on IMP card [A.5](imp-card/index.html#imp-a5)–[A.6](imp-card/index.html#imp-a6).

1. *Big-step.* The assignment rule gives $`\sigma\vdash y:=x+1\Downarrow\sigma_1` and $`\sigma_1\vdash x:=0\Downarrow\sigma'`. The sequence rule joins them into a derivation $`D:\sigma\vdash c\Downarrow\sigma'` of height one.
2. *Theorem 13.2.* $`D` supplies the left side. The small-step rules give

$$`\langle c,\sigma\rangle\to\langle\mathsf{skip};x:=0,\ \sigma_1\rangle\to\langle x:=0,\ \sigma_1\rangle\to\langle\mathsf{skip},\sigma'\rangle.`

The path has three edges while $`D` has height one. The theorem compares only the final state $`\sigma'`.
3. *Theorem 13.3.* The definition of the meaning of a sequence ([Chapter 7, Definitions 7.5–7.6](chapter-07/index.html#ch07-s2)) gives $`f_c(\sigma)=f_{x:=0}^\dagger(f_{y:=x+1}(\sigma))=f_{x:=0}^\dagger(\sigma_1)=f_{x:=0}(\sigma_1)=\sigma'`. The function returns, at $`\sigma`, the very state the run reaches.
4. *Theorem 13.5.* We derive $`\{x=4\}\ c\ \{y=5\}`. Use $`y=5` as the intermediate assertion. For $`x:=0`, the assignment rule needs the precondition $`(y=5)[0/x]`, which is $`y=5`, so $`\vdash_{\mathrm H}\{y=5\}\ x:=0\ \{y=5\}`. For $`y:=x+1`, the assignment rule gives $`\{x+1=5\}\ y:=x+1\ \{y=5\}`. Since $`x=4` implies $`x+1=5`, the consequence rule strengthens the precondition to $`x=4`. The sequence rule joins the two triples. By Theorem 13.5 the triple covers every terminating run from a state with $`x=4`, whatever the initial value of $`y`. It says nothing about the final value of $`x`.

Thus four results apply to one run. Theorems 13.2 and 13.3 observe the same object, the final state $`\sigma'`, but compare it with different representations: the end of a path and the value of a function. Theorem 13.5 observes a property of the final state and quantifies over all initial states satisfying $`x=4`.

# What the semantic theorems do not say
%%%
tag := "ch13-s4"
%%%

*Example 13.7 (A nonterminating loop).* Let $`W=\mathsf{while\ true\ do\ skip}`. It has no terminating execution ([Chapter 2, §2.4](chapter-02/index.html#ch02-s4)). Since Theorems 13.2 and 13.3 are biconditionals, they still say something about $`W`: no path from $`\langle W,\sigma\rangle` reaches $`\mathsf{skip}`, and $`f_W(\sigma)=\bot` by Corollary 13.4. Neither theorem by itself builds the infinite path of [Chapter 4, Example 4.16](chapter-04/index.html#ch04-s3). The Further problem builds it from Theorem 13.2 and the progress lemma. Hoare logic derives $`\{\mathsf{true}\}\ W\ \{\mathsf{false}\}`: the while rule with invariant $`\mathsf{true}` gives $`\{\mathsf{true}\}\ W\ \{\mathsf{true}\wedge F_{\mathsf{true}}\}`, and the postcondition is equivalent to $`\mathsf{false}`. The triple is valid only because no run terminates. Partial correctness is silent about termination.

*Table 13.C (Contrasting pairs in the axiomatic part).*

:::table +header
*
  * Aspect
  * Partial correctness $`\models\{P\}c\{Q\}`
  * Total correctness $`\models_{\mathrm{tot}}\{P\}c\{Q\}`
*
  * Promise
  * every terminating run from $`P` ends in $`Q`
  * from every $`P`-state some run terminates in $`Q`
*
  * $`\{\mathsf{true}\}\ W\ \{\mathsf{false}\}`
  * valid
  * not valid
*
  * Loop rule
  * invariant ([Ch. 11](chapter-11/index.html#ch11-s3))
  * invariant and variant ([Ch. 12](chapter-12/index.html#ch12-s3))
:::

:::table +header
*
  * Aspect
  * Soundness
  * (Relative) completeness
*
  * Direction
  * derivable $`\Rightarrow` valid
  * valid $`\Rightarrow` derivable
*
  * In this book
  * proved (Theorem 13.5; [Theorem 12.7](chapter-12/index.html#ch12-s5))
  * discussed in [Chapter 12, §12.7](chapter-12/index.html#ch12-s7); needs expressive assertions and an oracle for valid implications
*
  * Failure would mean
  * the logic proves false triples
  * some true triples have no proof
:::

# Appendix A in one section: compilers and analyses
%%%
tag := "ch13-s5"
%%%

[Appendix A](appendix-a1/index.html) preserves seven chapters (A.1–A.7) on compiling IMP to a stack machine and on static analyses, with every theorem proved there. Here each chapter gets one paragraph and one key theorem; deeper machine-checked compiler passes and optimizations continue in the companion textbook `lean4-compiler-verification`. In this section the language cards are written _card A.n_ (IMP) and _card B.n_ (machine), to keep them apart from the appendix chapters A.1–A.7.

Return to `y := x + 1; x := 0`. If we observe only the final value of $`y`, which assignment can we erase for every input? Would your answer change if we also observed $`x`? Make a prediction, then compare the observations in Table 13.D and check your answer in Example 13.17.

*Folds (prerequisite for A.1; [Chapter 32](chapter-32/index.html)).* A function on expression trees can be specified by choosing one operation for each constructor. Evaluation in a fixed state, node counting and the expression compiler are all of this form. [Chapter 32](chapter-32/index.html#ch32-s2) (placed in Part 3 ahead of function domains) proves that such a choice always determines exactly one function; Appendix A.1 uses this uniqueness directly.

*Theorem 13.8 (Existence and uniqueness of folds; [Chapter 32, Theorem 32.4](chapter-32/index.html#ch32-s2)).* For every set $`A` and operations $`L:\mathbb Z\to A`, $`V_A:V\to A`, $`P,M:A\times A\to A`, there is exactly one $`h:E\to A` with $`h(n)=L(n)`, $`h(x)=V_A(x)`, $`h(e_1+e_2)=P(h(e_1),h(e_2))` and $`h(e_1-e_2)=M(h(e_1),h(e_2))`.

:::disclosure
Lean 4 formalization · uniqueFold

```signature
theorem PLBook.IMP.uniqueFold
    {A : Type u} (ops : PLBook.IMP.Operations A) :
    ∃ h, PLBook.IMP.constructorEquations ops h ∧
      ∀ g, PLBook.IMP.constructorEquations ops g → g = h
```

Constructs `fold ops` by structural recursion and proves uniqueness by structural induction on `aexp` with `funext`. [View full proof in Fold.lean](lean/Fold.html#uniqueFold)
:::

*[Appendix A.1](appendix-a1/index.html) · Compiling expressions.* $`\mathrm{cexp}` emits $`\mathsf{push}`, $`\mathsf{load}`, $`\mathsf{plus}` and $`\mathsf{opp}`. The correctness statement must hold for every initial stack, because the code for $`e_2` in $`e_1+e_2` runs on a stack that already holds the value of $`e_1`.

*Theorem 13.9 (Expression compiler; [Appendix A.1, Corollary A.1.4](appendix-a1/index.html#app-a1-s3)).* If $`\mathrm{at}(C,\mathit{pc},\mathrm{cexp}(e))`, then $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{cexp}(e)|,\ \mathrm{eval}(e,\sigma)::S,\ \sigma\rangle` for every stack $`S`.

*[Appendix A.2](appendix-a2/index.html) · Compiling guards.* A guard compiles to a jump, not a value. $`\mathrm{cbexp}(b,d_1,d_0)` ends $`d_1` or $`d_0` instructions past its end, according to the value of $`b`.

*Theorem 13.10 (Contract of compiled guards; [Appendix A.2, Theorem A.2.2](appendix-a2/index.html#app-a2-s2)).* With $`K=\mathrm{cbexp}(b,d_1,d_0)` and $`\mathrm{at}(C,\mathit{pc},K)`: $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0),\ S,\ \sigma\rangle`.

*[Appendix A.3](appendix-a3/index.html) · Compiling commands.* Loops end in a backward branch. The contract follows the big-step derivation by induction on derivations.

*Theorem 13.11 (Compiled commands meet the contract; [Appendix A.3, Theorem A.3.2](appendix-a3/index.html#app-a3-s2)).* If $`\sigma\vdash c\Downarrow\sigma'`, then for all $`C,\mathit{pc},S` with $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))`: $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{ccom}(c)|,S,\sigma'\rangle`.

*Corollary 13.12 (Whole programs; [Appendix A.3, Corollary A.3.3](appendix-a3/index.html#app-a3-s4)).* Assume $`\sigma\vdash c\Downarrow\sigma'`. With $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`, $`\mathit{pc}=0` and $`S=[\,]`, the compiled program terminates with final state $`\sigma'` ([card B.9](machine-card/index.html#machine-b9)).

*[Appendix A.4](appendix-a4/index.html) · Abstract interpretation.* An abstract state records known integer values of finitely many names. Its concretization $`\gamma(A)` is the set of states it describes. The abstract transfer $`f^\sharp_c` joins branches name by name.

*Theorem 13.13 (Analysis soundness; [Appendix A.4, Theorem A.4.8](appendix-a4/index.html#app-a4-s3)).* If $`\sigma\in\gamma(A)` and $`\sigma\vdash c\Downarrow\sigma'`, then $`\sigma'\in\gamma(f^\sharp_c(A))`.

*[Appendix A.5](appendix-a5/index.html) · Constant propagation.* Using the facts of A.4, $`\mathrm{cp}(A,c)` replaces reads of known names by literals and simplifies constant parts.

*Theorem 13.14 (Constant propagation; [Appendix A.5, Theorem A.5.4](appendix-a5/index.html#app-a5-s3)).* If $`\sigma\in\gamma(A)` and $`\sigma\vdash c\Downarrow\sigma'`, then $`\sigma\vdash\mathrm{cp}(A,c)\Downarrow\sigma'`.

*[Appendix A.6](appendix-a6/index.html) · Liveness.* $`\mathrm{live}(c,L)` is the set of names needed before $`c` when the names in $`L` are read after $`c`. It is computed backwards, and at loops by bounded iteration.

*Theorem 13.15 (Loop-head inclusions; [Appendix A.6, Theorem A.6.6](appendix-a6/index.html#app-a6-s3)).* For $`W=\mathsf{while}\ b\ \mathsf{do}\ c` and $`H=\mathrm{live}(W,L)`: $`\mathrm{FV}(b)\subseteq H`, $`L\subseteq H` and $`\mathrm{live}(c,H)\subseteq H`.

*[Appendix A.7](appendix-a7/index.html) · Dead-assignment elimination.* $`\mathrm{elim}(c,L)` replaces each assignment to a name outside the current live set by $`\mathsf{skip}`. Its proof uses only the inclusions of Theorem 13.15.

*Theorem 13.16 (Dead-assignment elimination; [Appendix A.7, Theorem A.7.2](appendix-a7/index.html#app-a7-s2)).* If $`\sigma\vdash c\Downarrow\sigma'` and $`\sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}`, then some $`\sigma'''` satisfies $`\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''` and $`\sigma'|_L=\sigma'''|_L`.

*Table 13.D (Appendix theorems in the reading of Definition 13.1).*

:::table +header
*
  * Theorem
  * Premises
  * Observation
  * Omission
*
  * Theorem 13.11
  * $`\sigma\vdash c\Downarrow\sigma'`; $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))`
  * end position, same stack, final state
  * configurations inside the block; nonterminating or failing sources; a source run from a machine run
*
  * Theorem 13.14
  * $`\sigma\in\gamma(A)`; $`\sigma\vdash c\Downarrow\sigma'`
  * the whole final state
  * states outside $`\gamma(A)`; nonterminating or failing sources; the converse
*
  * Theorem 13.16
  * $`\sigma\vdash c\Downarrow\sigma'`; agreement on $`\mathrm{live}(c,L)`
  * final values of the names in $`L`
  * names outside $`L`; nonterminating or failing sources; the converse
:::

*Example 13.17 (The running program through the appendix).* Take $`c`, $`\sigma`, $`\sigma_1`, $`\sigma'` of Example 13.6.

*Theorem 13.11.* By [card B.6](machine-card/index.html#machine-b6) and [card B.8](machine-card/index.html#machine-b8), $`\mathrm{ccom}(c)=[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus},\mathsf{setvar}(y),\mathsf{push}(0),\mathsf{setvar}(x)]`. With $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`, the rules of [card B.4](machine-card/index.html#machine-b4) give

$$`\langle0,[\,],\sigma\rangle\to\langle1,[4],\sigma\rangle\to\langle2,[1,4],\sigma\rangle\to\langle3,[5],\sigma\rangle\to\langle4,[\,],\sigma_1\rangle\to\langle5,[0],\sigma_1\rangle\to\langle6,[\,],\sigma'\rangle,`

and $`C(6)=\mathsf{halt}`. The theorem predicts only the last configuration. The intermediate stacks are not observed.

*Theorem 13.14.* With $`A=\{x\mapsto4\}` we have $`\sigma\in\gamma(A)` and $`\mathrm{cp}(A,c)=(y:=5;\ x:=0)`. The theorem gives $`\sigma\vdash(y:=5;\ x:=0)\Downarrow\sigma'`. This is the whole final state, as in [Chapter 6](chapter-06/index.html).

For $`L=\{y\}` we can erase `x := 0`. The first assignment has already read the old value of $`x` and stored $`5` in $`y`. Observing $`x` as well would expose the difference between $`4` and $`0`.

:::disclosure
Second reading · Checking the live sets and both runs

*Theorem 13.16 with $`L=\{y\}`, in seven steps.*

1. Live sets from the end: $`x\notin\{y\}`, so $`\mathrm{live}(x:=0,\{y\})=\{y\}`. Since $`y\in\{y\}`, $`\mathrm{live}(y:=x+1,\{y\})=(\{y\}\smallsetminus\{y\})\cup\mathrm{FV}(x+1)=\{x\}`. Hence $`\mathrm{live}(c,\{y\})=\{x\}`.
2. $`\mathrm{elim}(c,\{y\})=\mathrm{elim}(y:=x+1,\{y\});\ \mathrm{elim}(x:=0,\{y\})=(y:=x+1;\ \mathsf{skip})`. The assignment $`x:=0` is dead.
3. First premise: $`D` derives $`\sigma\vdash c\Downarrow\sigma'`.
4. Second premise: take $`\sigma''(x)=4`, $`\sigma''(y)=100`. Then $`\sigma|_{\{x\}}=\sigma''|_{\{x\}}`. Nothing is required at $`y`.
5. Conclusion: the rules give $`\sigma'''=\sigma''[y\mapsto5]`, and $`\sigma'(y)=5=\sigma'''(y)`.
6. Omission: $`\sigma'(x)=0` but $`\sigma'''(x)=4`. Even with $`\sigma''=\sigma` we get $`\sigma'''=\sigma_1\neq\sigma'`. The theorem cannot conclude $`\sigma'''=\sigma'`.
7. The row: the premises are the run and $`\sigma(x)=\sigma''(x)`. The observation is the final value of $`y`. The omission is the final value of $`x`.
:::

This answers the question of the motivation. The two programs “agree” in exactly the sense of the observation of Theorem 13.16.

*Shared limits.* All three appendix theorems start from $`\sigma\vdash c\Downarrow\sigma'`. For $`W` of Example 13.7 they say nothing. The code $`\mathrm{ccom}(W)=[\mathsf{branch}(-1)]` does run forever ([Appendix A.3, §A.3.4](appendix-a3/index.html#app-a3-s4)), but that is a computation for one program, not a consequence of Theorem 13.11. None of the theorems turns a target run into a source run. The converse directions are listed under Further reading.

*Example 13.18 (Adding a failing operation).* IMP has no failing runs ([Chapter 4, Lemma 4.12](chapter-04/index.html#ch04-progress)). The theorems above are stated and proved for IMP only. Suppose we extend the language with an operation that can fail, such as division by zero. Each theorem must then be proved again for the extended language. Even a re-proved theorem of the same shape assumes a terminating source run, so it guarantees nothing about failing runs. Indeed, deleting a dead assignment $`z:=x/0` turns a failing run into a terminating one ([Appendix A.7, Solution A.7.4](appendix-a7/index.html#app-a7-s6)). The compiled code of a failing program may go wrong or end in any state ([Appendix A.3, §A.3.4](appendix-a3/index.html#app-a3-s4)).

*How to read Appendix A.* There are three tracks. All of them assume [Chapters 2–5](chapter-02/index.html).

:::table +header
*
  * Track
  * Appendix chapters
  * Additional prerequisites
*
  * Compiler
  * [A.1](appendix-a1/index.html) → [A.2](appendix-a2/index.html) → [A.3](appendix-a3/index.html)
  * folds ([Chapter 32](chapter-32/index.html), Theorem 13.8); paths of [Chapter 4](chapter-04/index.html)
*
  * Constants
  * [A.4](appendix-a4/index.html) → [A.5](appendix-a5/index.html)
  * [Chapter 6](chapter-06/index.html) (observation); the order of [Chapter 7](chapter-07/index.html) for contrast
*
  * Liveness
  * [A.6](appendix-a6/index.html) → [A.7](appendix-a7/index.html)
  * [Chapter 6](chapter-06/index.html) (observation)
:::

To start [Appendix A.1](appendix-a1/index.html), take the fold equations and uniqueness from Theorem 13.8. For the proof, follow the four constructor operations to Theorem 32.4 in [Chapter 32, §32.3](chapter-32/index.html#ch32-s2), then return to the expression compiler.

# Bridge to Part 2: from commands to functions
%%%
tag := "ch13-s6"
%%%

IMP has one global state and no way to name a computation and use it again. Part 2 starts from the lambda calculus, where functions are values and a call replaces a parameter by an argument ([Chapter 14](chapter-14/index.html)). Table 13.E shows which ideas carry over into the current Parts 2 and 3.

*Table 13.E (Part 1 ideas in Parts 2–3).*

:::table +header
*
  * Part 1
  * Parts 2–3
*
  * state update $`\sigma[x\mapsto n]`
  * capture-avoiding substitution ([Ch. 14](chapter-14/index.html))
*
  * small-step rules, sequence context $`\square;c_2`
  * evaluation strategies ([Ch. 15](chapter-15/index.html)) and CEK machine ([Ch. 16](chapter-16/index.html))
*
  * progress: IMP never gets stuck
  * stuck terms exist; type safety = progress + preservation ([Ch. 17–19](chapter-17/index.html))
*
  * least fixed point of a loop
  * function domains, Scott induction and PCF ([Ch. 33–34](chapter-33/index.html))
*
  * observation, program equivalence
  * representation independence ([Ch. 31](chapter-31/index.html)), contextual equivalence via adequacy ([Ch. 37](chapter-37/index.html))
*
  * Theorem 13.3: denotation agrees with execution
  * computational adequacy for PCF ([Ch. 35–36](chapter-35/index.html))
:::

The two questions of this chapter, namely what must be checked and what is compared, return in [Chapter 29](chapter-29/index.html), where we ask what type safety does and does not say.

# Exercises
%%%
tag := "ch13-s7"
number := false
%%%

*13.1.* Let $`d=(z:=x;\ \mathsf{if}\ x\le0\ \mathsf{then}\ y:=1\ \mathsf{else}\ y:=2)`, with $`\sigma(x)=3` and $`0` at every other name. Give (a) the path of Theorem 13.2 and its length; (b) $`f_d(\sigma)`; (c) $`\mathrm{ccom}(d)` and, for $`C=\mathrm{ccom}(d)\mathbin{+\!\!+}[\mathsf{halt}]`, $`\mathit{pc}=0` and $`S=[\,]`, after checking $`\mathrm{at}(C,0,\mathrm{ccom}(d))`, the final configuration given by Theorem 13.11; (d) for $`L=\{y\}`, $`\mathrm{live}(d,L)`, $`\mathrm{elim}(d,L)` and the name at which the final states of $`d` and $`\mathrm{elim}(d,L)` from $`\sigma` differ.

*13.2.* Drop one premise and show that the conclusion fails, with $`c,\sigma` of Example 13.6. (a) Theorem 13.16 with $`L=\{y\}` and $`\sigma''(x)=0`. (b) Theorem 13.11 with $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]` started at $`\langle1,[\,],\sigma\rangle`. (c) Theorem 13.11 for $`W` without a run, for any $`\sigma'`.

*13.3.* Redo Example 13.17 with $`L=\{x\}`. Which assignment is kept, and which initial agreement is required?

*13.4.* For $`W=\mathsf{while\ true\ do\ skip}`, go row by row through Tables 13.B and 13.D and say what each theorem gives.

*13.5.* Derive $`\{x=4\}\ c\ \{y=5\wedge x=0\}` for $`c` of Example 13.6 by computing substituted assertions from the end.

*Further problem.* Suppose that no $`\sigma'` satisfies $`\sigma\vdash c\Downarrow\sigma'`. Use Theorem 13.2 and the progress lemma ([Chapter 4, Lemma 4.12](chapter-04/index.html#ch04-progress)) to construct an infinite path from $`\langle c,\sigma\rangle`. Which direction of Theorem 13.2 do you use?

::::proofExercise
Fill the row of Theorem 13.16 for $`c=(y:=x+1;\ x:=0)` and the observed set $`\{y\}`: compute the live sets and $`\mathrm{elim}(c,\{y\})`, check both premises, run the transformed command, and name what the conclusion compares and what it leaves out. Seven steps (§13.5, Example 13.17).

:::disclosure
Proof outline

No induction. Each theorem is applied in three moves: instantiate its quantifiers, check its premises, read off its conclusion. The runs of the example are computed with the rules of cards A.5, A.6 and B.4.
:::
::::

# Reading for the Seminar
%%%
tag := "ch13-s8"
number := false
%%%

*Definitions · 10 minutes.* Review Table 13.A and Definition 13.1. Write Theorems 13.2, 13.3, 13.5, 13.11 and 13.16 in a column, underline each premise, and circle the observation in each conclusion.

*Joint proof · 30 minutes.* The presenter runs Example 13.6 through Theorems 13.2, 13.3 and 13.5 and then fills the row of Theorem 13.16 in Example 13.17 in seven steps. Three participants compute the runs for Theorems 13.11 and 13.14 and fill those rows in Table 13.D.

*Proof review · 20 minutes.* Do Exercise 13.2 to see each dropped premise break its conclusion. Then run Exercise 13.4 on $`\mathsf{while\ true\ do\ skip}` row by row through Tables 13.B and 13.D.

*Facilitator’s hint.* Ask two questions of every theorem: what must be checked before it applies, and which part of the final configuration or state it compares.

# Solutions and Further Reading
%%%
tag := "ch13-s9"
number := false
%%%

*13.1.* Write $`I` for the conditional, $`\sigma_1=\sigma[z\mapsto3]` and $`\sigma_3=\sigma_1[y\mapsto2]`. (a) $`\langle d,\sigma\rangle\to\langle\mathsf{skip};I,\sigma_1\rangle\to\langle I,\sigma_1\rangle\to\langle y:=2,\sigma_1\rangle\to\langle\mathsf{skip},\sigma_3\rangle`, four edges. (b) $`f_d(\sigma)=f_I^\dagger(\sigma_1)=f_{y:=2}(\sigma_1)=\sigma_3`. (c) $`[\mathsf{load}(x),\mathsf{setvar}(z),\mathsf{load}(x),\mathsf{push}(0),\mathsf{ble}(0,3),\mathsf{push}(1),\mathsf{setvar}(y),\mathsf{branch}(2),\mathsf{push}(2),\mathsf{setvar}(y)]`, ten instructions. $`C` splits as $`[\,]\mathbin{+\!\!+}\mathrm{ccom}(d)\mathbin{+\!\!+}[\mathsf{halt}]`, so the placement premise holds at $`0`. At position 4, $`\mathsf{ble}(0,3)` pops $`n_2=0` from the top and $`n_1=3` from below it ([card B.4](machine-card/index.html#machine-b4)); since $`3\le0` fails, execution continues at $`4+1+3=8`. The final configuration is $`\langle10,[\,],\sigma_3\rangle`. (d) $`\mathrm{live}(I,L)=\{x\}` and $`z\notin\{x\}`, so $`\mathrm{live}(d,L)=\{x\}` and $`\mathrm{elim}(d,L)=(\mathsf{skip};I)`. This ends in $`\sigma[y\mapsto2]`, with $`0` at $`z`, while $`\sigma_3(z)=3`. The final states differ at $`z`.

*13.2.* (a) $`\mathrm{elim}(c,\{y\})` ends in $`\sigma''[y\mapsto1]`. By determinacy ([Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2)) this is the only final state, and $`1\neq5`. (b) $`C(1)=\mathsf{push}(1)` gives $`\langle2,[1],\sigma\rangle`. There $`\mathsf{plus}` finds only one integer on the stack, so the configuration has no transition (the machine goes wrong in the sense of [card B.9](machine-card/index.html#machine-b9)) and never reaches position $`7`. The placement premise fails, because $`\mathrm{ccom}(c)` starts at position $`0`, not at position $`1`. (c) $`\mathrm{ccom}(W)=[\mathsf{branch}(-1)]` jumps from $`\mathit{pc}` to $`\mathit{pc}+1-1=\mathit{pc}`. Each configuration has at most one successor ([card B.4](machine-card/index.html#machine-b4)), so the run never reaches $`\mathit{pc}+1`.

*13.3.* $`\mathrm{live}(x:=0,\{x\})=\varnothing\cup\mathrm{FV}(0)=\varnothing`. Since $`y\notin\varnothing`, $`\mathrm{live}(y:=x+1,\varnothing)=\varnothing`. Hence $`\mathrm{elim}(c,\{x\})=(\mathsf{skip};\ x:=0)`. The agreement premise is on $`\varnothing`, so it holds for every $`\sigma''`. The final value of $`x` is $`0` for both programs.

*13.4.* Theorem 13.2: no path reaches $`\mathsf{skip}`. Theorem 13.3 and Corollary 13.4: $`f_W(\sigma)=\bot`. Theorem 13.5: every triple that can be derived for $`W` is valid, including $`\{\mathsf{true}\}W\{\mathsf{false}\}`. Theorems 13.11, 13.14 and 13.16: their premise fails, so they give nothing.

*13.5.* $`(y=5\wedge x=0)[0/x]` is $`y=5\wedge0=0`. Substituting $`x+1` for $`y` gives $`x+1=5\wedge0=0`, which $`x=4` implies. Apply the assignment rule twice, then consequence, then the sequence rule.

*Further problem.* Every $`p` with $`\langle c,\sigma\rangle\to^*p` has a successor. Otherwise progress ([Chapter 4, Lemma 4.12](chapter-04/index.html#ch04-progress)) gives $`p=\langle\mathsf{skip},\sigma'\rangle`, and the direction from paths to derivations of Theorem 13.2 yields $`\sigma\vdash c\Downarrow\sigma'`, which was excluded. Put $`f(0)=\langle c,\sigma\rangle` and let $`f(i+1)` be a successor of $`f(i)`. By induction on $`i`, each $`f(i)` is reachable, so the successor exists.

*Further reading.* Nipkow and Klein, _Concrete Semantics_, prove the converse of their compiler theorem (Lemma 8.18, p. 110) and combine both directions in Theorem 8.19 (p. 111). For dead-code elimination they prove the converse as Lemma 10.20 (p. 170), and Corollary 10.21 (p. 171) observes every name and obtains equivalence in the sense of [Chapter 6](chapter-06/index.html). The compiler chapter of Xavier Leroy’s _Compiler Verification_ course proves that compiled code of a diverging program diverges. For further machine-checked compiler passes and optimizations in Lean 4, see the companion textbook `lean4-compiler-verification`. [Concrete Semantics, §8.4](https://concrete-semantics.org/concrete-semantics.pdf#page=120) · [Concrete Semantics, §10.3](https://concrete-semantics.org/concrete-semantics.pdf#page=180) · [Leroy’s course, compiler chapter](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean)

*Further reading · Special lecture S4.* Special lecture [S4 (failure and composition)](static/slides/s4/index.html) adds a failing outcome to the state transformers of [Chapter 7](chapter-07/index.html) and proves the laws of sequencing for it, treating the failing runs set aside in Example 13.18.

# Sources and Formalization
%%%
tag := "ch13-notes"
number := false
%%%

No new results are proved in this chapter. Theorems 13.2–13.5 and 13.8–13.16 are restatements, and each keeps the source and proof status recorded in its home chapter ([Chapters 5, 9, 11, 32](chapter-05/index.html) and [Appendix A](appendix-a1/index.html)). Examples 13.6 and 13.17 are computations by hand. [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf#page=120)

* *Theorem 13.2.* Restated from [Chapter 5, Theorem 5.8](chapter-05/index.html#ch05-notes). Lean: [`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence).
* *Theorem 13.3.* Restated from [Chapter 9, Theorem 9.6](chapter-09/index.html#ch09-notes). Lean: [`executionIffDenotation`](lean/Correspondence.html#executionIffDenotation), [`threeSemanticsAgreement`](lean/Correspondence.html#threeSemanticsAgreement).
* *Corollary 13.4.* Restated from [Chapter 9, Corollary 9.7](chapter-09/index.html#ch09-notes). Lean: [`graphAndDivergence`](lean/Correspondence.html#graphAndDivergence).
* *Theorem 13.5.* Restated from [Chapter 11, Theorem 11.6](chapter-11/index.html#ch11-notes). Lean: [`hoareSound`](lean/Hoare.html#hoareSound).
* *Theorem 13.8.* Restated from [Chapter 32, Theorem 32.4](chapter-32/index.html#ch32-notes). Lean: [`uniqueFold`](lean/Fold.html#uniqueFold).
* *Theorem 13.9.* Restated from [Appendix A.1, Corollary A.1.4](appendix-a1/index.html#app-a1-notes). Externally checked.
* *Theorem 13.10.* Restated from [Appendix A.2, Theorem A.2.2](appendix-a2/index.html#app-a2-notes). Externally checked.
* *Theorem 13.11.* Restated from [Appendix A.3, Theorem A.3.2](appendix-a3/index.html#app-a3-notes). Externally checked.
* *Corollary 13.12.* Restated from [Appendix A.3, Corollary A.3.3](appendix-a3/index.html#app-a3-notes). Paper proof only.
* *Theorem 13.13.* Restated from [Appendix A.4, Theorem A.4.8](appendix-a4/index.html#app-a4-notes). Externally checked.
* *Theorem 13.14.* Restated from [Appendix A.5, Theorem A.5.4](appendix-a5/index.html#app-a5-notes). Externally checked.
* *Theorem 13.15.* Restated from [Appendix A.6, Theorem A.6.6](appendix-a6/index.html#app-a6-notes). Externally checked.
* *Theorem 13.16.* Restated from [Appendix A.7, Theorem A.7.2](appendix-a7/index.html#app-a7-notes). Externally checked.
