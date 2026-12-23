import PLBook.Disclosure
import PLBook.IMP.Correspondence

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Correspondence of Command Semantics" =>
%%%
tag := "ch09"
file := "chapter-09"
%%%

:::chapterGuide
*In this chapter.* Part 1 · denotational semantics, last of [Chapters 7–9](chapter-07/index.html): the bridge from the denotational meaning $`f_c` back to the big-step execution rules of [Chapter 2](chapter-02/index.html).

*Limit of Chapters 7–8.* [Chapters 7–8](chapter-07/index.html) built $`f_c:\Sigma\to\Sigma_\bot`, with loops as least fixed points, but nothing yet says that $`f_c` agrees with the execution relation; [Chapter 5](chapter-05/index.html) related only big-step and small-step execution.

*Next.* [Chapter 10](chapter-10/index.html) (Hoare logic) defines validity of triples through executions; Theorem 9.6 lets us read that definition equally through $`f_c`, which is the view behind weakest preconditions.
:::

*Lean 4* · [Correspondence.lean](lean/Correspondence.html), [Denotation.lean](lean/Denotation.html) (5 declarations)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [relational composition](glossary/index.html#term-relational-composition)
  * $`R\mathbin{;}S`
  * Join two relations at a common intermediate state.
  * [Chapter 9](chapter-09/index.html#ch09-s2)
*
  * [nested induction](glossary/index.html#term-nested-induction)
  * $`Q_W(n)`
  * Inside the loop case, induct on the approximation stage.
  * [Chapter 9](chapter-09/index.html#ch09-s3)
*
  * [partial function and its graph](glossary/index.html#term-partial-function-and-its-graph)
  * $`\mathrm{graph}(g)`
  * Keep the input–output pairs whose outputs are states.
  * [Chapter 3](chapter-03/index.html#ch03-s3)
*
  * [denotation](glossary/index.html#term-denotation)
  * $`f_c`
  * The mathematical meaning of a command as a state transformer.
  * [Chapter 1](chapter-01/index.html#ch01-s9)
:::

# Motivation: one loop, two accounts
%%%
tag := "ch09-s1"
%%%

We now have two independent definitions of what a command does. [Chapter 2](chapter-02/index.html) gives inference rules: a judgment $`\sigma\vdash c\Downarrow\sigma'` holds when a finite derivation tree exists. [Chapters 7–8](chapter-07/index.html) give a function: $`f_c(\sigma)` is computed by structural recursion on $`c`, and a loop is the least fixed point of its unfolding operator. Nothing guarantees in advance that the two definitions describe the same language. A compiler writer recognizes the situation: a reference interpreter and an independently specified semantics must be proved to agree before either can be trusted as the specification of the other. This chapter proves that agreement.

*Example 9.1 (One loop, two accounts).* Write $`W=\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1`. Let $`\sigma(x)=0`, $`\sigma_1=\sigma[x\mapsto1]` and $`\sigma'=\sigma_1[x\mapsto2]`. By [A.4](imp-card/index.html#imp-a4) the guard $`x<2` abbreviates $`\neg(2\le x)`; it is true at $`\sigma` and $`\sigma_1` and false at $`\sigma'`.

*Operational account.* Reading the derivation $`D` of $`\sigma\vdash W\Downarrow\sigma'` upward from the root, there are three loop judgments:

1. $`\sigma\vdash W\Downarrow\sigma'` by the loop iteration rule, with body premise $`\sigma\vdash x:=x+1\Downarrow\sigma_1`;
2. $`\sigma_1\vdash W\Downarrow\sigma'` by the loop iteration rule, with body premise $`\sigma_1\vdash x:=x+1\Downarrow\sigma'`;
3. $`\sigma'\vdash W\Downarrow\sigma'` by the loop exit rule.

*Denotational account.* With the unfolding operator and approximations $`w_0=\lambda\sigma.\bot`, $`w_{n+1}=F(w_n)` of [Chapter 8, Definitions 8.1 and 8.3](chapter-08/index.html#ch08-s2),

$$`w_1(\sigma')=\sigma',\qquad w_2(\sigma_1)=w_1(\sigma')=\sigma',\qquad w_3(\sigma)=w_2(\sigma_1)=\sigma'.`

Hence $`f_W(\sigma)=\sigma'`. The exit at $`\sigma'` matches the first stage at which $`\sigma'` returns, and each iteration rule matches one more stage.

One question should be kept in mind for the whole chapter. [Chapter 8](chapter-08/index.html#ch08-s5) insisted that $`f_W` be the _least_ fixed point of $`F`. Would any fixed point do? If a meaning only satisfies the fixed-point equation, could it assign a result to a loop that the execution rules never finish? Section 9.6 answers this: one direction of the correspondence uses only the equation, while the other genuinely needs leastness.

# Definitions: graphs and intermediate states
%%%
tag := "ch09-s2"
%%%

The two accounts produce different kinds of objects: a set of derivable judgments and a function into $`\Sigma_\bot`. To compare them we turn the function into a set of pairs.

*Definition 9.2 (Graph of a state transformer).* For a state transformer $`g:\Sigma\to\Sigma_\bot`,

$$`\mathrm{graph}(g)=\{(\sigma,\sigma')\in\Sigma\times\Sigma\mid g(\sigma)=\sigma'\}.`

Only states appear as second components; $`\bot` never does. Recall from [Chapter 6, Definition 6.2](chapter-06/index.html#ch06-s1) that $`\mathrm{Exec}(c)=\{(\sigma,\sigma')\mid\sigma\vdash c\Downarrow\sigma'\}`. In Example 9.1 the pairs $`(\sigma,\sigma')`, $`(\sigma_1,\sigma')` and $`(\sigma',\sigma')` lie in both $`\mathrm{graph}(f_W)` and $`\mathrm{Exec}(W)`.

Sequencing is where the two accounts meet. The sequence rule for $`c_1;c_2` asks for an intermediate state; the meaning $`f_{c_1;c_2}=f_{c_2}^\dagger\circ f_{c_1}` ([Chapter 7, Definition 7.6](chapter-07/index.html#ch07-s2)) hides it inside the strict extension.

*Example 9.3 (Sequencing through a strict extension).* Let $`x\ne y`, $`c_1=(x:=1)` and $`c_2=(y:=x+1)`. Then $`f_{c_1}(\sigma)=\sigma[x\mapsto1]=:\sigma_1` is a state, so $`f_{c_2}^\dagger(\sigma_1)=f_{c_2}(\sigma_1)=\sigma_1[y\mapsto2]`. If instead the prefix were $`\mathsf{while\ true\ do\ skip}`, its meaning is $`\bot` everywhere (§9.6), the strict extension returns $`\bot`, and there is no intermediate state at all.

:::annotatedFormula
*The state at the join*

$$`h^\dagger(g(\sigma))=\sigma'\ \Longleftrightarrow\ \exists\sigma_1\in\Sigma,\ g(\sigma)=\sigma_1\ \land\ h(\sigma_1)=\sigma'`

* $`g` runs the first part from $`\sigma`. A state result is the witness $`\sigma_1`.
* $`h^\dagger` passes a state to $`h` and carries $`\bot` through unchanged. If the first part diverges, there is no witness.
* From a derivation, supply the witness at the join. From a composed state result $`\sigma'`, recover it to build the two premises.
:::

*Lemma 9.4 (Intermediate state).* For state transformers $`g,h` and states $`\sigma,\sigma'`,

$$`h^\dagger(g(\sigma))=\sigma'\iff\exists\sigma_1\in\Sigma,\ g(\sigma)=\sigma_1\land h(\sigma_1)=\sigma'.`

*Proof strategy.* The only information about $`g(\sigma)` is that it is $`\bot` or a state, so a case split on that outcome is all we need (compare [Chapter 7, Lemma 7.13](chapter-07/index.html#ch07-s4)).

*Proof.*

1. Case $`g(\sigma)=\bot`. The left side reads $`\bot=\sigma'`, false because $`\bot` is not a state. The right side is false because $`g(\sigma)` is not a state.
2. Case $`g(\sigma)=\sigma''\in\Sigma`. The left side reads $`h(\sigma'')=\sigma'`.
3. ($`\Rightarrow`) Take $`\sigma_1=\sigma''`.
4. ($`\Leftarrow`) Any witness satisfies $`\sigma_1=g(\sigma)=\sigma''`, hence $`h(\sigma'')=\sigma'`. $`\square`

:::disclosure
Lean 4 formalization · intermediateStore

```signature
theorem PLBook.IMP.intermediateStore
    (g h : PLBook.IMP.Meaning) (s t : PLBook.IMP.store) :
    PLBook.IMP.extend h (g s) = some t ↔ ∃ m, g s = some m ∧ h m = some t
```

Splits on `g s` (`none` vs `some m`) and simplifies `extend` in one line. [View full proof in Denotation.lean](lean/Denotation.html#intermediateStore)
:::

*Definition 9.5 (Relational composition).* For relations $`R,S\subseteq\Sigma\times\Sigma`, their *relational composition* is $`R\mathbin{;}S=\{(\sigma,\sigma')\mid\exists\sigma_1,\ (\sigma,\sigma_1)\in R\land(\sigma_1,\sigma')\in S\}`.

Lemma 9.4 says exactly $`\mathrm{graph}(h^\dagger\circ g)=\mathrm{graph}(g)\mathbin{;}\mathrm{graph}(h)`. A general relation may offer several intermediate states; here there is only one candidate, the outcome $`g(\sigma)`, because the first computation is a function.

# The correspondence theorem and its proof strategy
%%%
tag := "ch09-s3"
%%%

*Theorem 9.6 (Correspondence).* For every command $`c` and all states $`\sigma,\sigma'\in\Sigma`,

$$`\sigma\vdash c\Downarrow\sigma'\iff f_c(\sigma)=\sigma'.`

Equivalently, $`\mathrm{graph}(f_c)=\mathrm{Exec}(c)`. Note that $`\sigma'` ranges over states, never $`\bot`.

:::disclosure
Lean 4 formalization · executionIffDenotation

```signature
theorem PLBook.IMP.executionIffDenotation
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.denote c s = some t
```

Combines `executionDenotes` (induction on the `cexec` derivation, using the fixed-point equation `(loopLeastFixed _ _).1`) with `denotesExecution` (structural induction on `c`, generalizing `s` and `t`, with a nested induction on the stage `n` from `chainSup_some` in the `WHILE` case). [View full proof in Correspondence.lean](lean/Correspondence.html#executionIffDenotation)
:::

*Why two different inductions?* In the direction ($`\Rightarrow`) a derivation is given, so we can use induction on derivations; this is essential in the loop case, where the second premise concerns the _same_ command $`W` and syntax gives no induction hypothesis for it. In the direction ($`\Leftarrow`) no derivation exists yet—we must build one—so we use structural induction on the only finite object available, the command $`c`. For a loop, structural induction gives an induction hypothesis for the body but not for the loop itself, so inside that case we perform a second induction on the approximation stage $`n`. An induction carried out inside one case of another, with the outer induction hypotheses still available, is a *nested induction*.

*Table 9.A (Comparison of the two directions of Theorem 9.6).*

:::table +header
*
  * Aspect
  * Derivations → meanings (§9.4)
  * Meanings → derivations (§9.5)
*
  * Given
  * a derivation $`D:\sigma\vdash c\Downarrow\sigma'`
  * an equation $`f_c(\sigma)=\sigma'`
*
  * Induction on
  * the derivation $`D`
  * the command $`c`; nested on stage $`n` for loops
*
  * Induction property
  * $`P(D)\coloneqq(f_c(\sigma)=\sigma')` (states fixed by $`D`)
  * $`Q(c)\coloneqq\forall\sigma,\sigma'.\ f_c(\sigma)=\sigma'\Rightarrow\sigma\vdash c\Downarrow\sigma'`
*
  * Lemma 9.4 used
  * right to left (witness from premise)
  * left to right (extract witness)
*
  * Loop tool
  * fixed-point equation $`f_W=F(f_W)` only
  * approximations $`w_n` and their least upper bound
*
  * Needs leastness?
  * no
  * yes (Example 9.9)
*
  * Witness built
  * an outcome equation
  * a derivation tree
*
  * What gets smaller in the loop case
  * The premise for the rest of $`W` has smaller derivation height.
  * The body is a smaller command. The rest of $`W` uses stage $`n` in the step for $`n+1`.
:::

The placement of quantifiers is deliberate. In $`P(D)` nothing is quantified: each premise fixes its own states. In $`Q(c)` the states are quantified inside, because in the sequence case the induction hypothesis for $`c_2` is needed at the intermediate state, not at $`\sigma`—the same lesson as [Chapter 3’s determinacy proof](chapter-03/index.html#ch03-s2).

# Proof, direction 1: from derivations to meanings
%%%
tag := "ch09-s4"
%%%

We prove $`P(D)` for every derivation $`D:\sigma\vdash c\Downarrow\sigma'` by induction on derivations. For $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`, recall the unfolding operator of [Chapter 8, Definition 8.1](chapter-08/index.html#ch08-s2),

$$`F(h)(\sigma)=\begin{cases}h^\dagger(f_{c_1}(\sigma))&\text{if }B(b,\sigma)=\mathsf{true},\\ \sigma&\text{if }B(b,\sigma)=\mathsf{false},\end{cases}`

and [Theorem 8.13(a)](chapter-08/index.html#ch08-s5): $`f_W=F(f_W)`. This direction uses only this equation.

*Case skip / assignment.* $`D` is an axiom with conclusion $`\sigma\vdash\mathsf{skip}\Downarrow\sigma` or $`\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`; [Definition 7.6](chapter-07/index.html#ch07-s2) gives the same state as the meaning at $`\sigma`.

*Case sequence.* $`c=c_1;c_2` with premises $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`.

1. Induction hypotheses: $`f_{c_1}(\sigma)=\sigma_1` and $`f_{c_2}(\sigma_1)=\sigma'`.
2. Lemma 9.4 right to left, witness $`\sigma_1`: $`f_{c_2}^\dagger(f_{c_1}(\sigma))=\sigma'`.
3. By [Definition 7.6](chapter-07/index.html#ch07-s2) the left side is $`f_{c_1;c_2}(\sigma)`.

*Case conditional.* For $`I=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2` let $`k` be the branch selected by $`B(b,\sigma)`. The premise $`D_1:\sigma\vdash k\Downarrow\sigma'` gives $`f_k(\sigma)=\sigma'`, and $`f_I(\sigma)=f_k(\sigma)` by [Definition 7.6](chapter-07/index.html#ch07-s2).

*Case loop exit.* $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`; then $`f_W(\sigma)=F(f_W)(\sigma)=\sigma`.

*Case loop iteration.* Side condition $`B(b,\sigma)=\mathsf{true}`; premises $`D_1:\sigma\vdash c_1\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`; induction hypotheses $`P(D_1):f_{c_1}(\sigma)=\sigma_1` and $`P(D_2):f_W(\sigma_1)=\sigma'`.

1. Fixed-point equation ([Theorem 8.13(a)](chapter-08/index.html#ch08-s5)): $`f_W(\sigma)=F(f_W)(\sigma)`.
2. Guard true: $`F(f_W)(\sigma)=f_W^\dagger(f_{c_1}(\sigma))`.
3. By $`P(D_1)`: $`f_W^\dagger(f_{c_1}(\sigma))=f_W^\dagger(\sigma_1)`.
4. $`\sigma_1` is a state, so $`f_W^\dagger(\sigma_1)=f_W(\sigma_1)`.
5. By $`P(D_2)`: $`f_W(\sigma_1)=\sigma'`.
6. Chaining steps 1–5: $`f_W(\sigma)=\sigma'`.

Steps 3–5 are Lemma 9.4 right to left with witness $`\sigma_1`. The decisive point is step 5: $`D_2` concerns the same command $`W`, and only induction on derivations supplies $`P(D_2)`, because $`D_2` is a proper subderivation of $`D`. This proves direction 1.

# Proof, direction 2: from meanings to derivations
%%%
tag := "ch09-s5"
%%%

We prove $`Q(c)` for every command $`c` by structural induction on $`c`.

*Case skip / assignment.* $`f_{\mathsf{skip}}(\sigma)=\sigma` forces $`\sigma'=\sigma`; apply the skip rule. For $`x:=e`, $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`; apply the assignment rule.

*Case sequence.* $`c=c_1;c_2`, induction hypotheses $`Q(c_1)`, $`Q(c_2)`; assume $`f_c(\sigma)=\sigma'`.

1. By [Definition 7.6](chapter-07/index.html#ch07-s2), $`f_{c_2}^\dagger(f_{c_1}(\sigma))=\sigma'`.
2. Lemma 9.4 left to right gives $`\sigma_1` with $`f_{c_1}(\sigma)=\sigma_1` and $`f_{c_2}(\sigma_1)=\sigma'`.
3. $`Q(c_1)` at $`(\sigma,\sigma_1)`: $`\sigma\vdash c_1\Downarrow\sigma_1`.
4. $`Q(c_2)` at $`(\sigma_1,\sigma')`: $`\sigma_1\vdash c_2\Downarrow\sigma'` (here the inner quantifier of $`Q` is used).
5. The sequence rule gives $`\sigma\vdash c_1;c_2\Downarrow\sigma'`.

*Case conditional.* The selected branch $`k\in\{c_1,c_2\}` is an immediate part. From $`f_k(\sigma)=f_I(\sigma)=\sigma'`, $`Q(k)` gives $`\sigma\vdash k\Downarrow\sigma'`, and the conditional rule applies.

*Case loop.* $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1` with induction hypothesis $`Q(c_1)`; assume $`f_W(\sigma)=\sigma'`.

1. *Reduce to a finite stage.* The outcomes $`w_0(\sigma)\sqsubseteq w_1(\sigma)\sqsubseteq\cdots` increase ([Chapter 8, Lemma 8.8](chapter-08/index.html#ch08-s4)) and $`f_W(\sigma)` is their least upper bound ([Definition 8.9](chapter-08/index.html#ch08-s4)). By [Chapter 7, Lemma 7.17](chapter-07/index.html#ch07-s5) such a sequence is constantly $`\bot` or reaches a state and stays there. Since $`f_W(\sigma)=\sigma'`, some stage $`n` has $`w_n(\sigma)=\sigma'`.
2. *Nested induction.* Prove $`Q_W(n)` for every natural number $`n`, where

$$`Q_W(n)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ w_n(\sigma)=\sigma'\Rightarrow\sigma\vdash W\Downarrow\sigma'.`

* *Stage $`0`.* $`w_0(\sigma)=\bot` is never a state; nothing to prove.
* *Stage $`n+1`.* Assume the induction hypothesis $`Q_W(n)` and $`w_{n+1}(\sigma)=F(w_n)(\sigma)=\sigma'`. If $`B(b,\sigma)=\mathsf{false}`, then $`\sigma'=\sigma` and the loop exit rule applies. If $`B(b,\sigma)=\mathsf{true}`, then $`w_n^\dagger(f_{c_1}(\sigma))=\sigma'`; Lemma 9.4 gives $`\sigma_1` with $`f_{c_1}(\sigma)=\sigma_1` and $`w_n(\sigma_1)=\sigma'`, $`Q(c_1)` at $`(\sigma,\sigma_1)` gives $`\sigma\vdash c_1\Downarrow\sigma_1`, $`Q_W(n)` at $`(\sigma_1,\sigma')` gives $`\sigma_1\vdash W\Downarrow\sigma'`, and the loop iteration rule gives $`\sigma\vdash W\Downarrow\sigma'`.

3. *Conclude.* Apply $`Q_W(n)`, for the stage $`n` of step 1, at $`(\sigma,\sigma')`.

The body hypothesis comes from a smaller command, the loop hypothesis from a smaller stage. This completes the proof of Theorem 9.6. $`\square`

Check the indexing on Example 9.1. Starting at $`x=0`, the loop needs two body executions. At stage $`2`, the second execution leaves stage $`0`, which always returns $`\bot` without checking the guard. Starting at stage $`3` leaves stage $`1` after the second execution. That stage checks the guard, finds it false, and returns the final state. Counting body executions alone would predict a result one stage too early.

# Scope: divergence, leastness, equivalence
%%%
tag := "ch09-s6"
%%%

Consider $`\Omega=\mathsf{while\ true\ do\ skip}`. [Chapter 2, §2.4](chapter-02/index.html#ch02-s4) showed it has no terminating derivation. Its meaning is $`\bot` everywhere: by induction on the stage, $`w_{n+1}(\sigma)=w_n^\dagger(\sigma)=w_n(\sigma)=\bot`. Theorem 9.6 speaks only about states; no rule concludes “the final state is $`\bot`”. We reach $`\bot` indirectly, by ruling out every state—which works because $`\Sigma_\bot` has exactly one element besides the states.

*Corollary 9.7 (Graph and divergence).* For every command $`c`, $`\mathrm{graph}(f_c)=\mathrm{Exec}(c)`, and for every state $`\sigma`, $`f_c(\sigma)=\bot` if and only if no state $`\sigma'` satisfies $`\sigma\vdash c\Downarrow\sigma'`.

*Proof.*

1. The first claim is Theorem 9.6 at each pair.
2. If $`f_c(\sigma)=\sigma'` for a state, Theorem 9.6 gives a derivation; so “no derivation” forces $`f_c(\sigma)=\bot`.
3. Conversely, if $`\sigma\vdash c\Downarrow\sigma'`, Theorem 9.6 gives $`f_c(\sigma)=\sigma'\ne\bot`. $`\square`

:::disclosure
Lean 4 formalization · graphAndDivergence

```signature
theorem PLBook.IMP.graphAndDivergence (c : PLBook.IMP.com) :
    (fun p : PLBook.IMP.store × PLBook.IMP.store ↦ PLBook.IMP.denote c p.1 = some p.2) =
        (fun p ↦ PLBook.IMP.cexec p.1 c p.2) ∧
    ∀ s, PLBook.IMP.denote c s = none ↔ ¬ ∃ t, PLBook.IMP.cexec s c t
```

Uses `funext` and `propext` with `executionIffDenotation` for graph equality, and splits `cases denote c s` for the divergence equivalence. [View full proof in Correspondence.lean](lean/Correspondence.html#graphAndDivergence)
:::

[Chapter 3](chapter-03/index.html#ch03-s3) used determinacy to read $`\mathrm{Exec}(c)` as the graph of a partial function. Corollary 9.7 identifies that partial function: it is the one represented by $`f_c`. Theorem 9.6 does not use determinacy; it even reproves it (Exercise 9.3).

*Corollary 9.8 (Equivalence transfer).* For commands $`c,d`, $`c\equiv d` in the sense of [Chapter 6, Definition 6.2](chapter-06/index.html#ch06-s1) if and only if $`f_c=f_d`.

*Proof.*

1. ($`\Leftarrow`) If $`f_c=f_d`, then $`\mathrm{Exec}(c)=\mathrm{graph}(f_c)=\mathrm{graph}(f_d)=\mathrm{Exec}(d)` by Corollary 9.7.
2. ($`\Rightarrow`) Fix $`\sigma`. If $`f_c(\sigma)=\sigma'` is a state, then $`(\sigma,\sigma')\in\mathrm{Exec}(c)=\mathrm{Exec}(d)`, so $`f_d(\sigma)=\sigma'`.
3. If $`f_c(\sigma)=\bot`, no pair $`(\sigma,\cdot)` lies in $`\mathrm{Exec}(c)=\mathrm{Exec}(d)`, so $`f_d(\sigma)=\bot` by Corollary 9.7. $`\square`

:::disclosure
Lean 4 formalization · equivalentIffDenoteEq

```signature
theorem PLBook.IMP.equivalentIffDenoteEq (c d : PLBook.IMP.com) :
    PLBook.IMP.Equivalent c d ↔ PLBook.IMP.denote c = PLBook.IMP.denote d
```

Forward uses `funext s`, splits on `denote c s` and `denote d s`, and transports runs through `executionIffDenotation`; backward rewrites both sides via `executionIffDenotation`. [View full proof in Correspondence.lean](lean/Correspondence.html#equivalentIffDenoteEq)
:::

For instance, the loop-unfolding law of [Chapter 6, Theorem 6.7](chapter-06/index.html#ch06-s2), $`\mathrm{Exec}(W)=\mathrm{Exec}(\mathsf{if}\ b\ \mathsf{then}\ (c_1;W)\ \mathsf{else\ skip})`, transfers to an equality of meanings; conversely, an equation proved denotationally (such as associativity of sequencing in [Chapter 7, Theorem 7.8](chapter-07/index.html#ch07-s3)) transfers to program equivalence (Exercise 9.4).

*Example 9.9 (Which direction needs leastness).* Let $`W=\mathsf{while}\ 0<x\ \mathsf{do\ skip}`. [Chapter 8, Example 8.12](chapter-08/index.html#ch08-s5) showed that the identity $`\mathrm{id}` on states (viewed as a state transformer) is a fixed point of its unfolding operator, while the least fixed point $`f_W` is $`\bot` wherever $`0<x`. Suppose we had taken $`\mathrm{id}` as the meaning of $`W`.

1. Direction 1 (§9.4) used only the fixed-point equation, so it would still hold.
2. Direction 2 would fail: at $`\sigma` with $`\sigma(x)=1`, $`\mathrm{id}(\sigma)=\sigma`, but $`\sigma\vdash W\Downarrow\sigma` has no derivation—the least-height argument of [Chapter 2, §2.4](chapter-02/index.html#ch02-s4) applies because the body $`\mathsf{skip}` keeps the guard true.
3. In §9.5, step 1 of the loop case is exactly where leastness enters: every returned state of $`f_W` is already returned at a finite stage, and finite stages correspond to finite derivations.

This answers the question of §9.1: the fixed-point equation makes the meaning _sound_ for executions; leastness makes it _say nothing more_ than executions.

# The map of three semantics, and the bridge to Hoare logic
%%%
tag := "ch09-s7"
%%%

Part 1 now has three descriptions of a command and two proved bridges between them.

*Table 9.B (The map of Part 1 semantics).*

:::table +header
*
  * Aspect
  * Big-Step ↔ Small-Step ([Chapter 5](chapter-05/index.html))
  * Big-Step ↔ Denotational (this chapter)
  * Axiomatic ([Chapters 10–12](chapter-10/index.html))
*
  * Objects compared
  * derivation trees vs finite paths of configurations
  * derivation trees vs $`f_c:\Sigma\to\Sigma_\bot`
  * derivable triples vs valid triples
*
  * Statement
  * $`\sigma\vdash c\Downarrow\sigma'` iff $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`
  * $`\sigma\vdash c\Downarrow\sigma'` iff $`f_c(\sigma)=\sigma'`
  * soundness: derivable $`\Rightarrow` valid
*
  * Key auxiliary
  * path lifting through the sequence context
  * intermediate state (Lemma 9.4)
  * assignment substitution, loop invariants
*
  * Inductions
  * induction on derivations; on path length
  * induction on derivations; structural induction on commands + nested on stages
  * on Hoare derivations
*
  * Nontermination
  * infinite paths ([Chapter 4](chapter-04/index.html))
  * $`f_c(\sigma)=\bot` (Corollary 9.7)
  * invisible to partial correctness; total correctness in [Chapter 12](chapter-12/index.html)
*
  * What is lost
  * —
  * intermediate configurations
  * everything not expressible as an assertion
:::

*Corollary 9.10 (Three accounts of a terminating run).* For every command $`c` and all states $`\sigma,\sigma'\in\Sigma`,

$$`f_c(\sigma)=\sigma'\iff\sigma\vdash c\Downarrow\sigma'\iff\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

*Proof.* Compose Theorem 9.6 with [Chapter 5, Theorem 5.8](chapter-05/index.html#ch05-s3). $`\square`

:::disclosure
Lean 4 formalization · threeSemanticsAgreement

```signature
theorem PLBook.IMP.threeSemanticsAgreement
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    (PLBook.IMP.denote c s = some t ↔ PLBook.IMP.cexec s c t) ∧
    (PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t))
```

Pairs the symmetric form of `executionIffDenotation` with `terminatingEquivalence` from `PLBook.IMP.Paths`. [View full proof in Correspondence.lean](lean/Correspondence.html#threeSemanticsAgreement)
:::

*Bridge to Chapter 10.* [Chapter 10](chapter-10/index.html) calls a triple $`\{P\}\,c\,\{Q\}` valid when every terminating execution from a state satisfying $`P` ends in a state satisfying $`Q`. By Theorem 9.6 this reads equally: for every $`\sigma` with $`P(\sigma)`, if $`f_c(\sigma)` is a state then $`Q` holds at it. In the second form the set of states from which $`c` cannot violate $`Q` is a single function of $`Q` computed from $`f_c`; this is the idea behind weakest preconditions (previewed in [Chapter 10](chapter-10/index.html#ch10-s6) and developed in [Chapter 12](chapter-12/index.html)). Hoare logic, however, will reason about $`c` without computing $`f_c` or building derivations—it is the third branch of the map.

# Exercises
%%%
tag := "ch09-s8"
number := false
%%%

*9.1.* Reprove the loop iteration case of §9.4 _without_ the fixed-point equation, using only approximations. From $`P(D_2)` find a stage $`n` with $`w_n(\sigma_1)=\sigma'` (compare step 1 of the loop case in §9.5), and use $`P(D_1)` to show $`w_{n+1}(\sigma)=\sigma'`. Which property of the information order then gives $`f_W(\sigma)=\sigma'`?

*9.2.* For Example 9.1, run the proof of §9.5 starting from $`w_3(\sigma)=\sigma'`. At each stage name the pair at which $`Q_W` is applied and the derivation returned.

*9.3.* Derive [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2) (determinacy) from Theorem 9.6. Then add the command `choose c or d` of [Chapter 3, Example 3.11](chapter-03/index.html#ch03-s3) and show that no state transformer, taken as the meaning of `choose (x := 0) or (x := 1)`, can satisfy Theorem 9.6.

*9.4.* Using Corollary 9.8 and [Chapter 7, Theorem 7.8](chapter-07/index.html#ch07-s3), prove $`(c_1;c_2);c_3\equiv c_1;(c_2;c_3)` for all commands, including those with loops.

*9.5.* Using Corollary 9.7 and Corollary 9.10 together with progress ([Chapter 4, Lemma 4.12](chapter-04/index.html#ch04-progress)) and step determinacy ([Chapter 4, Lemma 4.13](chapter-04/index.html#ch04-progress)), show that $`f_c(\sigma)=\bot` if and only if there is an infinite path from $`\langle c,\sigma\rangle`.

*Further problem.* Characterize, _as a property of the state transformer $`f_c`_, the commands with $`\mathrm{Exec}(c)` included in the diagonal $`\{(\sigma,\sigma)\mid\sigma\in\Sigma\}`. Describe $`f_{c;d}` for arbitrary $`d` (use Lemma 9.4 and Example 9.3). Distinguish “every terminating result is the input” from “terminates on every input”, and give an example showing the inclusion alone does not justify deleting $`c`.

::::proofExercise
Start with a big-step derivation ending in loop iteration. Use the two premise derivations and the fixed-point equation to find the meaning of the loop at the initial state.

:::disclosure
Proof outline

From derivations to meanings (§9.4): induction on the derivation $`D:\sigma\vdash c\Downarrow\sigma'` with $`P(D)\coloneqq(f_c(\sigma)=\sigma')`. From meanings to derivations (§9.5): structural induction on $`c` with $`Q(c)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ f_c(\sigma)=\sigma'\Rightarrow\sigma\vdash c\Downarrow\sigma'`. In the loop case a nested induction on the stage $`n` proves $`Q_W(n)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ w_n(\sigma)=\sigma'\Rightarrow\sigma\vdash W\Downarrow\sigma'`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch09-s9"
number := false
%%%

*Definitions · 10 minutes.* Put Example 9.1 on the board: its three loop judgments and the outcomes $`w_1(\sigma')`, $`w_2(\sigma_1)`, $`w_3(\sigma)`. Write $`P(D)`, $`Q(c)` and $`Q_W(n)` side by side using Table 9.A, and mark what each induction runs over.

*Joint proof · 30 minutes.* The presenter proves the loop iteration case of §9.4. A second participant then proves the sequence case of §9.5 with Lemma 9.4, applying $`Q(c_2)` at the intermediate state, and checks the loop case’s nested induction on $`n`.

*Proof review · 20 minutes.* Run the nested induction of §9.5 on Example 9.1 (Exercise 9.2). Discuss Example 9.9 to pinpoint which direction fails if the identity is taken as the meaning of $`\mathsf{while}\ 0<x\ \mathsf{do\ skip}`, and review Corollary 9.8 and Table 9.B.

*Facilitator’s hint.* Name the body result before naming the loop result. The body result comes from a smaller command. The loop result comes from a smaller derivation in §9.4 and from a smaller stage in §9.5.

# Solutions and Further Reading
%%%
tag := "ch09-s10"
number := false
%%%

*9.1.* $`P(D_2)` gives $`f_W(\sigma_1)=\sigma'`; by [Lemma 8.8](chapter-08/index.html#ch08-s4), [Definition 8.9](chapter-08/index.html#ch08-s4) and [Lemma 7.17](chapter-07/index.html#ch07-s5) some stage $`n` has $`w_n(\sigma_1)=\sigma'`. Then $`w_{n+1}(\sigma)=F(w_n)(\sigma)=w_n^\dagger(\sigma_1)=w_n(\sigma_1)=\sigma'`. Since $`w_{n+1}\sqsubseteq f_W` and in the flat information order a state lies below only itself, $`f_W(\sigma)=\sigma'`.

*9.2.* Start with $`Q_W(3)` at $`(\sigma,\sigma')`: guard true, body gives $`\sigma_1`, $`w_2(\sigma_1)=\sigma'`; body hypothesis gives $`\sigma\vdash x:=x+1\Downarrow\sigma_1`. Next $`Q_W(2)` at $`(\sigma_1,\sigma')`: likewise, $`w_1(\sigma')=\sigma'` and $`\sigma_1\vdash x:=x+1\Downarrow\sigma'`. Next $`Q_W(1)` at $`(\sigma',\sigma')`: guard false, loop exit gives $`\sigma'\vdash W\Downarrow\sigma'`. Two loop iteration rules rebuild the derivation of Example 9.1; stage $`0` is never reached. Each stage exceeds the height of its loop judgment by one; a body containing a loop breaks this match, since the body derivation adds height but no stage.

*9.3.* From two derivations $`\sigma\vdash c\Downarrow\sigma'` and $`\sigma\vdash c\Downarrow\sigma''`, direction 1 gives $`f_c(\sigma)=\sigma'` and $`f_c(\sigma)=\sigma''`, so $`\sigma'=\sigma''`. For `choose (x := 0) or (x := 1)`, both $`\sigma[x\mapsto0]` and $`\sigma[x\mapsto1]` are results from every $`\sigma`; a state transformer satisfying Theorem 9.6 would have to return both, yet they differ at $`x`. A meaning for this command would need a set of outcomes.

*9.4.* By [Chapter 7, Theorem 7.8](chapter-07/index.html#ch07-s3) and the sequencing clause of [Definition 7.6](chapter-07/index.html#ch07-s2) (which holds for all commands, including loops), $`f_{(c_1;c_2);c_3}=f_{c_3}^\dagger\circ(f_{c_2}^\dagger\circ f_{c_1})=(f_{c_3}^\dagger\circ f_{c_2})^\dagger\circ f_{c_1}=f_{c_1;(c_2;c_3)}`. Apply Corollary 9.8.

*9.5.* ($`\Leftarrow`) Suppose there is an infinite path from $`\langle c,\sigma\rangle`. By step determinacy ([Lemma 4.13](chapter-04/index.html#ch04-progress)), every finite path from $`\langle c,\sigma\rangle` is a prefix of that infinite path, so no path can reach $`\langle\mathsf{skip},\sigma'\rangle` (which has no outgoing step). By Corollary 9.10 no state $`\sigma'` satisfies $`\sigma\vdash c\Downarrow\sigma'`, so $`f_c(\sigma)=\bot` by Corollary 9.7. ($`\Rightarrow`) If $`f_c(\sigma)=\bot`, then by Corollaries 9.7 and 9.10 no configuration reachable from $`\langle c,\sigma\rangle` has command $`\mathsf{skip}`. By progress ([Lemma 4.12](chapter-04/index.html#ch04-progress)), every reachable configuration has a successor, which is again reachable; starting from $`\langle c,\sigma\rangle` and repeatedly choosing that successor yields an infinite path.

*Further problem.* $`\mathrm{Exec}(c)\subseteq\{(\sigma,\sigma)\mid\sigma\in\Sigma\}` if and only if $`f_c(\sigma)\in\{\bot,\sigma\}` for all $`\sigma`. With $`A=\{\sigma\mid f_c(\sigma)=\sigma\}`, Lemma 9.4 gives $`f_{c;d}(\sigma)=f_d(\sigma)` for $`\sigma\in A` and $`\bot` elsewhere. Example: $`c=\mathsf{while}\ 0<x\ \mathsf{do\ skip}`, $`d=\mathsf{skip}`; deleting $`c` turns divergence (at $`\sigma(x)>0`) into termination. Deletion for every suffix $`d` is justified if and only if $`f_c=\mathrm{id}` (take $`d=\mathsf{skip}`).

*Further reading · Meanings as relations and execution with fuel.* Winskel (§§5.2–5.3) and Nipkow and Klein (_Concrete Semantics_, §11.1) define a command’s meaning directly as a relation; sequencing is relational composition (Definition 9.5) and a loop is a least fixed point on relations, whose correspondence avoids approximations via a closure argument. Leroy’s IMP course defines an execution function with a fuel bound and proves its soundness and completeness for the execution relation—the two directions of Theorem 9.6 for a different function. _The Hitchhiker’s Guide to Logical Verification_, §§11.2–11.7, develops relational denotational semantics in Lean. [Concrete Semantics, §11.1](https://concrete-semantics.org/concrete-semantics.pdf#page=190) · [Leroy, IMP execution with fuel](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L206-L287) · [Hitchhiker’s Guide](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709)

# Sources and Formalization
%%%
tag := "ch09-notes"
number := false
%%%

The execution rules follow Leroy’s IMP ([A.5](imp-card/index.html#imp-a5)). The meanings $`f_c` follow Reynolds, _Theories of Programming Languages_, §§2.2–2.4, as presented in [Chapters 7–8](chapter-07/index.html). The proof structure follows Winskel, _The Formal Semantics of Programming Languages_, §5.3. Winskel and, in _Concrete Semantics_, Nipkow and Klein prove the corresponding theorem for a meaning defined directly as a relation between states. [Winskel, §5.3](https://doi.org/10.7551/mitpress/3054.001.0001) · [Concrete Semantics, §11.1.1, p. 183](https://concrete-semantics.org/concrete-semantics.pdf#page=193)

* *Lemma 9.4.* Formulated in this book. Lean: [`intermediateStore`](lean/Denotation.html#intermediateStore) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 9.6.* Formulated in this book; corresponds to Winskel Theorem 5.7 and CS Theorem 11.6. Lean: [`executionIffDenotation`](lean/Correspondence.html#executionIffDenotation) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 9.7.* Formulated in this book. Lean: [`graphAndDivergence`](lean/Correspondence.html#graphAndDivergence) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 9.8.* Formulated in this book; corresponds to CS Corollary 11.7. Lean: [`equivalentIffDenoteEq`](lean/Correspondence.html#equivalentIffDenoteEq) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 9.10.* Formulated in this book. Lean: [`threeSemanticsAgreement`](lean/Correspondence.html#threeSemanticsAgreement) · [IMP card references](imp-card/index.html#imp-sources).
