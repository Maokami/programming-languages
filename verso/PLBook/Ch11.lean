import PLBook.Disclosure
import PLBook.IMP.Hoare

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Loop Invariants and Verification Condition Generation" =>
%%%
tag := "ch11"
file := "chapter-11"
%%%

:::chapterGuide
*In this chapter.* Part 1 · axiomatic semantics, second of three chapters ([Chapters 10–12](chapter-10/index.html)), moving from loop-free commands to loops.

*Limit of Chapter 10.* [Chapter 10](chapter-10/index.html) handled skip, assignment, sequencing and conditionals exactly through substitution and the weakest liberal precondition $`\mathrm{wlp}`, but gave no closed formula for `while` because the number of iterations depends on the initial state.

*Next.* This chapter introduces loop invariants, proves the Hoare proof system sound, and automates loop-free reasoning with a sound verification-condition generator; [Chapter 12](chapter-12/index.html) adds a variant $`\mu` for termination and total correctness, together with $`\mathrm{wp}`.
:::

*Lean 4* · [Hoare.lean](lean/Hoare.html) (5 declarations)

# Motivation and preliminaries
%%%
tag := "ch11-s1"
%%%

The program below adds the integers from $`1` to $`n`:

$$`i:=0;\ \bigl(a:=0;\ W\bigr),\qquad W=\mathsf{while}\ i<n\ \mathsf{do}\ c,\qquad c=\bigl(i:=i+1;\ a:=a+i\bigr).`

Run it with $`n=3`. The loop test is reached four times. At those tests $`(i,a)` is $`(0,0)`, $`(1,1)`, $`(2,3)` and $`(3,6)`. Each pair satisfies $`2a=i(i+1)`. The last test fails, and at that point $`i=n`. Checking one value of $`n` at a time never ends.

Try $`2a=i(i+1)` alone as the invariant. Can you deduce $`a=6` at exit when $`n=3`? Test the claim at $`i=4,\ a=10`.

1. The equation holds since $`2\cdot10=4\cdot5`.
2. The guard is false since $`\neg(4<3)`.
3. Yet $`10\ne6`. The exit implication fails.

The run never visits this state, but the proposed invariant admits it. Add $`i\le n`. The failed test gives $`n\le i`, so now we have $`i=n` and can substitute in the equation.

[Chapter 10](chapter-10/index.html) checked an assignment $`x:=e` against a postcondition $`Q` by computing $`Q[e/x]`. That method also handles any _fixed_ sequence of assignments and branches. It cannot unfold a loop, because the number of unfoldings depends on the initial state. We need one assertion with three properties:

1. it holds the first time the loop test is reached;
2. it holds again after one more execution of the body;
3. together with a false guard, it gives the required result.

This chapter does four things:

* It turns this argument into the while rule of Hoare logic and proves the logic sound (§§11.2–11.4).
* It explains why $`\mathrm{wlp}(\mathsf{while}\ldots)` is a fixed point that has no closed form—the reason invariants are needed (§11.5).
* It shows that once a programmer supplies the invariants, the rest of the proof is computed mechanically by a *verification-condition generator* (VCG) (§11.6).
* It proves that VCG is sound (§11.6) and collects heuristics for finding invariant candidates (§11.7).

On a first reading, match entry, preservation and exit in Example 11.3 to the three conditions in Example 11.12 of [§11.6](chapter-11/index.html#ch11-s6). Try finding a candidate yourself in [§11.7](chapter-11/index.html#ch11-s7). On a second reading, use [§11.5](chapter-11/index.html#ch11-s5) to see why $`\mathrm{wlp}` is the greatest fixed point and Theorem 11.11 to see why the generated conditions suffice.

Recall from [Chapter 10, Definitions 10.4, 10.5 and 10.8](chapter-10/index.html#ch10-s3) that an *assertion* is a predicate on states, and that a Hoare triple $`\{P\}\,c\,\{Q\}` is valid, written $`\models\{P\}\,c\,\{Q\}`, when

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

Substitution into an assertion is defined semantically: $`Q[e/x](\sigma)\iff Q\bigl(\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\bigr)`. In examples we write assertions as integer formulas over names. Assertions may use multiplication, even though IMP expressions ([A.1](imp-card/index.html#imp-a1)) have only $`+` and $`-`. The guard $`i<n` abbreviates $`\neg(n\le i)` ([A.4](imp-card/index.html#imp-a4)), so $`B(i<n,\sigma)=\mathsf{true}` exactly when $`\sigma(i)<\sigma(n)`.

*Definition 11.1 (Guard assertions and conjunction).* For a guard $`b` and assertions $`P,R`, define the *guard assertions* $`\mathrm{T}_b,\mathrm{F}_b` and the conjunction $`P\wedge R` by

$$`\mathrm{T}_b(\sigma)\coloneqq\bigl(B(b,\sigma)=\mathsf{true}\bigr),\qquad\mathrm{F}_b(\sigma)\coloneqq\bigl(B(b,\sigma)=\mathsf{false}\bigr),\qquad(P\wedge R)(\sigma)\coloneqq P(\sigma)\land R(\sigma).`

A guard is syntax, and its value is a Boolean. An assertion is a proposition about states. $`\mathrm{T}_b` and $`\mathrm{F}_b` connect the two kinds of object. Every state satisfies exactly one of $`\mathrm{T}_b` and $`\mathrm{F}_b`. The conjunction $`\wedge` combines assertions; it is not the guard constructor $`b_1\land b_2` of [A.4](imp-card/index.html#imp-a4).

# Loop invariants: intuition and definition
%%%
tag := "ch11-s2"
%%%

*Definition 11.2 (Loop invariant).* An assertion $`P` is a *loop invariant* of $`\mathsf{while}\ b\ \mathsf{do}\ c` when $`\models\{P\wedge\mathrm{T}_b\}\,c\,\{P\}`, that is,

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land B(b,\sigma)=\mathsf{true}\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow P(\sigma').`

The guard is part of the hypothesis: the body only ever starts in a state where the guard is true.

*Example 11.3 (Summation invariant).* In the summation loop, $`a` holds the sum $`S(i)=1+\dots+i`, and $`2S(i)=i(i+1)`. We also need a bound on $`i`, so that $`i=n` can be recovered at exit. Take

$$`J\coloneqq\bigl(0\le i\le n\ \land\ 2a=i(i+1)\bigr),\qquad P_{\mathrm{sum}}\coloneqq(0\le n),\qquad Q_{\mathrm{sum}}\coloneqq\bigl(2a=n(n+1)\bigr).`

Three facts take $`P_{\mathrm{sum}}` to $`Q_{\mathrm{sum}}`.

* *Entry.* If $`P_{\mathrm{sum}}(\sigma)`, then $`J` holds at $`\sigma[i\mapsto 0][a\mapsto 0]`: we get $`0\le 0\le\sigma(n)` and $`2\cdot 0=0\cdot 1`.
* *Preservation.* Assume $`J(\sigma)`, $`\sigma(i)<\sigma(n)` and $`\sigma\vdash c\Downarrow\sigma'`. Put $`j=\sigma(i)`. Sequencing inversion ([Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3)) and the assignment lemma ([Chapter 3, Lemma 3.4](chapter-03/index.html#ch03-inversion)) give $`\sigma'(i)=j+1`, $`\sigma'(a)=\sigma(a)+j+1` and $`\sigma'(n)=\sigma(n)`. Note that the second assignment reads the _new_ index. No integer lies strictly between $`j` and $`j+1`, so $`j<\sigma(n)` gives $`j+1\le\sigma(n)`. Then $`2(\sigma(a)+j+1)=j(j+1)+2(j+1)=(j+1)(j+2)`.
* *Exit.* If $`J(\sigma)` and $`\mathrm{F}_{i<n}(\sigma)`, then $`\sigma(n)\le\sigma(i)` (from the guard) and $`\sigma(i)\le\sigma(n)` (from $`J`). Hence $`\sigma(i)=\sigma(n)`, and the equation of $`J` becomes $`Q_{\mathrm{sum}}`. Only one of the two inequalities comes from the guard.

# The Hoare proof system
%%%
tag := "ch11-s3"
%%%

Validity is a statement about executions. A proof system derives triples by rules that mention no execution.

*Definition 11.4 (Hoare proof system).* Write $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`, and call the triple a *derivable triple*, when it has a finite derivation by the six rules below (the *Hoare proof system*):

$$`\frac{}{\vdash_{\mathrm H}\{P\}\ \mathsf{skip}\ \{P\}}\ (\text{H-skip})\qquad\frac{}{\vdash_{\mathrm H}\{Q[e/x]\}\ x:=e\ \{Q\}}\ (\text{H-assign})`

$$`\frac{\vdash_{\mathrm H}\{P\}\,c_1\,\{R\}\qquad\vdash_{\mathrm H}\{R\}\,c_2\,\{Q\}}{\vdash_{\mathrm H}\{P\}\,(c_1;c_2)\,\{Q\}}\ (\text{H-seq})\qquad
\frac{\vdash_{\mathrm H}\{P\wedge\mathrm{T}_b\}\,c_1\,\{Q\}\qquad\vdash_{\mathrm H}\{P\wedge\mathrm{F}_b\}\,c_2\,\{Q\}}{\vdash_{\mathrm H}\{P\}\,\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\,\{Q\}}\ (\text{H-if})`

$$`\frac{\vdash_{\mathrm H}\{P\wedge\mathrm{T}_b\}\,c\,\{P\}}{\vdash_{\mathrm H}\{P\}\,\mathsf{while}\ b\ \mathsf{do}\ c\,\{P\wedge\mathrm{F}_b\}}\ (\text{H-while})\qquad
\frac{\forall\sigma,\ P(\sigma)\Rightarrow P_1(\sigma)\qquad\vdash_{\mathrm H}\{P_1\}\,c\,\{Q_1\}\qquad\forall\sigma',\ Q_1(\sigma')\Rightarrow Q(\sigma')}{\vdash_{\mathrm H}\{P\}\,c\,\{Q\}}\ (\text{H-cons})`

The *consequence rule* (H-cons) is the only rule with premises that are not triples. Its two implications are mathematical facts about _all_ states. The while rule always yields the postcondition $`P\wedge\mathrm{F}_b`; the consequence rule then replaces it by a weaker postcondition.

*Example 11.5 (Derivation for the summation program).* Write $`b` for $`i<n`. Derivations are built _backwards_ from the goal. We want $`J` at the end of the body. Just before $`a:=a+i` we therefore need $`J[(a+i)/a]`, and this becomes the postcondition of $`i:=i+1`. In the intermediate state $`\sigma_1` of Example 11.3, this assertion says that adding the new $`i` to $`a` restores $`J`.

1. $`\vdash_{\mathrm H}\{J[(a+i)/a]\}\ a:=a+i\ \{J\}` — H-assign.
2. $`\vdash_{\mathrm H}\{J[(a+i)/a][(i+1)/i]\}\ i:=i+1\ \{J[(a+i)/a]\}` — H-assign.
3. $`\vdash_{\mathrm H}\{J[(a+i)/a][(i+1)/i]\}\ c\ \{J\}` — H-seq on lines 2 and 1.
4. $`\vdash_{\mathrm H}\{J\wedge\mathrm{T}_b\}\ c\ \{J\}` — H-cons on line 3. The precondition implication unfolds to $`0\le i+1\le n\land 2(a+i+1)=(i+1)(i+2)`; this is the preservation fact.
5. $`\vdash_{\mathrm H}\{J\}\ W\ \{J\wedge\mathrm{F}_b\}` — H-while on line 4.
6. $`\vdash_{\mathrm H}\{J\}\ W\ \{Q_{\mathrm{sum}}\}` — H-cons on line 5, using the exit fact.
7. $`\vdash_{\mathrm H}\{J[0/a]\}\ a:=0\ \{J\}` — H-assign.
8. $`\vdash_{\mathrm H}\{J[0/a]\}\ (a:=0;W)\ \{Q_{\mathrm{sum}}\}` — H-seq on lines 7 and 6.
9. $`\vdash_{\mathrm H}\{J[0/a][0/i]\}\ i:=0\ \{J[0/a]\}` — H-assign.
10. $`\vdash_{\mathrm H}\{J[0/a][0/i]\}\ i:=0;(a:=0;W)\ \{Q_{\mathrm{sum}}\}` — H-seq on lines 9 and 8.
11. $`\vdash_{\mathrm H}\{P_{\mathrm{sum}}\}\ i:=0;(a:=0;W)\ \{Q_{\mathrm{sum}}\}` — H-cons on line 10, using the entry fact.

Apart from trivial implications, the side conditions in lines 4, 6 and 11 are exactly the three facts of Example 11.3. Section 11.6 shows that this pattern is no accident.

# Soundness of the proof system
%%%
tag := "ch11-s4"
%%%

*Theorem 11.6 (Soundness).* For all assertions $`P,Q` and every command $`c`, if $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}` then $`\models\{P\}\,c\,\{Q\}`.

*Proof strategy.* We use induction on the Hoare derivation $`H`, with induction property

$$`V(H)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ \bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

For every rule except while, inversion of the execution plus the induction hypotheses for the premises suffice. The while case is different: induction on $`H` gives a hypothesis only for the _body_, whereas after one iteration the rest of the run is again an execution of $`W` itself. This case therefore needs a *nested induction* on the execution derivation $`D:\sigma\vdash W\Downarrow\sigma'` ([Chapter 9, §9.3](chapter-09/index.html#ch09-s3)).

*Table 11.1 (The two inductions in Theorem 11.6).*

:::table +header
*
  * Aspect
  * Outer induction
  * Inner induction (while case only)
*
  * Object
  * Hoare derivation $`H`
  * execution derivation $`D` of $`W`
*
  * Induction property
  * $`V(H)` (validity)
  * $`L(D)\coloneqq P(\sigma)\Rightarrow P(\sigma')\land B(b,\sigma')=\mathsf{false}`
*
  * Hypothesis used for
  * the body $`c_1` (via $`V(H_1)`)
  * the remaining loop run $`D_2`
:::

*Proof.* Except in the while case, fix $`\sigma,\sigma'` with $`P(\sigma)` and $`\sigma\vdash c\Downarrow\sigma'`. We must show $`Q(\sigma')`.

1. *H-skip.* Inversion of $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'` gives $`\sigma'=\sigma`, so $`Q(\sigma')` is $`P(\sigma)`.
2. *H-assign.* By [Chapter 10, Theorem 10.10](chapter-10/index.html#ch10-s4) (using [Chapter 3, Lemma 3.4](chapter-03/index.html#ch03-inversion)), $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`, and by definition $`Q[e/x](\sigma)` is $`Q(\sigma')`.
3. *H-seq.* By [Chapter 10, Lemma 10.12(a)](chapter-10/index.html#ch10-s5), [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) gives a state $`\sigma_1` with $`\sigma\vdash c_1\Downarrow\sigma_1` and $`\sigma_1\vdash c_2\Downarrow\sigma'`. $`V(H_1)` gives $`R(\sigma_1)`, and then $`V(H_2)` gives $`Q(\sigma')`.
4. *H-if.* Inversion of the conditional rule ([A.5](imp-card/index.html#imp-a5)) shows that the branch selected by $`B(b,\sigma)` runs to $`\sigma'`. If $`B(b,\sigma)=\mathsf{true}`, then $`(P\wedge\mathrm{T}_b)(\sigma)` holds and $`V(H_1)` gives $`Q(\sigma')`. If $`B(b,\sigma)=\mathsf{false}`, then $`(P\wedge\mathrm{F}_b)(\sigma)` holds and $`V(H_2)` gives $`Q(\sigma')`.
5. *H-cons.* By [Chapter 10, Lemma 10.12(b)](chapter-10/index.html#ch10-s5), $`P(\sigma)` implies $`P_1(\sigma)`, $`V(H_1)` gives $`Q_1(\sigma')`, and the second implication gives $`Q(\sigma')`.
6. *H-while.* Here $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1` and $`Q=P\wedge\mathrm{F}_b`. The premise hypothesis $`V(H_1)` says that $`P` is a loop invariant (Definition 11.2). We prove $`L(D)` by induction on the height of $`D:\sigma\vdash W\Downarrow\sigma'` ([Chapter 3, §3.3](chapter-03/index.html#ch03-s1)).
   * *Loop exit:* $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`, so $`P(\sigma)` gives $`P(\sigma')` and $`B(b,\sigma')=\mathsf{false}`.
   * *Loop iteration:* the premises are $`D_1:\sigma\vdash c_1\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`, with side condition $`B(b,\sigma)=\mathsf{true}`. Assume $`P(\sigma)`. Applying $`V(H_1)` to $`P(\sigma)`, $`B(b,\sigma)=\mathsf{true}` and $`D_1` yields $`P(\sigma_1)`. Applying the inner induction hypothesis $`L(D_2)` to $`P(\sigma_1)` yields $`P(\sigma')` and $`B(b,\sigma')=\mathsf{false}`.

This establishes $`L(D)` for every derivation of $`W`, hence $`V(H)`. Every rule of Definition 11.4 preserves $`V`, so $`V(H)` holds for every derivation $`H`. $`\square`

:::disclosure
Lean 4 formalization · hoareSound

```signature
theorem PLBook.IMP.hoareSound
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (derivation : PLBook.IMP.Hoare P c Q) :
    PLBook.IMP.Valid P c Q
```

Inducts on the `Hoare` derivation (`assignmentValid`, `validSequence`, `validConsequence`, and a case split on `beval s b` for `cond`), delegating the `loop` case to the private helper `loopValid`, which inducts on the `cexec` derivation of the while loop. [View full proof in Hoare.lean](lean/Hoare.html#hoareSound)
:::

*Scope and counterexample.* Validity speaks only about _terminating_ runs. Let $`W_0=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`. No state satisfies $`\mathrm{F}_{\mathsf{true}}`, so $`\vdash_{\mathrm H}\{P\}\,W_0\,\{Q\}` is derivable for every $`P` and $`Q` (Exercise 11.4). By Theorem 11.6 these triples are valid, only vacuously because $`W_0` has no terminating execution ([Chapter 2, §2.4](chapter-02/index.html#ch02-s4)). Termination is the subject of [Chapter 12](chapter-12/index.html).

*Table 11.2 (Soundness versus relative completeness).*

:::table +header
*
  * Aspect
  * *Soundness*
  * *Relative completeness*
*
  * Direction
  * $`\vdash_{\mathrm H}\ \Longrightarrow\ \models`
  * $`\models\ \Longrightarrow\ \vdash_{\mathrm H}`
*
  * Key tool
  * induction on derivations
  * $`\mathrm{wlp}` as the weakest valid precondition
*
  * Status in this book
  * Theorem 11.6
  * discussed in §11.5 and [Chapter 12, §12.7](chapter-12/index.html#ch12-s7)
:::

# Why while needs an invariant: wlp as a fixed point
%%%
tag := "ch11-s5"
%%%

Recall from [Chapter 10, Definition 10.14](chapter-10/index.html#ch10-s6) the semantic weakest liberal precondition:

$$`\mathrm{wlp}(c,Q)(\sigma)\iff\forall\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma').`

By [Chapter 10, Theorem 10.15](chapter-10/index.html#ch10-s6), $`\models\{P\}\,c\,\{Q\}` holds iff $`P\Rightarrow\mathrm{wlp}(c,Q)` holds at every state. For loop-free commands, [Theorem 10.18](chapter-10/index.html#ch10-s6) computes $`\mathrm{wlp}` syntactically:

$$`\mathrm{wlp}(x:=e,Q)=Q[e/x],\quad \mathrm{wlp}(c_1;c_2,Q)=\mathrm{wlp}(c_1,\mathrm{wlp}(c_2,Q)),\quad \mathrm{wlp}(\mathsf{if}\ldots,Q)=(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c_1,Q))\wedge(\mathrm{F}_b\Rightarrow\mathrm{wlp}(c_2,Q)).`

*Lemma 11.7 (Fixed-point equation for wlp of while).* Let $`W=\mathsf{while}\ b\ \mathsf{do}\ c`, and put $`I=\mathrm{wlp}(W,Q)`. Then, for every state $`\sigma`,

$$`I(\sigma)\iff\bigl(\mathrm{T}_b(\sigma)\Rightarrow\mathrm{wlp}(c,I)(\sigma)\bigr)\land\bigl(\mathrm{F}_b(\sigma)\Rightarrow Q(\sigma)\bigr).`

*Proof strategy.* By loop unfolding, $`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}` ([Chapter 6, Theorem 6.7](chapter-06/index.html#ch06-s2)). Directly from the two big-step loop rules and inversion, the two sides quantify over the exact same final states.

:::disclosure
Second reading · Recovering both implications from the loop rules

*Proof.*

1. By the two loop rules of [A.5](imp-card/index.html#imp-a5) and inversion ([Chapter 3, Lemma 3.3](chapter-03/index.html#ch03-inversion)), $`\sigma\vdash W\Downarrow\sigma'` holds iff either $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`, or $`B(b,\sigma)=\mathsf{true}` and there is $`\sigma_1` with $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash W\Downarrow\sigma'`.
2. Suppose $`\mathrm{F}_b(\sigma)`. The only final state is $`\sigma` itself, so $`I(\sigma)\iff Q(\sigma)`.
3. Suppose $`\mathrm{T}_b(\sigma)`. The final states of $`W` from $`\sigma` are exactly the final states of $`W` from the states $`\sigma_1` reached by $`c`. Hence $`I(\sigma)\iff\forall\sigma_1,\ \sigma\vdash c\Downarrow\sigma_1\Rightarrow I(\sigma_1)`, which is $`\mathrm{wlp}(c,I)(\sigma)`.
4. Combining steps 2 and 3 for the two possible guard values gives the claim. $`\square`
:::

:::disclosure
Lean 4 formalization · wlpWhile

```signature
theorem PLBook.IMP.wlpWhile
    (b : PLBook.IMP.bexp) (c : PLBook.IMP.com)
    (Q : PLBook.IMP.Assertion) (s : PLBook.IMP.store) :
    PLBook.IMP.wlp (.WHILE b c) Q s ↔
      (PLBook.IMP.beval s b = true →
        PLBook.IMP.wlp c (PLBook.IMP.wlp (.WHILE b c) Q) s) ∧
      (PLBook.IMP.beval s b = false → Q s)
```

Uses `.cexec_while_loop` and `.cexec_while_done` in the forward direction and `whileInversion` in the reverse direction. [View full proof in Hoare.lean](lean/Hoare.html#wlpWhile)
:::

The equation defines $`I` in terms of itself. Define the operator

$$`\Phi(X)\coloneqq(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,X))\wedge(\mathrm{F}_b\Rightarrow Q).`

Lemma 11.7 says that $`\mathrm{wlp}(W,Q)` is a fixed point of $`\Phi`. In fact it is the *greatest fixed point* under implication: every post-fixed point lies below it. A loop-free syntactic calculation can never produce it directly, because each unfolding adds one more layer: $`\Phi(\top),\Phi^2(\top),\dots`. This is the dual of the least-fixed-point semantics of loops in [Chapter 8, Theorem 8.13](chapter-08/index.html#ch08-s5), viewed through predicates. In general no finite formula over the program text expresses this fixed point.

Why greatest? A state belongs to $`\mathrm{wlp}(W,Q)` if every terminating run from it meets $`Q`. For `while true do skip` there are no such runs to check, so every state qualifies. For a general loop, the next corollary shows that every candidate satisfying the two implications picks a subset of those states.

*Corollary 11.8 (Invariants are post-fixed points).* If $`J\Rightarrow\Phi(J)` holds at every state—that is, $`J\wedge\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,J)` (preservation) and $`J\wedge\mathrm{F}_b\Rightarrow Q` (exit) hold at every state—then $`J\Rightarrow\mathrm{wlp}(W,Q)` at every state, equivalently $`\models\{J\}\,W\,\{Q\}`.

*Proof.* The preservation implication says that $`J` is a loop invariant (Definition 11.2). By the while case of Theorem 11.6, $`\models\{J\}\,W\,\{J\wedge\mathrm{F}_b\}` holds. Combining this with the exit implication via [Chapter 10, Lemma 10.12(b)](chapter-10/index.html#ch10-s5) gives $`\models\{J\}\,W\,\{Q\}`, and [Theorem 10.15](chapter-10/index.html#ch10-s6) converts that to $`J\Rightarrow\mathrm{wlp}(W,Q)`. $`\square`

:::disclosure
Lean 4 formalization · invariantPostFixed

```signature
theorem PLBook.IMP.invariantPostFixed
    (J Q : PLBook.IMP.Assertion) (b : PLBook.IMP.bexp) (c : PLBook.IMP.com)
    (pres : ∀ s, J s → PLBook.IMP.beval s b = true → PLBook.IMP.wlp c J s)
    (exit : ∀ s, J s → PLBook.IMP.beval s b = false → Q s) :
    ∀ s, J s → PLBook.IMP.wlp (.WHILE b c) Q s
```

Applies `validIffWlp.mp`, `validConsequence`, and `loopValid` to the preservation and exit hypotheses. [View full proof in Hoare.lean](lean/Hoare.html#invariantPostFixed)
:::

This is why we ask the programmer for an invariant. The invariant $`J` is a finite witness that under-approximates the fixed point, and we need only check two implications. We never compute $`\mathrm{wlp}(W,Q)` itself.

# Annotated commands and verification conditions
%%%
tag := "ch11-s6"
%%%

Example 11.5 needed creativity in only one place: the choice of $`J`. Everything else was mechanical. Verification-condition generation makes this precise.

*Definition 11.9 (Annotated commands).* The syntax of *annotated commands* is

$$`C::=\mathsf{skip}\mid x:=e\mid C_1;C_2\mid \mathsf{if}\ b\ \mathsf{then}\ C_1\ \mathsf{else}\ C_2\mid \{I\}\ \mathsf{while}\ b\ \mathsf{do}\ C,`

where $`I` is an assertion. The *erasure* $`|C|` deletes all annotations and produces an ordinary IMP command.

*Definition 11.10 (pre and vc).* Both functions are defined by structural recursion on $`C`. The function $`\mathrm{pre}(C,Q)` returns an assertion, and $`\mathrm{vc}(C,Q)` returns a proposition (a conjunction of *verification conditions*—implications that must hold at all states):

*Table 11.3 (Definition of $`\mathrm{pre}` and $`\mathrm{vc}`).*

:::table +header
*
  * $`C`
  * $`\mathrm{pre}(C,Q)`
  * $`\mathrm{vc}(C,Q)`
*
  * $`\mathsf{skip}`
  * $`Q`
  * $`\top`
*
  * $`x:=e`
  * $`Q[e/x]`
  * $`\top`
*
  * $`C_1;C_2`
  * $`\mathrm{pre}(C_1,\mathrm{pre}(C_2,Q))`
  * $`\mathrm{vc}(C_1,\mathrm{pre}(C_2,Q))\land\mathrm{vc}(C_2,Q)`
*
  * $`\mathsf{if}\ b\ \mathsf{then}\ C_1\ \mathsf{else}\ C_2`
  * $`(\mathrm{T}_b\Rightarrow\mathrm{pre}(C_1,Q))\wedge(\mathrm{F}_b\Rightarrow\mathrm{pre}(C_2,Q))`
  * $`\mathrm{vc}(C_1,Q)\land\mathrm{vc}(C_2,Q)`
*
  * $`\{I\}\ \mathsf{while}\ b\ \mathsf{do}\ C`
  * $`I`
  * $`\bigl(\forall\sigma,\ (I\wedge\mathrm{T}_b)(\sigma)\Rightarrow\mathrm{pre}(C,I)(\sigma)\bigr)\land\bigl(\forall\sigma,\ (I\wedge\mathrm{F}_b)(\sigma)\Rightarrow Q(\sigma)\bigr)\land\mathrm{vc}(C,I)`
:::

Read $`\mathrm{pre}` as “$`\mathrm{wlp}`, except that each loop is replaced by its annotation.” The function $`\mathrm{vc}` collects the debts incurred by that replacement—exactly the two halves of Corollary 11.8. The whole verification task for $`\{P\}\,C\,\{Q\}` is

$$`\mathrm{VC}(P,C,Q)\coloneqq\bigl(\forall\sigma,\ P(\sigma)\Rightarrow\mathrm{pre}(C,Q)(\sigma)\bigr)\land\mathrm{vc}(C,Q).`

*Theorem 11.11 (VCG soundness).* For every annotated command $`C` and every assertion $`Q`: if $`\mathrm{vc}(C,Q)` holds, then $`\vdash_{\mathrm H}\{\mathrm{pre}(C,Q)\}\,|C|\,\{Q\}`. Consequently, if $`\mathrm{VC}(P,C,Q)` holds, then $`\models\{P\}\,|C|\,\{Q\}`.

*Proof strategy.* Use structural induction on $`C`, with $`Q` _universally quantified_ inside the induction property:

$$`S(C)\coloneqq\forall Q,\ \mathrm{vc}(C,Q)\Longrightarrow\ \vdash_{\mathrm H}\{\mathrm{pre}(C,Q)\}\,|C|\,\{Q\}.`

The quantifier must be inside because the sequence case uses the induction hypothesis for $`C_1` at the postcondition $`\mathrm{pre}(C_2,Q)`, and the while case uses it at $`I`—the same lesson as the determinacy proof of [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2). Structural induction is enough here (no derivation induction) because $`\mathrm{pre}` and $`\mathrm{vc}` recurse on syntax and loops are cut by annotations.

In the loop case, use the induction hypothesis to get back to the annotation after the body. The preservation condition lets us start the body. The exit condition lets us conclude $`Q` when the guard fails.

:::disclosure
Second reading · Proof of VCG soundness by command form

*Proof.*

1. *Skip and assignment.* Apply H-skip and H-assign directly.
2. *Sequence $`C_1;C_2`.* From $`\mathrm{vc}(C_2,Q)` and $`S(C_2)` we get $`\vdash_{\mathrm H}\{\mathrm{pre}(C_2,Q)\}\,|C_2|\,\{Q\}`. From $`\mathrm{vc}(C_1,\mathrm{pre}(C_2,Q))` and $`S(C_1)` instantiated at $`\mathrm{pre}(C_2,Q)` we get $`\vdash_{\mathrm H}\{\mathrm{pre}(C_1,\mathrm{pre}(C_2,Q))\}\,|C_1|\,\{\mathrm{pre}(C_2,Q)\}`. H-seq combines the two.
3. *Conditional.* Write $`p` for $`\mathrm{pre}(\mathsf{if}\ b\ \mathsf{then}\ C_1\ \mathsf{else}\ C_2,\,Q)`. $`S(C_1)` gives $`\vdash_{\mathrm H}\{\mathrm{pre}(C_1,Q)\}\,|C_1|\,\{Q\}`. Since $`p\wedge\mathrm{T}_b\Rightarrow\mathrm{pre}(C_1,Q)` holds at every state, H-cons gives $`\vdash_{\mathrm H}\{p\wedge\mathrm{T}_b\}\,|C_1|\,\{Q\}`. The else branch is symmetric. Apply H-if.
4. *While $`\{I\}\ \mathsf{while}\ b\ \mathsf{do}\ C_1`.* $`S(C_1)` at postcondition $`I`, using $`\mathrm{vc}(C_1,I)`, gives $`\vdash_{\mathrm H}\{\mathrm{pre}(C_1,I)\}\,|C_1|\,\{I\}`. The first conjunct of $`\mathrm{vc}` and H-cons give $`\vdash_{\mathrm H}\{I\wedge\mathrm{T}_b\}\,|C_1|\,\{I\}`. H-while gives $`\vdash_{\mathrm H}\{I\}\,W\,\{I\wedge\mathrm{F}_b\}`. The second conjunct of $`\mathrm{vc}` and H-cons give $`\vdash_{\mathrm H}\{I\}\,W\,\{Q\}`, and $`I=\mathrm{pre}(\{I\}\,W,Q)`.
5. *Consequence.* Given $`\mathrm{VC}(P,C,Q)`, apply H-cons with $`P\Rightarrow\mathrm{pre}(C,Q)` to obtain $`\vdash_{\mathrm H}\{P\}\,|C|\,\{Q\}`, and apply Theorem 11.6. $`\square`
:::

:::disclosure
Lean 4 formalization · vcSound & vcSoundValid

```signature
theorem PLBook.IMP.vcSound (c : PLBook.IMP.acom) :
    ∀ Q, PLBook.IMP.vc c Q → PLBook.IMP.Hoare (PLBook.IMP.pre c Q) c.erase Q
```

```signature
theorem PLBook.IMP.vcSoundValid
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.acom)
    (entry : ∀ s, P s → PLBook.IMP.pre c Q s) (hvc : PLBook.IMP.vc c Q) :
    PLBook.IMP.Valid P c.erase Q
```

`vcSound` inducts structurally on the annotated command `c` with `Q` quantified inside the induction goal; `vcSoundValid` wraps `vcSound` with `.consequence` and `hoareSound`. [View full proof in Hoare.lean](lean/Hoare.html#vcSound)
:::

VCG is sound but not complete for fixed annotations: a bad annotation can make $`\mathrm{vc}` false even though the program is correct. In that case the annotation is refuted, not the program. Corollary 11.8 shows that the canonical annotation $`I=\mathrm{wlp}(W,Q)` always works when assertions are arbitrary predicates.

*Example 11.12 (VCG on the summation loop).* Annotate the loop with $`J`:

$$`C=i:=0;\ \bigl(a:=0;\ \{J\}\ \mathsf{while}\ i<n\ \mathsf{do}\ (i:=i+1;\ a:=a+i)\bigr),\qquad Q=Q_{\mathrm{sum}}.`

We compute from the inside out.

1. Body against $`I=J`: $`\mathrm{pre}(a:=a+i,J)=J[(a+i)/a]`, and therefore $`\mathrm{pre}(\text{body},J)=J[(a+i)/a][(i+1)/i]`, which is $`0\le i+1\le n\land 2(a+i+1)=(i+1)(i+2)`. The body $`\mathrm{vc}` is $`\top`.
2. Loop: $`\mathrm{pre}=J`, and $`\mathrm{vc}` consists of (VC1) $`J\wedge(i<n)\Rightarrow 0\le i+1\le n\land 2(a+i+1)=(i+1)(i+2)` and (VC2) $`J\wedge(n\le i)\Rightarrow 2a=n(n+1)`.
3. $`a:=0`: $`\mathrm{pre}=J[0/a]`. $`i:=0`: $`\mathrm{pre}=J[0/a][0/i]=(0\le 0\le n\land 0=0)`.
4. The top-level obligation is (VC0) $`0\le n\Rightarrow 0\le 0\le n\land 2\cdot 0=0\cdot 1`.

VC0, VC1 and VC2 are exactly the entry, preservation and exit facts of Example 11.3, and the side conditions in lines 11, 4 and 6 of Example 11.5. They are pure integer arithmetic, so an SMT solver can discharge them. This is the architecture of tools such as Dafny and Why3: the human supplies invariants, VCG produces formulas, and a solver checks them.

# Finding invariant candidates
%%%
tag := "ch11-s7"
%%%

VCG moves all the creativity into the invariant. The heuristics in Table 11.4 are commonly used; each is a _guess_, and $`\mathrm{vc}` then confirms or refutes it.

*Table 11.4 (Heuristics for finding loop invariants).*

:::table +header
*
  * Heuristic
  * Idea
  * Summation loop
  * Typical failure
*
  * Tabulate runs
  * record variable values at each test and fit a relation
  * $`(0,0),(1,1),(2,3),(3,6)\Rightarrow 2a=i(i+1)`
  * fits the samples but is not preserved in general
*
  * Generalize the postcondition
  * replace a constant ($`n`) by the loop variable ($`i`)
  * $`2a=n(n+1)\rightsquigarrow 2a=i(i+1)`
  * needs extra bounds to recover $`i=n`
*
  * Add guard-complement bounds
  * add the bound that, with $`\mathrm{F}_b`, forces the exit value
  * $`i\le n`
  * omitted $`\Rightarrow` VC2 fails (Exercise 11.1)
*
  * Frame facts
  * record variables the loop never changes
  * $`n` unchanged (implicit here)
  * missing when the precondition mentions a modified variable
*
  * Strengthen when preservation fails
  * read off the missing fact from a failed VC1
  * parity in Example 11.13 below
  * strengthening breaks entry (VC0)
*
  * Abstract interpretation ([Appendix A.4–A.6](appendix-a4/index.html))
  * compute intervals or parities automatically
  * $`0\le i`
  * abstract domain cannot express $`2a=i(i+1)`
:::

*Example 11.13 (Reachable versus inductive).* Start with $`x=0` and run $`x:=x+2` while $`x<9`. The assertion $`x\le 10` is a loop invariant, but together with $`\mathrm{F}_{x<9}` it allows the unreachable value $`x=9`, so it cannot prove the exit value $`x=10`. Strengthening the invariant to “$`x\le 10` and $`x` is even” fixes this. A verification condition must hold at _every_ state, not only at reachable ones.

# Scope and bridge to Chapter 12
%%%
tag := "ch11-s8"
%%%

* VCG establishes _partial_ correctness only: annotating $`W_0=\mathsf{while\ true\ do\ skip}` with $`\top` makes every verification condition trivial.
* $`\mathrm{pre}` coincides with $`\mathrm{wlp}` on loop-free code. On loops it uses the annotation, which is a sound under-approximation by Corollary 11.8.
* Corollary 11.8 gives $`I\Rightarrow\mathrm{wlp}(W,Q)` when the two semantic implications for preservation and exit hold at every state. By Theorem 11.11, the syntactic verification conditions in Table 11.3, including those for the body, suffice to establish both implications. For `while false do skip` with $`I=\top` and $`Q=\mathsf{false}`, exit would require $`\top\Rightarrow\mathsf{false}`. The loop exits immediately, so the annotation holds everywhere and the required postcondition holds nowhere.
* [Chapter 12](chapter-12/index.html) adds a variant $`\mu:\Sigma\to\mathbb N` to the while rule so that proofs guarantee termination, and pairs $`\mathrm{wlp}` with the total-correctness weakest precondition $`\mathrm{wp}`.

# Exercises
%%%
tag := "ch11-s9"
number := false
%%%

*11.1.* Remove $`i\le n` from $`J` and replace $`J` by the weakened assertion _throughout_ Example 11.5. Give a state that satisfies the weakened assertion and $`\mathrm{F}_{i<n}` but not $`Q_{\mathrm{sum}}`. Which line’s side condition fails in Example 11.5? Which VC of Example 11.12 fails?

*11.2.* Reverse the assignments in the body, so that it reads $`a:=a+i;\ i:=i+1`. Run the loop with $`n=2`. Find an equation between $`a` and $`i` such that $`0\le i\le n` together with that equation is a loop invariant, and check preservation.

*11.3.* Replace the premise of H-while by $`\vdash_{\mathrm H}\{P\wedge\mathrm{F}_b\}\,c\,\{P\}`. Let $`P` be the assertion $`x=0`. Use the modified rule to derive $`\vdash_{\mathrm H}\{P\}\ \mathsf{while}\ x<1\ \mathsf{do}\ x:=5\ \{P\wedge\mathrm{F}_{x<1}\}` and show that this triple is not valid. Which step of the iteration case of Theorem 11.6 fails?

*11.4.* Let $`W_0=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`. For arbitrary assertions $`P,Q`, derive $`\vdash_{\mathrm H}\{P\}\,W_0\,\{Q\}` in four lines in the style of Example 11.5. Explain why the proof of Theorem 11.6 needs no case for a run that does not terminate.

*11.5.* Compute $`\mathrm{pre}` and $`\mathrm{vc}` for the odd-number loop $`\{I\}\ \mathsf{while}\ i<n\ \mathsf{do}\ (a:=a+i+i+1;\ i:=i+1)`, with initialization $`a:=0;\,i:=0` and postcondition $`Q=(a=n^2)`. Choose $`I` so that $`\mathrm{VC}(0\le n,C,Q)` holds, and check all three obligations.

*11.6.* Prove one direction of Lemma 11.7 directly from the big-step execution rules, without appealing to loop unfolding.

*11.7.* Give an annotated command $`C` and postcondition $`Q` such that $`\models\{\top\}\,|C|\,\{Q\}` holds, yet $`\mathrm{vc}(C,Q)` is false.

::::proofExercise
Prove soundness of the while rule in Theorem 11.6: given the body hypothesis $`V(H_1)`, establish $`L(D)` by induction on the loop execution $`D:\sigma\vdash W\Downarrow\sigma'`. Then explain why the structural induction for Theorem 11.11 needs no nested execution induction.

:::disclosure
Proof outline

In Theorem 11.6, the outer induction on the Hoare derivation $`H` proves $`V(H)\coloneqq\forall\sigma,\sigma',\ (P(\sigma)\land\sigma\vdash c\Downarrow\sigma')\Rightarrow Q(\sigma')`; in the while case, a nested induction on the height of $`D:\sigma\vdash W\Downarrow\sigma'` proves $`L(D)\coloneqq P(\sigma)\Rightarrow(P(\sigma')\land B(b,\sigma')=\mathsf{false})`. In Theorem 11.11, structural induction on $`C` with $`S(C)\coloneqq\forall Q,\ \mathrm{vc}(C,Q)\Rightarrow\vdash_{\mathrm H}\{\mathrm{pre}(C,Q)\}\,|C|\,\{Q\}` builds a Hoare derivation directly, and Theorem 11.6 supplies the semantic soundness afterwards.
:::
::::

# Reading for the Seminar
%%%
tag := "ch11-s10"
number := false
%%%

*Definitions · 10 minutes.* Execute the summation loop with $`n=3` and list $`i` and $`a` at each loop test. Write $`\mathrm{T}_b`, $`\mathrm{F}_b` (Definition 11.1) and Definition 11.2. Check preservation for one iteration, keeping the old and new values of $`i` in separate columns.

*Joint proof · 30 minutes.* Write $`V(H)` and Table 11.1, then present the while case of Theorem 11.6 in full: $`V(H_1)`, $`L(D)`, loop exit, and loop iteration. Next write $`\mathrm{pre}` and $`\mathrm{vc}` (Table 11.3) and prove the sequence and while cases of Theorem 11.11, explaining why $`Q` must be quantified inside $`S(C)`.

*Proof review · 20 minutes.* Use Exercise 11.3 to locate the step that fails under a wrong while rule. Work Exercise 11.1 on both Example 11.5 and Example 11.12, and compare Example 11.13 to distinguish reachability from inductiveness.

*Facilitator’s hint.* In Theorem 11.6’s iteration step, ask which hypothesis covers the body and which covers the rest of the loop. In Example 11.12, line up VC0, VC1 and VC2 directly against lines 11, 4 and 6 of Example 11.5 so the seminar sees that VCG extracts the exact same obligations mechanically.

# Solutions and Further Reading
%%%
tag := "ch11-s11"
number := false
%%%

*11.1.* Take $`\sigma(n)=1`, $`\sigma(i)=2` and $`\sigma(a)=3`. Then $`\sigma(n)\le\sigma(i)`, so $`\mathrm{F}_{i<n}(\sigma)` holds. Also $`0\le\sigma(i)` and $`2\sigma(a)=6=\sigma(i)(\sigma(i)+1)`. But $`\sigma(n)(\sigma(n)+1)=2\ne6`. The exit implication in line 6 of Example 11.5 and VC2 of Example 11.12 both fail. This state need not be reachable; an implication premise of H-cons or a VC must hold at every state, so the failure refutes the proof rather than the program.

*11.2.* The loop tests see $`(i,a)=(0,0),(1,0),(2,1)`. Take $`0\le i\le n\land 2a=i(i-1)`. For preservation let $`j=\sigma(i)` with $`2\sigma(a)=j(j-1)`. The body writes $`\sigma(a)+j` and then $`j+1`, and $`2(\sigma(a)+j)=j(j-1)+2j=(j+1)j`. The bounds follow as in Example 11.3, and at exit $`2a=n(n-1)`.

*11.3.* The assertion $`P\wedge\mathrm{F}_{x<1}` requires $`\sigma(x)=0` and $`1\le\sigma(x)`, so no state satisfies it. H-assign gives $`\vdash_{\mathrm H}\{P[5/x]\}\,x:=5\,\{P\}`, and H-cons gives the modified premise because the precondition implication has an unsatisfiable left side. The modified rule then derives the triple. From $`\sigma(x)=0` the guard is true, the body yields $`\sigma_1=\sigma[x\mapsto5]`, and the loop exits at $`\sigma'=\sigma_1`, where $`P(\sigma')` fails. In the iteration case of Theorem 11.6, the step applying $`V(H_1)` requires the body hypothesis when $`B(b,\sigma)=\mathsf{true}`, whereas the modified hypothesis covers only $`B(b,\sigma)=\mathsf{false}`.

*11.4.* (1) $`\vdash_{\mathrm H}\{P\wedge\mathrm{T}_{\mathsf{true}}\}\,\mathsf{skip}\,\{P\wedge\mathrm{T}_{\mathsf{true}}\}` by H-skip. (2) $`\vdash_{\mathrm H}\{P\wedge\mathrm{T}_{\mathsf{true}}\}\,\mathsf{skip}\,\{P\}` by H-cons. (3) $`\vdash_{\mathrm H}\{P\}\,W_0\,\{P\wedge\mathrm{F}_{\mathsf{true}}\}` by H-while. (4) $`\vdash_{\mathrm H}\{P\}\,W_0\,\{Q\}` by H-cons, since $`P\wedge\mathrm{F}_{\mathsf{true}}` holds at no state. The property $`V(H)` quantifies over final states of terminating executions, and $`L(D)` over finite derivations; a diverging run has neither, so it creates no case to check.

*11.5.* Take $`I\coloneqq(0\le i\le n\land a=i^2)`. Computing backwards through the body gives $`\mathrm{pre}(\text{body},I)=\bigl(0\le i+1\le n\land a+i+i+1=(i+1)^2\bigr)`. Thus VC1 reduces to $`0\le i<n\land a=i^2\Rightarrow 0\le i+1\le n\land i^2+2i+1=(i+1)^2`, VC2 reduces to $`0\le i\le n\land a=i^2\land n\le i\Rightarrow a=n^2`, and VC0 reduces to $`0\le n\Rightarrow 0\le 0\le n\land 0=0^2`. All three hold.

*11.6.* For ($`\Rightarrow`): assume $`\mathrm{wlp}(W,Q)(\sigma)`. If $`B(b,\sigma)=\mathsf{false}`, then the loop exit rule derives $`\sigma\vdash W\Downarrow\sigma`, so $`Q(\sigma)` holds. If $`B(b,\sigma)=\mathsf{true}`, fix $`\sigma_1,\sigma'` with $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash W\Downarrow\sigma'`; the loop iteration rule derives $`\sigma\vdash W\Downarrow\sigma'`, so $`Q(\sigma')` holds, establishing $`\mathrm{wlp}(c,\mathrm{wlp}(W,Q))(\sigma)`. The reverse direction inverts $`\sigma\vdash W\Downarrow\sigma'` into the loop exit or loop iteration rule.

*11.7.* Take $`C=\bigl(x:=0;\ \{\top\}\ \mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-1\bigr)` and $`Q=(x=0)`. From any initial state, $`|C|` sets $`x` to $`0` and immediately exits the loop, so $`\models\{\top\}\,|C|\,\{x=0\}` holds. Yet the loop’s exit condition in $`\mathrm{vc}(C,Q)` requires $`\top\land x\le0\Rightarrow x=0` at every state, which fails at $`\sigma(x)=-1`. Replacing the annotation $`\top` by $`0\le x` makes $`\mathrm{vc}` hold.

*Further reading · The accumulator equation and error localization.* To prove $`2S(j)=j(j+1)` for every natural number $`j`, note $`2S(0)=0` and $`2S(j+1)=2S(j)+2(j+1)=(j+1)(j+2)`; the bound $`0\le i` in $`J` brings this into integer arithmetic without division. Between the two assignments of the summation body, $`R\coloneqq\bigl(1\le i\le n\land 2a=(i-1)i\bigr)` implies $`J[(a+i)/a]`. If the second assignment were buggy ($`a:=a+i+1`), $`R` would fail to imply $`2(a+i+1)=i(i+1)` at the reachable state $`n=1,i=1,a=0`, exposing a real program bug rather than a weak invariant.

*Further reading · Completeness and VCG in Concrete Semantics.* Nipkow and Klein prove completeness of partial-correctness Hoare logic for semantic assertions as Theorem 12.5 (p. 206) using $`\mathrm{wlp}` (written `wp` in §12.3.1), relate it to Cook’s relative completeness in §12.3.2, and formalize annotated commands and VCG (`pre`, `vc`, soundness) in §12.4. [Concrete Semantics, §§12.3–12.4](https://concrete-semantics.org/concrete-semantics.pdf)

# Sources and Formalization
%%%
tag := "ch11-notes"
number := false
%%%

The six proof rules follow Nipkow and Klein, _Concrete Semantics_, Fig. 12.3 (assertions as predicates on states), adapted to the guards of [A.4](imp-card/index.html#imp-a4) and the execution relation of [A.5](imp-card/index.html#imp-a5). Annotated commands and VCG follow _Concrete Semantics_, §12.4. [Concrete Semantics, §§12.2–12.4, pp. 192–212](https://concrete-semantics.org/concrete-semantics.pdf)

* *Theorem 11.6.* Corresponds to CS Lemma 12.2. Lean: [`hoareSound`](lean/Hoare.html#hoareSound) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 11.7.* Formulated in this book. Lean: [`wlpWhile`](lean/Hoare.html#wlpWhile) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 11.8.* Formulated in this book. Lean: [`invariantPostFixed`](lean/Hoare.html#invariantPostFixed) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 11.11.* Corresponds to CS Theorem 12.9 (`vc_sound`). Lean: [`vcSound`](lean/Hoare.html#vcSound), [`vcSoundValid`](lean/Hoare.html#vcSoundValid) · [IMP card references](imp-card/index.html#imp-sources).
