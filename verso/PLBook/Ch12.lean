import PLBook.Disclosure
import PLBook.IMP.Hoare

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Total Correctness, Termination, and Weakest Preconditions" =>
%%%
tag := "ch12"
file := "chapter-12"
%%%

:::chapterGuide
*In this chapter.* Part 1 · axiomatic semantics, third and final Hoare-logic chapter ([Chapters 10–12](chapter-10/index.html)), completing the axiomatic branch before the Part 1 summary.

*Limit of Chapter 11.* [Chapter 11](chapter-11/index.html)’s while rule proves partial correctness only, so a loop that never stops satisfies every postcondition vacuously.

*Next.* This chapter adds a variant to the while rule, proves soundness for total correctness, pairs $`\mathrm{wlp}` with the terminating weakest precondition $`\mathrm{wp}`, and lays out the soundness and relative-completeness picture gathered across Part 1 in [Chapter 13](chapter-13/index.html).
:::

*Lean 4* · [Hoare.lean](lean/Hoare.html) (5 declarations; Corollary 12.8 and Theorems 12.13–12.14 are paper-only)

# Motivation: two loops, one triple
%%%
tag := "ch12-s1"
%%%

Start two loops in a state with $`x=3`. Their guard $`0<x` abbreviates $`\neg(x\le 0)` ([A.4](imp-card/index.html#imp-a4)), so it is true at $`\sigma` exactly when $`0<\sigma(x)`.

$$`W_{\mathrm{dec}}=\mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-1,\qquad W_{\mathrm{skip}}=\mathsf{while}\ 0<x\ \mathsf{do}\ \mathsf{skip}.`

* $`W_{\mathrm{dec}}` reaches its test with $`x=3,2,1,0` and then stops.
* $`W_{\mathrm{skip}}` reaches its test with $`x=3` again and again and never stops.

For both loops the assertion $`0\le x` is a loop invariant ([Chapter 11, Definition 11.2](chapter-11/index.html#ch11-s2)). The body $`x:=x-1` runs only when $`0<x`, so the new value of $`x` is at least $`0`. The body $`\mathsf{skip}` changes nothing. When the guard is false, $`0\le x` and $`x\le 0` together give $`x=0`. The rules of [Chapter 11, Definition 11.4](chapter-11/index.html#ch11-s3) therefore derive

$$`\vdash_{\mathrm H}\{0\le x\}\ W\ \{x=0\}\qquad\bigl(W=W_{\mathrm{dec}}\text{ or }W=W_{\mathrm{skip}}\bigr),`

and soundness ([Chapter 11, Theorem 11.6](chapter-11/index.html#ch11-s4)) makes both triples valid.

The second triple holds only because there is nothing to check. Take $`\sigma(x)=1`. The loop exit rule needs $`B(0<x,\sigma)=\mathsf{false}`, which fails. The body $`\mathsf{skip}` returns $`\sigma`, so the premise of the loop iteration rule is again the judgment we are trying to derive. The least-height argument of [Chapter 2, §2.4](chapter-02/index.html#ch02-s4) then shows that $`\sigma\vdash W_{\mathrm{skip}}\Downarrow\sigma'` has no derivation for any $`\sigma'`. A partial-correctness triple quantifies over final states, and here there are none.

This chapter answers three questions:

1. What should a triple mean if it must guarantee termination? (§12.2)
2. Which proof rule establishes termination, and why is it sound? (§§12.3–12.5)
3. What is the _best_ precondition for a command and a postcondition, and what does the answer tell us about completeness? (§§12.6–12.7)

# Total correctness
%%%
tag := "ch12-s2"
%%%

*Definition 12.1 (Total correctness).* A triple $`\{P\}\,c\,\{Q\}` is *valid for total correctness* (*total correctness*), written $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`, when

$$`\forall\sigma\in\Sigma,\quad P(\sigma)\Longrightarrow\exists\sigma'\in\Sigma,\ \bigl(\sigma\vdash c\Downarrow\sigma'\land Q(\sigma')\bigr).`

Compare partial validity $`\models\{P\}\,c\,\{Q\}` ([Chapter 10, Definition 10.5](chapter-10/index.html#ch10-s3)):

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

Only the quantifier on the final state changes. Partial validity says “_for every_ final state.” Total validity says “_there exists_ a final state, and it satisfies $`Q`.”

*Table 12.1 (Partial versus total correctness).*

:::table +header
*
  * Aspect
  * Partial: $`\models\{P\}\,c\,\{Q\}`
  * Total: $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`
*
  * Final-state quantifier
  * $`\forall\sigma'`, on the left of $`\Rightarrow`
  * $`\exists\sigma'`, must be produced
*
  * Nontermination from $`\sigma`
  * vacuously allowed
  * violation
*
  * $`\{0\le x\}\,W_{\mathrm{skip}}\,\{x=0\}`
  * valid
  * not valid
*
  * $`\{\mathsf{true}\}\ \mathsf{while\ true\ do\ skip}\ \{\mathsf{false}\}`
  * valid
  * not valid
*
  * While rule
  * invariant only ([Definition 11.4](chapter-11/index.html#ch11-s3))
  * invariant + variant (Definition 12.4)
*
  * Soundness proof shape
  * induction on derivations; inverts a _given_ execution
  * induction on derivations; _builds_ an execution
*
  * Matching weakest precondition
  * $`\mathrm{wlp}` (§12.6)
  * $`\mathrm{wp}` (§12.6)
:::

*Example 12.2 (Two loops compared).* Take $`W_{\mathrm{skip}}` and $`\sigma(x)=1`. Then $`0\le\sigma(x)` holds, but no $`\sigma'` exists, so $`\models_{\mathrm{tot}}\{0\le x\}\,W_{\mathrm{skip}}\,\{x=0\}` fails. For $`W_{\mathrm{dec}}`, the run from a state with $`\sigma(x)\ge0` ends after $`\sigma(x)` executions of the body, with $`x=0`. Section 12.5 proves that such a run exists from every such state.

Definition 12.1 asks for _one_ terminating execution whose final state satisfies $`Q`. Because IMP is deterministic ([Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2)), this $`\sigma'` is the only final state from $`\sigma`. Consequently, total validity implies partial validity (Lemma 12.11 and Exercise 12.1). For a nondeterministic language the definition would have to say that _every_ run terminates and _every_ final state satisfies $`Q`; with a single existential, one run could satisfy $`Q` while another does not.

# Variants and the total while rule
%%%
tag := "ch12-s3"
%%%

Why does $`W_{\mathrm{dec}}` stop? Each execution of the body lowers $`x` by one, and while the invariant holds, $`x` cannot go below $`0`. A natural number cannot decrease forever. In $`W_{\mathrm{skip}}` the same quantity stays at $`3`.

*Definition 12.3 (Variant; assertions $`\mu=j` and $`\mu<j`).* A *variant* is a function $`\mu:\Sigma\to\mathbb N`. It is a proof device, and the program need not compute it. For $`j\in\mathbb N`, define the assertions

$$`(\mu=j)(\sigma)\coloneqq\bigl(\mu(\sigma)=j\bigr),\qquad(\mu<j)(\sigma)\coloneqq\bigl(\mu(\sigma)<j\bigr).`

An assertion sees only one state. The number $`j` records the variant’s value _before_ the body runs, so the postcondition $`(\mu<j)` can compare the final value with the initial one. The number $`j` is not a program name, and the body cannot change it.

*Integer quantities as variants.* For $`W_{\mathrm{dec}}` take $`\mu(\sigma)=\max(\sigma(x),0)`. This is a non-negative integer, read as a natural number; whenever $`0\le\sigma(x)` it equals $`\sigma(x)`. The same device turns any integer quantity with a lower bound $`\ell` on invariant states into a natural-number candidate $`\max(e-\ell,0)`. _Caution:_ this conversion only guarantees that the candidate is a natural number. It does not show that the candidate decreases. Strict decrease under the invariant and a true guard must still be proved, separately for every path through the body.

*Definition 12.4 (Total-correctness proof system).* Write $`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}` when the triple has a derivation by the following rules (the *total-correctness proof system*):

* The Hoare skip, assignment, sequence and conditional rules and the consequence rule are those of [Chapter 11, Definition 11.4](chapter-11/index.html#ch11-s3), with $`\vdash_{\mathrm H}` replaced by $`\vdash_{\mathrm{tot}}`.
* The while rule is replaced by the *total while rule*, where $`\mu:\Sigma\to\mathbb N` is a variant:

$$`\frac{\forall j\in\mathbb N,\quad\vdash_{\mathrm{tot}}\{P\wedge\mathrm T_b\wedge(\mu=j)\}\ c\ \{P\wedge(\mu<j)\}}{\vdash_{\mathrm{tot}}\{P\}\ \mathsf{while}\ b\ \mathsf{do}\ c\ \{P\wedge\mathrm F_b\}}`

*Infinitely many premises, finite paths.* A single node that uses the total while rule has one child for each $`j\in\mathbb N`, so it may have infinitely many children. Every path from the root, following children, is nonetheless finite. Induction on derivations therefore remains valid. Suppose every rule carries the property from its premises to its conclusion, and the property fails at some derivation. Then it fails at one of that derivation’s premises. Repeating this produces an infinite path, which a derivation does not have. Height in $`\mathbb N` ([Chapter 2, Definition 2.8](chapter-02/index.html#ch02-s4) and [Chapter 3, §3.3](chapter-03/index.html#ch03-s1)) is no longer available, and the proofs below never use it. In practice one derives the premise once, for an arbitrary fixed $`j`.

*Table 12.2 (The two inductions in total correctness).*

:::table +header
*
  * Aspect
  * Outer induction
  * Inner induction
*
  * Runs on
  * derivation $`H` of $`\vdash_{\mathrm{tot}}`
  * value $`j=\mu(\sigma)\in\mathbb N` (*strong induction*)
*
  * Where used
  * all rules
  * only the total while case
*
  * Well-foundedness from
  * finiteness of paths in the derivation
  * $`<` on $`\mathbb N`, supplied by the variant
:::

# Worked derivations
%%%
tag := "ch12-s4"
%%%

*Example 12.5 (Derivation for $`W_{\mathrm{dec}}`).* Let $`b=(0<x)`, $`P=(0\le x)` and $`\mu(\sigma)=\max(\sigma(x),0)`. Fix $`j\in\mathbb N`.

1. $`\vdash_{\mathrm{tot}}\{(P\wedge(\mu<j))[(x-1)/x]\}\ x:=x-1\ \{P\wedge(\mu<j)\}` — assignment rule.
2. $`\vdash_{\mathrm{tot}}\{P\wedge\mathrm T_b\wedge(\mu=j)\}\ x:=x-1\ \{P\wedge(\mu<j)\}` — consequence rule on line 1. Assume $`0\le\sigma(x)`, $`0<\sigma(x)` and $`\max(\sigma(x),0)=j`. Then $`j=\sigma(x)\ge1`; the integer and natural-number readings agree because $`\sigma(x)>0`. Hence $`\sigma(x)-1=j-1\ge0` and $`\max(\sigma(x)-1,0)=j-1<j`. The postcondition implication is the identity.
3. $`\vdash_{\mathrm{tot}}\{P\}\ W_{\mathrm{dec}}\ \{P\wedge\mathrm F_b\}` — total while rule, using line 2 for every $`j`.
4. $`\vdash_{\mathrm{tot}}\{P\}\ W_{\mathrm{dec}}\ \{x=0\}` — consequence rule on line 3. $`(P\wedge\mathrm F_b)(\sigma')` says $`0\le\sigma'(x)\le0`, so $`\sigma'(x)=0`.

For $`W_{\mathrm{skip}}`, line 2 has no counterpart. The body returns its initial state, so a variant equal to $`j` before the body is still $`j` after it.

*Example 12.6 (Choosing a variant).* Let $`x,y` be distinct names and

$$`W_2=\mathsf{while}\ (0<x\lor0<y)\ \mathsf{do}\ \bigl(\mathsf{if}\ 0<x\ \mathsf{then}\ x:=x-1\ \mathsf{else}\ y:=y-1\bigr).`

From $`(x,y)=(1,2)` the tests see $`(1,2),(0,2),(0,1),(0,0)`. Take $`P_2\coloneqq(0\le x\land0\le y)` and $`\mu_2(\sigma)=\max(\sigma(x),0)+\max(\sigma(y),0)`. Its values at the four tests are $`3,2,1,0`.

The candidate $`\max(\sigma(x),0)` takes the values $`1,0,0,0`. It stays at $`0` during the second and third executions of the body, so it violates the premise of the total while rule. A variant must decrease at _every_ execution of the body.

To check the premise for $`\mu_2`, assume $`P_2(\sigma)`, a true guard and $`\mu_2(\sigma)=j`.

* If $`0<\sigma(x)`, the body lowers $`x`, the new value of $`x` is still at least $`0`, and $`\mu_2` becomes $`j-1`.
* Otherwise $`\sigma(x)=0` by $`P_2`, so the guard gives $`0<\sigma(y)`. The body lowers $`y`, and again $`\mu_2` becomes $`j-1`.

A derivation of the premise uses the conditional rule, with lines 1–2 of Example 12.5 adapted to each branch.

# Soundness for total correctness
%%%
tag := "ch12-s5"
%%%

*Theorem 12.7 (Soundness for total correctness).* For all assertions $`P,Q` and every command $`c`, if $`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}` then $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`.

*Proof strategy.* In [Chapter 11](chapter-11/index.html#ch11-s4) every case _received_ an execution and inverted it. Here every case must _produce_ an execution, and it does so by applying a big-step rule ([A.5](imp-card/index.html#imp-a5)). We use induction on the derivation $`H` with induction property

$$`V_{\mathrm{tot}}(H)\coloneqq\forall\sigma\in\Sigma,\ P(\sigma)\Longrightarrow\exists\sigma'\in\Sigma,\ \bigl(\sigma\vdash c\Downarrow\sigma'\land Q(\sigma')\bigr).`

Inside the while case no execution of the loop is given, since producing one is the goal. So we cannot induct on an execution. Instead we use *strong induction* on the variant’s initial value, with $`\sigma` quantified _inside_ the induction property. The reason is the same as for the internal quantifier in [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2): the induction hypothesis must be applied at a _different_ state.

*Proof.* We go through the rules of Definition 12.4. Except in the while case, fix $`\sigma` with $`P(\sigma)`.

1. *Skip.* Here $`c=\mathsf{skip}` and $`Q=P`. Take $`\sigma'=\sigma`; the skip rule gives $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`.
2. *Assignment.* Here $`c` is $`x:=e` and $`P=Q[e/x]`. Take $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. The assignment rule gives the execution, and $`P(\sigma)` is $`Q(\sigma')` by [Chapter 10, Definition 10.8](chapter-10/index.html#ch10-s4).
3. *Sequence* $`c_1;c_2` with intermediate assertion $`R`. $`V_{\mathrm{tot}}(H_1)` at $`\sigma` gives $`\sigma_1` with $`\sigma\vdash c_1\Downarrow\sigma_1` and $`R(\sigma_1)`. $`V_{\mathrm{tot}}(H_2)` at $`\sigma_1` gives $`\sigma'` with $`\sigma_1\vdash c_2\Downarrow\sigma'` and $`Q(\sigma')`. The sequence rule combines the two executions.
4. *Conditional.* Split on $`B(b,\sigma)`. If it is true, $`V_{\mathrm{tot}}(H_1)` applies because $`(P\wedge\mathrm T_b)(\sigma)` holds; if false, $`V_{\mathrm{tot}}(H_2)` applies. The conditional rule with the selected branch gives $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\Downarrow\sigma'`.
5. *Consequence.* The first implication gives $`P_1(\sigma)`. $`V_{\mathrm{tot}}(H_1)` gives $`\sigma'` with $`\sigma\vdash c\Downarrow\sigma'` and $`Q_1(\sigma')`. The second implication gives $`Q(\sigma')`.
6. *Total while.* Let $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`. For every $`j\in\mathbb N`, the premise hypothesis is $`V_{\mathrm{tot}}(H_j):\ \forall\sigma'',\ \bigl(P(\sigma'')\land B(b,\sigma'')=\mathsf{true}\land\mu(\sigma'')=j\bigr)\Rightarrow\exists\sigma''',\ \bigl(\sigma''\vdash c_1\Downarrow\sigma'''\land P(\sigma''')\land\mu(\sigma''')<j\bigr)`. Define $`L(j)\coloneqq\forall\sigma,\ \bigl(P(\sigma)\land\mu(\sigma)=j\bigr)\Rightarrow\exists\sigma',\ \bigl(\sigma\vdash W\Downarrow\sigma'\land P(\sigma')\land B(b,\sigma')=\mathsf{false}\bigr)`. We prove $`L(j)` for all $`j` by strong induction: assume $`L(j')` for all $`j'<j`, and fix $`\sigma` with $`P(\sigma)` and $`\mu(\sigma)=j`.
   * *6a (Guard false).* The loop exit rule gives $`\sigma\vdash W\Downarrow\sigma`. Take $`\sigma'=\sigma`.
   * *6b (Guard true).* $`V_{\mathrm{tot}}(H_j)`, for this same $`j`, gives $`\sigma_1` with $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`, $`P(\sigma_1)` and $`\mu(\sigma_1)<j`.
   * *6c (Inner induction hypothesis).* Let $`j'=\mu(\sigma_1)<j`. The hypothesis $`L(j')`, applied _at $`\sigma_1`_, gives $`\sigma'` with $`D_2:\sigma_1\vdash W\Downarrow\sigma'`, $`P(\sigma')` and $`B(b,\sigma')=\mathsf{false}`.
   * *6d (Loop iteration).* The loop iteration rule, with side condition $`B(b,\sigma)=\mathsf{true}` and premises $`D_1` and $`D_2`, gives $`\sigma\vdash W\Downarrow\sigma'`.
   * *6e (Conclusion).* For an arbitrary $`\sigma` with $`P(\sigma)`, apply $`L(\mu(\sigma))`.

Every rule preserves $`V_{\mathrm{tot}}`, so $`V_{\mathrm{tot}}(H)` holds for every derivation $`H`. $`\square`

:::disclosure
Lean 4 formalization · totalHoareSound

```signature
theorem PLBook.IMP.totalHoareSound
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (derivation : PLBook.IMP.TotalHoare P c Q) :
    PLBook.IMP.TotalValid P c Q
```

Inducts on the `TotalHoare` derivation, constructing big-step derivations with `.cexec_skip`, `.cexec_assign`, `.cexec_seq`, `ifTrue`/`ifFalse`, and delegating the `loop` case to the private helper `totalLoopValid`, which uses `Nat.strongRecOn` generalizing the state `s`. [View full proof in Hoare.lean](lean/Hoare.html#totalHoareSound)
:::

*Where each condition of the rule is used.*

* There is no separate base case: when $`j=0`, step 6b cannot occur because it would produce a natural number below $`0`.
* Step 6b needs a _total_ premise: a partial premise would not supply $`\sigma_1` (Exercise 12.4).
* Step 6c needs _strict_ decrease: $`L(j)` itself is not among the induction hypotheses (Exercise 12.3).

*Concrete trace.* Run $`W_{\mathrm{dec}}` from $`x=3`. Step 6b executes $`x:=x-1`, giving $`D_1` that ends with $`x=2`. Step 6c applies $`L(2)` at that state, giving $`D_2`. Step 6d joins $`D_1` and $`D_2` by the iteration rule. $`L(2)` in turn uses $`L(1)`, which uses $`L(0)`, where the guard is false and the exit rule ends the derivation.

*Corollary 12.8.* $`\models_{\mathrm{tot}}\{0\le x\}\,W_{\mathrm{dec}}\,\{x=0\}`. Since $`\{0\le x\}\,W_{\mathrm{skip}}\,\{x=0\}` is not valid for total correctness (Example 12.2), it has no $`\vdash_{\mathrm{tot}}` derivation, whatever variant one tries.

*Proof.* The first claim follows from Example 12.5 (line 4) and Theorem 12.7. The second is the contrapositive of Theorem 12.7. $`\square`

# Weakest preconditions: wp and wlp
%%%
tag := "ch12-s6"
%%%

1. Set the postcondition to `false` and run `while true do skip`.
2. The loop keeps running in every initial state. Look for a final state that violates the postcondition: there is no final state to test.
3. The partial-correctness condition `wlp` holds vacuously in every initial state. The total-correctness condition `wp` fails in every initial state because it also requires termination.

A derivation proves _some_ precondition. A verification tool needs the _best_ one: the precondition implied by every other. We already used the partial-correctness version $`\mathrm{wlp}` in [Chapter 10, §10.6](chapter-10/index.html#ch10-s6) and [Chapter 11, §11.5](chapter-11/index.html#ch11-s5); we now place it beside its total-correctness counterpart.

*Definition 12.9 (Weakest precondition and weakest liberal precondition).* For a command $`c` and an assertion $`Q`, define the *weakest liberal precondition* $`\mathrm{wlp}(c,Q)` ([Chapter 10, Definition 10.14](chapter-10/index.html#ch10-s6)) and the *weakest precondition* $`\mathrm{wp}(c,Q)` by

$$`\mathrm{wlp}(c,Q)(\sigma)\coloneqq\forall\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma'),\qquad
\mathrm{wp}(c,Q)(\sigma)\coloneqq\exists\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\land Q(\sigma').`

$`\mathrm{wlp}` allows nontermination; $`\mathrm{wp}` requires termination. Both are semantic definitions read off the big-step relation, not syntactic formulas.

*Lemma 12.10 (Characterization).* For all assertions $`P,Q` and every command $`c`:

1. $`\models\{P\}\,c\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow\mathrm{wlp}(c,Q)(\sigma)`;
2. $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow\mathrm{wp}(c,Q)(\sigma)`.

*Proof strategy.* Unfold the definitions: both statements are rearrangements of quantifiers.

*Proof.*

1. Part 1 is [Chapter 10, Theorem 10.15](chapter-10/index.html#ch10-s6): currying $`P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma')` and moving $`\forall\sigma'` past $`P(\sigma)` gives the right side.
2. Part 2 is Definition 12.1 with the existential named $`\mathrm{wp}(c,Q)(\sigma)`. $`\square`

:::disclosure
Lean 4 formalization · validIffWlp & totalValidIffWp

```signature
theorem PLBook.IMP.validIffWlp
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.com) :
    PLBook.IMP.Valid P c Q ↔ ∀ s, P s → PLBook.IMP.wlp c Q s
```

```signature
theorem PLBook.IMP.totalValidIffWp
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.com) :
    PLBook.IMP.TotalValid P c Q ↔ ∀ s, P s → PLBook.IMP.wp c Q s
```

`validIffWlp` rearranges binders; `totalValidIffWp` holds by definitional equality (`Iff.rfl`). [View full proof in Hoare.lean](lean/Hoare.html#totalValidIffWp)
:::

In particular, $`\mathrm{wp}(c,Q)` and $`\mathrm{wlp}(c,Q)` are themselves valid preconditions, and they are the weakest such. [Chapter 10, Lemma 10.11](chapter-10/index.html#ch10-s4) is the case $`c=(x:=e)` of part 1.

*Lemma 12.11 (wp versus wlp in IMP).* For every command $`c`, assertion $`Q` and state $`\sigma`:

$$`\mathrm{wp}(c,Q)(\sigma)\iff\mathrm{wlp}(c,Q)(\sigma)\land\exists\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'.`

That is, $`\mathrm{wp}=\mathrm{wlp}\wedge\text{termination}`. In particular, $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}` implies $`\models\{P\}\,c\,\{Q\}`.

*Proof.*

1. ($`\Rightarrow`) Let $`\sigma'` witness $`\mathrm{wp}(c,Q)(\sigma)`. Termination holds with witness $`\sigma'`. For $`\mathrm{wlp}`, let $`\sigma\vdash c\Downarrow\sigma''`. [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2) (determinacy) gives $`\sigma''=\sigma'`, so $`Q(\sigma'')`.
2. ($`\Leftarrow`) Termination gives some $`\sigma'` with $`\sigma\vdash c\Downarrow\sigma'`. Applying $`\mathrm{wlp}` to this execution gives $`Q(\sigma')`.
3. For the second claim, combine part ($`\Rightarrow`) with Lemma 12.10. $`\square`

:::disclosure
Lean 4 formalization · `wpIffWlpAndTerm`, `totalValid_valid`

```signature
theorem PLBook.IMP.wpIffWlpAndTerm
    (c : PLBook.IMP.com) (Q : PLBook.IMP.Assertion) (s : PLBook.IMP.store) :
    PLBook.IMP.wp c Q s ↔ PLBook.IMP.wlp c Q s ∧ ∃ t, PLBook.IMP.cexec s c t
```

```signature
theorem PLBook.IMP.totalValid_valid
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (h : PLBook.IMP.TotalValid P c Q) :
    PLBook.IMP.Valid P c Q
```

Both use `PLBook.IMP.deterministic` (Chapter 3, Theorem 3.7) to equate the terminating witness `t` with any other final state `t'`. [View full proof in Hoare.lean](lean/Hoare.html#totalValid_valid)
:::

Step 1 is the only place that uses determinacy. Exercise 12.1 asks you to break it with a nondeterministic command.

*Table 12.3 (wlp versus wp).*

:::table +header
*
  * Aspect
  * $`\mathrm{wlp}(c,Q)`
  * $`\mathrm{wp}(c,Q)`
*
  * Quantifier
  * $`\forall` final states
  * $`\exists` final state (unique in IMP)
*
  * $`\mathsf{while\ true\ do\ skip}`, any $`Q`
  * everywhere true
  * everywhere false
*
  * Matches
  * partial validity
  * total validity
*
  * Loop clause
  * greatest fixed point of the unfolding
  * least fixed point / iteration count
:::

*Example 12.12 (Equations).* Both transformers satisfy the same equations on loop-free commands. With $`T` standing for $`\mathrm{wp}` or $`\mathrm{wlp}`:

* $`T(\mathsf{skip},Q)=Q`;
* $`T(x:=e,Q)=Q[e/x]`;
* $`T(c_1;c_2,Q)=T(c_1,T(c_2,Q))`;
* $`T(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,Q)=(\mathrm T_b\wedge T(c_1,Q))\vee(\mathrm F_b\wedge T(c_2,Q))`.

Each equation follows from inversion of the corresponding big-step rule ([Chapter 3, Lemma 3.3](chapter-03/index.html#ch03-inversion)); for $`\mathrm{wlp}` these are [Chapter 10, Theorem 10.18](chapter-10/index.html#ch10-s6).

For $`W=\mathsf{while}\ b\ \mathsf{do}\ c`, both satisfy the unfolding equation

$$`T(W,Q)=(\mathrm F_b\wedge Q)\vee\bigl(\mathrm T_b\wedge T(c,T(W,Q))\bigr),`

which mirrors $`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}` ([Chapter 6, Theorem 6.7](chapter-06/index.html#ch06-s2); compare [Chapter 11, Lemma 11.7](chapter-11/index.html#ch11-s5)). This equation does not determine the transformer:

* $`\mathrm{wp}(W,Q)` is the _least_ solution, characterized by “the loop terminates within $`k` iterations for some $`k`”—the same finite-approximation idea as [Chapter 8, Definition 8.3 and Theorem 8.13](chapter-08/index.html#ch08-s2).
* $`\mathrm{wlp}(W,Q)` is the _greatest_ solution.

For $`\mathsf{while\ true\ do\ skip}` the equation reads $`X=X`: the least solution is false and the greatest is true, matching Table 12.3. These fixed-point characterizations are stated here for orientation and checked in Exercise 12.6 for the $`\mathsf{true}`-guard loop.

# Soundness and relative completeness
%%%
tag := "ch12-s7"
%%%

*Table 12.4 (Soundness versus completeness).*

:::table +header
*
  * Aspect
  * Soundness
  * Completeness
*
  * Direction
  * $`\vdash\ \Longrightarrow\ \models`
  * $`\models\ \Longrightarrow\ \vdash`
*
  * Meaning
  * the rules never prove a false triple
  * every valid triple has a derivation
*
  * Proof idea
  * induction on derivations
  * structural induction on $`c`, using $`\mathrm{wlp}/\mathrm{wp}` as preconditions
*
  * This book
  * [Theorem 11.6](chapter-11/index.html#ch11-s4), Theorem 12.7
  * Theorem 12.13 below (stated; proof sketched)
*
  * Caveat
  * none
  * holds only _relative_ to the assertion language and oracle for implications
:::

*Theorem 12.13 (Completeness for semantic assertions).* In the systems of [Chapter 11, Definition 11.4](chapter-11/index.html#ch11-s3) and Definition 12.4, where assertions are arbitrary predicates on states:

1. if $`\models\{P\}\,c\,\{Q\}` then $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`;
2. if $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}` then $`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}`.

*Proof strategy (sketch).* Show $`\vdash_{\mathrm H}\{\mathrm{wlp}(c,Q)\}\,c\,\{Q\}`, respectively $`\vdash_{\mathrm{tot}}\{\mathrm{wp}(c,Q)\}\,c\,\{Q\}`, by structural induction on $`c`, generalizing over $`Q`. Then finish with the consequence rule and Lemma 12.10.

1. *Skip, assignment, sequence, conditional:* use the equations of Example 12.12.
2. *Partial while:* use the invariant $`I=\mathrm{wlp}(W,Q)`. The unfolding equation ([Chapter 11, Lemma 11.7](chapter-11/index.html#ch11-s5)) shows that $`I\wedge\mathrm T_b` implies $`\mathrm{wlp}(c,I)` and $`I\wedge\mathrm F_b` implies $`Q`.
3. *Total while:* use the invariant $`I=\mathrm{wp}(W,Q)` and the variant $`\mu(\sigma)` equal to the number of iterations of $`W` from $`\sigma` when $`I(\sigma)` holds, and $`0` otherwise. This number is well defined because executions are unique ([Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2)). One body execution from a state with a true guard lowers it by exactly one. Nipkow and Klein carry out this argument in _Concrete Semantics_, §12.5 (Lemma 12.14 and Theorem 12.15). $`\square`

*Relative completeness (Cook).* The completeness above is cheap because every predicate counts as an assertion and every true implication is usable by the consequence rule. Now suppose assertions are formulas of first-order arithmetic. Two facts then matter:

* The implications fed to the consequence rule may be true but unprovable: Gödel’s incompleteness theorem rules out any complete proof system for them.
* One needs $`\mathrm{wlp}(c,Q)` to be _expressible_ by a formula.

*Theorem 12.14 (Cook, relative completeness, statement only).* Suppose the assertion language is _expressive_ for the programming language, meaning that $`\mathrm{wlp}(c,Q)` is definable for every $`c` and every definable $`Q`, as holds for first-order arithmetic over the integers and IMP. Then every valid partial-correctness triple is derivable in Hoare logic _if_ all valid assertion implications are available as axioms.

Completeness is thus _relative_ to an oracle for the assertion theory. This book proves only soundness; Theorem 12.14 is stated so that the soundness/completeness contrast is exact.

# Scope, counterexamples, and bridge
%%%
tag := "ch12-s8"
%%%

* *Variants into $`\mathbb N` suffice for IMP but can be inconvenient.* Some loops are naturally measured by pairs ordered lexicographically. Any *well-founded relation* works, with the same proof and strong induction replaced by well-founded induction (see Further reading).
* *Determinacy is load-bearing.* It is needed in Exercise 12.1, in Lemma 12.11 and in the completeness variant of Theorem 12.13. With `choose`, total correctness needs “all runs terminate,” and the existential definition is wrong.
* *Weakening the rule breaks soundness.* Replace $`<` by $`\le`, or replace the total premise by a partial one, and soundness fails (Exercises 12.3–12.4).
* *Bridge.* Part 1 now has three semantics: operational ([Chapters 2–6](chapter-02/index.html)), denotational ([Chapters 7–9](chapter-07/index.html)), and axiomatic ([Chapters 10–12](chapter-10/index.html)). Each comes with a theorem connecting it to the big-step relation. [Chapter 13](chapter-13/index.html) assembles these correspondences, and [Appendix A.1–A.7](appendix-a1/index.html) turn them into compiler and analysis correctness.

# Exercises
%%%
tag := "ch12-s9"
number := false
%%%

*12.1.* Prove directly that $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}` implies $`\models\{P\}\,c\,\{Q\}`, and mark the step that uses [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2). Then add the command `choose c or d` ([Chapter 3, Exercise 3.2](chapter-03/index.html#ch03-s4)), and give assertions $`P,Q` and a command for which the first triple holds and the second fails.

*12.2.* Take the summation program of [Chapter 11, §11.1](chapter-11/index.html#ch11-s1), the invariant $`J` ([Example 11.3](chapter-11/index.html#ch11-s2)), and the variant $`\mu(\sigma)=\max(\sigma(n)-\sigma(i),0)`. Fix an arbitrary $`j` and add $`(\mu=j)` to the body’s precondition. Redo lines 1–5 of [Example 11.5](chapter-11/index.html#ch11-s3) for $`\vdash_{\mathrm{tot}}`, with $`J\wedge(\mu<j)` as the body’s postcondition. Which implication is new, and what does Theorem 12.7 conclude?

*12.3.* Replace $`(\mu<j)` by $`(\mu\le j)` in the total while rule. Find an assertion $`P`, a variant and a loop for which the weakened premise is derivable for every $`j` but the conclusion is not valid for total correctness, and name the step of Theorem 12.7 that fails.

*12.4.* Keep $`(\mu<j)` but replace $`\vdash_{\mathrm{tot}}` in the premise of the total while rule by $`\vdash_{\mathrm H}` of [Chapter 11](chapter-11/index.html#ch11-s3). Recall from §12.1 that partial triples can hold vacuously. Separately check (a) that the premise is derivable for every $`j`, and (b) that the conclusion is not valid for total correctness. Which step of Theorem 12.7 fails?

*12.5.* For $`W_2` of Example 12.6 with $`P_2(\sigma)` and $`\mu_2(\sigma)=k`, show that _every_ execution derivation of $`W_2` from $`\sigma` uses the loop iteration rule exactly $`k` times. Note the change of viewpoint: you now inspect the last rule of a _given_ derivation instead of building one. Which facts beyond the premise of the total while rule do you need?

*12.6.* Let $`W_0=\mathsf{while\ true\ do\ skip}`. Compute $`\mathrm{wp}(W_0,Q)` and $`\mathrm{wlp}(W_0,Q)` directly from Definition 12.9, and verify Lemma 12.11.

*12.7.* Prove the sequence equation $`\mathrm{wp}(c_1;c_2,Q)=\mathrm{wp}(c_1,\mathrm{wp}(c_2,Q))` using sequence inversion ([Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3)).

*12.8.* Let $`x,y` be distinct names and $`W_g=\mathsf{while}\ (0<x\land0<y)\ \mathsf{do}\ \bigl(\mathsf{if}\ y\le x\ \mathsf{then}\ x:=x-y\ \mathsf{else}\ y:=y-x\bigr)`. Find a variant and prove $`\models_{\mathrm{tot}}\{0\le x\land0\le y\}\,W_g\,\{x=0\lor y=0\}`. Does your variant count iterations exactly?

::::proofExercise
Prove termination in the total while rule of Theorem 12.7 by strong induction on the variant value $`j`. When the guard is true, explain which premise supplies the next state $`\sigma_1` and why the induction hypothesis $`L(j')` applies there.

:::disclosure
Proof outline

Outer induction on the derivation $`H` of $`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}` proves $`V_{\mathrm{tot}}(H)\coloneqq\forall\sigma,\ P(\sigma)\Rightarrow\exists\sigma',\ (\sigma\vdash c\Downarrow\sigma'\land Q(\sigma'))`; each rule builds an execution with A.5 from the executions its premises supply. In the total while case, a nested strong induction on $`j\in\mathbb N` proves $`L(j)\coloneqq\forall\sigma,\ (P(\sigma)\land\mu(\sigma)=j)\Rightarrow\exists\sigma',\ (\sigma\vdash W\Downarrow\sigma'\land P(\sigma')\land B(b,\sigma')=\mathsf{false})`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch12-s10"
number := false
%%%

*Definitions · 10 minutes.* Trace $`W_2` from $`x=1,y=2` and record $`\mu_2` at each loop test; record $`\max(\sigma(x),0)` alongside it and find where it fails to decrease. Put Definition 12.1 next to [Chapter 10, Definition 10.5](chapter-10/index.html#ch10-s3) (Table 12.1) and circle the quantifier that changed.

*Joint proof · 30 minutes.* Write $`V_{\mathrm{tot}}(H)` and Table 12.2. Go briefly through the sequence and conditional cases, naming the rule of A.5 that builds the execution in each. Then present the total while case in full: $`V_{\mathrm{tot}}(H_j)`, $`L(j)` with its inner quantifier on $`\sigma`, step 6a, and steps 6b–6d, justifying where $`D_1` and $`D_2` come from. Finish by proving Lemma 12.11 and marking the step that uses determinacy.

*Proof review · 20 minutes.* Weaken each termination condition of the total while rule as in Exercises 12.3 and 12.4 and locate the step of Theorem 12.7 that fails. Compare $`\mathrm{wlp}` and $`\mathrm{wp}` in Table 12.3 using Exercise 12.6, and review Table 12.4.

*Facilitator’s hint.* A partial triple can be valid for a body with no final state. Ask where step 6b obtains $`\sigma_1`, and then ask why step 6c applies $`L(j')` at $`\sigma_1` rather than $`\sigma`.

# Solutions and Further Reading
%%%
tag := "ch12-s11"
number := false
%%%

*12.1.* Assume $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`, $`P(\sigma)` and $`\sigma\vdash c\Downarrow\sigma''`. Total correctness gives $`\sigma'` with $`\sigma\vdash c\Downarrow\sigma'` and $`Q(\sigma')`. [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2) gives $`\sigma'=\sigma''`, so $`Q(\sigma'')`. For the choice command take $`c=(\mathsf{choose}\ x:=0\ \mathsf{or}\ x:=1)`, $`P=\mathsf{true}` and $`Q=(x=0)`. From every state one choice ends with $`x=0`, so the total triple holds; the other ends with $`x=1`, so the partial triple fails because $`\sigma'=\sigma''` has no counterpart.

*12.2.* Line 1 becomes $`\vdash_{\mathrm{tot}}\{(J\wedge(\mu<j))[(a+i)/a]\}\ a:=a+i\ \{J\wedge(\mu<j)\}`, and lines 2–3 change likewise. Line 4’s consequence step must also show that $`J(\sigma)`, $`\sigma(i)<\sigma(n)` and $`\max(\sigma(n)-\sigma(i),0)=j` imply $`\max(\sigma(n)-\sigma(i)-1,0)<j`, which holds because $`j=\sigma(n)-\sigma(i)\ge1`. The total while rule replaces line 5, and lines 6–11 stay the same with $`\vdash_{\mathrm{tot}}`. Theorem 12.7 then concludes that from every state with $`\sigma(n)\ge0` the summation program terminates with $`2a=n(n+1)`.

*12.3.* Take $`W_0=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`, $`P=\mathsf{true}`, and $`\mu(\sigma)=0`. For each $`j`, H-skip and H-cons give the weakened premise because $`\mu(\sigma)=j` implies $`\mu(\sigma)\le j`. The weakened rule derives $`\vdash_{\mathrm{tot}}\{P\}\,W_0\,\{P\wedge\mathrm{F}_{\mathsf{true}}\}`, which is not totally valid since $`W_0` has no terminating execution ([Chapter 2, §2.4](chapter-02/index.html#ch02-s4)). Step 6c fails: $`\sigma_1=\sigma` has $`\mu(\sigma_1)=j`, and $`L(j)` is not among $`\forall j'<j,\ L(j')`.

*12.4.* Take $`W=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ W_0` with $`W_0` as in 12.3, $`P=\mathsf{true}` and $`\mu(\sigma)=0`. (a) By [Chapter 11, Exercise 11.4](chapter-11/index.html#ch11-s9), $`\vdash_{\mathrm H}\{P\wedge\mathrm{T}_{\mathsf{true}}\wedge(\mu=j)\}\,W_0\,\{P\wedge(\mu<j)\}` for every $`j`. (b) $`W` has no terminating execution because its guard is always true and $`W_0` has no terminating execution. Step 6b fails: a partial-correctness premise does not produce $`\sigma_1`.

*12.5.* Induct on $`k`. If $`k=0`, $`P_2` gives $`\sigma(x)=\sigma(y)=0`, so the guard is false and only the loop exit rule applies ($`0` iterations). If $`k>0`, $`P_2` makes one counter positive, so the guard is true and the last rule is loop iteration; inverting the body with [Chapter 3, Lemma 3.4](chapter-03/index.html#ch03-inversion) gives $`\sigma_1` with $`P_2(\sigma_1)` and $`\mu_2(\sigma_1)=k-1`. The induction hypothesis gives $`k-1` iterations in the loop premise, hence $`k` in all. Two facts go beyond the rule’s premise: $`\mu_2` drops by _exactly_ one, and the guard is true whenever $`P_2` holds and $`\mu_2>0`.

*12.6.* Because $`W_0` has no terminating execution from any state $`\sigma`, $`\mathrm{wp}(W_0,Q)(\sigma)` is false everywhere (no witness $`\sigma'`), while $`\mathrm{wlp}(W_0,Q)(\sigma)` is true everywhere (vacuously). The termination conjunct $`\exists\sigma',\ \sigma\vdash W_0\Downarrow\sigma'` is false, so both sides of Lemma 12.11 are false.

*12.7.* By Definition 12.9, $`\mathrm{wp}(c_1;c_2,Q)(\sigma)` holds iff there exists $`\sigma'` with $`\sigma\vdash c_1;c_2\Downarrow\sigma'` and $`Q(\sigma')`. By [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3), this holds iff there exist $`\sigma_1,\sigma'` with $`\sigma\vdash c_1\Downarrow\sigma_1`, $`\sigma_1\vdash c_2\Downarrow\sigma'` and $`Q(\sigma')`, which is $`\exists\sigma_1,\ \sigma\vdash c_1\Downarrow\sigma_1\land\mathrm{wp}(c_2,Q)(\sigma_1)`, that is, $`\mathrm{wp}(c_1,\mathrm{wp}(c_2,Q))(\sigma)`.

*12.8.* Take $`P_g\coloneqq(0\le x\land0\le y)` and $`\mu_g(\sigma)=\max(\sigma(x),0)+\max(\sigma(y),0)`. When $`0<\sigma(x)` and $`0<\sigma(y)`, the body subtracts the smaller positive value from the larger, keeping both non-negative and lowering $`\mu_g` by a positive amount. At exit $`x\le0\lor y\le0`, which with $`P_g` gives $`x=0\lor y=0`. Theorem 12.7 yields total validity. The variant does not count iterations exactly: from $`(3,3)` one iteration reaches $`(0,3)` and stops, while $`\mu_g` falls from $`6` to $`3`.

*Further reading · Well-founded orders.* Strong induction on $`\mathbb N` is one case of induction on a *well-founded relation*, a relation with no infinite descending chain. Lexicographic order on pairs of natural numbers allows the second coordinate to grow when the first strictly decreases (for example, changing the first branch of $`W_2` to $`x:=x-1;\ y:=y+1`, which also admits the natural-number variant $`2x+y`). Theorem 12.7 goes through with well-founded induction in place of strong induction.

*Further reading · Relational rules, completeness and wp calculus.* Nipkow and Klein, _Concrete Semantics_, §12.5, state their defining total while rule with a relation $`\rho` between states and natural numbers, derive the function-variant rule, and prove soundness (Lemma 12.13) and completeness (Lemma 12.14, Theorem 12.15). For Cook’s relative completeness and expressiveness, see S. A. Cook, “Soundness and completeness of an axiom system for program verification,” _SIAM J. Comput._ 7(1), 1978, and Winskel, _The Formal Semantics of Programming Languages_, ch. 7. For the $`\mathrm{wp}` calculus, see E. W. Dijkstra, _A Discipline of Programming_. [Concrete Semantics, §12.5](https://concrete-semantics.org/concrete-semantics.pdf#page=222)

# Sources and Formalization
%%%
tag := "ch12-notes"
number := false
%%%

Validity for total correctness, the total while rule with a variant, and soundness follow Nipkow and Klein, _Concrete Semantics_, §12.5 (adapted to the execution relation of [A.5](imp-card/index.html#imp-a5)). Weakest preconditions follow Dijkstra and _Concrete Semantics_, §§12.3 and 12.5. [Concrete Semantics, §12.5, pp. 212–214](https://concrete-semantics.org/concrete-semantics.pdf#page=222)

* *Theorem 12.7.* Corresponds to CS Lemma 12.13. Lean: [`totalHoareSound`](lean/Hoare.html#totalHoareSound) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 12.8.* Formulated in this book. Paper proof only (§12.5).
* *Lemma 12.10.* Formulated in this book; part 1 corresponds to CS Fact 12.3. Lean: [`validIffWlp`](lean/Hoare.html#validIffWlp), [`totalValidIffWp`](lean/Hoare.html#totalValidIffWp) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 12.11.* Formulated in this book. Lean: [`wpIffWlpAndTerm`](lean/Hoare.html#wpIffWlpAndTerm), [`totalValid_valid`](lean/Hoare.html#totalValid_valid) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 12.13.* Source: CS Theorems 12.5 and 12.15. Paper proof only (§12.7, proof sketch).
* *Theorem 12.14.* Source: Cook (1978), _SIAM J. Comput._ 7(1). Paper proof only (§12.7, statement only; no proof in this book).
