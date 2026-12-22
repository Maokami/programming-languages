import PLBook.Disclosure
import PLBook.IMP.Hoare

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Hoare Triples, Assignment, and Weakest Preconditions" =>
%%%
tag := "ch10"
file := "chapter-10"
%%%

:::chapterGuide
*In this chapter.* Part 1 · axiomatic semantics, first of three chapters ([Chapters 10–12](chapter-10/index.html)), following operational semantics (big-step, [Chapter 2](chapter-02/index.html); small-step, [Chapters 4–5](chapter-04/index.html)) and denotational semantics ([Chapters 7–9](chapter-07/index.html)).

*Limit of Chapter 9.* [Chapter 9](chapter-09/index.html) proved that the denotational and operational meanings of a command agree, yet both still answer only a forward question: _given_ an initial state, what is the outcome?

*Next.* This chapter asks the backward question for loop-free commands via substitution and weakest liberal preconditions; [Chapter 11](chapter-11/index.html) adds loops (invariants, the Hoare proof system, and verification-condition generation), and [Chapter 12](chapter-12/index.html) adds termination.
:::

*Lean 4* · [Hoare.lean](lean/Hoare.html) (14 declarations)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [assertion](glossary/index.html#term-assertion)
  * $`P,Q`
  * A statement that can be tested at a state.
  * [Chapter 10](chapter-10/index.html#ch10-s3)
*
  * [Hoare triple](glossary/index.html#term-hoare-triple)
  * $`\{P\}\,c\,\{Q\}`
  * \{P\} c \{Q\}: precondition, command, postcondition.
  * [Chapter 10](chapter-10/index.html#ch10-s3)
*
  * [substituted assertion](glossary/index.html#term-substituted-assertion)
  * $`Q[e/x]`
  * Tests whether the assignment’s update would make the postcondition true.
  * [Chapter 10](chapter-10/index.html#ch10-s4)
*
  * [partial correctness](glossary/index.html#term-partial-correctness)
  * —
  * Every terminating run from a state satisfying the precondition satisfies the postcondition.
  * [Chapter 10](chapter-10/index.html#ch10-s3)
*
  * [weakest liberal precondition](glossary/index.html#term-weakest-liberal-precondition)
  * $`\mathrm{wlp}(c,Q)`
  * All starting states from which every terminating run satisfies the postcondition.
  * [Chapter 10](chapter-10/index.html#ch10-s6)
:::

# Motivation: from results to requirements
%%%
tag := "ch10-s1"
%%%

A command increases $`x` by 3, and afterwards $`x` must equal 8. Which initial states are acceptable? Exactly those with $`x=5`. We find this answer by replacing $`x` with $`x+3` in the requirement, which gives $`x+3=8`.

In the earlier chapters we were given an initial state and computed the result of a command. Now we are given a _requirement on the result_ and look for the initial states that guarantee it. A compiler engineer meets this question whenever an optimization needs a fact that must hold _before_ a code fragment so that a property holds _after_ it.

This chapter does four things.

1. §10.2 defines substitution in expressions and proves that substitution agrees with state update (Lemma 10.3).
2. §10.3 defines assertions and Hoare triples, the basic objects of axiomatic semantics.
3. §§10.4–10.5 prove that the precondition of an assignment is obtained by substitution, and show how to chain such triples through a sequence.
4. §10.6 introduces the *weakest liberal precondition* $`\mathrm{wlp}(c,Q)`. It gives calculation rules for skip, assignment, sequencing and conditionals, and proves that a triple $`\{P\}\,c\,\{Q\}` is valid exactly when $`P` implies $`\mathrm{wlp}(c,Q)`.

# Substitution
%%%
tag := "ch10-s2"
%%%

An assignment $`x:=e` changes the value of $`x` and nothing else. A later expression that reads $`x` sees the value of $`e` computed in the _earlier_ state. Substitution expresses this fact in syntax.

*Definition 10.1 (Substitution).* For arithmetic expressions $`a,e` and a variable name $`x`, the expression $`a[e/x]` (“$`a` with $`e` for $`x`”) is defined by structural recursion on $`a`:

$$`\begin{aligned}
n[e/x]&=n, & y[e/x]&=\begin{cases}e & y=x\\ y & y\neq x\end{cases}\\
(a_1+a_2)[e/x]&=a_1[e/x]+a_2[e/x], & (a_1-a_2)[e/x]&=a_1[e/x]-a_2[e/x].
\end{aligned}`

The replacement happens once. Occurrences of $`x` inside the inserted copy of $`e` are not replaced again. For example, $`x[(x+1)/x]` is $`x+1`, not $`(x+1)+1`. Substitution is a purely syntactic operation, and no state is involved in it.

*Example 10.2.* Substitute $`x+1` for $`x` in $`x+x`. The result is the expression $`(x+1)+(x+1)`. If $`\sigma(x)=2`, its value is 6. Now take the other route: update first, then evaluate the _original_ expression. The updated state $`\sigma[x\mapsto3]` stores $`3=\mathrm{eval}(x+1,\sigma)`, and $`x+x` evaluates there to 6 as well. Both routes give the same value.

*Lemma 10.3 (Substitution lemma).* For all expressions $`a,e`, every name $`x` and every state $`\sigma`,

$$`\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}\bigl(a,\,\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\bigr).`

*Proof strategy.* Both sides are defined by structural recursion on $`a`, so we use structural induction on $`a`. The quantities $`e`, $`x` and $`\sigma` can stay fixed, because every recursive call of $`\mathrm{eval}` uses the same state. Only the variable case looks at the state update.

*Proof.* Fix $`e,x,\sigma` and put $`\sigma''=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. The induction property is $`L(a)\coloneqq\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a,\sigma'')`.

1. *Literal.* $`n[e/x]=n`, and both sides equal $`n`.
2. *Variable $`x`.* By Definition 10.1, $`x[e/x]=e`, so the left side is $`\mathrm{eval}(e,\sigma)`. The right side is $`\sigma''(x)`, and the update stores $`\mathrm{eval}(e,\sigma)` at $`x` ([A.2](imp-card/index.html#imp-a2)).
3. *Variable $`y\neq x`.* $`y[e/x]=y`, so the left side is $`\sigma(y)`. The right side is $`\sigma''(y)=\sigma(y)`, because the update changes only $`x`.
4. *Addition $`a_1+a_2`.* The induction hypotheses $`L(a_1)` and $`L(a_2)` give $`\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a_1[e/x],\sigma)+\mathrm{eval}(a_2[e/x],\sigma)=\mathrm{eval}(a_1,\sigma'')+\mathrm{eval}(a_2,\sigma'')=\mathrm{eval}(a,\sigma'')`. In Example 10.2 both children are $`x`, so step 2 is used twice: in each summand, the value 3 of $`x+1` in the original state replaces the value 3 of $`x` in the updated state.
5. *Subtraction.* This is the same chain with $`-` in place of $`+`. $`\square`

:::disclosure
Lean 4 formalization · evalSubst

```signature
theorem PLBook.IMP.evalSubst
    (a e : PLBook.IMP.aexp) (x : PLBook.IMP.ident) (s : PLBook.IMP.store) :
    PLBook.IMP.aeval s (PLBook.IMP.substExpr x e a) =
      PLBook.IMP.aeval (PLBook.IMP.update x (PLBook.IMP.aeval s e) s) a
```

Proved by structural induction on `a`, splitting on `x == y` in the variable case and rewriting with the two induction hypotheses on binary nodes. [View full proof in Hoare.lean](lean/Hoare.html#evalSubst)
:::

# Assertions and Hoare triples
%%%
tag := "ch10-s3"
%%%

Let $`x,y` be distinct names. Does `x := x + 1` turn every state satisfying $`x\le y` into a state satisfying $`x\le y`? No. From $`x=y=0` the final state has $`x=1`, $`y=0`. If we require $`x<y` at the start instead, then by [Chapter 3, Lemma 3.4](chapter-03/index.html#ch03-inversion) (assignment result) the final state $`\sigma'` has $`\sigma'(x)=\sigma(x)+1\le\sigma(y)=\sigma'(y)`. This kind of reasoning needs a precise vocabulary.

*Definition 10.4 (Assertion; assertion written with expressions).* An *assertion* is a statement $`P(\sigma)` about a state that is true or false at each $`\sigma\in\Sigma`. Two assertions are equal when they hold at the same states. Assertions are mathematics, not program syntax, so they may use multiplication, quantifiers over integers and fixed integers. Let $`a_1,\dots,a_j` be expressions and let $`\varphi` be a statement about $`j` integers that mentions no names. The assertion *written* $`\varphi(a_1,\dots,a_j)` holds at $`\sigma` when $`\varphi(\mathrm{eval}(a_1,\sigma),\dots,\mathrm{eval}(a_j,\sigma))` is true. For example, $`x\le y` is $`\varphi(x,y)` with $`\varphi(n_1,n_2)\coloneqq n_1\le n_2`.

*Definition 10.5 (Hoare triple; validity; partial correctness).* For assertions $`P,Q` and a command $`c`, the *Hoare triple* $`\{P\}\,c\,\{Q\}` has *precondition* $`P` and *postcondition* $`Q`. It is a *valid triple*, written $`\models\{P\}\,c\,\{Q\}`, when

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

This notion of validity is *partial correctness*, because it constrains only terminating executions.

In *axiomatic semantics* we describe a command by the triples that hold for it. Table 10.1 shows how the same command reads in all three branches of semantics.

*Example 10.6 (Four readings of one command).* Let $`c=(x:=x+1)`, $`\sigma(x)=3` and $`\sigma'=\sigma[x\mapsto4]`.

*Table 10.1 (One command, three branches of semantics).*

:::table +header
*
  * Branch
  * Judgment
  * What it records
*
  * Operational, big-step ([Chapter 2](chapter-02/index.html))
  * $`\sigma\vdash c\Downarrow\sigma'`
  * the whole final state
*
  * Operational, small-step ([Chapter 4](chapter-04/index.html))
  * $`\langle c,\sigma\rangle\to\langle\mathsf{skip},\sigma'\rangle`
  * one transition
*
  * Denotational ([Chapter 7](chapter-07/index.html))
  * $`f_c(\rho)=\rho[x\mapsto\rho(x)+1]` for every $`\rho`
  * a state transformer into $`\Sigma_\bot`
*
  * Axiomatic (this chapter)
  * $`\models\{x=3\}\,c\,\{x=4\}`
  * only what the postcondition mentions
:::

Compare the questions in the table. The operational rows give evidence for one run from $`\sigma`. The denotational row defines an output for every input $`\rho`. The axiomatic row states a guarantee for all starts satisfying $`x=3`, conditional on termination. Changing the postcondition changes the guarantee we ask for while leaving the assignment itself fixed.

The last row says nothing about $`y\neq x`. The assignment does preserve $`y`, but the postcondition $`x=4` does not record that fact. A specification records only what it chooses to state.

An invalid triple has a _witness_: states $`\sigma,\sigma'` with $`P(\sigma)`, $`\sigma\vdash c\Downarrow\sigma'` and $`\neg Q(\sigma')`. The states $`x=y=0` and $`x=1,y=0` above witness that $`\{x\le y\}\,x:=x+1\,\{x\le y\}` is invalid.

*Example 10.7 (Divergence makes every triple valid).* Let $`W=\mathsf{while\ true\ do\ skip}`. By [Chapter 2, §2.4](chapter-02/index.html#ch02-s4), no state has a terminating execution of $`W`. The premise of Definition 10.5 is therefore never satisfied, and $`\models\{P\}\,W\,\{Q\}` holds for all $`P,Q`, even when $`Q` holds at no state. [Chapter 12](chapter-12/index.html) changes the definition so that termination is required.

# The assignment axiom, read backwards
%%%
tag := "ch10-s4"
%%%

Return to the opening question. The final state of `x := x + 3` from $`\sigma` is $`\sigma[x\mapsto\sigma(x)+3]`. The postcondition $`x=8` holds there exactly when $`\sigma(x)+3=8`. In other words, the acceptable initial states are those where $`Q` holds _after the update_.

*Definition 10.8 (Substituted assertion).* For an assertion $`Q`, a name $`x` and an expression $`e`,

$$`Q[e/x](\sigma)\quad\Longleftrightarrow\quad Q\bigl(\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\bigr)\qquad(\sigma\in\Sigma).`

Definition 10.8 uses the state update, not text. For assertions written with expressions, text suffices.

*Lemma 10.9 (Substitution in an assertion).* If $`Q=\varphi(a_1,\dots,a_j)`, then $`Q[e/x]=\varphi(a_1[e/x],\dots,a_j[e/x])`.

*Proof.* Fix $`\sigma` and put $`\sigma''=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`.

1. By Definitions 10.8 and 10.4, $`Q[e/x](\sigma)` holds exactly when $`\varphi(\mathrm{eval}(a_1,\sigma''),\dots,\mathrm{eval}(a_j,\sigma''))` is true.
2. For each $`i`, Lemma 10.3 gives $`\mathrm{eval}(a_i,\sigma'')=\mathrm{eval}(a_i[e/x],\sigma)`.
3. Replace each argument. The result is $`\varphi(\mathrm{eval}(a_1[e/x],\sigma),\dots,\mathrm{eval}(a_j[e/x],\sigma))`, which is the right side at $`\sigma`. $`\square`

:::disclosure
Lean 4 formalization · writtenSubst

```signature
theorem PLBook.IMP.writtenSubst {j : Nat}
    (φ : (Fin j → Int) → Prop) (args : Fin j → PLBook.IMP.aexp)
    (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.substAssertion (PLBook.IMP.written φ args) x e =
      PLBook.IMP.written φ (fun i ↦ PLBook.IMP.substExpr x e (args i))
```

Applies function extensionality on the state `s` and rewrites every argument with `evalSubst`. [View full proof in Hoare.lean](lean/Hoare.html#writtenSubst)
:::

Because Definition 10.8 does not depend on how $`Q` is written, every way of writing $`Q` gives the same $`Q[e/x]`. For example, $`(x\le y)[(x+1)/x]` is $`x+1\le y`, which over the integers says $`x<y`, as in §10.3.

:::annotatedFormula
*Reading the assignment axiom backwards*

$$`\models\{Q[e/x]\}\,x:=e\,\{Q\}`

* $`Q` is the goal tested in the final state. Start here when finding the precondition.
* $`x:=e` evaluates $`e` in the initial state, then writes that value to $`x`.
* $`Q[e/x]` tests the goal after the update using only the initial state. In an assertion written with expressions, replace each occurrence of $`x` in the goal by $`e` once.
:::

*Theorem 10.10 (Validity of assignment triples).* For every assertion $`Q`, name $`x` and expression $`e`,

$$`\models\{Q[e/x]\}\,x:=e\,\{Q\}.`

If $`Q=\varphi(a_1,\dots,a_j)`, then $`\models\{\varphi(a_1[e/x],\dots,a_j[e/x])\}\,x:=e\,\{\varphi(a_1,\dots,a_j)\}`.

*Proof strategy.* There is no induction. Inversion of the execution fixes the final state, and the precondition at $`\sigma` then _is_ the postcondition at that final state.

*Proof.*

1. Fix $`\sigma,\sigma'`. Assume $`Q[e/x](\sigma)` and a derivation of $`\sigma\vdash x:=e\Downarrow\sigma'`.
2. The only rule whose conclusion is an assignment is the assignment rule ([A.5](imp-card/index.html#imp-a5)). By [Chapter 3, Lemma 3.4](chapter-03/index.html#ch03-inversion), $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`.
3. By Definition 10.8 the assumption states $`Q(\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`. By step 2 this is $`Q(\sigma')`.
4. For the second statement, Lemma 10.9 identifies the given precondition with $`Q[e/x]`, so the first statement applies. $`\square`

:::disclosure
Lean 4 formalization · assignmentValid & writtenAssignmentValid

```signature
theorem PLBook.IMP.assignmentValid
    (Q : PLBook.IMP.Assertion) (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.Valid (PLBook.IMP.substAssertion Q x e) (.ASSIGN x e) Q
```

```signature
theorem PLBook.IMP.writtenAssignmentValid {j : Nat}
    (φ : (Fin j → Int) → Prop) (args : Fin j → PLBook.IMP.aexp)
    (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.Valid
      (PLBook.IMP.written φ (fun i ↦ PLBook.IMP.substExpr x e (args i)))
      (.ASSIGN x e)
      (PLBook.IMP.written φ args)
```

`assignmentValid` rewrites the final state with `assignmentResult`; `writtenAssignmentValid` rewrites with `writtenSubst` and calls `assignmentValid`. [View full proof in Hoare.lean](lean/Hoare.html#assignmentValid)
:::

Substitution runs _against_ the direction of execution. For the postcondition $`x=y+1` and the command `y := x`, Lemma 10.9 gives $`x=x+1`, which holds at no state. This is correct: after `y := x` the two names hold equal values.

Try `x := x + 1` with the desired postcondition $`x=2`. Reading backwards gives $`x+1=2`, so the initial value must be $`1`. Check forwards: from $`x=1` the assignment ends at $`x=2`. If you instead keep $`x=2` as the initial condition and move the substitution to the postcondition, the run ends at $`x=3` and the proposed postcondition $`x+1=2` fails there.

*Lemma 10.11 (Preconditions of an assignment).* For all assertions $`P,Q`, every name $`x` and expression $`e`,

$$`\models\{P\}\,x:=e\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow Q[e/x](\sigma).`

*Proof.*

1. ($`\Leftarrow`) Fix $`\sigma,\sigma'` with $`P(\sigma)` and $`\sigma\vdash x:=e\Downarrow\sigma'`. The assumption gives $`Q[e/x](\sigma)`, and Theorem 10.10 gives $`Q(\sigma')`.
2. ($`\Rightarrow`) Fix $`\sigma` with $`P(\sigma)`. The assignment rule derives $`\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. Validity gives $`Q` at that state, which is $`Q[e/x](\sigma)`. $`\square`

:::disclosure
Lean 4 formalization · assignmentPrecondition

```signature
theorem PLBook.IMP.assignmentPrecondition
    (P Q : PLBook.IMP.Assertion) (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.Valid P (.ASSIGN x e) Q ↔
      ∀ s, P s → PLBook.IMP.substAssertion Q x e s
```

The forward direction applies validity to the execution `.cexec_assign`; the reverse direction feeds `h s pre` to `assignmentValid`. [View full proof in Hoare.lean](lean/Hoare.html#assignmentPrecondition)
:::

The direction ($`\Rightarrow`) needs an execution to _exist_, and every assignment terminates. So $`Q[e/x]` is not just _a_ valid precondition: every valid precondition implies it. §10.6 turns this observation into a definition that applies to every command.

# Sequences and consequence
%%%
tag := "ch10-s5"
%%%

*Lemma 10.12 (Sequence and consequence).* For all assertions and commands:

* (a) if $`\models\{P\}\,c\,\{R\}` and $`\models\{R\}\,d\,\{Q\}`, then $`\models\{P\}\,c;d\,\{Q\}`;
* (b) if $`P'(\sigma)\Rightarrow P(\sigma)` for every $`\sigma`, $`\models\{P\}\,c\,\{Q\}`, and $`Q(\sigma)\Rightarrow Q'(\sigma)` for every $`\sigma`, then $`\models\{P'\}\,c\,\{Q'\}`.

*Proof.*

1. (a) Fix $`\sigma,\sigma'` with $`P(\sigma)` and $`\sigma\vdash c;d\Downarrow\sigma'`. [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) gives $`\sigma_1` with $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash d\Downarrow\sigma'`.
2. The first triple gives $`R(\sigma_1)`. The second, applied to $`\sigma_1,\sigma'`, gives $`Q(\sigma')`.
3. (b) From $`P'(\sigma)` we get $`P(\sigma)`, then $`Q(\sigma')` from the triple, then $`Q'(\sigma')`. $`\square`

:::disclosure
Lean 4 formalization · validSequence & validConsequence

```signature
theorem PLBook.IMP.validSequence
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com}
    {R : PLBook.IMP.Assertion} {d : PLBook.IMP.com}
    {Q : PLBook.IMP.Assertion}
    (left : PLBook.IMP.Valid P c R) (right : PLBook.IMP.Valid R d Q) :
    PLBook.IMP.Valid P (.SEQ c d) Q
```

```signature
theorem PLBook.IMP.validConsequence
    {P' P : PLBook.IMP.Assertion} {c : PLBook.IMP.com}
    {Q Q' : PLBook.IMP.Assertion}
    (before : ∀ s, P' s → P s) (triple : PLBook.IMP.Valid P c Q)
    (after : ∀ t, Q t → Q' t) :
    PLBook.IMP.Valid P' c Q'
```

`validSequence` splits the execution with `sequenceExecution.mp` and chains the two hypotheses; `validConsequence` composes the two statewise implications around `triple`. [View full proof in Hoare.lean](lean/Hoare.html#validSequence)
:::

*Example 10.13.* Let $`x,y` be distinct, let the postcondition be $`x+y=5`, and let the command be `x := y; y := 1`. We work from the end. Since $`(x+y)[1/y]=x+1`, Theorem 10.10 gives $`\models\{x+1=5\}\,y:=1\,\{x+y=5\}`. With the intermediate assertion $`x+1=5` as postcondition, it gives $`\models\{y+1=5\}\,x:=y\,\{x+1=5\}`. Lemma 10.12(a) joins the two triples. Check: from $`x=9,y=4` the program ends with $`x=4,y=1`.

States are updated in program order, and postconditions are carried back in the opposite order. If we substituted in program order, we would first get $`y+y=5` and then $`1+1=5`, which holds at no state. That order loses the old value of $`y` that the first assignment reads. An intermediate assertion must lie between what the prefix guarantees and what the suffix requires. Backward substitution computes the latter exactly, and Lemma 10.12(b) connects it to any stronger given precondition.

# Weakest liberal preconditions
%%%
tag := "ch10-s6"
%%%

Lemma 10.11 showed that, for assignment, there is a _best_ precondition: one that every valid precondition implies. We now define this best precondition directly from executions, for every command.

*Definition 10.14 (Weakest liberal precondition).* For a command $`c` and an assertion $`Q`, the *weakest liberal precondition* $`\mathrm{wlp}(c,Q)` is defined by

$$`\mathrm{wlp}(c,Q)(\sigma)\quad\Longleftrightarrow\quad\forall\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma').`

It holds at $`\sigma` when every terminating execution of $`c` from $`\sigma` ends in a state satisfying $`Q`. If no execution from $`\sigma` terminates, it holds vacuously. This is the partial-correctness *weakest precondition*, which Dijkstra calls the weakest _liberal_ precondition; we write $`\mathrm{wlp}` throughout Chapters 10–12 and reserve $`\mathrm{wp}` for the total-correctness version in [Chapter 12](chapter-12/index.html#ch12-s6) (some texts, such as _Concrete Semantics_ §12.3.1, write `wp` for the partial version).

*Theorem 10.15 (Triples are implications into wlp).* For all assertions $`P,Q` and every command $`c`,

$$`\models\{P\}\,c\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow\mathrm{wlp}(c,Q)(\sigma).`

*Proof strategy.* The two sides quantify over the same objects: $`\sigma`, $`\sigma'` and an execution. They differ only in where $`\forall\sigma'` sits. The proof moves this quantifier across the implication $`P(\sigma)\Rightarrow\cdots`.

*Proof.*

1. ($`\Rightarrow`) Assume validity. Fix $`\sigma` with $`P(\sigma)`. To show $`\mathrm{wlp}(c,Q)(\sigma)`, fix $`\sigma'` with $`\sigma\vdash c\Downarrow\sigma'`. Validity gives $`Q(\sigma')`.
2. ($`\Leftarrow`) Assume the implication. Fix $`\sigma,\sigma'` with $`P(\sigma)` and $`\sigma\vdash c\Downarrow\sigma'`. The implication gives $`\mathrm{wlp}(c,Q)(\sigma)`. Applied to $`\sigma'` and the execution, it gives $`Q(\sigma')`. $`\square`

:::disclosure
Lean 4 formalization · validIffWlp

```signature
theorem PLBook.IMP.validIffWlp
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.com) :
    PLBook.IMP.Valid P c Q ↔ ∀ s, P s → PLBook.IMP.wlp c Q s
```

A direct one-line reordering of binders between `Valid` and `wlp`. [View full proof in Hoare.lean](lean/Hoare.html#validIffWlp)
:::

*Corollary 10.16 (wlp is the weakest valid precondition).* (a) $`\models\{\mathrm{wlp}(c,Q)\}\,c\,\{Q\}`. (b) If $`\models\{P\}\,c\,\{Q\}`, then $`P\Rightarrow\mathrm{wlp}(c,Q)` at every state.

*Proof.* (a) is Theorem 10.15 ($`\Leftarrow`) with $`P=\mathrm{wlp}(c,Q)`. (b) is Theorem 10.15 ($`\Rightarrow`). $`\square`

:::disclosure
Lean 4 formalization · wlpValid

```signature
theorem PLBook.IMP.wlpValid
    (c : PLBook.IMP.com) (Q : PLBook.IMP.Assertion) :
    PLBook.IMP.Valid (PLBook.IMP.wlp c Q) c Q
```

Directly unfolds `Valid` and applies the `wlp` hypothesis to the given execution. [View full proof in Hoare.lean](lean/Hoare.html#wlpValid)
:::

*Lemma 10.17 (Monotonicity).* If $`Q\Rightarrow Q'` at every state, then $`\mathrm{wlp}(c,Q)\Rightarrow\mathrm{wlp}(c,Q')` at every state.

*Proof.* Fix $`\sigma` with $`\mathrm{wlp}(c,Q)(\sigma)` and an execution $`\sigma\vdash c\Downarrow\sigma'`. Then $`Q(\sigma')` holds, hence $`Q'(\sigma')`. $`\square`

:::disclosure
Lean 4 formalization · wlpMono

```signature
theorem PLBook.IMP.wlpMono {Q Q' : PLBook.IMP.Assertion} (c : PLBook.IMP.com)
    (h : ∀ s, Q s → Q' s) :
    ∀ s, PLBook.IMP.wlp c Q s → PLBook.IMP.wlp c Q' s
```

Composes the pointwise implication `h` after `hw t run`. [View full proof in Hoare.lean](lean/Hoare.html#wlpMono)
:::

Definition 10.14 quantifies over executions, so it does not yet tell us how to _compute_ $`\mathrm{wlp}`. The next theorem gives one equation per loop-free construct.

*Theorem 10.18 (wlp calculation rules).* For all assertions $`Q`, commands $`c,d`, names $`x`, expressions $`e` and guards $`b`:

* (a) $`\mathrm{wlp}(\mathsf{skip},Q)=Q`;
* (b) $`\mathrm{wlp}(x:=e,Q)=Q[e/x]`;
* (c) $`\mathrm{wlp}(c;d,Q)=\mathrm{wlp}(c,\mathrm{wlp}(d,Q))`;
* (d) $`\mathrm{wlp}(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d,\ Q)(\sigma)\iff\begin{cases}\mathrm{wlp}(c,Q)(\sigma)&B(b,\sigma)=\mathsf{true},\\\mathrm{wlp}(d,Q)(\sigma)&B(b,\sigma)=\mathsf{false}.\end{cases}`

*Proof strategy.* Each part is an equality of assertions, that is, two implications at every state $`\sigma`. In the direction “right $`\Rightarrow` left” we must handle an _arbitrary_ execution of the compound command, so we use inversion: only one rule can end the derivation, and its premises are executions of the parts. In the direction “left $`\Rightarrow` right” we must handle executions of the _parts_, so we build an execution of the compound command with the rule itself. No induction is needed, because each rule refers only to immediate parts. The loop is missing from the list for exactly this reason: the premise of the loop rule mentions the loop again (see §10.7).

*Proof.* Fix $`\sigma` throughout.

1. *(a), $`\Leftarrow`.* Assume $`Q(\sigma)` and $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`. Only the skip rule concludes a skip, so $`\sigma'=\sigma` and $`Q(\sigma')` holds.
2. *(a), $`\Rightarrow`.* The skip rule derives $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`, so $`\mathrm{wlp}(\mathsf{skip},Q)(\sigma)` gives $`Q(\sigma)`.
3. *(b).* By Theorem 10.15 with $`P=\mathrm{wlp}(x:=e,Q)` and Corollary 10.16(a), together with Lemma 10.11, we get $`\mathrm{wlp}(x:=e,Q)\Rightarrow Q[e/x]`. In the other direction, Theorem 10.10 makes $`\{Q[e/x]\}\,x:=e\,\{Q\}` valid, and Corollary 10.16(b) gives $`Q[e/x]\Rightarrow\mathrm{wlp}(x:=e,Q)`. Directly: ($`\Leftarrow`) is steps 1–3 of Theorem 10.10, and ($`\Rightarrow`) applies the $`\mathrm{wlp}` hypothesis to the execution built by the assignment rule.
4. *(c), $`\Leftarrow`.* Assume $`\mathrm{wlp}(c,\mathrm{wlp}(d,Q))(\sigma)` and $`\sigma\vdash c;d\Downarrow\sigma'`. [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) gives $`\sigma_1` with $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash d\Downarrow\sigma'`. The hypothesis at $`\sigma_1` gives $`\mathrm{wlp}(d,Q)(\sigma_1)`, and applying that to the second execution gives $`Q(\sigma')`.
5. *(c), $`\Rightarrow`.* Assume $`\mathrm{wlp}(c;d,Q)(\sigma)`. Fix $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash d\Downarrow\sigma'`. The sequence rule derives $`\sigma\vdash c;d\Downarrow\sigma'`, so $`Q(\sigma')` holds. This shows $`\mathrm{wlp}(d,Q)(\sigma_1)` for every such $`\sigma_1`, that is, $`\mathrm{wlp}(c,\mathrm{wlp}(d,Q))(\sigma)`.
6. *(d).* Write $`c_\sigma` for $`c` if $`B(b,\sigma)=\mathsf{true}` and for $`d` otherwise. The conditional rule has exactly one premise, $`\sigma\vdash c_\sigma\Downarrow\sigma'`. By inversion and by the rule itself, $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d\Downarrow\sigma'` holds exactly when $`\sigma\vdash c_\sigma\Downarrow\sigma'` holds. The two sets of final states quantified in Definition 10.14 are therefore equal, so $`\mathrm{wlp}(\mathsf{if}\ldots,Q)(\sigma)\iff\mathrm{wlp}(c_\sigma,Q)(\sigma)`. $`\square`

:::disclosure
Lean 4 formalization · wlpSkip, wlpAssign, wlpSeq & wlpIf

```signature
theorem PLBook.IMP.wlpSkip (Q : PLBook.IMP.Assertion) :
    PLBook.IMP.wlp .SKIP Q = Q
```

```signature
theorem PLBook.IMP.wlpAssign
    (Q : PLBook.IMP.Assertion) (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.wlp (.ASSIGN x e) Q = PLBook.IMP.substAssertion Q x e
```

```signature
theorem PLBook.IMP.wlpSeq
    (c d : PLBook.IMP.com) (Q : PLBook.IMP.Assertion) :
    PLBook.IMP.wlp (.SEQ c d) Q = PLBook.IMP.wlp c (PLBook.IMP.wlp d Q)
```

```signature
theorem PLBook.IMP.wlpIf
    (b : PLBook.IMP.bexp) (c d : PLBook.IMP.com)
    (Q : PLBook.IMP.Assertion) (s : PLBook.IMP.store) :
    PLBook.IMP.wlp (.IFTHENELSE b c d) Q s ↔
      PLBook.IMP.wlp (if PLBook.IMP.beval s b then c else d) Q s
```

Each equation uses `funext` and `propext` (or a direct `↔`), pairing the big-step constructor in one direction with inversion (`cases`, `assignmentValid`, `sequenceExecution.mp`) in the other. [View full proof in Hoare.lean](lean/Hoare.html#wlpSkip)
:::

With the guard assertions $`\mathrm{T}_b(\sigma)\Leftrightarrow B(b,\sigma)=\mathsf{true}` and $`\mathrm{F}_b(\sigma)\Leftrightarrow B(b,\sigma)=\mathsf{false}` ([Chapter 11, Definition 11.1](chapter-11/index.html#ch11-s1)), part (d) reads $`\mathrm{wlp}(\mathsf{if}\ldots,Q)=(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,Q))\wedge(\mathrm{F}_b\Rightarrow\mathrm{wlp}(d,Q))`.

*Example 10.19 (Absolute value).* Let $`A=\mathsf{if}\ x\le0\ \mathsf{then}\ y:=0-x\ \mathsf{else}\ y:=x` and $`Q=(y\ge0)`.

1. By Theorem 10.18(b) and Lemma 10.9, $`\mathrm{wlp}(y:=0-x,Q)=(0-x\ge0)`, that is, $`x\le0`.
2. Likewise $`\mathrm{wlp}(y:=x,Q)=(x\ge0)`.
3. By (d), at a state with $`\sigma(x)\le0` the weakest liberal precondition is $`\sigma(x)\le0`, which is true. At a state with $`\sigma(x)>0` it is $`\sigma(x)\ge0`, which is again true.

So $`\mathrm{wlp}(A,y\ge0)` holds at every state. By Theorem 10.15, $`\models\{\mathsf{true}\}\,A\,\{y\ge0\}`. In the same way, Example 10.13 is Theorem 10.18(c) followed by (b) twice: $`\mathrm{wlp}(x:=y;\,y:=1,\ x+y=5)=(y+1=5)`.

Table 10.2 compares three statements about assignment that look alike.

*Table 10.2 (The assignment axiom read backwards versus the weakest liberal precondition).*

:::table +header
*
  * Aspect
  * Theorem 10.10 (axiom read backwards)
  * Lemma 10.11
  * Theorem 10.18(b) ($`\mathrm{wlp}`)
*
  * Form of the statement
  * one valid triple
  * validity $`\iff` an implication
  * an equation between assertions
*
  * What it says about $`Q[e/x]`
  * it is _a_ sufficient precondition
  * every valid precondition implies it
  * it is _exactly_ the set of states whose terminating runs satisfy $`Q`
*
  * Needs a run to exist?
  * no (only inversion)
  * yes, for ($`\Rightarrow`)
  * yes, for ($`\Rightarrow`)
*
  * Generalizes to
  * assignment only
  * assignment only
  * skip, $`;`, if (Theorem 10.18); while ([Chapter 11](chapter-11/index.html))
*
  * Syntactic form
  * via Lemma 10.9 for written $`Q`
  * same
  * via Lemma 10.9 for loop-free commands and written $`Q`
:::

The axiom is a _rule_ of a proof system ([Chapter 11](chapter-11/index.html)). The weakest liberal precondition is a _function_ from postconditions to preconditions, and Theorem 10.15 says that checking a triple reduces to checking one implication. Verification-condition generators ([Chapter 11, §11.6](chapter-11/index.html#ch11-s6)) are built on this reduction.

# Scope, counterexamples, and the bridge
%%%
tag := "ch10-s7"
%%%

*Forward reasoning fails.* A proposed forward rule $`\{Q\}\,x:=e\,\{Q[e/x]\}` is invalid: with $`Q=(x=0)` and $`e=x+1`, it promises $`x+1=0` after the assignment, yet the run from $`x=0` ends with $`x=1` (Exercise 10.3).

*Loops.* Inversion of the loop rule yields an execution of the same loop. The best we get is an _equation_ that $`\mathrm{wlp}(W,Q)` satisfies for $`W=\mathsf{while}\ b\ \mathsf{do}\ c`:

$$`\mathrm{wlp}(W,Q)=(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,\mathrm{wlp}(W,Q)))\wedge(\mathrm{F}_b\Rightarrow Q).`

This equation does not compute $`\mathrm{wlp}(W,Q)`. It has the same circular shape as the loop-unfolding equation of [Chapter 6, Theorem 6.7](chapter-06/index.html#ch06-s2), which [Chapter 8, Theorem 8.13](chapter-08/index.html#ch08-s5) solved by a least fixed point. [Chapter 11](chapter-11/index.html) handles it with loop invariants.

*Partial versus total correctness.* Table 10.3 records what this chapter deliberately leaves out.

*Table 10.3 (Partial versus total correctness).*

:::table +header
*
  * Aspect
  * Partial (Definition 10.5, this chapter)
  * Total ([Chapter 12](chapter-12/index.html))
*
  * Final state is quantified by
  * $`\forall\sigma'`, to the left of $`\Rightarrow`
  * $`\exists\sigma'`, and it must be produced
*
  * $`\{P\}\,\mathsf{while\ true\ do\ skip}\,\{Q\}`
  * always valid
  * valid only if $`P` holds nowhere
*
  * Weakest precondition at a diverging start
  * $`\mathrm{wlp}` is true (vacuous)
  * $`\mathrm{wp}` is false
:::

*Determinacy is not used.* None of the proofs in this chapter uses [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2) (command determinacy). Exercise 10.8 shows where it enters.

*Denotational reading.* By the correspondence of [Chapter 9, Theorem 9.6](chapter-09/index.html#ch09-s3) ($`\sigma\vdash c\Downarrow\sigma'` exactly when $`f_c(\sigma)=\sigma'`), $`\mathrm{wlp}(c,Q)(\sigma)` holds exactly when $`f_c(\sigma)=\bot` or $`Q(f_c(\sigma))`. So $`\mathrm{wlp}(c,\cdot)` is the inverse image of $`Q` under $`f_c`, with $`\bot` counted as acceptable.

*Bound names in assertions.* In Definition 10.4, quantifiers inside $`\varphi` range over integers and bind no program name, so substitution never meets a binder. Languages in which a formula binds a program name need *capture-avoiding substitution* ([Chapter 14](chapter-14/index.html)).

# Exercises
%%%
tag := "ch10-s8"
number := false
%%%

*10.1.* For distinct $`x,y`, take $`a=x+y` and $`e=y+1`. For each of $`a[e/x]` and $`a[x/y]`: (i) write the substituted expression; (ii) evaluate it at $`\sigma(x)=4`, $`\sigma(y)=2`; (iii) give the single state update under which the _original_ $`a` has the same value.

*10.2.* For distinct $`x,y` and the command `x := y + 2; y := x + 1` with postcondition $`y=10`, compute the intermediate assertion between the two assignments and the precondition, using Theorem 10.10 and Lemma 10.12. Then choose an initial state _that satisfies the computed precondition_, execute forwards, and check the intermediate assertion right after the first assignment and the postcondition at the end.

*10.3.* Give $`Q`, $`e` and a state showing that the triple $`\{Q\}\,x:=e\,\{Q[e/x]\}` is not valid in general.

*10.4.* Suppose $`x\notin\mathrm{FV}(a_i)` for every $`i` ([Chapter 1, Definition 1.9](chapter-01/index.html#ch01-s3)). The first claim is a _syntactic_ equality, so Lemma 10.3 alone does not prove it. Prove $`a_i[e/x]=a_i` by structural induction, first checking what the hypothesis on a compound expression says about its parts. Conclude $`\models\{Q\}\,x:=e\,\{Q\}` for $`Q=\varphi(a_1,\dots,a_j)`. Which result of Chapter 1 gives the same conclusion without substitution?

*10.5.* Let $`W=\mathsf{while\ true\ do\ skip}`. Explain why every $`\{P\}\,W\,\{Q\}` is valid, and show that $`\{P\}\,(W;c)\,\{Q\}` is valid for every $`c`.

*10.6.* Define $`b[e/x]` for guards ([A.4](imp-card/index.html#imp-a4)) by structural recursion and prove $`B(b[e/x],\sigma)=B(b,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`. Which cases use Lemma 10.3?

*10.7.* For distinct $`x,y`, compute $`\mathrm{wlp}(x:=x+1;\ \mathsf{if}\ x\le5\ \mathsf{then}\ y:=x\ \mathsf{else}\ y:=0,\ \ y\ge1)` with Theorem 10.18. Name the rule used at each step.

*10.8.* Prove $`\mathrm{wlp}(c,Q_1\wedge Q_2)=\mathrm{wlp}(c,Q_1)\wedge\mathrm{wlp}(c,Q_2)` and $`\mathrm{wlp}(c,\mathsf{true})=\mathsf{true}`. Then prove $`\mathrm{wlp}(c,Q_1\vee Q_2)=\mathrm{wlp}(c,Q_1)\vee\mathrm{wlp}(c,Q_2)`, and say which direction needs determinacy ([Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2)).

*10.9.* Show that $`\mathrm{wlp}(W,\mathsf{false})` holds at every state for $`W` as in Exercise 10.5, and that $`\mathrm{wlp}(x:=e,\mathsf{false})` holds at no state. What does Theorem 10.15 then say about triples with postcondition $`\mathsf{false}`?

*Further problem.* In a _simultaneous_ assignment $`(x,y):=(e_1,e_2)`, both right sides are evaluated in the same initial state, and then both names are updated together. Backwards, the two substitutions act on the _original_ occurrences at once; neither is applied to the result of the other. For distinct names, compute the precondition of `x := y; y := x` for $`x=y\land y\ge4`, compare it with the swap $`(x,y):=(y,x)`, and find a state that separates the two preconditions.

::::proofExercise
Prove the variable case of Lemma 10.3. Then use the lemma to establish Theorem 10.10 for a postcondition written with expressions, and deduce Theorem 10.18(b) from Lemma 10.11.

:::disclosure
Proof outline

Lemma 10.3 is proved by structural induction on $`a` with $`e,x,\sigma` fixed, for $`L(a)\coloneqq\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`. Theorem 10.10 needs no induction: inversion (Lemma 3.4) gives $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`, so the precondition at $`\sigma` is the postcondition at $`\sigma'`. For Theorem 10.18(b), pair Theorem 10.15 and Corollary 10.16 with Lemma 10.11.
:::
::::

# Reading for the Seminar
%%%
tag := "ch10-s9"
number := false
%%%

*Definitions · 10 minutes.* Compute Example 10.2 in both orders: substitute and then evaluate; update and then evaluate. Draw the postcondition $`x=8` as a set of states and an arrow from $`\sigma` to $`\sigma[x\mapsto\sigma(x)+3]`, and review Table 10.1.

*Joint proof · 30 minutes.* One person proves the variable case of Lemma 10.3, both subcases, and Theorem 10.10. A second proves Lemma 10.11 and asks who supplies the execution in ($`\Rightarrow`). Finish with Theorem 10.15 and the sequencing and conditional cases of Theorem 10.18.

*Proof review · 20 minutes.* Work Exercise 10.2 and Exercise 10.7 backwards, then check them by executing forwards from one state. Use Exercise 10.3 to test the direction of the assignment rule and Table 10.2 to separate Theorem 10.10, Lemma 10.11 and Theorem 10.18(b).

*Facilitator’s hint.* Write $`Q` applied to the updated state before doing any textual replacement. Track the initial and final values of the same name separately, and keep the distinction between $`\mathrm{wlp}` (vacuous on divergence) and $`\mathrm{wp}` (Chapter 12) explicit.

# Solutions and Further Reading
%%%
tag := "ch10-s10"
number := false
%%%

*10.1.* $`a[e/x]=(y+1)+y`, value 5, update $`\sigma[x\mapsto3]`. $`a[x/y]=x+x`, value 8, update $`\sigma[y\mapsto4]`. Each stored value is computed in the original state.

*10.2.* The intermediate assertion is $`x+1=10` and the precondition is $`(y+2)+1=10`, that is, $`y=7`. From $`y=7` the first assignment gives $`x=9`, where $`x+1=10` holds, and then $`y=10`.

*10.3.* $`Q=(x=0)`, $`e=x+1`, start at $`x=0`. The candidate postcondition $`x+1=0` fails at the final state $`x=1`.

*10.4.* At a binary node, $`x\notin\mathrm{FV}(a_1)\cup\mathrm{FV}(a_2)` means $`x` is in neither set, so the two induction hypotheses give $`a_i[e/x]=a_i`. Lemma 10.9 then gives $`Q[e/x]=Q`, and Theorem 10.10 gives the triple. Without substitution, use [Chapter 1, Corollary 1.11](chapter-01/index.html#ch01-s3) (state update).

*10.5.* There is no terminating execution of $`W`, so the premise of Definition 10.5 never holds. For $`W;c`, [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) would produce a terminating run of $`W`, which is impossible. [Chapter 11, Exercise 11.4](chapter-11/index.html#ch11-s9) derives $`\{P\}\,W\,\{Q\}` in the Hoare proof system.

*10.6.* Constants are unchanged; comparisons substitute into both operands; negation and conjunction substitute into their operands. In the comparison cases, Lemma 10.3 on each operand turns $`\mathrm{eval}(a_i[e/x],\sigma)` into $`\mathrm{eval}(a_i,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`. Negation and conjunction use the induction hypotheses. This is CS Lemma 12.1 for the guards of A.4.

*10.7.* Inside: by Theorem 10.18(b), $`\mathrm{wlp}(y:=x,\,y\ge1)=(x\ge1)` and $`\mathrm{wlp}(y:=0,\,y\ge1)=\mathsf{false}`. By Theorem 10.18(d), the conditional gives $`1\le x\le5`. By Theorem 10.18(c) and (b), carrying through $`x:=x+1` gives $`0\le x\le4`.

*10.8.* Conjunction and $`\mathsf{true}` follow by unfolding Definition 10.14. For disjunction, ($`\Leftarrow`) follows from Lemma 10.17. For ($`\Rightarrow`), [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2) gives at most one $`\sigma'`: if none exists, both sides hold vacuously; otherwise, case split on $`Q_1(\sigma')\lor Q_2(\sigma')`.

*10.9.* There are no runs of $`W`, so $`\mathrm{wlp}(W,\mathsf{false})` holds everywhere. Every assignment has a run, so $`\mathrm{wlp}(x:=e,\mathsf{false})` holds nowhere. By Theorem 10.15, $`\models\{P\}\,c\,\{\mathsf{false}\}` holds exactly when no run of $`c` from a $`P`-state terminates.

*Further problem.* The sequence gives $`y\ge4`. The simultaneous swap gives $`y=x\land x\ge4`. The state $`x=1,y=5` separates them: the sequence ends with two fives, the swap with five and one.

*Further reading · Origins and references.* C. A. R. Hoare, “An axiomatic basis for computer programming,” _CACM_ 12(10), 1969, introduces triples and the assignment axiom. E. W. Dijkstra, “Guarded commands, nondeterminacy and formal derivation of programs,” _CACM_ 18(8), 1975, introduces weakest preconditions as predicate transformers (in the total-correctness form). Nipkow and Klein, _Concrete Semantics_, §12.2 contrasts syntactic and semantic assertions, and §12.3.1 uses weakest liberal preconditions (written `wp` there) to prove completeness of Hoare logic. Winskel, _The Formal Semantics of Programming Languages_, develops Hoare rules and completeness, and _Software Foundations_, vol. 2 (PLF), gives a mechanized treatment in Coq. [Concrete Semantics, §§12.2–12.3](https://concrete-semantics.org/concrete-semantics.pdf)

*Further reading · Names bound inside assertions.* Under Definition 10.4 a quantifier inside $`\varphi` ranges over integers and binds no program name, so substitution never meets a binder. In an assertion language that can bind program names, take the postcondition $`\exists y,\ x<y` and the command `x := y`: blind replacement gives $`\exists y,\ y<y` (false everywhere), whereas renaming the bound variable first gives $`\exists z,\ y<z` (true everywhere). Under Definition 10.4 the postcondition is $`\varphi(x)` with $`\varphi(n_1)\coloneqq\exists k\in\mathbb Z,\ n_1<k`, and Lemma 10.9 gives $`\varphi(y)` directly. [Chapter 14](chapter-14/index.html) treats capture-avoiding substitution in detail.

# Sources and Formalization
%%%
tag := "ch10-notes"
number := false
%%%

Triples and validity follow Nipkow and Klein, _Concrete Semantics_, §12.2.2 (assertions as predicates on states), applied to the execution relation of [A.5](imp-card/index.html#imp-a5). Definition 10.14 and Theorem 10.15 correspond to CS §12.3.1 and its Fact 12.3. [Concrete Semantics, §§12.2–12.3, pp. 192–205](https://concrete-semantics.org/concrete-semantics.pdf)

* *Lemma 10.3.* Formulated in this book; corresponds to CS Exercise 3.3. Lean: [`evalSubst`](lean/Hoare.html#evalSubst) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 10.9.* Formulated in this book; corresponds to CS Lemma 12.1. Lean: [`writtenSubst`](lean/Hoare.html#writtenSubst) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 10.10.* Formulated in this book; corresponds to CS Lemma 12.2, assignment case. Lean: [`assignmentValid`](lean/Hoare.html#assignmentValid), [`writtenAssignmentValid`](lean/Hoare.html#writtenAssignmentValid) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 10.11.* Formulated in this book. Lean: [`assignmentPrecondition`](lean/Hoare.html#assignmentPrecondition) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 10.12.* Formulated in this book. Lean: [`validSequence`](lean/Hoare.html#validSequence), [`validConsequence`](lean/Hoare.html#validConsequence) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 10.15.* Formulated in this book; corresponds to CS Fact 12.3. Lean: [`validIffWlp`](lean/Hoare.html#validIffWlp) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 10.16.* Formulated in this book. Lean: [`wlpValid`](lean/Hoare.html#wlpValid) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 10.17.* Formulated in this book. Lean: [`wlpMono`](lean/Hoare.html#wlpMono) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 10.18.* Formulated in this book. Lean: [`wlpSkip`](lean/Hoare.html#wlpSkip), [`wlpAssign`](lean/Hoare.html#wlpAssign), [`wlpSeq`](lean/Hoare.html#wlpSeq), [`wlpIf`](lean/Hoare.html#wlpIf) · [IMP card references](imp-card/index.html#imp-sources).
