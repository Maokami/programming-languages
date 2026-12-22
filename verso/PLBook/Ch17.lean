import PLBook.Disclosure
import PLBook.Lambda.ArithSafety

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Type Safety for Booleans and Numbers" =>
%%%
tag := "ch17"
file := "chapter-17"
%%%

:::chapterGuide
*In this chapter.* Part 2 · static and dynamic semantics of the arithmetic–boolean language ([C.2](lambda-card/index.html#lambda-c2)). We separate values, terms that step, and stuck terms, prove canonical forms, progress, and preservation, and combine them into type safety—stating precisely what safety does _not_ claim.

*Limit of Chapters 15–16.* One-step evaluation is deterministic ([Chapter 15](chapter-15/index.html#ch15-s3)), meaning every term has _at most one_ next step. To determinism, a finished value and a stuck term look identical: neither has a next step.

*Next.* [Chapter 18](chapter-18/index.html) proves the weakening and substitution lemmas needed for functions, and [Chapter 19](chapter-19/index.html) extends progress and preservation to the simply typed lambda calculus by adding Row 2 to the safety table started here.
:::

This chapter sets aside functions and the CEK machine and starts with the variable-free Bool/Nat arithmetic language of C.2. Typing lets us isolate progress and preservation on this small language (Row 1). Lean 4 checks all five results listed below, which the text also proves on paper.

*Lean 4* · [ArithSafety.lean](lean/ArithSafety.html) (5 results: inversion, canonical forms, progress, preservation, and type safety)

# Motivation: determinism is not enough
%%%
tag := "ch17-motivation"
%%%

*Goals of this chapter.* By the end of the chapter you can tell a stuck term apart from a value and from a term that steps. You can build and invert a typing derivation. You can prove progress and preservation, each by induction on the derivation that carries the information the proof needs. You can combine them into type safety. You can also say precisely what safety does _not_ promise.

[Chapter 15](chapter-15/index.html#ch15-s3) ended with a reassuring fact: one-step evaluation is deterministic. For every term $`t` there is _at most one_ $`t'` with $`t\to t'`. Whatever we do, the next step is fixed, if there is one.

Now read that statement with the term $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`. Its guard $`0` is already a value, so E-If, which needs a step of the guard, cannot fire. E-IfTrue and E-IfFalse need the guard to be $`\mathsf{true}` or $`\mathsf{false}`, so they cannot fire either. The term has _no_ next step. Determinism still holds for it, because zero is at most one. To determinism, a term that has finished with an answer and a term that has failed halfway look the same: neither has a next step.

So we want a second, different guarantee: _if a term is not a value, then it has a next step._ We would also like to check this guarantee _before_ running the program. The failure above has a recognizable shape. A number sits where every rule expects a boolean. Types classify terms by the kind of value they can produce. A typing derivation can be checked without evaluating anything. A compiler engineer knows this pattern well: the type checker runs at compile time, and the theorem of this chapter explains what it buys at run time.

We follow one running term through the whole chapter:

$$`t_{\mathrm{run}}\;\coloneqq\;\mathsf{if}\ \mathsf{iszero}\ 0\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0.`

In §17.3 we give $`t_{\mathrm{run}}` a typing derivation and see why $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` has none. In §17.4 the first step of $`t_{\mathrm{run}}`, E-If above E-IszeroZero, is the model for the proof of progress. The same step shows how preservation rebuilds a typing. In §17.5 we follow $`t_{\mathrm{run}}` all the way to $`\mathsf{succ}\ 0` and ask exactly which part of that journey the safety theorem explains.

# Values, steps and stuck terms
%%%
tag := "ch17-s1"
%%%

We first compute by hand, then define.

*Example 17.1 (A one-step derivation with three rules).* Let

$$`u\;\coloneqq\;\mathsf{pred}\ (\mathsf{succ}\ (\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)).`

E-PredSucc does not apply yet. It needs $`\mathsf{pred}\ (\mathsf{succ}\ nv_1)`, and the argument of succ is a conditional, not a numeric value. The conditional steps by E-IfTrue. E-Succ lifts this step over succ, and E-Pred lifts the result over pred:

$$`\dfrac{\dfrac{\dfrac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0\to 0}\;\textsf{E-IfTrue}}{\mathsf{succ}\ (\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\to\mathsf{succ}\ 0}\;\textsf{E-Succ}}{u\to\mathsf{pred}\ (\mathsf{succ}\ 0)}\;\textsf{E-Pred}`

This is _one_ step, and its derivation has three rules. The next step is $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0` by E-PredSucc with $`nv_1=0`. Its derivation has one rule. The size of the derivation of one step and the number of steps measure different things. Progress and preservation concern one step. Safety concerns any number of steps. (In the vocabulary of [Chapter 16](chapter-16/index.html#ch16-s4), the stack E-Succ over E-Pred is the evaluation context $`\mathsf{pred}\ (\mathsf{succ}\ [\cdot])` around the redex.)

The running term behaves the same way. Its first step is E-IszeroZero, $`\mathsf{iszero}\ 0\to\mathsf{true}`, lifted by E-If:

$$`t_{\mathrm{run}}\to\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0.`

We will call on this step again in §17.4.

*Example 17.2 (A stuck term).* Consider $`\mathsf{pred}\ (\mathsf{succ}\ \mathsf{false})`. Syntactically pred still sits directly above succ, yet no rule applies.

1. E-PredZero needs the argument $`0`.
2. E-PredSucc needs $`\mathsf{succ}\ nv_1`, and $`\mathsf{false}` is not a numeric value.
3. E-Pred needs a step $`\mathsf{succ}\ \mathsf{false}\to t_1'`. The only rule whose conclusion starts with succ is E-Succ, and it needs a step from $`\mathsf{false}`. No rule has a conclusion that starts with $`\mathsf{false}`.

So the term has no next step. It is not a value either, because no value starts with pred. The opening term $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` fails by the same kind of check. In both terms a value of one kind sits where every rule expects a value of the other kind.

*Definition 17.3 (Values, evaluation derivations, stuck terms).* We use the terms and evaluation rules of [C.2](lambda-card/index.html#lambda-c2).

* The *values* are $`v::=\mathsf{true}\mid\mathsf{false}\mid nv`, where the *numeric values* are $`nv::=0\mid\mathsf{succ}\ nv`.
* Each evaluation rule is an inference rule as in [A.3](imp-card/index.html#imp-a3). The one-step relation $`t\to t'` holds exactly when there is a derivation of it. We call such a derivation an *evaluation derivation*.
* A term $`t` is a *normal form* if there is no $`t'` with $`t\to t'`.
* A term is *stuck* if it is a normal form and not a value.

Every term of C.2 is closed, because the language has no variables. Compare this with stuck IMP configurations in [Chapter 4](chapter-04/index.html#ch04-progress), where progress was a property of configurations rather than of typed terms.

# Typing, inversion and canonical forms
%%%
tag := "ch17-s2"
%%%

*Definition 17.4 (Typing judgment).* The types are $`T::=\mathsf{Bool}\mid\mathsf{Nat}`. We use the typing rules of C.2 with the empty context and write $`\vdash t:T`. The rules are T-True, T-False ($`\vdash\mathsf{true}:\mathsf{Bool}`, $`\vdash\mathsf{false}:\mathsf{Bool}`), T-Zero ($`\vdash 0:\mathsf{Nat}`), T-Succ and T-Pred (from $`\vdash t_1:\mathsf{Nat}` conclude $`\vdash\mathsf{succ}\ t_1:\mathsf{Nat}` and $`\vdash\mathsf{pred}\ t_1:\mathsf{Nat}`), T-IsZero (from $`\vdash t_1:\mathsf{Nat}` conclude $`\vdash\mathsf{iszero}\ t_1:\mathsf{Bool}`), and

$$`\frac{\vdash t_1:\mathsf{Bool}\quad\vdash t_2:T\quad\vdash t_3:T}{\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T}\;\textsf{T-If}.`

A term $`t` is *well typed* if $`\vdash t:T` for some type $`T`.

The running term has the following typing derivation.

$$`\dfrac{\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{iszero}\ 0:\mathsf{Bool}}\;\textsf{T-IsZero}\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{succ}\ 0:\mathsf{Nat}}\;\textsf{T-Succ}\qquad\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash t_{\mathrm{run}}:\mathsf{Nat}}\;\textsf{T-If}`

The grammar determines which trees are terms. The typing rules are the *static semantics* of the language: they classify those trees without running them. The evaluation rules are its *dynamic semantics*: they determine how a term steps. The two questions can have different answers.

The stuck term $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` has no type. A derivation would have to end with T-If, the only typing rule whose conclusion is a conditional. Its first premise would be $`\vdash 0:\mathsf{Bool}`. But T-Zero is the only rule whose conclusion types $`0`, and it gives Nat. In the same way $`\mathsf{pred}\ (\mathsf{succ}\ \mathsf{false})` has no type, since T-Succ would need $`\vdash\mathsf{false}:\mathsf{Nat}`. The next lemma records this reasoning once for every form of term.

*Lemma 17.5 (Inversion of typing).* For every type $`T` and all terms $`t_1,t_2,t_3`:

* (a) If $`\vdash\mathsf{true}:T` or $`\vdash\mathsf{false}:T`, then $`T=\mathsf{Bool}`.
* (b) If $`\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T`, then $`\vdash t_1:\mathsf{Bool}`, $`\vdash t_2:T` and $`\vdash t_3:T`.
* (c) If $`\vdash 0:T`, then $`T=\mathsf{Nat}`.
* (d) If $`\vdash\mathsf{succ}\ t_1:T` or $`\vdash\mathsf{pred}\ t_1:T`, then $`T=\mathsf{Nat}` and $`\vdash t_1:\mathsf{Nat}`.
* (e) If $`\vdash\mathsf{iszero}\ t_1:T`, then $`T=\mathsf{Bool}` and $`\vdash t_1:\mathsf{Nat}`.

*Proof strategy.* No induction is needed. Each form of term is the conclusion of exactly one typing rule, so the last rule of any derivation is forced.

*Proof.*

1. Fix a form of term and a derivation $`D` of the hypothesis.
2. Inspect the conclusions of the rules in Definition 17.4. For each form of term, exactly one rule has a conclusion of that form.
3. By inversion ([Chapter 1, §1.3](chapter-01/index.html#ch01-s4)), $`D` ends with that rule.
4. The conclusion of the rule fixes $`T`, and its premises are the remaining claims. $`\square`

:::disclosure
Lean 4 formalization · `inversion_ite` / `inversion_succ` / `inversion_pred` / `inversion_iszero`

```signature
theorem PLBook.Lambda.Arith.inversion_ite
    {c t e : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (h : PLBook.Lambda.Arith.HasType (PLBook.Lambda.Arith.Tm.ite c t e) T) :
    PLBook.Lambda.Arith.HasType c PLBook.Lambda.Arith.Ty.bool ∧
      PLBook.Lambda.Arith.HasType t T ∧ PLBook.Lambda.Arith.HasType e T
```

```signature
theorem PLBook.Lambda.Arith.inversion_iszero
    {t : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (h : PLBook.Lambda.Arith.HasType (PLBook.Lambda.Arith.Tm.iszero t) T) :
    T = PLBook.Lambda.Arith.Ty.bool ∧ PLBook.Lambda.Arith.HasType t PLBook.Lambda.Arith.Ty.nat
```

Each inversion clause is a single `cases` step on the inductive `HasType` derivation. [View full proof in ArithSafety.lean](lean/ArithSafety.html#inversion_ite)
:::

Now compare three guards. The term $`\mathsf{iszero}\ (\mathsf{pred}\ 0)` has type Bool but is not a value; a conditional with this guard steps inside the guard by E-If. The term $`\mathsf{succ}\ 0` is a value but has type Nat; no rule selects a branch with it. The term $`\mathsf{true}` is a value _and_ has type Bool, and E-IfTrue applies. Only the two facts together give the shape that a computation rule needs. The *canonical forms* of a type are the shapes that a value of that type can have.

*Lemma 17.6 (Canonical forms).* Let $`v` be a value.

* (a) If $`\vdash v:\mathsf{Bool}`, then $`v=\mathsf{true}` or $`v=\mathsf{false}`.
* (b) If $`\vdash v:\mathsf{Nat}`, then $`v` is a numeric value.

*Proof strategy.* Case analysis on the grammar of values (Definition 17.3), excluding the wrong cases with Lemma 17.5.

*Proof.*

1. By Definition 17.3, $`v` is $`\mathsf{true}`, $`\mathsf{false}`, $`0`, or $`\mathsf{succ}\ nv_1` for a numeric value $`nv_1`.
2. (a) If $`v=0`, Lemma 17.5(c) gives $`\mathsf{Bool}=\mathsf{Nat}`. If $`v=\mathsf{succ}\ nv_1`, Lemma 17.5(d) gives $`\mathsf{Bool}=\mathsf{Nat}`. Both are impossible, so $`v` is $`\mathsf{true}` or $`\mathsf{false}`.
3. (b) If $`v` is $`\mathsf{true}` or $`\mathsf{false}`, Lemma 17.5(a) gives $`\mathsf{Nat}=\mathsf{Bool}`, which is impossible. So $`v` is $`0` or $`\mathsf{succ}\ nv_1`, a numeric value. $`\square`

:::disclosure
Lean 4 formalization · `canonical_bool` / `canonical_nat`

```signature
theorem PLBook.Lambda.Arith.canonical_bool
    {v : PLBook.Lambda.Arith.Tm}
    (hv : PLBook.Lambda.Arith.Value v)
    (ht : PLBook.Lambda.Arith.HasType v PLBook.Lambda.Arith.Ty.bool) :
    v = PLBook.Lambda.Arith.Tm.tru ∨ v = PLBook.Lambda.Arith.Tm.fls
```

```signature
theorem PLBook.Lambda.Arith.canonical_nat
    {v : PLBook.Lambda.Arith.Tm}
    (hv : PLBook.Lambda.Arith.Value v)
    (ht : PLBook.Lambda.Arith.HasType v PLBook.Lambda.Arith.Ty.nat) :
    PLBook.Lambda.Arith.NumVal v
```

Both proofs split on `Value v` and discharge the mismatched constructors by `cases ht`. [View full proof in ArithSafety.lean](lean/ArithSafety.html#canonical_bool)
:::

The hypothesis that $`v` is a value cannot be dropped: $`\vdash\mathsf{iszero}\ 0:\mathsf{Bool}`, and $`\mathsf{iszero}\ 0` is neither $`\mathsf{true}` nor $`\mathsf{false}`.

# Progress and preservation
%%%
tag := "ch17-s3"
%%%

The first step of the running term shows the pattern of progress. Its guard $`\mathsf{iszero}\ 0` steps to $`\mathsf{true}`, and E-If lifts that step to $`t_{\mathrm{run}}`. After the step the guard is $`\mathsf{true}`, a value of type Bool, and E-IfTrue applies. The proof of progress follows this pattern: _ask the guard first._

Before the proofs, here is the concept pair this chapter is built on.

:::table +header
*
  * Aspect
  * Progress (Theorem 17.7)
  * Preservation (Theorem 17.8)
*
  * Hypotheses
  * $`\vdash t:T`
  * $`\vdash t:T` and $`t\to t'`
*
  * Conclusion
  * $`t` is a value, or $`\exists t'.\ t\to t'`
  * $`\vdash t':T`
*
  * Induction on
  * the typing derivation of $`\vdash t:T`
  * the evaluation derivation of $`t\to t'`
*
  * What the last rule provides
  * the form of $`t` and the types of its subterms
  * what changed between $`t` and $`t'`
*
  * Key auxiliary lemma
  * canonical forms (Lemma 17.6), in the value branch only
  * inversion (Lemma 17.5)
*
  * Role in excluding stuck terms
  * the current typed term is not stuck
  * the next term is typed again, so progress applies again
:::

*Theorem 17.7 (Progress).* For every term $`t` and every type $`T`: if $`\vdash t:T`, then $`t` is a value or there exists a term $`t'` with $`t\to t'`.

*Proof strategy.* We induct on the typing derivation $`D` of $`\vdash t:T` ([Chapter 1, §1.4](chapter-01/index.html#ch01-s5)). The last typing rule tells us the form of $`t`, hence which evaluation rules can apply, and its premises type the subterms. The induction hypothesis for a subterm is a _disjunction_. We split on it, and only in its value branch do we use canonical forms. For $`D:\ \vdash t:T` the induction property is

$$`P(D)\coloneqq t\ \text{is a value}\ \lor\ \exists t',\ t\to t'.`

The T-If case uses T-If (Definition 17.4) and three evaluation rules of C.2:

$$`\frac{t_1\to t_1'}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3}\;\textsf{E-If}\quad\frac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t_2}\;\textsf{E-IfTrue}\quad\frac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t_3}\;\textsf{E-IfFalse}`

*Proof. Case T-If.* Suppose $`D` ends with T-If. Then $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, and the premises of $`D` are $`D_1:\ \vdash t_1:\mathsf{Bool}`, $`D_2:\ \vdash t_2:T` and $`D_3:\ \vdash t_3:T`. The induction hypothesis for the guard is

$$`P(D_1):\quad t_1\ \text{is a value}\ \lor\ \exists t_1',\ t_1\to t_1'.`

1. We must show that $`t` is a value or steps. No value is a conditional, so the goal becomes: Goal: $`\exists t'.\ \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t'`.
2. Apply $`P(D_1)`. Since it is a disjunction, the goal splits into two copies: the same goal, each with one new hypothesis. (This is a case split on a hypothesis, exactly as in a proof assistant.) The cases are step 3 and steps 4–5.
3. Suppose $`t_1\to t_1'`. E-If, with this step as its premise, gives $`t\to\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`.
4. Suppose $`t_1` is a value. The conclusion of $`D_1` is $`\vdash t_1:\mathsf{Bool}`. Lemma 17.6(a), applied to the value $`t_1`, gives $`t_1=\mathsf{true}` or $`t_1=\mathsf{false}`.
5. If $`t_1=\mathsf{true}`, E-IfTrue gives $`t\to t_2`. If $`t_1=\mathsf{false}`, E-IfFalse gives $`t\to t_3`.

In every case $`t` steps. Step 4 is the only place where the _conclusion_ of $`D_1` is used; step 2 uses $`D_1` only through its induction hypothesis. The hypotheses $`P(D_2)` and $`P(D_3)` are not used: for the conditional to step, a branch need neither be a value nor step.

*Cases T-True, T-False, T-Zero.* $`t` is $`\mathsf{true}`, $`\mathsf{false}` or $`0`, a value.

*Unary cases T-Succ, T-Pred, T-IsZero.* In each, $`D` has exactly one premise $`D_1:\ \vdash t_1:\mathsf{Nat}`, and its induction hypothesis is

$$`P(D_1):\quad t_1\ \text{is a value}\ \lor\ \exists t_1',\ t_1\to t_1'.`

Apply $`P(D_1)` as in step 2 above. The two cases below cover every possibility because $`P(D_1)` is a disjunction; we do _not_ split on the syntax of $`t_1`.

1. T-Succ, $`t=\mathsf{succ}\ t_1`. If $`t_1\to t_1'`, E-Succ gives $`t\to\mathsf{succ}\ t_1'`. If $`t_1` is a value, Lemma 17.6(b) with $`D_1` makes it a numeric value $`nv_1`, so $`t=\mathsf{succ}\ nv_1` is itself a value.
2. T-Pred, $`t=\mathsf{pred}\ t_1`. If $`t_1\to t_1'`, E-Pred applies. If $`t_1` is a value, Lemma 17.6(b) gives $`t_1=0` or $`t_1=\mathsf{succ}\ nv_1`, and E-PredZero or E-PredSucc applies.
3. T-IsZero: as for T-Pred, with E-IsZero, E-IszeroZero and E-IszeroSucc.

As in the T-If case, canonical forms are used only in the value branch of $`P(D_1)`. This proves $`P(D)` for every $`D`. $`\square`

:::disclosure
Lean 4 formalization · `progress`

```signature
theorem PLBook.Lambda.Arith.progress
    {t : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (ht : PLBook.Lambda.Arith.HasType t T) :
    PLBook.Lambda.Arith.Value t ∨ ∃ t', PLBook.Lambda.Arith.Step t t'
```

The Lean proof inducts on `ht : HasType t T`, splits the disjunction of each subterm's induction hypothesis, and calls `canonical_bool` or `canonical_nat` only in the value branch. [View full proof in ArithSafety.lean](lean/ArithSafety.html#progress)
:::

Preservation follows one step and keeps the type. The running term steps to $`t'=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0` by E-If above E-IszeroZero. Lemma 17.5(b) inverts $`\vdash t_{\mathrm{run}}:\mathsf{Nat}` into $`\vdash\mathsf{iszero}\ 0:\mathsf{Bool}`, $`\vdash\mathsf{succ}\ 0:\mathsf{Nat}` and $`\vdash 0:\mathsf{Nat}`. The guard step keeps the type Bool, since $`\vdash\mathsf{true}:\mathsf{Bool}` by T-True. T-If builds $`\vdash t':\mathsf{Nat}` from the new guard typing and the two old branch typings. The next step, by E-IfTrue, gives $`\mathsf{succ}\ 0`, whose typing is already a premise. For the first step the proof builds a new derivation with T-If; for the second it reuses a premise.

*Theorem 17.8 (Preservation).* For all terms $`t,t'` and every type $`T`: if $`\vdash t:T` and $`t\to t'`, then $`\vdash t':T`.

*Proof strategy — choosing what to induct on.* Both progress and preservation have a typing among their hypotheses, so the _kind_ of hypothesis cannot decide the induction. What decides it is the information the last rule of a derivation provides. In progress, the last typing rule gives the form of $`t` and the types of its subterms, which is exactly what is needed to pick an evaluation rule. In preservation, the last evaluation rule tells us what changed between $`t` and $`t'`. Only the rules with an evaluation premise (E-If, E-Succ, E-Pred, E-IsZero) need an induction hypothesis, and they apply it to that premise. (Inducting on typing instead would force, in the T-If case, a second case split on which evaluation rule made the step.) For $`E:t\to t'` the induction property is

$$`Q(E)\coloneqq\forall T,\ (\vdash t:T)\Rightarrow(\vdash t':T).`

The type is quantified _inside_ $`Q(E)`, as the final state was in [Chapter 3](chapter-03/index.html#ch03-s2). The induction hypothesis is then available at the type of the subterm that steps, which may differ from $`T`: in the case E-IsZero, $`T=\mathsf{Bool}` while the subterm has type Nat.

*Proof.* By induction on $`E`.

1. *E-If.* Here $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, $`t'=\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, and the premise is $`E_1:t_1\to t_1'` with $`Q(E_1):\forall S,\ (\vdash t_1:S)\Rightarrow(\vdash t_1':S)`. Let $`\vdash t:T`. Lemma 17.5(b) gives $`\vdash t_1:\mathsf{Bool}`, $`\vdash t_2:T`, $`\vdash t_3:T`. $`Q(E_1)` at $`S=\mathsf{Bool}` gives $`\vdash t_1':\mathsf{Bool}`. T-If gives $`\vdash t':T`.
2. *E-Succ, E-Pred, E-IsZero.* Here $`t` is $`\mathsf{succ}\ t_1`, $`\mathsf{pred}\ t_1` or $`\mathsf{iszero}\ t_1`, with premise $`E_1:t_1\to t_1'` and $`Q(E_1)` as above. Let $`\vdash t:T`. Lemma 17.5(d) or (e) gives $`\vdash t_1:\mathsf{Nat}` and the value of $`T`. $`Q(E_1)` at $`S=\mathsf{Nat}` gives $`\vdash t_1':\mathsf{Nat}`, and T-Succ, T-Pred or T-IsZero gives $`\vdash t':T`.
3. *E-IfTrue, E-IfFalse.* Here $`t=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3` and $`t'=t_2`, or the guard is $`\mathsf{false}` and $`t'=t_3`. Let $`\vdash t:T`. Lemma 17.5(b) gives $`\vdash t_2:T` and $`\vdash t_3:T`.
4. *E-PredZero, E-PredSucc.* Let $`\vdash t:T`. Lemma 17.5(d) gives $`T=\mathsf{Nat}`. For $`\mathsf{pred}\ 0\to 0`, T-Zero gives $`\vdash 0:\mathsf{Nat}`. For $`\mathsf{pred}\ (\mathsf{succ}\ nv_1)\to nv_1`, Lemma 17.5(d) gives $`\vdash\mathsf{succ}\ nv_1:\mathsf{Nat}`, and applied once more, $`\vdash nv_1:\mathsf{Nat}`.
5. *E-IszeroZero, E-IszeroSucc.* Let $`\vdash t:T`. Lemma 17.5(e) gives $`T=\mathsf{Bool}`. The result $`\mathsf{true}` or $`\mathsf{false}` has type Bool by T-True or T-False.

This proves $`Q(E)` for every $`E`. Apply it at the given $`T`. $`\square`

:::disclosure
Lean 4 formalization · `preservation`

```signature
theorem PLBook.Lambda.Arith.preservation
    {t t' : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (ht : PLBook.Lambda.Arith.HasType t T)
    (hstep : PLBook.Lambda.Arith.Step t t') :
    PLBook.Lambda.Arith.HasType t' T
```

The Lean proof inducts on `hstep : Step t t'` with `generalizing T`, matching the paper strategy line by line. [View full proof in ArithSafety.lean](lean/ArithSafety.html#preservation)
:::

# Safety, and what it does not say
%%%
tag := "ch17-s4"
%%%

Follow the running term to the end:

$$`t_{\mathrm{run}}\to\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0\to\mathsf{succ}\ 0.`

Every term on this path has type Nat. The first two step, and the last is a value. At no point is evaluation stuck. *Type safety* generalizes exactly this last observation — _no term on the path is stuck_ — and nothing more.

*Theorem 17.9 (Type safety).* For all terms $`t,t'` and every type $`T`: if $`\vdash t:T` and $`t\to^*t'`, then $`t'` is a value or there exists $`t''` with $`t'\to t''`. Equivalently, no term reachable from a well-typed term is stuck.

*Proof strategy.* Preservation carries the type along the path; progress is applied once, at the end. We induct on the path $`\pi:t\to^*t'` ([A.6](imp-card/index.html#imp-a6)) with the type fixed:

$$`R(\pi)\coloneqq(\vdash t:T)\Rightarrow(\vdash t':T).`

*Proof.*

1. *Zero steps.* Then $`t'=t`, and $`R(\pi)` is immediate.
2. *First step $`t\to r`, tail $`\pi':r\to^*t'`.* Assume $`\vdash t:T`. Theorem 17.8 gives $`\vdash r:T`. The induction hypothesis $`R(\pi')` then gives $`\vdash t':T`.
3. Hence $`\vdash t':T`. Theorem 17.7 applied to this typing gives that $`t'` is a value or steps. $`\square`

:::disclosure
Lean 4 formalization · `safety`

```signature
theorem PLBook.Lambda.Arith.safety
    {t t' : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (ht : PLBook.Lambda.Arith.HasType t T)
    (hsteps : PLBook.Lambda.Arith.Steps t t') :
    PLBook.Lambda.Arith.HasType t' T ∧
      (PLBook.Lambda.Arith.Value t' ∨ ∃ t'', PLBook.Lambda.Arith.Step t' t'')
```

`preservation_steps` carries `HasType` across the reflexive-transitive closure `Steps`, and `progress` concludes at `t'`. [View full proof in ArithSafety.lean](lean/ArithSafety.html#safety)
:::

On the running path, Theorem 17.8 is used twice to carry the type Nat forward, and Theorem 17.7 is applied once, at the end. Progress alone does not suffice: it speaks about a typed term, and only preservation makes the next term typed again.

*What the theorem does not say.* Theorem 17.9 does _not_ say that evaluation of $`t` reaches a value. It speaks about every term $`t'` that evaluation _has_ reached and says that $`t'` is not stuck. That our path ended at $`\mathsf{succ}\ 0` after two steps is a fact about this particular term, which we established by running it. It is not a consequence of the theorem. In this small language every well-typed term does terminate, but that is a separate claim with a separate proof (it reappears for functions as strong normalization in [Chapter 30](chapter-30/index.html)), and it fails outright once [Chapter 21](chapter-21/index.html) adds $`\mathsf{fix}`.

:::table +header
*
  * Aspect
  * Concrete evaluation of $`t_{\mathrm{run}}`
  * Type safety (Theorem 17.9)
*
  * Subject
  * one specific term
  * every well-typed term
*
  * How established
  * by running: three explicit derivations
  * by proof: Theorems 17.7 and 17.8
*
  * Reaches a value?
  * yes, $`\mathsf{succ}\ 0` after two steps
  * not claimed
*
  * Never stuck?
  * observed on this one path
  * guaranteed on every path
:::

*The safety table.* Chapters 17–26 record their safety proofs in one table, [C.8](lambda-card/index.html#lambda-c8). The table has one row per group of constructs. A row names the chapter that adds it and has three entries. The canonical-forms entry has one statement per type of the row. The progress entry has one case per typing rule, as in Theorem 17.7, and names the evaluation rules that supply the step. The preservation entry has one case per evaluation rule, as in Theorem 17.8, and names each lemma used besides inversion and the induction hypothesis. This chapter writes the first row.

*Row 1 · Booleans and natural numbers · Chapter 17.*

* *Canonical forms.* If $`v` is a value and $`\vdash v:\mathsf{Bool}`, then $`v=\mathsf{true}` or $`v=\mathsf{false}`. If $`v` is a value and $`\vdash v:\mathsf{Nat}`, then $`v` is a numeric value.
* *Progress.* T-True, T-False, T-Zero: value. T-Succ: value or E-Succ. T-If: E-If, E-IfTrue or E-IfFalse. T-Pred: E-Pred, E-PredZero or E-PredSucc. T-IsZero: E-IsZero, E-IszeroZero or E-IszeroSucc.
* *Preservation.* E-IfTrue, E-IfFalse, E-PredZero, E-PredSucc, E-IszeroZero, E-IszeroSucc: no lemma. E-If, E-Succ, E-Pred, E-IsZero: premise.

“No lemma” means the case uses only inversion (Lemma 17.5) and a typing rule. “Premise” means the case applies the induction hypothesis to the evaluation premise and then rebuilds the typing with _the last typing rule of the original typing derivation_. In the E-If case that rule is T-If: the new guard typing $`\vdash t_1':\mathsf{Bool}` and the two old branch typings are its premises, exactly as in the first step of $`t_{\mathrm{run}}`. From [Chapter 25](chapter-25/index.html) every preservation entry also names a store typing, and C.8 lists Row 1 in that form.

# Scope, counterexamples and the bridge to Chapter 18
%%%
tag := "ch17-s5"
%%%

Each hypothesis matters, and each theorem is independent of the others.

* *Typing rejects some good terms.* $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{false}\to 0` reaches a value, yet it has no type, because T-If needs both branches at one type. Safety is a one-way guarantee: typed implies not stuck, not conversely.
* *Weakening a typing rule breaks progress.* If T-If loses its premise $`\vdash t_1:\mathsf{Bool}`, the stuck term $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` becomes typable (Exercise 17.4).
* *Adding an evaluation rule can break preservation and determinism but not progress* (Further problem).
* *Safety is not termination* (§17.5).

The language of this chapter has no variables, so the typing context is always empty and no step ever substitutes a term for a variable. C.8 states preservation for every context $`\Gamma` ([C.3](lambda-card/index.html#lambda-c3)); since the rules of C.2 never inspect $`\Gamma`, the proof of Theorem 17.8 works for every $`\Gamma` unchanged. That will stop being true. [Chapter 19](chapter-19/index.html) adds functions, and the step $`(\lambda x{:}T_1.\,t_{12})\ v_2\to[x\mapsto v_2]t_{12}` replaces a variable by a value. Preservation for this step needs a new fact: substitution preserves typing. [Chapter 18](chapter-18/index.html) proves it, together with weakening, so that [Chapter 19](chapter-19/index.html) can add Row 2 to the safety table. The new row also adds a new form of value, the abstraction, so Lemma 17.6(a) gains a case: no abstraction has type Bool.

# Exercises
%%%
tag := "ch17-exercises"
number := false
%%%

*17.1.* Reduce $`\mathsf{if}\ \mathsf{iszero}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0` to a value. For each step, list the rules of its derivation and give the type of the term reached.

*17.2 (Typing intermediate terms).* Let $`u` be the term of Example 17.1. (a) Give a typing derivation of $`u`. (b) Write the evaluation path from $`u` to a value. Under each arrow write which theorem guarantees that the next term has the same type, and which guarantees that the current term is not stuck. (c) Which fact in your answer to (b) is not a consequence of Theorem 17.9, and how did you establish it?

*17.3.* Give a conditional that has no type but steps to a numeric value. Name the typing premise that fails. Does the example contradict Theorem 17.7 or Theorem 17.8?

*17.4.* Remove the premise $`\vdash t_1:\mathsf{Bool}` from T-If and keep every other rule. (a) Give a type for $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`. (b) Does Theorem 17.7 still hold? If not, quote the numbered step of the T-If case whose justification is no longer available and name the fact it used. (c) Independently of (b), does Theorem 17.8 still hold? Check every evaluation rule.

*17.5.* Write the E-If case of Theorem 17.8 as numbered steps with a “Goal:” line, in the style of the T-If case of Theorem 17.7. Write $`Q(E_1)` as a formula and name the type at which you apply it.

*Further problem.* Remember that the original rules stay in force. Add the rule $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to\mathsf{true}`. Check the three properties separately. Give a well-typed term for which preservation fails. Does progress still hold? Is one-step evaluation still deterministic in the sense of [Chapter 15](chapter-15/index.html#ch15-s3) (at most one $`t'` with $`t\to t'`)?

::::proofExercise
Prove progress for a conditional typed by T-If. If the guard can step, construct the next step. If it is a value, which forms can it have?

:::disclosure
Proof outline

Canonical forms: list the forms of value and exclude the wrong ones with Lemma 17.5. Progress: induction on $`D` of $`\vdash t:T` with $`P(D)\coloneqq t\ \text{is a value}\ \lor\ \exists t',\ t\to t'`; split on $`P(D_1)` and use Lemma 17.6(a) only in the value branch. Preservation: induction on $`E` of $`t\to t'` with $`Q(E)\coloneqq\forall T,\ (\vdash t:T)\Rightarrow(\vdash t':T)`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch17-seminar"
number := false
%%%

*Definitions · 10 minutes.* Classify $`\mathsf{true}`, $`\mathsf{iszero}\ (\mathsf{pred}\ 0)` and $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` as a value, a term that steps, or a stuck term. Draw the typing derivation of the running term $`t_{\mathrm{run}}`, the conditional that reaches $`\mathsf{succ}\ 0`. Explain why determinism ([Chapter 15](chapter-15/index.html#ch15-s3)) holds vacuously for stuck terms.

*Joint proof · 30 minutes.* Prove Lemma 17.6(a). Then present the T-If case of progress in five steps on the board, marking the split of step 2 and the use of Lemma 17.6 in step 4. If time remains, do the E-If case of preservation.

*Proof review · 20 minutes.* Do Exercise 17.4 and locate the broken step. Contrast it with Exercise 17.3. Write Row 1 of the safety table. Ask: “Does safety tell us $`t_{\mathrm{run}}` reaches a value?” (Answer: no.)

*Facilitator’s hint.* The induction hypothesis for the guard is a disjunction; only its value branch permits canonical forms. The remaining cases of both theorems are self-study reading.

# Solutions and Further Reading
%%%
tag := "ch17-solutions"
number := false
%%%

*17.1.* Three steps. (1) $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0` by E-PredSucc, lifted by E-IsZero and then E-If, reaching $`\mathsf{if}\ \mathsf{iszero}\ 0\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`. (2) $`\mathsf{iszero}\ 0\to\mathsf{true}` by E-IszeroZero, lifted by E-If, reaching $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`. (3) E-IfTrue gives $`0`. Every term has type Nat; every guard has type Bool.

*17.2.* (a) T-Pred over T-Succ over T-If, whose premises are T-True, T-Zero, and T-Succ over T-Zero; root $`\vdash u:\mathsf{Nat}`, as Lemma 17.5(d) requires. (b) $`u\to\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0`. At each arrow Theorem 17.7 says the current term is not stuck, and Theorem 17.8 says the next term again has type Nat. (c) That the path ends at the value $`0` after two steps; we established it by computing the derivations of Example 17.1. Theorem 17.9 concludes only “value or steps”.

*17.3.* $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{false}\to 0`. T-If needs both branches at one type, but by Lemma 17.5 $`0` has only Nat and $`\mathsf{false}` only Bool. Neither theorem is contradicted, since both assume $`\vdash t:T`.

*17.4.* (a) T-True, T-False and the reduced T-If give type Bool. (b) No: this well-typed term is stuck. Step 2 loses its justification, since $`P(D_1)` belonged to the removed premise $`D_1`; step 4 also fails, since Lemma 17.6(a) needs $`\vdash t_1:\mathsf{Bool}`. (c) Yes. In the E-If case T-If is rebuilt from $`\vdash t_2:T` and $`\vdash t_3:T` alone; no other case used the removed premise.

*17.5.* (1) $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, $`t'=\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, premise $`E_1:t_1\to t_1'`, $`Q(E_1):\forall S,\ (\vdash t_1:S)\Rightarrow(\vdash t_1':S)`. (2) Fix $`T`, assume $`\vdash t:T`. Goal: $`\vdash t':T`. (3) Lemma 17.5(b) gives the three premise typings. (4) $`Q(E_1)` at $`S=\mathsf{Bool}` gives $`\vdash t_1':\mathsf{Bool}`. (5) T-If gives $`\vdash t':T`.

*Further problem.* $`t=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0` has type Nat, but the new rule gives $`t\to\mathsf{true}`, of type Bool only: preservation fails. E-IfTrue still gives $`t\to 0\neq\mathsf{true}`: determinism fails. Progress still holds, since its proof uses only the original rules, which are all present; progress asks for some step, not a unique or typed one.

*Further reading · Two inductions.* TAPL §8.3 proves preservation by induction on the typing derivation. Induction on evaluation, used here, also works and matches the per-evaluation-rule preservation entries of the safety table.

*Further reading · Uniqueness of types.* Every term of C.2 has at most one type (structural induction using Lemma 17.5; TAPL §8.2). Theorems 17.7–17.8 do not use it. It fails for the unannotated terms of [C.5](lambda-card/index.html#lambda-c5), where $`\lambda x.x` has both $`\mathsf{Nat}\to\mathsf{Nat}` and $`X\to X`.

# Sources and Formalization
%%%
tag := "ch17-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL). The terms, values and evaluation rules of C.2 are those of §§3.2 and 3.5; the types and typing rules are those of §§8.1–8.2. TAPL writes this typing judgment without a context; with the empty context the rules coincide. [Source sections](lambda-card/index.html#lambda-sources) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

All five numbered results of this chapter are mechanized in pure Lean 4 in [`PLBook.Lambda.Arith`](lean/ArithSafety.html) with zero axioms.

* *Lemma 17.5 (Inversion).* Source: TAPL §8.2. Checked in Lean: [`inversion_ite`](lean/ArithSafety.html#inversion_ite), [`inversion_succ`](lean/ArithSafety.html#inversion_succ), [`inversion_pred`](lean/ArithSafety.html#inversion_pred), [`inversion_iszero`](lean/ArithSafety.html#inversion_iszero) ([§17.3](chapter-17/index.html#ch17-s2)).
* *Lemma 17.6 (Canonical forms).* Source: TAPL §8.3. Checked in Lean: [`canonical_bool`](lean/ArithSafety.html#canonical_bool), [`canonical_nat`](lean/ArithSafety.html#canonical_nat) ([§17.3](chapter-17/index.html#ch17-s2)).
* *Theorem 17.7 (Progress).* Source: TAPL §8.3. Checked in Lean: [`progress`](lean/ArithSafety.html#progress) ([§17.4](chapter-17/index.html#ch17-s3)).
* *Theorem 17.8 (Preservation).* Source: TAPL §8.3. Checked in Lean: [`preservation`](lean/ArithSafety.html#preservation) ([§17.4](chapter-17/index.html#ch17-s3)).
* *Theorem 17.9 (Type safety).* Source: TAPL §8.3 (discussion after Thm 8.3.3). Checked in Lean: [`safety`](lean/ArithSafety.html#safety) ([§17.5](chapter-17/index.html#ch17-s4)).
