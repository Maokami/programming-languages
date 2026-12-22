import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Exceptions and Continuations (CPS)" =>
%%%
tag := "ch27"
file := "chapter-27"
%%%

:::chapterGuide
*In this chapter.* Part 2 · control and effects. Extend the call-by-value typed language of [Chapters 17–20](chapter-17/index.html) with exceptions (`raise`/`try`), unify exception propagation with evaluation contexts, and introduce the continuation-passing style (CPS) transformation with type preservation.

*Limit of Chapters 17–26.* Until now a typed run either returns a value or diverges, and the only effect is the mutable store of [Chapter 25](chapter-25/index.html). A program cannot abandon the rest of its computation: that rest, the _continuation_, lives only implicitly in the congruence rules.

*Next.* [Chapter 28](chapter-28/index.html) turns the single-use discipline of CPS continuations into linear and ownership types; [Chapter 29](chapter-29/index.html) integrates all Part 2 safety results once an uncaught exception is an allowed outcome.
:::

*Lean 4* · Paper proof only (9 numbered lemmas, theorems and corollaries: Lemmas 27.7–27.9, Theorems 27.10–27.11, Corollary 27.12, Lemma 27.17, Theorem 27.18, and Theorem 27.20 stated without proof; see [Sources and Formalization](chapter-27/index.html#ch27-notes)).

# Motivation
%%%
tag := "ch27-s1"
%%%

A compiler front end that finds a type error deep inside a function call does not return a dummy value to every caller on the way up. It throws an exception, and the handler at the top reports the error. Hardware does the same with traps: the faulting instruction is abandoned, and control goes to a handler chosen by the trap vector. Both mechanisms discard _the rest of the computation up to the nearest handler_.

Our small-step rules cannot even name this rest. In the step

$$`\mathsf{succ}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\to\mathsf{succ}\ 0`

the redex is $`\mathsf{pred}\ (\mathsf{succ}\ 0)`. The surrounding $`\mathsf{succ}\ \square` is the work still to do after the redex. In [Chapter 15](chapter-15/index.html) we wrote it as the premise of E-Succ, and in [Chapter 16](chapter-16/index.html) the CEK machine stored it as the continuation stack $`\kappa`. This chapter makes it a first-class concept in three stages.

1. *Exceptions* (§27.2–§27.4). We add $`\mathsf{raise}` and $`\mathsf{try}`, then extend the typing rules and the safety theorems of [Chapters 17–19](chapter-17/index.html).
2. *Evaluation contexts* (§27.3). One rule describes how an exception propagates through every construct. Without it we need one rule per construct.
3. *Continuations and CPS* (§27.5–§27.6). A program transformation passes the rest of the computation as an explicit function argument $`k`. We prove that this transformation preserves typing.

Keep track of the input language as you read. In §27.2–§27.4 we add `raise` and `try` to the simply typed CBV language of Booleans, naturals, functions and Unit. A closed, well-typed term can step or is already a value or an uncaught exception $`\mathsf{raise}\ v` (Corollary 27.12). The last two are final outcomes.

In §27.5 the CPS proof starts over with variables, constants, abstractions, applications and conditionals. There are no exceptions here, and `succ` in Example 27.14 previews an extension. We prove type preservation (27.18) and only state simulation (27.20). In §27.6 we add `call/cc` as a CPS clause and examine its type. We give no source reduction rules for it.

# Exceptions: syntax, examples and rules
%%%
tag := "ch27-s2"
%%%

Fix a type $`T_{\mathsf{exn}}` of the language, the *type of exception values*. In the examples $`T_{\mathsf{exn}}=\mathsf{Nat}`, so an exception carries an error code. The language is that of [C.2](lambda-card/index.html#lambda-c2)–[C.3](lambda-card/index.html#lambda-c3) (Booleans, naturals, functions, Unit), extended with the rules of [C.7′](lambda-card/index.html#lambda-c7p). We leave out references ([Chapter 25](chapter-25/index.html)) and polymorphism ([Chapter 26](chapter-26/index.html)); Exercise 27.4 discusses what changes when they are added.

*Definition 27.1 (Syntax of exceptions).*

$$`t ::= \cdots\mid\mathsf{raise}\ t\mid\mathsf{try}\ t\ \mathsf{with}\ t\qquad\qquad v ::= \cdots\ \text{(unchanged)}`

In $`\mathsf{try}\ t_1\ \mathsf{with}\ t_2` the term $`t_1` is the *body* and $`t_2` is the *handler*. The handler is a function that receives the exception value. Neither form binds a variable, so $`\mathrm{FV}` and substitution act on the immediate subterms ([C.3](lambda-card/index.html#lambda-c3) convention). Neither $`\mathsf{raise}\ t` nor $`\mathsf{try}\ t_1\ \mathsf{with}\ t_2` is a value.

*Example 27.2 (Raise, propagate, catch).* Let $`h=\lambda e{:}\mathsf{Nat}.\mathsf{succ}\ e` and $`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`. Then

$$`\begin{aligned}
&\mathsf{try}\ \mathit{inc}\ (\mathsf{pred}\ (\mathsf{raise}\ 0))\ \mathsf{with}\ h\\
\to\ &\mathsf{try}\ \mathit{inc}\ (\mathsf{raise}\ 0)\ \mathsf{with}\ h &&\text{E-PredRaise under E-App2, E-Try}\\
\to\ &\mathsf{try}\ \mathsf{raise}\ 0\ \mathsf{with}\ h &&\text{E-AppRaise2 under E-Try}\\
\to\ &h\ 0 &&\text{E-TryRaise}\\
\to\ &\mathsf{succ}\ 0 &&\text{E-AppAbs}
\end{aligned}`

The exception crosses two frames, $`\mathsf{pred}\ \square` and $`\mathit{inc}\ \square`. Neither frame does its work. The body $`\mathsf{succ}\ x` of $`\mathit{inc}` never runs. The first $`\mathsf{try}` above the raise catches the exception.

*Definition 27.3 (Evaluation rules for exceptions).* We add the following rules to those of C.1–C.3. Here $`v,v_1,v_{11},v_{21}` range over values.

_Propagation rules_ (computation rules: they have no evaluation premise):

$$`\frac{}{(\mathsf{raise}\ v_{11})\,t_2\to\mathsf{raise}\ v_{11}}\;\textsf{E-AppRaise1}\qquad\frac{}{v_1\,(\mathsf{raise}\ v_{21})\to\mathsf{raise}\ v_{21}}\;\textsf{E-AppRaise2}`

$$`\frac{}{\mathsf{if}\ \mathsf{raise}\ v\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to\mathsf{raise}\ v}\;\textsf{E-IfRaise}\qquad\frac{}{\mathsf{succ}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-SuccRaise}`

$$`\frac{}{\mathsf{pred}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-PredRaise}\qquad\frac{}{\mathsf{iszero}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-IsZeroRaise}\qquad\frac{}{\mathsf{raise}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-RaiseRaise}`

_Raise and handle:_

$$`\frac{t_1\to t_1'}{\mathsf{raise}\ t_1\to\mathsf{raise}\ t_1'}\;\textsf{E-Raise}\qquad\frac{t_1\to t_1'}{\mathsf{try}\ t_1\ \mathsf{with}\ t_2\to\mathsf{try}\ t_1'\ \mathsf{with}\ t_2}\;\textsf{E-Try}`

$$`\frac{}{\mathsf{try}\ v_1\ \mathsf{with}\ t_2\to v_1}\;\textsf{E-TryV}\qquad\frac{}{\mathsf{try}\ (\mathsf{raise}\ v_{11})\ \mathsf{with}\ t_2\to t_2\,v_{11}}\;\textsf{E-TryRaise}`

A closed term $`\mathsf{raise}\ v` is an *uncaught exception*. It is a normal form: E-Raise needs a step of $`v`, and E-RaiseRaise needs $`v` to be a raise, which a value is not. From now on a closed term is *stuck* if it is a normal form that is neither a value nor an uncaught exception. This refines the definition of [Chapter 17](chapter-17/index.html#ch17-s1).

*Definition 27.4 (Typing rules for exceptions).*

$$`\frac{\Gamma\vdash t_1:T_{\mathsf{exn}}}{\Gamma\vdash\mathsf{raise}\ t_1:T}\;\textsf{T-Raise}\qquad\frac{\Gamma\vdash t_1:T\quad\Gamma\vdash t_2:T_{\mathsf{exn}}\to T}{\Gamma\vdash\mathsf{try}\ t_1\ \mathsf{with}\ t_2:T}\;\textsf{T-Try}`

In T-Raise the result type $`T` is arbitrary, because a raise never returns to its context. In Example 27.2 we therefore have $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}`, which $`\mathsf{pred}\ \square` requires, and also $`\vdash\mathsf{raise}\ 0:\mathsf{Bool}`. So a term no longer has a unique type. §27.7 discusses what this costs.

# Evaluation contexts
%%%
tag := "ch27-s3"
%%%

Definition 27.3 has one propagation rule for every construct with an evaluated position. A language with pairs, sums, $`\mathsf{fix}` and references needs a dozen more. All of these rules express one fact: _an exception discards the nearest frame that is not a handler_. Evaluation contexts let us state that fact once.

*Definition 27.5 (Evaluation contexts and frames).* An *evaluation context* is a term with exactly one hole $`\square` in a position that call by value evaluates next:

$$`E ::= \square\mid E\,t\mid v\,E\mid\mathsf{if}\ E\ \mathsf{then}\ t\ \mathsf{else}\ t\mid\mathsf{succ}\ E\mid\mathsf{pred}\ E\mid\mathsf{iszero}\ E\mid\mathsf{raise}\ E\mid\mathsf{try}\ E\ \mathsf{with}\ t`

$`E[t]` is the term obtained by replacing the hole with $`t`. The hole is never under a binder, so plugging cannot capture variables. A *handler-free frame* $`f` is one layer without try:

$$`f ::= \square\,t\mid v\,\square\mid\mathsf{if}\ \square\ \mathsf{then}\ t\ \mathsf{else}\ t\mid\mathsf{succ}\ \square\mid\mathsf{pred}\ \square\mid\mathsf{iszero}\ \square\mid\mathsf{raise}\ \square`

*Definition 27.6 (Contextual one-step relation).* *Head reduction* $`r\to_{\mathrm h}r'` consists of the computation rules E-AppAbs, the computation rules of C.2, E-TryV, E-TryRaise and the single propagation rule

$$`\frac{}{f[\mathsf{raise}\ v]\to_{\mathrm h}\mathsf{raise}\ v}\;\textsf{E-Prop}\qquad(f\text{ a handler-free frame}).`

The *contextual step* $`\to_{\mathrm c}` is defined by one rule:

$$`\frac{r\to_{\mathrm h}r'}{E[r]\to_{\mathrm c}E[r']}\;\textsf{E-Ctx}`

In Example 27.2, the first step is E-Ctx with $`E=\mathsf{try}\ \mathit{inc}\ \square\ \mathsf{with}\ h` and the E-Prop instance $`\mathsf{pred}\ (\mathsf{raise}\ 0)\to_{\mathrm h}\mathsf{raise}\ 0` with $`f=\mathsf{pred}\ \square`. The third step is E-Ctx with $`E=\square` and E-TryRaise. Since $`\mathsf{try}\ \square\ \mathsf{with}\ t` is not a frame $`f`, E-Prop never removes a handler. Only E-TryRaise consumes a raise at a try.

*Lemma 27.7 (The two presentations agree).* For all closed terms $`t,t'`: $`t\to t'` by Definition 27.3 and C.1–C.3 if and only if $`t\to_{\mathrm c}t'`.

*Proof strategy.* In the forward direction, a derivation of $`t\to t'` is a chain of congruence rules ending in one computation rule. That chain is exactly a context $`E`, so we use induction on derivations. In the backward direction we use structural induction on $`E` and add one congruence rule per layer.

*Proof.*

1. ($`\Rightarrow`) We use induction on the derivation of $`t\to t'` with the induction property $`P(D)\coloneqq\exists E,r,r'.\ t=E[r]\wedge t'=E[r']\wedge r\to_{\mathrm h}r'`.
2. Last rule is a computation rule. Each propagation rule of Definition 27.3 is E-Prop for one frame. For example, E-AppRaise1 uses $`f=\square\,t_2` and E-RaiseRaise uses $`f=\mathsf{raise}\ \square`. Every other computation rule is a head rule. Take $`E=\square`.
3. Last rule is a congruence rule, say E-App1 with premise $`t_1\to t_1'`. The induction hypothesis gives $`t_1=E_1[r]` and $`t_1'=E_1[r']` with $`r\to_{\mathrm h}r'`. Then $`t=(E_1\,t_2)[r]` and $`t'=(E_1\,t_2)[r']`, and $`E_1\,t_2` is an evaluation context. E-App2, E-If, E-Succ, E-Pred, E-IsZero, E-Raise and E-Try are handled the same way. E-App2 uses $`v_1\,E_1`, because its operator is a value.
4. ($`\Leftarrow`) We use structural induction on $`E`. If $`E=\square`, then $`r\to_{\mathrm h}r'` is an instance of a computation rule of Definition 27.3 or C.1–C.3. For E-Prop we choose the propagation rule that matches $`f`.
5. If $`E=E_1\,t_2`, the induction hypothesis gives $`E_1[r]\to E_1[r']`, and E-App1 finishes. The remaining forms of $`E` use the congruence rule of their outer layer. $`\square`

*Table 27.1 (Structural rules versus evaluation contexts).*

:::table +header
*
  * Aspect
  * Structural rules (Def. 27.3)
  * Evaluation contexts (Def. 27.6)
*
  * Where the next redex is
  * Found by the chain of congruence premises
  * Given by the decomposition $`t=E[r]`
*
  * Exception propagation
  * One rule per frame (7 rules here)
  * One rule E-Prop with a frame metavariable
*
  * Adding a construct
  * New congruence rule and new raise rule
  * One new production for $`E` and one for $`f`
*
  * Typical proof
  * Induction on the step derivation
  * Structural induction on $`E` plus a head-reduction case
*
  * Machine reading ([Ch. 16](chapter-16/index.html))
  * Implicit
  * $`E` read inside out is the CEK continuation stack $`\kappa`
*
  * Control operators (§27.6)
  * Awkward to state
  * Natural: the rule may capture $`E` itself
:::

# Safety with exceptions
%%%
tag := "ch27-s4"
%%%

Progress ([Chapter 17](chapter-17/index.html#ch17-s3), [Chapter 19](chapter-19/index.html#ch19-s3)) said that a closed well-typed term is a value or takes a step. With exceptions this statement is false: $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}`, but $`\mathsf{raise}\ 0` neither is a value nor steps. The repaired theorem adds a third outcome.

*Lemma 27.8 (Inversion for raise and try).* For every context $`\Gamma` and type $`T`:

* (a) If $`\Gamma\vdash\mathsf{raise}\ t_1:T`, then $`\Gamma\vdash t_1:T_{\mathsf{exn}}`.
* (b) If $`\Gamma\vdash\mathsf{try}\ t_1\ \mathsf{with}\ t_2:T`, then $`\Gamma\vdash t_1:T` and $`\Gamma\vdash t_2:T_{\mathsf{exn}}\to T`.

*Proof.* T-Raise and T-Try are the only rules whose conclusions have these forms. Read off the premises. $`\square`

The inversion lemmas of [Chapter 17](chapter-17/index.html#ch17-s2) and [Chapter 19](chapter-19/index.html#ch19-s2) remain true unchanged, because no new rule concludes $`\mathsf{if}`, $`\mathsf{succ}`, application and so on.

*Lemma 27.9 (Canonical forms are unchanged).* The canonical forms lemma of [Chapter 19, Lemma 19.7](chapter-19/index.html#ch19-s2) holds for the extended language.

*Proof.* The values have not changed. A typing derivation of a value ends with the same rule as before, because T-Raise and T-Try conclude only non-values. $`\square`

*Theorem 27.10 (Progress with exceptions).* If $`\vdash t:T`, then exactly one of the following holds: (i) $`t` is a value; (ii) $`t=\mathsf{raise}\ v` for some value $`v`; (iii) $`t\to t'` for some $`t'`.

*Theorem 27.11 (Preservation with exceptions).* If $`\Gamma\vdash t:T` and $`t\to t'`, then $`\Gamma\vdash t':T`.

*Corollary 27.12 (Safety).* If $`\vdash t:T` and $`t\to^*t'`, then $`t'` is not stuck. Every normal form that a closed well-typed program reaches is a value of type $`T` or an uncaught exception $`\mathsf{raise}\ v` with $`\vdash v:T_{\mathsf{exn}}`.

*Proof strategy.* Progress uses induction on derivations of $`\vdash t:T`, as in [Chapter 19](chapter-19/index.html#ch19-s3). The new ingredient is that every induction hypothesis now has three outcomes. Outcome (ii) of a subterm is always settled by a propagation rule or by E-TryRaise. Preservation uses induction on evaluation derivations $`E:t\to t'` with the induction property $`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T)`. The quantifiers $`\forall\Gamma\,\forall T` are inside $`Q(E)` so each congruence rule can apply the induction hypothesis at the subterm’s type, just as in [Chapter 19](chapter-19/index.html#ch19-s4). Uniqueness of types is never used, so the loss of uniqueness does not matter.

*Proof of Theorem 27.10.* “Exactly one” holds because values and raises are disjoint forms, and neither steps ([C.8](lambda-card/index.html#lambda-c8) and Definition 27.3). Existence uses induction on $`D:\ \vdash t:T` and a case split on the last rule.

1. *T-Var.* This case is impossible, because the context is empty.
2. *T-Abs, T-Unit, T-True, T-False, T-Zero.* The term $`t` is a value.
3. *T-If.* Here $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3` and $`\vdash t_1:\mathsf{Bool}`. The induction hypothesis on $`t_1` gives three cases. If $`t_1\to t_1'`, apply E-If. If $`t_1=\mathsf{raise}\ v`, apply E-IfRaise. If $`t_1` is a value, Lemma 27.9 gives $`\mathsf{true}` or $`\mathsf{false}`, and E-IfTrue or E-IfFalse applies.
4. *T-Succ, T-Pred, T-IsZero.* These are like step 3, with E-SuccRaise, E-PredRaise or E-IsZeroRaise for a raise. For a value we use the numeric-value clause of Lemma 27.9.
5. *T-App.* Here $`t=t_1\,t_2` with $`\vdash t_1:U\to T` and $`\vdash t_2:U`. If $`t_1` steps, apply E-App1. If $`t_1=\mathsf{raise}\ v`, apply E-AppRaise1. If $`t_1` is a value, look at $`t_2`. If $`t_2` steps, apply E-App2. If $`t_2=\mathsf{raise}\ v`, apply E-AppRaise2. If $`t_2` is a value, Lemma 27.9 gives $`t_1=\lambda x{:}U.t_{12}`, and E-AppAbs applies.
6. *T-Raise.* Here $`t=\mathsf{raise}\ t_1` with $`\vdash t_1:T_{\mathsf{exn}}`. If $`t_1` steps, apply E-Raise. If $`t_1` is a value, $`t` is in form (ii). If $`t_1=\mathsf{raise}\ v`, apply E-RaiseRaise.
7. *T-Try.* Here $`t=\mathsf{try}\ t_1\ \mathsf{with}\ t_2`. If $`t_1` steps, apply E-Try. If $`t_1` is a value, apply E-TryV. If $`t_1=\mathsf{raise}\ v`, apply E-TryRaise. $`\square`

*Proof of Theorem 27.11.* The old cases are those of [Chapter 19](chapter-19/index.html#ch19-s4). They need the weakening and substitution lemmas of [Chapter 18](chapter-18/index.html) (Lemma 18.9 and Theorem 18.11), extended by the two new forms (Exercise 27.4). Those extensions are direct, because raise and try bind nothing. The new cases follow, sorted by the rule used for the step.

1. *E-AppRaise1.* Here $`\Gamma\vdash(\mathsf{raise}\ v_{11})\,t_2:T`. By inversion for application ([Chapter 19, Lemma 19.6](chapter-19/index.html#ch19-s2)), $`\Gamma\vdash\mathsf{raise}\ v_{11}:U\to T` for some $`U`. By Lemma 27.8(a), $`\Gamma\vdash v_{11}:T_{\mathsf{exn}}`. Then T-Raise, choosing the target type $`T` in place of $`U\to T`, gives $`\Gamma\vdash\mathsf{raise}\ v_{11}:T`.
2. *E-AppRaise2, E-IfRaise, E-SuccRaise, E-PredRaise, E-IsZeroRaise, E-RaiseRaise.* These follow the same pattern: invert the outer rule to find a typing for the inner $`\mathsf{raise}\ v`, apply Lemma 27.8(a) to obtain $`\Gamma\vdash v:T_{\mathsf{exn}}`, and apply T-Raise at the target type $`T`.
3. *E-Raise, E-Try.* By Lemma 27.8, the subterm $`t_1` has type $`T_{\mathsf{exn}}` (respectively $`T`). The induction hypothesis keeps that type for $`t_1'`. Then T-Raise (respectively T-Try) applies again.
4. *E-TryV.* By Lemma 27.8(b), $`\Gamma\vdash v_1:T`.
5. *E-TryRaise.* Here $`\Gamma\vdash\mathsf{try}\ (\mathsf{raise}\ v_{11})\ \mathsf{with}\ t_2:T`. By Lemma 27.8(b), $`\Gamma\vdash\mathsf{raise}\ v_{11}:T` and $`\Gamma\vdash t_2:T_{\mathsf{exn}}\to T`. By Lemma 27.8(a), $`\Gamma\vdash v_{11}:T_{\mathsf{exn}}`. Then T-App gives $`\Gamma\vdash t_2\,v_{11}:T`. $`\square`

*Proof of Corollary 27.12.* Use induction on the number of steps. Theorem 27.11 keeps the type $`T` along the path. Theorem 27.10 classifies the final term. In case (ii), Lemma 27.8(a) types $`v` at $`T_{\mathsf{exn}}`. $`\square`

Together, Lemma 27.9, Theorems 27.10–27.11, and Corollary 27.12 form *Row 9 · Exceptions · Chapter 27* of the safety table ([C.8](lambda-card/index.html#lambda-c8)), where progress gains a third outcome for an uncaught exception $`\mathsf{raise}\ v`.

# Continuations and the CPS transformation
%%%
tag := "ch27-s5"
%%%

*Definition 27.13 (Continuation).* Let $`t=E[r]` be a closed term with a redex $`r` in evaluation context $`E`. The *continuation* of $`r` in $`t` is the context $`E`, viewed as the function $`v\mapsto E[v]` that receives the value of $`r` and finishes the computation. In [Chapter 16](chapter-16/index.html#ch16-s5) the same object is the continuation stack $`\kappa` of a CEK state: $`\kappa` lists the frames of $`E` from the innermost outward.

An exception _discards part_ of its continuation: E-Prop removes frames up to the nearest handler. The CPS transformation goes the other way. It makes the continuation _an ordinary argument_, so every function receives its continuation $`k` and calls $`k` with its result instead of returning.

*Example 27.14 (By hand).* In direct style, $`\mathsf{succ}\ (f\,0)` returns $`f\,0` to the frame $`\mathsf{succ}\ \square`. In CPS, $`f` takes an extra argument and is called as $`f'\,0\,(\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n))`. Here $`k` is the continuation of the whole expression. The frame $`\mathsf{succ}\ \square` has become the abstraction $`\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n)`.

For the transformation we restrict to the exception-free fragment with base types $`\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}`, constants $`c\in\{\mathsf{true},\mathsf{false},0,\mathsf{unit}\}`, variables, abstraction, application and $`\mathsf{if}`. Exercises 27.5–27.6 add $`\mathsf{succ}` and exceptions. We fix an *answer type* $`\mathsf{Ans}`, which may be any type. The examples take $`\mathsf{Ans}=\mathsf{Nat}`.

*Definition 27.15 (CPS translation of types and contexts).*

$$`\overline{B}=B\ \ (B\in\{\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}\})\qquad\overline{T_1\to T_2}=\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}`

$`\overline{\Gamma}` applies the bar to every binding of $`\Gamma`. A function now takes its argument and a continuation for its result, and returns an answer.

_Freshness convention._ The translation introduces new variables $`k,f,a,b`. In this chapter, *fresh* means two things: (1) the variable occurs nowhere in the source term and has not been used anywhere else in the whole generation of the translation, including the translations of all subterms; (2) at each clause, the sets of variables generated by the translations of the distinct immediate subterms are pairwise disjoint, and they are disjoint from the variables generated at the clause itself. This is stronger than alpha-equivalence needs, and makes every context extension $`\overline{\Gamma},k{:}\cdots` in the proof below well formed without renaming.

*Definition 27.16 (Plotkin-style CBV CPS translation).* The translation is defined by recursion on a typing derivation $`\Gamma\vdash t:T`. The annotations are read off the derivation. A value translation $`\Psi` is defined on variables, constants and abstractions:

$$`\Psi(x)=x\qquad\Psi(c)=c\qquad\Psi(\lambda x{:}T_1.t)=\lambda x{:}\overline{T_1}.\,\mathcal C[t]`

The term translation $`\mathcal C`, with $`k,f,a,b` fresh, is:

$$`\begin{aligned}
\mathcal C[w]&=\lambda k{:}\overline{T}\to\mathsf{Ans}.\ k\,\Psi(w)&&(w\text{ a variable, constant or abstraction of type }T)\\
\mathcal C[t_1\,t_2]&=\lambda k{:}\overline{T}\to\mathsf{Ans}.\ \mathcal C[t_1]\,(\lambda f{:}\overline{T_{11}\to T}.\ \mathcal C[t_2]\,(\lambda a{:}\overline{T_{11}}.\ f\,a\,k))\\
\mathcal C[\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3]&=\lambda k{:}\overline{T}\to\mathsf{Ans}.\ \mathcal C[t_1]\,(\lambda b{:}\mathsf{Bool}.\ \mathsf{if}\ b\ \mathsf{then}\ \mathcal C[t_2]\,k\ \mathsf{else}\ \mathcal C[t_3]\,k)
\end{aligned}`

In the application clause, $`T_{11}` is the argument type in the T-App instance. In this fragment types are unique (TAPL §9.3), so $`\mathcal C[t]` depends only on $`t` and $`\Gamma`.

*Lemma 27.17 (Free variables).* $`\mathrm{FV}(\mathcal C[t])=\mathrm{FV}(t)`, and $`\mathrm{FV}(\Psi(w))=\mathrm{FV}(w)`.

*Proof.* Use simultaneous structural induction. Every generated variable is bound where it is introduced, and by the freshness convention it is never the same as a source variable. $`\square`

*Theorem 27.18 (CPS preserves typing).* For every derivation $`\Gamma\vdash t:T` of the fragment:

* (a) if $`t` is a variable, constant or abstraction, then $`\overline{\Gamma}\vdash\Psi(t):\overline{T}`;
* (b) $`\overline{\Gamma}\vdash\mathcal C[t]:(\overline{T}\to\mathsf{Ans})\to\mathsf{Ans}`.

*Proof strategy.* We use simultaneous induction on derivations of $`\Gamma\vdash t:T`. Part (a) for an abstraction needs (b) for its body, and (b) for a value form needs (a). Each case builds the target derivation by T-Abs and T-App and checks that the types match. The only structural facts we need are weakening ([Chapter 18, Lemma 18.9](chapter-18/index.html#ch18-s2)) for the fresh variables and Lemma 27.17.

*Proof.*

1. *(a) T-Var.* $`x{:}T\in\Gamma` gives $`x{:}\overline{T}\in\overline{\Gamma}`, so T-Var applies.
2. *(a) Constants.* $`\overline{B}=B`, so the same axiom applies.
3. *(a) T-Abs.* From $`\Gamma,x{:}T_1\vdash t:T_2`, the induction hypothesis (b) gives $`\overline{\Gamma},x{:}\overline{T_1}\vdash\mathcal C[t]:(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}`. T-Abs gives the type $`\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}=\overline{T_1\to T_2}`.
4. *(b) for $`w` a value form.* Let $`\Delta=\overline{\Gamma},k{:}\overline{T}\to\mathsf{Ans}`. This context is well formed because $`k` is fresh. From (a) and weakening (Lemma 18.9), $`\Delta\vdash\Psi(w):\overline{T}`. Then T-App gives $`\Delta\vdash k\,\Psi(w):\mathsf{Ans}`, and T-Abs finishes.
5. *(b) T-App.* We have $`\Gamma\vdash t_1:T_{11}\to T` and $`\Gamma\vdash t_2:T_{11}`. Set $`\Delta_1=\overline{\Gamma},k{:}\overline{T}\to\mathsf{Ans}`, $`\Delta_2=\Delta_1,f{:}\overline{T_{11}\to T}`, and $`\Delta_3=\Delta_2,a{:}\overline{T_{11}}`. All three contexts are well formed because $`k,f,a` are fresh and pairwise distinct. Since $`\overline{T_{11}\to T}=\overline{T_{11}}\to(\overline{T}\to\mathsf{Ans})\to\mathsf{Ans}`, two uses of T-App give $`\Delta_3\vdash f\,a\,k:\mathsf{Ans}`.
6. Abstract $`a` to get $`\Delta_2\vdash\lambda a{:}\overline{T_{11}}.\,f\,a\,k:\overline{T_{11}}\to\mathsf{Ans}`. By the induction hypothesis on $`t_2`, $`\overline{\Gamma}\vdash\mathcal C[t_2]:(\overline{T_{11}}\to\mathsf{Ans})\to\mathsf{Ans}`; applying weakening (Lemma 18.9) first for $`k` and then for $`f` yields $`\Delta_2\vdash\mathcal C[t_2]:(\overline{T_{11}}\to\mathsf{Ans})\to\mathsf{Ans}`. Then T-App gives $`\Delta_2\vdash\mathcal C[t_2]\,(\lambda a{:}\overline{T_{11}}.\,f\,a\,k):\mathsf{Ans}`.
7. Abstract $`f` to get $`\Delta_1\vdash\lambda f{:}\overline{T_{11}\to T}.\,\mathcal C[t_2]\,(\lambda a{:}\overline{T_{11}}.\,f\,a\,k):\overline{T_{11}\to T}\to\mathsf{Ans}`. By the induction hypothesis on $`t_1` and weakening by $`k`, $`\Delta_1\vdash\mathcal C[t_1]:(\overline{T_{11}\to T}\to\mathsf{Ans})\to\mathsf{Ans}`. T-App gives type $`\mathsf{Ans}`, and abstracting $`k` finishes.
8. *(b) T-If.* Under $`\Delta_1,b{:}\mathsf{Bool}`, weakening the induction hypotheses on $`t_2` and $`t_3` by $`k` and $`b` and applying T-App gives $`\Delta_1,b{:}\mathsf{Bool}\vdash\mathcal C[t_i]\,k:\mathsf{Ans}` for $`i\in\{2,3\}`. T-If gives $`\mathsf{Ans}`, and abstracting $`b`, applying $`\mathcal C[t_1]` (weakened by $`k`, using $`\overline{\mathsf{Bool}}=\mathsf{Bool}`), and abstracting $`k` finishes as in step 7. $`\square`

*Example 27.19 (Administrative steps).* Let $`V=\Psi(\lambda x{:}\mathsf{Nat}.x)=\lambda x{:}\mathsf{Nat}.\lambda k_2{:}\mathsf{Nat}\to\mathsf{Nat}.\,k_2\,x` and $`\mathit{id}=\lambda y{:}\mathsf{Nat}.y`. In direct style, $`(\lambda x{:}\mathsf{Nat}.x)\,0\to 0` in one step. In CPS, writing $`k_0,k_1,k_3` for the fresh continuation variables (with types omitted for readability), $`\mathcal C[(\lambda x{:}\mathsf{Nat}.x)\,0]\,\mathit{id}` reaches $`0` in eight steps:

$$`\begin{aligned}
&\bigl(\lambda k_0.\,(\lambda k_1.\,k_1\,V)\,(\lambda f.\,(\lambda k_3.\,k_3\,0)\,(\lambda a.\,f\,a\,k_0))\bigr)\,\mathit{id}\\
\to\ &(\lambda k_1.\,k_1\,V)\,(\lambda f.\,(\lambda k_3.\,k_3\,0)\,(\lambda a.\,f\,a\,\mathit{id}))\\
\to\ &(\lambda f.\,(\lambda k_3.\,k_3\,0)\,(\lambda a.\,f\,a\,\mathit{id}))\,V\\
\to\ &(\lambda k_3.\,k_3\,0)\,(\lambda a.\,V\,a\,\mathit{id})\\
\to\ &(\lambda a.\,V\,a\,\mathit{id})\,0\\
\to\ &V\,0\,\mathit{id}\\
\to\ &(\lambda k_2.\,k_2\,0)\,\mathit{id}\\
\to\ &\mathit{id}\,0\\
\to\ &0.
\end{aligned}`

Only the sixth step $`V\,0\to\lambda k_2.k_2\,0` (under E-App1) corresponds to the source redex. The other seven steps are *administrative*: they move values into continuations. The subscripts on $`k_0,k_1,k_2,k_3` show the freshness convention at work.

*Theorem 27.20 (Simulation; Plotkin 1975; statement only).* For a closed term $`t` of the fragment with $`\vdash t:\mathsf{Nat}` and $`\mathsf{Ans}=\mathsf{Nat}`, and every numeric value $`nv`: $`t\to^*nv` if and only if $`\mathcal C[t]\,(\lambda y{:}\mathsf{Nat}.y)\to^*nv`. Moreover, the CPS program gives the same answer under call by name. Its evaluation order is fixed by the program text, not by the strategy.

This chapter does not prove Theorem 27.20. The standard proof relates each source step to a nonempty sequence of target steps, modulo administrative redexes. See Solutions and Further Reading.

*Table 27.2 (Direct style versus CPS).*

:::table +header
*
  * Aspect
  * Direct style
  * CPS
*
  * Where the rest of the computation lives
  * Implicit: evaluation context $`E` / CEK stack $`\kappa`
  * Explicit argument $`k:\overline{T}\to\mathsf{Ans}`
*
  * Function type
  * $`T_1\to T_2`
  * $`\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}`
*
  * Returning
  * Value replaces the redex
  * Call $`k\,v`
*
  * Calls
  * Nested; need a stack
  * All calls are tail calls
*
  * Evaluation order
  * Fixed by the strategy (CBV here)
  * Fixed by the text; CBV and CBN agree (Theorem 27.20)
*
  * Intermediate results
  * Anonymous
  * Named by bound variables ($`f,a,b`)
*
  * Cost
  * One step per redex
  * Extra administrative steps (Example 27.19)
*
  * Control operators
  * Need new rules over $`E`
  * Definable by using $`k` (§27.6)
:::

*Table 27.3 (Exceptions versus first-class continuations).*

:::table +header
*
  * Aspect
  * Exceptions (§27.2)
  * `call/cc` (§27.6)
*
  * Effect on the context
  * Discards frames up to the nearest handler
  * Copies the whole context into a value
*
  * Direction
  * Escape outward only
  * Can re-enter a context already left
*
  * Typing
  * T-Raise: any result type
  * Peirce’s law $`((A\to B)\to A)\to A`
*
  * CPS image
  * Second (handler) continuation
  * Continuation used more than once
:::

# A taste of call/cc
%%%
tag := "ch27-s6"
%%%

CPS makes $`k` an ordinary variable, so a program can store it. The operator $`\mathsf{callcc}` hands the current continuation to its argument. We give it only through its CPS translation:

$$`\mathcal C[\mathsf{callcc}\ t]=\lambda k{:}\overline{A}\to\mathsf{Ans}.\ \mathcal C[t]\,(\lambda f{:}\overline{(A\to B)\to A}.\ f\,(\lambda a{:}\overline{A}.\lambda k'{:}\overline{B}\to\mathsf{Ans}.\,k\,a)\,k)`

The reified continuation $`\lambda a{:}\overline{A}.\lambda k'{:}\overline{B}\to\mathsf{Ans}.\,k\,a` ignores its own continuation $`k'` and jumps back to $`k`. Under $`\overline{\Gamma},k{:}\overline{A}\to\mathsf{Ans},a{:}\overline{A},k'{:}\overline{B}\to\mathsf{Ans}`, T-App gives $`k\,a:\mathsf{Ans}`, so two uses of T-Abs give this reified continuation the type $`\overline{A}\to(\overline{B}\to\mathsf{Ans})\to\mathsf{Ans}=\overline{A\to B}` for _every_ $`B`. Following step 5 of Theorem 27.18, when $`\Gamma\vdash t:(A\to B)\to A`, the translated term $`\mathcal C[\mathsf{callcc}\ t]` has type $`(\overline{A}\to\mathsf{Ans})\to\mathsf{Ans}`, matching $`\Gamma\vdash\mathsf{callcc}\ t:A`. Under the Curry–Howard correspondence ([Chapter 20](chapter-20/index.html#ch20-s4)), this type $`((A\to B)\to A)\to A` is Peirce’s law, which is not intuitionistically provable. Control operators thus correspond to classical logic (Griffin 1990). We stop here: reduction rules for `callcc` over evaluation contexts, and its interaction with types and state, lie outside this book.

# Scope, counterexamples and bridge
%%%
tag := "ch27-s7"
%%%

* *Uniqueness of types fails.* We have $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}` and $`\vdash\mathsf{raise}\ 0:\mathsf{Bool}`. The type checker of [Chapter 22](chapter-22/index.html) must either take an expected type as input or assign a fresh type variable to the result of raise (Exercise 27.2). The proofs of §27.4 never used uniqueness.
* *Progress in its old form is false.* The closed term $`\mathsf{raise}\ 0` is a well-typed normal form that is not a value. Theorem 27.10 needs outcome (ii).
* *A wrongly typed handler.* $`\mathsf{try}\ \mathsf{true}\ \mathsf{with}\ \lambda e{:}\mathsf{Nat}.0` is rejected by T-Try, because the handler’s result type Nat differs from Bool. If it were accepted, the body would return Bool while a raise would return Nat, and preservation would fail for E-TryRaise.
* *The exception type is global.* All raises share $`T_{\mathsf{exn}}`. ML’s extensible type `exn` and Java’s checked exceptions need more machinery (see Solutions and Further Reading).
* *CPS is defined here only for the exception-free CBV fragment.* Call-by-name CPS uses different clauses.
* *Bridge to Chapter 28.* In $`\mathcal C[t]`, each continuation variable $`k` is used exactly once on every branch (in the if clause, once in each branch). `callcc` duplicates $`k`. [Chapter 28](chapter-28/index.html) turns “used exactly once” into a typing discipline, and the linearity of continuations is one of its motivating examples.
* *Bridge to Chapter 29.* Corollary 27.12 changes the slogan “well-typed programs do not go wrong”: they may now also end with an uncaught exception. [Chapter 29](chapter-29/index.html) collects which outcomes and premises each extension of Part 2 adds.

## Composing State and Exceptions
%%%
tag := "ch27-s7-effects"
%%%

Suppose a reference cell `r` initially holds `0`. Combine the references of [Chapter 25](chapter-25/index.html) with exceptions for a thought experiment. What does the handler read in this pseudocode?

```
try   r := 1
      raise 7
with  λe. !r
```

Recall sequencing in [Chapter 7](chapter-07/index.html#ch07-s2). If the first computation diverges, $`\bot` propagates and the next computation never starts. With exceptions, too, only a normal return passes its value and state to the next computation. An exception skips ahead to a handler. Which state goes with it?

Let $`S` be the set of states, $`A` the set of return values and $`E` the set of exceptions. For terminating computations, compare two state transformers. To include divergence, add $`\bot` to each entire output type.

* $`S\to (A+E)\times S`. Either outcome carries a state. For a state consisting of this one cell, the body returns $`(\mathsf{inr}\ 7,1)`. The handler reads `1`, as it would with ordinary mutable references.
* $`S\to (A\times S)+E`. Only success carries a state. The body returns $`\mathsf{inr}\ 7`. A transactional handler saves the entry state and resumes there on failure, so it reads `0`. The exception alone cannot restore the cell.

Moving the state across the sum changes what the handler can observe. This is one question to bring to [Chapter 37](chapter-37/index.html#ch37-s7), where handlers give meaning to effectful operations.

# Exercises
%%%
tag := "ch27-ex"
number := false
%%%

*27.1.* (★) Evaluate $`\mathsf{try}\ (\mathsf{if}\ \mathsf{iszero}\ (\mathsf{raise}\ 0)\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\ \mathsf{with}\ \lambda e{:}\mathsf{Nat}.\mathsf{succ}\ (\mathsf{succ}\ e)`. Name every rule, and also give each step’s context $`E` and frame $`f` in the form of Definition 27.6. _Hint:_ E-IsZeroRaise, then E-IfRaise, then E-TryRaise; the answer is $`\mathsf{succ}\ (\mathsf{succ}\ 0)`.

*27.2.* (★) Give the derivations of $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}` and $`\vdash\mathsf{raise}\ 0:\mathsf{Bool}`. Then adapt the constraint generation of [Chapter 22](chapter-22/index.html#ch22-s2) to raise. _Hint:_ raise gets a type variable that is fresh in the sense of §27.5.

*27.3.* (★★) Write out every case of Lemma 27.7, including E-Raise and E-Try. _Hint:_ define $`E[t]` by structural recursion on $`E` first.

*27.4.* (★★) Extend the weakening and substitution lemmas of [Chapter 18](chapter-18/index.html) to raise and try. Then explain what goes wrong for preservation if $`T_{\mathsf{exn}}` may mention a type variable bound by a $`\lambda X` of [Chapter 26](chapter-26/index.html). _Hint:_ an exception value can leave the scope of its type variable.

*27.5.* (★★) Give $`\mathcal C[\mathsf{succ}\ t]` and prove its case of Theorem 27.18. _Hint:_ $`\lambda k.\,\mathcal C[t]\,(\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n))`.

*27.6.* (★★★) Design a _double-barrelled_ CPS for a base exception type $`T_{\mathsf{exn}}` (such as $`\mathsf{Nat}` or $`\mathsf{Bool}`, so $`\overline{T_{\mathsf{exn}}}=T_{\mathsf{exn}}` and the arrow clause below is well founded without recursive types). Each term of type $`T` receives a normal continuation $`k:\overline{T}\to\mathsf{Ans}` and a handler continuation $`h:T_{\mathsf{exn}}\to\mathsf{Ans}`, with $`\overline{T_1\to T_2}=\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`. Give the clauses for raise and try and prove type preservation. _Hint:_ raise calls $`h`; try installs a new $`h` that calls the translated handler with the old $`k` and $`h`.

*27.7.* (★★) Prove that the one-step relation of Definition 27.3 is deterministic, extending the determinacy theorem of [Chapter 15](chapter-15/index.html#ch15-s3). _Hint:_ the delicate case is a value or raise next to a raise, for example E-AppRaise1 against E-App1.

*27.8.* (★★) Prove by structural induction on $`t` that every $`k` introduced by Definition 27.16 occurs exactly once in each branch of $`\mathcal C[t]`. Show that the `callcc` clause of §27.6 violates this. _Hint:_ count occurrences of $`k` in $`\lambda a.\lambda k'.k\,a` and in $`f\,(\cdots)\,k`.

::::proofExercise
(a) Prove the T-App, T-Raise and T-Try cases of Theorem 27.10 (progress with exceptions), checking all three induction-hypothesis outcomes for each subterm. (b) Prove steps 1, 4 and 5 of Theorem 27.11 (E-AppRaise1, E-TryV, E-TryRaise) and explain why E-AppRaise1 needs T-Raise to re-choose the result type. (c) Prove the T-App case of Theorem 27.18 (steps 5–7), explicitly naming the context at each weakening step.

:::disclosure
Proof outline

Theorem 27.10: for T-App, split on $`t_1` (steps → E-App1; raise → E-AppRaise1; value → split on $`t_2` into E-App2, E-AppRaise2, or canonical forms + E-AppAbs). Theorem 27.11: E-AppRaise1 inverts T-App to get $`\mathsf{raise}\ v_{11}:U\to T`, then Lemma 27.8(a) extracts $`v_{11}:T_{\mathsf{exn}}`, and T-Raise retypes $`\mathsf{raise}\ v_{11}` at $`T`. Theorem 27.18: weaken $`\mathcal C[t_2]` from $`\overline{\Gamma}` to $`\overline{\Gamma},k,f` (two uses of Lemma 18.9) and $`\mathcal C[t_1]` to $`\overline{\Gamma},k` (one use of Lemma 18.9), using freshness so every extension is well formed.
:::
::::

# Reading for the Seminar
%%%
tag := "ch27-seminar"
number := false
%%%

*Definitions · 10 minutes.* Write Definitions 27.1, 27.4 and 27.5 on the board, and trace Example 27.2 both with structural rules (Definition 27.3) and with evaluation contexts (Definition 27.6).

*Joint proof · 30 minutes.* Prove the T-App, T-Raise and T-Try cases of Theorem 27.10 and the E-AppRaise1 and E-TryRaise cases of Theorem 27.11. Then walk through Definition 27.16 and steps 5–7 of Theorem 27.18 (the T-App case of CPS type preservation).

*Proof review · 20 minutes.* Trace Example 27.19 to separate the source redex from administrative steps, compare Table 27.2 and Table 27.3, and discuss Exercise 27.8 as the bridge to Chapter 28. Lemma 27.7 and the remaining cases of Theorems 27.10–27.11 are self-study.

*Facilitator’s hint.* Ask why Theorem 27.11 still works even though uniqueness of types fails: E-AppRaise1 actually _benefits_ from T-Raise being polymorphic in its conclusion type $`T`.

# Solutions and Further Reading
%%%
tag := "ch27-sol"
number := false
%%%

*27.1.* Let $`h=\lambda e{:}\mathsf{Nat}.\mathsf{succ}\ (\mathsf{succ}\ e)`. Step 1: E-IsZeroRaise under E-If and E-Try ($`E=\mathsf{try}\ (\mathsf{if}\ \square\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\ \mathsf{with}\ h`, $`f=\mathsf{iszero}\ \square`) gives $`\mathsf{try}\ (\mathsf{if}\ \mathsf{raise}\ 0\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\ \mathsf{with}\ h`. Step 2: E-IfRaise under E-Try ($`E=\mathsf{try}\ \square\ \mathsf{with}\ h`, $`f=\mathsf{if}\ \square\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`) gives $`\mathsf{try}\ (\mathsf{raise}\ 0)\ \mathsf{with}\ h`. Step 3: E-TryRaise ($`E=\square`) gives $`h\,0`. Step 4: E-AppAbs ($`E=\square`) gives $`\mathsf{succ}\ (\mathsf{succ}\ 0)`.

*27.2.* Both derivations use T-Zero to derive $`\vdash 0:\mathsf{Nat}` ($`T_{\mathsf{exn}}=\mathsf{Nat}`) and then T-Raise with $`T=\mathsf{Nat}` and $`T=\mathsf{Bool}` respectively. For constraint typing, add $`\textsf{CT-Raise}`: from $`\Gamma\vdash t_1:T_1\mid_{\mathcal X}C` and a fresh type variable $`X`, conclude $`\Gamma\vdash\mathsf{raise}\ t_1:X\mid_{\mathcal X\cup\{X\}}C\cup\{T_1=T_{\mathsf{exn}}\}`.

*27.3.* Define $`E[t]` by structural recursion on $`E`: $`\square[t]=t`, $`(E_1\,t_2)[t]=(E_1[t])\,t_2`, $`(v_1\,E_2)[t]=v_1\,(E_2[t])`, $`(\mathsf{raise}\ E_1)[t]=\mathsf{raise}\ (E_1[t])`, $`(\mathsf{try}\ E_1\ \mathsf{with}\ t_2)[t]=\mathsf{try}\ (E_1[t])\ \mathsf{with}\ t_2`, and similarly for $`\mathsf{if}`, $`\mathsf{succ}`, $`\mathsf{pred}`, $`\mathsf{iszero}`. In ($`\Rightarrow`), E-Raise wraps $`E_1` in $`\mathsf{raise}\ E_1` and E-Try wraps $`E_1` in $`\mathsf{try}\ E_1\ \mathsf{with}\ t_2`. In ($`\Leftarrow`), structural induction on $`E` applies E-Raise for $`\mathsf{raise}\ E_1` and E-Try for $`\mathsf{try}\ E_1\ \mathsf{with}\ t_2`.

*27.4.* In both weakening (Lemma 18.9) and substitution (Theorem 18.11), neither `raise` nor `try` binds variables, so the T-Raise and T-Try cases apply the induction hypotheses directly to the immediate subterms and reapply the rule. If $`T_{\mathsf{exn}}` could mention a type variable $`X` bound by $`\lambda X` (or an existential package), raising a value of type $`X` out of the scope of $`X` would produce a value whose type is no longer well formed in the outer context, breaking preservation (just like the leaking client of [Chapter 26, Theorem 26.9](chapter-26/index.html#ch26-s3)).

*27.5.* Define $`\mathcal C[\mathsf{succ}\ t]=\lambda k{:}\mathsf{Nat}\to\mathsf{Ans}.\,\mathcal C[t]\,(\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n))` with $`k,n` fresh. Under $`\overline{\Gamma},k{:}\mathsf{Nat}\to\mathsf{Ans},n{:}\mathsf{Nat}`, T-Succ gives $`\mathsf{succ}\ n:\mathsf{Nat}`, T-App gives $`k\,(\mathsf{succ}\ n):\mathsf{Ans}`, and T-Abs gives $`\lambda n.\,k\,(\mathsf{succ}\ n):\mathsf{Nat}\to\mathsf{Ans}`. Weakening the induction hypothesis $`\overline{\Gamma}\vdash\mathcal C[t]:(\mathsf{Nat}\to\mathsf{Ans})\to\mathsf{Ans}` by $`k`, applying T-App, and abstracting $`k` yields $`\overline{\Gamma}\vdash\mathcal C[\mathsf{succ}\ t]:(\mathsf{Nat}\to\mathsf{Ans})\to\mathsf{Ans}`.

*27.6.* Fix a base exception type $`T_{\mathsf{exn}}` (so $`\overline{T_{\mathsf{exn}}}=T_{\mathsf{exn}}`; allowing higher-order $`T_{\mathsf{exn}}` would make $`\overline{T_{\mathsf{exn}}}` appear recursively inside $`\overline{T_1\to T_2}` and require recursive types from [Chapter 21](chapter-21/index.html#ch21-s6)). With $`\mathcal C[t]:(\overline{T}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`, define $`\mathcal C[\mathsf{raise}\ t_1]=\lambda k{:}\overline{T}\to\mathsf{Ans}.\,\lambda h{:}T_{\mathsf{exn}}\to\mathsf{Ans}.\,\mathcal C[t_1]\,h\,h` (passing $`h` as both the normal continuation for $`t_1`’s payload of type $`\overline{T_{\mathsf{exn}}}=T_{\mathsf{exn}}` and the handler if $`t_1` itself raises) and $`\mathcal C[\mathsf{try}\ t_1\ \mathsf{with}\ t_2]=\lambda k{:}\overline{T}\to\mathsf{Ans}.\,\lambda h{:}T_{\mathsf{exn}}\to\mathsf{Ans}.\,\mathcal C[t_1]\,k\,(\lambda e{:}T_{\mathsf{exn}}.\,\mathcal C[t_2]\,(\lambda f{:}\overline{T_{\mathsf{exn}}\to T}.\,f\,e\,k\,h)\,h)`. Under $`\Delta=\overline{\Gamma},k{:}\overline{T}\to\mathsf{Ans},h{:}T_{\mathsf{exn}}\to\mathsf{Ans}`, both clauses type-check by weakening the induction hypotheses ($`\mathcal C[t_1]` for raise has type $`(T_{\mathsf{exn}}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`; in try, $`f\,e\,k\,h:\mathsf{Ans}` uses $`\overline{T_{\mathsf{exn}}\to T}=T_{\mathsf{exn}}\to(\overline{T}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`) and applying T-App and T-Abs.

*27.7.* Induct on the derivation of $`t\to t'`, quantifying $`\forall t''.\ t\to t''\Rightarrow t'=t''`. Values and uncaught exceptions $`\mathsf{raise}\ v` are normal forms (neither can step), so E-AppRaise1 cannot overlap with E-App1 (since $`\mathsf{raise}\ v_{11}` cannot step), nor with E-App2 or E-AppAbs (since $`\mathsf{raise}\ v_{11}` is not a value). Likewise E-AppRaise2 cannot overlap with E-App1 (since $`v_1` cannot step), E-App2 (since $`\mathsf{raise}\ v_{21}` cannot step), or E-AppAbs (since $`\mathsf{raise}\ v_{21}` is not a value). E-TryV, E-TryRaise, and E-Try are mutually exclusive for the same reason.

*27.8.* By structural induction on $`t`: in $`\mathcal C[w]=\lambda k.\,k\,\Psi(w)`, $`k` occurs once in $`k\,\Psi(w)` and not in $`\Psi(w)` (freshness); in $`\mathcal C[t_1\,t_2]`, $`k` occurs once in $`f\,a\,k` and nowhere in $`\mathcal C[t_1]` or $`\mathcal C[t_2]`; in $`\mathcal C[\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3]`, $`k` occurs once in the then-branch $`\mathcal C[t_2]\,k` and once in the else-branch $`\mathcal C[t_3]\,k`. In $`\mathcal C[\mathsf{callcc}\ t]`, $`k` occurs twice in the same branch: once inside $`\lambda a.\lambda k'.\,k\,a` and once as the final argument of $`f\,(\cdots)\,k`.

*Further reading.* Pierce, _Types and Programming Languages_, Ch. 14, presents errors and exceptions with structural rules (TAPL names T-Raise as T-Exn). Felleisen and Hieb, “The revised report on the syntactic theories of sequential control and state” (1992), and Wright and Felleisen, “A syntactic approach to type soundness” (1994), develop evaluation contexts. Plotkin, “Call-by-name, call-by-value and the λ-calculus” (1975), introduces CBV CPS and proves simulation and strategy indifference. Danvy and Filinski, “Representing control” (1992), remove administrative redexes. Griffin, “A formulae-as-types notion of control” (1990), types `call/cc`. Appel, _Compiling with Continuations_ (1992), uses CPS as a compiler intermediate language. Harper, _Practical Foundations for Programming Languages_, has chapters on exceptions and continuations.

# Sources and Formalization
%%%
tag := "ch27-notes"
number := false
%%%

Pierce, _Types and Programming Languages_, Ch. 14 (exceptions; TAPL names T-Raise as T-Exn), Felleisen and Hieb (1992) and Wright and Felleisen (1994) (evaluation contexts), Plotkin (1975) (CBV CPS), and Griffin (1990) (`call/cc`). [Source sections](lambda-card/index.html#lambda-sources)

* *Lemma 27.7.* Corresponds to Felleisen–Hieb (1992) / Wright–Felleisen (1994). Paper proof only ([§27.3](chapter-27/index.html#ch27-s3); full cases in Exercise 27.3).
* *Lemma 27.8.* Corresponds to TAPL §14.3. Paper proof only ([§27.4](chapter-27/index.html#ch27-s4)).
* *Lemma 27.9.* Extends [Chapter 19, Lemma 19.7](chapter-19/index.html#ch19-s2). Paper proof only ([§27.4](chapter-27/index.html#ch27-s4)).
* *Theorem 27.10.* Corresponds to TAPL §14.3. Paper proof only ([§27.4](chapter-27/index.html#ch27-s4)).
* *Theorem 27.11.* Corresponds to TAPL §14.3. Paper proof only ([§27.4](chapter-27/index.html#ch27-s4)).
* *Corollary 27.12.* Formulated in this book from Theorems 27.10–27.11. Paper proof only ([§27.4](chapter-27/index.html#ch27-s4)).
* *Lemma 27.17.* Formulated in this book for the CBV CPS fragment. Paper proof only ([§27.5](chapter-27/index.html#ch27-s5)).
* *Theorem 27.18.* Adapted from Plotkin (1975) to the typed fragment. Paper proof only ([§27.5](chapter-27/index.html#ch27-s5)).
* *Theorem 27.20.* Source: Plotkin (1975). Stated without proof ([§27.5](chapter-27/index.html#ch27-s5)).

No Lean module covers this chapter yet; all proofs in this chapter are paper proofs.
