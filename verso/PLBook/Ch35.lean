import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Computational Adequacy I: Statement and Formal Approximation" =>
%%%
tag := "ch35"
file := "chapter-35"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF), building on the PCF syntax, evaluation and denotational semantics of [Chapter 34](chapter-34/index.html) and the Scott induction of [Chapter 33](chapter-33/index.html).

*Goal.* State computational adequacy for PCF, separate it from soundness, and build its proof tool: the formal approximation relation $`d\lhd_T t`, the third rung of the logical-relations ladder after [Chapters 30–31](chapter-30/index.html).

*Next.* [Chapter 36](chapter-36/index.html) proves the fundamental theorem of $`\lhd_T` and derives adequacy; [Chapter 37](chapter-37/index.html) applies adequacy to contextual equivalence and full abstraction.
:::

*Lean 4* · Paper proof only (4 numbered results: Theorem 35.2, Corollary 35.3, Lemma 35.8, Lemma 35.9; see [Sources and Formalization](chapter-35/index.html#ch35-notes)).

# Soundness and adequacy
%%%
tag := "ch35-s1"
%%%

## Motivation: a meaning that promises an evaluation
%%%
tag := "ch35-s1-motivation"
%%%

Chapter 34 computed the meaning of the term $`K\,\overline{1}` without evaluating it and obtained the number 0. Separately, it found an evaluation of $`K\,\overline{1}` to the numeral $`\overline{0}`. Was that evaluation guaranteed once the meaning was known? A compiler engineer faces the same question whenever an optimizer rewrites code using an algebraic model: if the model says “this expression is 0”, must the running program actually produce 0, or could it loop? This chapter states the guarantee, called *computational adequacy*, and builds the tool for its proof.

Recall the countdown program of Chapter 34:

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\,(\mathsf{pred}\ x),\qquad K=\mathsf{fix}\ G.`

Write $`\overline{n}` for the numeral with $`n` successors: $`\overline{0}=0` and $`\overline{n+1}=\mathsf{succ}\ \overline{n}`. The values of type $`\mathsf{Nat}` are exactly the numerals, a numeral evaluates only to itself, and $`\llbracket \overline{n}\rrbracket =n`.

## Intuition: computing $`\llbracket K\,\overline{1}\rrbracket` by approximation
%%%
tag := "ch35-s1-intuition"
%%%

*Example 35.1 (Kleene approximants of $`K`).* Chapter 34 computed $`\llbracket K\rrbracket` as the least upper bound of the increasing sequence $`g_0\sqsubseteq g_1\sqsubseteq\cdots` in $`\llbracket \mathsf{Nat}\to\mathsf{Nat}\rrbracket` given by $`g_0=\bot` and $`g_{j+1}=\llbracket G\rrbracket (g_j)`. Concretely (Table 35.1):

*Table 35.1 (Kleene approximants of the countdown $`K`).*

:::table +header
*
  * $`j`
  * $`g_j(0)`
  * $`g_j(1)`
  * $`g_j(2)`
  * $`g_j(\bot)`
*
  * 0
  * $`\bot`
  * $`\bot`
  * $`\bot`
  * $`\bot`
*
  * 1
  * 0
  * $`\bot`
  * $`\bot`
  * $`\bot`
*
  * 2
  * 0
  * 0
  * $`\bot`
  * $`\bot`
*
  * 3
  * 0
  * 0
  * 0
  * $`\bot`
:::

In general $`g_j(k)=0` if $`k<j`, $`g_j(k)=\bot` if $`k\ge j`, and $`g_j(\bot)=\bot`. Hence $`\llbracket K\,\overline{1}\rrbracket =\llbracket K\rrbracket (1)=0`. Chapter 34 also gave a derivation of $`K\,\overline{1}\Downarrow\overline{0}`: B-Fix unfolds $`K` to $`G\,K`, B-App evaluates to the body with $`x:=\overline{1}`, the conditional takes the else branch, and one more round through B-Fix and B-App returns $`0`.

The two results agree. In one direction the agreement holds for every closed term.

*Theorem 34.11 (Soundness of evaluation), restated.* For every type $`T`, every closed term $`t` with $`\vdash t:T` and every value $`v`, if $`t\Downarrow v` then $`\llbracket t\rrbracket =\llbracket v\rrbracket`.

This is [Chapter 34, Theorem 34.11](chapter-34/index.html#ch34-s4), restated (it is not renumbered here). Its proof is an induction on the derivation of $`t\Downarrow v`. At type $`\mathsf{Nat}` soundness says: if $`t\Downarrow\overline{n}` then $`\llbracket t\rrbracket =n`. It says nothing about a term for which no derivation is known. The converse direction holds at the *ground types* $`\mathsf{Nat}` and $`\mathsf{Bool}`. Recall that $`\llbracket \mathsf{Bool}\rrbracket` is the flat domain with elements $`\bot`, $`\mathrm{tt}` and $`\mathrm{ff}`, with $`\llbracket \mathsf{true}\rrbracket =\mathrm{tt}` and $`\llbracket \mathsf{false}\rrbracket =\mathrm{ff}`.

## Statement
%%%
tag := "ch35-s1-statement"
%%%

*Theorem 35.2 (Computational adequacy).* Let $`t` be a closed term.

1. For every $`n\in\mathbb{N}`: if $`\vdash t:\mathsf{Nat}` and $`\llbracket t\rrbracket =n`, then $`t\Downarrow\overline{n}`.
2. If $`\vdash t:\mathsf{Bool}` and $`\llbracket t\rrbracket =\mathrm{tt}`, then $`t\Downarrow\mathsf{true}`; if $`\vdash t:\mathsf{Bool}` and $`\llbracket t\rrbracket =\mathrm{ff}`, then $`t\Downarrow\mathsf{false}`.

This is Theorem 31 of the Cambridge notes. Its proof occupies [Chapter 36](chapter-36/index.html).

*Corollary 35.3 (Agreement at ground type).* For every closed term $`t` with $`\vdash t:\mathsf{Nat}` and every $`n\in\mathbb{N}`: $`t\Downarrow\overline{n}` if and only if $`\llbracket t\rrbracket =n`. Moreover, $`t` has no value if and only if $`\llbracket t\rrbracket=\bot`.

*Proof.*

1. ($`\Rightarrow`) If $`t\Downarrow\overline{n}`, Theorem 34.11 gives $`\llbracket t\rrbracket=\llbracket\overline{n}\rrbracket=n`.
2. ($`\Leftarrow`) If $`\llbracket t\rrbracket=n`, Theorem 35.2(1) gives $`t\Downarrow\overline{n}`.
3. For the second claim: if $`t\Downarrow v`, then $`v=\overline{m}` for some $`m` (by Definition 34.4, $`v` has type $`\mathsf{Nat}`, and closed values of type $`\mathsf{Nat}` are numerals), so $`\llbracket t\rrbracket=m\neq\bot` by step 1. Conversely if $`\llbracket t\rrbracket=m\neq\bot`, step 2 gives a value. Contraposing both directions yields the claim. $`\square`

In particular the calculation $`\llbracket K\,\overline{1}\rrbracket =0` in Example 35.1 alone guarantees that $`K\,\overline{1}\Downarrow\overline{0}` has a derivation.

## Soundness versus adequacy
%%%
tag := "ch35-s1-table"
%%%

*Table 35.2 (Soundness versus computational adequacy).*

:::table +header
*
  * Axis
  * Soundness (Theorem 34.11)
  * Computational adequacy (Theorem 35.2)
*
  * Direction of implication
  * execution $`\Rightarrow` meaning: $`t\Downarrow v\Rightarrow\llbracket t\rrbracket=\llbracket v\rrbracket`
  * meaning $`\Rightarrow` execution: $`\llbracket t\rrbracket=n\Rightarrow t\Downarrow\overline{n}`
*
  * Types covered
  * every type $`T`
  * ground types $`\mathsf{Nat}`, $`\mathsf{Bool}` only
*
  * What it rules out
  * evaluation to a value the model disagrees with
  * a model claiming a definite answer for a diverging term
*
  * Proof technique
  * induction on the derivation of $`t\Downarrow v`
  * logical relation $`\lhd_T` defined by recursion on types + Scott induction (Ch. 33)
*
  * Survives deleting B-Fix?
  * yes (Example 35.4)
  * no (Example 35.4)
*
  * Role for Ch. 37
  * meaning-equal terms never disagree on values
  * meaning-equal terms are contextually equivalent
:::

*Example 35.4 (Soundness does not give adequacy).* Let $`\Downarrow^{-}` be the judgment defined by all evaluation rules of Chapter 34 except B-Fix. Every derivation of $`t\Downarrow^{-}v` is also a derivation of $`t\Downarrow v`, so Theorem 34.11 holds for $`\Downarrow^{-}`. Adequacy fails for $`\Downarrow^{-}`. A derivation of $`K\,\overline{1}\Downarrow^{-}v` would end with B-App, whose first premise evaluates $`K=\mathsf{fix}\ G`. This term is not a value, and no remaining rule has a fixed-point term in its conclusion. So $`K\,\overline{1}` has no value under $`\Downarrow^{-}`, although $`\llbracket K\,\overline{1}\rrbracket =0`. A proof of adequacy must therefore use B-Fix; Chapter 36 uses it in its fixed-point case.

## Why induction on the term is not enough
%%%
tag := "ch35-s1-why"
%%%

Try to prove Theorem 35.2 by structural induction on $`t`. Take $`t=t_1\,t_2` with $`\vdash t_1:\mathsf{Nat}\to\mathsf{Nat}` and $`\vdash t_2:\mathsf{Nat}`, and suppose $`\llbracket t\rrbracket =\llbracket t_1\rrbracket (\llbracket t_2\rrbracket )=n`. Three obstacles appear.

1. The theorem speaks only of ground types, so there is no induction hypothesis for $`t_1` at all.
2. The hypothesis for $`t_2` may give nothing. Let $`\Omega=\mathsf{fix}\,(\lambda x{:}\mathsf{Nat}.\,x)`. Chapter 34 showed that $`\llbracket \Omega\rrbracket =\bot` and that $`\Omega` has no value. Yet $`(\lambda x{:}\mathsf{Nat}.\,0)\,\Omega\Downarrow\overline{0}`.
3. B-App evaluates the body of the operator with $`t_2` substituted, and that term is not a subterm of $`t`.

What is missing is a statement _at every type_ that describes how a term of function type behaves when applied. This is exactly the situation of [Chapter 30](chapter-30/index.html): there, too, “every well-typed term normalizes” could not be proved by induction on terms, and the cure was a predicate defined by recursion on types whose arrow clause quantifies over related arguments. §35.2 builds the analogous relation for adequacy.

# The formal approximation relation
%%%
tag := "ch35-s2"
%%%

## Intuition: promises at ground type, tests at arrow type
%%%
tag := "ch35-s2-intuition"
%%%

Check the operands first. $`\sqsubseteq` compares how much information two elements of a semantic domain carry. $`\lhd_T` connects a semantic element on the left to a closed term of type $`T` on the right. Which line below requires a terminating evaluation?

* $`5\lhd_{\mathsf{Nat}}\overline{5}`
* $`\bot\lhd_{\mathsf{Nat}}\overline{5}`
* $`\bot\lhd_{\mathsf{Nat}}\Omega`

Only the first line requires one: the left-hand number promises the matching numeral. The last two lines make no promise, even though the numeral evaluates and the diverging term does not.

At a ground type an element of the domain makes a promise about evaluation. The number 0 is the meaning of $`K\,\overline{1}` and promises $`K\,\overline{1}\Downarrow\overline{0}`. That derivation exists, so we will say that 0 formally approximates $`K\,\overline{1}`. The element $`\bot` promises nothing, so it formally approximates every closed term of type $`\mathsf{Nat}`, including $`\overline{5}`, whose meaning is 5. The number 3 does not formally approximate $`\overline{5}`, because $`\overline{5}` evaluates only to itself.

At a function type a closed term evaluates to an abstraction, and the abstraction shows nothing about its results until it is applied. So we test a semantic function on arguments.

*Example 35.5 (The identity passes the test).* Let $`i` be the identity function on $`\mathbb{N}_\bot=\llbracket \mathsf{Nat}\rrbracket` and let $`I=\lambda x{:}\mathsf{Nat}.\,x`. Give $`I` a closed term $`u` of type $`\mathsf{Nat}`, and give $`i` an element $`d` that formally approximates $`u`. We ask that $`i(d)` formally approximate $`I\,u`.

1. If $`d=n`, then $`u\Downarrow\overline{n}`. B-App gives $`I\,u\Downarrow\overline{n}`: its first premise is $`I\Downarrow I`, and its second premise is $`[x\mapsto u]x=u\Downarrow\overline{n}`. So $`i(n)=n` formally approximates $`I\,u`.
2. If $`d=\bot`, then $`i(d)=\bot`, which formally approximates every term.

The test succeeds for every such pair $`(d,u)`.

## Formal definition
%%%
tag := "ch35-s2-def"
%%%

*Definition 35.6 (Formal approximation relation).* For each type $`T`, define a relation $`d\lhd_T t` between elements $`d\in\llbracket T\rrbracket` and closed terms $`t` with $`\vdash t:T`, by recursion on $`T`:

$$`\begin{aligned}
d\lhd_{\mathsf{Nat}}t\ &\iff\ \forall n\in\mathbb{N},\ d=n\Rightarrow t\Downarrow\overline{n}\\
d\lhd_{\mathsf{Bool}}t\ &\iff\ \bigl(d=\mathrm{tt}\Rightarrow t\Downarrow\mathsf{true}\bigr)\ \wedge\ \bigl(d=\mathrm{ff}\Rightarrow t\Downarrow\mathsf{false}\bigr)\\
f\lhd_{T\to S}t\ &\iff\ \forall d\in\llbracket T\rrbracket ,\ \forall u\ \text{with}\ \vdash u:T,\ \ d\lhd_T u\Rightarrow f(d)\lhd_S t\,u
\end{aligned}`

Read $`d\lhd_T t` as “$`d` formally approximates $`t`”. A pair $`(d,u)` with $`d\lhd_T u` is a *related pair* at $`T`. The arrow clause uses only the relations at the strictly smaller types $`T` and $`S`, so the recursion is well founded. This is Definition 27 of the Cambridge notes.

With this definition Theorem 35.2 will follow from one statement, proved in Chapter 36: $`\llbracket t\rrbracket\lhd_T t` for every closed well-typed $`t`. At $`\mathsf{Nat}`, unfolding Definition 35.6 for $`d=\llbracket t\rrbracket` is literally Theorem 35.2(1).

## The logical-relations ladder
%%%
tag := "ch35-s2-ladder"
%%%

Definition 35.6 is the third rung of a ladder that Part 3 climbs (Table 35.3).

*Table 35.3 (The logical-relations ladder in Part 3).*

:::table +header
*
  * Chapter
  * Relation
  * Arity and sides
  * Ground clause
  * Arrow clause
  * Target property
*
  * 30
  * reducibility $`t\in R_T`
  * unary: one term
  * $`t` strongly normalizes ($`\mathrm{SN}`)
  * reducible argument $`\Rightarrow` reducible application
  * strong normalization of STLC
*
  * 31
  * $`d\mathrel{R_T} d'`
  * binary: semantic value $`\times` semantic value
  * representation relation at $`X`; equality at $`\mathsf{Nat}`
  * related argument pairs $`\Rightarrow` related result pairs
  * representation independence
*
  * 35
  * $`d\lhd_T t`
  * binary, cross-domain: semantic element $`\times` closed term
  * definite answer of $`d` $`\Rightarrow` $`t` evaluates to it
  * $`d\lhd_T u\Rightarrow f(d)\lhd_S t\,u`
  * computational adequacy
:::

All three share the shape that defeated term induction in §35.1: they are defined by recursion on types, and the arrow clause says “related inputs give related outputs”. What is new here is that the two sides live in different worlds, a domain element on the left and syntax on the right. That asymmetry is why ground clauses are one-directional implications (the model’s promise must be kept, but $`\bot` promises nothing), and why domain-theoretic facts such as least upper bounds (Chapter 33) enter the proofs.

## Quantifying over every related pair
%%%
tag := "ch35-s2-quant"
%%%

The arrow clause quantifies over every related pair, including pairs whose left side is not the meaning of the right side, such as $`(\bot,\overline{5})`. A single failing pair refutes the relation.

*Example 35.7 (A failing function).* Let $`c` be the constant function on $`\mathbb{N}_\bot` with value 1, and take the related pair $`(2,\overline{2})`. The arrow clause for $`c\lhd_{\mathsf{Nat}\to\mathsf{Nat}}I` requires $`1\lhd_{\mathsf{Nat}}I\,\overline{2}`, that is, $`I\,\overline{2}\Downarrow\overline{1}`. A derivation of $`I\,\overline{2}\Downarrow v` ends with B-App, whose second premise is $`\overline{2}\Downarrow v`, so $`v=\overline{2}`. Hence $`c\lhd_{\mathsf{Nat}\to\mathsf{Nat}}I` fails. A _proof_ of $`f\lhd_{T\to S}t`, by contrast, must treat an arbitrary related pair.

# Closure properties
%%%
tag := "ch35-s3"
%%%

## Two evaluation rules
%%%
tag := "ch35-s3-rules"
%%%

Two evaluation rules of Chapter 34, Definition 34.4, are used in this section and in Chapter 36. B-App evaluates the operator to an abstraction and then evaluates its body with the unevaluated argument substituted. B-Fix unfolds $`\mathsf{fix}\ t` once.

$$`\frac{t_1\Downarrow\lambda x{:}T.\,t_0\qquad[x\mapsto t_2]t_0\Downarrow v}{t_1\,t_2\Downarrow v}\ (\text{B-App})\qquad\qquad\frac{t\,(\mathsf{fix}\ t)\Downarrow v}{\mathsf{fix}\ t\Downarrow v}\ (\text{B-Fix})`

An application and a fixed-point term are not values. So B-App is the only rule whose conclusion evaluates an application, and B-Fix is the only rule whose conclusion evaluates a fixed-point term. Every inversion step below relies on this.

## Motivation: passing to the limit
%%%
tag := "ch35-s3-limit"
%%%

Chapter 36 will show $`g_j\lhd_{\mathsf{Nat}\to\mathsf{Nat}}K` for every $`j` and then needs to conclude $`\bigsqcup_j g_j=\llbracket K\rrbracket\lhd K`. Look at one related argument pair, $`(1,\overline{1})`. The results $`g_0(1)=\bot`, $`g_1(1)=\bot`, $`g_2(1)=0`, $`g_3(1)=0`, … form an increasing sequence in $`\mathbb{N}_\bot`. Each formally approximates $`K\,\overline{1}`: $`\bot` approximates every term, and 0 approximates $`K\,\overline{1}` because $`K\,\overline{1}\Downarrow\overline{0}`. Their least upper bound is 0, and the evidence that it approximates $`K\,\overline{1}` is the evidence for stage 2. The next lemma says that passage from stages to limit always works.

*Lemma 35.8 (The related set is admissible).* For every type $`T` and every closed term $`t` with $`\vdash t:T`:

* (a) $`\bot\lhd_T t`;
* (b) for every increasing sequence $`d_0\sqsubseteq d_1\sqsubseteq\cdots` in $`\llbracket T\rrbracket`, if $`d_j\lhd_T t` for every $`j`, then $`\bigsqcup_j d_j\lhd_T t`.

So the set $`\{d\in\llbracket T\rrbracket \mid d\lhd_T t\}` is admissible in the sense of [Chapter 33](chapter-33/index.html) (Definition 33.9): it contains $`\bot` and the least upper bound of every increasing sequence in it. Part (a) is Lemma 32 and part (b) is Lemma 33 of the Cambridge notes.

*Proof strategy.* Both parts go by induction on the type $`T`, not on $`t`, because Definition 35.6 recurses on types. At ground types, flatness of $`\mathbb{N}_\bot` and $`\mathbb{B}_\bot` means a non-$`\bot` limit already occurs at a finite stage. At arrow types we fix a related argument pair and push the problem to $`S` with the term $`t\,u`. Since the hypothesis is used at a _different_ term, $`t\,u` rather than $`t`, the term must be universally quantified inside the induction property — the same generalization as in [Chapter 3](chapter-03/index.html#ch03-s2), where the final state was quantified inside the induction property.

*Proof of (a).* Induction on $`T` with $`A(T)\coloneqq\forall t,\ \vdash t:T\Rightarrow \bot\lhd_T t`.

1. _Case $`\mathsf{Nat}`._ $`\bot` is not a number, so the implication $`\bot=n\Rightarrow t\Downarrow\overline{n}` has a false premise for every $`n`.
2. _Case $`\mathsf{Bool}`._ $`\bot\neq\mathrm{tt}` and $`\bot\neq\mathrm{ff}`; both conjuncts hold vacuously.
3. _Case $`T\to S`_, with induction hypothesis $`A(S)`. The least element of $`\llbracket T\to S\rrbracket` is the function $`\lambda d.\bot` (Chapter 33, Theorem 33.6). Fix a related pair $`(d,u)` at $`T`. Then $`(\lambda d.\bot)(d)=\bot`, and $`A(S)` applied to the term $`t\,u` (closed, of type $`S`) gives $`\bot\lhd_S t\,u`. $`\square`

*Proof of (b).* We prove $`Q(T)` for every type $`T` by induction on $`T`:

$$`Q(T)\coloneqq\forall t,\ \forall(d_j)_j,\ \bigl(\forall j,\ d_j\lhd_T t\bigr)\Rightarrow\bigsqcup_j d_j\lhd_T t,`

where $`t` ranges over closed terms of type $`T` and $`(d_j)_j` over increasing sequences in $`\llbracket T\rrbracket`.

*Case $`\mathsf{Nat}`.* Suppose $`d_j\lhd_{\mathsf{Nat}}t` for every $`j`, and let $`d=\bigsqcup_j d_j`.

1. By Definition 35.6 at $`\mathsf{Nat}`, fix $`n\in\mathbb{N}` and assume $`d=n`. We must show $`t\Downarrow\overline{n}`.
2. Some $`d_k` is a number. Otherwise every $`d_j` is $`\bot`, so $`\bot` is an upper bound of the sequence and $`d=\bot\neq n`.
3. Let $`d_k=m`. For $`j\ge k`, $`m=d_k\sqsubseteq d_j`, and in the flat domain the only element above the number $`m` is $`m` itself, so $`d_j=m`. For $`j<k`, $`d_j\sqsubseteq d_k=m`. Thus $`m` is an upper bound, and every upper bound lies above $`d_k=m`. Hence $`d=m`, so $`m=n` and $`d_k=n`.
4. Apply the hypothesis $`d_k\lhd_{\mathsf{Nat}}t` with this $`n`. It gives $`t\Downarrow\overline{n}`.

*Case $`\mathsf{Bool}`.* As for $`\mathsf{Nat}`, with $`\mathrm{tt}` and $`\mathrm{ff}` in place of $`n` (Exercise 35.1).

*Case $`T\to S`.* The induction hypothesis used is

$$`Q(S):\quad\forall t'',\ \forall(e_j)_j,\ \bigl(\forall j,\ e_j\lhd_S t''\bigr)\Rightarrow\bigsqcup_j e_j\lhd_S t''.`

Let $`f_0\sqsubseteq f_1\sqsubseteq\cdots` be increasing in $`\llbracket T\to S\rrbracket` with $`f_j\lhd_{T\to S}t` for every $`j`, and let $`f=\bigsqcup_j f_j`.

1. By Definition 35.6 at $`T\to S`, fix $`d\in\llbracket T\rrbracket` and a closed term $`u` of type $`T` with $`d\lhd_T u`. We must show $`f(d)\lhd_S t\,u`.
2. For each $`j`, apply the arrow clause of $`f_j\lhd_{T\to S}t` to $`(d,u)`. This gives $`f_j(d)\lhd_S t\,u`.
3. Since $`f_j\sqsubseteq f_{j+1}` pointwise, $`f_j(d)\sqsubseteq f_{j+1}(d)`. So $`(f_j(d))_j` is increasing in $`\llbracket S\rrbracket`.
4. Apply $`Q(S)` with $`t''=t\,u` and $`e_j=f_j(d)`; step 2 supplies its premise. This gives $`\bigsqcup_j f_j(d)\lhd_S t\,u`.
5. Least upper bounds of increasing sequences of continuous functions are computed pointwise (Chapter 33, Theorem 33.6), so $`f(d)=\bigsqcup_j f_j(d)`. Hence $`f(d)\lhd_S t\,u`.

Since $`(d,u)` was an arbitrary related pair, $`f\lhd_{T\to S}t`. $`\square`

In step 4 the term $`t\,u` stays fixed while the semantic side moves along the sequence. A hypothesis stated only for the single term $`t` would not apply to $`t\,u`.

## Closure under evaluation
%%%
tag := "ch35-s3-eval"
%%%

By B-Fix, every value of $`G\,K` is a value of $`K`: a derivation of $`G\,(\mathsf{fix}\ G)\Downarrow v` becomes a derivation of $`K\Downarrow v` when B-Fix is added at its root. So $`K` keeps every promise that $`G\,K` keeps. The next lemma turns this observation into a statement about the relation.

*Lemma 35.9 (Closure under evaluation).* Let $`T` be a type and let $`t,t'` be closed terms of type $`T`. If for every value $`v`, $`t\Downarrow v` implies $`t'\Downarrow v`, then for every $`d\in\llbracket T\rrbracket`, $`d\lhd_T t` implies $`d\lhd_T t'`.

This is Lemma 35 of the Cambridge notes. For the example, it says that every element formally approximating $`G\,K` formally approximates $`K`.

*Proof strategy.* Induction on $`T`. Ground cases are immediate from the definition. In the arrow case the hypothesis must be transported from $`t,t'` to $`t\,u,t'\,u`; inversion on B-App does this. Again both terms are quantified inside the property.

*Proof.* Induction on $`T` with

$$`E(T)\coloneqq\forall t,\ \forall t',\ \bigl(\forall v,\ t\Downarrow v\Rightarrow t'\Downarrow v\bigr)\Rightarrow\forall d,\ \bigl(d\lhd_T t\Rightarrow d\lhd_T t'\bigr).`

1. _Case $`\mathsf{Nat}`._ Assume $`d\lhd_{\mathsf{Nat}}t` and $`d=n`. Then $`t\Downarrow\overline{n}`, so $`t'\Downarrow\overline{n}` by the assumption with $`v=\overline{n}`.
2. _Case $`\mathsf{Bool}`._ The same, for $`\mathsf{true}` and $`\mathsf{false}`.
3. _Case $`T\to S`_, with induction hypothesis $`E(S)`. Assume every value of $`t` is a value of $`t'`, and $`f\lhd_{T\to S}t`. Fix a related pair $`(d,u)` at $`T`.
4. The arrow clause gives $`f(d)\lhd_S t\,u`.
5. Every value of $`t\,u` is a value of $`t'\,u`. A derivation of $`t\,u\Downarrow v` ends with B-App (the only rule for applications), with premises $`t\Downarrow\lambda x{:}T.\,t_0` and $`[x\mapsto u]t_0\Downarrow v`. The assumption turns the first premise into $`t'\Downarrow\lambda x{:}T.\,t_0`, and B-App gives $`t'\,u\Downarrow v`.
6. $`E(S)` applied to $`t\,u` and $`t'\,u` with step 5 turns step 4 into $`f(d)\lhd_S t'\,u`.
7. Since $`(d,u)` was arbitrary, $`f\lhd_{T\to S}t'`. $`\square`

# Scope, counterexamples and bridge
%%%
tag := "ch35-s3b"
%%%

What these results do _not_ say:

* *Adequacy is only at ground type.* Two closed terms of type $`\mathsf{Nat}\to\mathsf{Nat}` with equal meanings need not evaluate to syntactically equal abstractions: $`\lambda x{:}\mathsf{Nat}.\,x` and $`\lambda x{:}\mathsf{Nat}.\,\mathsf{pred}\,(\mathsf{succ}\,x)` denote the same function but are distinct values. Adequacy concerns observable answers, not normal forms of functions.
* *Not a converse (Lemma 35.9).* It transports $`\lhd` from $`t` to $`t'` only when $`t'` has _at least_ the values of $`t`. It does not say that $`t` and $`t'` related by any element have the same values: $`\bot\lhd\Omega` and $`\bot\lhd\overline{5}`.
* *Returning an abstraction is not enough.* Exercise 35.2 exhibits a term that evaluates to an abstraction yet is not approximated by the meaning of a similar-looking abstraction; the arrow clause inspects the body after substitution.
* *The relation is not the graph of $`\llbracket\cdot\rrbracket`.* Many elements approximate a term (Exercise 35.3), and the arrow clause must hold for pairs like $`(\bot,\overline{5})`.

*Bridge to Chapter 36.* We now have the relation, and we know it is admissible (Lemma 35.8) and moves along evaluation (Lemma 35.9). What remains is the _fundamental theorem_: every well-typed term, closed by related substitutions, is approximated by its own meaning. [Chapter 36](chapter-36/index.html) proves it by induction on typing derivations; in the $`\mathsf{fix}` case it uses Scott induction over the admissible set of Lemma 35.8 and B-Fix via Lemma 35.9 — precisely the rule whose deletion broke adequacy in Example 35.4.

# Exercises
%%%
tag := "ch35-s4"
number := false
%%%

*35.1.* Write the case $`\mathsf{Bool}` of Lemma 35.8(b) in the style of the case $`\mathsf{Nat}`.

*35.2.* Let $`c_0` be the constant function on $`\mathbb{N}_\bot` with value 0, and let $`\Omega=\mathsf{fix}\,(\lambda x{:}\mathsf{Nat}.\,x)`. The closed term $`\lambda x{:}\mathsf{Nat}.\,\Omega` evaluates to itself. Show that $`c_0\lhd_{\mathsf{Nat}\to\mathsf{Nat}}\lambda x{:}\mathsf{Nat}.\,\Omega` fails. Explain why knowing only that a term evaluates to an abstraction cannot establish the arrow clause.

*35.3.* Determine $`\{d\in\mathbb{N}_\bot\mid d\lhd_{\mathsf{Nat}}t\}` for $`t=\overline{3}`, for $`t=\Omega`, and for $`t=(\lambda x{:}\mathsf{Nat}.\,x)\,\overline{3}`. Use Lemma 35.9 to explain why the first and third sets are equal.

*35.4.* Write a column of Table 35.2 for the judgment $`\Downarrow^{-}` of Example 35.4: which entries change?

*Further problem (downward closure).* Fix a closed term $`t` of type $`T`. Show that if $`d\lhd_T t` and $`d'\sqsubseteq d`, then $`d'\lhd_T t`. In the arrow case, say which term stays fixed as you move down. Then show: if $`\llbracket K\rrbracket\lhd_{\mathsf{Nat}\to\mathsf{Nat}}K`, then $`g_j\lhd_{\mathsf{Nat}\to\mathsf{Nat}}K` for every $`j`, although $`g_j` is not the meaning of $`K`.

::::proofExercise
Prove Lemma 35.8(b) for $`\mathsf{Nat}` and for an arrow type $`T\to S`. In the arrow case, what must you fix before applying the result for the codomain?

:::disclosure
Proof outline

Induction on the type $`T` with $`Q(T)\coloneqq\forall t,\ \forall(d_j)_j,\ (\forall j,\ d_j\lhd_T t)\Rightarrow\bigsqcup_j d_j\lhd_T t`. At $`\mathsf{Nat}` a number in the limit already occurs at a finite stage. At $`T\to S` fix a related argument pair $`(d,u)` and apply $`Q(S)` to the term $`t\,u`, which is the same at every stage.
:::
::::

# Reading for the Seminar
%%%
tag := "ch35-s5"
number := false
%%%

*Definitions · 10 minutes.* Put soundness and adequacy for $`K\,\overline{1}` side by side using Table 35.2, and say which direction each gives. Write the three clauses of Definition 35.6, place it on Table 35.3 (Chapters 30, 31, 35), and check Example 35.5.

*Joint proof · 30 minutes.* Prove Lemma 35.8(b). Write $`Q(T)` with its quantifier over $`t`. Do the case $`\mathsf{Nat}`. Then the arrow case: one person fixes the related pair, another applies the arrow clause at every stage, a third applies $`Q(S)` to $`t\,u` and uses the pointwise least upper bound. These are the two blackboard cases; Lemma 35.8(a) and the $`\mathsf{Bool}` case are self-study.

*Proof review · 20 minutes.* Refute $`c\lhd I` (Example 35.7). Prove the arrow case of Lemma 35.9. Use Exercise 35.2 to see why returning an abstraction is not enough. Recall Example 35.4 to fix why B-Fix matters.

*Facilitator’s hint.* In the arrow case the term $`t\,u` is the same at every stage. Only the semantic side moves.

# Solutions and Further Reading
%%%
tag := "ch35-s6"
number := false
%%%

*35.1.* Suppose $`d_j\lhd_{\mathsf{Bool}}t` for every $`j`, and let $`d=\bigsqcup_j d_j`. Assume $`d=\mathrm{tt}`. As in step 2, some $`d_k\neq\bot`. As in step 3, $`d_j=d_k` for $`j\ge k` and $`d=d_k`. So $`d_k=\mathrm{tt}`, and $`d_k\lhd_{\mathsf{Bool}}t` gives $`t\Downarrow\mathsf{true}`. The case $`d=\mathrm{ff}` is the same.

*35.2.* The pair $`(0,\overline{0})` is related, since $`\overline{0}\Downarrow\overline{0}`. Since $`c_0(0)=0`, the arrow clause would require $`(\lambda x{:}\mathsf{Nat}.\,\Omega)\,\overline{0}\Downarrow\overline{0}`. A derivation ends with B-App, whose second premise is $`[x\mapsto\overline{0}]\Omega=\Omega\Downarrow\overline{0}`; but $`\Omega` has no value. The evaluation of the abstraction to itself is only the first premise of B-App; the arrow clause constrains the second. Both $`\lambda x{:}\mathsf{Nat}.\,0` and $`\lambda x{:}\mathsf{Nat}.\,\Omega` are values, and $`c_0` is the meaning of the first.

*35.3.* The sets are $`\{\bot,3\}`, $`\{\bot\}` and $`\{\bot,3\}`. $`\overline{3}` evaluates only to itself and $`\Omega` has no value. A derivation of $`(\lambda x{:}\mathsf{Nat}.\,x)\,\overline{3}\Downarrow v` ends with B-App whose second premise is $`\overline{3}\Downarrow v`. So the first and third terms have the same values, and Lemma 35.9 applied in both directions makes the sets equal.

*35.4.* Soundness stays “yes” for every type; adequacy at $`\mathsf{Nat}` becomes false ($`K\,\overline{1}`). The proof-technique row for adequacy breaks down in the $`\mathsf{fix}` case, where B-Fix is no longer available.

*Further problem.* Induct on $`T`, with the term quantified inside. At a ground type, if $`d'=\bot` use Lemma 35.8(a); otherwise flatness forces $`d'=d`. At $`T\to S`, let $`f'\sqsubseteq f` and $`f\lhd t`. Fix $`(d,u)` related. Then $`f(d)\lhd_S t\,u`, and $`f'(d)\sqsubseteq f(d)` pointwise; the induction hypothesis at $`S` for the same term $`t\,u` gives $`f'(d)\lhd_S t\,u`. For $`K`: each $`g_j\sqsubseteq\llbracket K\rrbracket`, so $`g_j\lhd K`. For $`j=1`, $`g_1(1)=\bot` while $`\llbracket K\rrbracket(1)=0`.

*Further reading.* The adequacy theorem for PCF is due to Plotkin, “LCF considered as a programming language”, _Theoretical Computer Science_ 5 (1977). In the Cambridge notes, read Definition 27 and Lemmas 32, 33 and 35 alongside §§35.2–35.3.

# Sources and Formalization
%%%
tag := "ch35-notes"
number := false
%%%

Cambridge _Denotational Semantics_ lecture notes for 2025–26 (version of 5 December 2024). [Cambridge notes](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *Theorem 34.11 (restated).* See [Chapter 34 notes](chapter-34/index.html#ch34-notes). Paper proof only ([§34.4](chapter-34/index.html#ch34-s4)).
* *Theorem 35.2 (Computational adequacy).* Source: Cambridge notes, Theorem 31. Paper proof only (proved in [Chapter 36, §36.6](chapter-36/index.html#ch36-s5)).
* *Corollary 35.3 (Agreement at ground type).* Combines Theorem 34.11 and Theorem 35.2. Paper proof only ([§35.1](chapter-35/index.html#ch35-s1)).
* *Definition 35.6 (Formal approximation relation).* Source: Cambridge notes, Definition 27.
* *Lemma 35.8 (The related set is admissible).* Source: Cambridge notes, Lemma 32 (a) and Lemma 33 (b). Paper proof only ([§35.3](chapter-35/index.html#ch35-s3)).
* *Lemma 35.9 (Closure under evaluation).* Source: Cambridge notes, Lemma 35. Paper proof only ([§35.3](chapter-35/index.html#ch35-s3)).

No Lean module covers this chapter yet; all four numbered results are proved on paper.
