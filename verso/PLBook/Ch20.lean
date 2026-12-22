import PLBook.Disclosure
import PLBook.Lambda.STLC

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Products, Sums, and the Curry–Howard Correspondence" =>
%%%
tag := "ch20"
file := "chapter-20"
%%%

:::chapterGuide
*In this chapter.* Part 2 · product types, sum types, the empty type, and the Curry–Howard correspondence ([C.4](lambda-card/index.html#lambda-c4)). We extend inversion, canonical forms, substitution, progress, and preservation to products, sums, and `Empty`, and read the resulting type system as intuitionistic propositional logic.

*Limit of Chapters 18–19.* The simply typed lambda calculus of [Chapters 18–19](chapter-19/index.html) has only base types, `Unit`, and functions—no compound data (`struct` or tagged `union`) and no connectives for conjunction, disjunction, or falsity.

*Next.* [Chapter 21](chapter-21/index.html) adds general recursion (`fix`) and recursive types, turning products and sums into algebraic data types while breaking the logical reading developed here.
:::

We extend the simply typed functions, arithmetic, and Unit of C.2–C.3 with products, sums, and Empty (C.4, Row 3). Unit is already in the base. Recursion and stores are outside this chapter. The paper proof gives the named cases explicitly; Lean 4 checks five of the six results with de Bruijn indices and handles syntax-directed inversion by pattern matching.

*Lean 4* · [STLC.lean](lean/STLC.html) (5 of 6 results: product/sum canonical forms, extended substitution, progress and preservation, type safety, and Empty safety in de Bruijn representation; syntax-directed inversion is handled directly by pattern matching)

# Motivation: two ways to get stuck
%%%
tag := "ch20-s0"
%%%

Every systems programmer has written a `struct` and a tagged `union`. A C compiler happily accepts code that reads the wrong field of a union, or that treats a function pointer as a struct; the result is undefined behavior. A typed functional language makes the same two constructions safe. This chapter proves that it does.

Consider two closed terms of the lambda calculus extended with pairs and sums:

$$`(\lambda z{:}\mathsf{Nat}.z).2 \qquad\qquad \mathsf{case}\ \{0,0\}\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow x\mid\mathsf{inr}\ y\Rightarrow y`

Neither is a value, and neither can step: a projection needs a pair, and a case term needs a tagged injection. They are the moral equivalents of “read a field of a function pointer” and “switch on the tag of a struct”. We will prove that a closed well-typed term never reaches such a term. The proof reuses the structure of [Chapter 19](chapter-19/index.html) almost unchanged; the one delicate step is the step that selects a branch of a case term, because it substitutes the injected value for the branch’s bound variable, and the substitution lemma must rebuild the type.

Having proved safety, we will notice something surprising: if we erase the terms from the typing rules, what remains are exactly the natural-deduction rules of propositional logic. Pairs are proofs of “and”, injections are proofs of “or”, functions are proofs of “implies”. This is the *Curry–Howard correspondence*, and it is a core idea of this chapter, not an aside.

# Intuition: one program, four steps
%%%
tag := "ch20-s1"
%%%

Let

$$`\mathit{main}=(\mathsf{case}\ (\mathsf{inl}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow\{x,\mathsf{iszero}\ x\}\mid\mathsf{inr}\ y\Rightarrow\{0,y\}).2`

The symbol $`\mathsf{inl}` attaches a tag saying that the number belongs to the left alternative of $`\mathsf{Nat}+\mathsf{Bool}`. The case term reads the tag, selects the left branch, and builds a pair; the projection $`.2` takes its second component. Let

$$`\mathit{pick}=\mathsf{case}\ (\mathsf{inl}\ 0\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow\{x,\mathsf{iszero}\ x\}\mid\mathsf{inr}\ y\Rightarrow\{0,y\}.`

*Example 20.1 (A run of $`\mathit{main}`).* The term $`\mathit{main}` reaches $`\mathsf{true}` in four steps (rule names refer to Definition 20.4 below and to [C.2–C.4](lambda-card/index.html#lambda-c4)):

1. $`\mathit{main}\to\mathit{pick}.2`. The step $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0` is E-PredSucc; E-Inl lifts it into the injection, E-Case into the case term, E-Proj2 into the projection.
2. $`\mathit{pick}.2\to\{0,\mathsf{iszero}\ 0\}.2` by E-Proj2, whose premise $`\mathit{pick}\to[x\mapsto 0]\{x,\mathsf{iszero}\ x\}=\{0,\mathsf{iszero}\ 0\}` is an instance of E-CaseInl, since $`0` is a value.
3. $`\{0,\mathsf{iszero}\ 0\}.2\to\{0,\mathsf{true}\}.2` by E-Proj2 above E-Pair2 above E-IszeroZero. E-Pair2 applies because the first component $`0` is a value.
4. $`\{0,\mathsf{true}\}.2\to\mathsf{true}` by E-PairBeta2.

Each of the five terms has type Bool in the empty context. The subterm $`\mathit{pick}` has type $`\mathsf{Nat}\times\mathsf{Bool}`:

$$`\dfrac{\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{inl}\ 0\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool}:\mathsf{Nat}+\mathsf{Bool}}\;\textsf{T-Inl}\qquad x{:}\mathsf{Nat}\vdash\{x,\mathsf{iszero}\ x\}:\mathsf{Nat}\times\mathsf{Bool}\qquad y{:}\mathsf{Bool}\vdash\{0,y\}:\mathsf{Nat}\times\mathsf{Bool}}{\vdash\mathit{pick}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-Case}`

The second premise follows by T-Pair from T-Var and T-IsZero, the third by T-Pair from T-Zero and T-Var. Note that the right branch $`\{0,y\}` is typed although step 2 discards it. That redundancy is not waste: it is what makes the type of a case term independent of which tag arrives at run time. $`\square`

# Formal definitions
%%%
tag := "ch20-s2"
%%%

The typed language of this chapter consists of the forms of [C.2, C.3 and C.4](lambda-card/index.html#lambda-c4): Booleans and naturals ([Chapter 17](chapter-17/index.html)), functions and Unit ([Chapter 19](chapter-19/index.html)), and the new forms below.

*Definition 20.2 (Syntax of products and sums).* Types, terms and values are extended by

$$`T ::= \cdots\mid T_1\times T_2\mid T_1+T_2`

$$`t ::= \cdots\mid\{t_1,t_2\}\mid t.1\mid t.2\mid\mathsf{inl}\ t\ \mathsf{as}\ T\mid\mathsf{inr}\ t\ \mathsf{as}\ T\mid\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2`

$$`v ::= \cdots\mid\{v_1,v_2\}\mid\mathsf{inl}\ v\ \mathsf{as}\ T\mid\mathsf{inr}\ v\ \mathsf{as}\ T`

$`T_1\times T_2` is the *product type*; $`\{t_1,t_2\}` is a *pair*; $`t.1,t.2` are *projections*. $`T_1+T_2` is the *sum type*, with *left summand* $`T_1` and *right summand* $`T_2`; $`\mathsf{inl}\ t\ \mathsf{as}\ T` and $`\mathsf{inr}\ t\ \mathsf{as}\ T` are *injections*, and the type $`T` is their *annotation*. In the *case term*, $`x_1` is bound in the left *branch* $`t_1` and $`x_2` in the right branch $`t_2`.

*Definition 20.3 (Typing rules for products and sums).*

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma\vdash t_2:T_2}{\Gamma\vdash\{t_1,t_2\}:T_1\times T_2}\;\textsf{T-Pair}\qquad\frac{\Gamma\vdash t_1:T_{11}\times T_{12}}{\Gamma\vdash t_1.1:T_{11}}\;\textsf{T-Proj1}\qquad\frac{\Gamma\vdash t_1:T_{11}\times T_{12}}{\Gamma\vdash t_1.2:T_{12}}\;\textsf{T-Proj2}`

$$`\frac{\Gamma\vdash t_1:T_1}{\Gamma\vdash\mathsf{inl}\ t_1\ \mathsf{as}\ T_1+T_2:T_1+T_2}\;\textsf{T-Inl}\qquad\frac{\Gamma\vdash t_1:T_2}{\Gamma\vdash\mathsf{inr}\ t_1\ \mathsf{as}\ T_1+T_2:T_1+T_2}\;\textsf{T-Inr}`

$$`\frac{\Gamma\vdash t_0:T_1+T_2\quad\Gamma,x_1{:}T_1\vdash t_1:T\quad\Gamma,x_2{:}T_2\vdash t_2:T}{\Gamma\vdash\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2:T}\;\textsf{T-Case}`

The annotation of an injection names the whole sum type: $`0` alone does not determine the right summand of $`\mathsf{inl}\ 0`.

*Definition 20.4 (Evaluation rules for products and sums).* The computation rules are

$$`\frac{}{\{v_1,v_2\}.1\to v_1}\;\textsf{E-PairBeta1}\qquad\frac{}{\{v_1,v_2\}.2\to v_2}\;\textsf{E-PairBeta2}`

$$`\frac{}{\mathsf{case}\ (\mathsf{inl}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2\to[x_1\mapsto v_0]t_1}\;\textsf{E-CaseInl}`

$$`\frac{}{\mathsf{case}\ (\mathsf{inr}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2\to[x_2\mapsto v_0]t_2}\;\textsf{E-CaseInr}`

and the congruence rules E-Pair1, E-Pair2, E-Proj1, E-Proj2, E-Inl, E-Inr, E-Case of C.4 each step one immediate subterm: the components of a pair from left to right (E-Pair2 requires the first component to be a value), the argument of a projection or injection, and the scrutinee $`t_0` of a case term. No rule steps inside a branch. Evaluation ignores annotations.

*Definition 20.5 (Free variables and substitution for case).*

$$`\mathrm{FV}(\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2)=\mathrm{FV}(t_0)\cup(\mathrm{FV}(t_1)\setminus\{x_1\})\cup(\mathrm{FV}(t_2)\setminus\{x_2\})`

$$`[x\mapsto s](\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2)=\mathsf{case}\ [x\mapsto s]t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow[x\mapsto s]t_1\mid\mathsf{inr}\ x_2\Rightarrow[x\mapsto s]t_2`

The second equation requires $`x_1\neq x`, $`x_2\neq x` and $`x_1,x_2\notin\mathrm{FV}(s)`; otherwise the offending bound variable is renamed first, as in [Chapter 14](chapter-14/index.html#ch14) and C.1. The other new forms bind no variable, and substitution leaves annotations (which contain no term variables) unchanged.

## Inversion
%%%
tag := "ch20-s2-inv"
%%%

A proof about all typed terms reads premises off a conclusion by inversion, as in [Chapter 19](chapter-19/index.html#ch19-s2).

*Lemma 20.6 (Inversion for products and sums).* For every context $`\Gamma`, type $`T` and terms $`t_0,t_1,t_2`:

* (a) If $`\Gamma\vdash\{t_1,t_2\}:T`, then $`T=T_1\times T_2` for some $`T_1,T_2` with $`\Gamma\vdash t_1:T_1` and $`\Gamma\vdash t_2:T_2`.
* (b) If $`\Gamma\vdash t_1.1:T`, then $`\Gamma\vdash t_1:T\times U` for some $`U`. If $`\Gamma\vdash t_1.2:T`, then $`\Gamma\vdash t_1:U\times T` for some $`U`.
* (c) If $`\Gamma\vdash\mathsf{inl}\ t_1\ \mathsf{as}\ U:T`, then $`U=T` and $`T=T_1+T_2` for some $`T_1,T_2` with $`\Gamma\vdash t_1:T_1`. If $`\Gamma\vdash\mathsf{inr}\ t_1\ \mathsf{as}\ U:T`, then $`U=T` and $`T=T_1+T_2` for some $`T_1,T_2` with $`\Gamma\vdash t_1:T_2`.
* (d) If $`\Gamma\vdash\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2:T` and $`x_1,x_2\notin\mathrm{dom}(\Gamma)`, then there are $`T_1,T_2` with $`\Gamma\vdash t_0:T_1+T_2`, $`\Gamma,x_1{:}T_1\vdash t_1:T` and $`\Gamma,x_2{:}T_2\vdash t_2:T`.

*Proof.*

1. Each of the six term forms is the conclusion form of exactly one typing rule: T-Pair, T-Proj1, T-Proj2, T-Inl, T-Inr, T-Case respectively.
2. Hence a derivation of the judgment ends with that rule, and each claim reads off its premises and conclusion.
3. In (c), the conclusion of T-Inl (resp. T-Inr) writes the annotation and the type as the same $`T_1+T_2`, so $`U=T`.
4. In (d), the convention of C.3 renames bound variables when necessary, so the hypothesis $`x_1,x_2\notin\mathrm{dom}(\Gamma)` is always attainable. $`\square`

The rules of C.4 conclude only the new forms, so [Lemma 19.6](chapter-19/index.html#ch19-s2) (inversion for C.2–C.3) still holds for the larger language. Types are syntax trees: $`T_1\times T_2=S_1\times S_2` holds only when $`T_1=S_1` and $`T_2=S_2`; likewise for sums; and a product type is never a sum type, nor Bool, Nat, Unit or a function type.

# Canonical forms and the safety theorem
%%%
tag := "ch20-s3"
%%%

*Example 20.7 (Untypable stuck terms).* The term $`(\lambda z{:}\mathsf{Nat}.z).2` is stuck: E-PairBeta2 needs a pair of values, and E-Proj2 needs a step of the abstraction, which is a value ([C.8](lambda-card/index.html#lambda-c8)). It has no type: by Lemma 20.6(b) the abstraction would need a product type, but by Lemma 19.6(b) its type is a function type. Similarly $`\mathsf{case}\ \{0,0\}\ \mathsf{of}\ \cdots` is stuck, and untypable because by Lemma 20.6(d) the pair would need a sum type but by Lemma 20.6(a) it has a product type. $`\square`

Progress must exclude these terms. Its new cases need to know the shape of values at the new types.

*Lemma 20.8 (Canonical forms for products and sums).* Let $`v` be a value.

* (a) If $`\vdash v:T_1\times T_2`, then $`v=\{v_1,v_2\}` for values $`v_1,v_2`.
* (b) If $`\vdash v:T_1+T_2`, then $`v=\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2` for a value $`v_1`, or $`v=\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2` for a value $`v_2`.
* (c) [Lemma 19.7](chapter-19/index.html#ch19-s2) (canonical forms for Bool, Nat, functions, Unit) holds for the language of this chapter.

*Proof.*

1. A value is $`\mathsf{true}`, $`\mathsf{false}`, a numeric value, an abstraction, $`\mathsf{unit}`, a pair of values, or an injection of a value (Definition 20.2).
2. A derivation for these forms ends with T-True, T-False, T-Zero or T-Succ, T-Abs, T-Unit, T-Pair, T-Inl or T-Inr, respectively, giving types Bool, Bool, Nat, function, Unit, product, sum.
3. (a) Product types differ from all others, so a value of type $`T_1\times T_2` is a pair; by the grammar of values its components are values.
4. (b) Likewise a value of type $`T_1+T_2` is $`\mathsf{inl}\ v_1\ \mathsf{as}\ U` or $`\mathsf{inr}\ v_2\ \mathsf{as}\ U` with $`v_1` or $`v_2` a value; Lemma 20.6(c) gives $`U=T_1+T_2`.
5. (c) The proof of Lemma 19.7 now additionally excludes pairs and injections, whose types are products and sums. $`\square`

:::disclosure
Lean 4 formalization · `canonical_prod` / `canonical_sum`

```signature
theorem PLBook.Lambda.STLC.canonical_prod
    {v : PLBook.Lambda.STLC.Tm} {T₁ T₂ : PLBook.Lambda.STLC.Ty}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v (PLBook.Lambda.STLC.Ty.prod T₁ T₂)) :
    ∃ v₁ v₂, v = PLBook.Lambda.STLC.Tm.pair v₁ v₂ ∧
      PLBook.Lambda.STLC.Value v₁ ∧ PLBook.Lambda.STLC.Value v₂
```

```signature
theorem PLBook.Lambda.STLC.canonical_sum
    {v : PLBook.Lambda.STLC.Tm} {T₁ T₂ : PLBook.Lambda.STLC.Ty}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v (PLBook.Lambda.STLC.Ty.sum T₁ T₂)) :
    (∃ v₁, v = PLBook.Lambda.STLC.Tm.inl v₁ (PLBook.Lambda.STLC.Ty.sum T₁ T₂) ∧
      PLBook.Lambda.STLC.Value v₁) ∨
    (∃ v₂, v = PLBook.Lambda.STLC.Tm.inr v₂ (PLBook.Lambda.STLC.Ty.sum T₁ T₂) ∧
      PLBook.Lambda.STLC.Value v₂)
```

Both lemmas are proved in `STLC.lean` (in de Bruijn representation) by splitting on `Value v` and eliminating all non-matching value constructors with `cases ht`. [View full proof in STLC.lean](lean/STLC.html#canonical_prod)
:::

The hypothesis that $`v` is a value cannot be dropped: $`\vdash\mathit{pick}:\mathsf{Nat}\times\mathsf{Bool}` but $`\mathit{pick}` is not a pair.

## Weakening and substitution, extended
%%%
tag := "ch20-s3-subst"
%%%

Step 2 of Example 20.1 replaces $`x` by $`0` in the left branch. Compare the derivation of the branch with that of the result:

$$`\dfrac{\dfrac{}{x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}}\;\textsf{T-Var}\qquad\dfrac{\dfrac{}{x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}}\;\textsf{T-Var}}{x{:}\mathsf{Nat}\vdash\mathsf{iszero}\ x:\mathsf{Bool}}\;\textsf{T-IsZero}}{x{:}\mathsf{Nat}\vdash\{x,\mathsf{iszero}\ x\}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-Pair}\qquad\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{iszero}\ 0:\mathsf{Bool}}\;\textsf{T-IsZero}}{\vdash\{0,\mathsf{iszero}\ 0\}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-Pair}`

The right derivation is the left one with each T-Var leaf for $`x` replaced by a derivation of $`\vdash 0:\mathsf{Nat}`, and $`x{:}\mathsf{Nat}` removed from every context. [Chapter 18](chapter-18/index.html) proved that this rebuilding works for C.2 and C.3; the rules of C.4 need it too.

*Lemma 20.9 (Typing lemmas for products and sums).* Permutation ([Lemma 18.7](chapter-18/index.html#ch18-s2)), weakening ([Lemma 18.9](chapter-18/index.html#ch18-s2)) and the substitution lemma ([Theorem 18.11](chapter-18/index.html#ch18-s3)) hold for the language of this chapter. In particular, for every $`\Gamma,x,s,u,S,T`:

$$`\text{if}\quad\Gamma,x{:}S\vdash u:T\quad\text{and}\quad\Gamma\vdash s:S,\quad\text{then}\quad\Gamma\vdash[x\mapsto s]u:T.`

*Proof strategy.* Each of Lemmas 18.4 and 18.7–18.9 and Theorem 18.11 is proved by induction on a typing derivation (or its height) with one case per rule. Old cases are unchanged; we add the C.4 cases. Non-binding forms behave like T-App; T-Case behaves like T-Abs, twice.

:::disclosure
Further reading · Context and substitution cases

*Proof.*

1. *T-Pair, T-Proj1, T-Proj2, T-Inl, T-Inr.* These bind no variable and every premise has the conclusion’s context. Apply the induction hypothesis to each premise and reapply the same rule, exactly as for T-App.
2. *T-Case, scrutinee premise.* Same context as the conclusion; treated as in step 1.
3. *T-Case, branch premises.* They extend the context by $`x_1{:}T_1` and $`x_2{:}T_2`; each is treated as the premise of T-Abs, with $`x_1` or $`x_2` in the role of the parameter.
4. *Renaming (Lemma 18.8).* For a derivation ending in T-Case, rename $`x_1` in the premise for $`t_1` and $`x_2` in the premise for $`t_2`, each to a variable outside the avoided set $`V` that occurs nowhere in the derivation. No binder inside a renamed premise binds the renamed variable, because T-Abs and T-Case extend a context only by a variable it does not bind.
5. *Weakening (Lemma 18.9).* First rename both bound variables away from the new variable by step 4, then apply the induction hypotheses.
6. *Substitution (Theorem 18.11).* The branch contexts are well formed, so $`x_1,x_2\notin\mathrm{dom}(\Gamma)\cup\{x\}`; Lemma 18.4 gives $`x_1,x_2\notin\mathrm{FV}(s)`, so Definition 20.5 applies without renaming. Permutation, weakening and the induction hypotheses give $`\Gamma,x_1{:}T_1\vdash[x\mapsto s]t_1:T` and $`\Gamma,x_2{:}T_2\vdash[x\mapsto s]t_2:T`. With $`\Gamma\vdash[x\mapsto s]t_0:T_1+T_2`, T-Case closes the case. $`\square`
:::

:::disclosure
Lean 4 formalization · `subst_preserves_typing` (including `pair`, `inl`/`inr`, `case`, `abort`)

```signature
theorem PLBook.Lambda.STLC.subst_preserves_typing
    {Γ : PLBook.Lambda.STLC.Ctx} {S T : PLBook.Lambda.STLC.Ty}
    {t s : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType (S :: Γ) t T)
    (hs : PLBook.Lambda.STLC.HasType Γ s S) :
    PLBook.Lambda.STLC.HasType Γ (t.subst0 s) T
```

Because `STLC.lean` defines `Tm` and `HasType` over all of C.2–C.4 + `Empty` using de Bruijn indices, the `case` branches lift the substitution via `liftSubst` with no binder renaming or freshness side condition (steps 4–5 vanish automatically). [View full proof in STLC.lean](lean/STLC.html#subst_preserves_typing)
:::

## The theorem
%%%
tag := "ch20-s3-thm"
%%%

*Theorem 20.10 (Progress and preservation for products and sums).* For the typed language of this chapter:

* (a) *Progress.* For every term $`t` and type $`T`: if $`\vdash t:T`, then $`t` is a value or there exists $`t'` with $`t\to t'`.
* (b) *Preservation.* For every $`\Gamma,t,t',T`: if $`\Gamma\vdash t:T` and $`t\to t'`, then $`\Gamma\vdash t':T`.

*Proof strategy.* As in [Chapter 19](chapter-19/index.html), (a) is by induction on the typing derivation, with the property generalised over contexts but conditioned on emptiness, because the branch premises of T-Case have non-empty contexts. (b) is by induction on the evaluation derivation, with $`\Gamma` and $`T` universally quantified inside the property so that the induction hypothesis can be used at the type of a subterm. Canonical forms (Lemma 20.8) drive the new progress cases; inversion (Lemma 20.6) plus substitution (Lemma 20.9) drive the critical preservation cases E-CaseInl/E-CaseInr.

The two halves play different roles, which the following table records (the Progress-vs-Preservation comparison of Chapters 17 and 19, extended here).

:::table +header
*
  * Aspect
  * Progress (Theorem 20.10(a))
  * Preservation (Theorem 20.10(b))
*
  * Hypothesis
  * $`\vdash t:T` (closed, empty context)
  * $`\Gamma\vdash t:T` and $`t\to t'`
*
  * Conclusion
  * $`t` is a value or $`\exists t'.\,t\to t'`
  * $`\Gamma\vdash t':T` (same type)
*
  * Induction on
  * typing derivation $`D`
  * evaluation derivation $`E`
*
  * Key lemma for new cases
  * canonical forms (Lemma 20.8)
  * inversion (Lemma 20.6) + substitution (Lemma 20.9)
*
  * Role in excluding stuck terms
  * a well-typed term is not stuck _now_
  * well-typedness survives every step, so progress applies _again_
:::

For the first pass, follow the sum from T-Case to E-CaseInl: progress finds the chosen branch, and preservation checks the type after substituting its payload. For Empty elimination, a closed operand of type Empty cannot be a value, so progress must give a step of the operand. The later Empty safety proof makes this case explicit.

*Proof of (a).* Prove $`P(D)` for every derivation $`D:\Gamma\vdash t:T` by induction on $`D`, where

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\text{ is a value}\ \vee\ \exists t',\ t\to t'\bigr).`

The cases of C.2 and C.3 are those of [Theorem 19.8(a)](chapter-19/index.html#ch19-s3), now using Lemma 20.8(c).

*T-Case.* $`t=\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2` with first premise $`D_0:\Gamma\vdash t_0:T_1+T_2` and

$$`P(D_0):\quad(\Gamma=\varnothing)\Rightarrow\bigl(t_0\text{ is a value}\ \vee\ \exists t_0',\ t_0\to t_0'\bigr).`

Assume $`\Gamma=\varnothing`. No value is a case term, so we must find a step.

1. If $`t_0\to t_0'`, E-Case gives $`t\to\mathsf{case}\ t_0'\ \mathsf{of}\ \cdots`.
2. Otherwise $`t_0` is a value by $`P(D_0)`, and Lemma 20.8(b) applied to $`D_0` gives $`t_0=\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2` or $`t_0=\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2` with $`v_1`, $`v_2` values.
3. Then E-CaseInl gives $`t\to[x_1\mapsto v_1]t_1`, respectively E-CaseInr gives $`t\to[x_2\mapsto v_2]t_2`.

The branch premises have non-empty contexts $`\Gamma,x_i{:}T_i`; their hypotheses are vacuous and unused.

:::disclosure
Further reading · Remaining progress cases

*T-Proj1.* $`t=t_1.1`, premise $`D_1:\Gamma\vdash t_1:T_{11}\times T_{12}`. Assume $`\Gamma=\varnothing`.

1. If $`t_1\to t_1'`, E-Proj1 gives $`t\to t_1'.1`.
2. Otherwise $`t_1` is a value by $`P(D_1)`; Lemma 20.8(a) gives $`t_1=\{v_1,v_2\}`; E-PairBeta1 gives $`t\to v_1`.

T-Proj2 is identical with E-Proj2 and E-PairBeta2.

*T-Pair.* $`t=\{t_1,t_2\}`, premises $`D_1,D_2`. Assume $`\Gamma=\varnothing`.

1. If $`t_1` steps, E-Pair1 applies.
2. Otherwise $`t_1` is a value by $`P(D_1)`; if $`t_2` steps, E-Pair2 applies.
3. Otherwise $`t_2` is a value by $`P(D_2)`, and $`\{t_1,t_2\}` is a value.

*T-Inl, T-Inr.* $`t=\mathsf{inl}\ t_1\ \mathsf{as}\ T_1+T_2`, premise $`D_1`. If $`t_1` steps, E-Inl applies; otherwise $`t_1` is a value by $`P(D_1)` and so is $`t`. T-Inr likewise with E-Inr. $`\square`
:::

*Proof of (b).* Prove $`Q(E)` for every derivation $`E:t\to t'` by induction on $`E`, where

$$`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T).`

In a congruence case with premise $`E_i:t_i\to t_i'` the induction hypothesis is

$$`Q(E_i):\quad\forall\Gamma'\,\forall S,\ (\Gamma'\vdash t_i:S)\Rightarrow(\Gamma'\vdash t_i':S).`

*E-CaseInl (the critical case).* $`t=\mathsf{case}\ (\mathsf{inl}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2` and $`t'=[x_1\mapsto v_0]t_1`. No evaluation premise, hence no induction hypothesis. Fix $`\Gamma,T`, assume $`D:\Gamma\vdash t:T`, and rename bound variables so that $`x_1,x_2\notin\mathrm{dom}(\Gamma)` (this changes neither $`t` nor $`t'` up to $`\alpha`-equivalence). Goal: $`\Gamma\vdash[x_1\mapsto v_0]t_1:T`.

1. Lemma 20.6(d) applied to $`D` gives $`T_1,T_2` with (i) $`\Gamma\vdash\mathsf{inl}\ v_0\ \mathsf{as}\ T_0:T_1+T_2`, (ii) $`\Gamma,x_1{:}T_1\vdash t_1:T`, (iii) $`\Gamma,x_2{:}T_2\vdash t_2:T`.
2. Lemma 20.6(c) applied to (i) gives $`T_0=T_1+T_2` and $`U_1,U_2` with $`T_1+T_2=U_1+U_2` and (iv) $`\Gamma\vdash v_0:U_1`.
3. Comparing left summands gives $`U_1=T_1`, so (iv) reads $`\Gamma\vdash v_0:T_1`.
4. Lemma 20.9 with $`x\coloneqq x_1`, $`S\coloneqq T_1`, $`u\coloneqq t_1`, $`s\coloneqq v_0`, applied to (ii) and (iv), gives $`\Gamma\vdash[x_1\mapsto v_0]t_1:T`.

The result type $`T` comes from premise (ii). What must be matched is the type of the injected value; steps 2–3 obtain it from T-Inl through the annotation that evaluation ignores but typing fixes. Premise (iii) is unused, and step 4 does not use that $`v_0` is a value. On step 2 of Example 20.1: $`\Gamma=\varnothing`, $`T_0=\mathsf{Nat}+\mathsf{Bool}`, $`v_0=0`, $`T_1=\mathsf{Nat}`, $`T=\mathsf{Nat}\times\mathsf{Bool}`, and step 4 yields the right-hand derivation displayed above Lemma 20.9.

:::disclosure
Further reading · Remaining preservation cases

*E-CaseInr.* Symmetric, using the second part of Lemma 20.6(c), right summands and premise (iii) (Exercise 20.2).

*E-PairBeta1.* $`t=\{v_1,v_2\}.1`, $`t'=v_1`. Lemma 20.6(b) gives $`U` with $`\Gamma\vdash\{v_1,v_2\}:T\times U`; Lemma 20.6(a) gives $`T\times U=T_1\times T_2` with $`\Gamma\vdash v_1:T_1`; first components give $`T_1=T`. E-PairBeta2 likewise.

*E-Proj1.* Lemma 20.6(b) gives $`\Gamma\vdash t_1:T\times U`; $`Q(E_1)` at $`\Gamma'\coloneqq\Gamma`, $`S\coloneqq T\times U` gives $`\Gamma\vdash t_1':T\times U`; T-Proj1 gives $`\Gamma\vdash t':T`. E-Proj2 at $`U\times T`.

*E-Pair1, E-Pair2.* Lemma 20.6(a) gives $`T=T_1\times T_2` with component typings; apply $`Q(E_1)` at $`T_1` (resp. $`Q(E_2)` at $`T_2`) and T-Pair.

*E-Inl, E-Inr.* Lemma 20.6(c) gives $`U=T=T_1+T_2` and $`\Gamma\vdash t_1:T_1`; $`Q(E_1)` at $`T_1` and T-Inl give $`\Gamma\vdash t':T`. E-Inr with $`T_2`.

*E-Case.* Rename as for E-CaseInl; Lemma 20.6(d) gives the scrutinee and branch typings; $`Q(E_0)` at $`T_1+T_2` and T-Case close the case.

*Rules of C.2 and C.3.* As in [Theorem 19.8(b)](chapter-19/index.html#ch19-s4); in E-AppAbs the substitution lemma is now Lemma 20.9, since body and argument may contain the new forms. $`\square`
:::

:::disclosure
Lean 4 formalization · `progress` / `preservation` (products, sums, and `Empty`)

```signature
theorem PLBook.Lambda.STLC.progress
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T) :
    PLBook.Lambda.STLC.Value t ∨ ∃ t', PLBook.Lambda.STLC.Step t t'
```

```signature
theorem PLBook.Lambda.STLC.preservation
    {Γ : PLBook.Lambda.STLC.Ctx} {t t' : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType Γ t T)
    (hstep : PLBook.Lambda.STLC.Step t t') :
    PLBook.Lambda.STLC.HasType Γ t' T
```

Both theorems in `STLC.lean` include the full product (`pair`/`fst`/`snd`), sum (`inl`/`inr`/`case`), and `Empty` (`abort`) cases, using `canonical_prod`, `canonical_sum`, `no_empty_value`, and `subst_preserves_typing` in de Bruijn representation. [View full proof in STLC.lean](lean/STLC.html#progress)
:::

*Corollary 20.11 (Type safety).* For every closed $`t`, $`t'` and type $`T`: if $`\vdash t:T` and $`t\to^*t'`, then $`\vdash t':T`, and $`t'` is a value or there exists $`t''` with $`t'\to t''`.

*Proof.* By induction on the number $`n` of steps, with $`R(n)\coloneqq\forall t\,t',\ (\vdash t:T\wedge t\to^n t')\Rightarrow\ \vdash t':T`.

1. $`R(0)`: $`t'=t`.
2. $`R(n)\Rightarrow R(n+1)`: if $`t\to t_1\to^n t'`, Theorem 20.10(b) gives $`\vdash t_1:T` and $`R(n)` gives $`\vdash t':T`.
3. Theorem 20.10(a) applied to $`\vdash t':T` gives the disjunction. $`\square`

:::disclosure
Lean 4 formalization · `safety`

```signature
theorem PLBook.Lambda.STLC.safety
    {t t' : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T)
    (hsteps : PLBook.Lambda.STLC.Steps t t') :
    PLBook.Lambda.STLC.HasType [] t' T ∧
      (PLBook.Lambda.STLC.Value t' ∨ ∃ t'', PLBook.Lambda.STLC.Step t' t'')
```

The single `safety` theorem in `STLC.lean` covers C.2–C.4 and `Empty` simultaneously. [View full proof in STLC.lean](lean/STLC.html#safety)
:::

This is the argument of [Corollary 19.10](chapter-19/index.html#ch19-s5) verbatim; it uses only the two halves of the theorem.

## The safety table, Row 3
%%%
tag := "ch20-s3-table"
%%%

In the form of [C.8](lambda-card/index.html#lambda-c8), the cases proved here form Row 3 of the safety table.

:::table +header
*
  * Row 3 · Products and sums
  * Entry
*
  * Canonical forms
  * product value $`=\{v_1,v_2\}`; sum value $`=\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2` or $`\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2`
*
  * Progress
  * T-Pair: value or E-Pair1/E-Pair2 · T-Proj1/2: E-Proj1/2 or E-PairBeta1/2 · T-Inl/T-Inr: value or E-Inl/E-Inr · T-Case: E-Case, E-CaseInl or E-CaseInr
*
  * Preservation
  * E-PairBeta1/2: no lemma · E-CaseInl/Inr: substitution (Lemma 20.9) · congruence rules: premise
:::

Adding Row 3 changes earlier rows in two places: canonical forms of Rows 1–2 must exclude pairs and injections (Lemma 20.8(c)), and E-AppAbs in Row 2 uses Lemma 20.9.

# Types as propositions: the Curry–Howard correspondence
%%%
tag := "ch20-s4"
%%%

*Example 20.12 (Swapping a disjunction).* For any types $`T,S`, let

$$`\mathit{swap}=\lambda z{:}T+S.\ \mathsf{case}\ z\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow\mathsf{inr}\ x\ \mathsf{as}\ S+T\mid\mathsf{inr}\ y\Rightarrow\mathsf{inl}\ y\ \mathsf{as}\ S+T.`

Read $`T+S` as “$`T` or $`S`”. The derivation of $`\vdash\mathit{swap}:T+S\to S+T` reads as an argument:

1. T-Var: $`z{:}T+S\vdash z:T+S`. _Assume $`T` or $`S`._
2. T-Var, T-Inr: $`z{:}T+S,x{:}T\vdash\mathsf{inr}\ x\ \mathsf{as}\ S+T:S+T`. _In case $`T`, conclude $`S` or $`T`._
3. T-Var, T-Inl: $`z{:}T+S,y{:}S\vdash\mathsf{inl}\ y\ \mathsf{as}\ S+T:S+T`. _In case $`S`, conclude $`S` or $`T`._
4. T-Case on 1–3: the case term has type $`S+T` in context $`z{:}T+S`. _$`S` or $`T` holds in both cases._
5. T-Abs: $`\vdash\mathit{swap}:T+S\to S+T`. _$`T` or $`S` implies $`S` or $`T`, with no assumption left._ $`\square`

To complete the dictionary we need the logical constant “false”. The language so far has no type without values, so we add one (recorded in [C.4](lambda-card/index.html#lambda-c4)).

*Definition 20.13 (Empty type, extension).* Extend types by $`\mathsf{Empty}` and terms by $`\mathsf{abort}_T\ t`, with no new values and the rules

$$`\frac{\Gamma\vdash t:\mathsf{Empty}}{\Gamma\vdash\mathsf{abort}_T\ t:T}\;\textsf{T-Abort}\qquad\frac{t\to t'}{\mathsf{abort}_T\ t\to\mathsf{abort}_T\ t'}\;\textsf{E-Abort}`

There is no introduction rule for $`\mathsf{Empty}` and no computation rule for $`\mathsf{abort}`.

*Lemma 20.14 (Safety with Empty).* Theorem 20.10 and Corollary 20.11 remain true for the language extended by Definition 20.13; moreover no closed value has type $`\mathsf{Empty}`.

*Proof.*

1. *No canonical form.* Every value form is the conclusion of a rule whose type is not $`\mathsf{Empty}` (Lemma 20.8, step 2), so $`\vdash v:\mathsf{Empty}` holds for no value $`v`.
2. *Progress, T-Abort.* $`t=\mathsf{abort}_T\ t_1` with $`D_1:\varnothing\vdash t_1:\mathsf{Empty}`. By $`P(D_1)`, $`t_1` steps (then E-Abort applies) or $`t_1` is a value, which step 1 rules out.
3. *Preservation, E-Abort.* Inversion of T-Abort gives $`\Gamma\vdash t_1:\mathsf{Empty}`; $`Q(E_1)` at $`\mathsf{Empty}` and T-Abort give $`\Gamma\vdash t':T`.
4. *Typing lemmas.* T-Abort binds nothing; it is handled like T-Proj1 in Lemma 20.9. $`\square`

:::disclosure
Lean 4 formalization · `no_empty_value`

```signature
theorem PLBook.Lambda.STLC.no_empty_value
    {v : PLBook.Lambda.STLC.Tm}
    (hv : PLBook.Lambda.STLC.Value v) :
    ¬ PLBook.Lambda.STLC.HasType [] v PLBook.Lambda.STLC.Ty.empty
```

`no_empty_value` rules out every value constructor against `.empty`, and `progress`, `preservation`, and `safety` in `STLC.lean` already include the `abort` cases. [View full proof in STLC.lean](lean/STLC.html#no_empty_value)
:::

*Definition 20.15 (Curry–Howard reading).* Read each type as a proposition, each context as a list of assumptions, and each derivation of $`\Gamma\vdash t:T` as a natural-deduction proof of $`T` from $`\Gamma`; the term $`t` records that proof. Explicitly:

:::table +header
*
  * Type system
  * Propositional logic
*
  * type $`T`
  * proposition $`T`
*
  * term $`t` with $`\Gamma\vdash t:T`
  * proof of $`T` from assumptions $`\Gamma`
*
  * context $`x_1{:}T_1,\dots,x_n{:}T_n`
  * assumptions $`T_1,\dots,T_n`
*
  * T-Var
  * use of an assumption
*
  * function type $`T_1\to T_2`; T-Abs / T-App
  * implication $`T_1\supset T_2`; $`\supset`-introduction / modus ponens
*
  * product $`T_1\times T_2`; T-Pair / T-Proj1, T-Proj2
  * conjunction $`T_1\wedge T_2`; $`\wedge`-intro / $`\wedge`-elim
*
  * sum $`T_1+T_2`; T-Inl, T-Inr / T-Case
  * disjunction $`T_1\vee T_2`; $`\vee`-intro / proof by cases
*
  * $`\mathsf{Empty}`; T-Abort
  * falsity $`\bot`; ex falso quodlibet
*
  * $`\mathsf{Unit}`; $`\mathsf{unit}`
  * truth $`\top`; trivial proof
*
  * computation step (E-AppAbs, E-PairBeta, E-CaseInl/Inr)
  * removing an introduction followed by an elimination (proof normalization)
*
  * preservation
  * normalization keeps the proved proposition
:::

Negation $`\neg T` is read as $`T\to\mathsf{Empty}`. Computation has a logical reading: E-AppAbs removes T-Abs followed by T-App, E-PairBeta1/2 remove T-Pair followed by a projection, and E-CaseInl/Inr remove an injection followed by T-Case. In the E-CaseInl case of Theorem 20.10(b), step 4 literally plugs the proof of the left alternative into the place of the assumption $`x_1{:}T_1`.

The following contrast pairs logic with computation along the axes engineers care about.

:::table +header
*
  * Axis
  * Programs-as-computations reading
  * Proofs-as-programs reading
*
  * What a term is
  * code to run
  * evidence that a proposition holds
*
  * Pair / injection
  * struct / tagged union
  * proof of $`\wedge` / proof of $`\vee` with a witness side
*
  * Case on a sum
  * tag dispatch
  * proof by cases
*
  * Evaluation
  * execution
  * removing detours in a proof
*
  * Inhabitant of $`\mathsf{Empty}`
  * unreachable code
  * a proof of falsity (impossible in a consistent system)
:::

# Scope, counterexamples, and the bridge to Chapter 21
%%%
tag := "ch20-s5"
%%%

*Base types are not logic.* $`\lambda z{:}\mathsf{Nat}.\mathsf{true}` has type $`\mathsf{Nat}\to\mathsf{Bool}`, but “Nat implies Bool” is not a law of logic when Nat and Bool are read as arbitrary propositions. The correspondence concerns terms whose types are built from type variables (as $`T,S` in Example 20.12) with $`\to,\times,+,\mathsf{Empty},\mathsf{Unit}`, not inhabited constants.

*Intuitionistic, not classical.* Peirce’s law $`((T\to S)\to T)\to T` holds in every truth table but has no closed term for arbitrary $`T,S`; neither does $`T+(T\to\mathsf{Empty})` (excluded middle). The logic is intuitionistic: a proof of a disjunction must say which side holds.

*Each premise matters.* Dropping the right-branch premise of T-Case breaks preservation (Exercise 20.3), even though progress survives. Dropping the annotation on injections keeps safety but loses uniqueness of types (Solutions).

*Safety is not termination.* Theorem 20.10 says a well-typed term never gets stuck; it does not say the term finishes. In this language every term does terminate, but that is a separate theorem ([Chapter 30](chapter-30/index.html)), and it is exactly what the logical reading needs: a non-terminating term of type $`\mathsf{Empty}` would be a “proof” of falsity.

*Bridge.* Products and sums are the building blocks of every data type—but only of the finite ones. A list of naturals is “Unit, or a natural paired with a list”: $`L=\mathsf{Unit}+\mathsf{Nat}\times L`, a type defined in terms of itself. [Chapter 21](chapter-21/index.html) adds such recursive types and the fixed-point operator `fix`, turning products and sums into algebraic data types. Safety extends with the same proof skeleton as here. The logical reading does not: $`\mathsf{fix}\ (\lambda x{:}\mathsf{Empty}.\,x)` has type $`\mathsf{Empty}`, so with general recursion every type is inhabited and the Curry–Howard logic becomes inconsistent. Seeing precisely where Curry–Howard breaks is one of the main lessons of the next chapter.

# Exercises
%%%
tag := "ch20-s6"
number := false
%%%

*20.1.* Reduce $`\mathsf{case}\ (\mathsf{inr}\ (\mathsf{iszero}\ 0)\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow x\mid\mathsf{inr}\ y\Rightarrow\mathsf{if}\ y\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0` to a value. For each step list the rules of its derivation and the type of the term reached.

*20.2.* Write the E-CaseInr case of preservation in four numbered steps, in the style of E-CaseInl. Which premise of T-Case is not used?

*20.3.* Replace T-Case by a rule without the premise for the right branch. (a) Give a closed term well typed under the new rule that reaches a stuck term. (b) Which part of Theorem 20.10 fails, at which step of which case? (c) Does the other part still hold?

*20.4.* For any types $`T,S`, give a closed term of type $`T\times S\to S\times T` and read its derivation as an argument.

*20.5.* Give closed terms of types $`(T\to\mathsf{Empty})+S\to(T\to S)` and $`T\to((T\to\mathsf{Empty})\to\mathsf{Empty})`. Explain why you cannot write a closed term of type $`((T\to\mathsf{Empty})\to\mathsf{Empty})\to T` for arbitrary $`T`.

*Further problem.* Make every pair $`\{t_1,t_2\}` a value, delete E-Pair1/E-Pair2, and use lazy projections $`\{t_1,t_2\}.i\to t_i`. Restate Row 3. Do progress and preservation still hold? Compare runs of $`\{0,\mathsf{pred}\ 0\}.1`.

::::proofExercise
Prove preservation for a step by E-CaseInl. Explain why the injected value has the type required by the binder in the left branch.

:::disclosure
Proof outline

Induction on the evaluation derivation $`E:t\to t'` with $`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T)`. In the E-CaseInl case there is no induction hypothesis. Invert T-Case (Lemma 20.6(d)) to get the scrutinee at $`T_1+T_2` and the left branch at $`T` under $`x_1{:}T_1`; invert T-Inl (Lemma 20.6(c)) to get $`\Gamma\vdash v_0:U_1` with $`T_1+T_2=U_1+U_2`; compare left summands to get $`U_1=T_1`; apply the substitution lemma (Lemma 20.9). The binder’s type and the value’s type agree because both are read off the same sum type, fixed by the annotation.
:::
::::

# Reading for the Seminar
%%%
tag := "ch20-s7"
number := false
%%%

*Definitions · 10 minutes.* Write T-Inl, T-Case, E-CaseInl and Lemma 20.9. Follow the four steps of Example 20.1 and give the type of each term. Draw the T-Case derivation of $`\mathit{pick}`.

*Joint proof · 30 minutes.* On the board: the E-CaseInl case of Theorem 20.10(b). Start from a typing of the redex at unknown $`T`, invert T-Case then T-Inl, compare left summands, instantiate Lemma 20.9 explicitly, and check it on step 2 of Example 20.1. Then Exercise 20.2. The remaining progress and preservation cases are self-study reading.

*Proof review · 20 minutes.* The T-Case case of progress; Exercise 20.3 and the broken step; Row 3. Last 5–7 minutes: fill in the Curry–Howard table (Definition 20.15) from memory and read $`\mathit{swap}` as an argument by cases; preview why `fix` breaks the table ([Chapter 21](chapter-21/index.html)).

*Facilitator’s hint.* Ask: where does the result type come from? (Premise (ii) of T-Case.) Where does the type of $`v_0` come from? (T-Inl, through the annotation, which evaluation ignores.)

# Solutions and Further Reading
%%%
tag := "ch20-s8"
number := false
%%%

*20.1.* Three steps. (1) $`\mathsf{iszero}\ 0\to\mathsf{true}` by E-IszeroZero, lifted by E-Inr then E-Case. (2) E-CaseInr gives $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`. (3) E-IfTrue gives $`0`. Every term has type Nat; the first by T-Case from T-Inr above T-IsZero above T-Zero, $`x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}`, and $`y{:}\mathsf{Bool}\vdash\mathsf{if}\ y\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0:\mathsf{Nat}`.

*20.2.* $`t=\mathsf{case}\ (\mathsf{inr}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \cdots`, $`t'=[x_2\mapsto v_0]t_2`; rename so $`x_1,x_2\notin\mathrm{dom}(\Gamma)`.

1. Lemma 20.6(d): (i) $`\Gamma\vdash\mathsf{inr}\ v_0\ \mathsf{as}\ T_0:T_1+T_2`, (ii), (iii) as before.
2. Lemma 20.6(c), second part: $`T_0=T_1+T_2` and (iv) $`\Gamma\vdash v_0:U_2` with $`T_1+T_2=U_1+U_2`.
3. Right summands: $`U_2=T_2`.
4. Lemma 20.9 with $`x\coloneqq x_2`, $`S\coloneqq T_2`, $`u\coloneqq t_2`, $`s\coloneqq v_0` on (iii), (iv).

Premise (ii) is unused.

*20.3.* (a) $`\mathsf{case}\ (\mathsf{inr}\ \mathsf{true}\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow x\mid\mathsf{inr}\ y\Rightarrow\mathsf{succ}\ y` has type Nat under the new rule and steps to the stuck $`\mathsf{succ}\ \mathsf{true}`. (b) Preservation fails in case E-CaseInr: step 1 no longer yields (iii), so step 4 has nothing to substitute into. (c) Progress holds; its T-Case case uses only the first premise.

*20.4.* $`\lambda z{:}T\times S.\{z.2,z.1\}`: assume $`T\wedge S`; by $`\wedge`-elim get $`S` and $`T`; by $`\wedge`-intro $`S\wedge T`; discharge.

*20.5.* $`\lambda z{:}(T\to\mathsf{Empty})+S.\ \mathsf{case}\ z\ \mathsf{of}\ \mathsf{inl}\ n\Rightarrow\lambda x{:}T.\mathsf{abort}_S\ (n\ x)\mid\mathsf{inr}\ s\Rightarrow\lambda x{:}T.s` and $`\lambda x{:}T.\lambda k{:}T\to\mathsf{Empty}.\ k\ x`. Double-negation elimination is not intuitionistically provable: a closed term of that type would, by normalization ([Chapter 30](chapter-30/index.html)) and canonical forms, have to produce a value of arbitrary $`T` from no data.

*Further problem.* Product canonical form becomes $`\{t_1,t_2\}` for arbitrary terms; progress for T-Pair gives a value; the new projection rules use only inversion. Both properties hold. Eager: $`\{0,\mathsf{pred}\ 0\}.1\to\{0,0\}.1\to 0`; lazy: one step, $`\mathsf{pred}\ 0` never evaluated. Safety constrains how each rule relates to typing, not evaluation order (compare [Chapter 15](chapter-15/index.html)).

*Further reading · Annotations and uniqueness of types.* TAPL §11.9 first presents unannotated sums, typing $`\mathsf{inl}\ t_1` at $`T_1+T_2` for every $`T_2`; safety holds with the same proofs, but types are no longer unique. The annotation restores uniqueness, so a checker can compute the type; the inference form of [C.5](lambda-card/index.html#lambda-c5) omits sums for this reason.

*Further reading · History.* TAPL §9.4 presents the correspondence; Philip Wadler, “Propositions as Types”, _Communications of the ACM_ 58(12), 2015, tells its history. TAPL §11.6 defines pairs, §11.9 sums, §11.10 Empty-like variants are discussed alongside. [TAPL contents.](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

# Sources and Formalization
%%%
tag := "ch20-notes"
number := false
%%%

Benjamin C. Pierce, _Types and Programming Languages_ (TAPL): pairs §11.6; sums with annotations §11.9; progress and preservation for functions §9.3 (Theorem 20.10 has the same form for products and sums); Curry–Howard §9.4. The Empty type extension (Definition 20.13) follows the standard natural-deduction reading of $`\bot`. [Source sections](lambda-card/index.html#lambda-sources)

Five of the six numbered results are mechanized in [`PLBook.Lambda.STLC`](lean/STLC.html) using de Bruijn indices over C.2–C.4 + `Empty`; syntax-directed inversion (Lemma 20.6) is discharged directly by pattern matching on `HasType`.

* *Lemma 20.6 (Inversion).* TAPL §9.3. Paper proof only ([§20.3](chapter-20/index.html#ch20-s2-inv); handled inline by pattern matching in `STLC.lean`).
* *Lemma 20.8 (Canonical forms).* TAPL §9.3. Checked in Lean: [`canonical_prod`](lean/STLC.html#canonical_prod), [`canonical_sum`](lean/STLC.html#canonical_sum) ([§20.4](chapter-20/index.html#ch20-s3)).
* *Lemma 20.9 (Typing lemmas).* TAPL §9.3. Checked in Lean: [`rename_typing`](lean/STLC.html#rename_typing), [`weakening`](lean/STLC.html#weakening), [`subst_preserves_typing`](lean/STLC.html#subst_preserves_typing) ([§20.4](chapter-20/index.html#ch20-s3-subst)).
* *Theorem 20.10 (Progress and preservation).* TAPL §9.3. Checked in Lean: [`progress`](lean/STLC.html#progress), [`preservation`](lean/STLC.html#preservation) ([§20.4](chapter-20/index.html#ch20-s3-thm)).
* *Corollary 20.11 (Type safety).* TAPL §8.3/§9.3. Checked in Lean: [`safety`](lean/STLC.html#safety) ([§20.4](chapter-20/index.html#ch20-s3-thm)).
* *Lemma 20.14 (Safety with Empty).* Standard extension. Checked in Lean: [`no_empty_value`](lean/STLC.html#no_empty_value), [`progress`](lean/STLC.html#progress), [`preservation`](lean/STLC.html#preservation) ([§20.5](chapter-20/index.html#ch20-s4)).
