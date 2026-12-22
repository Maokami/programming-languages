import PLBook.Disclosure
import PLBook.Lambda.STLC

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Weakening and the Substitution Lemma" =>
%%%
tag := "ch18"
file := "chapter-18"
%%%

:::chapterGuide
*In this chapter.* Part 2 · structural properties of typing contexts (permutation and weakening) and the typed substitution lemma. We prove that typing derivations survive context reordering, context extension, and capture-avoiding substitution.

*Limit of Chapter 17.* The Boolean and natural-number language of [Chapter 17](chapter-17/index.html) has no variables, so contexts stay empty and no evaluation rule substitutes a term for a variable.

*Next.* [Chapter 19](chapter-19/index.html) applies the substitution lemma (Theorem 18.11) to E-AppAbs to prove preservation and type safety for the simply typed lambda calculus. Later, [Chapter 28](chapter-28/index.html) (linear and ownership types) revisits the structural rules compared here and restricts contraction and weakening.
:::

We add variables and typed functions (C.3) to the arithmetic of C.2 and work with open typing derivations. Read the lemmas in order: permute the assumptions, rename a parameter away from a name that would clash, weaken by adding a fresh assumption, then use these tools to substitute a typed term. Evaluation safety comes in Chapter 19. The paper proofs use names; Lean 4 checks six of the seven results using de Bruijn indices, where a variable identifies its binder by position. Named parameter renaming stays on paper.

*Lean 4* · [STLC.lean](lean/STLC.html) (6 of 7 results: context scoping, closedness, exchange, weakening, substitution lemma, and closed substitution in de Bruijn representation; named parameter renaming is paper-only)

To check a term with free variables, we record the type assumed for each one. This record is its typing context. Start with the context $`\Gamma` containing just $`n{:}\mathsf{Nat}`. Under the extra binding $`x{:}\mathsf{Nat}`, the term $`\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0` has type $`\mathsf{Bool}\to\mathsf{Nat}`. Under $`\Gamma` alone, $`\mathsf{succ}\ n` has type $`\mathsf{Nat}`. Now replace $`x` by $`\mathsf{succ}\ n`. Does $`\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ \mathsf{succ}\ n\ \mathsf{else}\ 0` have type $`\mathsf{Bool}\to\mathsf{Nat}` under $`\Gamma`?

A compiler engineer meets this question every time an inliner replaces a call by the callee’s body: the argument expression was type-checked at the call site, but after inlining it sits under binders (here $`z`) that the call site never saw. This chapter proves that the answer is always yes, provided substitution avoids capture. The proof is the main tool [Chapter 19](chapter-19/index.html) needs.

# Motivation and a worked derivation
%%%
tag := "ch18-s1"
%%%

The typing judgment $`\Gamma\vdash t:T` holds when it has a finite derivation by the typing rules of the [language card](lambda-card/index.html), sections [C.2](lambda-card/index.html#lambda-c2) and [C.3](lambda-card/index.html#lambda-c3). It is a relation between contexts, terms and types, defined separately from the syntax of terms.

*Definition 18.1 (Typing context, domain, extension).* A *typing context* $`\Gamma` is a finite sequence of bindings $`x{:}T` (C.3). Its _domain_ $`\mathrm{dom}(\Gamma)` is the set of variables it binds. The *extension* $`\Gamma,x{:}T` is formed only when $`x\notin\mathrm{dom}(\Gamma)`. Hence every variable is bound at most once in any formed context, and the side condition $`x{:}T\in\Gamma` of T-Var determines $`T` uniquely from $`x` and $`\Gamma`.

*Example 18.2 (The derivations $`E_2` and $`E`).* Let $`\Gamma_2` be $`n{:}\mathsf{Nat},x{:}\mathsf{Nat},z{:}\mathsf{Bool}`. The derivation $`E_2` types the body of the opening term. Its leaves are instances of T-Var, T-Var and T-Zero.

$$`E_2:\quad\frac{\dfrac{z{:}\mathsf{Bool}\in\Gamma_2}{\Gamma_2\vdash z:\mathsf{Bool}}\,\textsf{T-Var}\qquad\dfrac{x{:}\mathsf{Nat}\in\Gamma_2}{\Gamma_2\vdash x:\mathsf{Nat}}\,\textsf{T-Var}\qquad\dfrac{}{\Gamma_2\vdash 0:\mathsf{Nat}}\,\textsf{T-Zero}}{\Gamma_2\vdash\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0:\mathsf{Nat}}\;\textsf{T-If}`

The derivation $`E` adds one T-Abs node below $`E_2`:

$$`E:\quad\frac{\Gamma_2\vdash\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0:\mathsf{Nat}}{n{:}\mathsf{Nat},x{:}\mathsf{Nat}\vdash\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0:\mathsf{Bool}\to\mathsf{Nat}}\;\textsf{T-Abs}`

Read $`E` from the root upwards. T-Abs moves the binding $`z{:}\mathsf{Bool}` from the term into the context of its premise, so all three leaves share $`\Gamma_2`. The leaf for $`z` looks up $`z{:}\mathsf{Bool}`, the leaf for $`x` looks up $`x{:}\mathsf{Nat}`, and no leaf looks up $`n{:}\mathsf{Nat}`.

So a typing judgment does _not_ say that every variable of its context occurs in the term. It says that the context supplies the type of every variable that the derivation looks up. This observation drives the whole chapter:

* *Adding* a binding for a new variable keeps every lookup. This is weakening (§18.2).
* *Reordering* bindings keeps every lookup. This is permutation (§18.2).
* *Deleting* $`x{:}\mathsf{Nat}` destroys the leaf for $`x`. Substitution (§18.3) must replace that leaf by a derivation for the argument.

*Definition 18.3 (Height of a typing derivation).* The premise $`x{:}T\in\Gamma` of T-Var is a side condition (A.5): it is checked, not derived, so a T-Var node is a leaf. The *height* $`h(D)` of a typing derivation $`D` is $`0` when its last rule has no typing premise, and otherwise $`1+\max_i h(D_i)` over its immediate subderivations $`D_i`. (This is the height of [Chapter 2](chapter-02/index.html), now for typing derivations.) In $`E_2` the three leaves have height 0 and the root has height 1; $`E` has height 2.

In $`E`, the free variables $`z` and $`x` of the body lie in $`\mathrm{dom}(\Gamma_2)=\{n,x,z\}`, and the only free variable $`x` of the root term lies in $`\{n,x\}`. This is no accident.

*Lemma 18.4 (Free variables lie in the context).* For every context $`\Gamma`, term $`t` and type $`T`: if $`\Gamma\vdash t:T` then $`\mathrm{FV}(t)\subseteq\mathrm{dom}(\Gamma)`.

*Proof strategy.* The judgment is given by a derivation, so we induct on that derivation. The only rule that changes the context is T-Abs, and there the bound variable is removed from $`\mathrm{FV}` exactly as it is added to the context.

*Proof.* Induction on a derivation $`D` of $`\Gamma\vdash t:T`, with

$$`F(D)\coloneqq\mathrm{FV}(t)\subseteq\mathrm{dom}(\Gamma).`

1. *T-Var.* $`t=x` with $`x{:}T\in\Gamma`, so $`\mathrm{FV}(t)=\{x\}\subseteq\mathrm{dom}(\Gamma)`.
2. *Constants* (T-True, T-False, T-Zero, T-Unit). $`\mathrm{FV}(t)=\varnothing`.
3. *T-If, T-Succ, T-Pred, T-IsZero, T-App.* Every premise $`D_i` has context $`\Gamma` and subject $`t_i`, an immediate subterm. The hypotheses $`F(D_i):\mathrm{FV}(t_i)\subseteq\mathrm{dom}(\Gamma)` give $`\mathrm{FV}(t)=\bigcup_i\mathrm{FV}(t_i)\subseteq\mathrm{dom}(\Gamma)`.
4. *T-Abs.* $`t=\lambda y{:}T_1.t_2` and the premise $`D_2` derives $`\Gamma,y{:}T_1\vdash t_2:T_2`. Its hypothesis is $`F(D_2):\mathrm{FV}(t_2)\subseteq\mathrm{dom}(\Gamma)\cup\{y\}`. Hence $`\mathrm{FV}(t)=\mathrm{FV}(t_2)\setminus\{y\}\subseteq\mathrm{dom}(\Gamma)`. $`\square`

*Corollary 18.5 (Typable closed judgments have closed subjects).* If $`\vdash t:T` under the empty context, then $`t` is closed.

*Proof.* Lemma 18.4 with $`\mathrm{dom}(\emptyset)=\varnothing`. $`\square`

:::disclosure
Lean 4 formalization · `hasType_closedAt` / `closed_of_empty_ctx`

```signature
theorem PLBook.Lambda.STLC.hasType_closedAt
    {Γ : PLBook.Lambda.STLC.Ctx} {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType Γ t T) :
    t.closedAt Γ.length
```

```signature
theorem PLBook.Lambda.STLC.closed_of_empty_ctx
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T) :
    t.closedAt 0
```

`STLC.lean` uses de Bruijn indices (`Ctx := List Ty`), so “every free variable lies in $`\mathrm{dom}(\Gamma)`” becomes `t.closedAt Γ.length` (every free index is strictly less than `Γ.length`), and the proof covers the full C.2–C.4 + `Empty` language of Chapters 18–20. [View full proof in STLC.lean](lean/STLC.html#hasType_closedAt)
:::

[Chapter 19](chapter-19/index.html) uses Corollary 18.5 in its proof of progress (C.8).

# Structural rules: permutation and weakening
%%%
tag := "ch18-s2"
%%%

## Intuition
%%%
tag := "ch18-s2-intuition"
%%%

The bindings of $`\Gamma_2` can be listed in another order, for instance $`n{:}\mathsf{Nat},z{:}\mathsf{Bool},x{:}\mathsf{Nat}`. Each leaf of $`E_2` still finds its binding, so the same three leaves and T-If derive the same judgment over the reordered context. Similarly, $`n{:}\mathsf{Nat}\vdash\mathsf{succ}\ n:\mathsf{Nat}` has a derivation of height 1 (T-Var, T-Succ); adding $`z{:}\mathsf{Bool}` to both of its contexts gives a derivation of $`n{:}\mathsf{Nat},z{:}\mathsf{Bool}\vdash\mathsf{succ}\ n:\mathsf{Nat}`, again of height 1.

These are two of the classic *structural rules*: rules that manipulate the context without looking at the term. A third, contraction, merges two assumptions of the same type. In our system contraction is invisible, since a formed context never binds a variable twice and one binding may be looked up any number of times. [Chapter 28](chapter-28/index.html) makes all three visible and then _restricts_ them.

:::table +header
*
  * Structural rule
  * Context change
  * Status in STLC (this chapter)
  * What it means for a program
  * Status under linear / affine types (Ch. 28)
*
  * Exchange (permutation)
  * $`\Gamma,x{:}A,y{:}B,\Delta\ \leadsto\ \Gamma,y{:}B,x{:}A,\Delta`
  * Admissible: Lemma 18.7, height-preserving
  * Order of declarations is irrelevant
  * Kept (ordered/non-commutative logics drop it)
*
  * Weakening
  * $`\Gamma\ \leadsto\ \Gamma,y{:}U` ($`y` fresh)
  * Admissible: Lemma 18.9, height-preserving
  * A resource may be left unused
  * Kept by affine types, *dropped* by linear types (“use at least once”)
*
  * Contraction
  * two uses of one assumption share it
  * Built in: T-Var may look up $`x` any number of times
  * A resource may be duplicated
  * *Dropped* by both linear and affine types (“use at most once”); this is Rust’s move semantics
:::

The comparison is the reason [Chapter 28](chapter-28/index.html) exists: memory safety by ownership is obtained precisely by refusing contraction (no silent copies of an owned pointer) and, for linear types, weakening (no silent leaks).

## Formal statements and proofs
%%%
tag := "ch18-s2-formal"
%%%

*Definition 18.6 (Permutation of a context).* A context $`\Delta` is a *permutation* of $`\Gamma` if $`\Delta` and $`\Gamma` consist of the same bindings, possibly in a different order. Then $`\mathrm{dom}(\Delta)=\mathrm{dom}(\Gamma)`, and $`x{:}T\in\Gamma\iff x{:}T\in\Delta`.

*Lemma 18.7 (Permutation).* For all $`\Gamma,\Delta,t,T`: if $`D` derives $`\Gamma\vdash t:T` and $`\Delta` is a permutation of $`\Gamma`, then $`\Delta\vdash t:T` by a derivation of height $`h(D)`.

*Proof strategy.* Induct on $`D`. The premise of T-Abs has a _longer_ context than its conclusion, so the permutation cannot be fixed in advance; it must be universally quantified inside the induction predicate.

*Proof.* Induction on $`D`, with

$$`Q(D)\coloneqq\forall\Delta,\ \Delta\text{ is a permutation of }\Gamma\ \Rightarrow\ \Delta\vdash t:T\text{ by a derivation of height }h(D).`

1. *T-Var.* $`x{:}T\in\Gamma` gives $`x{:}T\in\Delta` (Definition 18.6); T-Var gives a derivation of height 0.
2. *Constants.* The axioms of C.2 and T-Unit do not inspect the context.
3. *T-If, T-Succ, T-Pred, T-IsZero, T-App.* For each premise $`D_i`, $`Q(D_i)` at the same $`\Delta` gives $`\Delta\vdash t_i:T_i` with height $`h(D_i)`; the same rule finishes.
4. *T-Abs.* The premise $`D_2` derives $`\Gamma,y{:}T_1\vdash t_2:T_2`. Since $`y\notin\mathrm{dom}(\Gamma)=\mathrm{dom}(\Delta)`, the context $`\Delta,y{:}T_1` is formed, and it is a permutation of $`\Gamma,y{:}T_1`. So $`Q(D_2)` at $`\Delta,y{:}T_1` gives $`\Delta,y{:}T_1\vdash t_2:T_2` with height $`h(D_2)`, and T-Abs gives $`\Delta\vdash t:T`.
5. *Heights.* Each new derivation ends with the rule of $`D` above premises of the same heights, so its height is $`h(D)`. $`\square`

:::disclosure
Lean 4 formalization · `rename_typing` / `exchange`

```signature
theorem PLBook.Lambda.STLC.rename_typing
    {Γ Δ : PLBook.Lambda.STLC.Ctx} {ρ : Nat → Nat}
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (hρ : ∀ x U, Γ[x]? = some U → Δ[ρ x]? = some U)
    (ht : PLBook.Lambda.STLC.HasType Γ t T) :
    PLBook.Lambda.STLC.HasType Δ (t.rename ρ) T
```

```signature
theorem PLBook.Lambda.STLC.exchange
    {Γ : PLBook.Lambda.STLC.Ctx} {A B T : PLBook.Lambda.STLC.Ty}
    {t : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType (A :: B :: Γ) t T) :
    PLBook.Lambda.STLC.HasType (B :: A :: Γ) (t.rename PLBook.Lambda.STLC.swap0) T
```

Because `STLC.lean` uses de Bruijn indices (`Ctx := List Ty`), any type-preserving index map `ρ`—including swapping bindings (`exchange`), reordering, and weakening—follows in one sweep from `rename_typing`, with no freshness side conditions or height bookkeeping. [View full proof in STLC.lean](lean/STLC.html#rename_typing)
:::

Weakening adds a binding $`y{:}U` to every context of a derivation. This fails at a T-Abs node whose parameter is $`y`. Take $`\vdash\lambda y{:}\mathsf{Nat}.\,y:\mathsf{Nat}\to\mathsf{Nat}` and add $`y{:}\mathsf{Bool}`: the premise would need $`y{:}\mathsf{Bool},y{:}\mathsf{Nat}`, which is not formed. But the same term (up to $`\alpha`-equivalence, C.1) is $`\lambda w{:}\mathsf{Nat}.\,w`, whose derivation has the premise $`y{:}\mathsf{Bool},w{:}\mathsf{Nat}\vdash w:\mathsf{Nat}`. The next lemma performs this renaming inside any derivation.

*Lemma 18.8 (Renaming the parameter).* Let $`D` derive $`\Gamma\vdash t:T` and end with T-Abs, and let $`V` be a finite set of variables. Then $`\Gamma\vdash t:T` has a derivation of height $`h(D)` that ends with T-Abs and whose parameter is not in $`V`.

*Proof strategy.* Rename the parameter to a completely fresh variable throughout the premise derivation; freshness keeps every side condition valid, and $`\alpha`-equivalence (C.1) identifies the result with $`t`.

*Proof.*

1. Let $`t=\lambda w{:}T_1.t_2`, and let $`D_2` derive $`\Gamma,w{:}T_1\vdash t_2:T_2`.
2. Choose $`z\notin V` occurring nowhere in $`D`. Replace $`w` by $`z` at every occurrence in every judgment of $`D_2`.
3. Because $`z` is new, distinct variables stay distinct. By induction on $`D_2`, every side condition $`x{:}T\in\Delta` and every context extension remains valid, and every node is an instance of the same rule. $`\Gamma` is unchanged since $`w\notin\mathrm{dom}(\Gamma)`.
4. The result derives $`\Gamma,z{:}T_1\vdash t_2':T_2` with height $`h(D_2)`. No abstraction inside $`t_2` has parameter $`w`, because $`D_2` types each of them under a context that already binds $`w`; so $`t_2'=[w\mapsto z]t_2`.
5. $`\lambda z{:}T_1.t_2'` is $`\alpha`-equivalent to $`t`, hence equal to $`t` (C.1). T-Abs gives a derivation of height $`h(D)` with parameter $`z\notin V`. $`\square`

*Lemma 18.9 (Weakening).* For all $`\Gamma,t,T,y,U`: if $`\Gamma\vdash t:T` and $`y\notin\mathrm{dom}(\Gamma)`, then $`\Gamma,y{:}U\vdash t:T` by a derivation of the same height.

*Proof strategy.* Plain induction on $`D` fails at T-Abs: after renaming by Lemma 18.8 the premise we need is _not_ a subderivation of $`D`. Both Lemma 18.8 and Lemma 18.7 preserve height, so we induct on height instead.

*Proof.* Strong induction on height. For a derivation $`D` of $`\Gamma\vdash t:T` let

$$`W(D)\coloneqq\forall y,U,\ y\notin\mathrm{dom}(\Gamma)\ \Rightarrow\ \Gamma,y{:}U\vdash t:T\text{ by a derivation of height }h(D).`

Let $`h(D)=h` and assume $`W(D')` for every $`D'` with $`h(D')<h`.

1. *T-Var.* $`x{:}T\in\Gamma` gives $`x{:}T\in(\Gamma,y{:}U)`.
2. *Constants.* The same axiom.
3. *Rules without a binder.* Apply $`W` to each premise (height $`<h`) and reuse the rule.
4. *T-Abs.* By Lemma 18.8 with $`V=\{y\}`, $`\Gamma\vdash t:T` has a derivation of height $`h` ending with T-Abs whose parameter $`z\neq y`. Then $`t=\lambda z{:}T_1.t_2` and its premise $`D_2'` derives $`\Gamma,z{:}T_1\vdash t_2:T_2` with height $`h-1`.
5. Since $`y\notin\mathrm{dom}(\Gamma,z{:}T_1)`, $`W(D_2')` gives $`\Gamma,z{:}T_1,y{:}U\vdash t_2:T_2` with height $`h-1`.
6. $`\Gamma,y{:}U,z{:}T_1` is formed ($`z\notin\mathrm{dom}(\Gamma)`, $`z\neq y`). Lemma 18.7 reorders to it with height $`h-1`, and T-Abs gives $`\Gamma,y{:}U\vdash t:T` with height $`h`. $`\square`

:::disclosure
Lean 4 formalization · `weakening`

```signature
theorem PLBook.Lambda.STLC.weakening
    {Γ : PLBook.Lambda.STLC.Ctx} {U T : PLBook.Lambda.STLC.Ty}
    {t : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType Γ t T) :
    PLBook.Lambda.STLC.HasType (U :: Γ) t.shift T
```

In the de Bruijn representation of `STLC.lean`, prepending a new binding shifts free indices by `+1` (`t.shift`), so weakening is a one-line corollary of `rename_typing` and Lemma 18.8’s named-variable renaming is not needed. [View full proof in STLC.lean](lean/STLC.html#weakening)
:::

Note that $`D_2'` is the premise of the _renamed_ derivation, not a subderivation of $`D`. Induction on derivations (as in [Chapter 1](chapter-01/index.html)) supplies hypotheses only for immediate subderivations; induction on height covers $`D_2'` because its height is $`h-1`.

# Substitution preserves typing
%%%
tag := "ch18-s3"
%%%

## The worked example
%%%
tag := "ch18-s3-example"
%%%

Return to the opening example: $`\Gamma=n{:}\mathsf{Nat}`, $`S=\mathsf{Nat}`, $`s=\mathsf{succ}\ n` and $`t=\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0`. By the equations of capture-avoiding substitution ([Chapter 14](chapter-14/index.html), C.1, C.3), $`[x\mapsto s]t=\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ \mathsf{succ}\ n\ \mathsf{else}\ 0`.

*Example 18.10 (Substituted derivation).* With $`\Gamma_3=n{:}\mathsf{Nat},z{:}\mathsf{Bool}`, the substituted body has the following derivation.

$$`\frac{\dfrac{z{:}\mathsf{Bool}\in\Gamma_3}{\Gamma_3\vdash z:\mathsf{Bool}}\,\textsf{T-Var}\qquad\dfrac{\dfrac{n{:}\mathsf{Nat}\in\Gamma_3}{\Gamma_3\vdash n:\mathsf{Nat}}\,\textsf{T-Var}}{\Gamma_3\vdash\mathsf{succ}\ n:\mathsf{Nat}}\,\textsf{T-Succ}\qquad\dfrac{}{\Gamma_3\vdash 0:\mathsf{Nat}}\,\textsf{T-Zero}}{\Gamma_3\vdash\mathsf{if}\ z\ \mathsf{then}\ \mathsf{succ}\ n\ \mathsf{else}\ 0:\mathsf{Nat}}\;\textsf{T-If}`

T-Abs then gives $`\Gamma\vdash[x\mapsto s]t:\mathsf{Bool}\to\mathsf{Nat}`. Compared with $`E_2`: the context has lost $`x{:}\mathsf{Nat}`; the leaf for $`x` has become the derivation of $`\mathsf{succ}\ n` weakened by $`z{:}\mathsf{Bool}` (Lemma 18.9); the height of the body derivation has grown from 1 to 2. The argument $`s` is open: it uses $`n` from $`\Gamma`.

## Statement and strategy
%%%
tag := "ch18-s3-statement"
%%%

*Theorem 18.11 (Substitution lemma).* For all contexts $`\Gamma`, variables $`x`, terms $`s,t` and types $`S,T`: if $`\Gamma,x{:}S\vdash t:T` and $`\Gamma\vdash s:S`, then $`\Gamma\vdash[x\mapsto s]t:T`.

The first hypothesis includes that $`\Gamma,x{:}S` is formed, so $`x\notin\mathrm{dom}(\Gamma)`. This _typing_ substitution lemma is a different statement from the _evaluation_ substitution lemma for IMP expressions in [Chapter 10, Lemma 10.3](chapter-10/index.html#ch10-s2).

*Proof strategy.*

* *What we induct on.* The typing derivation of $`t`, not the term: the cases are the typing rules.
* *Why not plain derivation induction.* In the T-Abs case the premise context is $`\Gamma,x{:}S,y{:}T_1`, which does not _end_ with $`x{:}S`. We permute it (Lemma 18.7) to $`\Gamma,y{:}T_1,x{:}S`, producing a derivation that is not a subderivation. Permutation preserves height, so we induct on height.
* *Generalization.* $`\Gamma` is _not_ fixed before the induction: it is read from the derivation, so the hypothesis can be used at the longer context $`\Gamma,y{:}T_1`. Fixing $`\Gamma` in advance fails exactly as fixing the final state failed in [Chapter 3](chapter-03/index.html#ch03-s2).
* *The other ingredients.* Weakening (Lemma 18.9) moves $`s` under the binder; Lemma 18.4 shows the binder cannot capture free variables of $`s`.

## Proof
%%%
tag := "ch18-s3-proof"
%%%

*Proof.* Fix $`x`, $`S`, $`s`. For a derivation $`D` of a judgment $`\Gamma,x{:}S\vdash t:T` whose context ends with $`x{:}S`, let

$$`P(D)\coloneqq(\Gamma\vdash s:S)\Rightarrow(\Gamma\vdash[x\mapsto s]t:T),`

with $`\Gamma`, $`t`, $`T` read from the conclusion of $`D`. Let $`h(D)=h`, assume $`P(D')` for every such $`D'` with $`h(D')<h`, and assume $`\Gamma\vdash s:S`. Case on the last rule of $`D`.

*Variable.* $`t=w` with $`w{:}T\in(\Gamma,x{:}S)`.

1. If $`w=x`: $`x\notin\mathrm{dom}(\Gamma)`, so $`x{:}S` is the only binding of $`x` and $`T=S`. Then $`[x\mapsto s]x=s`, and $`\Gamma\vdash s:S` is the assumption.
2. If $`w\neq x`: $`w{:}T\in\Gamma` and $`[x\mapsto s]w=w`, so T-Var gives $`\Gamma\vdash w:T`.

*Constants.* For T-True, T-False, T-Zero, T-Unit, $`[x\mapsto s]t=t` (C.3) and the same axiom applies.

*Rules without a binder.* $`D` ends with T-If, T-Succ, T-Pred, T-IsZero or T-App, with premises $`D_i:\Gamma,x{:}S\vdash t_i:T_i` of height $`<h`. (For T-App: $`t=t_1\,t_2`, $`T_1=T_{11}\to T_{12}`, $`T_2=T_{11}`, $`T=T_{12}`.) The hypotheses are

$$`P(D_i):\quad(\Gamma\vdash s:S)\Rightarrow(\Gamma\vdash[x\mapsto s]t_i:T_i).`

The assumption gives each conclusion; substitution acts componentwise (C.1, C.3), so the same rule gives $`\Gamma\vdash[x\mapsto s]t:T`.

*Abstraction.* $`t=\lambda y{:}T_1.t_2`, $`T=T_1\to T_2`, and $`D` has a premise $`D_2:\Gamma,x{:}S,y{:}T_1\vdash t_2:T_2` of height $`h-1`. The hypothesis will be used at a derivation $`D_2'` (step 3) whose context is $`\Gamma,y{:}T_1,x{:}S`, read with $`\Gamma,y{:}T_1` in place of $`\Gamma`:

$$`P(D_2'):\quad(\Gamma,y{:}T_1\vdash s:S)\Rightarrow(\Gamma,y{:}T_1\vdash[x\mapsto s]t_2:T_2).`

1. The context of $`D_2` is formed, so $`y\notin\mathrm{dom}(\Gamma,x{:}S)`: hence $`y\neq x` and $`y\notin\mathrm{dom}(\Gamma)`.
2. Lemma 18.4 on $`\Gamma\vdash s:S` gives $`\mathrm{FV}(s)\subseteq\mathrm{dom}(\Gamma)`, so $`y\notin\mathrm{FV}(s)`. With $`y\neq x`, the abstraction equation of substitution applies without renaming: $`[x\mapsto s](\lambda y{:}T_1.t_2)=\lambda y{:}T_1.\,[x\mapsto s]t_2`.
3. $`\Gamma,y{:}T_1,x{:}S` is formed (step 1 and $`x\notin\mathrm{dom}(\Gamma)`) and is a permutation of $`\Gamma,x{:}S,y{:}T_1`. Lemma 18.7 gives $`D_2':\Gamma,y{:}T_1,x{:}S\vdash t_2:T_2` of height $`h-1`.
4. Lemma 18.9 on $`\Gamma\vdash s:S`, with fresh $`y` (step 1) and type $`T_1`, gives $`\Gamma,y{:}T_1\vdash s:S`.
5. $`D_2'` ends with $`x{:}S` and $`h-1<h`, so $`P(D_2')` holds. Step 4 supplies its premise: $`\Gamma,y{:}T_1\vdash[x\mapsto s]t_2:T_2`.
6. T-Abs (with $`y\notin\mathrm{dom}(\Gamma)`) gives $`\Gamma\vdash\lambda y{:}T_1.\,[x\mapsto s]t_2:T_1\to T_2`, which by step 2 is $`\Gamma\vdash[x\mapsto s]t:T`.

Thus $`P(D)` holds for all such $`D`; applying it to a derivation of the first hypothesis with the second hypothesis proves the theorem. $`\square`

:::disclosure
Lean 4 formalization · `subst_preserves_typing` / `subst_closed`

```signature
theorem PLBook.Lambda.STLC.subst_preserves_typing
    {Γ : PLBook.Lambda.STLC.Ctx} {S T : PLBook.Lambda.STLC.Ty}
    {t s : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType (S :: Γ) t T)
    (hs : PLBook.Lambda.STLC.HasType Γ s S) :
    PLBook.Lambda.STLC.HasType Γ (t.subst0 s) T
```

```signature
theorem PLBook.Lambda.STLC.subst_closed
    {S T : PLBook.Lambda.STLC.Ty} {t s : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType [S] t T)
    (hs : PLBook.Lambda.STLC.HasType [] s S) :
    PLBook.Lambda.STLC.HasType [] (t.subst0 s) T
```

In `STLC.lean`, terms use de Bruijn indices (`Ctx := List Ty`), so freshness conditions and binder renaming vanish automatically: `subst_typing` proves typing preservation for any parallel substitution `σ` by direct induction on `HasType` (using `weakening` inside `liftSubst_preserves`), and `subst_preserves_typing` specializes `σ` to index `0` (`subst0`). [View full proof in STLC.lean](lean/STLC.html#subst_preserves_typing)
:::

*Tracing Example 18.10.* There $`y` is $`z`, $`T_1=\mathsf{Bool}` and $`D_2=E_2`. Step 1 gives $`z\neq x`, $`z\neq n`; step 2 uses $`\mathrm{FV}(\mathsf{succ}\ n)=\{n\}`; step 3 reorders $`\Gamma_2` to $`n{:}\mathsf{Nat},z{:}\mathsf{Bool},x{:}\mathsf{Nat}`; step 4 is the weakened derivation of $`\mathsf{succ}\ n`; inside step 5 the T-If case and then the variable case $`w=x` install that derivation at the leaf for $`x`.

*Corollary 18.12 (Substitution of a closed value).* If $`x{:}S\vdash t:T` and $`\vdash v:S`, then $`\vdash[x\mapsto v]t:T`.

*Proof.* Theorem 18.11 with $`\Gamma=\emptyset`. $`\square`

[Chapter 19](chapter-19/index.html) needs the general Theorem 18.11, not only Corollary 18.12: preservation (C.8) is stated for every context, so the argument $`v_2` of E-AppAbs, $`(\lambda x{:}T_{11}.t_{12})\,v_2\to[x\mapsto v_2]t_{12}`, may be open.

# Scope, counterexamples and the bridge to Chapter 19
%%%
tag := "ch18-s4"
%%%

*The freshness side condition is essential.* If extension $`\Gamma,y{:}U` were allowed with $`y\in\mathrm{dom}(\Gamma)` and T-Var used the rightmost binding, weakening would fail: $`y{:}\mathsf{Nat}\vdash\mathsf{succ}\ y:\mathsf{Nat}`, but under $`y{:}\mathsf{Nat},y{:}\mathsf{Bool}` the term is untypable (Exercise 18.3).

*Capture-avoidance is essential.* Literal replacement of $`x` by $`y` in $`\lambda y{:}\mathsf{Bool}.\,x` under $`\Gamma=y{:}\mathsf{Nat}` yields $`\lambda y{:}\mathsf{Bool}.\,y:\mathsf{Bool}\to\mathsf{Bool}`, losing the promised type $`\mathsf{Bool}\to\mathsf{Nat}` (Exercise 18.2). Steps 1–2 of the abstraction case are exactly where capture is excluded.

*What the theorem does not say.* Theorem 18.11 constrains the _type_ of the result; it does not specify the operation. A capturing substitution can sometimes produce a well-typed term of the right type but the wrong meaning (see Solutions and Further Reading). Nor does the theorem say anything about evaluation: it is a statement about derivations, not steps.

*Bridge.* [Chapter 17](chapter-17/index.html) proved preservation for Bool·Nat, where no reduction rule substitutes. Adding functions adds E-AppAbs, whose result is a substitution instance. [Chapter 19](chapter-19/index.html) closes the preservation case for E-AppAbs with one application of Theorem 18.11 and combines it with progress (via Corollary 18.5 and canonical forms) into type safety for STLC.

# Exercises
%%%
tag := "ch18-s5"
number := false
%%%

*18.1.* Let $`\Gamma=f{:}\mathsf{Nat}\to\mathsf{Bool}` and suppose $`\Gamma\vdash s:\mathsf{Nat}`. Follow the proof of Theorem 18.11 for a derivation of $`\Gamma,x{:}\mathsf{Nat}\vdash f\,x:\mathsf{Bool}`. Write both induction hypotheses as formulas, and say which case uses $`\Gamma\vdash s:\mathsf{Nat}`.

*18.2.* Let $`\Gamma=y{:}\mathsf{Nat}`. Derive $`\Gamma,x{:}\mathsf{Nat}\vdash\lambda y{:}\mathsf{Bool}.\,x:\mathsf{Bool}\to\mathsf{Nat}`, and name the parameter its T-Abs node must use. Compute $`[x\mapsto y]` of the term. Then replace $`x` by $`y` literally in $`\lambda y{:}\mathsf{Bool}.\,x` and type the result. Which steps of the abstraction case exclude the second result?

*18.3.* Suppose $`\Gamma,y{:}U` were allowed when $`y\in\mathrm{dom}(\Gamma)`, with T-Var using the rightmost binding. Give a counterexample to Lemma 18.9. Which case of its proof fails?

*18.4.* Let $`\Delta` be a sequence of bindings. Prove by induction on derivations, without heights and without Lemma 18.7: if $`\Gamma,x{:}S,\Delta\vdash t:T` and $`\Gamma\vdash s:S`, then $`\Gamma,\Delta\vdash[x\mapsto s]t:T`. Which case uses weakening, and how many times?

*18.5 (Structural rules, preview of Ch. 28).* Using the comparison table of §18.2, find a term typable in STLC whose derivation uses one assumption twice, and one whose derivation uses an assumption zero times. Which of them would a linear type system reject, and which would an affine one reject?

*Further problem.* Let $`\Gamma=f{:}\mathsf{Nat}\to\mathsf{Bool}` and $`V=\lambda y{:}\mathsf{Nat}.\,f\,y`. Consider $`(\lambda g{:}\mathsf{Nat}\to\mathsf{Bool}.\,\lambda f{:}\mathsf{Nat}.\,g\,f)\,V`. Derive its type under $`\Gamma`, take the E-AppAbs step, and follow the abstraction case of Theorem 18.11 through the remaining binder. What would literal replacement of $`g` by $`V` produce?

::::proofExercise
Prove the abstraction case of the substitution lemma (Theorem 18.11). Write the context needed for the induction hypothesis and justify each change of context before applying T-Abs.

:::disclosure
Proof outline

Fix $`x,S,s`. Induction on the height of a derivation $`D` of $`\Gamma,x{:}S\vdash t:T`, with $`P(D)\coloneqq(\Gamma\vdash s:S)\Rightarrow(\Gamma\vdash[x\mapsto s]t:T)`, where $`\Gamma,t,T` are read from the conclusion of $`D`. In the abstraction case the premise’s context ends with the parameter’s binding, not with $`x{:}S`. Permutation (Lemma 18.7) reorders it without changing height, so the hypothesis applies to a derivation that is not a subderivation of $`D`. Weakening (Lemma 18.9) moves $`s` under the binder, and Lemma 18.4 rules out capture.
:::
::::

# Reading for the Seminar
%%%
tag := "ch18-s6"
number := false
%%%

*Definitions · 10 minutes.* Draw $`E_2` and $`E` (Example 18.2), write the context at every node, and compute heights (Definition 18.3). State Lemmas 18.7 and 18.9 for the contexts of the opening example. Walk through the structural-rules table, flagging contraction for [Chapter 28](chapter-28/index.html).

*Joint proof · 30 minutes.* On the board: write $`P(D)` and present the variable case of Theorem 18.11; then the abstraction case in six steps. Before step 5, ask in which context $`s` must be typed and why the hypothesis cannot be applied to $`D_2` directly. Lemmas 18.8 and 18.9 are self-study reading.

*Proof review · 20 minutes.* Work Exercise 18.2 with and without renaming, marking the T-Var leaf whose lookup changes. Discuss how Exercise 18.4 removes the need for Lemma 18.7.

*Facilitator’s hint.* Circle the binder that is still in scope after the substitution. Weakening adds exactly its binding to the derivation of $`s`, and permutation moves $`x{:}S` past it.

# Solutions and Further Reading
%%%
tag := "ch18-s7"
number := false
%%%

*18.1.* The derivation ends with T-App, with premises $`D_1:\Gamma,x{:}\mathsf{Nat}\vdash f:\mathsf{Nat}\to\mathsf{Bool}` and $`D_2:\Gamma,x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}`, both by T-Var. The hypotheses are $`P(D_1):(\Gamma\vdash s:\mathsf{Nat})\Rightarrow(\Gamma\vdash[x\mapsto s]f:\mathsf{Nat}\to\mathsf{Bool})` and $`P(D_2):(\Gamma\vdash s:\mathsf{Nat})\Rightarrow(\Gamma\vdash[x\mapsto s]x:\mathsf{Nat})`. For $`D_1`, the variable case with $`w=f\neq x` gives $`\Gamma\vdash f:\mathsf{Nat}\to\mathsf{Bool}` by T-Var without the assumption. For $`D_2`, the case $`w=x` gives $`[x\mapsto s]x=s`, and the assumption is the conclusion. T-App gives $`\Gamma\vdash f\,s:\mathsf{Bool}`, and $`f\,s=[x\mapsto s](f\,x)`.

*18.2.* $`\Gamma,x{:}\mathsf{Nat},y{:}\mathsf{Bool}` is not formed since $`y\in\mathrm{dom}(\Gamma)`. So T-Abs uses the representative $`\lambda w{:}\mathsf{Bool}.\,x` with $`w\notin\{x,y\}`; its premise $`\Gamma,x{:}\mathsf{Nat},w{:}\mathsf{Bool}\vdash x:\mathsf{Nat}` holds by T-Var. Then $`[x\mapsto y](\lambda w{:}\mathsf{Bool}.\,x)=\lambda w{:}\mathsf{Bool}.\,y`, and Theorem 18.11 gives $`y{:}\mathsf{Nat}\vdash\lambda w{:}\mathsf{Bool}.\,y:\mathsf{Bool}\to\mathsf{Nat}`. Literal replacement gives $`\lambda y{:}\mathsf{Bool}.\,y`, of type $`\mathsf{Bool}\to\mathsf{Bool}`: the lookup of $`y{:}\mathsf{Nat}` is lost. Step 1 makes the parameter differ from every variable of $`\Gamma`; step 2 then gives $`y\notin\mathrm{FV}(s)` by Lemma 18.4.

*18.3.* $`y{:}\mathsf{Nat}\vdash\mathsf{succ}\ y:\mathsf{Nat}`. Under $`y{:}\mathsf{Nat},y{:}\mathsf{Bool}`, T-Var gives $`y:\mathsf{Bool}`, so T-Succ does not apply. The T-Var case of Lemma 18.9 fails: the new binding hides the old one.

*18.4.* Take $`P(D)\coloneqq(\Gamma\vdash s:S)\Rightarrow(\Gamma,\Delta\vdash[x\mapsto s]t:T)`, with $`\Gamma,\Delta` read from $`D`. In the variable case $`w=x`, $`T=S`, and $`\Gamma,\Delta\vdash s:S` follows by Lemma 18.9 applied once per binding of $`\Delta` (each variable of $`\Delta` is fresh because $`\Gamma,x{:}S,\Delta` is formed). For $`w\neq x` the binding of $`w` lies in $`\Gamma,\Delta`. In the abstraction case the premise $`\Gamma,x{:}S,\Delta,y{:}T_1\vdash t_2:T_2` already has the required form with $`\Delta,y{:}T_1`, so the hypothesis of the immediate premise applies; Lemma 18.4 gives $`y\notin\mathrm{FV}(s)`, and T-Abs closes. Induction on derivations suffices. Theorem 18.11 is the case $`\Delta=\emptyset`. Weakening has moved from the abstraction case to the variable case, $`|\Delta|` times.

*18.5.* $`\lambda x{:}\mathsf{Nat}.\,\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ x\ \mathsf{else}\ \mathsf{pred}\ x` looks up $`x` more than once (contraction): rejected by both linear and affine systems. $`\lambda x{:}\mathsf{Nat}.\,0` never looks up $`x` (weakening): rejected by linear, accepted by affine systems. [Chapter 28](chapter-28/index.html) makes this precise (with an additive treatment of conditionals).

*Further problem.* Since $`f\in\mathrm{dom}(\Gamma)`, the derivation uses $`\lambda g{:}\mathsf{Nat}\to\mathsf{Bool}.\,\lambda w{:}\mathsf{Nat}.\,g\,w`, typed $`(\mathsf{Nat}\to\mathsf{Bool})\to(\mathsf{Nat}\to\mathsf{Bool})`; and $`\Gamma\vdash V:\mathsf{Nat}\to\mathsf{Bool}`. T-App types the application at $`\mathsf{Nat}\to\mathsf{Bool}`. E-AppAbs gives $`[g\mapsto V](\lambda w{:}\mathsf{Nat}.\,g\,w)=\lambda w{:}\mathsf{Nat}.\,V\,w` since $`w\neq g`, $`w\notin\mathrm{FV}(V)=\{f\}`. In Theorem 18.11 with $`x=g`, step 4 gives $`\Gamma,w{:}\mathsf{Nat}\vdash V:\mathsf{Nat}\to\mathsf{Bool}`; step 5 yields $`\Gamma,w{:}\mathsf{Nat}\vdash V\,w:\mathsf{Bool}`; T-Abs restores the original type. Literal replacement in $`\lambda f{:}\mathsf{Nat}.\,g\,f` would give $`\lambda f{:}\mathsf{Nat}.\,(\lambda y{:}\mathsf{Nat}.\,f\,y)\,f`: the free $`f` of $`V` is captured, $`f\,y` applies a number, and the result has no type. The step happens under the nonempty $`\Gamma`, as preservation for every context permits.

*Further reading · Typing does not determine the substitution.* Let $`\Gamma=y{:}\mathsf{Bool}`, so $`\Gamma,x{:}\mathsf{Bool}\vdash\lambda w{:}\mathsf{Bool}.\,x:\mathsf{Bool}\to\mathsf{Bool}`. Capture-avoiding substitution gives $`\lambda w{:}\mathsf{Bool}.\,y`; literal replacement in $`\lambda y{:}\mathsf{Bool}.\,x` gives $`\lambda y{:}\mathsf{Bool}.\,y`. Both have type $`\mathsf{Bool}\to\mathsf{Bool}`, so a type check cannot detect capture. Evaluation can: substitute $`\mathsf{true}` for $`y` and apply each to $`\mathsf{false}`; the results are $`\mathsf{true}` and $`\mathsf{false}`. Free variables detect it statically: $`\{y\}` versus $`\varnothing`.

*Further reading · Nameless and intrinsically typed terms.* In a nameless (de Bruijn) representation a variable is the position of its binding (TAPL §6.1). Weakening becomes a renaming of positions that skips the new binding, and substitution a map from positions to terms; passing it under a binder weakens each replacement, which is step 4 of the abstraction case. [`PLBook.Lambda.STLC`](lean/STLC.html) uses this representation in Lean 4 so that `rename_typing` and `subst_typing` avoid freshness side conditions and height bookkeeping altogether. In the prose, this book keeps named variables and typing as a separate relation (C.3); Lemma 18.8 is the form that $`\alpha`-identification (TAPL §5.3) takes for derivations.

# Sources and Formalization
%%%
tag := "ch18-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL), §9.3: permutation, weakening and preservation of types under substitution for the simply typed lambda calculus. The proofs here follow the same plan and cover every rule of C.2 and C.3. Lemmas 18.4 and 18.8 make the bound-variable convention of C.1 precise for derivations. [Source sections](lambda-card/index.html#lambda-sources) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

Six of the seven numbered results are mechanized in [`PLBook.Lambda.STLC`](lean/STLC.html) using de Bruijn indices (`Ctx := List Ty`) over the full C.2–C.4 + `Empty` language; Lemma 18.8 concerns named-variable binders and is unnecessary in the nameless representation.

* *Lemma 18.4.* Formulated in this book. Checked in Lean (de Bruijn scope bound): [`hasType_closedAt`](lean/STLC.html#hasType_closedAt) ([§18.1](chapter-18/index.html#ch18-s1)).
* *Corollary 18.5.* Formulated in this book. Checked in Lean: [`closed_of_empty_ctx`](lean/STLC.html#closed_of_empty_ctx) ([§18.1](chapter-18/index.html#ch18-s1)).
* *Lemma 18.7.* Corresponds to TAPL §9.3. Checked in Lean (general renaming and swap): [`rename_typing`](lean/STLC.html#rename_typing), [`exchange`](lean/STLC.html#exchange) ([§18.2](chapter-18/index.html#ch18-s2)).
* *Lemma 18.8.* Formulated in this book. Paper proof only ([§18.2](chapter-18/index.html#ch18-s2); automatic under de Bruijn indices).
* *Lemma 18.9.* Corresponds to TAPL §9.3. Checked in Lean: [`weakening`](lean/STLC.html#weakening) ([§18.2](chapter-18/index.html#ch18-s2)).
* *Theorem 18.11.* Corresponds to TAPL §9.3. Checked in Lean: [`subst_preserves_typing`](lean/STLC.html#subst_preserves_typing) ([§18.3](chapter-18/index.html#ch18-s3)).
* *Corollary 18.12.* Formulated in this book. Checked in Lean: [`subst_closed`](lean/STLC.html#subst_closed) ([§18.3](chapter-18/index.html#ch18-s3)).
