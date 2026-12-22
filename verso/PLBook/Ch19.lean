import PLBook.Disclosure
import PLBook.Lambda.STLC

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Progress and Preservation for Functions" =>
%%%
tag := "ch19"
file := "chapter-19"
%%%

:::chapterGuide
*In this chapter.* Part 2 · progress, preservation, and type safety for the simply typed lambda calculus (STLC) with Bool, Nat, and Unit ([C.2](lambda-card/index.html#lambda-c2)–[C.3](lambda-card/index.html#lambda-c3)).

*Limit of Chapters 17–18.* [Chapter 17](chapter-17/index.html) proved type safety only without variables or functions; [Chapter 18](chapter-18/index.html) proved weakening and the substitution lemma (Theorem 18.11) on derivations alone, without connecting them to evaluation.

*Next.* [Chapter 20](chapter-20/index.html) adds products, sums, and the Curry–Howard correspondence as Row 3 of the safety table, and [Chapter 21](chapter-21/index.html) adds `fix` and recursive types (keeping safety while losing termination). [Chapter 30](chapter-30/index.html) proves strong normalization without `fix` using unary logical relations.
:::

The base is C.2 arithmetic and the structural lemmas for C.3 from Chapter 18. Here we assemble the safety proof for function evaluation with Bool, Nat, and Unit (Row 2). Products, sums, and stores are outside this proof. In the text we recover premises by inversion and prove progress and preservation; Lean 4 uses pattern matching for inversion and checks three of the four results in de Bruijn representation.

*Lean 4* · [STLC.lean](lean/STLC.html) (3 of 4 results: canonical forms, progress and preservation, and type safety in de Bruijn representation; syntax-directed inversion is handled directly by pattern matching)

# Motivation and a Worked Run
%%%
tag := "ch19-s1"
%%%

Let $`\mathit{inc}=\lambda z{:}\mathsf{Nat}.\mathsf{succ}\ z`. The term

$$`t_0=((\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.f)\ \mathit{inc})\ (\mathsf{pred}\ (\mathsf{succ}\ 0))`

has type Nat. It takes three steps and ends at the value $`\mathsf{succ}\ 0`. Every term on the way also has type Nat. A compiler engineer sees the same promise in every typed intermediate representation: if the input type-checks, no optimization or evaluation step can turn it into ill-typed code, and the runtime never meets an instruction it cannot execute. This chapter proves that this behaviour is not an accident of one example. A closed well-typed term is either a value or takes a step. A step keeps the type.

The last of the three steps is the delicate one. An application disappears, and the body of $`\mathit{inc}` appears with the argument in place of the parameter. The type of the new term cannot be read off the old typing derivation. It has to be rebuilt, and the substitution lemma ([Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3)) does the rebuilding.

## The typed language
%%%
tag := "ch19-s1-lang"
%%%

The typed language of this chapter has three groups of constructs: the Booleans and natural numbers of [C.2](lambda-card/index.html#lambda-c2), and the functions and Unit of [C.3](lambda-card/index.html#lambda-c3). We collect the parts needed here as numbered definitions.

*Definition 19.1 (Values).* A *value* is one of the following:

* $`\mathsf{true}`;
* $`\mathsf{false}`;
* a numeric value $`nv` ($`0` or $`\mathsf{succ}\ nv`);
* an abstraction $`\lambda x{:}T.t`;
* $`\mathsf{unit}`.

*Definition 19.2 (Typing rules for functions and Unit).* The typing judgment $`\Gamma\vdash t:T` is defined by the rules of C.2 (T-True, T-False, T-If, T-Zero, T-Succ, T-Pred, T-IsZero) together with the following rules:

$$`\frac{x{:}T\in\Gamma}{\Gamma\vdash x:T}\;\textsf{T-Var}\qquad\frac{\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\lambda x{:}T_1.t_2:T_1\to T_2}\;\textsf{T-Abs}\qquad\frac{\Gamma\vdash t_1:T_{11}\to T_{12}\quad\Gamma\vdash t_2:T_{11}}{\Gamma\vdash t_1\,t_2:T_{12}}\;\textsf{T-App}\qquad\frac{}{\Gamma\vdash\mathsf{unit}:\mathsf{Unit}}\;\textsf{T-Unit}`

A function of type $`T_1\to T_2` accepts arguments of type $`T_1`, its _domain_. Any result it returns has type $`T_2`, its _codomain_. Do not confuse this domain, which is a type, with $`\mathrm{dom}(\Gamma)`, the set of variables bound in a context. Types are syntax trees. Two facts follow from this:

* $`T_1\to T_2=S_1\to S_2` holds only when $`T_1=S_1` and $`T_2=S_2`.
* A function type is never Bool, Nat or Unit.

*Definition 19.3 (Call-by-value evaluation for application).* The one-step relation $`t\to t'` consists of the rules of C.2 together with the following rules:

$$`\frac{t_1\to t_1'}{t_1\,t_2\to t_1'\,t_2}\;\textsf{E-App1}\qquad\frac{t_2\to t_2'}{v_1\,t_2\to v_1\,t_2'}\;\textsf{E-App2}\qquad\frac{}{(\lambda x{:}T_{11}.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}`

Three features of these rules matter below:

1. The operand is evaluated only after the operator is a value.
2. A redex is contracted only when its operand is a value.
3. No rule steps inside an abstraction, although T-Abs does type the body.

This is the call-by-value strategy of [Chapter 15](chapter-15/index.html). The substitution $`[x\mapsto v]t` is the capture-avoiding substitution of [Chapter 14](chapter-14/index.html).

*Example 19.4 (A three-step run).* Read $`t_0` with the parenthesization conventions of the card. Its run is:

1. $`t_0\to\mathit{inc}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))` by E-App1. The premise $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.f)\ \mathit{inc}\to[f\mapsto\mathit{inc}]f=\mathit{inc}` is an instance of E-AppAbs, because $`\mathit{inc}` is a value.
2. $`\mathit{inc}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\to\mathit{inc}\ 0` by E-App2, because the operator $`\mathit{inc}` is a value. The premise $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0` is an instance of E-PredSucc.
3. $`\mathit{inc}\ 0\to[z\mapsto 0](\mathsf{succ}\ z)=\mathsf{succ}\ 0` by E-AppAbs.

Each of the four terms has type Nat in the empty context. Compare the typing derivations before and after step 3:

$$`\dfrac{\dfrac{\dfrac{\dfrac{z{:}\mathsf{Nat}\in z{:}\mathsf{Nat}}{z{:}\mathsf{Nat}\vdash z:\mathsf{Nat}}\;\textsf{T-Var}}{z{:}\mathsf{Nat}\vdash\mathsf{succ}\ z:\mathsf{Nat}}\;\textsf{T-Succ}}{\vdash\mathit{inc}:\mathsf{Nat}\to\mathsf{Nat}}\;\textsf{T-Abs}\qquad\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathit{inc}\ 0:\mathsf{Nat}}\;\textsf{T-App}\qquad\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{succ}\ 0:\mathsf{Nat}}\;\textsf{T-Succ}`

The right derivation is not a subderivation of the left one. It is obtained from the body derivation $`z{:}\mathsf{Nat}\vdash\mathsf{succ}\ z:\mathsf{Nat}` in three moves:

* replace $`z` by $`0`;
* remove the binding $`z{:}\mathsf{Nat}`;
* replace the T-Var leaf by the derivation of $`\vdash 0:\mathsf{Nat}`.

The substitution lemma performs this rebuilding for every body and every argument.

*Example 19.5 (A stuck term).* The closed term $`(\mathsf{succ}\ 0)\ 0` is stuck: it is not a value and no rule applies to it.

* E-App1 and E-App2 do not apply, because both subterms are values and values do not step ([C.8](lambda-card/index.html#lambda-c8)).
* E-AppAbs does not apply, because the operator is not an abstraction.

The term also has no type. A typing would end with T-App, so its operator would need a function type, but the only rule for $`\mathsf{succ}` gives Nat. Progress must exclude terms like this one. To do so, the application case of the proof needs one fact: a closed value of a function type is an abstraction.

# Inversion and Canonical Forms
%%%
tag := "ch19-s2"
%%%

A proof about all typed terms cannot inspect one particular derivation. Instead it reads the premises off the conclusion. In Example 19.4, the term $`\mathit{inc}\ 0` is an application, so the last rule of its derivation must be T-App. The premises of that rule give $`\mathit{inc}` a function type and give $`0` the matching argument type. The abstraction $`\mathit{inc}` in turn is typed by T-Abs, whose premise types the body under $`z{:}\mathsf{Nat}`.

*Lemma 19.6 (Inversion for functions).* For every context $`\Gamma` and every type $`T`:

* (a) If $`\Gamma\vdash x:T`, then $`x{:}T\in\Gamma`.
* (b) If $`\Gamma\vdash\lambda x{:}T_1.t_2:T` and $`x\notin\mathrm{dom}(\Gamma)`, then there exists a type $`T_2` with $`T=T_1\to T_2` and $`\Gamma,x{:}T_1\vdash t_2:T_2`.
* (c) If $`\Gamma\vdash t_1\,t_2:T`, then there exists a type $`U` with $`\Gamma\vdash t_1:U\to T` and $`\Gamma\vdash t_2:U`.
* (d) If $`\Gamma\vdash\mathsf{unit}:T`, then $`T=\mathsf{Unit}`.

*Proof strategy.* The typing system of Definition 19.2 is syntax-directed: each term form is the conclusion form of exactly one rule. So no induction is needed. A case analysis on the last rule of the derivation suffices.

*Proof.*

1. A variable, an abstraction, an application and $`\mathsf{unit}` are the conclusion forms of exactly one rule each among C.2–C.3: T-Var, T-Abs, T-App and T-Unit respectively.
2. Hence a derivation of each judgment ends with the corresponding rule. Each claim reads off the premises and the conclusion of that rule.
3. In (c), the witness $`U` is the type $`T_{11}` of that instance of T-App.
4. In (b), the binder convention of C.3 renames the parameter when necessary, so the assumption $`x\notin\mathrm{dom}(\Gamma)` costs nothing. $`\square`

*Lemma 19.7 (Canonical forms).* Let $`v` be a value.

* (a) If $`\vdash v:T_1\to T_2`, then $`v=\lambda x{:}T_1.t_2` for some variable $`x` and term $`t_2`.
* (b) If $`\vdash v:\mathsf{Unit}`, then $`v=\mathsf{unit}`.
* (c) If $`\vdash v:\mathsf{Bool}`, then $`v=\mathsf{true}` or $`v=\mathsf{false}`. If $`\vdash v:\mathsf{Nat}`, then $`v` is a numeric value.

*Proof strategy.* Split on the five value forms of Definition 19.1. For each form, determine the type its unique rule assigns. Then use the fact that distinct type constructors never coincide.

*Proof.*

1. By Definition 19.1, $`v` is $`\mathsf{true}`, $`\mathsf{false}`, a numeric value, an abstraction or $`\mathsf{unit}`.
2. A derivation for each of these forms ends, respectively, with T-True, T-False, T-Zero or T-Succ, T-Abs, or T-Unit.
3. These rules assign, respectively, the types Bool, Bool, Nat, a function type, and Unit. These types are pairwise distinct.
4. For (a): a value of type $`T_1\to T_2` must be an abstraction $`\lambda x{:}T_1'.t_2`. By Lemma 19.6(b), its type is $`T_1'\to T_2'` for some $`T_2'`. Comparing domains gives $`T_1'=T_1`.
5. For (b): a value of type Unit must be $`\mathsf{unit}`.
6. For (c): this is the canonical forms lemma of [Chapter 17](chapter-17/index.html#ch17-s2). Its proof now must also exclude abstractions and $`\mathsf{unit}`. By step 3 these have a function type and Unit, never Bool or Nat. $`\square`

:::disclosure
Lean 4 formalization · `canonical_arrow` / `canonical_unit` / `canonical_bool` / `canonical_nat`

```signature
theorem PLBook.Lambda.STLC.canonical_arrow
    {v : PLBook.Lambda.STLC.Tm} {T₁ T₂ : PLBook.Lambda.STLC.Ty}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v (PLBook.Lambda.STLC.Ty.arrow T₁ T₂)) :
    ∃ t, v = PLBook.Lambda.STLC.Tm.abs T₁ t
```

```signature
theorem PLBook.Lambda.STLC.canonical_unit
    {v : PLBook.Lambda.STLC.Tm}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v PLBook.Lambda.STLC.Ty.unit) :
    v = PLBook.Lambda.STLC.Tm.unit
```

`STLC.lean` uses de Bruijn indices (`Ctx := List Ty`), so an abstraction is `.abs T₁ t` with no variable name, and all four canonical-forms lemmas (`canonical_arrow`, `canonical_unit`, `canonical_bool`, `canonical_nat`) also rule out the pairs and injections added in Chapter 20. [View full proof in STLC.lean](lean/STLC.html#canonical_arrow)
:::

# Progress
%%%
tag := "ch19-s3"
%%%

*Theorem 19.8 (Progress and preservation).*

* (a) *Progress.* For every term $`t` and type $`T`: if $`\vdash t:T`, then $`t` is a value, or there exists a term $`t'` with $`t\to t'`.
* (b) *Preservation.* For every context $`\Gamma`, all terms $`t,t'` and every type $`T`: if $`\Gamma\vdash t:T` and $`t\to t'`, then $`\Gamma\vdash t':T`.

The two halves are proved by different inductions, so we first compare their roles.

:::table +header
*
  * Aspect
  * Progress (19.8a)
  * Preservation (19.8b)
*
  * Premise
  * $`\vdash t:T` (closed term)
  * $`\Gamma\vdash t:T` and $`t\to t'`
*
  * Conclusion
  * $`t` is a value, or $`\exists t',\ t\to t'`
  * $`\Gamma\vdash t':T`
*
  * Induction on
  * the typing derivation
  * the evaluation derivation
*
  * Key auxiliary lemma
  * Canonical forms (Lemma 19.7)
  * Substitution lemma ([Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3))
*
  * Role in excluding stuck terms
  * the current term is not stuck
  * the next term is again in the scope of progress
*
  * Fails without the closedness assumption?
  * yes: $`x{:}\mathsf{Nat}\to\mathsf{Nat}\vdash x\ 0:\mathsf{Nat}`
  * no: holds in every context $`\Gamma`
:::

*Proof strategy for (a).* The statement concerns closed terms, but the premise of T-Abs extends the context with $`x{:}T_1`. So an induction with the context fixed to $`\varnothing` would not have the right shape. We generalize to an arbitrary context and add closedness as an implication premise. The interesting case is T-App. There, once both subterms are values, canonical forms turn the operator into an abstraction, and E-AppAbs fires.

*Proof of (a).* We prove $`P(D)` for every typing derivation $`D:\Gamma\vdash t:T`, by induction on $`D`, where

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\text{ is a value}\ \vee\ \exists t',\ t\to t'\bigr).`

Statement (a) is the instance of $`P(D)` for a derivation $`D` of $`\vdash t:T`.

1. *Case T-Var.* Here $`t=x` and $`x{:}T\in\Gamma`. The empty context contains no binding, so $`\Gamma\neq\varnothing`. The premise of $`P(D)` is false, so $`P(D)` holds vacuously.
2. *Cases T-Abs and T-Unit.* The term is a value. We do not need the induction hypothesis for the body of the abstraction, and its context $`\Gamma,x{:}T_1` is not empty anyway.
3. *Case T-App.* Here $`t=t_1\,t_2` and $`T=T_{12}`. The premises are $`D_1:\Gamma\vdash t_1:T_{11}\to T_{12}` and $`D_2:\Gamma\vdash t_2:T_{11}`. The induction hypotheses are

$$`\begin{aligned}
P(D_1)&:\quad(\Gamma=\varnothing)\Rightarrow\bigl(t_1\text{ is a value}\ \vee\ \exists t_1',\ t_1\to t_1'\bigr),\\
P(D_2)&:\quad(\Gamma=\varnothing)\Rightarrow\bigl(t_2\text{ is a value}\ \vee\ \exists t_2',\ t_2\to t_2'\bigr).
\end{aligned}`

Assume $`\Gamma=\varnothing`. Both premises have the same context $`\Gamma`, so both hypotheses apply. We split into three subcases: (i) if $`t_1\to t_1'` for some $`t_1'`, then $`t_1\,t_2\to t_1'\,t_2` by E-App1; (ii) otherwise $`t_1` is a value by $`P(D_1)`, and if $`t_2\to t_2'` for some $`t_2'`, then $`t_1\,t_2\to t_1\,t_2'` by E-App2; (iii) otherwise $`t_2` is a value by $`P(D_2)`, Lemma 19.7(a) applied to $`D_1` gives $`t_1=\lambda x{:}T_{11}.t_{12}` for some $`x` and $`t_{12}`, and $`t_1\,t_2\to[x\mapsto t_2]t_{12}` by E-AppAbs.

4. *Cases for the rules of C.2.* These are the progress cases of Row 1 ([C.8](lambda-card/index.html#lambda-c8)), proved in [Chapter 17](chapter-17/index.html#ch17-s3). The guard of a conditional, and the argument of $`\mathsf{succ}`, $`\mathsf{pred}` and $`\mathsf{iszero}`, are typed in the same context $`\Gamma`, so their induction hypotheses apply. The canonical forms these cases use are Lemma 19.7(c). $`\square`

:::disclosure
Lean 4 formalization · `progress`

```signature
theorem PLBook.Lambda.STLC.progress
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T) :
    PLBook.Lambda.STLC.Value t ∨ ∃ t', PLBook.Lambda.STLC.Step t t'
```

The Lean proof generalizes `[]` to an arbitrary context `Γ` with `hΓ : [] = Γ` before inducting on `ht`, matching the paper strategy, and covers the full C.2–C.4 + `Empty` language of Chapters 19–20 using de Bruijn indices. [View full proof in STLC.lean](lean/STLC.html#progress)
:::

Only one case, T-Var, uses the assumption $`\Gamma=\varnothing` to reach its conclusion. The other cases pass the assumption on to premises with the same context. The T-App case also uses it to apply Lemma 19.7, which is stated only for the empty context.

The assumption cannot be dropped. Consider $`x{:}\mathsf{Nat}\to\mathsf{Nat}\vdash x\ 0:\mathsf{Nat}`, which holds by T-App. The term $`x\ 0` is neither a value nor able to step. In its T-App case, the hypothesis for the operator $`x` has a false premise, so it says nothing about whether $`x` is a value or steps.

# Preservation
%%%
tag := "ch19-s4"
%%%

*Proof strategy for (b).* We induct on the evaluation derivation, not on the typing derivation. The reason is that only the evaluation rule tells us the shape of $`t'`. The induction predicate quantifies over $`\Gamma` and $`T` _inside_ the predicate. This generalization is needed because the congruence cases apply the induction hypothesis to a subterm at a different type, namely the function type or its domain. The computation case E-AppAbs has no induction hypothesis at all. It needs inversion twice, an equation between arrow types, and the substitution lemma.

The substitution lemma ([Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3)) states the following. For every context $`\Gamma`, every variable $`x\notin\mathrm{dom}(\Gamma)`, all terms $`u,s` and all types $`S,T`:

$$`\text{if}\quad\Gamma,x{:}S\vdash u:T\quad\text{and}\quad\Gamma\vdash s:S,\quad\text{then}\quad\Gamma\vdash[x\mapsto s]u:T.`

*Proof of (b).* We prove $`Q(E)` for every evaluation derivation $`E:t\to t'`, by induction on $`E`, where

$$`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T).`

1. *Case E-AppAbs.* Here $`t=(\lambda x{:}T_{11}.t_{12})\,v_2` and $`t'=[x\mapsto v_2]t_{12}`. The rule has no evaluation premise, so there is no induction hypothesis. Fix $`\Gamma` and $`T`, and assume $`D:\Gamma\vdash(\lambda x{:}T_{11}.t_{12})\,v_2:T`. If necessary, rename $`x` so that $`x\notin\mathrm{dom}(\Gamma)`. Up to $`\alpha`-equivalence this renaming changes neither $`t` nor $`t'`. We must show $`\Gamma\vdash[x\mapsto v_2]t_{12}:T`: (i) Lemma 19.6(c) applied to $`D` gives a type $`U` with $`\Gamma\vdash\lambda x{:}T_{11}.t_{12}:U\to T` and $`\Gamma\vdash v_2:U`; (ii) Lemma 19.6(b) gives a type $`T_{12}` with $`U\to T=T_{11}\to T_{12}` and $`\Gamma,x{:}T_{11}\vdash t_{12}:T_{12}`; (iii) comparing domains and codomains gives $`U=T_{11}` and $`T=T_{12}`, so $`\Gamma\vdash v_2:T_{11}` and $`\Gamma,x{:}T_{11}\vdash t_{12}:T`; (iv) Theorem 18.11 with $`S\coloneqq T_{11}`, $`u\coloneqq t_{12}` and $`s\coloneqq v_2` yields $`\Gamma\vdash[x\mapsto v_2]t_{12}:T`.
2. *Case E-App1.* Here $`t=t_1\,t_2` and $`t'=t_1'\,t_2`, and the premise is $`E_1:t_1\to t_1'` with induction hypothesis

$$`Q(E_1):\quad\forall\Gamma'\,\forall S,\ (\Gamma'\vdash t_1:S)\Rightarrow(\Gamma'\vdash t_1':S).`

Fix $`\Gamma` and $`T`, and assume $`\Gamma\vdash t_1\,t_2:T`. Lemma 19.6(c) gives $`U` with $`\Gamma\vdash t_1:U\to T` and $`\Gamma\vdash t_2:U`. Apply $`Q(E_1)` with $`\Gamma'\coloneqq\Gamma` and $`S\coloneqq U\to T`. This gives $`\Gamma\vdash t_1':U\to T`, and T-App gives $`\Gamma\vdash t_1'\,t_2:T`.

3. *Case E-App2.* This case is the same as E-App1, except that the induction hypothesis is applied at the domain $`U` (Exercise 19.2).
4. *Cases for the rules of C.2.* These are the preservation cases of Row 1 ([C.8](lambda-card/index.html#lambda-c8)), proved in [Chapter 17](chapter-17/index.html#ch17-s3). No typing rule of C.2 inspects the context, so the arbitrary $`\Gamma` is carried through unchanged. $`\square`

:::disclosure
Lean 4 formalization · `preservation`

```signature
theorem PLBook.Lambda.STLC.preservation
    {Γ : PLBook.Lambda.STLC.Ctx} {t t' : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType Γ t T)
    (hstep : PLBook.Lambda.STLC.Step t t') :
    PLBook.Lambda.STLC.HasType Γ t' T
```

In `STLC.lean`, the proof inducts on `hstep : Step t t'` with `generalizing Γ T`; in the `appAbs` case, two `cases` steps invert `T-App` and `T-Abs` and `subst_preserves_typing` closes the goal with no alpha-renaming needed because terms use de Bruijn indices. [View full proof in STLC.lean](lean/STLC.html#preservation)
:::

Inversion types only the body $`t_{12}`, and only under the extra binding $`x{:}T_{11}`. The type of the result therefore comes from the substitution lemma, not from a subderivation of $`D`. Note also that substep (iv) does not use the fact that $`v_2` is a value. E-AppAbs requires a value only to fix _when_ a redex is contracted. The substitution lemma accepts any term of the right type.

*Example 19.9 (Preservation on a redex that produces a function).* In step 3 of Example 19.4, the E-AppAbs case reads $`\Gamma=\varnothing`, $`T_{11}=\mathsf{Nat}`, $`t_{12}=\mathsf{succ}\ z` and $`v_2=0`. The result of a contraction can also be larger than the redex, and it can contain a new redex:

$$`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda y{:}\mathsf{Nat}.f\ y)\ \mathit{inc}\to\lambda y{:}\mathsf{Nat}.\mathit{inc}\ y.`

Here $`T_{11}=\mathsf{Nat}\to\mathsf{Nat}`, $`t_{12}=\lambda y{:}\mathsf{Nat}.f\ y` and $`v_2=\mathit{inc}`.

* Substeps (ii)–(iii) give $`f{:}\mathsf{Nat}\to\mathsf{Nat}\vdash\lambda y{:}\mathsf{Nat}.f\ y:\mathsf{Nat}\to\mathsf{Nat}` and $`T=\mathsf{Nat}\to\mathsf{Nat}`.
* Substep (iv) gives $`\vdash\lambda y{:}\mathsf{Nat}.\mathit{inc}\ y:\mathsf{Nat}\to\mathsf{Nat}`.

The result is a value whose body contains the redex $`\mathit{inc}\ y`. Inside the proof of the substitution lemma, the step under the binder $`y` uses weakening ([Chapter 18, Lemma 18.9](chapter-18/index.html#ch18-s2)) to type $`\mathit{inc}` in the context $`y{:}\mathsf{Nat}`.

# Type Safety and the Safety Table
%%%
tag := "ch19-s5"
%%%

*Corollary 19.10 (Type safety).* For all terms $`t,t'` and every type $`T`: if $`\vdash t:T` and $`t\to^*t'`, then $`\vdash t':T`, and $`t'` is a value or there exists $`t''` with $`t'\to t''`.

*Proof strategy.* The step relation is now iterated, so we induct on the number of steps $`n`. Preservation carries the type along the run, and progress is applied once, at the final term.

*Proof.* Fix $`T`. We prove the following statement by induction on $`n\in\mathbb{N}`:

$$`R(n)\coloneqq\forall t\,\forall t',\ \bigl(\vdash t:T\ \wedge\ t\to^n t'\bigr)\Rightarrow\ \vdash t':T.`

1. *Base case.* $`R(0)` holds, because $`t\to^0 t'` means $`t'=t`.
2. *Inductive step.* Assume $`R(n)`. Let $`\vdash t:T` with $`t\to t_1\to^n t'`. Theorem 19.8(b) with $`\Gamma=\varnothing` gives $`\vdash t_1:T`. Then $`R(n)` gives $`\vdash t':T`. So $`R(n+1)` holds.
3. *Conclusion.* By definition, $`t\to^*t'` means $`t\to^n t'` for some $`n`. By steps 1–2, $`\vdash t':T`. Theorem 19.8(a) applied to $`\vdash t':T` gives the last claim. $`\square`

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

`preservation_steps` propagates typing along `Steps t t'`, and `progress` concludes at `t'`. [View full proof in STLC.lean](lean/STLC.html#safety)
:::

The proof uses only the two parts of Theorem 19.8. Each later row of the safety table therefore needs only its own cases of progress and preservation. The cases proved in this chapter form Row 2 of the safety table ([C.8](lambda-card/index.html#lambda-c8), started in [Chapter 17, §17.5](chapter-17/index.html#ch17-s4)).

*Row 2 · Functions and Unit · Chapter 19.*

* *Canonical forms.* A value of type $`T_1\to T_2` is an abstraction $`\lambda x{:}T_1.t_2`; a value of type Unit is $`\mathsf{unit}`.
* *Progress.* T-Var: no derivation of $`\vdash x:T` exists. T-Abs, T-Unit: the term is a value. T-App: the term steps by E-App1, E-App2 or E-AppAbs.
* *Preservation.* E-AppAbs: by the substitution lemma ([Theorem 18.11](chapter-18/index.html#ch18-s3)). E-App1, E-App2: by the induction hypothesis for the premise, together with Lemma 19.6(c) and T-App.

Adding Row 2 changes Row 1 in two places:

1. The canonical forms for Bool and Nat must now exclude the new values $`\lambda x{:}T_1.t_2` and $`\mathsf{unit}`.
2. The preservation cases of Row 1 are now read in an arbitrary context $`\Gamma`.

# Scope, Counterexamples, and the Bridge
%%%
tag := "ch19-s6"
%%%

Theorem 19.8 is sharp in several directions. Each item below names a hypothesis or a boundary, and shows what happens without it.

* *Closedness is essential for progress.* The open term $`x\ 0` shows this (end of §19.3).
* *Canonical forms is the load-bearing lemma.* Suppose we add a constant value $`\mathsf{bad}` with $`\Gamma\vdash\mathsf{bad}:\mathsf{Nat}\to\mathsf{Nat}` and no evaluation rule. Then the closed term $`\mathsf{bad}\ 0` is well typed and stuck (Exercise 19.4). Lemma 19.7(a) breaks, and with it subcase (iii) of the T-App progress proof.
* *Safety is not termination.* Suppose we add $`\mathsf{loop}:\mathsf{Unit}` with the rule $`\mathsf{loop}\to\mathsf{loop}`. Progress and preservation still hold, yet $`(\lambda u{:}\mathsf{Unit}.\mathsf{unit})\ \mathsf{loop}` never reaches a value (Further problem). Neither theorem bounds the number of steps.
* *Typing is conservative.* The term $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.0)\ (\lambda z{:}\mathsf{Nat}.z\ 0)` steps to $`0` and never gets stuck, but it has no type. Typing inspects the body $`z\ 0`, which evaluation never reaches. So a run that does not get stuck is no evidence that a term is typable.

These limits set up the next chapters:

* [Chapter 20](chapter-20/index.html) adds products and sums. Each new type former needs only its own canonical-forms clause and its own cases, as new rows of the safety table. The _types as propositions_ reading of this chapter’s rules then yields the Curry–Howard correspondence.
* [Chapter 21](chapter-21/index.html) adds a typed `fix`. That makes the `loop` phenomenon expressible inside the language. Safety survives, with one new preservation case, while termination is lost.
* In the pure language of this chapter, every closed well-typed term _does_ evaluate to a value. Simple induction on typing fails to prove this, because the hypothesis for a function says nothing about its applications. [Chapter 30](chapter-30/index.html) introduces unary logical relations to prove this strong normalization theorem.

# Exercises
%%%
tag := "ch19-ex"
number := false
%%%

*19.1.* Derive $`\vdash(\lambda f{:}\mathsf{Unit}\to\mathsf{Unit}.f\ \mathsf{unit})\ (\lambda z{:}\mathsf{Unit}.z):\mathsf{Unit}`. Then give its two steps, name the rule used for each, and give the type of each term.

*19.2.* Write the E-App2 case of preservation in the style of the E-App1 case. At which type is the induction hypothesis applied? Does the proof use the fact that $`v_1` is a value?

*19.3.* Show $`x{:}\mathsf{Nat}\vdash(\lambda y{:}\mathsf{Nat}.y)\ (\mathsf{succ}\ x):\mathsf{Nat}`. Then show that this term is neither a value nor able to step. Which case of the proof of Theorem 19.8(a) would fail if $`P(D)` did not assume $`\Gamma=\varnothing`?

*19.4.* Add a constant value $`\mathsf{bad}` with $`\Gamma\vdash\mathsf{bad}:\mathsf{Nat}\to\mathsf{Nat}` for every $`\Gamma`, and no evaluation rule. Which numbered result becomes false? Give a closed, well-typed, stuck term.

*Further problem.* Add a constant $`\mathsf{loop}` that is not a value, with $`\Gamma\vdash\mathsf{loop}:\mathsf{Unit}` for every $`\Gamma`, and the rule $`\mathsf{loop}\to\mathsf{loop}`. Check that progress and preservation still hold. Give a closed, well-typed application whose evaluation never reaches a value.

::::proofExercise
Prove preservation for a step by E-AppAbs. First recover the types of the body and of the argument. Then type the result of the substitution.

:::disclosure
Proof outline

Progress: induction on the typing derivation $`D:\Gamma\vdash t:T`, with $`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\text{ is a value}\vee\exists t',\ t\to t'\bigr)`. The T-App case uses Lemma 19.7.

Preservation: induction on the evaluation derivation $`E:t\to t'`, with $`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T)`. The congruence cases apply the induction hypothesis at the function type or at its domain. The E-AppAbs case uses inversion twice, the injectivity of $`\to`, and the substitution lemma.
:::
::::

# Reading for the Seminar
%%%
tag := "ch19-seminar"
number := false
%%%

*Definitions · 10 minutes.* Write T-Abs, T-App, E-AppAbs and the substitution lemma ([Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3)) on the board. Draw the two derivations of Example 19.4.

*Joint proof · 30 minutes.* This is the board case. Start from a typing of the redex $`(\lambda x{:}T_{11}.t_{12})\,v_2` at an unknown type $`T`. Then:

1. Invert twice.
2. Identify $`U` with $`T_{11}`, and $`T_{12}` with $`T`.
3. Instantiate the substitution lemma explicitly.

Finally, check the case on Example 19.9.

*Proof review · 20 minutes.* Prove the T-App case of progress. Then add the constant of Exercise 19.4 and show which subcase fails.

*Self-study.* Read the remaining progress cases, the E-App1/E-App2 cases of preservation, and Corollary 19.10.

*Facilitator’s hint.* Ask the group which result provides a typing for the substituted body. Inversion types only the original body, and only under $`x{:}T_{11}`.

# Solutions and Further Reading
%%%
tag := "ch19-sol"
number := false
%%%

*19.1.* The operator:

* T-Var and T-Unit, combined by T-App, give $`f{:}\mathsf{Unit}\to\mathsf{Unit}\vdash f\ \mathsf{unit}:\mathsf{Unit}`.
* T-Abs then gives the operator the type $`(\mathsf{Unit}\to\mathsf{Unit})\to\mathsf{Unit}`.

The operand: T-Var and T-Abs give $`\vdash\lambda z{:}\mathsf{Unit}.z:\mathsf{Unit}\to\mathsf{Unit}`. T-App gives the whole term the type Unit.

The run:

1. The first step is by E-AppAbs, to $`(\lambda z{:}\mathsf{Unit}.z)\ \mathsf{unit}`, which has type Unit.
2. The second step is by E-AppAbs, to $`\mathsf{unit}`, which has type Unit. The final value is $`\mathsf{unit}`, as Lemma 19.7(b) requires.

*19.2.* Here $`t=v_1\,t_2` and $`t'=v_1\,t_2'`, and the premise is $`E_2:t_2\to t_2'`. The induction hypothesis is $`Q(E_2):\forall\Gamma'\,\forall S,\ (\Gamma'\vdash t_2:S)\Rightarrow(\Gamma'\vdash t_2':S)`.

1. Fix $`\Gamma` and $`T`, and assume $`\Gamma\vdash v_1\,t_2:T`.
2. Lemma 19.6(c) gives $`U` with $`\Gamma\vdash v_1:U\to T` and $`\Gamma\vdash t_2:U`.
3. Apply $`Q(E_2)` with $`\Gamma'\coloneqq\Gamma` and $`S\coloneqq U`, the domain. This gives $`\Gamma\vdash t_2':U`.
4. T-App gives $`\Gamma\vdash v_1\,t_2':T`.

The fact that $`v_1` is a value is not used.

*19.3.* In the context $`x{:}\mathsf{Nat}`, the operator $`\lambda y{:}\mathsf{Nat}.y` has type $`\mathsf{Nat}\to\mathsf{Nat}` and the operand $`\mathsf{succ}\ x` has type Nat, so the application has type Nat. The term is an application, so it is not a value. It cannot step:

* E-App1 fails, because the operator is a value and cannot step.
* E-App2 would need a step of $`\mathsf{succ}\ x`. By E-Succ, that would need a step of $`x`, and no rule steps a variable.
* E-AppAbs fails, because $`\mathsf{succ}\ x` is not a value.

Without the assumption $`\Gamma=\varnothing`, the T-Var case would fail, because $`x` is neither a value nor able to step. In this term, that case is reached through subcase (ii) of the T-App case and then the T-Succ case.

*19.4.* Lemma 19.7(a) becomes false, and with it subcase (iii) of the T-App progress proof. The term $`\mathsf{bad}\ 0` has type Nat but is stuck. Preservation is unaffected, because no evaluation rule was added.

*Further problem.*

* *Preservation* gains the case $`\mathsf{loop}\to\mathsf{loop}`. The target is the same term, so the typing is reused unchanged.
* *Progress* gains the case of the new typing rule, which supplies the step $`\mathsf{loop}\to\mathsf{loop}`.
* *Non-termination.* Take $`(\lambda u{:}\mathsf{Unit}.\mathsf{unit})\ \mathsf{loop}`. Its only step is by E-App2 and returns the same term. By induction on $`n`, every $`n`-step reduct of this term is the term itself, which is not a value.

*Further reading.*

* *Closed instances of open terms.* Progress can also be stated for closed instances of open typed terms. Such a statement requires a closed value of each free variable’s type, to substitute for that variable.
* *Sources.* TAPL §9.3 proves these theorems for functions with Booleans. TAPL §11.2 adds Unit. TAPL §12.1 proves normalization, which [Chapter 30](chapter-30/index.html) develops.

# Sources and Formalization
%%%
tag := "ch19-notes"
number := false
%%%

Benjamin C. Pierce, _Types and Programming Languages_ (TAPL), §9.3, with §8.3 (Nat) and §11.2 (Unit). Lemmas 19.6–19.7 and Theorem 19.8 have the same form for this larger language. [Source sections](lambda-card/index.html#lambda-sources)

Canonical forms, progress, preservation, and type safety are mechanized in [`PLBook.Lambda.STLC`](lean/STLC.html) using de Bruijn indices over the full C.2–C.4 + `Empty` language; syntax-directed inversion (Lemma 19.6) is discharged directly by `cases` on `HasType`.

* *Lemma 19.6 (Inversion).* Follows TAPL §9.3. Paper proof only ([§19.2](chapter-19/index.html#ch19-s2); handled inline by pattern matching in `STLC.lean`).
* *Lemma 19.7 (Canonical forms).* Follows TAPL §9.3. Checked in Lean: [`canonical_arrow`](lean/STLC.html#canonical_arrow), [`canonical_unit`](lean/STLC.html#canonical_unit), [`canonical_bool`](lean/STLC.html#canonical_bool), [`canonical_nat`](lean/STLC.html#canonical_nat) ([§19.2](chapter-19/index.html#ch19-s2)).
* *Theorem 19.8 (Progress and preservation).* Follows TAPL §9.3. Checked in Lean: [`progress`](lean/STLC.html#progress), [`preservation`](lean/STLC.html#preservation) ([§19.3](chapter-19/index.html#ch19-s3)–[§19.4](chapter-19/index.html#ch19-s4)).
* *Corollary 19.10 (Type safety).* Formulated in this book. Checked in Lean: [`safety`](lean/STLC.html#safety) ([§19.5](chapter-19/index.html#ch19-s5)).
