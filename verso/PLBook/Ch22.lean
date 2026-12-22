import PLBook.Disclosure
import PLBook.Lambda.Unify

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Type Checking, Inference, and Unification" =>
%%%
tag := "ch22"
file := "chapter-22"
%%%

:::chapterGuide
*In this chapter.* Part 2 · checking annotated terms (`check`), generating constraints under a shared fresh-name discipline, and proving that `unify` terminates and returns a principal unifier ([C.5](lambda-card/index.html#lambda-c5)).

*Limit of Chapters 17–21.* Every safety theorem in [Chapters 17–21](chapter-21/index.html) begins by assuming a typing derivation $`\vdash t:T`, without giving an algorithm to decide whether one exists.

*Next.* [Chapter 23](chapter-23/index.html) generalizes inferred types at `let` (Hindley–Milner) and calls Theorem 22.8 at every generalization step.
:::

*Lean 4* · [Unify.lean](lean/Unify.html) (2 of 5 results: Lemma 22.7 `solved_var` and Theorem 22.8 `unify` termination, `unify_sound`, `unify_complete`; checker and constraint-typing soundness/completeness are paper proofs)

# Motivation: safety assumes a derivation
%%%
tag := "ch22-s0"
%%%

*Goals.* By the end of this chapter you will be able to (1) check an annotated term by comparing types already known; (2) turn those comparisons into equations when annotations are erased; (3) state the freshness conditions that make the generated equations faithful, and exhibit the collision that occurs without them; (4) solve the equations with $`\mathrm{unify}` and prove the answer is the most general one; (5) distinguish _inferring the principal type of $`t`_ from _checking whether $`t` can have a candidate type $`T`_.

Every safety theorem of [Chapters 17–21](chapter-21/index.html) begins the same way: _suppose_ $`\vdash t:T`. Progress and preservation say what a well-typed program cannot do. They do not say how to find out whether a given program is well typed. A compiler is handed a term, not a derivation, so before safety can protect a real program some algorithm must decide whether a derivation exists.

Our running example is

$$`u_{\mathsf N}=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\,\lambda x{:}\mathsf{Nat}.\,f\,(f\,x).`

The annotations tell a checker the types of $`f` and $`x` before it reads the body; every remaining step compares two types already computed (§22.2). Now erase them: $`u=\lambda f.\lambda x.f\,(f\,x)`. Nothing in $`u` mentions Nat or Bool, yet the two uses of $`f` still say something: the result of the inner call is the argument of the outer call, so the result type of $`f` must equal its parameter type. Inference records such requirements as equations between unknown types (§22.3), solves them (§22.4), and shows that the solution describes every type $`u` can have (§22.5).

Throughout, the language is the Bool/Nat/arrow fragment of [C.2](lambda-card/index.html#lambda-c2), [C.3](lambda-card/index.html#lambda-c3) and [C.5](lambda-card/index.html#lambda-c5). The `fix`, product, sum and recursive-type constructs of [Chapters 20–21](chapter-21/index.html) are left out; Exercise 22.4 adds products, and the Bridge discusses `fix`.

# Checking annotated terms
%%%
tag := "ch22-s1"
%%%

Terms here carry their parameter types, and for each term form exactly one typing rule has a conclusion of that form.

_Concrete run._ Check $`u_{\mathsf N}` in the empty context. T-Abs twice extends the context to $`\Gamma_{\mathsf N}=f{:}\mathsf{Nat}\to\mathsf{Nat},x{:}\mathsf{Nat}`. In the body, $`f\,x`: the operator has type $`\mathsf{Nat}\to\mathsf{Nat}`, the operand Nat; the domain matches, so $`f\,x:\mathsf{Nat}`. Then $`f\,(f\,x)`: same comparison, result Nat. Hence $`\vdash u_{\mathsf N}:(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}`. Every step looked up the context, read an annotation, or compared two known types.

*Definition 22.1 (The checker).* The function $`\mathrm{check}` takes a context $`\Gamma` and an annotated term $`t`, and returns a type or fails:

$$`\begin{aligned}
\mathrm{check}(\Gamma,x)&=T&&\text{if }x{:}T\in\Gamma\\
\mathrm{check}(\Gamma,\lambda x{:}T_1.t_2)&=T_1\to T_2&&\text{if }\mathrm{check}((\Gamma,x{:}T_1),t_2)=T_2\\
\mathrm{check}(\Gamma,t_1\,t_2)&=T_{12}&&\text{if }\mathrm{check}(\Gamma,t_1)=T_{11}\to T_{12}\text{ and }\mathrm{check}(\Gamma,t_2)=T_{11}\\
\mathrm{check}(\Gamma,\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3)&=T&&\text{if }\mathrm{check}(\Gamma,t_1)=\mathsf{Bool},\ \mathrm{check}(\Gamma,t_2)=T=\mathrm{check}(\Gamma,t_3)\\
\mathrm{check}(\Gamma,\mathsf{succ}\ t_1)&=\mathsf{Nat}&&\text{if }\mathrm{check}(\Gamma,t_1)=\mathsf{Nat}
\end{aligned}`

Clauses for $`\mathsf{true}`, $`\mathsf{false}`, $`0`, $`\mathsf{pred}`, $`\mathsf{iszero}` follow T-True, T-False, T-Zero, T-Pred, T-IsZero. In every other case $`\mathrm{check}` fails; for instance on $`(\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x)\,\mathsf{true}` the application clause compares Nat with Bool and fails. As in C.3, $`\Gamma,x{:}T_1` renames the parameter if $`x\in\mathrm{dom}(\Gamma)`. Each recursive call is on an immediate subterm, so $`\mathrm{check}` terminates. Note the difference between the two ways a checker can go wrong: _failing_ on a typable term, and _returning a wrong type_. Theorem 22.2 excludes both.

*Theorem 22.2 (Correctness of the checker).* For every context $`\Gamma`, annotated term $`t` and type $`T`: $`\mathrm{check}(\Gamma,t)=T` if and only if $`\Gamma\vdash t:T`.

*Proof strategy.* Two directions, two inductions. (⇒) follows the recursion of $`\mathrm{check}`, i.e. the structure of $`t`; because the abstraction clause recurses under an extended context, $`\Gamma` must be universally quantified inside the induction predicate. (⇐) follows the given derivation.

*Proof.*

1. (⇒) Let $`P(t)\coloneqq\forall\Gamma\,\forall T,\ \mathrm{check}(\Gamma,t)=T\Rightarrow\Gamma\vdash t:T`. Prove $`\forall t.\,P(t)` by structural induction.
2. Case $`t=\lambda x{:}T_1.t_2`: $`\mathrm{check}` returned $`T_1\to T_2` with $`\mathrm{check}((\Gamma,x{:}T_1),t_2)=T_2`. The induction hypothesis $`P(t_2)`, instantiated at $`\Gamma,x{:}T_1`, gives $`\Gamma,x{:}T_1\vdash t_2:T_2`; T-Abs concludes.
3. Case $`t=t_1\,t_2`: induction hypotheses $`P(t_1),P(t_2)` turn $`\mathrm{check}(\Gamma,t_1)=T_{11}\to T_{12}` and $`\mathrm{check}(\Gamma,t_2)=T_{11}` into derivations; T-App gives $`\Gamma\vdash t_1\,t_2:T_{12}`. The remaining cases are identical in shape: each clause's conditions are the premises of the unique rule.
4. (⇐) By induction on derivations of $`\Gamma\vdash t:T`. Case T-App: induction hypotheses give $`\mathrm{check}(\Gamma,t_1)=T_{11}\to T_{12}` and $`\mathrm{check}(\Gamma,t_2)=T_{11}`, so the application clause returns $`T_{12}`. Other cases are analogous. $`\square`

Since $`\mathrm{check}(\Gamma,t)` has at most one result, an annotated term has at most one type under $`\Gamma`. Every test compares known types; the parameter's type is known because the abstraction carries it. Without annotations, the checker reaches the body of $`\lambda x.t_2` knowing nothing about $`x`. Inference instead gives $`x` a type variable, turns each comparison into an equation, and solves all equations after traversing the term.

# Constraints, fresh names, and the unification algorithm
%%%
tag := "ch22-s2"
%%%

From now on terms are unannotated and types may contain type variables:

$$`T ::= X\mid\mathsf{Bool}\mid\mathsf{Nat}\mid T\to T\qquad t ::= x\mid\lambda x.t\mid t\ t\mid\mathsf{true}\mid\mathsf{false}\mid\mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid 0\mid\mathsf{succ}\ t\mid\mathsf{pred}\ t\mid\mathsf{iszero}\ t`

$`\mathrm{FV}(\cdot)` is the set of type variables occurring in a type, context, or constraint set, extended to tuples by union. In a constraint set, $`S=T` is an equation that may or may not hold; everywhere else $`=` between types means identity.

_Warm-up._ For $`s=(\lambda x.\mathsf{succ}\ x)\,0`: $`x` receives fresh $`X`; $`\mathsf{succ}\ x` contributes $`X=\mathsf{Nat}`; the application gets fresh $`Y` and contributes $`X\to\mathsf{Nat}=\mathsf{Nat}\to Y`, the comparison $`\mathrm{check}` would have made. So $`C_s=\{X=\mathsf{Nat},\ X\to\mathsf{Nat}=\mathsf{Nat}\to Y\}`, solved by $`[X\mapsto\mathsf{Nat},Y\mapsto\mathsf{Nat}]`.

Each “fresh” above must be fresh in a precise sense. A naive local reading attaches “fresh” only to the new result variable of CT-App and says nothing relating sibling premises. That is not enough, as the next example shows.

*Example 22.3 (Spurious collision under local freshness).* Let

$$`t_\times=(\lambda a.\lambda b.a)\,((\lambda z.z)\,0)\,((\lambda w.w)\,\mathsf{true}).`

It is well typed: $`(\lambda z{:}\mathsf{Nat}.z)\,0:\mathsf{Nat}`, $`(\lambda w{:}\mathsf{Bool}.w)\,\mathsf{true}:\mathsf{Bool}`, and the selector has type $`\mathsf{Nat}\to\mathsf{Bool}\to\mathsf{Nat}`, so $`\vdash t_\times:\mathsf{Nat}`.

Now generate constraints for the two arguments _separately_, each premise choosing names that are “fresh” only relative to its own subderivation. Both choose $`X` for the bound variable and $`Z` for the application result:

$$`\vdash(\lambda z.z)\,0:Z\mid\{X\to X=\mathsf{Nat}\to Z\},\qquad\vdash(\lambda w.w)\,\mathsf{true}:Z\mid\{X\to X=\mathsf{Bool}\to Z\}.`

Each set alone is solvable. Their union is not: the arrow case yields $`X=\mathsf{Nat}`, $`X=Z`, $`X=\mathsf{Bool}`, $`X=Z`; after $`[X\mapsto\mathsf{Nat}]` we reach $`\mathsf{Nat}=\mathsf{Bool}`, where $`\mathrm{unify}` fails. Two unknowns that were independent were forced to be one, and a typable term looks untypable. The violated condition is $`\mathcal X_1\cap\mathcal X_2=\varnothing` of Definition 22.4. The same collision arises through CT-If on $`\mathsf{if}\ (\lambda x.x)\,\mathsf{true}\ \mathsf{then}\ (\lambda y.y)\,0\ \mathsf{else}\ 0` when the condition and the then-branch reuse names (Exercise 22.2).

*Definition 22.4 (Constraint typing with a shared fresh-name supply).* The judgment $`\Gamma\vdash t:S\mid_{\mathcal X}C` says: under $`\Gamma`, $`t` has type $`S` provided the equations $`C` hold, and $`\mathcal X` is the set of type variables _introduced_ by this derivation. In an algorithmic traversal all new variables are drawn from one shared supply that never reissues a name and avoids $`\mathrm{FV}(\Gamma_0)` of the initial context. Read declaratively, the rules carry explicit disjointness side conditions:

$$`\frac{x{:}T\in\Gamma}{\Gamma\vdash x:T\mid_{\varnothing}\varnothing}\;\textsf{CT-Var}\qquad\frac{\Gamma,x{:}X\vdash t_2:T_2\mid_{\mathcal X}C\quad X\notin\mathcal X\cup\mathrm{FV}(\Gamma)}{\Gamma\vdash\lambda x.t_2:X\to T_2\mid_{\mathcal X\cup\{X\}}C}\;\textsf{CT-AbsInf}`

$$`\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X_1}C_1\quad\Gamma\vdash t_2:T_2\mid_{\mathcal X_2}C_2\quad (\dagger)}{\Gamma\vdash t_1\,t_2:X\mid_{\mathcal X_1\cup\mathcal X_2\cup\{X\}}C_1\cup C_2\cup\{T_1=T_2\to X\}}\;\textsf{CT-App}`

where $`(\dagger)` is:

* $`\mathcal X_1\cap\mathcal X_2=\varnothing`;
* $`\mathcal X_1\cap\mathrm{FV}(\Gamma,T_2,C_2)=\varnothing` and $`\mathcal X_2\cap\mathrm{FV}(\Gamma,T_1,C_1)=\varnothing`;
* $`X\notin\mathcal X_1\cup\mathcal X_2\cup\mathrm{FV}(\Gamma,T_1,T_2,C_1,C_2)`.

$$`\frac{\Gamma\vdash t_i:T_i\mid_{\mathcal X_i}C_i\ (i=1,2,3)\quad(\ddagger)}{\Gamma\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T_2\mid_{\mathcal X_1\cup\mathcal X_2\cup\mathcal X_3}C_1\cup C_2\cup C_3\cup\{T_1=\mathsf{Bool},T_2=T_3\}}\;\textsf{CT-If}`

where $`(\ddagger)` is: for all $`i\neq j`, $`\mathcal X_i\cap\mathcal X_j=\varnothing` and $`\mathcal X_i\cap\mathrm{FV}(\Gamma,T_j,C_j)=\varnothing`. The constants give Bool or Nat with $`\mathcal X=C=\varnothing`; CT-Succ, CT-Pred, CT-IsZero add $`T=\mathsf{Nat}` for the argument type $`T` and inherit $`\mathcal X`.

A traversal with a shared supply satisfies $`(\dagger)` and $`(\ddagger)` automatically: names issued in one premise are never issued again, and they cannot occur in a sibling's output because that sibling's output mentions only $`\mathrm{FV}(\Gamma)` and its own issued names. The declarative conditions are what the proof of Theorem 22.9(b) uses.

This is the boundary between generation and solving. In the warm-up, generation draws $`X` and $`Y` from the shared supply and records two equations in $`C_s`. From here on, track the remaining equations and the substitutions to compose on return. Solving $`X=\mathsf{Nat}` rewrites the other equation to $`\mathsf{Nat}\to\mathsf{Nat}=\mathsf{Nat}\to Y` without drawing another name.

*Definition 22.5 (Substitutions, generality, and unify).*

* (a) A substitution leaves Bool, Nat unchanged and acts on $`S\to T` componentwise; $`(\sigma\circ\gamma)T=\sigma(\gamma T)`, so the right factor acts first. Two substitutions are _equal_ if they agree on every type; by structural induction on types it suffices that they agree on every type variable. A substitution $`\sigma` _unifies_ $`C` if $`\sigma S=\sigma T` for every $`S=T\in C`.
* (b) $`\sigma\sqsubseteq\sigma'` (_$`\sigma` is more general than $`\sigma'`_) iff $`\sigma'=\gamma\circ\sigma` for some $`\gamma`. A unifier $`\sigma` of $`C` is _principal_ if $`\sigma\sqsubseteq\sigma'` for every unifier $`\sigma'` of $`C`.
* (c) $`\mathrm{unify}(C)` selects an equation $`S=T` of $`C` (by any fixed rule, so that $`\mathrm{unify}` is a function) and lets $`C'` be the rest:

:::table +header
*
  * case
  * applies when
  * continues with
  * returns
*
  * empty
  * $`C=\varnothing`
  * —
  * $`[\,]`
*
  * first
  * $`S`, $`T` identical
  * $`\mathrm{unify}(C')`
  * that result
*
  * second
  * $`S=X`, $`X\notin\mathrm{FV}(T)`
  * $`\mathrm{unify}([X\mapsto T]C')`
  * result $`\circ[X\mapsto T]`
*
  * third
  * $`T=X`, $`X\notin\mathrm{FV}(S)`
  * $`\mathrm{unify}([X\mapsto S]C')`
  * result $`\circ[X\mapsto S]`
*
  * arrow
  * $`S=S_1\to S_2`, $`T=T_1\to T_2`
  * $`\mathrm{unify}(C'\cup\{S_1=T_1,S_2=T_2\})`
  * that result
*
  * fail
  * none of the above
  * —
  * fail
:::

The test $`X\notin\mathrm{FV}(T)` is the *occurs check*.

*Example 22.6 (Inferring the type of $`u`).* Let $`u=\lambda f.\lambda x.f\,(f\,x)`. The shared supply issues $`X` to $`f`, $`Y` to $`x`, then $`Z_1`, $`Z_2` to the inner and outer applications. Let $`\Gamma=f{:}X,x{:}Y`.

1. CT-Var: $`\Gamma\vdash f:X\mid_{\varnothing}\varnothing` and $`\Gamma\vdash x:Y\mid_{\varnothing}\varnothing`.
2. CT-App with $`Z_1`: $`\Gamma\vdash f\,x:Z_1\mid_{\{Z_1\}}\{X=Y\to Z_1\}`. Condition $`(\dagger)`: $`Z_1\notin\{X,Y\}`.
3. CT-App with $`Z_2`, operator $`f` (step 1), operand $`f\,x` (step 2): $`\Gamma\vdash f\,(f\,x):Z_2\mid_{\{Z_1,Z_2\}}C_u` with $`C_u=\{X=Y\to Z_1,\ X=Z_1\to Z_2\}`. Both occurrences of $`f` read the same $`X` from $`\Gamma`; this sharing is intended, and $`(\dagger)` does not forbid it because $`X\in\mathrm{FV}(\Gamma)`, not in any $`\mathcal X_i`.
4. CT-AbsInf twice: $`\vdash u:X\to Y\to Z_2\mid_{\{X,Y,Z_1,Z_2\}}C_u`.
5. Select $`X=Y\to Z_1`; *second* ($`X\notin\{Y,Z_1\}`): $`\mathrm{unify}(\{Y\to Z_1=Z_1\to Z_2\})\circ[X\mapsto Y\to Z_1]`.
6. *arrow*: $`\mathrm{unify}(\{Y=Z_1,\ Z_1=Z_2\})`.
7. Select $`Y=Z_1`; *second*: $`\mathrm{unify}(\{Z_1=Z_2\})\circ[Y\mapsto Z_1]`.
8. Select $`Z_1=Z_2`; *second*, then *empty*: $`[Z_1\mapsto Z_2]`.

So $`\mathrm{unify}(C_u)=[Z_1\mapsto Z_2]\circ[Y\mapsto Z_1]\circ[X\mapsto Y\to Z_1]`. Applying rightmost first, $`X\mapsto Y\to Z_1\mapsto Z_1\to Z_1\mapsto Z_2\to Z_2`; hence

$$`\mathrm{unify}(C_u)=[X\mapsto Z_2\to Z_2,\ Y\mapsto Z_2,\ Z_1\mapsto Z_2],`

and the type of $`u` becomes $`(Z_2\to Z_2)\to Z_2\to Z_2`. Composition matters: the three bindings applied simultaneously map $`X` to $`Y\to Z_1` but $`Y\to Z_1` to $`Z_1\to Z_2`, so they do not unify $`C_u`. Another unifier is $`\sigma'=[X\mapsto\mathsf{Nat}\to\mathsf{Nat},Y,Z_1,Z_2\mapsto\mathsf{Nat}]`, and $`\sigma'=[Z_2\mapsto\mathsf{Nat}]\circ\mathrm{unify}(C_u)`, so $`\mathrm{unify}(C_u)\sqsubseteq\sigma'`. Failures: $`\lambda x.x\,x` yields $`\{X=X\to Y\}`, blocked by the occurs check; $`\mathsf{succ}\ \mathsf{true}` yields $`\{\mathsf{Bool}=\mathsf{Nat}\}`, a constructor clash.

The two activities of this chapter differ along every axis:

:::table +header
*
  * Axis
  * Type checking ($`\mathrm{check}`, §22.2)
  * Type inference (constraints + $`\mathrm{unify}`, §§22.3–22.5)
*
  * Input
  * annotated term, context
  * unannotated term, context
*
  * What a step does
  * compares two known types
  * emits an equation between possibly unknown types
*
  * Unknowns
  * none
  * fresh type variables from a shared supply
*
  * Output
  * the unique type, or failure
  * a principal type (unique up to renaming), or failure
*
  * Key theorem
  * Theorem 22.2 (sound and complete)
  * Theorem 22.8 + Corollary 22.10 (principal types)
*
  * Proof technique
  * structural / derivation induction
  * lexicographic measure; induction on number of calls
:::

:::table +header
*
  * Axis
  * Local freshness (naive reading)
  * Shared supply / disjointness (Definition 22.4)
*
  * Sibling premises
  * may reuse names
  * introduced sets pairwise disjoint and absent from siblings
*
  * Example 22.3
  * spurious $`\mathsf{Nat}=\mathsf{Bool}`
  * unify succeeds, type Nat
*
  * Completeness (Theorem 22.9(b))
  * fails
  * holds
:::

# Correctness of unification
%%%
tag := "ch22-s3"
%%%

Let $`\mathrm{size}(X)=\mathrm{size}(\mathsf{Bool})=\mathrm{size}(\mathsf{Nat})=1`, $`\mathrm{size}(S\to T)=1+\mathrm{size}(S)+\mathrm{size}(T)`, and $`\mathrm{size}(C)` the sum over both sides of all equations. The *degree* of $`C` is $`(|\mathrm{FV}(C)|,\mathrm{size}(C))`, ordered lexicographically. In Example 22.6 the degrees are $`(4,8)`, $`(3,6)`, $`(3,4)`, $`(2,2)`, $`(0,0)`.

*Lemma 22.7 (Solved variable).* For every substitution $`\sigma'`, type variable $`X` and types $`T,U`: if $`\sigma'X=\sigma'T`, then $`\sigma'([X\mapsto T]U)=\sigma'U`.

*Proof.* Structural induction on $`U`, with $`P(U)\coloneqq\sigma'([X\mapsto T]U)=\sigma'U`.

1. $`U=X`: $`\sigma'([X\mapsto T]X)=\sigma'T=\sigma'X`.
2. $`U` another variable, Bool or Nat: $`[X\mapsto T]U=U`.
3. $`U=U_1\to U_2`, induction hypotheses $`P(U_1),P(U_2)`: $`\sigma'([X\mapsto T]U)=\sigma'([X\mapsto T]U_1)\to\sigma'([X\mapsto T]U_2)=\sigma'U_1\to\sigma'U_2=\sigma'U`. $`\square`

:::disclosure
Lean 4 formalization · `solved_var`

```signature
theorem PLBook.Lambda.Unify.solved_var
    (σ' : PLBook.Lambda.Unify.Subst) (x : Nat)
    (T U : PLBook.Lambda.Unify.Ty)
    (h : σ' x = T.subst σ') :
    (U.subst (PLBook.Lambda.Unify.Subst.single x T)).subst σ' = U.subst σ'
```

Proved in `Unify.lean` by structural induction on `U`, splitting on `n = x` in the variable case. [View full proof in Unify.lean](lean/Unify.html#solved_var)
:::

*Theorem 22.8 (Unification).* For every constraint set $`C`:

* (a) $`\mathrm{unify}(C)` terminates, failing or returning a substitution;
* (b) if $`\mathrm{unify}(C)` returns $`\sigma`, then $`\sigma` unifies $`C`;
* (c) if $`\sigma'` unifies $`C`, then $`\mathrm{unify}(C)` returns some $`\sigma` with $`\sigma\sqsubseteq\sigma'`.

Hence $`\mathrm{unify}(C)` fails iff $`C` has no unifier, and otherwise returns a principal unifier.

*Proof strategy.* Structural induction on $`C` fails: the arrow case makes the set _larger_. So (a) uses the lexicographic degree. Once termination is known, let $`k(C)\in\mathbb N` be the number of calls in the computation of $`\mathrm{unify}(C)`; a recursive call on $`C''` has $`k(C'')=k(C)-1`, so (b) and (c) go by induction on $`k(C)`. In (c), $`\sigma'` must be universally quantified in the predicate, because the recursive call is on a rewritten set. The key step is the second case, where Lemma 22.7 transfers $`\sigma'` to the rewritten set.

*Proof of (a).*

1. first: removes $`S=S`; no variable added, size drops.
2. second: $`[X\mapsto T]C'` contains no $`X` (since $`X\notin\mathrm{FV}(T)`) and no variable outside $`\mathrm{FV}(C)`; first component drops. third: symmetric.
3. arrow: no variable added; two arrow nodes removed; size drops.
4. A lexicographically decreasing sequence in $`\mathbb N\times\mathbb N` is finite. $`\square`

*Proof of (b).* Let $`B(C)\coloneqq\forall\sigma,\ \mathrm{unify}(C)=\sigma\Rightarrow\sigma\text{ unifies }C`; induction hypothesis: $`B(C'')` for the recursive argument $`C''`.

1. empty: $`[\,]` unifies $`\varnothing`.
2. first: $`\sigma` unifies $`C'` by induction hypothesis; $`\sigma S=\sigma S`.
3. second: $`\sigma=\sigma_1\circ[X\mapsto T]` with $`\sigma_1` unifying $`[X\mapsto T]C'` by induction hypothesis. For $`U_1=U_2\in C'`: $`\sigma U_1=\sigma_1([X\mapsto T]U_1)=\sigma_1([X\mapsto T]U_2)=\sigma U_2`. For the selected equation: $`\sigma X=\sigma_1T=\sigma_1([X\mapsto T]T)=\sigma T`, using $`X\notin\mathrm{FV}(T)`. third: symmetric.
4. arrow: $`\sigma` unifies $`C'\cup\{S_1=T_1,S_2=T_2\}` by induction hypothesis, so $`\sigma(S_1\to S_2)=\sigma S_1\to\sigma S_2=\sigma T_1\to\sigma T_2=\sigma(T_1\to T_2)`. $`\square`

*Proof of (c).* Let

$$`Q(C)\coloneqq\forall\sigma',\ \sigma'\text{ unifies }C\Rightarrow\exists\sigma,\ \mathrm{unify}(C)=\sigma\wedge\sigma\sqsubseteq\sigma'.`

Induction hypothesis: $`Q(C'')` for the recursive argument. Fix $`\sigma'` unifying $`C`.

_Second case_ ($`C=\{X=T\}\cup C'`, $`X\notin\mathrm{FV}(T)`):

1. $`\sigma'X=\sigma'T`.
2. For $`U_1=U_2\in C'`, Lemma 22.7 with step 1 gives $`\sigma'([X\mapsto T]U_1)=\sigma'U_1=\sigma'U_2=\sigma'([X\mapsto T]U_2)`. So $`\sigma'` unifies $`[X\mapsto T]C'`.
3. $`Q([X\mapsto T]C')` applied to $`\sigma'` and step 2: $`\mathrm{unify}([X\mapsto T]C')=\sigma_1` and $`\sigma'=\gamma\circ\sigma_1` for some $`\gamma`.
4. So $`\mathrm{unify}(C)=\sigma=\sigma_1\circ[X\mapsto T]`; it remains to show $`\sigma'=\gamma\circ\sigma` on every variable.
5. $`Z\neq X`: $`(\gamma\circ\sigma)Z=\gamma(\sigma_1Z)=\sigma'Z` by step 3.
6. $`X`: $`(\gamma\circ\sigma)X=\gamma(\sigma_1T)=\sigma'T=\sigma'X` by step 3 then step 1.
7. Hence $`\sigma'=\gamma\circ\sigma`, i.e. $`\sigma\sqsubseteq\sigma'`.

(On the first call of Example 22.6 with $`\sigma'` as there: $`\sigma_1=[Z_1\mapsto Z_2]\circ[Y\mapsto Z_1]`, $`\gamma=[X\mapsto\mathsf{Nat}\to\mathsf{Nat},Z_2\mapsto\mathsf{Nat}]`; $`\gamma` must bind $`X` because $`\sigma_1` leaves it unchanged.)

_Other cases._ empty: $`\sigma'=\sigma'\circ[\,]`. first: $`\sigma'` unifies $`C'`; apply $`Q(C')`. third: the second case with sides exchanged. arrow: two arrow types are identical iff domains and codomains are, so $`\sigma'` unifies $`C'\cup\{S_1=T_1,S_2=T_2\}`; apply the induction hypothesis.

_Failure cannot occur._ Suppose the selected $`S=T` matches no case. (i) $`S=X`, $`X\in\mathrm{FV}(T)`, $`T\neq X`: then $`T` is an arrow containing $`X`, so $`\mathrm{size}(\sigma'T)>\mathrm{size}(\sigma'X)`, contradicting $`\sigma'X=\sigma'T`. (ii) The symmetric case. (iii) Neither side is a variable and the outermost constructors among Bool, Nat, $`\to` differ; substitution preserves them, so $`\sigma'S\neq\sigma'T`, contradiction. $`\square`

_Consequence._ If $`C` has no unifier, (b) forbids returning, so by (a) $`\mathrm{unify}(C)` fails. If $`C` has a unifier, (c) gives a result $`\sigma`, which unifies $`C` by (b), and since the result is unique, (c) gives $`\sigma\sqsubseteq\sigma''` for every unifier $`\sigma''`. $`\square`

:::disclosure
Lean 4 formalization · `unify`, `unify_sound`, `unify_complete`

```signature
def PLBook.Lambda.Unify.unify :
    List (PLBook.Lambda.Unify.Ty × PLBook.Lambda.Unify.Ty) →
    Option PLBook.Lambda.Unify.Subst
```

```signature
theorem PLBook.Lambda.Unify.unify_sound
    {C : List (PLBook.Lambda.Unify.Ty × PLBook.Lambda.Unify.Ty)}
    {σ : PLBook.Lambda.Unify.Subst}
    (h : PLBook.Lambda.Unify.unify C = some σ) :
    PLBook.Lambda.Unify.Unifies σ C
```

```signature
theorem PLBook.Lambda.Unify.unify_complete
    {C : List (PLBook.Lambda.Unify.Ty × PLBook.Lambda.Unify.Ty)}
    {σ' : PLBook.Lambda.Unify.Subst}
    (h : PLBook.Lambda.Unify.Unifies σ' C) :
    ∃ σ, PLBook.Lambda.Unify.unify C = some σ ∧
      PLBook.Lambda.Unify.MoreGeneral σ σ'
```

In `Unify.lean`, `unify` terminates by well-founded recursion on the lexicographic degree `(numVars C, constraintSize C)` (certifying part (a)); `unify_sound` and `unify_complete` follow by functional induction on `unify` using `solved_var` and the size bound `Ty.size_lt_subst_of_occurs_ne`. [View full proof in Unify.lean](lean/Unify.html#unify_sound)
:::

# Principal types
%%%
tag := "ch22-s4"
%%%

The type $`(Z_2\to Z_2)\to Z_2\to Z_2` of Example 22.6 is a type of $`u`, as is its image under $`[Z_2\mapsto\mathsf{Nat}]`. Every image has the form $`(U\to U)\to U\to U`, so $`(\mathsf{Bool}\to\mathsf{Nat})\to\mathsf{Bool}\to\mathsf{Nat}` is not one. The next results say the types of $`u` are exactly these images.

*Theorem 22.9 (Constraint typing is sound and complete).* Let $`\vdash t:S\mid_{\mathcal X}C` (Definition 22.4).

* (a) If $`\sigma` unifies $`C`, then $`\vdash t:\sigma S`.
* (b) If $`\vdash t:T`, then some unifier $`\sigma'` of $`C` satisfies $`\sigma'S=T`.

*Proof strategy.* Both parts must be generalized to arbitrary contexts. (a) is induction on the constraint derivation with predicate “$`\Gamma\vdash t:S\mid_{\mathcal X}C`, $`\sigma` unifies $`C`” $`\Rightarrow\sigma\Gamma\vdash t:\sigma S`. (b) builds the unifier piece by piece: each fresh variable is assigned the type found at its place in the given derivation. Pieces from sibling premises must be _joined_ into one substitution, and the join is well defined and harmless exactly because of $`(\dagger)`/$`(\ddagger)`. Example 22.3 shows that without them (b) is false.

*Proof of (a).*

1. Predicate: $`A(\mathcal D)\coloneqq\forall\sigma,\ \sigma\text{ unifies }C\Rightarrow\sigma\Gamma\vdash t:\sigma S` for a derivation $`\mathcal D` of $`\Gamma\vdash t:S\mid_{\mathcal X}C`.
2. CT-AbsInf: induction hypothesis gives $`\sigma\Gamma,x{:}\sigma X\vdash t_2:\sigma T_2`; T-Abs with parameter type $`\sigma X` gives $`\sigma\Gamma\vdash\lambda x.t_2:\sigma(X\to T_2)`.
3. CT-App: $`\sigma` unifies $`C_1`, $`C_2`, and $`T_1=T_2\to X`; induction hypotheses give $`\sigma\Gamma\vdash t_1:\sigma T_2\to\sigma X` and $`\sigma\Gamma\vdash t_2:\sigma T_2`; T-App gives $`\sigma\Gamma\vdash t_1\,t_2:\sigma X`.
4. Other rules analogous, using $`\sigma\mathsf{Bool}=\mathsf{Bool}`, $`\sigma\mathsf{Nat}=\mathsf{Nat}`. Take $`\Gamma=\varnothing`. $`\square`

*Proof of (b) (adaptation to unannotated abstractions).* Following TAPL §22.3 (Theorem 22.3.7) and §22.6 for unannotated abstractions, we prove the generalization

$$`G(\mathcal D)\coloneqq\forall\sigma_0\,\forall T,\ \big(\mathrm{dom}(\sigma_0)\cap\mathcal X=\varnothing\wedge\sigma_0\Gamma\vdash t:T\big)\Rightarrow\exists\sigma,\ \sigma|_{\overline{\mathcal X}}=\sigma_0|_{\overline{\mathcal X}}\wedge\sigma\text{ unifies }C\wedge\sigma S=T`

by induction on derivations $`\mathcal D`, where $`\sigma|_{\overline{\mathcal X}}` restricts to variables outside $`\mathcal X`.

1. CT-Var: take $`\sigma=\sigma_0`; inversion of T-Var on $`\sigma_0\Gamma\vdash x:T` forces $`T=\sigma_0S`.
2. CT-AbsInf: inversion of T-Abs gives some parameter type $`U` with $`T=U\to T'` and $`\sigma_0\Gamma,x{:}U\vdash t_2:T'`. Let $`\sigma_0'=\sigma_0[X\mapsto U]`. Since $`X\notin\mathrm{FV}(\Gamma)`, $`\sigma_0'\Gamma=\sigma_0\Gamma`, so $`(\sigma_0'\Gamma,x{:}\sigma_0'X)=(\sigma_0\Gamma,x{:}U)`. Since $`X\notin\mathcal X` and $`\mathrm{dom}(\sigma_0)\cap(\mathcal X\cup\{X\})=\varnothing`, we have $`\mathrm{dom}(\sigma_0')\cap\mathcal X=\varnothing`. The induction hypothesis yields $`\sigma` agreeing with $`\sigma_0'` outside $`\mathcal X` (so $`\sigma X=U` and $`\sigma` agrees with $`\sigma_0` outside $`\mathcal X\cup\{X\}`), unifying $`C`, with $`\sigma T_2=T'`; hence $`\sigma(X\to T_2)=U\to T'`.
3. CT-App: inversion of T-App gives $`\sigma_0\Gamma\vdash t_1:T_{11}\to T` and $`\sigma_0\Gamma\vdash t_2:T_{11}`. Since $`\mathrm{dom}(\sigma_0)` is disjoint from $`\mathcal X_1\cup\mathcal X_2\cup\{X\}`, the induction hypotheses give $`\sigma_1` (changing $`\sigma_0` only on $`\mathcal X_1`) with $`\sigma_1T_1=T_{11}\to T`, and $`\sigma_2` (changing $`\sigma_0` only on $`\mathcal X_2`) with $`\sigma_2T_2=T_{11}`, each unifying its $`C_i`.
4. _Join._ Define $`\sigma(Y)=\sigma_1Y` for $`Y\in\mathcal X_1`, $`\sigma_2Y` for $`Y\in\mathcal X_2`, $`T` for $`Y=X`, and $`\sigma_0Y` otherwise. This is a single function because $`\mathcal X_1`, $`\mathcal X_2`, $`\{X\}` are pairwise disjoint ($`(\dagger)`, conditions 1 and 3).
5. $`\sigma` agrees with $`\sigma_1` on $`\mathrm{FV}(T_1,C_1)`: such variables lie in $`\mathcal X_1` or outside $`\mathcal X_1\cup\mathcal X_2\cup\{X\}` (by $`\mathcal X_2\cap\mathrm{FV}(T_1,C_1)=\varnothing` and $`X\notin\mathrm{FV}(T_1,C_1)`). Symmetrically for $`\sigma_2` on $`\mathrm{FV}(T_2,C_2)`. *This is where $`(\dagger)` is used*; in Example 22.3 step 4 would have to assign the shared $`X` both Nat and Bool.
6. Hence $`\sigma` unifies $`C_1\cup C_2`, and $`\sigma T_1=T_{11}\to T=\sigma T_2\to\sigma X`, so it unifies $`T_1=T_2\to X`; $`\sigma X=T`. It agrees with $`\sigma_0` outside $`\mathcal X_1\cup\mathcal X_2\cup\{X\}`.
7. CT-If: the same three-way join, using $`(\ddagger)`. Remaining rules: as CT-Var/CT-App.
8. Apply $`G` with $`\Gamma=\varnothing`, $`\sigma_0=[\,]`. $`\square`

On $`u`, the derivation with $`f{:}\mathsf{Nat}\to\mathsf{Nat}`, $`x{:}\mathsf{Nat}` dictates $`X\mapsto\mathsf{Nat}\to\mathsf{Nat}`, $`Y,Z_1,Z_2\mapsto\mathsf{Nat}`: exactly $`\sigma'` of Example 22.6.

*Corollary 22.10 (Principal types).* Let $`\vdash t:S\mid_{\mathcal X}C`. If $`\mathrm{unify}(C)` fails, $`t` has no type. If it returns $`\sigma`, then $`\vdash t:\sigma S`, and every $`T` with $`\vdash t:T` satisfies $`T=\gamma(\sigma S)` for some $`\gamma`; i.e. $`\sigma S` is a principal type of $`t`.

*Proof.*

1. If $`\vdash t:T`, Theorem 22.9(b) gives a unifier $`\sigma'` with $`\sigma'S=T`, so by Theorem 22.8 $`\mathrm{unify}(C)` does not fail. Contrapositive: failure means no type.
2. If $`\mathrm{unify}(C)=\sigma`, $`\sigma` unifies $`C` (22.8(b)), so $`\vdash t:\sigma S` (22.9(a)).
3. Given $`\vdash t:T`, take $`\sigma'` as in step 1; 22.8(c) gives $`\sigma'=\gamma\circ\sigma`, so $`T=\gamma(\sigma S)`. $`\square`

*Example 22.11 (Inferring versus checking a candidate).* Inference asks _what is the most general type of $`t`?_ and unifies $`C` alone. Checking a closed (ground) candidate $`T` asks _can $`t` have type $`T`?_ and unifies $`C\cup\{S=T\}`. (If $`T` contains free type variables, choose the inference variables $`\mathcal X` disjoint from $`\mathrm{FV}(T)` and treat every variable in $`\mathrm{FV}(T)` as a rigid constant—equivalently, require the unifier $`\sigma` to act as the identity on $`\mathrm{FV}(T)`. Without rigidity, checking $`\lambda x.x`—which generates $`S=A\to A` and $`C=\varnothing`—against $`X\to Y` with distinct $`X,Y` would spuriously unify by identifying $`X` and $`Y`, even though $`\nvdash\lambda x.x:X\to Y`.) For $`u`, $`S=X\to Y\to Z_2`; try the ground candidate $`T=(\mathsf{Bool}\to\mathsf{Nat})\to\mathsf{Bool}\to\mathsf{Nat}`. Select the new equation first. *arrow* twice: $`X=\mathsf{Bool}\to\mathsf{Nat}`, $`Y=\mathsf{Bool}`, $`Z_2=\mathsf{Nat}`. *second* on these rewrites $`C_u` to $`\{\mathsf{Bool}\to\mathsf{Nat}=\mathsf{Bool}\to Z_1,\ \mathsf{Bool}\to\mathsf{Nat}=Z_1\to\mathsf{Nat}\}`. *arrow* then *third* fix $`Z_1\mapsto\mathsf{Nat}`, leaving $`\mathsf{Bool}\to\mathsf{Nat}=\mathsf{Nat}\to\mathsf{Nat}`; *arrow* yields $`\mathsf{Bool}=\mathsf{Nat}`: *fail*, subcase (iii). The term $`u` is typable; only the added equation made the set unsolvable. “Has no type” and “cannot have _this_ type” are different verdicts.

For annotated terms Theorem 22.2 gives at most one type; an unannotated term can have many ($`\lambda x.x:\mathsf{Nat}\to\mathsf{Nat}` and $`\mathsf{Bool}\to\mathsf{Bool}`). The principal type replaces uniqueness: every type is a substitution instance of it.

# Scope, counterexamples, and the bridge to Chapter 23
%%%
tag := "ch22-s5"
%%%

_What the results do not say._

* *Freshness is a hypothesis.* Theorem 22.9(b) and Corollary 22.10 hold only for derivations satisfying $`(\dagger)`/$`(\ddagger)`. Example 22.3 is a typable term on which locally fresh generation yields an unsolvable set. Soundness, Theorem 22.9(a), survives name collisions: collisions only add constraints.
* *Principal does not mean unique.* $`\mathrm{unify}(\{X=Y\})=[X\mapsto Y]` but $`\mathrm{unify}(\{Y=X\})=[Y\mapsto X]`; each is more general than the other. Principal types are unique only up to renaming.
* *The occurs check depends on finite types.* With the equi-recursive types of [Chapter 21](chapter-21/index.html), $`X=X\to Y` has the infinite solution $`((\cdots\to Y)\to Y)\to Y`; dropping the occurs check there is a design choice, not an error. With iso-recursive types the equation still fails, and `fold`/`unfold` must be explicit.
* *`fix` is harmless here:* a rule CT-Fix adding $`T=X\to X` for $`\mathsf{fix}\ t:X` preserves Theorems 22.8–22.9; the algorithm infers, it does not decide termination.
* *No polymorphism.* $`\mathsf{let}\ id=\lambda x.x\ \mathsf{in}\ (id\ 0,\ id\ \mathsf{true})` fails here: the single variable for $`id`'s parameter must equal both Nat and Bool. This is a genuine limitation, unlike Example 22.3: the two uses _share_ one binding.

_Bridge._ [Chapter 23](chapter-23/index.html) lets each use of a `let`-bound name receive its own fresh copy of the inferred type. Rule CT-LetGen runs $`\mathrm{unify}` on the right-hand side's constraints (Theorem 22.8), applies the result, and quantifies the variables not free in the context; instantiation draws fresh variables from the same shared supply of Definition 22.4.

## Bidirectional Type Checking
%%%
tag := "ch22-s5-bidirectional"
%%%

If a function expects an argument of type $`\mathsf{Nat}\to\mathsf{Nat}`, what can we learn about the argument $`\lambda x.x` before inspecting its body? We already know the type of $`x`. Rust, TypeScript and Lean all use information from the surrounding context. An expected type can guide a local decision and pinpoint a mismatch without waiting for a global system of equations. This idea works alongside unification.

Try a small calculus of variables, unannotated abstractions and applications. In synthesis $`\Gamma\vdash t\Rightarrow T`, the type flows up from the term. In checking $`\Gamma\vdash t\Leftarrow T`, the expected type flows down from the context. Use just four rules with known simple types.

1. Variable. If $`x{:}A\in\Gamma`, synthesize $`\Gamma\vdash x\Rightarrow A`.
2. Abstraction. To check $`\Gamma\vdash\lambda x.t\Leftarrow A\to B`, check the body $`\Gamma,x{:}A\vdash t\Leftarrow B`.
3. Application. To synthesize a type for $`f\,u`, first synthesize $`\Gamma\vdash f\Rightarrow A\to B`. Check $`\Gamma\vdash u\Leftarrow A`, then conclude $`\Gamma\vdash f\,u\Rightarrow B`.
4. Switch. If $`\Gamma\vdash t\Rightarrow A` and $`A=B` syntactically, accept $`\Gamma\vdash t\Leftarrow B`.

Now check $`\lambda x.x` against $`\mathsf{Nat}\to\mathsf{Nat}`. The abstraction rule gives $`x{:}\mathsf{Nat}`. The variable rule synthesizes $`\mathsf{Nat}` for the body, so the switch succeeds. Ask instead for $`\varnothing\vdash\lambda x.x\Rightarrow T`. No synthesis rule starts with an abstraction. The constraint algorithm earlier in this chapter can still infer $`X\to X`.

Take the switch rule to the companion text on dependent types. If two types contain computations, how can we tell whether they agree when they look different on the page?

# Exercises
%%%
tag := "ch22-s6"
number := false
%%%

*22.1.* A faulty checker returns $`T_{11}` instead of $`T_{12}` in the application clause of Definition 22.1. Find a closed annotated term on which it returns a type the term does not have (a wrong answer, not a failure). Would tests applying only identity functions detect the error?

*22.2.* Generate constraints for $`\mathsf{if}\ (\lambda x.x)\,\mathsf{true}\ \mathsf{then}\ (\lambda y.y)\,0\ \mathsf{else}\ 0` twice: with the shared supply, and with the condition and then-branch reusing names. Run $`\mathrm{unify}` on both. Which clause of $`(\ddagger)` does the second violate?

*22.3.* Generate constraints for $`0\ \mathsf{true}` and $`\lambda x.x\,x`. For each, explain why $`\mathrm{unify}` fails and name the failure subcase of Theorem 22.8(c).

*22.4.* Add $`S\times T` and a product case to $`\mathrm{unify}`. Extend Lemma 22.7, Theorem 22.8(a)–(c), and the freshness conditions of Definition 22.4 to a rule CT-Pair.

*22.5.* (Two stages.) (1) Find the principal type of $`\lambda x.\lambda f.f\,(f\,x)`. (2) Check the ground candidate $`\mathsf{Bool}\to(\mathsf{Bool}\to\mathsf{Nat})\to\mathsf{Nat}` as in Example 22.11; locate the failing equation and its subcase. Explain briefly why checking the non-ground candidate $`A\to(A\to B)\to B` (with distinct $`A,B`) must treat $`A` and $`B` as rigid.

::::proofExercise
Two parts. First, generate $`C_u` and run $`\mathrm{unify}` (Example 22.6, steps 1–8). Second, prove the CT-App case of Theorem 22.9(b) (steps 3–6), naming each use of $`(\dagger)`.

:::disclosure
Proof outline

Build $`\sigma_1`, $`\sigma_2` from the induction hypotheses; define the join on $`\mathcal X_1`, $`\mathcal X_2`, $`\{X\}`, and $`\sigma_0` elsewhere. Disjointness of the three sets makes the join a function; $`\mathcal X_2\cap\mathrm{FV}(T_1,C_1)=\varnothing` and $`X\notin\mathrm{FV}(T_1,C_1)` make it agree with $`\sigma_1` where $`\sigma_1` matters (symmetrically for $`\sigma_2`). Then check $`T_1=T_2\to X`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch22-s7"
number := false
%%%

*Definitions · 10 minutes.* Run $`\mathrm{check}` on $`u_{\mathsf N}`. Erase annotations; state Definition 22.4 and present Example 22.3 on the board (both generations).

*Joint proof · 30 minutes.* One presenter runs Example 22.6 using the case table. A second proves the second case of Theorem 22.8(c) (steps 1–7). A third proves the CT-App join of Theorem 22.9(b), pointing at $`(\dagger)`. Board-required: these two cases; the rest is self-study.

*Proof review · 20 minutes.* Do Example 22.11 and Exercise 22.3; classify each failure. Discuss what breaks if the occurs check is dropped, and why Example 22.3 differs from the `let` limitation of §22.6.

*Facilitator's hint.* In step 6 of 22.8(c), $`[X\mapsto T]` acts first; step 1 turns $`\sigma'T` back into $`\sigma'X`.

# Solutions and Further Reading
%%%
tag := "ch22-s8"
number := false
%%%

*22.1.* $`(\lambda x{:}\mathsf{Nat}.\mathsf{true})\,0`: correct checker returns Bool, faulty returns Nat; by Theorem 22.2 and uniqueness Nat is wrong. Identity functions have equal domain and codomain, so they hide the bug.

*22.2.* Shared supply: $`x{:}X`, $`Z_1`; $`y{:}Y`, $`Z_2`; constraints $`X\to X=\mathsf{Bool}\to Z_1`, $`Y\to Y=\mathsf{Nat}\to Z_2`, $`Z_1=\mathsf{Bool}`, $`Z_2=\mathsf{Nat}`; unify succeeds, type Nat. Reused names ($`X`, $`Z`) give $`X\to X=\mathsf{Bool}\to Z`, $`X\to X=\mathsf{Nat}\to Z`, failing at $`\mathsf{Bool}=\mathsf{Nat}`; violated: $`\mathcal X_1\cap\mathcal X_2=\varnothing`.

*22.3.* $`0\ \mathsf{true}`: $`\{\mathsf{Nat}=\mathsf{Bool}\to Y\}`, subcase (iii). $`\lambda x.x\,x`: $`\{X=X\to Y\}`, subcase (i); a unifier would need $`\mathrm{size}(\sigma'X)\ge\mathrm{size}(\sigma'X)+2`.

*22.4.* Product case like arrow; size counts $`\times` nodes; failure (iii) gains one constructor. CT-Pair carries the same $`(\dagger)` conditions minus the result variable.

*22.5.* (1) $`x{:}X`, $`f{:}Y`, $`C=\{Y=X\to Z_1,Y=Z_1\to Z_2\}`, principal type $`Z_2\to(Z_2\to Z_2)\to Z_2`. (2) Adding the ground candidate gives $`X=\mathsf{Bool}`, $`Y=\mathsf{Bool}\to\mathsf{Nat}`, $`Z_2=\mathsf{Nat}`, then $`Z_1=\mathsf{Nat}`, then $`\mathsf{Bool}=\mathsf{Nat}`: subcase (iii). The inner $`f\,x` alone is fine; the outer call passes a Nat to a Bool-domain $`f`. For $`A\to(A\to B)\to B`, ordinary unification would identify $`A` and $`B` and falsely accept the candidate; keeping $`A,B` rigid forces $`A=B` to fail just like $`\mathsf{Bool}=\mathsf{Nat}`.

*Further reading.* TAPL §10.3 implements the checker; with subtyping ([Chapter 24](chapter-24/index.html)) T-App itself changes. Robinson's original unification and Martelli–Montanari's rule-based presentation give alternative termination proofs. TAPL Chs. 20–21 treat infinite (recursive) types.

# Sources and Formalization
%%%
tag := "ch22-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL): constraint typing §22.3, unification §22.4, principal types §22.5, CT-AbsInf §22.6. The explicit disjointness conditions $`(\dagger)`/$`(\ddagger)` and the generalized predicate $`G` are formulated in this book to make the shared-supply convention explicit. [Source sections](lambda-card/index.html#lambda-sources)

* *Theorem 22.2.* Formulated in this book. Paper proof only ([§22.2](chapter-22/index.html#ch22-s1)).
* *Lemma 22.7.* Formulated in this book. Checked in Lean ([`solved_var`](lean/Unify.html#solved_var) · [§22.4](chapter-22/index.html#ch22-s3)).
* *Theorem 22.8.* TAPL §22.4. Checked in Lean ([`unify`](lean/Unify.html#unify), [`unify_sound`](lean/Unify.html#unify_sound), [`unify_complete`](lean/Unify.html#unify_complete) · [§22.4](chapter-22/index.html#ch22-s3)).
* *Theorem 22.9.* (a) TAPL §22.3; Paper proof only. (b) TAPL §22.3 (Theorem 22.3.7) for annotated abstractions; adaptation to CT-AbsInf in this book, Paper proof only ([§22.5](chapter-22/index.html#ch22-s4)).
* *Corollary 22.10.* TAPL §22.5. Paper proof only ([§22.5](chapter-22/index.html#ch22-s4)).
