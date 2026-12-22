import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "General Recursion: fix, Recursive Types, and Algebraic Data Types" =>
%%%
tag := "ch21"
file := "chapter-21"
%%%

:::chapterGuide
*In this chapter.* Part 2 · term-level recursion (`fix`), iso-recursive types ($`\mu X.T`), and algebraic data types ([C.4′](lambda-card/index.html#lambda-c4p)). This is the first chapter in which a well-typed program may fail to terminate.

*Limit of Chapters 17–20.* The language of [Chapters 17–20](chapter-20/index.html) has no recursion and no unbounded data, so every closed well-typed term reaches a value. The price is that we cannot write a factorial, a list, or a tree.

*Next.* [Chapter 22](chapter-22/index.html) infers the types written here by hand; [Chapter 34](chapter-34/index.html) gives `fix` a denotational meaning as a least fixed point in PCF; and [Chapter 30](chapter-30/index.html) explains with unary logical relations why termination holds _without_ `fix` or negative $`\mu`.
:::

*Lean 4* · Paper proof only (4 results: Theorem 21.6, Lemma 21.7, Lemma 21.12, Theorem 21.13)

# Motivation: what the typed language cannot say
%%%
tag := "ch21-s1"
%%%

A compiler engineer reading [Chapters 17–20](chapter-20/index.html) will soon want to write

```
let rec fact n = if n = 0 then 1 else n * fact (n - 1)
type list = Nil | Cons of nat * list
```

Neither is expressible. The first needs a function to refer to itself. The second needs a type to refer to itself. In the untyped calculus of [Chapter 14](chapter-14/index.html), self-reference was available through self-application, as in $`\Omega=(\lambda x.x\,x)\,(\lambda x.x\,x)`. The typed language rules this out. For $`x\,x` to be typed, $`x` would need a type $`T` with $`T=T\to S`. No finite type tree satisfies this equation, so T-App cannot type the term.

This chapter adds self-reference back in two controlled forms:

1. *Term-level recursion:* a primitive operator $`\mathsf{fix}` with its own typing and evaluation rules (§21.2–21.4).
2. *Type-level recursion:* recursive types $`\mu X.T`, which let a type mention itself (§21.5–21.6). Lists and trees then become _algebraic data types_ built from products, sums, and $`\mu` (§21.7).

Both additions keep type safety, which is the content of Theorems 21.6 and 21.13, but both destroy termination (§21.8). Recursive types even recover $`\Omega` without $`\mathsf{fix}`. This trade—safety kept, termination lost—is the central lesson of the chapter.

# Intuition: recursion as a fixed point
%%%
tag := "ch21-s2"
%%%

Write the factorial body with the recursive call abstracted away:

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ \ldots\ \mathsf{else}\ \ldots f\,(\mathsf{pred}\ x)\ldots`

$`G` is a _generator_. Given an approximation $`f` of the function, it builds a better one. The function we want is a solution of $`F=G\,F`, that is, a fixed point of $`G`. The operator $`\mathsf{fix}` names that solution and computes with it by _unfolding_: $`\mathsf{fix}\,G` behaves like $`G\,(\mathsf{fix}\,G)`.

We follow the countdown function of [Chapter 34](chapter-34/index.html#ch34-s1) because it needs only the [Chapter 17](chapter-17/index.html) primitives:

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\ (\mathsf{pred}\ x),\qquad K=\mathsf{fix}\ G.`

# Syntax and rules for fix
%%%
tag := "ch21-s3"
%%%

The language of this chapter is the call-by-value, left-to-right typed language of the Lambda card [C.2–C.4](lambda-card/index.html#lambda-c4) (Booleans, naturals, functions, Unit, products, sums), extended as follows ([C.4′](lambda-card/index.html#lambda-c4p)).

*Definition 21.1 (Syntax with `fix`).*

$$`t ::= \cdots\mid\mathsf{fix}\ t`

Values are unchanged. $`\mathsf{fix}\ t` is never a value. The form binds no variable, so $`\mathrm{FV}(\mathsf{fix}\,t)=\mathrm{FV}(t)` and $`[x\mapsto s](\mathsf{fix}\,t)=\mathsf{fix}\,([x\mapsto s]t)`.

*Definition 21.2 (Typing and evaluation of `fix`).*

$$`\frac{\Gamma\vdash t_1:T_1\to T_1}{\Gamma\vdash\mathsf{fix}\ t_1:T_1}\;\textsf{T-Fix}`

$$`\frac{t_1\to t_1'}{\mathsf{fix}\ t_1\to\mathsf{fix}\ t_1'}\;\textsf{E-Fix}\qquad\frac{}{\mathsf{fix}\ (\lambda x{:}T_1.t_2)\to[x\mapsto\mathsf{fix}\ (\lambda x{:}T_1.t_2)]t_2}\;\textsf{E-FixBeta}`

E-Fix is a congruence rule and E-FixBeta is a computation rule, in the sense of [C.1](lambda-card/index.html#lambda-c1). T-Fix is the same rule as T-Fix in [Chapter 34](chapter-34/index.html#ch34-s1). The small-step rules are those of TAPL §11.11. [Chapter 34](chapter-34/index.html#ch34-s1) uses the big-step call-by-name rule B-Fix instead (see Table 21.2 below). Under call by value, E-FixBeta substitutes the _unevaluated_ term $`\mathsf{fix}\,(\lambda x{:}T_1.t_2)`. It may do so because it is the only form of $`\mathsf{fix}` with a computation rule, and it unfolds only one layer at a time.

*Definition 21.3 (`letrec`, derived form).*

$$`\mathsf{letrec}\ x{:}T_1=t_1\ \mathsf{in}\ t_2\ \ \stackrel{\mathrm{def}}{=}\ \ \mathsf{let}\ x=\mathsf{fix}\ (\lambda x{:}T_1.t_1)\ \mathsf{in}\ t_2`

Here $`x` is bound in both $`t_1` and $`t_2`. If `let` ([C.5](lambda-card/index.html#lambda-c5)) is not available, take $`(\lambda x{:}T_1.t_2)\,(\mathsf{fix}\,(\lambda x{:}T_1.t_1))`. The derived typing rule is

$$`\frac{\Gamma,x{:}T_1\vdash t_1:T_1\quad\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\mathsf{letrec}\ x{:}T_1=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-LetRec (derived)}`

It follows from T-Abs, T-Fix and T-Let (or T-App).

*Example 21.4 (Typing and running the countdown).* Under $`f{:}\mathsf{Nat}\to\mathsf{Nat},x{:}\mathsf{Nat}` the conditional has type Nat by T-If, T-IsZero, T-Zero and T-App. Two uses of T-Abs give $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`, and T-Fix gives $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`. Write $`H=\lambda x{:}\mathsf{Nat}.\,\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ K\,(\mathsf{pred}\ x)`. Then:

1. $`K\,1\to H\,1` by E-App1 over E-FixBeta. Here $`G` is $`\lambda f.\,(\lambda x.\ldots)`, so the substituted body is $`H`.
2. $`H\,1\to\mathsf{if}\ \mathsf{iszero}\ 1\ \mathsf{then}\ 0\ \mathsf{else}\ K\,(\mathsf{pred}\ 1)` by E-AppAbs.
3. The guard then steps to $`\mathsf{false}`, and E-IfFalse gives $`K\,(\mathsf{pred}\ 1)`.
4. $`K\,(\mathsf{pred}\ 1)\to H\,(\mathsf{pred}\ 1)` by E-App1 over E-FixBeta. Then $`\to H\,0` by E-App2 over E-PredSucc, which is legal because $`H` is a value.
5. Three more steps reach $`0`.

E-FixBeta is used twice. This matches the two uses of B-Fix in the [Chapter 34](chapter-34/index.html#ch34-s2) derivation of $`K\,\overline{1}\Downarrow 0`. Note that in step 4 call by value evaluates $`\mathsf{pred}\,1` _before_ the call, whereas call by name passes it unevaluated. $`\square`

*Example 21.5 (A well-typed divergent term).* Let $`\Omega_T=\mathsf{fix}\,(\lambda x{:}T.x)`. T-Fix gives $`\vdash\Omega_T:T` for _every_ type $`T`. By E-FixBeta, $`\Omega_T\to[x\mapsto\Omega_T]x=\Omega_T`, so its only evaluation sequence is infinite. Because $`T` is arbitrary, $`\Omega_{\mathsf{Bool}}` “proves” Bool. Under the [Curry–Howard correspondence](chapter-20/index.html#ch20-s4) it proves _any_ proposition, including $`\mathsf{Empty}`. The logic becomes inconsistent. We return to this in §21.8. $`\square`

# Safety with fix
%%%
tag := "ch21-s4"
%%%

Progress and preservation ([Chapter 19](chapter-19/index.html) for functions, [Chapter 20](chapter-20/index.html) for products and sums) must be re-stated for the extended language. They do not change in form.

*Theorem 21.6 (Progress and preservation with `fix`).* In the language of Definitions 21.1–21.2:

* (a) _Progress._ If $`\vdash t:T`, then $`t` is a value or $`t\to t'` for some $`t'`.
* (b) _Preservation._ If $`\Gamma\vdash t:T` and $`t\to t'`, then $`\Gamma\vdash t':T`.

Note what the theorem does _not_ say. It does not say that $`t` reaches a value. Example 21.5 is a well-typed term that steps forever, and Theorem 21.6 is consistent with it: every state of $`\Omega_T` can step, and every state has type $`T`.

*Proof strategy.* As in [Chapters 19–20](chapter-20/index.html), progress goes by induction on the typing derivation (generalized over contexts with $`\Gamma=\varnothing` as premise) and preservation goes by induction on the evaluation derivation (with $`\Gamma` and $`T` quantified inside the induction predicate). For the old term forms and evaluation rules the cases are unchanged. This is because both inductions are _on derivations_, and adding rules only adds cases (structural vs rule induction, [Chapter 3](chapter-03/index.html)). We need four new ingredients:

* an inversion clause for $`\mathsf{fix}`;
* a canonical-forms fact that already exists: a closed value of type $`T_1\to T_1` is an abstraction ([Lemma 19.7(a)](chapter-19/index.html#ch19-s2));
* the substitution lemma ([Theorem 18.11](chapter-18/index.html#ch18-s3)), which E-FixBeta uses;
* an extension of the substitution lemma’s own proof by one structural case for $`\mathsf{fix}`, which is routine because $`\mathsf{fix}` binds nothing.

*Lemma 21.7 (Inversion for `fix`).* If $`\Gamma\vdash\mathsf{fix}\,t_1:T`, then $`\Gamma\vdash t_1:T\to T`.

*Proof.* $`\mathsf{fix}\,t_1` is the conclusion form of exactly one typing rule, T-Fix. Its premise is the claim, with $`T_1=T`. $`\square`

*Proof of Theorem 21.6 (new cases).*

*Progress, case T-Fix.* Here $`t=\mathsf{fix}\,t_1` and $`\vdash t_1:T\to T`.

1. By the induction hypothesis, $`t_1` is a value or $`t_1\to t_1'`.
2. If $`t_1\to t_1'`, then E-Fix gives $`\mathsf{fix}\,t_1\to\mathsf{fix}\,t_1'`.
3. If $`t_1` is a value, canonical forms for functions ([Lemma 19.7(a)](chapter-19/index.html#ch19-s2)) gives $`t_1=\lambda x{:}T.t_2`. Then E-FixBeta applies.

*Preservation, cases E-Fix and E-FixBeta.* We induct on the evaluation derivation $`t\to t'`, with $`\Gamma` and $`T` quantified inside the induction predicate.

1. _E-Fix:_ $`t=\mathsf{fix}\,t_1` and $`t'=\mathsf{fix}\,t_1'` with premise $`t_1\to t_1'`. Given $`\Gamma\vdash\mathsf{fix}\,t_1:T`, Lemma 21.7 gives $`\Gamma\vdash t_1:T\to T`. The induction hypothesis gives $`\Gamma\vdash t_1':T\to T`, and T-Fix gives $`\Gamma\vdash t':T`.
2. _E-FixBeta:_ $`t=\mathsf{fix}\,t_1` with $`t_1=\lambda x{:}T_1.t_2`, and $`t'=[x\mapsto\mathsf{fix}\,t_1]t_2`. Given $`\Gamma\vdash\mathsf{fix}\,t_1:T`:
   - (i) Lemma 21.7 gives $`\Gamma\vdash t_1:T\to T`, and inversion for abstractions ([Lemma 19.6(b)](chapter-19/index.html#ch19-s2)) gives $`T\to T=T_1\to T_2` with $`\Gamma,x{:}T_1\vdash t_2:T_2` (renaming $`x\notin\mathrm{dom}(\Gamma)` if needed). So $`T_1=T_2=T`, because types are syntax trees.
   - (ii) The derivation $`\Gamma\vdash\mathsf{fix}\,t_1:T` is the one we started from.
   - (iii) The substitution lemma ([Theorem 18.11](chapter-18/index.html#ch18-s3)), applied to (i) and (ii), gives $`\Gamma\vdash[x\mapsto\mathsf{fix}\,t_1]t_2:T`. $`\square`

*Hard step to watch.* In 2(iii) the substituted term $`\mathsf{fix}\,t_1` is _not_ a value. That step goes through precisely because [Theorem 18.11](chapter-18/index.html#ch18-s3) is stated for an arbitrary term $`s` with $`\Gamma\vdash s:S`, not only for values.

# Recursive types: intuition
%%%
tag := "ch21-s5"
%%%

To type lists of naturals we want a type $`L` with

$$`L\;=\;\mathsf{Unit}+(\mathsf{Nat}\times L).`

Here the left summand is `Nil` and the right summand is `Cons`. As with $`\mathsf{fix}` at the term level, we introduce a binder that names the solution: $`\mathsf{NatList}=\mu X.\,\mathsf{Unit}+(\mathsf{Nat}\times X)`. There are two ways to read the “$`=`”.

* *Iso-recursive.* $`\mu X.T` and its _unfolding_ $`[X\mapsto\mu X.T]T` are _different_ types that are _isomorphic_. Explicit coercions $`\mathsf{fold}` and $`\mathsf{unfold}` witness the isomorphism.
* *Equi-recursive.* The two are _equal_ as types. Types are read as possibly infinite regular trees, and no coercions appear in terms.

# Iso-recursive types, formally
%%%
tag := "ch21-s6"
%%%

*Definition 21.8 (Syntax of recursive types).*

$$`T ::= \cdots\mid X\mid\mu X.T\qquad t ::= \cdots\mid\mathsf{fold}\,[T]\ t\mid\mathsf{unfold}\,[T]\ t\qquad v ::= \cdots\mid\mathsf{fold}\,[T]\ v`

$`\mu X.T` binds the type variable $`X` in $`T`. Type-level free variables, alpha-equivalence and substitution $`[X\mapsto S]T` follow [C.1](lambda-card/index.html#lambda-c1), with type variables $`X,Y,Z` as in [C.7](lambda-card/index.html#lambda-c7). Only _closed_ types occur in typing contexts and annotations. The annotations $`[T]` make types unique, in the same way that $`\mathsf{as}\,T` does on injections ([C.4](lambda-card/index.html#lambda-c4)). Neither $`\mathsf{fold}` nor $`\mathsf{unfold}` binds a term variable.

*Definition 21.9 (Iso-recursive typing and evaluation).* Let $`U=\mu X.T_1`.

$$`\frac{\Gamma\vdash t_1:[X\mapsto U]T_1}{\Gamma\vdash\mathsf{fold}\,[U]\ t_1:U}\;\textsf{T-Fold}\qquad\frac{\Gamma\vdash t_1:U}{\Gamma\vdash\mathsf{unfold}\,[U]\ t_1:[X\mapsto U]T_1}\;\textsf{T-Unfold}`

$$`\frac{}{\mathsf{unfold}\,[S]\,(\mathsf{fold}\,[T]\ v_1)\to v_1}\;\textsf{E-UnfldFld}\qquad\frac{t_1\to t_1'}{\mathsf{fold}\,[T]\,t_1\to\mathsf{fold}\,[T]\,t_1'}\;\textsf{E-Fld}\qquad\frac{t_1\to t_1'}{\mathsf{unfold}\,[T]\,t_1\to\mathsf{unfold}\,[T]\,t_1'}\;\textsf{E-Unfld}`

The rule names follow TAPL §20.2. Evaluation ignores annotations.

*Example 21.10 (Lists).* Let $`\mathsf{NL}=\mu X.\,\mathsf{Unit}+(\mathsf{Nat}\times X)` and $`\mathsf{NLBody}=\mathsf{Unit}+(\mathsf{Nat}\times\mathsf{NL})` be its unfolding. Define

$$`\mathsf{nil}=\mathsf{fold}\,[\mathsf{NL}]\,(\mathsf{inl}\ \mathsf{unit}\ \mathsf{as}\ \mathsf{NLBody}),\qquad \mathsf{cons}=\lambda n{:}\mathsf{Nat}.\lambda l{:}\mathsf{NL}.\,\mathsf{fold}\,[\mathsf{NL}]\,(\mathsf{inr}\ \{n,l\}\ \mathsf{as}\ \mathsf{NLBody}).`

T-Inl and T-Fold give $`\vdash\mathsf{nil}:\mathsf{NL}`. T-Pair, T-Inr, T-Fold and T-Abs twice give $`\vdash\mathsf{cons}:\mathsf{Nat}\to\mathsf{NL}\to\mathsf{NL}`. Pattern matching is $`\mathsf{case}` after $`\mathsf{unfold}`:

$$`\mathsf{sum}=\mathsf{fix}\,\big(\lambda s{:}\mathsf{NL}\to\mathsf{Nat}.\,\lambda l{:}\mathsf{NL}.\ \mathsf{case}\ \mathsf{unfold}\,[\mathsf{NL}]\,l\ \mathsf{of}\ \mathsf{inl}\ u\Rightarrow 0\mid\mathsf{inr}\ p\Rightarrow\mathsf{plus}\ p.1\ (s\ p.2)\big)`

Here $`\mathsf{plus}` is itself defined by $`\mathsf{fix}` (Exercise 21.2). $`\mathsf{sum}` uses both kinds of recursion: $`\mu` for the data and $`\mathsf{fix}` for the traversal. $`\square`

*Example 21.11 (Binary trees).* $`\mathsf{NT}=\mu X.\,\mathsf{Unit}+(X\times\mathsf{Nat}\times X)`, where $`\times` associates to the right by convention. A leaf is $`\mathsf{fold}\,[\mathsf{NT}]\,(\mathsf{inl}\ \mathsf{unit}\ \mathsf{as}\ \ldots)`. $`\square`

*Lemma 21.12 (Inversion and canonical forms for $`\mu`).*

* (a) If $`\Gamma\vdash\mathsf{fold}\,[U]\,t_1:T`, then $`U=T=\mu X.T_1` and $`\Gamma\vdash t_1:[X\mapsto U]T_1`.
* (b) If $`\Gamma\vdash\mathsf{unfold}\,[U]\,t_1:T`, then $`U=\mu X.T_1`, $`T=[X\mapsto U]T_1` and $`\Gamma\vdash t_1:U`.
* (c) If $`v` is a value and $`\vdash v:\mu X.T_1`, then $`v=\mathsf{fold}\,[\mu X.T_1]\,v_1` for some value $`v_1`.

*Proof sketch.* (a) and (b): each form is the conclusion of exactly one rule. (c): go through the value forms. Of the typing rules that conclude a $`\mu`-type, only T-Fold has a value as its subject. T-Var does not apply in the empty context. Every other value form (abstraction, pair, injection, constants) concludes an arrow, product, sum or base type, and these differ syntactically from $`\mu X.T_1`. $`\square`

*Theorem 21.13 (Safety with iso-recursive types).* Progress and preservation (Theorem 21.6) continue to hold after adding Definitions 21.8–21.9.

*Proof (new cases).* As in Theorem 21.6, progress inducts on the typing derivation and preservation inducts on the evaluation derivation.

1. _Progress, T-Fold._ By the induction hypothesis, $`t_1` steps, so E-Fld applies, or $`t_1` is a value, so $`\mathsf{fold}\,[U]\,t_1` is a value.
2. _Progress, T-Unfold._ If $`t_1` steps, use E-Unfld. Otherwise $`t_1` is a value of type $`\mu X.T_1`. Lemma 21.12(c) gives $`t_1=\mathsf{fold}\,[U]\,v_1`, so E-UnfldFld applies.
3. _Preservation, E-Fld and E-Unfld._ Invert the typing derivation with Lemma 21.12(a) or 21.12(b), apply the induction hypothesis to $`t_1\to t_1'`, and reapply T-Fold or T-Unfold.
4. _Preservation, E-UnfldFld._ We have $`\Gamma\vdash\mathsf{unfold}\,[U]\,(\mathsf{fold}\,[U']\,v_1):T`. Lemma 21.12(b) gives $`T=[X\mapsto U]T_1` and $`\Gamma\vdash\mathsf{fold}\,[U']\,v_1:U`. Lemma 21.12(a) then gives $`U'=U` and $`\Gamma\vdash v_1:[X\mapsto U]T_1=T`. $`\square`

No new substitution lemma is needed. E-UnfldFld substitutes nothing, and _type_ substitution appears only inside rule premises, where both sides use the same unfolding. Together, Theorems 21.6 and 21.13 form *Row 4 · General recursion and iso-recursive types · Chapter 21* of the safety table ([C.8](lambda-card/index.html#lambda-c8)).

*Equi-recursive types (design summary, no proofs in this chapter).* Drop $`\mathsf{fold}` and $`\mathsf{unfold}` and add a type-equivalence rule

$$`\frac{\Gamma\vdash t:S\quad S\equiv T}{\Gamma\vdash t:T}\;\textsf{T-Eq}`

Here $`\equiv` relates $`\mu X.T` to $`[X\mapsto\mu X.T]T` and is closed under the type constructors. For this variant we restrict recursive types to be _contractive_: every recursive cycle in $`\mu X.T` must pass through at least one type constructor ($`\to`, $`\times`, $`+`, etc.), ruling out degenerate types such as $`\mu X.X` whose repeated unfolding never exposes a constructor and therefore fails to determine a constructor-labelled regular tree (and would otherwise let a naive memoized check equate $`\mu X.X` with arbitrary types). On contractive types, we decide $`\equiv` by taking the greatest fixed point: two types are equal when their infinite unfoldings, read as regular trees, coincide (TAPL Ch. 21; coinduction as contrasted with initial algebras in [Chapter 32](chapter-32/index.html)). The rule T-Eq is _not syntax-directed_, so the inversion lemmas of [Chapters 19–20](chapter-20/index.html) (“exactly one rule concludes this form”) fail. That is the price of equi-recursion.

*Table 21.1 (Iso-recursive vs equi-recursive).*

:::table +header
*
  * Aspect
  * Iso-recursive
  * Equi-recursive
*
  * Relation of $`\mu X.T` and its unfolding
  * isomorphic, distinct types
  * equal types
*
  * Term syntax
  * explicit $`\mathsf{fold}`/$`\mathsf{unfold}`
  * no coercions
*
  * Typing rules
  * syntax-directed; inversion as in Ch. 19–20
  * T-Eq breaks syntax-direction
*
  * Type equality
  * syntactic (up to alpha)
  * coinductive equivalence of regular trees (for contractive types)
*
  * Checking cost
  * trivial
  * needs a coinductive algorithm (memoized assumptions)
*
  * Safety proof
  * adds 4 routine cases (Theorem 21.13)
  * needs inversion modulo $`\equiv`
*
  * Real languages
  * ML/Haskell/Rust/Lean datatypes: constructors = fold, match = unfold
  * Typed objects, some structural systems (e.g. OCaml `-rectypes`)
:::

# Algebraic data types as μ + sums + products
%%%
tag := "ch21-s7"
%%%

An ML-style declaration

```
type T = C1 of S1 | C2 of S2 | ... | Cn of Sn     (Si may mention T)
```

desugars to

$$`T=\mu X.\ S_1'+(S_2'+\cdots+S_n'),\qquad S_i'=S_i[T\mapsto X],`

where a constructor without arguments uses $`\mathsf{Unit}`. Each constructor $`C_i` is “inject into summand $`i`, then $`\mathsf{fold}`”. A `match` is “$`\mathsf{unfold}`, then nested $`\mathsf{case}`”. This explains the shape of real data types:

* *Sum* = choice of constructor (the tag of [C.4](lambda-card/index.html#lambda-c4)).
* *Product* = the fields carried by a constructor.
* *$`\mu`* = the self-reference that allows unbounded size.
* The _algebraic_ in ADT refers to the polynomial shape $`1+N\times X`. This is the functor whose initial algebra [Chapter 32](chapter-32/index.html) studies for expressions (and whose structural-recursion theme was previewed in [Chapter 13](chapter-13/index.html) and [Appendix A](appendix-a1/index.html)).

*Table 21.2 (Structural recursion vs general recursion).*

:::table +header
*
  * Aspect
  * Structural recursion (fold over an ADT; [Ch. 1](chapter-01/index.html), [Ch. 32](chapter-32/index.html))
  * General recursion ($`\mathsf{fix}`)
*
  * Recursive call on
  * immediate sub-structure only
  * any argument
*
  * Termination
  * guaranteed for finite data
  * not guaranteed (Example 21.5)
*
  * Definition principle
  * unique fold / initial algebra
  * fixed point; uniqueness fails in general
*
  * Reasoning principle
  * structural induction
  * induction on evaluation derivations / fixed-point induction ([Ch. 33](chapter-33/index.html))
*
  * Logical reading (Curry–Howard)
  * consistent (proof by induction)
  * inconsistent ($`\Omega_T` inhabits every $`T`)
*
  * Where enforced
  * Lean, Coq, Agda termination checkers
  * ML, Haskell, PCF
*
  * Semantics
  * set-theoretic functions
  * partial functions; least fixed points in domains ([Ch. 34](chapter-34/index.html))
:::

Note also the contrast with the semantics of [Chapter 34](chapter-34/index.html#ch34-s1). There, $`\mathsf{fix}` is evaluated by name with B-Fix ($`t_1\,(\mathsf{fix}\,t_1)\Downarrow v\ \Rightarrow\ \mathsf{fix}\,t_1\Downarrow v`). Here it is evaluated by value with E-FixBeta. The two rules agree on the countdown but differ on strictness of arguments (Exercise 21.6).

# Scope, counterexamples, and why termination disappears
%%%
tag := "ch21-s8"
%%%

1. *`fix` alone breaks termination.* $`\Omega_T` (Example 21.5) is closed, well typed and divergent.
2. *$`\mu` alone also breaks termination.* No $`\mathsf{fix}` is needed. Let $`D=\mu X.\,X\to T` and
   $$`\omega=\lambda x{:}D.\,(\mathsf{unfold}\,[D]\,x)\ x\ :\ D\to T,\qquad \Omega'=\omega\,(\mathsf{fold}\,[D]\,\omega)\ :\ T.`
   One E-AppAbs step and one E-UnfldFld step return to $`\Omega'` (Exercise 21.4). The type $`D` is _negative_: $`X` occurs to the left of an arrow. Restricting to _strictly positive_ occurrences, as Lean’s inductive types do, rules out this term.
3. *Even $`\mathsf{fix}` can be encoded.* At any function type $`T_1\to T_2`, the typed call-by-value Z combinator, built from $`D=\mu X.\,X\to(T_1\to T_2)`, is a closed term of type $`((T_1\to T_2)\to(T_1\to T_2))\to(T_1\to T_2)` that unfolds one step on demand without diverging before its argument arrives (Exercise 21.7). Under call by name the un-expanded Y combinator suffices at any type $`T`.
4. *What survives.* Type safety survives: Theorems 21.6 and 21.13 hold. Determinacy of a step survives too, since each new form has disjoint rules. What fails is _normalization_. [Chapter 30](chapter-30/index.html) proves that pure STLC without $`\mathsf{fix}` and $`\mu` is strongly normalizing, and its logical-relation proof fails precisely at T-Fix and at negative $`\mu`.
5. *Bridge to Chapter 34.* If programs can diverge, a semantics must assign them a meaning. [Chapter 34](chapter-34/index.html) interprets $`\mathsf{fix}\,t` as the least fixed point $`\bigsqcup_n f^n(\bot)` in a domain, and $`\Omega_{\mathsf{Nat}}` as $`\bot`. [Chapters 35–36](chapter-35/index.html) prove that this meaning agrees with evaluation.

## Pattern Exhaustiveness and Redundancy
%%%
tag := "ch21-s8-patterns"
%%%

Suppose we want the first element of a list, with zero as the default. For the lists of Example 21.10, the two rows of `match l with Nil ⇒ 0 | Cons(n, xs) ⇒ n` form a small decision tree. Unfold the list once and inspect the sum tag. On the right, the head is the first field of the pair.

$$`\mathsf{case}\ \mathsf{unfold}\,[\mathsf{NL}]\,l\ \mathsf{of}\ \mathsf{inl}\ u\Rightarrow 0\mid\mathsf{inr}\ p\Rightarrow p.1`

Erase the `Cons` row. Which input has no branch? The `Nil` row covers only the left injection. To build a witness for the missing right injection, choose `0` for the natural number and `Nil` for the tail. This gives `Cons(0, Nil)`. An exhaustiveness check can reject the incomplete match before it gets stuck or raises a match failure at run time.

Now put `_ ⇒ 0` first. The wildcard `_` accepts both tags. With the first matching row winning, neither later row can ever run. Exhaustiveness asks whether any input is left over after the last row. Redundancy asks whether a particular row accepts any input still left when we reach it.

# Exercises
%%%
tag := "ch21-exercises"
number := false
%%%

* *Exercise 21.1 (★).* Give the full typing derivation of $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`. _Hint:_ T-Fix at the root; the conditional needs T-App with $`f`.
* *Exercise 21.2 (★).* Define $`\mathsf{plus}:\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}` with $`\mathsf{fix}` and evaluate $`\mathsf{plus}\ 1\ 1`. _Hint:_ recurse on the first argument and use $`\mathsf{pred}`.
* *Exercise 21.3 (★★).* Prove that T-LetRec is derivable. _Hint:_ expand Definition 21.3 and use weakening ([Chapter 18](chapter-18/index.html)) for $`t_2`.
* *Exercise 21.4 (★★).* Type $`\omega` and $`\Omega'` of §21.8 and show $`\Omega'\to^2\Omega'`. _Hint:_ the unfolding of $`D` is $`D\to T`.
* *Exercise 21.5 (★★).* State and prove the substitution case for $`\mathsf{fold}`/$`\mathsf{unfold}` needed by Theorem 21.13. _Hint:_ the annotations are closed types and contain no term variables.
* *Exercise 21.6 (★★).* Find a term that converges under the call-by-name B-Fix/B-App rules of [Chapter 34](chapter-34/index.html#ch34-s1) but diverges under the call-by-value rules of this chapter. _Hint:_ $`(\lambda y{:}\mathsf{Nat}.0)\,\Omega_{\mathsf{Nat}}`.
* *Exercise 21.7 (★★★).* Using $`D=\mu X.\,X\to(T_1\to T_2)`, define a closed call-by-value fixed-point combinator $`Z_{T_1,T_2}:((T_1\to T_2)\to(T_1\to T_2))\to(T_1\to T_2)` such that for every generator value $`g` and argument value $`v:T_1`, $`(Z_{T_1,T_2}\,g)\,v` reduces in our call-by-value semantics to $`(g\,(\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,w)\,w\,y))\,v` where $`w` is the folded self-applicator of type $`D`. Also explain why, for $`D'=\mu X.\,X\to T`, the simpler call-by-name combinator $`Y_T=\lambda g{:}T\to T.\,(\lambda x{:}D'.\,g\,((\mathsf{unfold}\,[D']\,x)\,x))\,(\mathsf{fold}\,[D']\,(\lambda x{:}D'.\,g\,((\mathsf{unfold}\,[D']\,x)\,x)))` diverges immediately under call by value. _Hint:_ η-expand the inner self-application to $`\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,x)\,x\,y`.
* *Exercise 21.8 (★★★).* Show that the T-Eq system of §21.6 fails syntax-directed inversion. Exhibit a value of type $`\mu X.\mathsf{Nat}\to X` that is an abstraction. _Hint:_ this is exactly what Lemma 21.12(c) forbids in the iso-recursive system.

::::proofExercise
*Exercise 21.9 (Check the two key preservation steps).* Write out the preservation proof for both computation rules introduced in this chapter: (a) E-FixBeta in Theorem 21.6 and (b) E-UnfldFld in Theorem 21.13. Identify which step needs the general substitution lemma ([Theorem 18.11](chapter-18/index.html#ch18-s3)) and why the other does not.

:::disclosure
Proof sketch

1. *For E-FixBeta:* From $`\Gamma\vdash\mathsf{fix}\,(\lambda x{:}T_1.t_2):T`, Lemma 21.7 gives $`\Gamma\vdash\lambda x{:}T_1.t_2:T\to T`. Inversion for abstractions ([Lemma 19.6(b)](chapter-19/index.html#ch19-s2)) gives $`T_1=T` and $`\Gamma,x{:}T\vdash t_2:T`. Because [Theorem 18.11](chapter-18/index.html#ch18-s3) applies to any well-typed term $`s` (not only values), substituting the original derivation $`\Gamma\vdash\mathsf{fix}\,(\lambda x{:}T.t_2):T` for $`x` yields $`\Gamma\vdash[x\mapsto\mathsf{fix}\,(\lambda x{:}T.t_2)]t_2:T`.
2. *For E-UnfldFld:* From $`\Gamma\vdash\mathsf{unfold}\,[U]\,(\mathsf{fold}\,[U']\,v_1):T`, Lemma 21.12(b) gives $`U=\mu X.T_1`, $`T=[X\mapsto U]T_1`, and $`\Gamma\vdash\mathsf{fold}\,[U']\,v_1:U`. Lemma 21.12(a) then gives $`U'=U` and $`\Gamma\vdash v_1:[X\mapsto U]T_1=T`. No term substitution happens, so no substitution lemma is invoked.
:::
::::

# Reading for the Seminar
%%%
tag := "ch21-seminar"
number := false
%%%

* *Definitions · 10 minutes.* State Definition 21.2 (T-Fix, E-Fix, E-FixBeta) and Definitions 21.8–21.9 (iso-recursive `fold`/`unfold`). Trace Example 21.4.
* *Joint proof · 30 minutes.* Prove the E-FixBeta preservation case of Theorem 21.6 and review the cases of Theorem 21.13 for `fold` and `unfold`.
* *Proof review · 20 minutes.* Use Exercise 21.4 and §21.8 to compare non-termination via `fix` and via negative $`\mu`. Why do proof assistants such as Lean enforce strict positivity on inductive types while functional languages such as OCaml and Haskell allow arbitrary negative recursive types?

# Solutions and Further Reading
%%%
tag := "ch21-solutions"
number := false
%%%

* *Exercise 21.1:* Let $`\Gamma=f{:}\mathsf{Nat}\to\mathsf{Nat},\,x{:}\mathsf{Nat}`. T-Var gives $`\Gamma\vdash x:\mathsf{Nat}`, so T-IsZero gives $`\Gamma\vdash\mathsf{iszero}\ x:\mathsf{Bool}` and T-Pred gives $`\Gamma\vdash\mathsf{pred}\ x:\mathsf{Nat}`. T-Var gives $`\Gamma\vdash f:\mathsf{Nat}\to\mathsf{Nat}`, so T-App gives $`\Gamma\vdash f\,(\mathsf{pred}\ x):\mathsf{Nat}`. Together with T-Zero ($`\Gamma\vdash 0:\mathsf{Nat}`), T-If yields $`\Gamma\vdash\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\,(\mathsf{pred}\ x):\mathsf{Nat}`. Applying T-Abs for $`x` gives $`f{:}\mathsf{Nat}\to\mathsf{Nat}\vdash\lambda x{:}\mathsf{Nat}.\ldots:\mathsf{Nat}\to\mathsf{Nat}`, a second T-Abs for $`f` gives $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`, and T-Fix at the root gives $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`.
* *Exercise 21.2:* $`\mathsf{plus}=\mathsf{fix}\,(\lambda p{:}\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}.\,\lambda m{:}\mathsf{Nat}.\,\lambda n{:}\mathsf{Nat}.\,\mathsf{if}\ \mathsf{iszero}\ m\ \mathsf{then}\ n\ \mathsf{else}\ \mathsf{succ}\ (p\,(\mathsf{pred}\ m)\,n))`.
* *Exercise 21.3:* Assume $`\Gamma,x{:}T_1\vdash t_1:T_1` and $`\Gamma,x{:}T_1\vdash t_2:T_2` (renaming $`x\notin\mathrm{dom}(\Gamma)` if needed; if $`t_2` is typed under $`\Gamma` alone, weakening from [Chapter 18](chapter-18/index.html) adds $`x{:}T_1`). By T-Abs on the first premise, $`\Gamma\vdash\lambda x{:}T_1.t_1:T_1\to T_1`, and by T-Fix, $`\Gamma\vdash\mathsf{fix}\,(\lambda x{:}T_1.t_1):T_1`. Applying T-Let to this and $`\Gamma,x{:}T_1\vdash t_2:T_2` yields $`\Gamma\vdash\mathsf{let}\ x=\mathsf{fix}\,(\lambda x{:}T_1.t_1)\ \mathsf{in}\ t_2:T_2`; without `let`, T-Abs gives $`\Gamma\vdash\lambda x{:}T_1.t_2:T_1\to T_2` and T-App gives $`\Gamma\vdash(\lambda x{:}T_1.t_2)\,(\mathsf{fix}\,(\lambda x{:}T_1.t_1)):T_2`.
* *Exercise 21.4:* Under $`x{:}D`, T-Unfold gives $`\mathsf{unfold}\,[D]\,x:D\to T`, so T-App gives $`(\mathsf{unfold}\,[D]\,x)\,x:T` and T-Abs gives $`\vdash\omega:D\to T`. Since $`[X\mapsto D](X\to T)=D\to T`, T-Fold gives $`\vdash\mathsf{fold}\,[D]\,\omega:D`, and T-App gives $`\vdash\Omega':T`. One E-AppAbs step reaches $`(\mathsf{unfold}\,[D]\,(\mathsf{fold}\,[D]\,\omega))\,(\mathsf{fold}\,[D]\,\omega)`, and E-App1 over E-UnfldFld returns to $`\omega\,(\mathsf{fold}\,[D]\,\omega)=\Omega'`.
* *Exercise 21.5:* In the substitution lemma ([Theorem 18.11](chapter-18/index.html#ch18-s3))—if $`\Gamma,x{:}S\vdash u:T` and $`\Gamma\vdash s:S` with $`x\notin\mathrm{dom}(\Gamma)`, then $`\Gamma\vdash[x\mapsto s]u:T`—neither form binds a term variable and $`U=\mu X.T_1` is a closed type, so $`[x\mapsto s](\mathsf{fold}\,[U]\,t_1)=\mathsf{fold}\,[U]\,([x\mapsto s]t_1)` and $`[x\mapsto s](\mathsf{unfold}\,[U]\,t_1)=\mathsf{unfold}\,[U]\,([x\mapsto s]t_1)`. For T-Fold, the premise is $`\Gamma,x{:}S\vdash t_1:[X\mapsto U]T_1` with $`T=U`; the induction hypothesis gives $`\Gamma\vdash[x\mapsto s]t_1:[X\mapsto U]T_1`, and T-Fold yields $`\Gamma\vdash\mathsf{fold}\,[U]\,([x\mapsto s]t_1):U`. For T-Unfold, the premise is $`\Gamma,x{:}S\vdash t_1:U` with $`T=[X\mapsto U]T_1`; the induction hypothesis gives $`\Gamma\vdash[x\mapsto s]t_1:U`, and T-Unfold yields $`\Gamma\vdash\mathsf{unfold}\,[U]\,([x\mapsto s]t_1):[X\mapsto U]T_1`.
* *Exercise 21.6:* Under call by name, B-App substitutes $`\Omega_{\mathsf{Nat}}` into $`0` without evaluating it, so $`(\lambda y{:}\mathsf{Nat}.0)\,\Omega_{\mathsf{Nat}}\Downarrow 0`. Under call by value, E-App2 must reduce $`\Omega_{\mathsf{Nat}}` first, looping forever via E-FixBeta.
* *Exercise 21.7:* Set $`F=T_1\to T_2`, $`D=\mu X.\,X\to F`, and $`h=\lambda x{:}D.\,g\,(\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,x)\,x\,y):D\to F`; then $`Z_{T_1,T_2}=\lambda g{:}F\to F.\,h\,(\mathsf{fold}\,[D]\,h)` is well typed. Under call by value, applying $`Z_{T_1,T_2}` to a generator value $`g` steps to $`g\,(\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,(\mathsf{fold}\,[D]\,h))\,(\mathsf{fold}\,[D]\,h)\,y)`, whose argument is a lambda value and therefore does not unfold again until called with a value $`v:T_1`. Without the η-expansion around $`(\mathsf{unfold}\,[D]\,x)\,x`, E-App2 would immediately force $`(\mathsf{unfold}\,[D]\,(\mathsf{fold}\,[D]\,h))\,(\mathsf{fold}\,[D]\,h)` before calling $`g`, looping forever.
* *Exercise 21.8:* Let $`U=\mu X.\,\mathsf{Nat}\to X`, so its unfolding satisfies $`\mathsf{Nat}\to U\equiv U`. Take the abstraction value $`v=\lambda n{:}\mathsf{Nat}.\,\Omega_U` (with $`\Omega_U=\mathsf{fix}\,(\lambda y{:}U.y):U` from Example 21.5). T-Abs gives $`\vdash v:\mathsf{Nat}\to U`, and T-Eq then yields $`\vdash v:U`—an abstraction inhabiting a $`\mu`-type, which Lemma 21.12(c) rules out in the iso-recursive system. Because T-Eq can end a derivation of _any_ term form (even $`\vdash v:\mathsf{Nat}\to U` can be derived by T-Abs alone or by T-Abs followed by two T-Eq steps via $`U`), the last rule is no longer fixed by the term’s outermost constructor, so syntax-directed inversion fails and must be replaced by inversion modulo $`\equiv`.
* *Further reading:* Pierce, _Types and Programming Languages_, §11.11 (`fix` and `letrec`), Chapter 20 (iso-recursive and equi-recursive types), and Chapter 21 (metatheory of equi-recursive types via coinduction); Harper, _Practical Foundations for Programming Languages_, Parts IV and VI (general recursion and recursive types).

# Sources and Formalization
%%%
tag := "ch21-notes"
number := false
%%%

The `fix`, `letrec`, and recursive-type rules follow Pierce, _Types and Programming Languages_, §11.11 and Chapters 20–21, and Harper, _Practical Foundations for Programming Languages_. T-Fix and the countdown $`K` connect directly to [Chapter 34](chapter-34/index.html#ch34-s1). All four named results in this chapter are proved on paper only; none are formalized in Lean yet.

* *Theorem 21.6 (Progress and preservation with `fix`):* Paper proof only.
* *Lemma 21.7 (Inversion for `fix`):* Paper proof only.
* *Lemma 21.12 (Inversion and canonical forms for $`\mu`):* Paper proof only.
* *Theorem 21.13 (Safety with iso-recursive types):* Paper proof only.
