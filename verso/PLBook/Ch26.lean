import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "System F and Existential Types" =>
%%%
tag := "ch26"
file := "chapter-26"
%%%

:::chapterGuide
*In this chapter.* Add explicit type abstraction ($`\forall X.T`), where the caller chooses a type, and existential packages ($`\{\exists X,T\}`), where the implementer chooses and hides one; derive typings with explicit well-formedness premises; and prove that the escape condition keeps abstract types inside their scope.

*Limit of Chapters 23–25.* `let`-polymorphism only generalizes `let`-bound names during inference, while ordinary abstractions still fix one parameter type and cannot hide a representation type behind an abstract interface.

*Next.* [Chapter 27](chapter-27/index.html) adds non-local control (exceptions and CPS), [Chapter 28](chapter-28/index.html) restricts structural rules for linear and ownership types, [Chapter 29](chapter-29/index.html) closes Part 2, and [Chapter 31](chapter-31/index.html) proves by logical relations that no client can distinguish two packages of the same existential type.
:::

The base is C.2–C.4, the let of C.5, and the store language of C.6. Here we add explicit type abstraction and application and existential packages (C.7, Row 8). Top, records, and subsumption are outside this extension. All four results below are on paper, with zero results verified in Lean 4. Preservation uses an empty context because store types are closed; the full extended safety result is stated with key cases explained.

*Lean 4* · Paper proof only (4 lemmas and theorems: Theorem 26.9, Lemma 26.10, Lemma 26.11, Theorem 26.12; the representation-independence results that build on this chapter are checked in [Chapter 31](chapter-31/index.html); see [Sources and Formalization](chapter-26/index.html#ch26-notes)).

# Motivation: one parameter type is not enough
%%%
tag := "ch26-s0"
number := false
%%%

The terms $`\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda x{:}\mathsf{Nat}.f\ (f\ x)` and $`\lambda f{:}\mathsf{Bool}\to\mathsf{Bool}.\lambda x{:}\mathsf{Bool}.f\ (f\ x)` both apply a function twice. They differ only in their annotations. The typed language of [Chapter 25](chapter-25/index.html) still needs both, because an abstraction has exactly one parameter type. Let-polymorphism ([Chapter 23](chapter-23/index.html)) avoids the duplication only for let-bound names, and only when types are inferred.

This chapter adds two constructs that answer one question in opposite ways: _who chooses the type?_

1. With a *type abstraction* $`\lambda X.t`, the _caller_ chooses. The single term $`\mathit{twice}` takes a type as its first argument, and its caller writes $`\mathit{twice}\ [\mathsf{Nat}]` or $`\mathit{twice}\ [\mathsf{Bool}]`.
2. With a *package* of existential type, the _implementer_ chooses and hides the choice. A counter represented by a number is given to clients that know only that _some_ type has a start value, an increment and a read operation. A client can obtain a number through the read operation. It may not return the raw start value, because that would expose the locally bound representation type in the result type.

A systems engineer meets both every day. A generic container is instantiated by its caller. A C header that declares `struct counter;` and exports functions on `struct counter *` hides the representation from its clients. The rules below make both precise. They include explicit side conditions saying which types must be _well formed_ in which context, because those side conditions carry the argument of §26.3.

# Type abstraction and type application
%%%
tag := "ch26-s1"
%%%

## A computation first
%%%
tag := "ch26-s1-comp"
%%%

Take the identity $`\mathit{id}=\lambda X.\lambda x{:}X.x`. Read $`\lambda X` as "for whatever type $`X` you give me". Supplying Nat replaces the free occurrences of $`X` in the annotations:

$$`\mathit{id}\ [\mathsf{Nat}]\ 0\ \to\ (\lambda x{:}\mathsf{Nat}.x)\ 0\ \to\ 0.`

The first step replaces a type variable in an annotation. The second replaces a term variable in a body. These are two different binders: in $`\mathit{twice}=\lambda X.\lambda f{:}X\to X.\lambda x{:}X.f\ (f\ x)` the binder $`\lambda X` binds the three occurrences of $`X` in the annotations, while $`\lambda f` and $`\lambda x` bind the occurrences of $`f` and $`x` in the body $`f\ (f\ x)`.

## Formal definitions
%%%
tag := "ch26-s1-defs"
%%%

*Definition 26.1 (Syntax of System F with existentials).* Extending the syntax-directed typed language of C.2–C.4, C.5 (`let`), and C.6 (excluding the `Top` type, records, and subsumption rule T-Sub of [Chapter 24](chapter-24/index.html) and [C.5′](lambda-card/index.html#lambda-c5p)), [C.7](lambda-card/index.html#lambda-c7) adds type variables $`X,Y,Z` and the forms

$$`T ::= \cdots \mid X \mid \forall X.T \mid \{\exists X,T\}\qquad t ::= \cdots \mid \lambda X.t \mid t\ [T] \mid \{{*}T,t\}\ \mathsf{as}\ T \mid \mathsf{let}\ \{X,x\}=t\ \mathsf{in}\ t`

$$`v ::= \cdots \mid \lambda X.t \mid \{{*}T,v\}\ \mathsf{as}\ T\qquad \Gamma ::= \cdots \mid \Gamma,X`

The binders $`\forall X`, $`\exists X` and $`\lambda X` bind $`X` in their bodies; $`\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2` binds $`X` and $`x` in $`t_2`. Types and terms are identified up to renaming of bound variables ($`\alpha`-equivalence, [Chapter 14](chapter-14/index.html)). The extension $`\Gamma,X` requires $`X\notin\mathrm{dom}(\Gamma)`.

*Definition 26.2 (Type well-formedness).* We write $`\Gamma\vdash T\ \mathsf{wf}` when every free type variable of $`T` is bound in $`\Gamma`. A context is well formed when each binding $`x{:}T` has $`T` well formed in the part of the context to its left. Every type written in a term must be well formed in the context of the rule that inspects it.

For example, $`X\vdash\lambda x{:}X.x:X\to X` by T-Var and T-Abs, but $`\lambda x{:}X.x` has no type in the empty context, because $`\nvdash X\ \mathsf{wf}` there.

*Definition 26.3 (Type substitution).* $`[X\mapsto S]T` replaces only the _free_ occurrences of $`X` in $`T` by $`S`, renaming bound variables of $`T` as needed so that no free variable of $`S` is captured. The same operation $`[X\mapsto S]t` on terms acts on every type annotation in $`t` and leaves term variables alone.

So $`[X\mapsto Y](\forall Y.X\to Y)` is $`\forall Z.Y\to Z`, not $`\forall Y.Y\to Y`.

*Definition 26.4 (Rules for universal types).*

$$`\frac{\Gamma,X\vdash t_2:T_2}{\Gamma\vdash\lambda X.t_2:\forall X.T_2}\;\textsf{T-TAbs}\qquad\frac{\Gamma\vdash t_1:\forall X.T_{12}\quad \Gamma\vdash T_2\ \mathsf{wf}}{\Gamma\vdash t_1\ [T_2]:[X\mapsto T_2]T_{12}}\;\textsf{T-TApp}`

$$`\frac{t_1\to t_1'}{t_1\ [T_2]\to t_1'\ [T_2]}\;\textsf{E-TApp}\qquad\frac{}{(\lambda X.t_{12})\ [T_2]\to[X\mapsto T_2]t_{12}}\;\textsf{E-TappTabs}`

T-TAbs types the body under the extra binding $`X` (renamed so that $`X\notin\mathrm{dom}(\Gamma)`). T-TApp checks the type argument $`T_2` _in the current context_ $`\Gamma`, then substitutes it into the body of the universal type. E-TappTabs substitutes it into the body of the abstraction. No rule steps inside a type abstraction, so $`\lambda X.t` is a value whatever $`t` is.

## The first result
%%%
tag := "ch26-s1-example"
%%%

*Example 26.5 (Typing and instantiating twice).*

* (a) $`\vdash\mathit{twice}:\forall X.(X\to X)\to X\to X`.
* (b) $`\vdash\mathit{twice}\ [\mathsf{Nat}]:(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}`.
* (c) $`\mathit{twice}\ [\mathsf{Nat}]\to\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda x{:}\mathsf{Nat}.f\ (f\ x)`, and the result has the type in (b).

*Proof strategy.* Each claim is a finite derivation built from the outermost form of the term inward. The only subtlety is order: T-TAbs is applied last, after $`f` and $`x` are discharged, because their bindings mention $`X` and must lie to its right.

*Proof.* The arrow associates to the right. Write $`\Gamma_{\mathrm{tw}}=X,\ f{:}X\to X,\ x{:}X`. This context is well formed: $`X\vdash X\to X\ \mathsf{wf}` and $`X,f{:}X\to X\vdash X\ \mathsf{wf}`.

1. $`\Gamma_{\mathrm{tw}}\vdash x:X` by T-Var.
2. $`\Gamma_{\mathrm{tw}}\vdash f:X\to X` by T-Var.
3. $`\Gamma_{\mathrm{tw}}\vdash f\ x:X` by T-App from 2 and 1.
4. $`\Gamma_{\mathrm{tw}}\vdash f\ (f\ x):X` by T-App from 2 and 3.
5. $`X,\ f{:}X\to X\vdash\lambda x{:}X.f\ (f\ x):X\to X` by T-Abs from 4.
6. $`X\vdash\lambda f{:}X\to X.\lambda x{:}X.f\ (f\ x):(X\to X)\to X\to X` by T-Abs from 5.
7. $`\vdash\mathit{twice}:\forall X.(X\to X)\to X\to X` by T-TAbs from 6. This is (a).
8. $`\vdash\mathsf{Nat}\ \mathsf{wf}`, since Nat has no free type variable.
9. $`\vdash\mathit{twice}\ [\mathsf{Nat}]:(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}` by T-TApp from 7 and 8, since $`[X\mapsto\mathsf{Nat}]((X\to X)\to X\to X)=(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}`. This is (b).
10. $`\mathit{twice}\ [\mathsf{Nat}]` has the form $`(\lambda X.t_{12})\ [T_2]` with $`t_{12}=\lambda f{:}X\to X.\lambda x{:}X.f\ (f\ x)`, $`T_2=\mathsf{Nat}`. E-TappTabs gives $`[X\mapsto\mathsf{Nat}]t_{12}`. The substitution replaces the free $`X` in the annotations; the body $`f\ (f\ x)` contains no type and is unchanged.
11. Lines 1–6 with Nat for $`X` and without the binding $`X` derive the type of line 9 for the result. This proves (c). $`\square`

Line 11 is an instance of Lemma 26.11 (§26.3): substituting a well-formed type for a type variable turns a derivation into a derivation.

Three variations fail, each at a named premise. Let $`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`.

* $`\mathit{twice}\ \mathit{inc}` has no type: T-App needs an operator of function type, and T-TAbs gives $`\mathit{twice}` a universal type.
* $`\mathit{twice}\ [0]` is not a term: only a type stands in brackets.
* $`\mathit{twice}\ [Y]` has no type in the empty context: the premise $`\vdash Y\ \mathsf{wf}` of T-TApp fails.

# Packages and unpacking
%%%
tag := "ch26-s2"
%%%

## Intuition: the annotation decides what is hidden
%%%
tag := "ch26-s2-intuition"
%%%

A universal type lets the caller choose a type. An existential type lets the implementer choose it and hide it. A _package_ $`\{{*}U,t_2\}\ \mathsf{as}\ \{\exists X,T_2\}` pairs a type $`U`, its _representation type_, with a term $`t_2` of type $`[X\mapsto U]T_2`. The pair $`\{0,\mathsf{succ}\ 0\}` has type $`\mathsf{Nat}\times\mathsf{Nat}`, which equals $`[X\mapsto\mathsf{Nat}](X\times\mathsf{Nat})`, $`[X\mapsto\mathsf{Nat}](\mathsf{Nat}\times X)` and $`[X\mapsto\mathsf{Nat}](X\times X)`. So the same pair yields three packages. A client of the first may use the second component as a number but the first only as an $`X`; a client of the third learns only that both components have the same type.

Try opening the counter package below as a hidden type $`X` and a payload `c`. Returning `c.1` would give the whole unpack expression type $`X`, now unbound outside the body. Returning `c.2.2 c.1` instead applies the public observation function to the hidden state and yields `Nat`. T-Unpack allows that result because its type satisfies $`X\notin\mathrm{FV}(T_2)`.

*Definition 26.6 (Rules for existential types).* _Unpacking_ $`\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2` evaluates $`t_1` to a package and binds its type part to $`X` and its term part to $`x` in $`t_2`. A term that unpacks a package is a _client_. Inside $`t_2`, $`X` is the _abstract type_. The premise $`X\notin\mathrm{FV}(T_2)` of T-Unpack is the _escape condition_.

$$`\frac{\Gamma\vdash U\ \mathsf{wf}\quad \Gamma,X\vdash T_2\ \mathsf{wf}\quad \Gamma\vdash t_2:[X\mapsto U]T_2}{\Gamma\vdash\{{*}U,t_2\}\ \mathsf{as}\ \{\exists X,T_2\}:\{\exists X,T_2\}}\;\textsf{T-Pack}`

$$`\frac{\Gamma\vdash t_1:\{\exists X,T_{12}\}\quad X\notin\mathrm{dom}(\Gamma)\quad \Gamma,X,x{:}T_{12}\vdash t_2:T_2\quad X\notin\mathrm{FV}(T_2)}{\Gamma\vdash\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-Unpack}`

$$`\frac{t_{12}\to t_{12}'}{\{{*}T_{11},t_{12}\}\ \mathsf{as}\ T_1\to\{{*}T_{11},t_{12}'\}\ \mathsf{as}\ T_1}\;\textsf{E-Pack}\qquad\frac{t_1\to t_1'}{\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2\to\mathsf{let}\ \{X,x\}=t_1'\ \mathsf{in}\ t_2}\;\textsf{E-Unpack}`

$$`\frac{}{\mathsf{let}\ \{X,x\}=(\{{*}T_{11},v_{12}\}\ \mathsf{as}\ T_1)\ \mathsf{in}\ t_2\to[X\mapsto T_{11}][x\mapsto v_{12}]t_2}\;\textsf{E-UnpackPack}`

T-Pack checks the representation type $`U` in $`\Gamma`, and the annotation body $`T_2` in $`\Gamma,X`, where $`X` is bound. Together these two premises say that $`\{\exists X,T_2\}` is well formed in $`\Gamma`.

*Binder convention for unpacking.* The same letter $`X` appears in the existential type of $`t_1` and in the binder of the unpacking. This is a convention, not a requirement on the term. To apply T-Unpack to $`\mathsf{let}\ \{Y,c\}=t_1\ \mathsf{in}\ t_2`:

1. Choose the unpacking binder fresh for $`\Gamma`; if $`Y\in\mathrm{dom}(\Gamma)`, rename it (in the binder and its free occurrences in $`t_2`) to some $`Z\notin\mathrm{dom}(\Gamma)`.
2. Rename the bound variable of the existential type to match. For example, $`\{\exists X,T_{\mathrm c}\}` and $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}` are the same type.
3. Only then read off $`T_{12}` and form the body context $`\Gamma,Y,x{:}T_{12}`.

*Substitution convention for E-UnpackPack.* Both substitutions are capture-avoiding (Definition 26.3; Chapter 14). They replace only free occurrences of $`X` and $`x` in $`t_2`, and the binders are chosen fresh for the free variables of $`T_{11}` and $`v_{12}`. Under this freshness, $`[X\mapsto T_{11}][x\mapsto v_{12}]t_2` is the same whether we substitute the term first or the type first: since $`X\notin\mathrm{FV}(v_{12})`, $`[X\mapsto T_{11}]v_{12}=v_{12}`. In this chapter's examples every program is closed, so the convention never forces a renaming; it matters as soon as $`t_2` contains a further $`\lambda X` or nested unpacking.

## The running example
%%%
tag := "ch26-s2-counter"
%%%

*Definition 26.7 (The counter package).* Writing the start value, increment and read operation as nested pairs, let

$$`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x,\qquad\mathit{read}=\lambda x{:}\mathsf{Nat}.x,\qquad v_0=\{0,\{\mathit{inc},\mathit{read}\}\},`

$$`T_{\mathrm c}=X\times((X\to X)\times(X\to\mathsf{Nat})),\qquad\mathit{Counter}=\{\exists X,T_{\mathrm c}\},\qquad\mathit{counter}=\{{*}\mathsf{Nat},v_0\}\ \mathsf{as}\ \mathit{Counter}.`

For $`c` of type $`T_{\mathrm c}`, the start value is $`c.1`, the increment $`c.2.1` and the read operation $`c.2.2` (projections associate to the left).

*Example 26.8 (Unpacking the counter).* Let $`\mathit{client}=\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.2.2\ (c.2.1\ c.1)`.

* (a) $`\vdash\mathit{counter}:\mathit{Counter}`.
* (b) $`\vdash\mathit{client}:\mathsf{Nat}`.
* (c) $`\mathit{client}\to v_0.2.2\ (v_0.2.1\ v_0.1)` by E-UnpackPack.

*Proof strategy.* Type the package with T-Pack, checking each well-formedness premise on its own line; type the body under the abstract context; close with T-Unpack and check the escape condition; then compute the step with the substitution convention.

*Proof.* For (a):

1. $`\vdash 0:\mathsf{Nat}` by T-Zero.
2. $`\vdash\mathit{inc}:\mathsf{Nat}\to\mathsf{Nat}` by T-Var, T-Succ, T-Abs; $`\vdash\mathit{read}:\mathsf{Nat}\to\mathsf{Nat}` by T-Var, T-Abs.
3. $`\vdash\{\mathit{inc},\mathit{read}\}:(\mathsf{Nat}\to\mathsf{Nat})\times(\mathsf{Nat}\to\mathsf{Nat})` by T-Pair from 2.
4. $`\vdash v_0:[X\mapsto\mathsf{Nat}]T_{\mathrm c}` by T-Pair from 1 and 3.
5. $`\vdash\mathsf{Nat}\ \mathsf{wf}` (no free type variable) and $`X\vdash T_{\mathrm c}\ \mathsf{wf}` (it mentions only $`X`).
6. $`\vdash\mathit{counter}:\mathit{Counter}` by T-Pack from 5 and 4, with $`U=\mathsf{Nat}`, $`T_2=T_{\mathrm c}`.

For (b), choose the binder $`X`: it is fresh for the empty context, and $`\mathit{Counter}` already uses $`X`, so no renaming is needed. Write $`\Gamma_{\mathrm c}=X,\ c{:}T_{\mathrm c}`, well formed by line 5.

7. $`\Gamma_{\mathrm c}\vdash c:T_{\mathrm c}` by T-Var.
8. $`\Gamma_{\mathrm c}\vdash c.1:X` by T-Proj1, and $`\Gamma_{\mathrm c}\vdash c.2:(X\to X)\times(X\to\mathsf{Nat})` by T-Proj2, from 7.
9. $`\Gamma_{\mathrm c}\vdash c.2.1:X\to X` and $`\Gamma_{\mathrm c}\vdash c.2.2:X\to\mathsf{Nat}` by T-Proj1, T-Proj2 from 8.
10. $`\Gamma_{\mathrm c}\vdash c.2.1\ c.1:X` by T-App from 9 and 8.
11. $`\Gamma_{\mathrm c}\vdash c.2.2\ (c.2.1\ c.1):\mathsf{Nat}` by T-App from 9 and 10.
12. $`\vdash\mathit{client}:\mathsf{Nat}` by T-Unpack from 6, $`X\notin\mathrm{dom}(\varnothing)`, 11, and $`X\notin\mathrm{FV}(\mathsf{Nat})=\varnothing`.

For (c):

13. $`\mathit{client}` matches E-UnpackPack with $`T_{11}=\mathsf{Nat}`, $`v_{12}=v_0`, $`t_2=c.2.2\ (c.2.1\ c.1)`. Term substitution first: $`[c\mapsto v_0]t_2=v_0.2.2\ (v_0.2.1\ v_0.1)`. The binders $`X,c` are fresh for $`\mathrm{FV}(v_0)=\varnothing` and $`\mathrm{FV}(\mathsf{Nat})=\varnothing`, so no renaming. The result contains no type variable, so $`[X\mapsto\mathsf{Nat}]` leaves it unchanged. $`\square`

Line 10 is where the abstract type works: the increment maps $`X` to $`X` and the start value is an $`X`, so they fit without the client knowing $`X` is Nat. After the step the abstract type is gone, and seven more steps reach $`\mathsf{succ}\ 0` (Exercise 26.1).

Inside the body the client cannot use what is hidden. $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \mathsf{succ}\ (c.1)` has no type: T-Succ needs $`\Gamma_{\mathrm c}\vdash c.1:\mathsf{Nat}`, but $`c.1` has only type $`X`, and $`X` is not Nat. Evaluation would reach $`\mathsf{succ}\ 0` without trouble; typing rejects the term because it relies on the representation.

*Who chooses the type.*

:::table +header
*
  * Axis
  * Universal type $`\forall X.T`
  * Existential type $`\{\exists X,T\}`
*
  * Who chooses $`X`
  * The caller (at $`t\ [T_2]`)
  * The implementer (at $`\{{*}U,t\}`)
*
  * Introduction / elimination
  * T-TAbs / T-TApp
  * T-Pack / T-Unpack
*
  * Well-formedness checks
  * $`\Gamma\vdash T_2\ \mathsf{wf}` at application
  * $`\Gamma\vdash U\ \mathsf{wf}`, $`\Gamma,X\vdash T_2\ \mathsf{wf}` at packing; fresh binder at unpacking
*
  * What the other side may assume
  * Body must work for every $`X`
  * Client must work for every representation
*
  * Computation rule
  * E-TappTabs: $`[X\mapsto T_2]t_{12}`
  * E-UnpackPack: $`[X\mapsto T_{11}][x\mapsto v_{12}]t_2`
*
  * Engineering analogue
  * Generic function instantiated by caller
  * Opaque `struct` behind a header
:::

# The escape condition and the safety table
%%%
tag := "ch26-s3"
%%%

Unpacking gives the client a name $`X` for the representation type, valid inside the body. The escape condition keeps this name from leaving the body in the result type.

*Theorem 26.9 (The escape condition rejects a leaking client).* In the syntax-directed System F of Definition 26.1 (without `Top` or subsumption T-Sub), let $`\mathit{leak}=\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.1`. For every type $`T`, $`\nvdash\mathit{leak}:T`.

*Proof strategy.* We prove a negative claim by inversion. Because this chapter excludes T-Sub, each term form has exactly one applicable typing rule, so any derivation is forced; we follow it until the escape premise is forced to be false.

*Proof.* Suppose $`D` derives $`\vdash\mathit{leak}:T`.

1. The only rule concluding an unpacking is T-Unpack. So there is $`T_{12}` with $`\vdash\mathit{counter}:\{\exists X,T_{12}\}`, $`X,c{:}T_{12}\vdash c.1:T`, and $`X\notin\mathrm{FV}(T)`.
2. The only rule concluding a package is T-Pack, which assigns the annotated type. So $`\{\exists X,T_{12}\}=\mathit{Counter}`, hence $`T_{12}=T_{\mathrm c}`, and the body judgment is $`\Gamma_{\mathrm c}\vdash c.1:T`.
3. The only rule concluding a first projection is T-Proj1: $`\Gamma_{\mathrm c}\vdash c:T\times S` for some $`S`.
4. The only rule concluding a variable is T-Var: $`c{:}T\times S\in\Gamma_{\mathrm c}`. The only binding of $`c` is $`c{:}T_{\mathrm c}`; first components give $`T=X`.
5. Then $`X\in\mathrm{FV}(T)`, contradicting step 1. So $`D` does not exist. $`\square`

*Renaming the binder.* Take $`\mathsf{let}\ \{Y,c\}=\mathit{counter}\ \mathsf{in}\ c.1`. Following the binder convention: (i) $`Y\notin\mathrm{dom}(\varnothing)`, so the binder stays $`Y`; (ii) rewrite $`\mathit{Counter}` as $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`; (iii) the body context is $`Y,\ c{:}Y\times((Y\to Y)\times(Y\to\mathsf{Nat}))`, which is well formed. Step 2 now gives $`T_{12}=[X\mapsto Y]T_{\mathrm c}`, steps 3–4 give $`T=Y`, and $`Y\notin\mathrm{FV}(Y)` fails. The binder's name was never the point; the point is that the body type mentions the abstract type, whatever it is called. Evaluation alone notices nothing: $`\mathit{leak}\to v_0.1\to 0`.

*What the escape condition protects (a counterexample in a stated variant).* To see why the condition is there, change the system precisely. Let *T-Unpack′* be T-Unpack without its last premise, and assume nothing else checks that the type in a conclusion is well formed in the outer context. Let $`\mathit{not}=\lambda b{:}\mathsf{Bool}.\mathsf{if}\ b\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` and

$$`p_{\mathsf N}=\{{*}\mathsf{Nat},\{0,\mathit{inc}\}\}\ \mathsf{as}\ \{\exists X,X\times(X\to X)\},\qquad p_{\mathsf B}=\{{*}\mathsf{Bool},\{\mathsf{true},\mathit{not}\}\}\ \mathsf{as}\ \{\exists X,X\times(X\to X)\}.`

In this variant, $`\vdash\mathsf{let}\ \{X,d\}=p_{\mathsf B}\ \mathsf{in}\ d.2:X\to X` and $`\vdash\mathsf{let}\ \{X,c\}=p_{\mathsf N}\ \mathsf{in}\ c.1:X`, so T-App accepts the first applied to the second, at type $`X`. Evaluation:

* two steps reduce the operator to $`\mathit{not}` (E-UnpackPack, then E-PairBeta2, both under E-App1);
* two steps reduce the operand to $`0` (E-UnpackPack, then E-PairBeta1, both under E-App2);
* E-AppAbs gives $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`, which is stuck ([C.2](lambda-card/index.html#lambda-c2)).

The two occurrences of $`X` are two abstract types that share a name. Inside its own body each stands for its own representation; outside, nothing tells them apart.

Now keep instead the invariant that every judgment $`\Gamma\vdash t:T` satisfies $`\Gamma\vdash T\ \mathsf{wf}`. Then both operand judgments are rejected, since $`X` is not well formed in the empty context. This is no accident:

*Lemma 26.10 (Escape condition = well-formedness).* For all $`\Gamma`, $`X\notin\mathrm{dom}(\Gamma)` and $`T_2` with $`\Gamma,X\vdash T_2\ \mathsf{wf}`: $`X\notin\mathrm{FV}(T_2)` if and only if $`\Gamma\vdash T_2\ \mathsf{wf}`.

*Proof.*

1. ($`\Rightarrow`) Every $`Y\in\mathrm{FV}(T_2)` is bound in $`\Gamma,X`; since $`Y\neq X`, $`Y\in\mathrm{dom}(\Gamma)`.
2. ($`\Leftarrow`) If $`X\in\mathrm{FV}(T_2)`, well-formedness in $`\Gamma` would give $`X\in\mathrm{dom}(\Gamma)`, contradicting the hypothesis. $`\square`

So the escape condition is the well-formedness invariant, written at the one rule that would otherwise break it.

## Type substitution and the safety table
%%%
tag := "ch26-s3-subst"
%%%

The steps of Examples 26.5 and 26.8 kept the type. In line 11 of Example 26.5 the derivation of the result came from the derivation of the body by putting Nat for $`X`. The next lemma does this in general. It carries the store typing $`\Sigma` of [C.6](lambda-card/index.html#lambda-c6), since this language includes the references of Chapter 25.

*Lemma 26.11 (Type substitution).* For all $`\Gamma`, sequences of bindings $`\Delta`, store typings $`\Sigma`, terms $`t`, types $`S,T` and type variables $`X`: if $`\Gamma,X,\Delta\mid\Sigma\vdash t:T` and $`\Gamma\vdash S\ \mathsf{wf}`, then $`\Gamma,[X\mapsto S]\Delta\mid\Sigma\vdash[X\mapsto S]t:[X\mapsto S]T`.

*Proof strategy.* Induction on the derivation, not on $`t`. Plain induction with $`\Delta` fixed fails: T-Abs, T-TAbs, T-Unpack, T-Case and T-Let extend the context on the right, so the hypothesis must be quantified over every suffix $`\Delta`.

*Proof.* Fix $`\Gamma,X,S` with $`\Gamma\vdash S\ \mathsf{wf}`. Induct on a derivation $`D` of $`\Gamma_D\mid\Sigma\vdash t:T` with

$$`P(D)\coloneqq\forall\Delta,\ (\Gamma_D=\Gamma,X,\Delta)\Rightarrow(\Gamma,[X\mapsto S]\Delta\mid\Sigma\vdash[X\mapsto S]t:[X\mapsto S]T).`

For each rule, the IH states $`P(D_i)` for every premise derivation $`D_i`.

1. _T-Var, $`x{:}T\in\Gamma`._ $`T` is well formed in a prefix of $`\Gamma`, which does not bind $`X`, so $`[X\mapsto S]T=T` and T-Var applies.
2. _T-Var, $`x{:}T\in\Delta`._ The binding $`x{:}[X\mapsto S]T` lies in $`[X\mapsto S]\Delta`.
3. _T-Loc._ The type comes from $`\Sigma`, whose types are closed, so it is unchanged.
4. _T-Abs._ The premise has context $`\Gamma,X,\Delta,x{:}T_1`; apply $`P` with $`\Delta':=\Delta,x{:}T_1` and rebuild with T-Abs.
5. _T-TAbs._ Rename the bound $`Y` so that $`Y\neq X`, $`Y\notin\mathrm{FV}(S)`, $`Y\notin\mathrm{dom}(\Gamma,\Delta)`. Apply $`P` with $`\Delta,Y`; then $`[X\mapsto S](\forall Y.T_2)=\forall Y.[X\mapsto S]T_2`.
6. _T-TApp and T-Pack._ Use the IH on the term premise, map the wf premises through $`[X\mapsto S]` (well-formedness is preserved since $`\Gamma\vdash S\ \mathsf{wf}`), and use the commutation $`[X\mapsto S]([Y\mapsto T_2]T_{12})=[Y\mapsto[X\mapsto S]T_2]([X\mapsto S]T_{12})` (for $`Y\neq X`, $`Y\notin\mathrm{FV}(S)`), proved by structural induction on $`T_{12}`.
7. _T-Unpack._ Rename the binder $`Y` as in case 5. Apply the IH to the first premise with $`\Delta`, and to the body premise with $`\Delta,Y,x{:}T_{12}`. The escape premise $`Y\notin\mathrm{FV}(T_2)` survives: $`\mathrm{FV}([X\mapsto S]T_2)\subseteq(\mathrm{FV}(T_2)\setminus\{X\})\cup\mathrm{FV}(S)`, and $`Y` is in neither.
8. _Every other rule._ Apply the IH to each premise with the same $`\Delta` (or the extended one) and reuse the rule. $`\square`

*Why preservation uses the empty context.* In context $`X`, $`\mathsf{ref}\ (\lambda x{:}X.x)` has type $`\mathsf{Ref}\ (X\to X)` and steps to a fresh location $`l`, which by T-Loc would need $`\Sigma'(l)=X\to X`. [C.7](lambda-card/index.html#lambda-c7) requires every cell type to be closed. In the empty context every well-formed type is closed, so allocation can extend $`\Sigma` with the stored value's type.

*Theorem 26.12 (Row 8 · Universal and existential types).* Read as in [C.8](lambda-card/index.html#lambda-c8), with $`\Gamma=\varnothing` for preservation.

* _Canonical forms._ If $`v` is a value and $`\varnothing\mid\Sigma\vdash v:\forall X.T_{12}`, then $`v=\lambda X.t_{12}`. If $`\varnothing\mid\Sigma\vdash v:\{\exists X,T_{12}\}`, then $`v=\{{*}T_{11},v_{12}\}\ \mathsf{as}\ \{\exists X,T_{12}\}` for some type $`T_{11}` and value $`v_{12}`.
* _Progress._ T-TAbs: a value. T-TApp: steps by E-TApp or E-TappTabs. T-Pack: a value or steps by E-Pack. T-Unpack: steps by E-Unpack or E-UnpackPack.
* _Preservation._ E-TappTabs: $`\Sigma'=\Sigma`, by Lemma 26.11. E-UnpackPack: $`\Sigma'=\Sigma`, by the term substitution lemma (C.8 Row 2), Lemma 26.11 and the escape condition, which gives $`[X\mapsto T_{11}]T_2=T_2`. E-TApp, E-Pack, E-Unpack: premise.

*Strategy and status.* The cases are stated, not fully proved, in this chapter. "Premise" means: apply the IH to the evaluation premise, take its $`\Sigma'`, and rebuild with the same rule. In the E-UnpackPack case, Lemma 26.11 types the result at $`[X\mapsto T_{11}]T_2`; under the substitution convention of §26.2 the binder $`X` is fresh for $`T_{11}`, and only the escape condition makes this equal to the unpacking's type $`T_2`. For $`\mathit{leak}` without the condition, $`T_2` would be $`X` while the result $`v_0.1` has type Nat, so preservation would fail at the first step. Row 8 adds two value forms; each earlier canonical-forms statement gains two exclusion cases (no type abstraction has type Nat; no package has a function type).

# Scope, counterexamples and the bridge
%%%
tag := "ch26-s4"
%%%

The results of this chapter say less than they may seem to.

* *Typing is incomplete for safety.* $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \mathsf{let}\ \{Y,d\}=\mathit{counter}\ \mathsf{in}\ d.2.2\ (c.2.1\ d.1)` runs safely to $`\mathsf{succ}\ 0` but is rejected (Exercise 26.5): two unpackings of the _same_ package yield unrelated abstract types.
* *Returning a counter is allowed.* The escape condition forbids a result type mentioning $`X`, not a result that contains the representation; repacking at the closed type $`\mathit{Counter}` is fine (Further problem).
* *Subtyping and `Top` (scope of Theorem 26.9).* Theorem 26.9 relies on excluding [Chapter 24](chapter-24/index.html)'s subsumption rule T-Sub and `Top`. In a system combining System F with subtyping ($`F_{<:}`), T-Proj1 gives $`\Gamma_{\mathrm c}\vdash c.1:X`, S-Top and T-Sub promote it to $`\Gamma_{\mathrm c}\vdash c.1:\mathsf{Top}`, and T-Unpack then derives $`\vdash\mathit{leak}:\mathsf{Top}` because $`X\notin\mathrm{FV}(\mathsf{Top})`. Even there, however, `Top` supports no elimination operations, so the hidden representation $`X` is still never exposed.
* *Safety is not abstraction (Theorem 26.12).* Safety says well-typed clients do not get stuck. It does not say that two packages with different representations are indistinguishable to clients. That stronger claim needs a relation between two runs.
* *No inference.* Unlike Chapter 23, all type arguments are explicit; full type inference for System F is undecidable (Wells 1999; see Further Reading).

These limits lead in three directions. [Chapter 27](chapter-27/index.html) adds exceptions and continuations, where polymorphic answer types ($`\forall R.(T\to R)\to R`) appear in CPS and follow the same well-formedness discipline; [Chapter 28](chapter-28/index.html) keeps the type language while restricting _how often_ a variable may be used, turning hidden representations into owned resources; and [Chapter 31](chapter-31/index.html) answers the abstraction question by defining a binary logical relation by induction on types and proving that clients of two related counter implementations observe the same results.

# Exercises
%%%
tag := "ch26-s5"
number := false
%%%

*26.1.* (a) Evaluate $`\mathit{twice}\ [\mathsf{Nat}]\ \mathit{inc}\ 0` to a value. (b) Continue $`v_0.2.2\ (v_0.2.1\ v_0.1)` to a value. Name each computation rule and the congruence rules that lift it.

*26.2.* Let $`U=\forall X.X\to X`. Derive $`\vdash\mathit{id}\ [U]\ \mathit{id}:U`, including the wf premise of T-TApp, and evaluate the term. Which type replaces $`X` at E-TappTabs?

*26.3.* Let $`\mathit{both}=\lambda k{:}(\forall X.X\to X).\{k\ [\mathsf{Nat}]\ 0,\ k\ [\mathsf{Bool}]\ \mathsf{true}\}`. (a) Derive its type (with each wf premise on its own line) and evaluate $`\mathit{both}\ \mathit{id}`. (b) Show that for no type $`S` of [C.5](lambda-card/index.html#lambda-c5) does $`\lambda k{:}S.\{k\ 0,\ k\ \mathsf{true}\}` have a type, by comparing what the two T-App premises require of $`S`. (c) In one sentence, say which construct lets one parameter serve both calls.

*26.4.* For each body $`t_2`, give its type under $`\Gamma_{\mathrm c}` and decide whether $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ t_2` is typable. (a) $`c.2.1\ c.1`. (b) $`c.2.2\ c.1`. (c) $`\lambda u{:}\mathsf{Unit}.c.2.2\ (c.2.1\ c.1)`. (d) $`\lambda u{:}\mathsf{Unit}.c.2.1\ c.1`.

*26.5.* Show that $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \mathsf{let}\ \{Y,d\}=\mathit{counter}\ \mathsf{in}\ d.2.2\ (c.2.1\ d.1)` has no type. Does evaluation get stuck?

*26.6 (binder renaming).* Work in $`\Gamma=X`. (a) Decide whether $`\Gamma\vdash\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.2.2\ c.1:T` for some $`T`. Before typing the body, write the binder you actually use and the renamed form of $`\mathit{Counter}`. (b) Same for $`\mathsf{let}\ \{Y,c\}=\mathit{counter}\ \mathsf{in}\ c.2.1\ c.1`. For each premise of T-Unpack, say whether it holds.

*26.7 (two variants).* Consider $`\mathsf{let}\ \{X,d\}=p_{\mathsf B}\ \mathsf{in}\ (\mathsf{let}\ \{Y,c\}=p_{\mathsf N}\ \mathsf{in}\ d.2\ c.1)`. (a) Is it typable under T-Unpack′? (b) Under full T-Unpack, find the first failing premise. (c) Does evaluation get stuck? Compare with the stuck term of §26.3.

*Further problem.* Let $`\mathit{next}=\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \{{*}X,\{c.2.1\ c.1,\ c.2\}\}\ \mathsf{as}\ \mathit{Counter}`. Show $`\vdash\mathit{next}:\mathit{Counter}`, checking the representation type $`X` in $`\Gamma_{\mathrm c}` and the result type $`\mathit{Counter}` in the empty context. Evaluate $`\mathit{next}`, and say what $`\mathsf{let}\ \{X,c\}=\mathit{next}\ \mathsf{in}\ c.2.2\ c.1` evaluates to.

::::proofExercise
Three computations. (1) Derive the type of $`\mathit{twice}`, instantiate it at Nat by T-TApp with its wf premise, and take the E-TappTabs step (Example 26.5). (2) Type the counter by T-Pack with both wf premises, type the client body under $`\Gamma_{\mathrm c}`, close with T-Unpack, and take the E-UnpackPack step (Example 26.8). (3) Show by inversion that the body $`c.1` has type $`X`, so the escape condition fails, and repeat with binder $`Y` using the renaming procedure (Theorem 26.9).

:::disclosure
Proof outline

In the syntax-directed system without T-Sub, each term form has exactly one typing rule with a conclusion of that form, so a derivation is built from the outside in and inversion reads it back. The wf premises are discharged by inspecting free type variables. Each computation is one substitution of a type for a type variable: E-TappTabs or E-UnpackPack. For Theorem 26.9, inversion forces T-Unpack, then T-Pack fixes $`T_{12}`, then T-Proj1 and T-Var force the body type to be the abstract type. With binder $`Y`, first rename the existential to $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`.
:::
::::

:::disclosure
Hints for 26.3(b), 26.6, 26.7

26.3(b): The question is about types, not grammar; the annotation $`S` is given. T-App on $`k\ 0` forces $`S=\mathsf{Nat}\to S_1`; on $`k\ \mathsf{true}` it forces $`S=\mathsf{Bool}\to S_2`. Type equality in C.5 is syntactic. 26.6: Check $`X\notin\mathrm{dom}(\Gamma)` first; if it fails, pick a fresh $`Z` and rename binder and existential together. 26.7: Inside the inner body both $`X` and $`Y` are bound; compare the types of $`d.2` and $`c.1` before thinking about escape.
:::

# Reading for the Seminar
%%%
tag := "ch26-s6"
number := false
%%%

*Definitions · 10 minutes.* Definitions 26.1–26.4 and 26.6. Instantiate $`\mathit{twice}` at Nat. Say who chooses the type in that application, and who chooses the representation when packaging the counter. State, for each of T-TApp, T-Pack and T-Unpack, which type is checked in which context.

*Joint proof · 30 minutes.* On the board: Example 26.8(b) and Theorem 26.9. Type a client that increments once and reads; then replace the body with the start value. Circle the result type in each derivation and apply the escape condition. Then redo Theorem 26.9 with binder $`Y`, writing the three renaming steps explicitly. If time remains, state Lemma 26.10.

*Proof review · 20 minutes.* Reconstruct the E-UnpackPack step of the successful client in the order "term substitution, then type substitution", marking where freshness is used. Discuss the T-Unpack′ counterexample: which premise rejects it under each variant? Lemma 26.11 and Theorem 26.12 are self-study reading.

*Facilitator's hint.* Keep two columns on the board: the type the implementer chose (Nat) and the type the client may assume ($`X`). A type application lets the caller choose; a package lets the implementer choose.

# Solutions and Further Reading
%%%
tag := "ch26-s7"
number := false
%%%

*26.1.* (a) Five steps, every term of type Nat: E-TappTabs (under E-App1 twice) to $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda x{:}\mathsf{Nat}.f\ (f\ x))\ \mathit{inc}\ 0`; E-AppAbs (under E-App1) to $`(\lambda x{:}\mathsf{Nat}.\mathit{inc}\ (\mathit{inc}\ x))\ 0`; E-AppAbs to $`\mathit{inc}\ (\mathit{inc}\ 0)`; E-AppAbs (under E-App2) to $`\mathit{inc}\ (\mathsf{succ}\ 0)`; E-AppAbs to $`\mathsf{succ}\ (\mathsf{succ}\ 0)`.
(b) With $`w=\{\mathit{inc},\mathit{read}\}`, seven steps: $`v_0.2\to w` (E-PairBeta2 under E-Proj2, E-App1); $`w.2\to\mathit{read}` (E-PairBeta2 under E-App1); $`v_0.2\to w` (E-PairBeta2 under E-Proj1, E-App1, E-App2); $`w.1\to\mathit{inc}` (E-PairBeta1 under E-App1, E-App2); $`v_0.1\to 0` (E-PairBeta1 under E-App2 twice); $`\mathit{inc}\ 0\to\mathsf{succ}\ 0` (E-AppAbs under E-App2); $`\mathit{read}\ (\mathsf{succ}\ 0)\to\mathsf{succ}\ 0` (E-AppAbs).

*26.2.* $`\vdash\mathit{id}:U`; $`\vdash U\ \mathsf{wf}` since $`U` is closed; $`[X\mapsto U](X\to X)=U\to U`, so T-TApp gives $`\vdash\mathit{id}\ [U]:U\to U`, and T-App gives type $`U`. The term steps by E-TappTabs (under E-App1) to $`(\lambda x{:}U.x)\ \mathit{id}`, then by E-AppAbs to $`\mathit{id}`. The universal type $`U` replaces $`X`: a type argument may itself be universal.

*26.3.* (a) Under $`k{:}\forall X.X\to X`, T-Var, $`\vdash\mathsf{Nat}\ \mathsf{wf}`, $`\vdash\mathsf{Bool}\ \mathsf{wf}` and T-TApp give $`k\ [\mathsf{Nat}]:\mathsf{Nat}\to\mathsf{Nat}` and $`k\ [\mathsf{Bool}]:\mathsf{Bool}\to\mathsf{Bool}`; T-App, T-Pair, T-Abs give $`(\forall X.X\to X)\to\mathsf{Nat}\times\mathsf{Bool}`. $`\mathit{both}\ \mathit{id}` evaluates to $`\{0,\mathsf{true}\}`. (b) T-App on $`k\ 0` needs $`S=\mathsf{Nat}\to S_1`; on $`k\ \mathsf{true}` it needs $`S=\mathsf{Bool}\to S_2`. Syntactic equality would force $`\mathsf{Nat}=\mathsf{Bool}`, which is false. (c) Type abstraction: the parameter's universal type is instantiated separately at each use by T-TApp.

*26.4.* (a) $`X`; rejected by escape. (b) Nat; accepted, evaluates to $`0`. (c) $`\mathsf{Unit}\to\mathsf{Nat}`; accepted; applied to $`\mathsf{unit}` it gives $`\mathsf{succ}\ 0`. (d) $`\mathsf{Unit}\to X`; rejected, since escape excludes every free occurrence.

*26.5.* By the binder convention the inner unpacking renames $`\mathit{Counter}` to $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`, so $`d.1:Y` while $`c.2.1:X\to X`; T-App needs $`Y=X`, which fails. Evaluation does not get stuck: two E-UnpackPack steps give $`v_0.2.2\ (v_0.2.1\ v_0.1)`, which continues to $`\mathsf{succ}\ 0`.

*26.6.* (a) Binder $`X\in\mathrm{dom}(\Gamma)`, so rename to $`Z`: the term is $`\mathsf{let}\ \{Z,c\}=\mathit{counter}\ \mathsf{in}\ c.2.2\ c.1`; $`\mathit{Counter}=\{\exists Z,[X\mapsto Z]T_{\mathrm c}\}`; body context $`X,Z,c{:}[X\mapsto Z]T_{\mathrm c}` (well formed); body type Nat; escape holds. Type Nat. (b) $`Y\notin\mathrm{dom}(\Gamma)`; $`\mathit{Counter}=\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`; body context $`X,Y,c{:}\ldots`; body type $`Y`; escape fails. Note the outer $`X` is unrelated to the abstract type.

*26.7.* (a)–(b) In both variants the body $`d.2\ c.1` fails at T-App: $`d.2:X\to X`, $`c.1:Y`, $`X\neq Y`. The failure is not the escape condition, so both answers agree. (c) It is never typed, but its run would get stuck: two E-UnpackPack steps, then pair projections give $`\mathit{not}\ 0`, then E-AppAbs gives a stuck conditional. Here the two abstract types have different names and T-App already separates them; in §26.3 they shared a name and only escape could separate them.

*Further problem.* Lines 10 and 8 of Example 26.8 and T-Pair give $`\Gamma_{\mathrm c}\vdash\{c.2.1\ c.1,\ c.2\}:T_{\mathrm c}`. Rename $`\mathit{Counter}` to $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`, so $`[Y\mapsto X]([X\mapsto Y]T_{\mathrm c})=T_{\mathrm c}`. T-Pack with $`\Gamma_{\mathrm c}\vdash X\ \mathsf{wf}` and $`\Gamma_{\mathrm c},Y\vdash[X\mapsto Y]T_{\mathrm c}\ \mathsf{wf}` types the package at $`\mathit{Counter}`. T-Unpack gives $`\vdash\mathit{next}:\mathit{Counter}`; escape holds since $`\mathit{Counter}` is closed. E-UnpackPack changes the representation type $`X` to Nat; five E-Pack steps give $`\{{*}\mathsf{Nat},\{\mathsf{succ}\ 0,w\}\}\ \mathsf{as}\ \mathit{Counter}`. Reading it yields $`\mathsf{succ}\ 0`.

*Further reading · Church encodings.* System F defines Booleans and numbers from functions alone (TAPL §23.4). The type $`\forall X.(X\to X)\to X\to X` encodes numerals; $`\mathit{twice}` is 2.

*Further reading · Inference.* Type reconstruction for full System F is undecidable; TAPL §23.6 surveys the result and partial inference. This is why Chapter 23 restricts polymorphism to let.

# Sources and Formalization
%%%
tag := "ch26-notes"
number := false
%%%

Benjamin C. Pierce, _Types and Programming Languages_ (TAPL). Universal types follow System F (§23.3), with progress and preservation in §23.5. Existential types follow §24.1; §24.2 builds a counter as an abstract data type with records, while this book uses pairs. $`\mathit{twice}` appears in §23.4 as double. TAPL obtains the escape condition from the scope of $`X`; this book writes it as a premise of T-Unpack and adds explicit wf premises to T-TApp and T-Pack (consistent with C.7). [Source sections](lambda-card/index.html#lambda-sources) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

No Lean module covers this chapter. The client-equivalence results that build on it are checked in [Chapter 31](chapter-31/index.html).

* *Example 26.5.* Formulated in this book. Paper proof only ([§26.1](chapter-26/index.html#ch26-s1)).
* *Example 26.8.* Formulated in this book. Paper proof only ([§26.2](chapter-26/index.html#ch26-s2)).
* *Theorem 26.9.* Formulated in this book. Paper proof only ([§26.3](chapter-26/index.html#ch26-s3)).
* *Lemma 26.10.* Formulated in this book. Paper proof only ([§26.3](chapter-26/index.html#ch26-s3)).
* *Lemma 26.11.* Formulated in this book (cf. TAPL §23.5). Paper proof only ([§26.3](chapter-26/index.html#ch26-s3)).
* *Theorem 26.12.* Corresponds to TAPL §§23.5, 24.1. Paper proof only (case table in [§26.3](chapter-26/index.html#ch26-s3); full proof in TAPL).
