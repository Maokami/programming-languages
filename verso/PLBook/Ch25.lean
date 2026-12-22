import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "References, Immutability, and the Value Restriction" =>
%%%
tag := "ch25"
file := "chapter-25"
%%%

:::chapterGuide
*In this chapter.* Add mutable references to the typed language, type locations with a store typing $`\Sigma`, prove progress and preservation under store growth, and show why sharing forces both the value restriction and invariance of $`\mathsf{Ref}\ T`.

*Limit of Chapters 17–24.* Every binding in Chapters 14–24 is immutable, and none of the typing rules can assign a type to a run-time store location created by allocation.

*Next.* [Chapter 26](chapter-26/index.html) replaces implicit `let`-generalization with explicit System F quantifiers; [Chapter 27](chapter-27/index.html) adds non-local control and [Chapter 28](chapter-28/index.html) addresses explicit deallocation with linear and ownership types.
:::

Starting with the syntax-directed language behind Rows 1–5, we add mutable locations, a store $`\mu`, and its typing $`\Sigma` (C.6, Row 7). The safety proof excludes T-Sub. The value-restriction counterexample separately combines references with let-generalization. The eight results below are on paper, with zero results verified in Lean 4; safety of full inference with the value restriction is outside their scope.

*Lean 4* · Paper proof only (8 lemmas, theorems and corollaries: Lemmas 25.5–25.8, Theorems 25.9–25.10, Corollary 25.11, Theorem 25.12; see [Sources and Formalization](chapter-25/index.html#ch25-notes)).

Every binding in Chapters 14–24 is _immutable_. Once $`\mathsf{let}\ x=v` substitutes $`v` for $`x`, nothing can change what $`x` denotes. Real languages also have cells whose contents change: C pointers, Java fields, OCaml `ref`s, and Rust `&mut`. In such a language two variables can name one cell. In the program

$$`\mathsf{let}\ r=\mathsf{ref}\ 0\ \mathsf{in}\ \mathsf{let}\ q=r\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}r)`

the write goes through $`q` and the read goes through $`r`, and the read returns $`\mathsf{succ}\ 0`. After its first step the program contains a _location_, and no typing rule of Chapters 17–24 gives a location a type.

This chapter has three tasks. First, it types locations with a _store typing_ and proves that a step keeps the type, even a step that allocates. Second, it shows that sharing breaks two features we have already seen. The polymorphic let of [Chapter 23](chapter-23/index.html) would allow a write at one type and a read at another. Covariant subtyping of the kind studied in [Chapter 24](chapter-24/index.html) would allow a write at a supertype and a read at a subtype. Third, it gives the remedy for each failure: the _value restriction_ for polymorphism, and _invariance_ of $`\mathsf{Ref}\ T` for subtyping.

# Locations and stores
%%%
tag := "ch25-s1"
%%%

## Motivation: the store is not an IMP state
%%%
tag := "ch25-s1-motivation"
%%%

*Definition 25.1 (References, locations, stores).* [C.6](lambda-card/index.html#lambda-c6) adds the following to the typed language of Chapters 17–23:

* three term forms: $`\mathsf{ref}\ t` allocates a new cell, $`{!}t` reads a cell, and $`t_1\mathrel{:=}t_2` writes a cell;
* the type $`\mathsf{Ref}\ T`;
* _locations_ $`l`, drawn from an infinite set. Locations are values. They arise only during evaluation, so a source program contains none.

A _store_ $`\mu` is a finite partial map $`\mathrm{Location}\rightharpoonup\mathrm{Value}`. One step is now a relation $`t\mid\mu\to t'\mid\mu'` between configurations. The new computation rules are

$$`\frac{l\notin\mathrm{dom}(\mu)}{\mathsf{ref}\ v_1\mid\mu\to l\mid(\mu,l\mapsto v_1)}\;\textsf{E-RefV}\qquad\frac{\mu(l)=v}{{!}l\mid\mu\to v\mid\mu}\;\textsf{E-DerefLoc}\qquad\frac{l\in\mathrm{dom}(\mu)}{l\mathrel{:=}v_2\mid\mu\to\mathsf{unit}\mid[l\mapsto v_2]\mu}\;\textsf{E-Assign}`

They come with the congruence rules E-Ref, E-Deref, E-Assign1 and E-Assign2. Every rule of the earlier chapters is restated with the store passed along unchanged.

The store must not be confused with the state of Part 1. The following table compares them.

:::table +header
*
  * Axis
  * IMP state $`\sigma` (Chapters 1–13, [A.2](imp-card/index.html#imp-a2))
  * Store $`\mu` (this chapter)
*
  * Kind of map
  * total function $`\mathrm{Name}\to\mathbb Z`
  * partial map $`\mathrm{Location}\rightharpoonup\mathrm{Value}` with finite domain
*
  * Domain over time
  * fixed: every variable has a value from the start
  * grows when $`\mathsf{ref}` allocates
*
  * Contents
  * integers only
  * any value, including functions and other locations
*
  * Aliasing
  * impossible: names are distinct cells
  * two variables may hold the same location
*
  * Typing
  * none needed: everything is an integer
  * store typing $`\Sigma` (Definition 25.3)
:::

## A worked trace
%%%
tag := "ch25-s1-trace"
%%%

*Example 25.2 (Aliasing through a copied location).* The opening program takes six steps from $`\varnothing`. Its sequence $`t_1;t_2` abbreviates $`(\lambda y{:}\mathsf{Unit}.t_2)\,t_1` ([C.3](lambda-card/index.html#lambda-c3)).

1. E-RefV, lifted by E-Let, allocates a location $`l\notin\mathrm{dom}(\varnothing)`. The configuration becomes $`\mathsf{let}\ r=l\ \mathsf{in}\ \mathsf{let}\ q=r\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}r)\mid(\varnothing,l\mapsto 0)`.
2. E-LetV substitutes $`l` for $`r`, giving $`\mathsf{let}\ q=l\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}l)`.
3. E-LetV substitutes $`l` for $`q`, giving $`(\lambda y{:}\mathsf{Unit}.{!}l)\,(l\mathrel{:=}\mathsf{succ}\ 0)`. Steps 2 and 3 keep the store $`(\varnothing,l\mapsto 0)`.
4. E-Assign, lifted by E-App2, writes the cell: $`(\lambda y{:}\mathsf{Unit}.{!}l)\,\mathsf{unit}\mid(\varnothing,l\mapsto\mathsf{succ}\ 0)`.
5. E-AppAbs gives $`{!}l`.
6. E-DerefLoc reads the cell, giving $`\mathsf{succ}\ 0\mid(\varnothing,l\mapsto\mathsf{succ}\ 0)`.

Steps 2 and 3 copy the _location_, not the cell. So the write in step 4 and the read in step 6 reach the same cell. Suppose instead the program binds $`q` to $`\mathsf{ref}\ ({!}r)`. Then a second allocation creates a cell at another location, the write goes there, and the read returns $`0` (Exercise 25.1). Both programs have type Nat. Their types do not tell them apart; the number of cells does.

## Why not read the type off the cell?
%%%
tag := "ch25-s1-store-typing"
%%%

What type should $`l` have after step 1? Its cell holds $`0`, so $`\mathsf{Ref}\ \mathsf{Nat}` is the natural answer. Reading the type off the cell fails in two ways.

* The typing of a term would depend on the store, and the store changes at every write.
* A cell can mention its own location. The program $`\mathsf{let}\ r=\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y)\ \mathsf{in}\ r\mathrel{:=}(\lambda y{:}\mathsf{Unit}.({!}r)\,y)` ends with the store $`(\varnothing,l\mapsto\lambda y{:}\mathsf{Unit}.({!}l)\,y)`. To type $`l` from its contents we must type this abstraction. The abstraction contains $`l`, which sends us back to the same cell, and the typing derivation never ends.

*Definition 25.3 (Store typing, T-Loc, well-typed store).* A _store typing_ $`\Sigma` is a finite map from locations to types. (This $`\Sigma` is unrelated to the set of IMP states.) The typing judgement becomes $`\Gamma\mid\Sigma\vdash t:T`. Every earlier rule passes $`\Sigma` unchanged, and the new rules are

$$`\frac{\Sigma(l)=T_1}{\Gamma\mid\Sigma\vdash l:\mathsf{Ref}\ T_1}\;\textsf{T-Loc}\qquad\frac{\Gamma\mid\Sigma\vdash t_1:T_1}{\Gamma\mid\Sigma\vdash\mathsf{ref}\ t_1:\mathsf{Ref}\ T_1}\;\textsf{T-Ref}`

$$`\frac{\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_1}{\Gamma\mid\Sigma\vdash{!}t_1:T_1}\;\textsf{T-Deref}\qquad\frac{\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_1\quad\Gamma\mid\Sigma\vdash t_2:T_1}{\Gamma\mid\Sigma\vdash t_1\mathrel{:=}t_2:\mathsf{Unit}}\;\textsf{T-Assign}`

A store $`\mu` is _well typed_ under $`\Gamma` and $`\Sigma`, written $`\Gamma\mid\Sigma\vdash\mu`, when two conditions hold: $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`, and $`\Gamma\mid\Sigma\vdash\mu(l):\Sigma(l)` for every $`l\in\mathrm{dom}(\mu)`.

T-Loc reads $`\Sigma` and never the store. Stored values are typed under the whole of $`\Sigma`, so a stored value may mention its own location. Let $`\Sigma_c=(\varnothing,l{:}\mathsf{Unit}\to\mathsf{Unit})` and $`\Gamma_y=(\varnothing,y{:}\mathsf{Unit})`. The following finite derivation shows that the cyclic store is well typed under $`\Sigma_c`.

$$`\dfrac{\dfrac{\dfrac{\dfrac{\Sigma_c(l)=\mathsf{Unit}\to\mathsf{Unit}}{\Gamma_y\mid\Sigma_c\vdash l:\mathsf{Ref}\ (\mathsf{Unit}\to\mathsf{Unit})}\;\textsf{T-Loc}}{\Gamma_y\mid\Sigma_c\vdash{!}l:\mathsf{Unit}\to\mathsf{Unit}}\;\textsf{T-Deref}\qquad\dfrac{y{:}\mathsf{Unit}\in\Gamma_y}{\Gamma_y\mid\Sigma_c\vdash y:\mathsf{Unit}}\;\textsf{T-Var}}{\Gamma_y\mid\Sigma_c\vdash({!}l)\,y:\mathsf{Unit}}\;\textsf{T-App}}{\varnothing\mid\Sigma_c\vdash\lambda y{:}\mathsf{Unit}.({!}l)\,y:\mathsf{Unit}\to\mathsf{Unit}}\;\textsf{T-Abs}`

Two further checks fix the meaning of the definition. The store $`(\varnothing,l\mapsto 0)` is well typed under $`(\varnothing,l{:}\mathsf{Nat})`. It is not well typed under $`(\varnothing,l{:}\mathsf{Bool})`, because $`0` does not have type Bool. Nor is it well typed under $`\varnothing`, because the domains differ.

*Definition 25.4 (Store-typing extension).* $`\Sigma\subseteq\Sigma'` means that $`\mathrm{dom}(\Sigma)\subseteq\mathrm{dom}(\Sigma')` and $`\Sigma'(l)=\Sigma(l)` for every $`l\in\mathrm{dom}(\Sigma)`. An extension may add locations. It may never change the type of an existing location.

Definition 25.4 is the _store monotonicity_ discipline of this chapter. Along any evaluation the store typing only grows, and once a location has a type, it keeps that type forever. §25.4 shows that this one fact explains both the value restriction and the invariance of $`\mathsf{Ref}`.

# Inversion, weakening and update
%%%
tag := "ch25-s2"
%%%

Each form of term in C.6 is the conclusion of exactly one typing rule. For example, a derivation of $`\varnothing\mid\varnothing\vdash\mathsf{ref}\ 0:T` must end with T-Ref. Its premise types $`0`, so that premise ends with T-Zero, and therefore $`T=\mathsf{Ref}\ \mathsf{Nat}`. As in [Chapter 17, inversion](chapter-17/index.html#ch17-s2), we read the premises off the form of the term.

*Lemma 25.5 (Inversion for references).* For all $`\Gamma`, $`\Sigma`, $`T`, terms $`t_1,t_2` and locations $`l`:

* (a) If $`\Gamma\mid\Sigma\vdash l:T`, then $`l\in\mathrm{dom}(\Sigma)` and $`T=\mathsf{Ref}\ \Sigma(l)`.
* (b) If $`\Gamma\mid\Sigma\vdash\mathsf{ref}\ t_1:T`, then there is a type $`T_1` with $`T=\mathsf{Ref}\ T_1` and $`\Gamma\mid\Sigma\vdash t_1:T_1`.
* (c) If $`\Gamma\mid\Sigma\vdash{!}t_1:T`, then $`\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T`.
* (d) If $`\Gamma\mid\Sigma\vdash t_1\mathrel{:=}t_2:T`, then $`T=\mathsf{Unit}`, and there is a type $`T_{11}` with $`\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_{11}` and $`\Gamma\mid\Sigma\vdash t_2:T_{11}`.

*Proof.* T-Loc, T-Ref, T-Deref and T-Assign are the only typing rules whose conclusions have these forms. By inversion ([Chapter 1](chapter-01/index.html#ch01-s4)), a derivation of the hypothesis ends with that rule. The conclusion of the rule fixes $`T`, and its premises are the remaining claims. $`\square`

A step may add a location to the store typing. Terms typed before the step must keep their types. Let $`\Sigma_1=(\varnothing,l_1{:}\mathsf{Nat})` and $`\Sigma_2=(\Sigma_1,l_2{:}\mathsf{Bool})`. T-Loc, T-Deref and T-Succ give $`\varnothing\mid\Sigma_1\vdash\mathsf{succ}\ ({!}l_1):\mathsf{Nat}`. The same three rules give the same judgement under $`\Sigma_2`, because the T-Loc leaf reads $`\Sigma_2(l_1)=\Sigma_1(l_1)=\mathsf{Nat}`. Under $`(\varnothing,l_1{:}\mathsf{Bool})` the term has no type. That map changes an old binding, so it is not an extension of $`\Sigma_1`.

*Lemma 25.6 (Store weakening / monotonicity).* For all $`\Gamma`, $`\Sigma`, $`\Sigma'`, $`t` and $`T`: if $`\Gamma\mid\Sigma\vdash t:T` and $`\Sigma\subseteq\Sigma'`, then $`\Gamma\mid\Sigma'\vdash t:T`.

*Proof strategy.* Induct on the typing derivation, with $`\Sigma\subseteq\Sigma'` fixed. Only T-Loc reads $`\Sigma`, and Definition 25.4 guarantees that it reads the same type there. The context varies in the premises of T-Abs, so the induction property is stated for an arbitrary $`\Gamma`.

*Proof.* Fix $`\Sigma\subseteq\Sigma'`. For a derivation $`D:\Gamma\mid\Sigma\vdash t:T` define

$$`P(D)\coloneqq\Gamma\mid\Sigma'\vdash t:T.`

We prove $`P(D)` for every $`D` by induction on $`D`.

1. Case T-Loc. Here $`t=l`, $`l\in\mathrm{dom}(\Sigma)` and $`T=\mathsf{Ref}\ \Sigma(l)`. Definition 25.4 gives $`\Sigma'(l)=\Sigma(l)`. Then T-Loc gives $`\Gamma\mid\Sigma'\vdash l:\mathsf{Ref}\ \Sigma(l)`.
2. Case of any other rule, with premises $`D_1,\dots,D_k`. The induction hypotheses are $`P(D_1),\dots,P(D_k)`, each read at the context of its own premise. For example, in T-Abs the hypothesis is $`P(D_1)=(\Gamma,x{:}T_1\mid\Sigma'\vdash t_2:T_2)`.
3. These rules neither inspect nor change $`\Sigma`. Applying the same rule to the conclusions of the induction hypotheses gives $`\Gamma\mid\Sigma'\vdash t:T`. $`\square`

A write keeps the store typing. Step 4 of Example 25.2 replaces $`0` by $`\mathsf{succ}\ 0` in a cell of type Nat. T-Assign admits $`l\mathrel{:=}t_2` only when $`t_2` has the type $`\Sigma(l)`. Under $`(\varnothing,l{:}\mathsf{Nat})` it rejects $`l\mathrel{:=}\mathsf{true}`.

*Lemma 25.7 (Store update).* For all $`\Gamma`, $`\Sigma`, $`\mu`, $`l`, $`v` and $`T`: if $`\Gamma\mid\Sigma\vdash\mu`, $`\Sigma(l)=T` and $`\Gamma\mid\Sigma\vdash v:T`, then $`\Gamma\mid\Sigma\vdash[l\mapsto v]\mu`.

*Proof.*

1. Since $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`, the update is defined, and $`\mathrm{dom}([l\mapsto v]\mu)=\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`.
2. Let $`l'\in\mathrm{dom}(\mu)`. If $`l'=l`, the cell holds $`v`, and $`\Gamma\mid\Sigma\vdash v:\Sigma(l)` holds by hypothesis.
3. If $`l'\neq l`, the cell still holds $`\mu(l')`, and $`\Gamma\mid\Sigma\vdash\mu(l'):\Sigma(l')` holds because $`\mu` is well typed. $`\square`

# Progress and preservation
%%%
tag := "ch25-s3"
%%%

Let $`\Sigma_1=(\varnothing,l{:}\mathsf{Nat})`. Then $`\varnothing\mid\Sigma_1\vdash{!}l:\mathsf{Nat}`. In the store $`(\varnothing,l\mapsto 0)` the term $`{!}l` steps to $`0` by E-DerefLoc. In the store $`\varnothing` it is not a value and has no step, because E-DerefLoc needs a cell at $`l`. The store $`\varnothing` is not well typed under $`\Sigma_1`. So progress must assume a well-typed store, and the canonical form of a Ref value must connect $`\Sigma` with that store.

*Lemma 25.8 (Canonical forms).* Let $`v` be a value and $`\Sigma` a store typing.

* (a) If $`\varnothing\mid\Sigma\vdash v:\mathsf{Ref}\ T_1`, then $`v` is a location $`l` with $`\Sigma(l)=T_1`.
* (b) If $`v` is a location, then $`\varnothing\mid\Sigma\vdash v:T` holds for no type $`T` of the form $`\mathsf{Bool}`, $`\mathsf{Nat}`, $`T_1\to T_2`, $`\mathsf{Unit}`, $`T_1\times T_2` or $`T_1+T_2`.

*Proof.* (b) By Lemma 25.5(a), every type of a location has the form $`\mathsf{Ref}\ \Sigma(l)`. (a) By the grammar of values, $`v` is a boolean, a numeric value, an abstraction, $`\mathsf{unit}`, a pair, an injection, or a location. The rules that type the non-location forms are T-True, T-False, T-Zero, T-Succ, T-Abs, T-Unit, T-Pair, T-Inl and T-Inr. None of them concludes a Ref type, so $`v` is a location $`l`. Lemma 25.5(a) then gives $`\mathsf{Ref}\ T_1=\mathsf{Ref}\ \Sigma(l)`, hence $`\Sigma(l)=T_1`. $`\square`

By (b), the canonical-forms lemmas of Rows 1–5 in [C.8](lambda-card/index.html#lambda-c8) keep their proofs, because the new kind of value never has their types.

*Theorem 25.9 (Progress).* For every term $`t`, type $`T` and store typing $`\Sigma`: if $`\varnothing\mid\Sigma\vdash t:T`, then either $`t` is a value, or for every store $`\mu` with $`\varnothing\mid\Sigma\vdash\mu` there exist $`t'` and $`\mu'` with $`t\mid\mu\to t'\mid\mu'`.

*Proof strategy.* Induct on the typing derivation, as in [Chapter 19, progress](chapter-19/index.html#ch19-s3). The induction runs over derivations with an arbitrary context, so the induction property is guarded by $`\Gamma=\varnothing`. The two new obligations are that a fresh location exists, which follows from finiteness, and that a dereferenced or assigned location is in $`\mathrm{dom}(\mu)`, which follows from the well-typed store.

*Proof.* Fix $`\Sigma`. For $`D:\Gamma\mid\Sigma\vdash t:T` define

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\ \text{is a value}\ \lor\ \forall\mu,\ (\varnothing\mid\Sigma\vdash\mu)\Rightarrow\exists t',\mu',\ t\mid\mu\to t'\mid\mu'\bigr).`

We prove $`P(D)` by induction on $`D`. The cases of Rows 1–5 are those of Chapters 17–21 and 23, with the store passed along. Lemma 25.8(b) excludes locations wherever those cases use canonical forms. In each new case below, assume $`\Gamma=\varnothing` and fix $`\mu` with $`\varnothing\mid\Sigma\vdash\mu`.

1. T-Loc: $`t=l` is a value.
2. T-Ref: $`t=\mathsf{ref}\ t_1`. If $`t_1` is a value $`v_1`, choose $`l\notin\mathrm{dom}(\mu)`. Such an $`l` exists, because $`\mathrm{dom}(\mu)` is finite and there are infinitely many locations. Then E-RefV applies. Otherwise the induction hypothesis gives $`t_1\mid\mu\to t_1'\mid\mu'`, and E-Ref applies.
3. T-Deref: $`t={!}t_1` with $`\varnothing\mid\Sigma\vdash t_1:\mathsf{Ref}\ T`. If $`t_1` steps, E-Deref applies. If $`t_1` is a value, Lemma 25.8(a) shows that it is a location $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`. So $`\mu(l)` is defined, and E-DerefLoc applies.
4. T-Assign: $`t=t_1\mathrel{:=}t_2`. If $`t_1` steps, E-Assign1 applies. If $`t_1` is a value and $`t_2` steps, E-Assign2 applies. If both are values, Lemma 25.8(a) shows that $`t_1` is a location $`l\in\mathrm{dom}(\mu)`, and E-Assign applies. $`\square`

Preservation must let the store typing grow. The opening program has type Nat under $`\varnothing`. After step 1 the term contains $`l`, so it has a type only under a store typing that maps $`l`. Under $`\Sigma_1=(\varnothing,l{:}\mathsf{Nat})` it has type Nat, and the store $`(\varnothing,l\mapsto 0)` is well typed. Steps 2–6 keep $`\Sigma_1`.

*Theorem 25.10 (Preservation with store typing).* For all $`\Gamma`, $`\Sigma`, $`\mu`, $`t`, $`t'`, $`\mu'` and $`T`: if $`\Gamma\mid\Sigma\vdash t:T`, $`\Gamma\mid\Sigma\vdash\mu`, and $`t\mid\mu\to t'\mid\mu'`, then there exists a store typing $`\Sigma'` with $`\Sigma\subseteq\Sigma'`, $`\Gamma\mid\Sigma'\vdash t':T`, and $`\Gamma\mid\Sigma'\vdash\mu'`.

*Proof strategy.* Induct on the evaluation derivation, not on the typing derivation. Simple induction with $`\Sigma` and $`T` fixed fails. In a congruence case the subterm that steps has a _different_ type, and the step may happen under a different store typing. So both $`\Sigma` and $`T` are universally quantified inside the induction property, as in [Chapter 17, preservation](chapter-17/index.html#ch17-s3). The existential $`\Sigma'` together with Lemma 25.6 carries the sibling subterms across an allocation.

*Proof.* Fix $`\Gamma`. For $`E:t\mid\mu\to t'\mid\mu'` define

$$`Q(E)\coloneqq\forall\Sigma,T,\ (\Gamma\mid\Sigma\vdash t:T\ \land\ \Gamma\mid\Sigma\vdash\mu)\Rightarrow\exists\Sigma',\ \Sigma\subseteq\Sigma'\ \land\ \Gamma\mid\Sigma'\vdash t':T\ \land\ \Gamma\mid\Sigma'\vdash\mu'.`

We prove $`Q(E)` by induction on $`E`.

_Case E-RefV._ Here $`t=\mathsf{ref}\ v_1`, $`t'=l` and $`\mu'=(\mu,l\mapsto v_1)` with $`l\notin\mathrm{dom}(\mu)`. There is no induction hypothesis.

1. Fix $`\Sigma` and $`T`. Assume $`D:\Gamma\mid\Sigma\vdash\mathsf{ref}\ v_1:T` and $`\Gamma\mid\Sigma\vdash\mu`.
2. Lemma 25.5(b) applied to $`D` gives a type $`T_1` with $`T=\mathsf{Ref}\ T_1` and $`\Gamma\mid\Sigma\vdash v_1:T_1`.
3. _(Freshness.)_ The well-typed store gives $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`, so $`l\notin\mathrm{dom}(\Sigma)`. Hence $`\Sigma'\coloneqq(\Sigma,l{:}T_1)` is defined and $`\Sigma\subseteq\Sigma'`.
4. Since $`\Sigma'(l)=T_1`, T-Loc gives $`\Gamma\mid\Sigma'\vdash l:\mathsf{Ref}\ T_1`, that is, $`\Gamma\mid\Sigma'\vdash t':T`.
5. The domains agree: $`\mathrm{dom}(\mu')=\mathrm{dom}(\mu)\cup\{l\}=\mathrm{dom}(\Sigma)\cup\{l\}=\mathrm{dom}(\Sigma')`.
6. _(New cell.)_ $`\mu'(l)=v_1` and $`\Sigma'(l)=T_1`. Lemma 25.6, applied to step 2 and step 3, gives $`\Gamma\mid\Sigma'\vdash v_1:T_1`.
7. _(Old cells.)_ For $`l'\in\mathrm{dom}(\mu)` we have $`\mu'(l')=\mu(l')` and $`\Sigma'(l')=\Sigma(l')`. The hypothesis gives $`\Gamma\mid\Sigma\vdash\mu(l'):\Sigma(l')`, and Lemma 25.6 gives $`\Gamma\mid\Sigma'\vdash\mu(l'):\Sigma'(l')`.
8. Steps 5–7 give $`\Gamma\mid\Sigma'\vdash\mu'`. With steps 3 and 4 this proves $`Q(E)`.

_Case E-DerefLoc._ Here $`t={!}l`, $`t'=\mu(l)` and $`\mu'=\mu`.

1. Lemma 25.5(c) and (a) give $`\Sigma(l)=T`.
2. The well-typed store gives $`\Gamma\mid\Sigma\vdash\mu(l):T`.
3. Take $`\Sigma'=\Sigma`.

_Case E-Assign._ Here $`t=l\mathrel{:=}v_2`, $`t'=\mathsf{unit}` and $`\mu'=[l\mapsto v_2]\mu`.

1. Lemma 25.5(d) and (a) give $`T=\mathsf{Unit}`, $`\Sigma(l)=T_{11}` and $`\Gamma\mid\Sigma\vdash v_2:T_{11}`.
2. T-Unit types $`\mathsf{unit}`.
3. Lemma 25.7 gives $`\Gamma\mid\Sigma\vdash[l\mapsto v_2]\mu`.
4. Take $`\Sigma'=\Sigma`. The write changes the contents of the store but not its domain, and T-Assign forced the new value to have the old type $`\Sigma(l)`.

_Case E-Assign1._ Here $`t=t_1\mathrel{:=}t_2` and $`t'=t_1'\mathrel{:=}t_2`. The premise is $`E_1:t_1\mid\mu\to t_1'\mid\mu'`, and the induction hypothesis is

$$`Q(E_1):\ \forall\Sigma_0,S,\ (\Gamma\mid\Sigma_0\vdash t_1:S\land\Gamma\mid\Sigma_0\vdash\mu)\Rightarrow\exists\Sigma',\ \Sigma_0\subseteq\Sigma'\land\Gamma\mid\Sigma'\vdash t_1':S\land\Gamma\mid\Sigma'\vdash\mu'.`

1. Lemma 25.5(d) gives $`T=\mathsf{Unit}`, $`\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_{11}` and $`\Gamma\mid\Sigma\vdash t_2:T_{11}`.
2. Instantiate $`Q(E_1)` at $`\Sigma_0=\Sigma` and $`S=\mathsf{Ref}\ T_{11}`. This instantiation at a type different from $`T` is why $`T` must be quantified. It yields $`\Sigma'\supseteq\Sigma` with $`\Gamma\mid\Sigma'\vdash t_1':\mathsf{Ref}\ T_{11}` and $`\Gamma\mid\Sigma'\vdash\mu'`.
3. Lemma 25.6 gives $`\Gamma\mid\Sigma'\vdash t_2:T_{11}`.
4. T-Assign gives $`\Gamma\mid\Sigma'\vdash t':\mathsf{Unit}`.

E-Assign2, E-Ref and E-Deref are handled in the same way. In E-Assign2 the sibling that Lemma 25.6 retypes is the value $`v_1`.

_Rows 1–5._ Every earlier computation rule keeps the store, so we take $`\Sigma'=\Sigma`. E-AppAbs, E-CaseInl, E-CaseInr and E-LetV use the substitution lemma ([Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3)) with $`\Sigma` fixed. Its proof, and the proof of the weakening lemma it uses, gain the cases T-Loc, T-Ref, T-Deref and T-Assign. The case T-Loc is immediate because $`[x\mapsto s]l=l` and T-Loc does not read the context. Every earlier congruence rule is treated like E-Assign1. Applying $`Q(E)` at the given $`\Sigma` and $`T` finishes the proof. $`\square`

*Corollary 25.11 (Safety with a store).* If $`\varnothing\mid\Sigma\vdash t:T`, $`\varnothing\mid\Sigma\vdash\mu` and $`t\mid\mu\to^*t'\mid\mu'`, then either $`t'` is a value or $`t'\mid\mu'` takes a step. In particular this holds for every program, taking $`\Sigma=\mu=\varnothing`.

*Proof.* Fix $`T`. For a path $`\pi:t\mid\mu\to^*t'\mid\mu'` ([A.6](imp-card/index.html#imp-a6)) let

$$`R(\pi)\coloneqq\forall\Sigma,\ (\varnothing\mid\Sigma\vdash t:T\land\varnothing\mid\Sigma\vdash\mu)\Rightarrow\exists\Sigma',\ \varnothing\mid\Sigma'\vdash t':T\land\varnothing\mid\Sigma'\vdash\mu'.`

1. The store typing is quantified inside $`R(\pi)` because each step may enlarge it.
2. For the empty path, take $`\Sigma'=\Sigma`.
3. For a path $`t\mid\mu\to t_1\mid\mu_1\to^*t'\mid\mu'`, Theorem 25.10 at $`\Gamma=\varnothing` gives $`\Sigma_1\supseteq\Sigma` that types $`t_1` and $`\mu_1`. The induction hypothesis at $`\Sigma_1` gives the required $`\Sigma'`.
4. Theorem 25.9 at the final $`\Sigma'` finishes the proof. $`\square`

*Row 7 · References · Chapter 25* of [C.8](lambda-card/index.html#lambda-c8):

* _Canonical forms:_ Lemma 25.8.
* _Progress:_ freshness of a location from finiteness, and $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`.
* _Preservation:_ E-RefV extends $`\Sigma`; E-Assign uses Lemma 25.7; congruence rules use Lemma 25.6.

From this chapter on, Rows 1–5 are restated in the store form; Row 6 ([Chapter 24](chapter-24/index.html)) is omitted here because subtyping with `Top` and T-Sub is treated as a standalone extension, while Chapters 25–26 return to the syntax-directed system.

# Monotone store typing, invariance, and the value restriction
%%%
tag := "ch25-s4"
%%%

## Motivation: sharing defeats two earlier typing tricks
%%%
tag := "ch25-s4-motivation"
%%%

Theorem 25.10 holds only because $`\Sigma` is _monotone_: every location keeps one type forever (Definition 25.4). Any typing rule that lets one cell be seen at two different types would contradict this monotonicity. Two such rules are already familiar.

## Polymorphism: the classic soundness break
%%%
tag := "ch25-s4-poly"
%%%

In [Chapter 23](chapter-23/index.html#ch23-s2) the term $`\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}` gives $`\mathit{id}` the scheme $`\forall X.X\to X`. Suppose for the moment that T-LetGen may generalize _every_ right-hand side, and consider

$$`u=\mathsf{let}\ r=\mathsf{ref}\ (\lambda x.x)\ \mathsf{in}\ (r\mathrel{:=}(\lambda x.\mathsf{succ}\ x);\ ({!}r)\ \mathsf{true}).`

*Theorem 25.12 (Generalizing a non-value is unsound).* If T-LetGen may quantify type variables for every right-hand side, then $`\vdash u:\mathsf{Bool}` and $`u\mid\varnothing\to^*\mathsf{succ}\ \mathsf{true}\mid(\varnothing,l\mapsto\lambda x.\mathsf{succ}\ x)`. The final term $`\mathsf{succ}\ \mathsf{true}` is stuck. Hence safety fails for the inference form with this rule.

*Proof strategy.* There are two independent computations, one of a type derivation and one of an evaluation path. The derivation instantiates one scheme twice. The evaluation shows that both instances name the same cell.

*Proof.* First the typing. Write $`\Gamma_r=(\varnothing,r{:}\forall X.\mathsf{Ref}\ (X\to X))`.

1. The unannotated T-Abs with parameter type $`X`, followed by T-Ref, gives $`\vdash\mathsf{ref}\ (\lambda x.x):\mathsf{Ref}\ (X\to X)`. Since $`X\notin\mathrm{FV}(\varnothing)`, the Chapter 23 generalization condition holds, and T-LetGen binds $`r{:}\forall X.\mathsf{Ref}\ (X\to X)`.
2. T-VarInst with $`X\mapsto\mathsf{Nat}` and T-Assign give $`\Gamma_r\vdash r\mathrel{:=}(\lambda x.\mathsf{succ}\ x):\mathsf{Unit}`.
3. T-VarInst with $`X\mapsto\mathsf{Bool}`, then T-Deref, T-True and T-App, give $`\Gamma_r\vdash({!}r)\ \mathsf{true}:\mathsf{Bool}`.
4. The sequence typing and T-LetGen give $`\vdash u:\mathsf{Bool}`.

Next the evaluation from $`\varnothing`.

5. E-RefV under E-Let allocates $`l\mapsto\lambda x.x`.
6. E-LetV substitutes the _same_ $`l` at both occurrences of $`r`.
7. E-Assign under E-App2 stores $`\lambda x.\mathsf{succ}\ x` at $`l`.
8. E-AppAbs gives $`({!}l)\ \mathsf{true}`, and E-DerefLoc under E-App1 gives $`(\lambda x.\mathsf{succ}\ x)\ \mathsf{true}`.
9. E-AppAbs gives $`\mathsf{succ}\ \mathsf{true}`, which is neither a value nor able to step ([C.2](lambda-card/index.html#lambda-c2)). $`\square`

Here is where monotonicity breaks. The term after step 6 contains both $`l\mathrel{:=}\lambda x.\mathsf{succ}\ x` and $`({!}l)\ \mathsf{true}`. By Lemma 25.5, the first requires $`\Sigma''(l)=\mathsf{Nat}\to\mathsf{Nat}` and the second requires $`\Sigma''(l)=\mathsf{Bool}\to T'`. A store typing gives $`l` one type, so no preservation statement in the form of Theorem 25.10 can hold. The generalization condition of Chapter 23 does not help: it protects the type variables of $`\Gamma`, and here $`\Gamma` is empty.

T-LetGen types a let as if each occurrence of the bound variable held its own copy of the right-hand side. For a value $`v_1` this is exact, because E-LetV substitutes $`v_1` itself. A right-hand side that still has to run, runs once, and the cells it allocates are shared.

Track the failed generalization in three snapshots. The term column shows the active expression or the remaining operations. Each occurrence of `r` denotes the same location $`\ell`. The last column records the requirements on its store typing.

:::table +header
*
  * Term $`t`
  * Store $`\mu`
  * Store typing $`\Sigma`
*
  * Allocate with `let r = ref (λx. x)`
  * $`\ell\mapsto\lambda x.x`
  * Give $`\ell` one content type $`A\to A`
*
  * Write `λn. succ n` at the Nat instance
  * $`\ell\mapsto\lambda n.\mathsf{succ}\ n`
  * The write requires $`A=\mathsf{Nat}`
*
  * Call `(!r) true` at the Bool instance; `succ true` is stuck
  * $`\ell\mapsto\lambda n.\mathsf{succ}\ n`
  * The read requires $`A=\mathsf{Bool}` at the same location
:::

*Definition 25.13 (Value restriction).* T-LetGen and CT-LetGen may quantify type variables only when the right-hand side is a syntactic value. Otherwise the bound variable receives a monomorphic scheme ($`n=0`).

Under Definition 25.13 the right-hand side $`\mathsf{ref}\ (\lambda x.x)` is not a value, so $`r` receives one type $`\mathsf{Ref}\ (T_1\to T_1)`. The write forces $`T_1=\mathsf{Nat}` and the read forces $`T_1=\mathsf{Bool}`, so in constraint typing unify fails and $`u` is rejected. A value that allocates _when called_ is still generalized. In $`\mathsf{let}\ f=\lambda y.\mathsf{ref}\ y\ \mathsf{in}\ \{{!}(f\ 0),{!}(f\ \mathsf{true})\}` the variable $`f` receives $`\forall X.X\to\mathsf{Ref}\ X`, each call allocates a fresh cell, and the term has type $`\mathsf{Nat}\times\mathsf{Bool}`. This book does not prove that the inference form with the value restriction is safe.

## Subtyping: why `Ref T` is invariant
%%%
tag := "ch25-s4-invariance"
%%%

*Example 25.14 (Covariant references are unsound).* Extend the language with the record subtyping of [Chapter 24](chapter-24/index.html#ch24-s2). Let $`S=\{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}` and $`T=\{x{:}\mathsf{Nat}\}`, so $`S<:T`. Immutable records are covariant in their fields: reading $`x` through $`T` is safe.

Now let $`r:\mathsf{Ref}\ S` hold $`\{x=0,y=0\}`, and suppose $`\mathsf{Ref}` were covariant, so that $`\mathsf{Ref}\ S<:\mathsf{Ref}\ T`. Then $`(\lambda p{:}\mathsf{Ref}\ T.\,p\mathrel{:=}\{x=1\})\ r` would type-check. After the call, $`({!}r).y` has type Nat, but the cell holds a record without field $`y`, and the projection is stuck. Again one location is seen at two types, $`S` through $`r` and $`T` through $`p`. Reading through $`p` needs $`S<:T`, and writing through $`p` needs $`T<:S`. The sound rule is therefore _invariance_:

$$`\frac{S<:T\quad T<:S}{\mathsf{Ref}\ S<:\mathsf{Ref}\ T}\;\textsf{S-Ref}`

In the vocabulary of Chapter 24, the content type of a cell occurs both in an output position (read) and in an input position (write). Separate read-only ($`\mathsf{Source}`, covariant) and write-only ($`\mathsf{Sink}`, contravariant) capabilities recover variance (TAPL §15.5; [Chapter 24, §24.6](chapter-24/index.html#ch24-s6)).

## Comparison: two remedies for one problem
%%%
tag := "ch25-s4-comparison"
%%%

:::table +header
*
  * Axis
  * Syntactic value restriction (Definition 25.13)
  * Invariance of $`\mathsf{Ref}\ T` (rule S-Ref, Chapter 24)
*
  * Feature it restrains
  * let-polymorphism (Chapter 23)
  * subtyping / subsumption (Chapter 24)
*
  * How one cell would get two types
  * two instances of one scheme $`\forall X.\mathsf{Ref}\ (X\to X)`
  * an alias typed at a supertype, $`\mathsf{Ref}\ S` used as $`\mathsf{Ref}\ T`
*
  * Counterexample
  * Theorem 25.12, the term $`u`
  * Example 25.14, writing $`\{x=1\}` and then reading $`.y`
*
  * Restriction imposed
  * generalize only syntactic values
  * require $`S<:T` and $`T<:S`
*
  * Invariant it protects
  * each location has one type in $`\Sigma` (Definition 25.4)
  * the same
*
  * Price paid
  * rejects safe non-values (Exercise 25.4(a)); eta-expansion is the workaround
  * loses covariance; split into Source/Sink to regain it
*
  * Immutable analogue
  * values are copied exactly by E-LetV, so generalizing them is safe
  * immutable records and functions keep co/contravariance
:::

Both rows express one lesson of this chapter: _immutability is what licenses flexible typing_. Mutable cells force a single, fixed type per location.

## Scope, counterexamples and the bridge
%%%
tag := "ch25-s4-scope"
%%%

Theorems 25.9–25.10 do not promise termination. The cyclic cell of §25.1 yields a well-typed program that never stops (see Solutions), which is recursion through the store. The theorems do not say that a store determines its store typing (Exercise 25.3). They say nothing about deallocation: with explicit `free`, a location could leave $`\mathrm{dom}(\mu)` while remaining in $`\Sigma`, and Lemma 25.8 would no longer give a defined cell. [Chapter 28](chapter-28/index.html) returns to that problem with linear and ownership types. Freshness is essential: dropping $`l\notin\mathrm{dom}(\mu)` breaks step 3 of the E-RefV case (Exercise 25.2). Finally, the value restriction is a remedy for implicit generalization. [Chapter 26](chapter-26/index.html) makes quantification explicit in System F, where $`\Lambda X.t` is itself a value and the same tension reappears in a cleaner form.

# Exercises
%%%
tag := "ch25-s6"
number := false
%%%

*25.1.* Replace $`\mathsf{let}\ q=r` by $`\mathsf{let}\ q=\mathsf{ref}\ ({!}r)` in Example 25.2. Trace the evaluation from $`\varnothing`, naming the rules of each step. Give the final term and store, and give a store typing after each allocation.

*25.2.* Suppose E-RefV dropped $`l\notin\mathrm{dom}(\mu)` and overwrote an existing cell. (a) Which step of the E-RefV case fails? (b) Give a typed program whose evaluation can reach a stuck term.

*25.3.* Find a store $`\mu` and two different store typings $`\Sigma_1,\Sigma_2` under which $`\mu` is well typed. What does this say about $`\Sigma'` in Theorem 25.10?

*25.4.* Under the value restriction, decide for each term whether $`g` is generalized and whether the term has a type. (a) $`\mathsf{let}\ g=(\lambda z.z)\,(\lambda x.x)\ \mathsf{in}\ \{g\ 0,g\ \mathsf{true}\}`. (b) $`\mathsf{let}\ g=\lambda y.(\lambda z.z)\,(\lambda x.x)\,y\ \mathsf{in}\ \{g\ 0,g\ \mathsf{true}\}`. Is generalizing in (a) unsafe?

*25.5.* Show that contravariance of $`\mathsf{Ref}` is also unsound. Adapt Example 25.14 so that $`\mathsf{Ref}\ T<:\mathsf{Ref}\ S` leads to a stuck projection.

*Further problem.* Show that two choices of fresh location in E-RefV differ only by a renaming of locations that preserves typings.

::::proofExercise
Prove preservation for allocation by E-RefV. Give the extended store typing, type the fresh location, and justify the typing of every cell in the new store.

:::disclosure
Proof outline

Use $`Q(E)` with $`\Sigma` and $`T` quantified. Take $`\Sigma'=(\Sigma,l{:}T_1)`, which is defined because $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`. Type $`l` by T-Loc. Retype the new value and every old cell by store weakening (Lemma 25.6).
:::
::::

# Reading for the Seminar
%%%
tag := "ch25-s7"
number := false
%%%

*Definitions · 10 minutes.* Trace Example 25.2 with one row per location and one column per step, writing a store typing under each column. Type the cyclic cell with T-Loc.

*Joint proof · 30 minutes.* At the board, present the E-RefV case of Theorem 25.10 in eight steps. Mark freshness (step 3) and the two uses of Lemma 25.6 (steps 6–7). Then present E-Assign1 and explain why $`T` is quantified inside $`Q`.

*Review · 20 minutes.* Present Theorem 25.12 (the typing and the run) and Example 25.14. Fill in the comparison table on the board. Use Exercise 25.2 to test the allocation case.

*Facilitator’s hint.* The location _as a term_ has type $`\mathsf{Ref}\ T_1`. The entry $`\Sigma(l)` records only the content type $`T_1`. Progress (Theorem 25.9), the remaining congruence cases, and the corollary are self-study.

# Solutions and Further Reading
%%%
tag := "ch25-s8"
number := false
%%%

*25.1.* The run takes eight steps.

1. E-RefV under E-Let allocates $`l_1\mapsto 0`, with store typing $`(\varnothing,l_1{:}\mathsf{Nat})`.
2. E-LetV gives $`\mathsf{let}\ q=\mathsf{ref}\ ({!}l_1)\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}l_1)`.
3. E-DerefLoc under E-Ref under E-Let gives $`\mathsf{let}\ q=\mathsf{ref}\ 0\ \mathsf{in}\ \ldots`.
4. E-RefV allocates $`l_2\neq l_1` holding $`0`, with store typing $`(\varnothing,l_1{:}\mathsf{Nat},l_2{:}\mathsf{Nat})`.
5. E-LetV gives $`(\lambda y{:}\mathsf{Unit}.{!}l_1)\,(l_2\mathrel{:=}\mathsf{succ}\ 0)`.
6. E-Assign under E-App2 writes $`\mathsf{succ}\ 0` at $`l_2`.
7. E-AppAbs gives $`{!}l_1`.
8. E-DerefLoc gives $`0`.

The final configuration is $`0\mid(\varnothing,l_1\mapsto 0,l_2\mapsto\mathsf{succ}\ 0)`.

*25.2.* (a) Step 3 fails. If $`l\in\mathrm{dom}(\Sigma)`, then every $`\Sigma'\supseteq\Sigma` keeps $`\Sigma'(l)=\Sigma(l)`, so when $`\Sigma(l)\neq T_1`, step 4 fails. (b) Take $`\mathsf{let}\ r=\mathsf{ref}\ 0\ \mathsf{in}\ \mathsf{let}\ q=\mathsf{ref}\ \mathsf{true}\ \mathsf{in}\ \mathsf{succ}\ ({!}r)`. If the second allocation reuses $`l`, the run reaches $`\mathsf{succ}\ \mathsf{true}`.

*25.3.* Take the cyclic store $`\mu=(\varnothing,l\mapsto\lambda y{:}\mathsf{Unit}.({!}l)\,y)` with $`\Sigma_1=(l{:}\mathsf{Unit}\to\mathsf{Unit})` and $`\Sigma_2=(l{:}\mathsf{Unit}\to\mathsf{Nat})`. Under each of them the stored abstraction has exactly the recorded type. So Theorem 25.10 asserts only that a suitable $`\Sigma'` exists; $`\Sigma'` is not a function of $`\mu'`.

*25.4.* (a) The right-hand side is an application, so $`g` is not generalized and the term is ill typed. Generalizing it would be safe, since nothing is allocated; the restriction is conservative. (b) The right-hand side is an abstraction, so $`g{:}\forall X.X\to X`, and the term has type $`\mathsf{Nat}\times\mathsf{Bool}`. Eta-expansion turns the right-hand side into a value.

*25.5.* Let $`p:\mathsf{Ref}\ T` hold $`\{x=0\}`, and use it where $`\mathsf{Ref}\ S` is expected. Then $`({!}p).y` type-checks at $`S`, but the cell has no field $`y`.

*Further problem.* Swap $`l_1` and $`l_2` throughout terms, stores and store typings. Neither location occurs in $`\mathsf{ref}\ v`, $`\mu` or $`\Sigma`, because every location in a typed term or well-typed store lies in $`\mathrm{dom}(\Sigma)`. So the swap fixes the initial configuration and maps one result, together with its store typing, to the other.

*Further reading · Recursion through the store.* The program $`\mathsf{let}\ r=\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y)\ \mathsf{in}\ (r\mathrel{:=}(\lambda y{:}\mathsf{Unit}.({!}r)\,y);\ ({!}r)\ \mathsf{unit})` has type Unit and loops forever. This is "Landin's knot". Safety still holds, because every term on the path is typed and steps.

*Further reading · Polymorphism and references.* TAPL §22.7 surveys the value restriction and its alternatives. [Pierce.](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

# Sources and Formalization
%%%
tag := "ch25-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL), §§13.1–13.5 (references, store typings, progress and preservation), §15.5 (subtyping of references), §22.7 (value restriction). [Source sections](lambda-card/index.html#lambda-sources)

* *Lemma 25.5.* Formulated in this book. Paper proof only ([§25.2](chapter-25/index.html#ch25-s2)).
* *Lemma 25.6.* Corresponds to TAPL §13.5. Paper proof only ([§25.2](chapter-25/index.html#ch25-s2)).
* *Lemma 25.7.* Corresponds to TAPL §13.5. Paper proof only ([§25.2](chapter-25/index.html#ch25-s2)).
* *Lemma 25.8.* Formulated in this book. Paper proof only ([§25.3](chapter-25/index.html#ch25-s3)).
* *Theorem 25.9.* Corresponds to TAPL §13.5. Paper proof only ([§25.3](chapter-25/index.html#ch25-s3)).
* *Theorem 25.10.* Corresponds to TAPL §13.5. Paper proof only ([§25.3](chapter-25/index.html#ch25-s3)); Part 2 Priority-2 Lean target.
* *Corollary 25.11.* Formulated in this book. Paper proof only ([§25.3](chapter-25/index.html#ch25-s3)).
* *Theorem 25.12.* Corresponds to TAPL §22.7. Paper proof only ([§25.4](chapter-25/index.html#ch25-s4)).
