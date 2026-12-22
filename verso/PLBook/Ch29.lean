import PLBook.Disclosure
import PLBook.Lambda.Safety

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Part 2 Epilogue: What Type Safety Says — and Does Not Say" =>
%%%
tag := "ch29"
file := "chapter-29"
%%%

:::chapterGuide
*In this chapter.* Part 2 (Lambda calculus, type systems, control and effects), closing [Chapters 14–28](chapter-14/index.html): binding, evaluation strategies, the CEK machine, safety for Bool/Nat, functions, products and sums, `fix` and recursive types, inference, `let`-polymorphism, subtyping, references, System F, exceptions and CPS, and linear/ownership types.

*Goal.* Restore every hidden premise of the Part 2 safety theorems, derive multi-step safety from progress and preservation once in full (verified in [`Safety.lean`](lean/Safety.html)), run one typed program through both theorems step by step, and list precisely what safety does not guarantee.

*Next.* Each guarantee missing from safety becomes a question of Part 3: termination ([Chapter 30](chapter-30/index.html)), equivalence of implementations ([Chapter 31](chapter-31/index.html)), initial algebras and folds ([Chapter 32](chapter-32/index.html)), domains and PCF ([Chapters 33–34](chapter-33/index.html)), and computational adequacy and full abstraction ([Chapters 35–37](chapter-35/index.html)).
:::

The worked example uses the syntax-directed store language of Chapter 25 with products and sums. This chapter adds a common proof of path safety and a matrix of its premises. The rows compare separate contracts: subsumption, exceptional outcomes, and resource accounting each have their own conditions. Lean 4 checks one of three numbered theorems, the generic path result with instances for Chapters 17 and 19–20; the store results are on paper.

*Lean 4* · [Safety.lean](lean/Safety.html) (1 of 3 numbered theorems checked in Lean: Theorem 29.4 via generic `safety` and `safety_nsteps`, with instantiations for Chapters 17 and 19–20; restated Theorems 29.2–29.3 with stores remain paper proofs; see [Sources and Formalization](chapter-29/index.html#ch29-notes)).

# Motivation: one program, many hidden premises
%%%
tag := "ch29-s0"
%%%

Consider the program

$$`u=\mathsf{case}\ (\mathsf{inr}\ (\mathsf{ref}\ 0)\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat})\ \mathsf{of}\ \mathsf{inl}\ y\Rightarrow\{y,\mathsf{ref}\ y\}\mid\mathsf{inr}\ x\Rightarrow\{{!}x,x\}`

It has type $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`. Started in the empty store, it allocates a cell, selects the right branch, reads the cell and ends at a pair. Type safety says that no such run gets stuck.

Start with an empty store. The first step replaces `ref 0` with a fresh location $`\ell`, adds $`\ell\mapsto 0` to the store, and adds $`\ell{:}\mathsf{Nat}` to its typing. As you read the matrix, ask which rows justify that growth and what each row allows as a final state. In this run the final pair contains the number zero and the location itself.

That sentence hides a great deal. The rows of the safety table behind it were proved in [Chapters 17](chapter-17/index.html), [19](chapter-19/index.html), [20](chapter-20/index.html), [23](chapter-23/index.html) and [25](chapter-25/index.html), each for its own language and each with premises hidden in its notation. Chapter 17 wrote $`\vdash t:T` for a language without variables. Chapters 19 and 20 used the same notation to mean “in the empty context”. Throughout Part 2, $`\vdash t:T` abbreviates $`\varnothing\mid\varnothing\vdash t:T` ([Lambda card, Judgments](lambda-card/index.html#lambda-judgments)). From Chapter 25 the store typing may be nonempty, and progress then also needs a well-typed store. [Chapters 21](chapter-21/index.html), [24](chapter-24/index.html), [27](chapter-27/index.html) and [28](chapter-28/index.html) changed the shape of the theorems themselves: a new value form, a subsumption rule, a third outcome `raise v`, and a resource discipline.

An engineer who has shipped a compiler knows the failure mode. A pass is “proved correct”, and the bug lives in a precondition nobody wrote down: an invariant on the heap, a closedness assumption, a calling convention. This chapter writes every premise back. It does four things:

1. It integrates Chapters 14–28 into one comparison matrix (§29.2).
2. It restates progress, preservation and safety with all premises and proves safety from the other two (§29.3).
3. It runs $`u` through both theorems, step by step, and shows what breaks when a premise is dropped (§29.4).
4. It lists what safety does not say, and maps each gap to Part 3 (§29.5).

# The Part 2 map in one matrix
%%%
tag := "ch29-s1"
%%%

Before restating anything, we place every chapter of Part 2 on one page. The column _Role in safety_ says what the chapter contributes to the final safety argument; the column _Premise it adds_ names what the reader must now carry silently. Note that Row 6 ([Chapter 24](chapter-24/index.html)) studies records, `Top` and subsumption (`T-Sub`) as a standalone extension; Rows 7–8 ([Chapters 25–26](chapter-25/index.html)) return to the syntax-directed system without `Top` or `T-Sub` (the full combination of System F and subtyping is $`F_{<:}`, outside Part 2).

*Table 29.1 (Part 2 safety matrix, Chapters 14–28).*

:::table +header
*
  * Chapter
  * Topic
  * Role in safety
  * Key lemma or theorem
  * Premise it adds
*
  * 14
  * Binding, $`\alpha`-equivalence, capture-avoiding substitution
  * Defines $`[x\mapsto s]t`, used by every β-rule
  * Theorem 14.10; substitution respects $`\alpha`-equivalence
  * Terms are taken up to $`\alpha`-equivalence
*
  * 15
  * CBV vs CBN; untyped confluence
  * Fixes the strategy (CBV) all safety statements refer to
  * Theorems 15.8–15.9, 15.16 (Church–Rosser via parallel reduction)
  * “Steps” means CBV steps
*
  * 16
  * Environments, closures, CEK machine
  * Second operational model; safety is stated for substitution semantics
  * Theorem 16.17 (CEK ↔ CBV substitution on paper; machine well-formedness, progress, and administrative measure checked in [`CEK.lean`](lean/CEK.html))
  * Safety transfers to CEK through Theorem 16.17
*
  * 17
  * Bool and Nat
  * Row 1 of the safety table
  * Canonical forms; Progress; Preservation ([`ArithSafety.lean`](lean/ArithSafety.html))
  * No variables, no store
*
  * 18
  * Weakening, permutation, substitution lemma
  * Supplies the retyping tool for β-steps
  * Theorem 18.11 (substitution preserves typing, [`STLC.lean`](lean/STLC.html))
  * Substituted term is typed in the smaller context
*
  * 19
  * STLC: functions and Unit
  * Row 2
  * Theorem 19.8 (Progress and Preservation, [`STLC.lean`](lean/STLC.html))
  * Empty context in progress
*
  * 20
  * Products, sums, `Empty`, Curry–Howard
  * Row 3
  * Lemmas 20.8–20.9, Theorem 20.10 ([`STLC.lean`](lean/STLC.html))
  * Each new value form adds exclusion cases
*
  * 21
  * General recursion `fix`, recursive types, ADTs
  * Row 4: `fix` and `fold`/`unfold`
  * Theorems 21.6 and 21.13 (preservation via substitution)
  * Termination is now false for typed terms
*
  * 22
  * Constraint typing, unification
  * Inferred types are derivable types
  * Theorems 22.8–22.9 ([`Unify.lean`](lean/Unify.html)); fresh type variables
  * Safety applies to the declarative typing the algorithm is sound for
*
  * 23
  * `let`-polymorphism
  * Row 5: `let`
  * Theorem 23.3 (E-LetV via substitution); Theorem 23.9 (generalization)
  * Typed language vs inference form kept apart
*
  * 24
  * Subtyping and variance (standalone extension)
  * Row 6: records, `Top`, subsumption (`T-Sub`)
  * Lemmas 24.10–24.12; Theorems 24.14–24.15, 24.20 ([`Subtyping.lean`](lean/Subtyping.html))
  * Preservation absorbs smaller types via T-Sub; not combined with Ch. 26
*
  * 25
  * References, store typing, value restriction
  * Row 7: references
  * Lemma 25.6 (store weakening); Theorems 25.9–25.10, 25.12
  * Well-typed store; growing $`\Sigma`; no `Top`/`T-Sub`
*
  * 26
  * System F, existential types
  * Row 8: stated without full proof
  * Lemma 26.11 (type substitution); Theorem 26.12
  * Closed cell types; syntax-directed (excludes `Top`/`T-Sub`)
*
  * 27
  * Exceptions, CPS
  * Row 9: a third outcome
  * Theorems 27.10–27.11; Theorem 27.18 (CPS preserves typing)
  * “Not stuck” now includes uncaught exceptions `raise v`
*
  * 28
  * Linear, affine, and ownership types
  * Row 10: structural rules restricted
  * Lemma 28.14; Theorem 28.15 (type + resource safety)
  * Resource safety requires the extra linear-context invariant
:::

Two reading rules keep the matrix honest.

* *A later row is not a corollary of an earlier one.* Each row needs its own canonical-forms lemma (excluding the new value forms), its own substitution lemma (with new cases), and, from Chapter 25 on, congruence cases that use store weakening.
* *Earlier statements are special cases of later ones.* For the terms of an earlier chapter, taking $`\Sigma=\varnothing` and the empty store, the statements of Chapter 25 read exactly as the earlier ones ([Lambda card C.8](lambda-card/index.html#lambda-c8)).

The pair of theorems that runs through every row is the core comparison of Part 2.

*Table 29.2 (Progress versus preservation).*

:::table +header
*
  * Axis
  * Progress
  * Preservation
*
  * Premise
  * Closed typed term ($`\varnothing\mid\Sigma\vdash t:T`) and well-typed store
  * Typed term in any context (or $`\Gamma=\varnothing` with Ch. 26), well-typed store, and one step
*
  * Conclusion
  * $`t` is a value (or `raise v`, Ch. 27), or $`t\mid\mu` takes a step
  * The result is typed at the same $`T` under some $`\Sigma'\supseteq\Sigma`
*
  * Induction on
  * The typing derivation
  * The typing derivation (or the step derivation)
*
  * Key lemma used
  * Canonical forms
  * Substitution lemma; store weakening
*
  * Role in excluding stuck states
  * Rules out a stuck _current_ configuration
  * Carries the typing to the _next_ configuration
*
  * Fails without
  * Empty context (open terms get stuck)
  * Growing $`\Sigma` (new locations untyped)
:::

# Restated theorems and the proof of safety
%%%
tag := "ch29-s2"
%%%

We restate the theorems for the syntax-directed typed language of [Chapter 25](chapter-25/index.html) (Rows 1–5 and 7 together). Rows 6 and 8–10 change the statement in ways described after the proof.

*Definition 29.1 (Typed configuration).* As for IMP in [A.6](imp-card/index.html#imp-a6), a pair $`t\mid\mu` of a term and a store is a *configuration*. Given a store typing $`\Sigma` (a finite map from locations to types) and a type $`T`, the configuration $`t\mid\mu` is *typed under $`\Sigma` at $`T`* when

$$`\varnothing\mid\Sigma\vdash t:T\quad\text{and}\quad\varnothing\mid\Sigma\vdash\mu,`

where $`\varnothing\mid\Sigma\vdash\mu` means $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)` and $`\varnothing\mid\Sigma\vdash\mu(l):\Sigma(l)` for every $`l\in\mathrm{dom}(\mu)`. We write $`\Sigma\subseteq\Sigma'` when $`\mathrm{dom}(\Sigma)\subseteq\mathrm{dom}(\Sigma')` and $`\Sigma'` agrees with $`\Sigma` on $`\mathrm{dom}(\Sigma)`.

*Theorem 29.2 (Progress, restated from Chapter 25, Theorem 25.9).* For every term $`t`, type $`T` and store typing $`\Sigma`: if $`\varnothing\mid\Sigma\vdash t:T`, then $`t` is a value, or for every store $`\mu` with $`\varnothing\mid\Sigma\vdash\mu` there exist $`t'` and $`\mu'` with $`t\mid\mu\to t'\mid\mu'`.

*Theorem 29.3 (Preservation, restated from Chapter 25, Theorem 25.10).* For all $`\Gamma`, $`\Sigma`, $`\mu`, $`t`, $`t'`, $`\mu'` and $`T`: if $`\Gamma\mid\Sigma\vdash t:T`, $`\Gamma\mid\Sigma\vdash\mu` and $`t\mid\mu\to t'\mid\mu'`, then there exists a store typing $`\Sigma'` with $`\Sigma\subseteq\Sigma'`, $`\Gamma\mid\Sigma'\vdash t':T` and $`\Gamma\mid\Sigma'\vdash\mu'`.

The proofs are those of [Chapter 25](chapter-25/index.html#ch25-s3) (and, row by row, of Chapters 17, 19, 20, 21 and 23). What this chapter proves is how the two combine.

*Theorem 29.4 (Type safety with its invariant).* For all $`\Sigma`, $`\mu`, $`t`, $`t'`, $`\mu'`, $`T` and every $`n\ge 0`: if $`t\mid\mu` is typed under $`\Sigma` at $`T` and $`t\mid\mu\to^{n}t'\mid\mu'`, then

* (a) there exists $`\Sigma'` with $`\Sigma\subseteq\Sigma'` such that $`t'\mid\mu'` is typed under $`\Sigma'` at $`T`; and
* (b) $`t'` is a value, or there exist $`t''`, $`\mu''` with $`t'\mid\mu'\to t''\mid\mu''`.

A program starts with $`\Sigma=\varnothing` and $`\mu=\varnothing`, which is typed whenever $`\vdash t:T`; so every finite run of a typed program avoids stuck configurations.

*Proof strategy.* Induct on the length $`n` of the path, not on the typing derivation: the derivation changes at every step, while the path is the object that grows. A naive induction that fixes $`\Sigma` fails, because the step that allocates (E-RefV) needs a strictly larger store typing. So the store typing must be _existentially_ quantified inside the conclusion; since we split off the _last_ step and keep the start fixed, quantifying $`t',\mu'` inside $`P(n)` suffices. Part (b) then follows from part (a) and progress in one move.

*Proof.* Fix $`T`, $`\Sigma`, $`t`, $`\mu` with $`t\mid\mu` typed under $`\Sigma` at $`T`. Define the induction property on $`n`:

$$`P(n)\;:\;\forall t',\mu'.\ \bigl(t\mid\mu\to^{n}t'\mid\mu'\bigr)\Rightarrow\exists\Sigma'.\ \Sigma\subseteq\Sigma'\ \wedge\ \varnothing\mid\Sigma'\vdash t':T\ \wedge\ \varnothing\mid\Sigma'\vdash\mu'.`

1. *Base case $`P(0)`.* A path of length 0 forces $`t'=t` and $`\mu'=\mu`. Take $`\Sigma'=\Sigma`; then $`\Sigma\subseteq\Sigma` and the typing holds by assumption.
2. *Step case: assume $`P(n)`, show $`P(n+1)`.* The induction hypothesis is $`\mathrm{IH}:\ \forall t_1,\mu_1.\ t\mid\mu\to^{n}t_1\mid\mu_1\Rightarrow\exists\Sigma_1\supseteq\Sigma.\ \varnothing\mid\Sigma_1\vdash t_1:T\wedge\varnothing\mid\Sigma_1\vdash\mu_1`. Let $`t\mid\mu\to^{n+1}t'\mid\mu'`.
3. Split off the last step: there are $`t_1,\mu_1` with $`t\mid\mu\to^{n}t_1\mid\mu_1` and $`t_1\mid\mu_1\to t'\mid\mu'`.
4. By the induction hypothesis, obtain $`\Sigma_1\supseteq\Sigma` with $`\varnothing\mid\Sigma_1\vdash t_1:T` and $`\varnothing\mid\Sigma_1\vdash\mu_1`.
5. Apply Theorem 29.3 with $`\Gamma=\varnothing`, store typing $`\Sigma_1`, and the step of step 3. Obtain $`\Sigma'\supseteq\Sigma_1` with $`\varnothing\mid\Sigma'\vdash t':T` and $`\varnothing\mid\Sigma'\vdash\mu'`.
6. The relation $`\subseteq` on store typings is transitive (agreement on a domain is inherited by a larger domain), so $`\Sigma\subseteq\Sigma_1\subseteq\Sigma'` gives $`\Sigma\subseteq\Sigma'`. This proves $`P(n+1)`.
7. By induction, $`P(n)` holds for all $`n`, which is (a).
8. For (b), take $`\Sigma'` from (a). Since $`\varnothing\mid\Sigma'\vdash t':T`, Theorem 29.2 says $`t'` is a value or, for every $`\Sigma'`-typed store, a step exists. The store $`\mu'` is $`\Sigma'`-typed by (a), so $`t'\mid\mu'\to t''\mid\mu''` for some $`t''`, $`\mu''`. $`\square`

:::disclosure
Lean 4 formalization · `PLBook.Lambda.Safety.safety`

```signature
theorem PLBook.Lambda.Safety.safety
    {Cfg Ty StTy : Type}
    {step : Cfg → Cfg → Prop}
    {typed : StTy → Cfg → Ty → Prop}
    {le : StTy → StTy → Prop}
    {isFinal : Cfg → Prop}
    (le_refl : ∀ a, le a a)
    (le_trans : ∀ a b c, le a b → le b c → le a c)
    (progress : ∀ st c T, typed st c T → isFinal c ∨ ∃ c', step c c')
    (preservation : ∀ st c c' T, typed st c T → step c c' →
        ∃ st', le st st' ∧ typed st' c' T)
    {st : StTy} {c c' : Cfg} {T : Ty}
    (h : typed st c T) (hs : PLBook.Lambda.Safety.Steps step c c') :
    (∃ st', le st st' ∧ typed st' c' T) ∧ (isFinal c' ∨ ∃ c'', step c' c'')
```

`Safety.lean` proves both the reflexive-transitive version `safety` and the path-length version `safety_nsteps` matching steps 1–8 above, and instantiates `safety` directly on Chapter 17 (`arith_safety_from_generic`) and Chapters 19–20 (`stlc_safety_from_generic`). [View full proof in Safety.lean](lean/Safety.html#safety)
:::

_Where each premise was hidden._ The proof above uses four premises. Each was invisible in some earlier chapter’s notation.

* *The empty context.* Chapter 17 had no variables; Chapters 19 and 20 wrote $`\vdash t:T` for $`\varnothing\vdash t:T`. A term typed in the empty context is closed ([Chapter 18, Lemma 18.4 and Corollary 18.5](chapter-18/index.html#ch18-s1)). Only the T-Var case of progress needs the premise to conclude; the other cases pass it to premises with the same context and use it to apply canonical forms, which are stated for the empty context. Without it, progress fails at the right branch of $`u`: $`x{:}\mathsf{Ref}\ \mathsf{Nat}\mid\varnothing\vdash\{{!}x,x\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`, yet $`\{{!}x,x\}` is neither a value nor able to step. Preservation holds in every context, but step 5 of the proof uses only $`\Gamma=\varnothing`.
* *A well-typed store.* Before Chapter 25 there was no store: read $`\Sigma=\mu=\varnothing`. Progress uses $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)` for T-Deref and T-Assign; preservation uses the premise for E-RefV, E-DerefLoc and E-Assign. Without it, a typed term gets stuck (Example 29.6).
* *A growing store typing.* Only E-RefV enlarges $`\Sigma`, but that one rule forces the existential in $`P(n)`. If $`\Sigma'=\Sigma` were demanded, preservation would fail at the first step of $`u`: the new term contains a location, and the empty store typing gives it no type.
* *The language of the chapter.* A row that adds value forms adds exclusion cases to every canonical-forms lemma ([Chapter 19, Lemma 19.7(c)](chapter-19/index.html#ch19-s2); [Chapter 20, Lemma 20.8(c)](chapter-20/index.html#ch20-s3); [Chapter 25, Lemma 25.8(b)](chapter-25/index.html#ch25-s3)). A row that adds typing rules adds cases to the substitution lemma ([Chapter 20, Lemma 20.9](chapter-20/index.html#ch20-s3); [Chapter 23, §23.1](chapter-23/index.html#ch23-s1); [Chapter 25, §25.3](chapter-25/index.html#ch25-s3)). From Chapter 25 the substitution lemma carries a store typing.

_How the other rows change the statement._ The proof of Theorem 29.4 never inspects a typing rule; it uses only the _shape_ of Theorems 29.2–29.3 (as formalized in [`Safety.lean`](lean/Safety.html)). So each extension of Part 2 is safe exactly when it re-establishes that shape, possibly modified:

* *Row 4 (`fix` and recursive types, [Chapter 21](chapter-21/index.html)).* Same shape. E-FixBeta, $`\mathsf{fix}\,(\lambda f{:}T.t)\to[f\mapsto\mathsf{fix}\,(\lambda f{:}T.t)]t`, is retyped by the substitution lemma. Iso-recursive `fold`/`unfold` add a canonical form for $`\mu X.T` (a `fold` of a value).
* *Row 6 (subtyping, [Chapter 24](chapter-24/index.html)).* Same shape, studied as a standalone extension without `Ref` or System F: inversion must look through T-Sub (so a value of a subtype of $`T_1\to T_2` is still an abstraction), and preservation lifts any smaller result type $`S<:T` back to $`T` via T-Sub.
* *Row 8 (System F, [Chapter 26](chapter-26/index.html)).* Same shape in the syntax-directed system (excluding `Top` and T-Sub), with $`\Gamma=\varnothing` in preservation and the type substitution lemma ([Lemma 26.11](chapter-26/index.html#ch26-s3)); the new cases of the term substitution lemma are not proved in this book, so this row rests on statements only ([Theorem 26.12](chapter-26/index.html#ch26-s3)).
* *Row 9 (exceptions, [Chapter 27](chapter-27/index.html)).* Progress gains a third outcome: $`t` is a value, is $`\mathsf{raise}\ v`, or steps ([Theorem 27.10](chapter-27/index.html#ch27-s4)). Part (b) of Theorem 29.4 changes accordingly (`isFinal` in `Safety.lean` now includes both values and uncaught exceptions); an uncaught exception is a _defined_ final state, not a stuck one.
* *Row 10 (linear and ownership types, [Chapter 28](chapter-28/index.html)).* Progress and preservation keep their shape, while the meaningful guarantee (every linear variable is consumed once per branch choice, [Lemma 28.14](chapter-28/index.html#ch28-s5) and [Theorem 28.15](chapter-28/index.html#ch28-s5)) is an _additional_ invariant carried along the path in the same way as $`\Sigma'` in $`P(n)`.

# One program, two steps
%%%
tag := "ch29-s3"
%%%

Now we run $`u` through the theorems by hand. The typing derivation $`D_0` of $`\varnothing\mid\varnothing\vdash u:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}` ends with T-Case. Its premises are:

* (i) $`\varnothing\mid\varnothing\vdash\mathsf{inr}\ (\mathsf{ref}\ 0)\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}:\mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}`, by T-Inr above T-Ref above T-Zero;
* (ii) $`y{:}\mathsf{Nat}\mid\varnothing\vdash\{y,\mathsf{ref}\ y\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`, by T-Pair from T-Var and T-Ref;
* (iii) $`x{:}\mathsf{Ref}\ \mathsf{Nat}\mid\varnothing\vdash\{{!}x,x\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`, by T-Pair from T-Deref and T-Var.

Let $`l` be a location, $`\mu_1=(\varnothing,l\mapsto 0)`, $`\Sigma_1=(\varnothing,l{:}\mathsf{Nat})`, and let $`u'` be $`u` with $`\mathsf{ref}\ 0` replaced by $`l`. The run uses Row 3 (products and sums) inside the language of Chapter 25. For a fixed $`\Sigma`, Row 3 consists of three entries:

* *Canonical forms.* For every value $`v`: if $`\varnothing\mid\Sigma\vdash v:T_1\times T_2`, then $`v=\{v_1,v_2\}` for values $`v_1,v_2`; if $`\varnothing\mid\Sigma\vdash v:T_1+T_2`, then $`v` is $`\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2` or $`\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2` for a value $`v_1` or $`v_2`. The proof excludes every other value form, locations by [Chapter 25, Lemma 25.8(b)](chapter-25/index.html#ch25-s3).
* *Progress.* If $`D` derives $`\varnothing\mid\Sigma\vdash t:T` ending in T-Pair, T-Proj1, T-Proj2, T-Inl, T-Inr or T-Case, $`\varnothing\mid\Sigma\vdash\mu`, and progress holds for the premises of $`D` whose context is empty, then $`t` is a value or $`t\mid\mu` steps.
* *Preservation.* E-PairBeta1/2 and E-CaseInl/Inr keep the store and take $`\Sigma'=\Sigma`, the latter two using the substitution lemma with $`\Sigma`. A congruence rule takes $`\Sigma'`, $`\mu'` from the induction hypothesis for its premise and retypes the other immediate subterms under $`\Sigma'` by store weakening ([Chapter 25, Lemma 25.6](chapter-25/index.html#ch25-s2)).

*Example 29.5 (The first two steps of $`u`).* We show that $`u\mid\varnothing` takes two steps and that after each step the configuration is typed at $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}` under a store typing extending the previous one. Start with $`\Sigma_0=\varnothing`, $`\mu_0=\varnothing`; this store is well typed since both domains are empty. Table 29.3 tracks term, store, and store typing.

*Table 29.3 (First two steps of $`u\mid\varnothing`).*

:::table +header
*
  * Step
  * Term
  * Store
  * Store typing
*
  * 0
  * $`u`
  * $`\mu_0=\varnothing`
  * $`\Sigma_0=\varnothing`
*
  * 1
  * $`u'`
  * $`\mu_1=(l\mapsto 0)`
  * $`\Sigma_1=(l{:}\mathsf{Nat})`
*
  * 2
  * $`\{{!}l,l\}`
  * $`\mu_1`
  * $`\Sigma_1`
:::

1. *Progress at $`u`* (Row 3, T-Case). The context of $`D_0` is empty and $`\varnothing\mid\Sigma_0\vdash\mu_0`. The scrutinee of $`u` is not a value, since $`\mathsf{ref}\ 0` is not. Apply progress to (i), whose context is empty; T-Inr passes to $`\varnothing\mid\Sigma_0\vdash\mathsf{ref}\ 0:\mathsf{Ref}\ \mathsf{Nat}`. By Row 7, T-Ref: $`0` is a value and $`l\notin\mathrm{dom}(\mu_0)`, so E-RefV gives $`\mathsf{ref}\ 0\mid\mu_0\to l\mid\mu_1`. E-Inr and E-Case lift this to $`u\mid\mu_0\to u'\mid\mu_1`.
2. *Preservation of step 1, innermost rule* (Row 7, E-RefV). Since $`l\notin\mathrm{dom}(\mu_0)=\mathrm{dom}(\Sigma_0)`, the extension $`\Sigma_1=(\Sigma_0,l{:}\mathsf{Nat})` is defined and $`\Sigma_0\subseteq\Sigma_1`. T-Loc gives $`\varnothing\mid\Sigma_1\vdash l:\mathsf{Ref}\ \mathsf{Nat}`. Store weakening (Lemma 25.6) types the stored $`0` under $`\Sigma_1`, so $`\varnothing\mid\Sigma_1\vdash\mu_1`.
3. *Preservation of step 1, congruence rules* (Row 3, E-Inr and E-Case). Both take $`\Sigma_1` from step 2. T-Inr types $`\mathsf{inr}\ l\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}` under $`\Sigma_1`; store weakening retypes (ii) and (iii) under $`\Sigma_1`; T-Case gives $`\varnothing\mid\Sigma_1\vdash u':\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`.
4. *Progress at $`u'`* (Row 3, T-Case). Now $`\Sigma=\Sigma_1` and $`\varnothing\mid\Sigma_1\vdash\mu_1` by step 2. The scrutinee is a value of type $`\mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}`, so canonical forms make it an injection of a value. E-CaseInr gives $`u'\mid\mu_1\to[x\mapsto l]\{{!}x,x\}\mid\mu_1`, and $`[x\mapsto l]\{{!}x,x\}=\{{!}l,l\}` (no capture is possible, since $`l` has no free variables; [Chapter 14](chapter-14/index.html)).
5. *Preservation of step 2* (Row 3, E-CaseInr). Inversion of T-Case and T-Inr ([Chapter 20, Lemma 20.6(d), then 20.6(c)](chapter-20/index.html#ch20-s2)), read with $`\Sigma_1` and applied to step 3, gives $`\varnothing\mid\Sigma_1\vdash l:\mathsf{Ref}\ \mathsf{Nat}` and $`x{:}\mathsf{Ref}\ \mathsf{Nat}\mid\Sigma_1\vdash\{{!}x,x\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`. The substitution lemma ([Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3)) with $`\Sigma_1` gives $`\varnothing\mid\Sigma_1\vdash\{{!}l,l\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`. The store is unchanged, so $`\Sigma_1` remains the store typing.
6. *Premises used.* Empty context: steps 1 and 4 (progress is applied to (i), never to (ii) or (iii)). Well-typed store: step 2, where $`\mathrm{dom}(\mu_0)=\mathrm{dom}(\Sigma_0)` makes $`\Sigma_1` defined. Growth $`\Sigma_0\subseteq\Sigma_1` and store weakening: steps 2–3. Canonical forms under $`\Sigma_1\ne\varnothing`: step 4. Substitution with a store typing: step 5.

The run ends with $`\{{!}l,l\}\mid\mu_1\to\{0,l\}\mid\mu_1` by E-Pair1 above E-DerefLoc (Exercise 29.1). Progress there needs a cell at $`l`, and the well-typed store supplies $`l\in\mathrm{dom}(\Sigma_1)=\mathrm{dom}(\mu_1)`.

*Example 29.6 (Dropping the well-typed store).* Start $`u'` in the empty store. Still $`\varnothing\mid\Sigma_1\vdash u':\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`, but $`\varnothing` is not well typed under $`\Sigma_1`, because $`\mathrm{dom}(\varnothing)\ne\{l\}`. E-CaseInr gives $`\{{!}l,l\}\mid\varnothing`. This configuration is not a value and has no step: E-Pair1 needs a step of $`{!}l`, which E-DerefLoc provides only when $`l` has a cell, and E-Pair2 needs $`{!}l` to be a value. So the conclusion of Theorem 29.2 fails when only its store premise is removed. In engineering terms: the type checker vouched for the code, but the heap did not match the type environment the code was checked against.

# Scope: what type safety does not say
%%%
tag := "ch29-s4"
%%%

Theorem 29.4 speaks about every _finite_ path from a typed configuration. Each configuration on the path is typed at $`T` under some store typing, and the last is a value or takes a step. If the path ends at a value $`v`, then $`\varnothing\mid\Sigma'\vdash v:T` and canonical forms give the shape of $`v`. The run of $`u` ends at $`\{0,l\}`: a pair (Row 3) of a numeric value (Row 1) and a location with $`\Sigma_1(l)=\mathsf{Nat}` (Row 7). Safety says nothing more. Each gap below is a counterexample to a stronger reading, and each points into Part 3.

*Example 29.7 (A typed program that never stops).* Let

$$`p=\mathsf{let}\ r=\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y)\ \mathsf{in}\ (r\mathrel{:=}(\lambda y{:}\mathsf{Unit}.({!}r)\,y);\ ({!}r)\ \mathsf{unit}).`

Then $`\vdash p:\mathsf{Unit}`, and the path from $`p\mid\varnothing` never ends (Landin’s knot: the store ties a recursive loop without `fix`). Every configuration after the first step is typed under $`\Sigma_p=(\varnothing,l{:}\mathsf{Unit}\to\mathsf{Unit})`, and each one steps, so safety is not contradicted. (The computation is in the Further problem.)

* *Termination.* Safety rules out a stuck endpoint for every finite prefix; an infinite run satisfies that at every prefix. Example 29.7 does it with references; $`\mathsf{fix}\,(\lambda f{:}\mathsf{Unit}\to\mathsf{Unit}.f)\ \mathsf{unit}` does it with [Chapter 21](chapter-21/index.html). For the pure STLC of Chapters 19–20, without `fix` and without references, every closed typed term does reach a value—but that is a _different theorem_, strong normalization, and its proof cannot be a plain induction on typing derivations: the β-case substitutes into a body whose normalization the hypothesis does not cover. [Chapter 30](chapter-30/index.html) proves it by induction on types using unary logical relations.
* *Which value, and whether two programs are interchangeable.* E-RefV may choose any fresh location, so $`u` may also end at $`\{0,l'\}` with $`l'\ne l`; the results differ by a renaming of locations ([Chapter 25, Further problem](chapter-25/index.html#ch25-s6)). Safety says nothing about uniqueness or about when two programs behave the same in every context. That is a _binary_ question, answered by [Chapter 31](chapter-31/index.html): two counter implementations hidden behind an existential type ([Chapter 26](chapter-26/index.html)) are related by a binary logical relation and cannot be distinguished by any client.
* *Untyped terms.* Safety assumes a typing. Without one a term may get stuck, as $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` does ([Chapter 17, §17.2](chapter-17/index.html#ch17-s1)), or may run well: $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{false}` has no type yet steps to $`0` ([Chapter 17, Exercise 17.3](chapter-17/index.html#ch17-exercises)). The type system is sound, not complete, with respect to “does not get stuck”.
* *The inference form.* Theorems 29.2–29.3 concern the explicitly typed language, where T-Let generalizes nothing. Without the value restriction the inference form is not safe ([Chapter 25, Theorem 25.12](chapter-25/index.html#ch25-s4)). With it, this book does not prove the inference form safe; [Chapter 22](chapter-22/index.html) proves only that unification is sound and complete for declarative constraint typing.
* *Other machines.* Safety is stated for the substitution semantics. For the untyped CBV core, [Chapter 16, Theorem 16.17](chapter-16/index.html#ch16-s6) (whose machine well-formedness, progress, and administrative-measure steps are checked in [`CEK.lean`](lean/CEK.html), while unloading and CBV equivalence are paper proofs) proves that the CEK machine agrees with CBV substitution, transferring safety from substitution to the machine for closed programs; extending the machine with stores or handlers requires extending that correspondence as well.
* *Resources.* For [Chapter 28](chapter-28/index.html), “not stuck” does not by itself mean “no use after free”; the linear-context resource invariant must be carried separately.
* *Meaning.* Safety is a purely syntactic fact about steps. It never says what a term of type $`\mathsf{Nat}\to\mathsf{Nat}` _denotes_. Part 1 answered this question for IMP by least fixed points ([Chapters 7–9](chapter-07/index.html)); for higher-order recursive programs Part 3 supplies initial algebras for data ([Chapter 32](chapter-32/index.html)), Scott domains and fixed-point induction for recursion ([Chapter 33](chapter-33/index.html)), a language to interpret (PCF, [Chapter 34](chapter-34/index.html)), and the theorem that meaning and execution agree on observable results—computational adequacy ([Chapters 35–36](chapter-35/index.html))—with full abstraction as the limit ([Chapter 37](chapter-37/index.html)).

*Table 29.4 (Gaps in type safety and where Part 3 answers them).*

:::table +header
*
  * Gap in safety
  * Counterexample here
  * Part 3 answer
  * Technique
*
  * Termination
  * Example 29.7; `fix` ([Ch. 21](chapter-21/index.html))
  * [Ch. 30](chapter-30/index.html): strong normalization
  * Unary logical relation
*
  * Equivalence of programs
  * $`\{0,l\}` vs $`\{0,l'\}`
  * [Ch. 31](chapter-31/index.html): representation independence
  * Binary logical relation
*
  * Meaning of data
  * —
  * [Ch. 32](chapter-32/index.html): initial algebras, fold
  * Uniqueness of homomorphisms
*
  * Meaning of recursion
  * `fix`, Landin’s knot
  * [Ch. 33–34](chapter-33/index.html): domains, PCF
  * Scott induction
*
  * Meaning vs execution
  * —
  * [Ch. 35–37](chapter-35/index.html): adequacy, full abstraction
  * Formal approximation relation
:::

Table 29.5 previews the two kinds of logical relation so that the reader enters Part 3 knowing why arity separates termination from equivalence.

*Table 29.5 (Unary versus binary logical relations).*

:::table +header
*
  * Axis
  * Unary logical relation ([Ch. 30](chapter-30/index.html))
  * Binary logical relation ([Ch. 31](chapter-31/index.html))
*
  * Arity
  * One term: $`t\in\mathcal{R}_T`
  * Two terms: $`(t_1,t_2)\in\mathcal{R}_T`
*
  * Defined by
  * Structural recursion on the type $`T`
  * Structural recursion on the type $`T`
*
  * Target property
  * Strong normalization
  * Representation independence / equivalence
*
  * Gap of safety it fills
  * Termination
  * “Which value”, interchangeability
:::

Finally, Table 29.6 places Parts 1–3 into the book’s semantic triad.

*Table 29.6 (The three branches of semantics across Parts 1–3).*

:::table +header
*
  * Axis
  * Operational
  * Denotational
  * Axiomatic
*
  * Key question
  * How does it run?
  * What does it mean?
  * What does it satisfy?
*
  * Part 1 (IMP)
  * [Ch. 2–6](chapter-02/index.html)
  * [Ch. 7–9](chapter-07/index.html)
  * [Ch. 10–12](chapter-10/index.html)
*
  * Part 2 ($`\lambda`)
  * [Ch. 15–16](chapter-15/index.html), safety (this chapter)
  * — (deferred)
  * Types as lightweight specifications
*
  * Part 3
  * PCF evaluation ([Ch. 34](chapter-34/index.html))
  * Domains and adequacy ([Ch. 33–37](chapter-33/index.html))
  * —
:::

Part 2 was almost entirely operational. Part 3 returns to meaning.

# Exercises
%%%
tag := "ch29-s5"
number := false
%%%

*29.1.* Take the third step of $`u`, from $`\{{!}l,l\}\mid\mu_1`. Name the entries of Rows 3 and 7 that progress and preservation use, give the store typing after the step, and check the final value against the canonical forms of its type.

*29.2.* Let $`\mu=(\varnothing,l\mapsto\mathsf{true})`. Is $`\mu` well typed under $`\Sigma_1`? Run $`u'\mid\mu` to a value. Does the run get stuck? Does the final value have type $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}` under some store typing?

*29.3.* In the proof of Theorem 29.4, replace $`P(n)` by the version with $`\Sigma'=\Sigma`. Point to the exact step of the proof that fails and to the step of Example 29.5 that witnesses the failure.

*29.4.* Rewrite Theorem 29.4(b) for the language of [Chapter 27](chapter-27/index.html) (exceptions). Which step of the proof changes, and why does nothing else?

*Further problem.* For $`p` of Example 29.7, show $`\vdash p:\mathsf{Unit}`, show that the path from $`p\mid\varnothing` never ends, give one store typing under which every configuration after the first step is typed, and explain why this does not contradict safety.

::::proofExercise
(a) Apply Row 3 of the safety table to the first two steps of $`u` in Example 29.5: for each step, establish progress and preservation and identify the premises you used. (b) Prove Theorem 29.4(a) directly by induction on the derivation of $`t\mid\mu\to^{*}t'\mid\mu'` (reflexivity and “one step then the rest”, matching `safety_invariant` in [`Safety.lean`](lean/Safety.html#safety_invariant)) instead of on the length $`n`.

:::disclosure
Proof outline

Part (a): no induction; apply each entry of the safety table in three moves—check its premises, name the rule that steps or the lemma that retypes, and read off the next term, store and store typing. Part (b): splitting off the _first_ step changes the starting configuration, so the induction property must quantify over the starting $`\Sigma` (as in `safety_invariant`): $`Q(t\mid\mu\to^{*}t'\mid\mu')\coloneqq\forall\Sigma.\ t\mid\mu\text{ typed under }\Sigma\Rightarrow\exists\Sigma'\supseteq\Sigma.\ t'\mid\mu'\text{ typed under }\Sigma'`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch29-s6"
number := false
%%%

*Definitions · 10 minutes.* Write Theorems 29.2–29.3 and Definition 29.1. Underline the premises: a typing, the empty context, a well-typed store, a growing store typing. For each, name the chapter whose notation hid it. Point at Table 29.1 and place Chapters 16, 21, 24, 27, 28.

*Joint proof · 30 minutes.* The presenter proves Theorem 29.4 on the board (steps 1–8, with $`P(n)` and the induction hypothesis written out), then runs $`u` through Example 29.5 with three columns: term, store, store typing. Participants name the row and entry at each step. On the board: the step case of Theorem 29.4 and steps 1–3 of Example 29.5. Self-study: steps 4–6 and Exercise 29.1.

*Proof review · 20 minutes.* For each premise, give the example that fails without it (Example 29.6, Exercise 29.3). Close with Example 29.7 and Table 29.4: which Part 3 chapter answers which gap.

*Facilitator’s hint.* Ask three questions at every step: which row, which entry, which store typing.

# Solutions and Further Reading
%%%
tag := "ch29-s7"
number := false
%%%

*29.1.* Progress, Row 3, T-Pair: the first component $`{!}l` is not a value. Row 7, T-Deref: $`l` is a value of type $`\mathsf{Ref}\ \mathsf{Nat}` under $`\Sigma_1`, so it is a location with $`\Sigma_1(l)=\mathsf{Nat}`, and $`l\in\mathrm{dom}(\mu_1)` since $`\mu_1` is well typed. E-DerefLoc gives $`{!}l\mid\mu_1\to 0\mid\mu_1`; E-Pair1 lifts it to $`\{0,l\}\mid\mu_1`. Preservation: E-DerefLoc takes $`\Sigma'=\Sigma_1`, and $`\mu_1(l)=0` has type $`\Sigma_1(l)=\mathsf{Nat}` because $`\mu_1` is well typed. E-Pair1 takes $`\Sigma_1` from its premise and retypes $`l` by store weakening, trivially. T-Pair gives $`\varnothing\mid\Sigma_1\vdash\{0,l\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`. The value is a pair of values (Row 3) of a numeric value (Row 1) and a location with $`\Sigma_1(l)=\mathsf{Nat}` (Row 7).

*29.2.* No: $`\mathsf{true}` does not have type $`\Sigma_1(l)=\mathsf{Nat}`. E-CaseInr gives $`\{{!}l,l\}\mid\mu`, and E-Pair1 above E-DerefLoc gives $`\{\mathsf{true},l\}\mid\mu`, a value. The run does not get stuck, but no store typing gives $`\{\mathsf{true},l\}` the type $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`, since T-Pair would need $`\mathsf{true}:\mathsf{Nat}`. Part (a) of Theorem 29.4 fails at the end. Safety needs the well-typed store for its typing conclusion, not only for the absence of stuck configurations.

*29.3.* Step 5 fails: Theorem 29.3 provides only some $`\Sigma'\supseteq\Sigma_1`, not $`\Sigma_1` itself. Witness: step 2 of Example 29.5, where $`l` must be added to type $`u'`.

*29.4.* (b) becomes: $`t'` is a value, or $`t'=\mathsf{raise}\ v` for a value $`v`, or $`t'\mid\mu'` steps. Only step 8 changes, since it is the only step that uses the conclusion of progress; steps 1–7 use preservation, whose shape is unchanged. (In [`Safety.lean`](lean/Safety.html#safety), this corresponds to instantiating `isFinal` with values or uncaught exceptions.)

*Further problem.* Let $`\Sigma_p=(\varnothing,l{:}\mathsf{Unit}\to\mathsf{Unit})`. T-Abs and T-Ref give $`\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y):\mathsf{Ref}\ (\mathsf{Unit}\to\mathsf{Unit})`. With $`r` of that type in the context, T-Assign, T-Deref, T-App and sequencing give the body type Unit, and T-Let gives $`\vdash p:\mathsf{Unit}`. Steps: E-RefV under E-Let allocates $`l`; E-LetV substitutes $`l` for $`r`; E-Assign under E-App2 (by the [C.3](lambda-card/index.html#lambda-c3) desugaring of sequencing) stores $`\lambda y{:}\mathsf{Unit}.({!}l)\,y` at $`l`; E-AppAbs discards $`\mathsf{unit}`, leaving $`({!}l)\ \mathsf{unit}`; E-DerefLoc under E-App1 gives $`(\lambda y{:}\mathsf{Unit}.({!}l)\,y)\ \mathsf{unit}`; E-AppAbs gives $`({!}l)\ \mathsf{unit}` again with the same store. The last two steps repeat forever. Every configuration after the first step is typed under $`\Sigma_p` ([Chapter 25, §25.1](chapter-25/index.html#ch25-s1) types the stored abstraction). Safety asks only that each configuration on a finite path be typed and be a value or step, and each one steps.

*Further reading.* Robin Milner stated the slogan “well-typed programs cannot go wrong” in “A Theory of Type Polymorphism in Programming”, _Journal of Computer and System Sciences_ 17(3), 1978. Andrew Wright and Matthias Felleisen, “A Syntactic Approach to Type Soundness”, _Information and Computation_ 115(1), 1994, proved type soundness syntactically from facts about single reduction steps; progress and preservation are a form of that method. TAPL §8.3 presents safety as progress plus preservation, §13.5 extends it to references, and §12.1 proves normalization for functions. [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

# Sources and Formalization
%%%
tag := "ch29-notes"
number := false
%%%

No new external source. Each restated theorem keeps the source and proof status of its chapter: TAPL §8.3 for Chapter 17, §9.3 for Chapters 19 and 20, §13.5 for Chapter 25. Theorem 29.4 is formulated in this book from [safety table C.8](lambda-card/index.html#lambda-c8). [Source sections](lambda-card/index.html#lambda-sources) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Theorem 29.2 (Progress).* Restated from [Chapter 25, Theorem 25.9](chapter-25/index.html#ch25-notes). Paper proof only.
* *Theorem 29.3 (Preservation).* Restated from [Chapter 25, Theorem 25.10](chapter-25/index.html#ch25-notes). Paper proof only.
* *Theorem 29.4 (Type safety with its invariant).* Lean: [`safety_invariant`](lean/Safety.html#safety_invariant), [`safety_invariant_nsteps`](lean/Safety.html#safety_invariant_nsteps), [`safety`](lean/Safety.html#safety), [`safety_nsteps`](lean/Safety.html#safety_nsteps), with instantiations [`arith_safety_from_generic`](lean/Safety.html#arith_safety_from_generic) (Chapter 17) and [`stlc_safety_from_generic`](lean/Safety.html#stlc_safety_from_generic) (Chapters 19–20) ([§29.3](chapter-29/index.html#ch29-s2); earlier store-specific corollary in [Chapter 25, Corollary 25.11](chapter-25/index.html#ch25-s3)).

Lean module: [PLBook/Lambda/Safety.lean](lean/Safety.html). Part 2 also checks [`CEK.lean`](lean/CEK.html) (Chapter 16), [`ArithSafety.lean`](lean/ArithSafety.html) (Chapter 17), [`STLC.lean`](lean/STLC.html) (Chapters 18–20), [`Unify.lean`](lean/Unify.html) (Chapter 22), and [`Subtyping.lean`](lean/Subtyping.html) (Chapter 24); store-typed progress and preservation (Theorems 29.2–29.3) remain paper proofs.
