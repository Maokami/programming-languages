import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 2 Introduction" =>
%%%
tag := "part-2"
file := "part-2"
number := false
%%%

:::chapterGuide
*In this part.* Part 2 ([Chapters 14–29](chapter-14/index.html)): call-by-value lambda calculus as a fixed core, grown with types, general recursion and recursive types, type inference and polymorphism, subtyping, mutable state, type abstraction, non-local control, and linear/ownership types.

*From Part 1.* [Part 1](part-1/index.html) gave IMP operational, denotational and axiomatic semantics. Every IMP command runs without static checks; its only failure mode is non-termination.

*Next.* Begin in [Chapter 14](chapter-14/index.html) with binding and substitution, then follow the chapter map below (Table II.4, with six Lean 4 modules from [`CEK.lean`](lean/CEK.html) through [`Safety.lean`](lean/Safety.html)). [Chapter 29](chapter-29/index.html) closes Part 2 and hands over to [Part 3](part-3/index.html).
:::

The starting language is the call-by-value lambda calculus. The arithmetic model isolates safety, then functions and data add new typing and evaluation rules. Each later chapter states its own base and exclusions: the safety matrix compares proof obligations across languages, including standalone subtyping and linear calculi. The Lean 4 modules check selected results such as CEK properties, core type safety, unification, and subtyping equivalence. The chapter map marks where the argument continues on paper.

# II.1 Why a new language and the three central questions
%%%
tag := "part-2-s1"
number := false
%%%

IMP has no functions that take functions, no values that are code, and no way to reject a program before it runs. Compiler, systems and hardware engineers face a richer world every day: a C++ lambda captures variables, a Rust closure moves ownership of a buffer, an OCaml function is rejected because `1 + true` fails type checking, a Java method accepts a `Cat` where an `Animal` is expected, and a C program crashes on a bad dereference. To study these phenomena we switch to the smallest language in which _functions are values_ and a _static judgment_ (a type) predicts dynamic behavior: the call-by-value lambda calculus. Part 2 answers three questions:

1. *How does a term compute?* How does parameter substitution avoid variable capture ([Chapter 14](chapter-14/index.html)), how do call by value, call by name and full beta-reduction relate ([Chapter 15](chapter-15/index.html)), and how does an environment-based abstract machine (CEK) match substitution ([Chapter 16](chapter-16/index.html))?
2. *What does a type promise?* If a closed term $`t` has type $`T` ($`\vdash t:T`), evaluation never reaches a _stuck_ term (a normal form that is not a value). That slogan—“well-typed programs do not go wrong”—becomes two theorems: _progress_ and _preservation_ ([Chapters 17–20](chapter-17/index.html)).
3. *How far does that promise survive extension?* Does safety hold when we add general recursion and recursive types ([Chapter 21](chapter-21/index.html)), type inference and polymorphism ([Chapters 22–23](chapter-22/index.html)), subtyping and variance ([Chapter 24](chapter-24/index.html)), mutable references ([Chapter 25](chapter-25/index.html)), System F and existential types ([Chapter 26](chapter-26/index.html)), exceptions and CPS ([Chapter 27](chapter-27/index.html)), and linear and ownership types ([Chapter 28](chapter-28/index.html))? Where it fails, what restriction (such as the value restriction, invariance of `Ref T`, or context splitting) restores it?

# II.2 A worked example before the definitions
%%%
tag := "part-2-s2"
number := false
%%%

Consider $`t = (\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0))\ (\lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x)` using the forms of [Lambda Card C.3](lambda-card/index.html#lambda-c3), and abbreviate $`\Gamma = f{:}\mathsf{Nat}\to\mathsf{Nat}` and $`s = \lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x`.

Under $`\Gamma`, we derive $`\Gamma\vdash 0:\mathsf{Nat}` (T-Zero) and $`\Gamma\vdash f\,(f\,0):\mathsf{Nat}` (T-Var, T-App), giving $`\vdash \lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0):(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}` (T-Abs). Together with $`\vdash s:\mathsf{Nat}\to\mathsf{Nat}` (T-Succ, T-Abs), T-App yields $`\vdash t:\mathsf{Nat}`. Under call by value, evaluation proceeds as in Table II.1:

*Table II.1 (Worked CBV trace of $`t`, every intermediate term having type $`\mathsf{Nat}`).*

:::table +header
*
  * Step
  * Term
  * Rule
*
  * 0
  * $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0))\ s`
  * —
*
  * 1
  * $`s\,(s\,0)`
  * E-AppAbs (argument $`s` is a value)
*
  * 2
  * $`s\,(\mathsf{succ}\ 0)`
  * E-App2, inside it E-AppAbs
*
  * 3
  * $`\mathsf{succ}\ (\mathsf{succ}\ 0)`
  * E-AppAbs (argument is a numeric value)
:::

Every intermediate term has type $`\mathsf{Nat}` and the run ends in a value, whereas the untypable term $`\mathsf{succ}\ \mathsf{true}` is stuck and rejected by T-Succ. Notice also step 1: replacing $`f` by $`s` inside the body could capture variables if done naively, which is why Part 2 begins with binding and substitution in [Chapter 14](chapter-14/index.html).

# II.3 Target language, reference card, and two contrasts
%%%
tag := "part-2-s3"
number := false
%%%

All grammars, judgments and rule names of Part 2 live on the [Lambda Language Card](lambda-card/index.html) ([C.1](lambda-card/index.html#lambda-c1)–[C.9](lambda-card/index.html#lambda-c9)), following Pierce’s _Types and Programming Languages_. The judgments stay fixed throughout: one step $`t\to t'` (extended with a store to $`t\mid\mu\to t'\mid\mu'` in [Chapter 25](chapter-25/index.html)), many steps $`t\to^*t'`, and typing $`\Gamma\vdash t:T` ($`\Gamma\mid\Sigma\vdash t:T` with stores; $`\Gamma\vdash_{\mathrm L} t:T` in [Chapter 28](chapter-28/index.html)). Part 2 uses two operational models (Table II.2) and two complementary halves of type safety (Table II.3).

*Table II.2 (Substitution model versus CEK environment model).*

:::table +header
*
  * Axis
  * Substitution model (Ch. 14–15, 17–29)
  * Environment / closure / CEK model (Ch. 16)
*
  * Variable binding
  * parameter replaced in body by $`[x\mapsto v]t`
  * parameter looked up in an environment $`\rho`
*
  * Function value
  * abstraction $`\lambda x.t`
  * closure $`\langle\lambda x.t,\rho\rangle`
*
  * Where computation continues
  * congruence rules (evaluation context $`E[\,]`)
  * explicit continuation stack $`\kappa`
*
  * Cost model
  * copies terms; abstract specification
  * shares environments; close to real interpreters
*
  * Main proof use
  * progress, preservation, substitution lemma
  * equivalence with the substitution model (Theorem 16.17)
:::

*Table II.3 (Progress versus preservation).*

:::table +header
*
  * Axis
  * Progress
  * Preservation
*
  * Premise
  * $`\vdash t:T`
  * $`\vdash t:T` and $`t\to t'`
*
  * Conclusion
  * $`t` is a value, or $`t\to t'` for some $`t'`
  * $`\vdash t':T`
*
  * Safety role
  * the current term is not stuck
  * the next term is again typed, so progress applies again
*
  * Typical proof
  * induction on typing derivation + canonical forms
  * induction on typing derivation (or step) + substitution lemma
:::

# II.4 Part 2 chapter map
%%%
tag := "part-2-s4"
number := false
%%%

The spine runs 14 → 17 → 18 → 19 → 20 → 21, with 14 → 15 → 16 developing the untyped operational semantics and CEK machine, and the later chapters branching from simple types. Table II.4 summarizes all sixteen chapters of Part 2 (Chapters 14–29).

*Table II.4 (Part 2 chapter map, Chapters 14–29).*

:::table +header
*
  * Chapter
  * Topic
  * Key result
*
  * [Ch. 14](chapter-14/index.html)
  * Binding and capture-avoiding substitution
  * substitution respects alpha-equivalence and free variables
*
  * [Ch. 15](chapter-15/index.html)
  * Evaluation strategies and confluence
  * CBV/CBN determinacy, $`\Omega` diverges, Church–Rosser via parallel reduction
*
  * [Ch. 16](chapter-16/index.html)
  * Environments, closures, CEK machine
  * CEK equivalence with CBV substitution on paper; machine well-formedness, progress, and administrative measure checked in [`CEK.lean`](lean/CEK.html)
*
  * [Ch. 17](chapter-17/index.html)
  * Bool and Nat type safety
  * canonical forms, progress, preservation ([`ArithSafety.lean`](lean/ArithSafety.html))
*
  * [Ch. 18](chapter-18/index.html)
  * Weakening, substitution and contexts
  * typed substitution lemma ([`STLC.lean`](lean/STLC.html))
*
  * [Ch. 19](chapter-19/index.html)
  * Functions, progress and preservation
  * type safety of STLC ([`STLC.lean`](lean/STLC.html))
*
  * [Ch. 20](chapter-20/index.html)
  * Products, sums and Curry–Howard
  * safety extends; proofs as programs ([`STLC.lean`](lean/STLC.html))
*
  * [Ch. 21](chapter-21/index.html)
  * `fix`, recursive types and ADTs
  * preservation for `fix`; iso- vs equi-recursive types
*
  * [Ch. 22](chapter-22/index.html)
  * Type checking, constraints and unification
  * unification soundness, completeness and termination ([`Unify.lean`](lean/Unify.html))
*
  * [Ch. 23](chapter-23/index.html)
  * Let-polymorphism
  * Hindley–Milner generalization
*
  * [Ch. 24](chapter-24/index.html)
  * Subtyping and variance
  * progress and preservation under subsumption; algorithmic subtyping ([`Subtyping.lean`](lean/Subtyping.html))
*
  * [Ch. 25](chapter-25/index.html)
  * Mutable references and value restriction
  * preservation under store-typing extension $`\Sigma\subseteq\Sigma'`
*
  * [Ch. 26](chapter-26/index.html)
  * System F and existential types
  * parametric polymorphism and abstract types
*
  * [Ch. 27](chapter-27/index.html)
  * Exceptions and CPS
  * progress with uncaught exceptions; type-preserving CPS translation and `callcc`
*
  * [Ch. 28](chapter-28/index.html)
  * Linear and ownership types
  * context splitting, linear substitution, resource safety, and Rust ownership
*
  * [Ch. 29](chapter-29/index.html)
  * Conclusion of Part 2
  * synthesis of safety results ([`Safety.lean`](lean/Safety.html)) and bridge to Part 3
:::

# II.5 Recurring proof techniques, limits, and bridge to Part 3
%%%
tag := "part-2-s5"
number := false
%%%

Alongside structural induction ([Chapter 1](chapter-01/index.html)) and induction on derivations ([Chapter 3](chapter-03/index.html)), Part 2 relies on four staple proof tools:

1. *Induction on term size modulo alpha-equivalence* ([Chapter 14](chapter-14/index.html)).
2. *Induction on typing derivations* ([Chapters 17–29](chapter-17/index.html)).
3. *Inversion and canonical forms* for values of each type.
4. *Generalized substitution and context lemmas* ([Chapter 18](chapter-18/index.html)), echoed by store-typing extension in [Chapter 25](chapter-25/index.html) and disjoint context splitting in [Chapter 28](chapter-28/index.html).

Syntactic type safety leaves three questions open—termination (why pure STLC terminates even though safety allows divergence), program equivalence (when two implementations of an abstract type are indistinguishable), and mathematical meaning for recursive programs. [Part 3](part-3/index.html) answers them in turn: [Chapter 30](chapter-30/index.html) proves strong normalization via unary logical relations, [Chapter 31](chapter-31/index.html) proves representation independence via binary logical relations, [Chapter 32](chapter-32/index.html) studies expression folds and initial algebras, and [Chapters 33–37](chapter-33/index.html) build domain theory and computational adequacy for PCF.

We begin in [Chapter 14](chapter-14/index.html) with variable binding and capture-avoiding substitution.
