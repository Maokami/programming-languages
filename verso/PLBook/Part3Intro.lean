import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 3 Introduction" =>
%%%
tag := "part-3"
file := "part-3"
number := false
%%%

:::chapterGuide
*In this part.* Part 3 ([Chapters 30–37](chapter-30/index.html)): unary and binary logical relations, initial algebras and expression folds, Scott domains and fixed-point induction, and PCF soundness, computational adequacy and full abstraction.

*From Parts 1 and 2.* [Part 1](part-1/index.html) built denotational semantics with Kleene least fixed points ([Chapters 7–9](chapter-07/index.html)). [Part 2](part-2/index.html) proved syntactic type safety for STLC, general recursion and existential packages ([Chapters 17–21](chapter-17/index.html), [Chapter 26](chapter-26/index.html)).

*Next.* [Chapter 30](chapter-30/index.html) proves strong normalization of STLC with unary logical relations; [Chapter 31](chapter-31/index.html) proves representation independence with binary logical relations ([`CounterClients.lean`](lean/CounterClients.html), [`TypedCounter.lean`](lean/TypedCounter.html)); [Chapter 32](chapter-32/index.html) connects expression folds to initial algebras and Lambek’s lemma ([`Fold.lean`](lean/Fold.html), [`Algebra.lean`](lean/Algebra.html)); and [Chapters 33–37](chapter-33/index.html) develop domains, PCF, adequacy and full abstraction.
:::

# III.1 Why go beyond syntax, and the three central questions
%%%
tag := "part-3-s1"
number := false
%%%

Choose a thread by the question you want to answer. [Chapters 30–31](chapter-30/index.html) use logical relations for termination and representation independence. Chapter 30 proves its result for pure STLC, whose terms are variables, abstractions and applications. The numeral in the worked example below previews the richer language. [Chapters 33–37](chapter-33/index.html) follow the domain and PCF thread from loop approximations in [Chapters 7–8](chapter-07/index.html) to soundness, adequacy and full abstraction. Chapter 34 adds numerals, arithmetic operations, conditionals and recursion to the function language.

Part 2’s syntactic type-safety theorem guarantees that a closed well-typed program never gets stuck, yet it leaves three engineering questions unanswered: an optimizer needs to know when reduction terminates, a library maintainer swapping a counter’s internal representation wants a guarantee that no client can tell, and a verified compiler for a recursive language needs a mathematical semantics of recursion that matches execution. Syntactic induction on typing derivations is too weak for all three. Part 3 introduces semantic methods that define properties _by recursion on types_ or _as least fixed points in ordered sets_, and then proves that syntax respects them. Part 3 answers three questions:

1. *Do all well-typed STLC programs terminate, and why does direct induction on typing derivations fail?* ([Chapter 30](chapter-30/index.html), unary logical relations and strong normalization.)
2. *When are two implementations of an abstract type observationally indistinguishable?* ([Chapter 31](chapter-31/index.html), binary logical relations and representation independence.)
3. *How do inductive types and recursive programs receive mathematical meaning, and how closely does that meaning match execution?* ([Chapter 32](chapter-32/index.html), initial algebras and fold; [Chapters 33–37](chapter-33/index.html), Scott domains, PCF, soundness, adequacy and full abstraction.)

# III.2 Worked example: why induction on typing derivations fails for termination
%%%
tag := "part-3-s2"
number := false
%%%

Return to the STLC term $`t=(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0))\ (\lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x)` from the [Part 2 Introduction](part-2/index.html#part-2-s2). Try to prove “every well-typed term strongly normalizes” directly by induction on the typing derivation. At T-App ($`t=t_1\,t_2`), the induction hypotheses tell us that $`t_1` and $`t_2` strongly normalize—say $`t_1\to_\beta^*\lambda x{:}T.t_{12}` and $`t_2\to_\beta^*u_2`—so $`t` can contract to $`[x\mapsto u_2]t_{12}`. Yet this substituted body is neither a subterm of $`t` nor smaller in typing derivation size, so the induction hypothesis says nothing about it.

The fix is to strengthen the predicate so that each term _carries its own promise about future applications_. Defining $`\mathrm{Red}_T` by recursion on the type $`T`—strong normalization $`\mathrm{SN}` at base types, and $`t\in\mathrm{Red}_{T_1\to T_2}\iff\forall s\in\mathrm{Red}_{T_1}.\,t\,s\in\mathrm{Red}_{T_2}` at arrow types—turns the application case into one line of modus ponens. For $`s=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`, membership $`s\in\mathrm{Red}_{\mathsf{Nat}\to\mathsf{Nat}}` already promises that $`s\,(s\,0)` strongly normalizes, supplying exactly what the direct proof lacked. Because the arrow clause mirrors logical implication, the family $`\{\mathrm{Red}_T\}_T` is called a _logical relation_; [Chapter 30](chapter-30/index.html) turns this idea into the Fundamental Lemma and Strong Normalization under full $`\beta`-reduction.

# III.3 Target languages and two organizing contrasts
%%%
tag := "part-3-s3"
number := false
%%%

Part 3 studies four small object languages: pure STLC under full $`\beta`-reduction ([Chapter 30](chapter-30/index.html), [Lambda Card C.1](lambda-card/index.html#lambda-c1) and [C.3](lambda-card/index.html#lambda-c3)), a typed counter language matching the existential counter interface ([Chapter 31](chapter-31/index.html), [Lambda Card C.7](lambda-card/index.html#lambda-c7)), IMP arithmetic expressions viewed as an initial algebra ([Chapter 32](chapter-32/index.html), [IMP Card](imp-card/index.html)), and call-by-name PCF with `fix`, `Nat`, `Bool` and functions ([Chapters 33–37](chapter-33/index.html), syntax and rules in [Chapter 34](chapter-34/index.html#ch34-s1)). Two contrasts organize the entire part: unary versus binary logical relations (Table III.1) and the soundness–adequacy–full abstraction ladder for PCF (Table III.2).

*Table III.1 (Unary versus binary logical relations).*

:::table +header
*
  * Axis
  * Unary logical relation (Ch. 30)
  * Binary logical relation (Ch. 31)
*
  * Arity
  * Predicate on one term: $`t\in\mathrm{Red}_T`
  * Relation on two semantic values: $`d\mathrel{R_T} d'`
*
  * Base clause
  * Strong normalization ($`\mathrm{SN}`)
  * Chosen representation relation $`R` at $`X`; equality at $`\mathsf{Nat}`
*
  * Arrow clause
  * Reducible arguments map to reducible results
  * Related argument pairs map to related result pairs
*
  * Target property
  * Strong normalization of STLC (Theorem 30.14)
  * Representation independence of abstract types (Corollary 31.9)
*
  * Fundamental theorem
  * Every well-typed term under a reducible closing substitution lies in $`\mathrm{Red}_T`
  * Every well-typed term is related to itself under related environments
:::

*Table III.2 (Soundness, computational adequacy, and full abstraction for PCF).*

:::table +header
*
  * Property
  * Direction
  * Status in standard PCF domains
*
  * Soundness (Ch. 34)
  * Execution $`\Rightarrow` meaning: $`t\Downarrow v\Rightarrow [\![t]\!]=[\![v]\!]`
  * Holds (Theorem 34.11)
*
  * Computational adequacy (Ch. 35–36)
  * Meaning $`\Rightarrow` execution at ground type: $`[\![t]\!]=[\![v]\!]\Rightarrow t\Downarrow v`
  * Holds (Theorem 35.2)
*
  * Full abstraction (Ch. 37)
  * Contextual equivalence $`\Leftrightarrow` equal denotations
  * “$`\Leftarrow`” holds; “$`\Rightarrow`” fails because of parallel or
:::

# III.4 Part 3 chapter map
%%%
tag := "part-3-s4"
number := false
%%%

Chapters 30–31 develop unary and binary logical relations; Chapter 32 is self-contained after Part 1 and introduces the algebra and functor vocabulary behind inductive types; Chapters 33–37 climb from Scott domains and fixed-point induction to PCF soundness, adequacy and full abstraction. Table III.3 summarizes the eight chapters.

*Table III.3 (Part 3 chapter map, Chapters 30–37).*

:::table +header
*
  * Chapter
  * Topic
  * Needs
  * Key result and Lean modules
*
  * [Ch. 30](chapter-30/index.html)
  * Unary logical relations and STLC strong normalization
  * 15, 19
  * Reducibility candidates (CR1–CR3), Fundamental Lemma, Strong Normalization
*
  * [Ch. 31](chapter-31/index.html)
  * Binary logical relations and representation independence
  * 26, 30
  * Simulation, Fundamental Theorem, representation independence ([`CounterClients.lean`](lean/CounterClients.html), [`TypedCounter.lean`](lean/TypedCounter.html))
*
  * [Ch. 32](chapter-32/index.html)
  * Initial algebras, fold and category theory
  * 1, 3
  * Uniqueness of fold, fold fusion, Lambek’s lemma ([`Fold.lean`](lean/Fold.html), [`Algebra.lean`](lean/Algebra.html))
*
  * [Ch. 33](chapter-33/index.html)
  * Function domains and Scott induction
  * 7, 8
  * Continuous function domains, least fixed point, admissible-predicate induction
*
  * [Ch. 34](chapter-34/index.html)
  * PCF: operational and denotational semantics
  * 21, 33
  * Soundness of evaluation and unfolding equation
*
  * [Ch. 35](chapter-35/index.html)
  * Computational adequacy I
  * 30, 34
  * Formal approximation relation $`\lhd_T`, closure under evaluation, admissibility
*
  * [Ch. 36](chapter-36/index.html)
  * Computational adequacy II
  * 35
  * Fundamental property and computational adequacy at ground types
*
  * [Ch. 37](chapter-37/index.html)
  * Using adequacy, full abstraction and modern PL
  * 36
  * Semantic contextual-equivalence proofs, parallel or, and modern research horizons
:::

# III.5 Recurring proof techniques and scope
%%%
tag := "part-3-s5"
number := false
%%%

Part 3 combines four proof techniques: (1) *type-indexed logical relations* proved for open terms under all related closing substitutions or environments ([Chapters 30–31](chapter-30/index.html)); (2) *initiality and uniqueness*—proving two functions from an inductive type equal by checking both are algebra homomorphisms ([Chapter 32](chapter-32/index.html)); (3) *Scott (fixed-point) induction*—verifying $`P(\bot)`, step preservation $`P(x)\Rightarrow P(f(x))`, and admissibility ([Chapter 33](chapter-33/index.html)); and (4) *syntax–semantics logical relations*, combining (1) and (3) in the formal approximation relation $`d\lhd_T t` ([Chapters 35–36](chapter-35/index.html)). Part 3 works with pure languages whose programs either terminate or diverge; extensions to mutable state, control, effect handlers and dependent types (step-indexed and Kripke logical relations) are surveyed in [Chapter 37](chapter-37/index.html).
