import PLBook.Disclosure
import PLBook.Ch01
import PLBook.Ch02
import PLBook.Ch03
import PLBook.Ch04
import PLBook.Ch05
import PLBook.Ch06
import PLBook.Ch07
import PLBook.Ch08
import PLBook.Ch09
import PLBook.Ch10
import PLBook.Ch11
import PLBook.Ch12
import PLBook.Ch13
import PLBook.Ch14
import PLBook.Ch15
import PLBook.Ch16
import PLBook.Ch17
import PLBook.Ch18
import PLBook.Ch19
import PLBook.Ch20
import PLBook.Ch21
import PLBook.Ch22
import PLBook.Ch23
import PLBook.Ch24
import PLBook.Ch25
import PLBook.Ch26
import PLBook.Ch27
import PLBook.Ch28
import PLBook.Ch29
import PLBook.Ch30
import PLBook.Ch31
import PLBook.Ch32
import PLBook.Ch33
import PLBook.Ch34
import PLBook.Ch35
import PLBook.Ch36
import PLBook.AppA1
import PLBook.AppA2
import PLBook.AppA3
import PLBook.AppA4
import PLBook.AppA5
import PLBook.AppA6
import PLBook.AppA7
import PLBook.LanguageCard
import PLBook.MachineCard
import PLBook.LambdaCard
import PLBook.Glossary

open Verso.Genre Manual

#doc (Manual) "Programming Languages" =>
%%%
authors := ["HyperAccel PL Study Group"]
shortTitle := "Programming Languages"
tag := "pl-study"
%%%

Even before we run a program, we can say a great deal about what it will do. We read the code and predict how its result will change with the input. Sometimes we rewrite part of a program and expect the result to stay the same. A compiler engineer relies on this every time an optimization pass fires. A hardware engineer relies on it whenever two descriptions of a circuit are declared interchangeable. What grounds do we have for these judgments?

In this book we look for those grounds in the rules of a programming language. We start with small languages and simple examples, and learn to describe precisely how programs behave. Checking a property on a few examples is different from proving that it holds for every program satisfying given conditions. We learn to tell the two apart and to construct such proofs. Each induction principle is stated and explained where it is first used.

The book has three parts. Part 1 asks what an imperative program means, and answers the question three times, in three styles. Part 2 asks what types can tell us before a program runs. Part 3 asks when a program can tell two implementations apart, and how the mathematical meaning of a recursive program relates to its execution. Appendix A shows how the semantics of Part 1 justifies a small compiler and several static analyses.

*P.1 Three ways to say what a program means.* We can make the meaning of a program precise in more than one way. Take the command `x := 1; y := x + 3` started in a state $`\sigma`. Here are four ways to record what it does.

* *Big-step operational.* $`\sigma\vdash(x:=1;\,y:=x+3)\Downarrow\sigma[x\mapsto1][y\mapsto4]`. The whole run is related to its final state.
* *Small-step operational.* $`\langle x:=1;\,y:=x+3,\ \sigma\rangle\to^*\langle y:=x+3,\ \sigma[x\mapsto1]\rangle\to^*\langle\mathsf{skip},\ \sigma[x\mapsto1][y\mapsto4]\rangle`. The run is a path of configurations, so the middle state is visible.
* *Denotational.* $`[\![x:=1;\,y:=x+3]\!]` is the function $`\sigma\mapsto\sigma[x\mapsto1][y\mapsto4]`. We obtain it by composing the meanings of the two assignments.
* *Axiomatic.* $`\{\mathsf{true}\}\ x:=1;\,y:=x+3\ \{y=4\}`. This is a promise about every final state. Rules about assertions derive it without mentioning runs.

All four agree about this program. They differ in what they make easy to state and to prove. For this reason Part 1 develops all of them for one small imperative language, IMP. Operational semantics comes in two styles, so the book speaks of _three branches_ of semantics and Table P.1 has four columns.

*Table P.1 (The three branches of semantics).*

:::table +header
*
  * Aspect
  * Operational: big-step
  * Operational: small-step
  * Denotational
  * Axiomatic
*
  * What is defined
  * An inductively defined relation $`\sigma\vdash c\Downarrow\sigma'` between a command, an initial state and a final state (Ch. 2)
  * A transition relation $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle` between configurations; a run is a finite or infinite path (v2.0 Ch. 4)
  * A state transformer $`[\![c]\!]:\Sigma\to\Sigma_\bot` defined by structural recursion, with loops as least fixed points (v2.0 Ch. 7–8)
  * Hoare triples $`\{P\}\,c\,\{Q\}` and a proof system that derives them (v2.0 Ch. 10–12)
*
  * What is proved
  * Properties of all terminating runs, by induction on derivations: determinacy (Ch. 3), program equivalences (v2.0 Ch. 6)
  * Progress, properties of single steps, existence of infinite paths, agreement with big-step (v2.0 Ch. 4–5)
  * Equations between meanings, agreement with operational semantics (v2.0 Ch. 9)
  * Partial and total correctness of particular programs, soundness of the rules (v2.0 Ch. 10–12)
*
  * Strengths
  * Few rules and short proofs, close to a recursive interpreter
  * Intermediate states are visible; a diverging run is an infinite path, distinct from a stuck run; standard setting for type safety (Part 2) and concurrency
  * Compositional: the meaning of a phrase is computed from the meanings of its parts; equivalence becomes equality of functions and is preserved in every context
  * Works at the level of specifications; basis of verification-condition generators and $`\mathrm{wp}`-based tools
*
  * Limits
  * A run that never finishes has no derivation, so the semantics says nothing about it; in a language with errors, the absence of a derivation would also cover a stuck run
  * More bookkeeping: contexts, path lifting, step counts
  * Requires order theory ($`\bot`, information order, fixed points); higher-order languages require domains (Part 3)
  * Does not by itself say what a program computes; loops need invariants supplied by the prover; completeness holds only relative to the assertion language
:::

The same theorem shape returns throughout the book: _two independent descriptions of the same thing agree_. One direction is usually called soundness and the other completeness. Table P.2 lists where this happens (using v2.0 chapter numbers).

*Table P.2 (Agreement theorems).*

:::table +header
*
  * Where (v2.0)
  * Description 1
  * Description 2
  * What is proved
*
  * Ch. 1 (§1.4)
  * evaluation function $`\mathrm{eval}`
  * evaluation rules $`\sigma\vdash e\Downarrow n`
  * the rules derive exactly the value $`\mathrm{eval}` computes
*
  * Ch. 5
  * big-step $`\Downarrow`
  * small-step $`\to^*`
  * both directions, for terminating runs
*
  * Ch. 9
  * denotation $`[\![c]\!]`
  * big-step execution
  * both directions
*
  * Ch. 10–12
  * derivable triples $`\vdash`
  * valid triples $`\models`
  * soundness ($`\vdash\Rightarrow\models`); relative completeness is discussed
*
  * Appendix A
  * source execution
  * stack-machine run of the compiled code
  * compiled code reproduces every terminating source execution
*
  * Ch. 16
  * CBV substitution $`\to^*`
  * CEK machine $`\Rightarrow^*`
  * both directions, for closed programs (Theorem 16.17)
*
  * Ch. 34–36
  * PCF denotation
  * PCF evaluation
  * soundness of evaluation (Ch. 34), computational adequacy (Ch. 35–36)
:::

*P.2 The map of the book (v2.0).* The curriculum progresses from imperative semantics (Part 1, Ch. 1–13) to functions, types, control and effects (Part 2, Ch. 14–29), and then to logical relations, initial algebras, domain theory and PCF (Part 3, Ch. 30–37, drawing on the fixed points of Ch. 7–8). Appendix A (A.1–A.7) preserves the IMP stack-machine compiler and static analyses built on Part 1.

*Table P.3 (Parts and their questions).*

:::table +header
*
  * Part
  * Chapters (v2.0)
  * Core question
  * Main tools
*
  * Part 1 · An imperative language and three semantics
  * 1–13
  * What does an imperative program mean, and why do three descriptions agree?
  * structural induction, induction on derivations, least fixed points, Hoare logic
*
  * Part 2 · Functions, types, control and effects
  * 14–29
  * What can a type guarantee before a program runs?
  * substitution, progress and preservation, unification
*
  * Part 3 · Logical relations, domain theory, PCF
  * 30–37
  * When can a program tell two implementations apart, and how does the meaning of a recursive program relate to its execution?
  * logical relations, initial algebras, domains, fixed-point induction
*
  * Appendix A · IMP compiler and static analysis
  * A.1–A.7
  * Do compilation and optimization preserve a program’s results?
  * machine runs that reproduce source runs, abstract interpretation
:::

*P.3 Parts 2 and 3 in one picture.* Part 2 replaces commands and states by functions and types. Its central theorem is type safety: a well-typed program never reaches a state the rules cannot handle. Safety does not mean termination; once general recursion `fix` arrives (v2.0 Ch. 21), a well-typed program may run forever. Part 3 asks stronger questions. Chapter 30 shows that without `fix` every well-typed term of the simply typed lambda calculus terminates. Chapter 31 compares two implementations of one abstract type. Chapter 32 connects expression folds to initial algebras and category theory, and Chapters 33–37 give recursive programs a mathematical meaning and prove that it agrees with evaluation.

*Table P.4 (Four guarantees of Parts 2–3).*

:::table +header
*
  * Guarantee
  * Informal statement
  * Proof technique
  * Chapters (v2.0)
*
  * Type safety
  * A closed well-typed term is a value or can take a step, and a step keeps its type
  * induction on typing derivations (progress, preservation)
  * 17–19, 25, 29
*
  * Strong normalization
  * Every reduction path from a well-typed term of the simply typed lambda calculus is finite
  * unary logical relation
  * 30
*
  * Representation independence
  * Every client gives the same observable result with either of two related implementations of an abstract type
  * binary logical relation and its fundamental theorem
  * 31
*
  * Computational adequacy
  * A closed PCF term of ground type whose meaning is a number or truth value evaluates to that value
  * formal approximation relation, fixed-point induction
  * 35–36
:::

*P.4 How to read this book.* Each chapter is designed for a one-hour seminar, with a proof or calculation to work through together. It is also written to be read alone: [Chapters 1–29](chapter-01/index.html) (all of Part 1 and all of Part 2—the untyped operational core with [`CEK.lean`](lean/CEK.html), the simply typed core with [`ArithSafety.lean`](lean/ArithSafety.html) and [`STLC.lean`](lean/STLC.html), general recursion/recursive types, type inference and unification with [`Unify.lean`](lean/Unify.html), `let`-polymorphism, subtyping and variance with [`Subtyping.lean`](lean/Subtyping.html), mutable references, System F with existential types, exceptions and CPS, linear and ownership types, and the Part 2 conclusion with [`Safety.lean`](lean/Safety.html)) follow the v2.0 chapter format—each opens with a chapter guide and a Lean 4 verification line, places collapsible Lean 4 formalization cards directly beneath checked results, and ends with exercises and a section called _Sources and Formalization_.

*Table P.5 (Reading paths, v2.0 numbering).*

:::table +header
*
  * Path
  * Chapters
  * Notes
*
  * Self-study, complete
  * 1 → 37 in order
  * Read Appendix A after Chapter 13 if compilers interest you
*
  * Self-study, types first
  * 1–3, then 14–29
  * Return to 4–13 before Part 3, which uses the fixed points of Chapters 7–8
*
  * Seminar, three terms
  * 1–13 (13 sessions), 14–29 (16 sessions), 30–37 (8 sessions)
  * One chapter per session
*
  * Verification track
  * 1–13, then A.1–A.7
  * Appendix A uses the big-step and small-step semantics of Part 1
:::

Three reference cards collect the rules: the [IMP card](imp-card/index.html) for Part 1, the [stack machine card](machine-card/index.html) for Appendix A, and the [lambda calculus card](lambda-card/index.html) for Parts 2–3. The [glossary](glossary/index.html) gives the Korean equivalent of each technical term. The _Sources and Formalization_ notes tell you, result by result, whether a proof is checked in Lean or given on paper only.

*P.5 From the 38-chapter edition to v2.0.* Version 2.0 reorganizes the book into 37 chapters and a seven-chapter Appendix A, starting Part 2 at Chapter 14 instead of Chapter 22. The migration is being carried out in stages: this preface, the Part 1 and Part 2 Introductions, all of Part 1 ([Chapters 1–13](chapter-01/index.html)), and all of Part 2 ([Chapters 14–29](chapter-14/index.html), with [`CEK.lean`](lean/CEK.html), [`ArithSafety.lean`](lean/ArithSafety.html), [`STLC.lean`](lean/STLC.html), [`Unify.lean`](lean/Unify.html), [`Subtyping.lean`](lean/Subtyping.html), and [`Safety.lean`](lean/Safety.html)) are now complete in v2.0 form; the seven IMP compiler and static analysis chapters have moved to [Appendix A (A.1–A.7)](appendix-a1/index.html); and Part 3 ([Chapters 30–36](chapter-30/index.html)) places expression folds at [Chapter 31](chapter-31/index.html) between representation independence and function domains. One remaining new v2.0 chapter in Part 3 (unary logical relations and strong normalization) will be inserted in the next stage. Table P.6 maps the full v2.0 roadmap to the current 36-chapter + Appendix A layout.

*Table P.6 (v2.0 chapter mapping).*

:::table +header
*
  * v2.0
  * Current (36 ch. + App. A)
  * Change
*
  * 1–2
  * 1–2
  * topics and order preserved; aligned to v2.0 numbering, contrast table, and Lean 4 cards
*
  * 3
  * 3
  * adds the semantics map bridge and Lean 4 formalization cards
*
  * 4–6
  * 4–6 (old 5–7)
  * revised for v2.0 with Lean 4 cards; step determinacy verified in Ch. 4 and congruence promoted into Ch. 6
*
  * 7–9
  * 7–9 (old 8–10)
  * revised for v2.0 with Lean 4 cards; partial-order laws, stage count, continuity, equivalence transfer and three-semantics agreement verified in Lean
*
  * 10–12
  * 10–12 (old 11–13)
  * revised for v2.0 with Lean 4 cards; $`\mathrm{wlp}` calculation rules, loop fixed-point equation, VCG soundness, $`\mathrm{wp}`/$`\mathrm{wlp}` relation and total-to-partial validity verified in Lean
*
  * 13
  * 13 (old 21)
  * conclusion of Part 1 and bridge to Appendix A, with Lean 4 cards
*
  * 14–15
  * 14–15 (old 22–23)
  * revised for v2.0: binding/substitution in Ch. 14; CBV vs CBN and Church–Rosser confluence via parallel reduction in Ch. 15
*
  * 16
  * 16 (new)
  * new in v2.0: environments, closures, evaluation contexts and the CEK machine, with [`CEK.lean`](lean/CEK.html)
*
  * 17–20
  * 17–20 (old 24–27)
  * revised for v2.0 with Lean 4 cards ([`ArithSafety.lean`](lean/ArithSafety.html) and [`STLC.lean`](lean/STLC.html)): Bool/Nat, STLC weakening/substitution, functions, products, sums, `Empty`, and Curry–Howard
*
  * 21
  * 21 (new)
  * new in v2.0: general recursion (`fix`), iso- and equi-recursive types, and algebraic data types
*
  * 22–23
  * 22–23 (old 28–29)
  * revised for v2.0 with freshness discipline and [`Unify.lean`](lean/Unify.html); let-polymorphism and `CT-LetGen`
*
  * 24
  * 24 (new)
  * new in v2.0: subtyping, records, `Top`, variance and algorithmic subtyping, with [`Subtyping.lean`](lean/Subtyping.html)
*
  * 25–26
  * 25–26 (old 30–31)
  * revised for v2.0: references, store typing, invariance and value restriction; System F and existential types with explicit wf premises
*
  * 27–28
  * 27–28 (new)
  * new in v2.0: typed exceptions and CPS; linear and ownership types
*
  * 29
  * 29 (old 32)
  * revised for v2.0: conclusion of Part 2 and bridge to Part 3, with [`Safety.lean`](lean/Safety.html)
*
  * 30
  * —
  * planned new: unary logical relations, strong normalization
*
  * 31
  * 30 (old 33)
  * binary logical relations, representation independence
*
  * 32
  * 31 (old 4/13)
  * moved to Part 3 ahead of function domains: expression folds and initial algebras
*
  * 33–36
  * 32–35 (old 34–37)
  * function domains, PCF, computational adequacy I–II
*
  * 37
  * 36 (old 38)
  * using adequacy, full abstraction and modern PL horizons
*
  * A.1–A.7
  * A.1–A.7 (old 14–20)
  * preserved as Appendix A (IMP compiler and static analysis)
:::

*Part 1 Introduction · An imperative language and three semantics.*

:::chapterGuide
*In this part.* Part 1 (v2.0 Chapters 1–13): all three branches of semantics for one language, IMP.

*From the Preface.* The Preface drew the whole map (Table P.1). Here we zoom into its first region.

*Next.* [Chapter 1](chapter-01/index.html). Chapter 13 closes Part 1 and points to Appendix A and to Part 2.
:::

*I.1 The question of Part 1.* Part 1 answers one question: _what does an IMP program mean, and why do three different descriptions of that meaning agree?_ We keep the language fixed and change only the style of description, so every difference we observe comes from the style and not from the language. The question splits into five.

1. What is a run, and what is its result? (Ch. 1–3, big-step)
2. What happens along a run, including a run that never ends? (v2.0 Ch. 4–5, small-step)
3. When are two programs the same? (v2.0 Ch. 6, revisited in Ch. 9)
4. Can the meaning of a loop be defined directly as a mathematical object? (v2.0 Ch. 7–9, denotational)
5. How can we prove that a program meets its specification without running it? (v2.0 Ch. 10–12, axiomatic)

Chapter 13 puts the answers side by side and shows how they support the compiler and analyses of Appendix A.

*I.2 Where each semantics lives and how chapters depend on each other.* In Table I.1, ● marks the main subject of a chapter and ○ marks a semantics in a supporting role. The main dependency spine runs 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8 → 9 → 13 (with Ch. 3’s partial-function view motivating Ch. 7, and Ch. 2 feeding directly into Ch. 9); in parallel, Ch. 1–2 feed the axiomatic track 10 → 11 → 12 → 13, and Ch. 13 bridges to Appendix A.

*Table I.1 (Semantics by chapter, v2.0 numbering).*

:::table +header
*
  * Ch.
  * Topic
  * Big-step
  * Small-step
  * Denotational
  * Axiomatic
*
  * 1
  * Arithmetic expressions
  * ● (§1.3)
  * —
  * ○ ($`\mathrm{eval}`, §1.2)
  * —
*
  * 2
  * Big-step semantics of commands
  * ●
  * —
  * —
  * —
*
  * 3
  * Determinacy and semantics map
  * ●
  * —
  * ○ (partial function)
  * —
*
  * 4
  * Small-step, infinite paths
  * ○ (contrast)
  * ●
  * —
  * —
*
  * 5
  * Big-step ↔ small-step
  * ●
  * ●
  * —
  * —
*
  * 6
  * Program equivalence, congruence
  * ●
  * ○ (loop unfolding)
  * ○ (bridge)
  * —
*
  * 7–8
  * State transformers, least fixed point
  * —
  * —
  * ●
  * —
*
  * 9
  * Denotational ↔ operational
  * ●
  * —
  * ●
  * —
*
  * 10–11
  * Hoare logic, invariants, VCG
  * ○ (validity)
  * —
  * —
  * ●
*
  * 12
  * Total correctness, $`\mathrm{wp}`
  * ○ (termination)
  * —
  * —
  * ●
*
  * 13
  * Conclusion of Part 1
  * ○
  * ○
  * ○
  * ○
:::

*I.3 What Chapters 1–2 build.* [Chapters 1–13](chapter-01/index.html) all follow the v2.0 standard: a single unified numbering counter per chapter, a position box and Lean 4 verification badge at the top, and collapsible Lean 4 formalization cards beneath every machine-checked result. This section reads Chapters 1–2 against the Part 1 map.

In *Chapter 1*, expressions are finite trees given by an inductive definition (Definition 1.1), and structural induction proves claims about all of them. A state is a total function $`\sigma:\mathrm{Name}\to\mathbb Z` with update $`\sigma[x\mapsto n]` (Definition 1.2). The chapter then gives two descriptions of an expression’s value: the function $`\mathrm{eval}` (Definition 1.3, §1.2) and the evaluation rules for the judgment $`\sigma\vdash e\Downarrow n` (Definition 1.5, §1.3), compared side by side in Table 1.1. Section 1.4 proves that the rules derive exactly the value $`\mathrm{eval}` computes (Theorem 1.7, Corollary 1.8), and §1.5 shows that the value depends only on the free variables (Definition 1.9, Lemma 1.10, Corollary 1.11). Against the map, $`\mathrm{eval}` is already a small denotational semantics: putting $`[\![e]\!](\sigma)=\mathrm{eval}(e,\sigma)` yields the compositional equation

$$`[\![e_1+e_2]\!](\sigma)=[\![e_1]\!](\sigma)+[\![e_2]\!](\sigma),`

so the meaning of a sum is determined by the meanings of its parts. The rules of §1.3 form a big-step operational semantics, and §1.4 is the first agreement theorem of Table P.2.

*Table I.2 (Function versus relation).*

:::table +header
*
  * Aspect
  * $`\mathrm{eval}(e,\sigma)`
  * $`\sigma\vdash e\Downarrow n`
*
  * Kind of object
  * function $`E\times\Sigma\to\mathbb Z`
  * inductively defined relation
*
  * Defined by
  * structural recursion, one equation per constructor
  * inference rules, one per constructor
*
  * Branch of semantics
  * denotational (in embryo)
  * big-step operational
*
  * Uniqueness of the result
  * automatic, because it is a function
  * must be proved (§1.4 for expressions, Ch. 3 for commands)
:::

In *Chapter 2*, Boolean expressions serve as guards (Definition 2.1) and five command forms are added (Definition 2.2), with six rules for the execution judgment $`\sigma\vdash c\Downarrow\sigma'` (Definition 2.3) and two derived conditional rules (Lemma 2.4). Lemma 2.6 reads the sequence rule in both directions and recovers the intermediate state. The height of a derivation (Definition 2.8) explains why a loop that never finishes has no final state. Chapters 1 and 2 use two different induction principles, and [Chapter 3](chapter-03/index.html) depends on the difference.

*Table I.3 (Two kinds of induction).*

:::table +header
*
  * Aspect
  * Structural induction
  * Induction on derivations
*
  * Follows
  * the construction of a syntax tree
  * the last rule of a derivation tree (or its height)
*
  * Induction hypotheses for
  * immediate subexpressions
  * immediate premise derivations
*
  * First used
  * Ch. 1, §1.1
  * Ch. 1, §1.4; commands from Ch. 2
*
  * Why it is needed
  * enough when the meaning follows the syntax
  * needed for `while`: the premise of the loop rule mentions the same loop again
:::

Chapter 2 leaves three questions open, and the following chapters answer them in order: (1) Is the execution relation deterministic? [Chapter 3](chapter-03/index.html) proves that it is. (2) A command that never finishes has no derivation—what happens during such a run? [Chapter 4](chapter-04/index.html#ch04-s1) follows it step by step as an infinite path. (3) Can we compute the meaning of a command by recursion on its syntax? For `while`, the natural equation defines the loop’s meaning in terms of itself; [Chapters 7–8](chapter-07/index.html#ch07-s1) solve that equation with a least fixed point.

We begin in [Chapter 1](chapter-01/index.html) with simple arithmetic expressions, comparing how we compute their values with how we justify those values using rules.

*Part 2 Introduction · Lambda calculus, type systems, control and effects.*

:::chapterGuide
*In this part.* Part 2 ([Chapters 14–29](chapter-14/index.html)): call-by-value lambda calculus as a fixed core, grown with types, general recursion and recursive types, inference, polymorphism, subtyping, mutable state, System F, exceptions and CPS, and linear and ownership types.

*From Part 1.* [Part 1](chapter-01/index.html) gave IMP operational, denotational and axiomatic semantics. Every IMP command runs without static checks; its only failure mode is non-termination.

*Next.* [Chapter 14](chapter-14/index.html) opens with binding and capture-avoiding substitution, [Chapter 15](chapter-15/index.html) compares evaluation strategies and proves confluence, [Chapter 16](chapter-16/index.html) introduces environments, closures and the CEK machine (with [`CEK.lean`](lean/CEK.html)), [Chapters 17–20](chapter-17/index.html) prove STLC type safety (with [`ArithSafety.lean`](lean/ArithSafety.html) and [`STLC.lean`](lean/STLC.html)), [Chapter 21](chapter-21/index.html) adds `fix` and recursive types, [Chapters 22–26](chapter-22/index.html) develop unification ([`Unify.lean`](lean/Unify.html)), `let`-polymorphism, subtyping ([`Subtyping.lean`](lean/Subtyping.html)), mutable references, and System F, and [Chapters 27–28](chapter-27/index.html) add exceptions/CPS and linear/ownership types. [Chapter 29](chapter-29/index.html) closes Part 2 with [`Safety.lean`](lean/Safety.html) and hands over to Part 3.
:::

*II.1 Why a new language and the three central questions.* IMP has no functions that take functions, no values that are code, and no way to reject a program before it runs. Compiler, systems and hardware engineers face a richer world every day: a C++ lambda captures variables, a Rust closure moves ownership of a buffer, an OCaml function is rejected because `1 + true` fails type checking, a Java method accepts a `Cat` where an `Animal` is expected, and a C program crashes on a bad dereference. To study these phenomena we switch to the smallest language in which _functions are values_ and a _static judgment_ (a type) predicts dynamic behavior: the call-by-value lambda calculus. Part 2 answers three questions:

1. *How does a term compute?* How does parameter substitution avoid variable capture ([Chapter 14](chapter-14/index.html)), how do call by value, call by name and full beta-reduction relate ([Chapter 15](chapter-15/index.html)), and how does an environment-based abstract machine (CEK) match substitution ([Chapter 16](chapter-16/index.html))?
2. *What does a type promise?* If a closed term $`t` has type $`T` ($`\vdash t:T`), evaluation never reaches a _stuck_ term (a normal form that is not a value). That slogan—“well-typed programs do not go wrong”—becomes two theorems: _progress_ and _preservation_ ([Chapters 17–20](chapter-17/index.html)).
3. *How far does that promise survive extension?* Does safety hold when we add general recursion and recursive types ([Chapter 21](chapter-21/index.html)), type inference and polymorphism ([Chapters 22–23](chapter-22/index.html)), subtyping and variance ([Chapter 24](chapter-24/index.html)), mutable references ([Chapter 25](chapter-25/index.html)), System F and existential types ([Chapter 26](chapter-26/index.html)), exceptions and CPS ([Chapter 27](chapter-27/index.html)), and linear and ownership types ([Chapter 28](chapter-28/index.html))? Where it fails, what restriction (such as the value restriction, invariance of `Ref T`, or context splitting) restores it?

*II.2 A worked example before the definitions.* Consider $`t = (\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0))\ (\lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x)` using the forms of [Lambda Card C.3](lambda-card/index.html#lambda-c3). Writing $`\Gamma = f{:}\mathsf{Nat}\to\mathsf{Nat}` and $`s = \lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x`, we derive $`\Gamma\vdash 0:\mathsf{Nat}` (T-Zero), $`\Gamma\vdash f\,0:\mathsf{Nat}` and $`\Gamma\vdash f\,(f\,0):\mathsf{Nat}` (T-Var, T-App), hence $`\vdash \lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0):(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}` (T-Abs), while $`\vdash s:\mathsf{Nat}\to\mathsf{Nat}` (T-Succ, T-Abs), giving $`\vdash t:\mathsf{Nat}` (T-App). Under call by value, evaluation proceeds as in Table II.1:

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

*II.3 Target language, reference card, and two contrasts.* All grammars, judgments and rule names of Part 2 live on the [Lambda Language Card](lambda-card/index.html) ([C.1](lambda-card/index.html#lambda-c1)–[C.9](lambda-card/index.html#lambda-c9)), following Pierce’s _Types and Programming Languages_. The judgments stay fixed throughout: one step $`t\to t'` (extended with a store to $`t\mid\mu\to t'\mid\mu'` in [Chapter 25](chapter-25/index.html)), many steps $`t\to^*t'`, and typing $`\Gamma\vdash t:T` ($`\Gamma\mid\Sigma\vdash t:T` with stores; $`\Gamma\vdash_{\mathrm L} t:T` in [Chapter 28](chapter-28/index.html)). Part 2 uses two operational models (Table II.2) and two complementary halves of type safety (Table II.3).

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
  * Role in excluding stuck terms
  * the current term is not stuck
  * the next term is again typed, so progress applies again
*
  * Typical proof
  * induction on typing derivation + canonical forms
  * induction on typing derivation (or step) + substitution lemma
:::

*II.4 Part 2 chapter map.* The spine runs 14 → 17 → 18 → 19 → 20 → 21, with 14 → 15 → 16 developing the untyped operational semantics and CEK machine, and the later chapters branching from simple types. All sixteen chapters of Part 2 (Chapters 14–29) are now complete in v2.0 form; Table II.4 summarizes the chapter map.

*Table II.4 (Part 2 chapter map, complete v2.0 Chapters 14–29).*

:::table +header
*
  * Current
  * v2.0
  * Topic
  * Key result
*
  * [Ch. 14](chapter-14/index.html)
  * 14
  * Binding and capture-avoiding substitution
  * substitution respects alpha-equivalence and free variables
*
  * [Ch. 15](chapter-15/index.html)
  * 15
  * Evaluation strategies and confluence
  * CBV/CBN determinacy, $`\Omega` diverges, Church–Rosser via parallel reduction
*
  * [Ch. 16](chapter-16/index.html)
  * 16
  * Environments, closures, CEK machine
  * CEK equivalence with CBV substitution ([`CEK.lean`](lean/CEK.html))
*
  * [Ch. 17](chapter-17/index.html)
  * 17
  * Bool and Nat type safety
  * canonical forms, progress, preservation ([`ArithSafety.lean`](lean/ArithSafety.html))
*
  * [Ch. 18](chapter-18/index.html)
  * 18
  * Weakening, substitution and contexts
  * typed substitution lemma ([`STLC.lean`](lean/STLC.html))
*
  * [Ch. 19](chapter-19/index.html)
  * 19
  * Functions, progress and preservation
  * type safety of STLC ([`STLC.lean`](lean/STLC.html))
*
  * [Ch. 20](chapter-20/index.html)
  * 20
  * Products, sums and Curry–Howard
  * safety extends; proofs as programs ([`STLC.lean`](lean/STLC.html))
*
  * [Ch. 21](chapter-21/index.html)
  * 21
  * `fix`, recursive types and ADTs
  * preservation for `fix`; iso- vs equi-recursive types
*
  * [Ch. 22](chapter-22/index.html)
  * 22
  * Type checking, constraints and unification
  * unification soundness, completeness and termination ([`Unify.lean`](lean/Unify.html))
*
  * [Ch. 23](chapter-23/index.html)
  * 23
  * Let-polymorphism
  * Hindley–Milner generalization
*
  * [Ch. 24](chapter-24/index.html)
  * 24
  * Subtyping and variance
  * progress and preservation under subsumption; algorithmic subtyping ([`Subtyping.lean`](lean/Subtyping.html))
*
  * [Ch. 25](chapter-25/index.html)
  * 25
  * Mutable references and value restriction
  * preservation under store-typing extension $`\Sigma\subseteq\Sigma'`
*
  * [Ch. 26](chapter-26/index.html)
  * 26
  * System F and existential types
  * parametric polymorphism and abstract types
*
  * [Ch. 27](chapter-27/index.html)
  * 27
  * Exceptions and CPS
  * progress with uncaught exceptions; type-preserving CPS translation and `callcc`
*
  * [Ch. 28](chapter-28/index.html)
  * 28
  * Linear and ownership types
  * context splitting, linear substitution, resource safety, and Rust ownership
*
  * [Ch. 29](chapter-29/index.html)
  * 29
  * Conclusion of Part 2
  * synthesis of safety results ([`Safety.lean`](lean/Safety.html)) and bridge to Part 3
:::

*II.5 Recurring proof techniques, limits, and bridge to Part 3.* Alongside structural induction ([Chapter 1](chapter-01/index.html)) and induction on derivations ([Chapter 3](chapter-03/index.html)), Part 2 adds four staple tools: (1) induction on term size modulo alpha-equivalence ([Chapter 14](chapter-14/index.html)); (2) induction on typing derivations ([Chapters 17–29](chapter-17/index.html)); (3) inversion and canonical forms; and (4) the typed substitution lemma generalized over arbitrary contexts ([Chapter 18](chapter-18/index.html)), echoed by store-typing extension in [Chapter 25](chapter-25/index.html) and disjoint context splitting in [Chapter 28](chapter-28/index.html). Syntactic type safety leaves three questions open—termination (why pure STLC terminates even though safety allows divergence), program equivalence (when two implementations of an abstract type are indistinguishable), and mathematical meaning for recursive programs. Part 3 answers them in turn: [Chapter 30](chapter-30/index.html) proves representation independence via binary logical relations (with unary strong normalization planned ahead of it as v2.0 Chapter 30), [Chapter 31](chapter-31/index.html) studies expression folds and initial algebras, and [Chapters 32–36](chapter-32/index.html) build domain theory and computational adequacy for PCF.

{include 1 PLBook.Ch01}

{include 1 PLBook.Ch02}

{include 1 PLBook.Ch03}

{include 1 PLBook.Ch04}

{include 1 PLBook.Ch05}

{include 1 PLBook.Ch06}

{include 1 PLBook.Ch07}

{include 1 PLBook.Ch08}

{include 1 PLBook.Ch09}

{include 1 PLBook.Ch10}

{include 1 PLBook.Ch11}

{include 1 PLBook.Ch12}

{include 1 PLBook.Ch13}

{include 1 PLBook.Ch14}

{include 1 PLBook.Ch15}

{include 1 PLBook.Ch16}

{include 1 PLBook.Ch17}

{include 1 PLBook.Ch18}

{include 1 PLBook.Ch19}

{include 1 PLBook.Ch20}

{include 1 PLBook.Ch21}

{include 1 PLBook.Ch22}

{include 1 PLBook.Ch23}

{include 1 PLBook.Ch24}

{include 1 PLBook.Ch25}

{include 1 PLBook.Ch26}

{include 1 PLBook.Ch27}

{include 1 PLBook.Ch28}

{include 1 PLBook.Ch29}

{include 1 PLBook.Ch30}

{include 1 PLBook.Ch31}

{include 1 PLBook.Ch32}

{include 1 PLBook.Ch33}

{include 1 PLBook.Ch34}

{include 1 PLBook.Ch35}

{include 1 PLBook.Ch36}

{include 1 PLBook.AppA1}

{include 1 PLBook.AppA2}

{include 1 PLBook.AppA3}

{include 1 PLBook.AppA4}

{include 1 PLBook.AppA5}

{include 1 PLBook.AppA6}

{include 1 PLBook.AppA7}

{include 1 PLBook.LanguageCard}

{include 1 PLBook.MachineCard}

{include 1 PLBook.LambdaCard}

{include 1 PLBook.Glossary}
