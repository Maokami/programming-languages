import PLBook.Disclosure
import PLBook.Part1Intro
import PLBook.Part2Intro
import PLBook.Part3Intro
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
import PLBook.Ch37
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

Run two assignments by hand. After `x := 1`, x holds 1. Then `y := x + 3` reads that 1 and stores 4 in y. At the end, x is 1 and y is 4. Do you want to see the state between the two assignments, or only the final state? For a first encounter with the notation, start with [Chapter 1, §1.1](chapter-01/index.html#ch01-s1) and use its symbol table to read one judgment.

*P.1 Three ways to say what a program means.* We can make the meaning of a program precise in more than one way. Take the command `x := 1; y := x + 3` started in a state $`\sigma`. Here are four ways to record what it does.

* *Big-step operational.* $`\sigma\vdash(x:=1;\,y:=x+3)\Downarrow\sigma[x\mapsto1][y\mapsto4]`. The whole run is related to its final state.
* *Small-step operational.* $`\langle x:=1;\,y:=x+3,\ \sigma\rangle\to^*\langle y:=x+3,\ \sigma[x\mapsto1]\rangle\to^*\langle\mathsf{skip},\ \sigma[x\mapsto1][y\mapsto4]\rangle`. The run is a path of configurations, so the middle state is visible.
* *Denotational.* $`[\![x:=1;\,y:=x+3]\!]` is the function $`\sigma\mapsto\sigma[x\mapsto1][y\mapsto4]`. We obtain it by composing the meanings of the two assignments.
* *Axiomatic.* $`\{\mathsf{true}\}\ x:=1;\,y:=x+3\ \{y=4\}`. This is a promise about every final state. Rules about assertions derive it without mentioning runs.

All four agree about this program. They differ in what they make easy to state and to prove. For this reason [Part 1](part-1/index.html) develops all of them for one small imperative language, IMP. Operational semantics comes in two styles, so the book speaks of _three branches_ of semantics and Table P.1 has four columns.

*Table P.1 (The three branches of semantics).*

:::table +header
*
  * Aspect
  * Operational: big-step
  * Operational: small-step
  * Denotational
  * Axiomatic
*
  * Defined object
  * An inductively defined relation $`\sigma\vdash c\Downarrow\sigma'` between a command, an initial state and a final state (Ch. 2)
  * A transition relation $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle` between configurations; a run is a finite or infinite path (Ch. 4)
  * A state transformer $`[\![c]\!]:\Sigma\to\Sigma_\bot` defined by structural recursion, with loops as least fixed points (Ch. 7–8)
  * Hoare triples $`\{P\}\,c\,\{Q\}` and a proof system that derives them (Ch. 10–12)
*
  * Main results
  * Properties of all terminating runs, by induction on derivations: determinacy (Ch. 3), program equivalences (Ch. 6)
  * Progress, properties of single steps, existence of infinite paths, agreement with big-step (Ch. 4–5)
  * Equations between meanings, agreement with operational semantics (Ch. 9)
  * Partial and total correctness of particular programs, soundness of the rules (Ch. 10–12)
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

Choose a reading path and use its final task to check your understanding.

* *Introductory core (15 chapters).* [Chapters 1–13](chapter-01/index.html) → [14–15](chapter-14/index.html). Explain a small IMP run using several kinds of semantics and trace how evaluation strategy changes the behavior of a lambda term. For type safety, continue with [Chapters 16–19](chapter-16/index.html).
* *Type systems.* [Chapters 1–3](chapter-01/index.html) → [14–29](chapter-14/index.html). Explain substitution, progress and preservation, then name the extra premises needed for inference, polymorphism, references, abstract types and ownership. Before Part 3, return to [Chapters 4–13](chapter-04/index.html).
* *Compilers and static analysis.* [Chapters 1–13](chapter-01/index.html) → [§32.3, Theorem 32.4 (fold for expressions)](chapter-32/index.html#ch32-s2) → [Appendix A.1–A.7](appendix-a1/index.html). Give the initial program counter and stack for a compiled run, then explain which results or observations compilation and optimization preserve. The categorical treatment in Chapter 32 is further reading.
* *Complete book.* [Chapters 1–37](chapter-01/index.html) → [Appendix A.1–A.7](appendix-a1/index.html). Use results from each part to explain how execution, typing, meaning and observation fit together and where those connections stop.

*P.2 The map of the book.* The book progresses from imperative semantics ([Part 1](part-1/index.html), Ch. 1–13) to functions, types, polymorphism, subtyping, mutable state, control, and linear/ownership types ([Part 2](part-2/index.html), Ch. 14–29), and then to logical relations, initial algebras, domain theory and PCF ([Part 3](part-3/index.html), Ch. 30–37, drawing on the fixed points of Ch. 7–8). [Appendix A](appendix-a1/index.html) (A.1–A.7) builds a stack-machine compiler and static analyses on top of Part 1.

*Table P.2 (Parts and their questions).*

:::table +header
*
  * Part
  * Chapters
  * Core question
  * Main tools
*
  * Part 1 · IMP and Three Semantics
  * 1–13
  * What does an imperative program mean, and why do three descriptions agree?
  * structural induction, induction on derivations, least fixed points, Hoare logic
*
  * Part 2 · Functions and Types
  * 14–29
  * What can a type guarantee before a program runs?
  * substitution, CEK machine, progress and preservation, unification, subtyping, CPS, ownership
*
  * Part 3 · Logical Relations and PCF
  * 30–37
  * When can a program tell two implementations apart, and how does the meaning of a recursive program relate to its execution?
  * logical relations, initial algebras, domains, fixed-point induction
*
  * Appendix A · IMP Compiler and Static Analysis
  * A.1–A.7
  * Do compilation and optimization preserve a program’s results?
  * machine runs that reproduce source runs, abstract interpretation
:::

*P.3 How to read this book.* Each chapter fits a one-hour seminar or a self-study session: read Chapters 1–37 in order, or take a types-first path from Chapters 1–3 directly to [Part 2](part-2/index.html) (returning to Chapters 4–13 before [Part 3](part-3/index.html)), and read [Appendix A](appendix-a1/index.html) after Chapter 13 for compiler and analysis proofs. Throughout [Chapters 1–37](chapter-01/index.html), each chapter opens with a short chapter guide (_In this chapter / Prerequisites / Next_) and a concise `Lean 4` module note, places collapsible Lean 4 formalization cards directly beneath machine-checked results, and ends with exercises and _Sources and Formalization_.

Three reference cards collect the rules: the [IMP card](imp-card/index.html) for Part 1, the [stack machine card](machine-card/index.html) for Appendix A, and the [lambda calculus card](lambda-card/index.html) for Parts 2–3. The [glossary](glossary/index.html) gives the Korean equivalent of each technical term, and _Sources and Formalization_ tells you, result by result, whether a proof is checked in Lean or given on paper only. Begin with the [Part 1 Introduction](part-1/index.html) or go straight to [Chapter 1](chapter-01/index.html).

{include 1 PLBook.Part1Intro}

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

{include 1 PLBook.Part2Intro}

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

{include 1 PLBook.Part3Intro}

{include 1 PLBook.Ch30}

{include 1 PLBook.Ch31}

{include 1 PLBook.Ch32}

{include 1 PLBook.Ch33}

{include 1 PLBook.Ch34}

{include 1 PLBook.Ch35}

{include 1 PLBook.Ch36}

{include 1 PLBook.Ch37}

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
