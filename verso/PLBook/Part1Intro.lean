import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 1 Introduction" =>
%%%
tag := "part-1"
file := "part-1"
number := false
%%%

:::chapterGuide
*In this part.* Part 1 (Chapters 1–13): all three branches of semantics for one language, IMP.

*From the Preface.* The Preface drew the whole map (Table P.1). Here we zoom into its first region.

*Next.* [Chapter 1](chapter-01/index.html). [Chapter 13](chapter-13/index.html) closes Part 1 and points to [Appendix A](appendix-a1/index.html) and to [Part 2](part-2/index.html).
:::

# I.1 The question of Part 1
%%%
tag := "part-1-s1"
number := false
%%%

Part 1 answers one question: _what does an IMP program mean, and why do three different descriptions of that meaning agree?_ We keep the language fixed and change only the style of description, so every difference we observe comes from the style and not from the language. The question splits into five.

Use the same assignment `x := x + 1` in all three accounts. Operational semantics asks how the assignment runs from a given state. With $`\sigma(x)=1`, it reads $`1`, adds $`1`, and produces $`\sigma[x\mapsto2]`. Denotational semantics asks which mathematical function describes the command on every input state. Its answer here is $`\rho\mapsto\rho[x\mapsto\rho(x)+1]`. Axiomatic semantics asks which specification the command satisfies. For example, every terminating run starting with $`x=1` ends with $`x=2`.

1. What is a run, and what is its result? ([Chapters 1–3](chapter-01/index.html), big-step)
2. What happens along a run, including a run that never ends? ([Chapters 4–5](chapter-04/index.html), small-step)
3. When are two programs the same? ([Chapter 6](chapter-06/index.html), revisited in [Chapter 9](chapter-09/index.html))
4. Can the meaning of a loop be defined directly as a mathematical object? ([Chapters 7–9](chapter-07/index.html), denotational)
5. How can we prove that a program meets its specification without running it? ([Chapters 10–12](chapter-10/index.html), axiomatic)

[Chapter 13](chapter-13/index.html) puts the answers side by side and shows how they support the compiler and analyses of [Appendix A](appendix-a1/index.html).

# I.2 Where each semantics lives and how chapters depend on each other
%%%
tag := "part-1-s2"
number := false
%%%

In Table I.1, ● marks the main subject of a chapter and ○ marks a semantics in a supporting role. The main dependency spine runs 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8 → 9 → 13 (with Ch. 3’s partial-function view motivating Ch. 7, and Ch. 2 feeding directly into Ch. 9); in parallel, Ch. 1–2 feed the axiomatic track 10 → 11 → 12 → 13, and Ch. 13 bridges to Appendix A.

*Table I.1 (Semantics by chapter).*

:::table +header
*
  * Ch.
  * Topic
  * Big-step
  * Small-step
  * Denotational
  * Axiomatic
*
  * [1](chapter-01/index.html)
  * Arithmetic expressions
  * ● (§1.3)
  * —
  * ○ ($`\mathrm{eval}`, §1.2)
  * —
*
  * [2](chapter-02/index.html)
  * Big-step semantics of commands
  * ●
  * —
  * —
  * —
*
  * [3](chapter-03/index.html)
  * Determinacy and semantics map
  * ●
  * —
  * ○ (partial function)
  * —
*
  * [4](chapter-04/index.html)
  * Small-step, infinite paths
  * ○ (contrast)
  * ●
  * —
  * —
*
  * [5](chapter-05/index.html)
  * Big-step ↔ small-step
  * ●
  * ●
  * —
  * —
*
  * [6](chapter-06/index.html)
  * Program equivalence, congruence
  * ●
  * ○ (loop unfolding)
  * ○ (bridge)
  * —
*
  * [7–8](chapter-07/index.html)
  * State transformers, least fixed point
  * —
  * —
  * ●
  * —
*
  * [9](chapter-09/index.html)
  * Denotational ↔ operational
  * ●
  * —
  * ●
  * —
*
  * [10–11](chapter-10/index.html)
  * Hoare logic, invariants, VCG
  * ○ (validity)
  * —
  * —
  * ●
*
  * [12](chapter-12/index.html)
  * Total correctness, $`\mathrm{wp}`
  * ○ (termination)
  * —
  * —
  * ●
*
  * [13](chapter-13/index.html)
  * Conclusion of Part 1
  * ○
  * ○
  * ○
  * ○
:::

# I.3 What Chapters 1–2 build
%%%
tag := "part-1-s3"
number := false
%%%

[Chapters 1–13](chapter-01/index.html) share the same chapter layout: a single unified numbering counter per chapter, a three-line chapter guide and a concise `Lean 4` module note at the top, and collapsible Lean 4 formalization cards beneath every machine-checked result. This section reads Chapters 1–2 against the Part 1 map.

In *Chapter 1*, expressions are finite trees given by an inductive definition (Definition 1.1), and structural induction proves claims about all of them. A state is a total function $`\sigma:\mathrm{Name}\to\mathbb Z` with update $`\sigma[x\mapsto n]` (Definition 1.2). The chapter gives two descriptions of an expression’s value: the function $`\mathrm{eval}` (Definition 1.3, §1.2) and the evaluation rules for $`\sigma\vdash e\Downarrow n` (Definition 1.5, §1.3), compared side by side in Table 1.1.

Section 1.4 proves that the rules derive exactly the value $`\mathrm{eval}` computes (Theorem 1.7, Corollary 1.8), and §1.5 shows that the value depends only on the free variables (Definition 1.9, Lemma 1.10, Corollary 1.11). Against the Part 1 map, $`\mathrm{eval}` is already a small denotational semantics: putting $`[\![e]\!](\sigma)=\mathrm{eval}(e,\sigma)` yields the compositional equation

$$`[\![e_1+e_2]\!](\sigma)=[\![e_1]\!](\sigma)+[\![e_2]\!](\sigma),`

so the meaning of a sum is determined by the meanings of its parts. The rules of §1.3 form a big-step operational semantics, and §1.4 is the book’s first agreement theorem.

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

Chapter 2 leaves three questions open, and the following chapters answer them in order:

1. *Is the execution relation deterministic?* [Chapter 3](chapter-03/index.html) proves that it is.
2. *What happens during a run that never finishes?* A diverging command has no big-step derivation; [Chapter 4](chapter-04/index.html#ch04-s1) follows it step by step as an infinite path.
3. *Can we compute the meaning of a command by recursion on its syntax?* For `while`, the natural equation defines the loop’s meaning in terms of itself; [Chapters 7–8](chapter-07/index.html#ch07-s1) solve that equation with a least fixed point.

We begin in [Chapter 1](chapter-01/index.html) with simple arithmetic expressions, comparing how we compute their values with how we justify those values using rules.
