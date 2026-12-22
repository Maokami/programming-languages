import PLBook.Disclosure
import PLBook.IMP.Determinacy

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Inversion, Determinacy, and the Map of Semantics" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

:::chapterGuide
*In this chapter.* Part 1 · operational semantics · big-step branch. This is the last big-step chapter before the small-step chapters ([Chapter 4](chapter-04/index.html#ch04-s1) and [Chapter 5](chapter-05/index.html#ch05-s1)).

*Limit of Chapter 2.* $`\Downarrow` is a relation defined by six inference rules. Nothing so far guarantees that a command and an initial state have at most one final state.

*Next.* We prove determinacy but not totality. Divergence, the reason totality fails, is invisible to big-step judgments, so the small-step chapter follows a run one transition at a time.
:::

*Lean 4* · [Determinacy.lean](lean/Determinacy.html) (9 declarations; derivation induction is built into Lean)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [inversion](glossary/index.html#term-inversion)
  * —
  * Recover premises by inspecting the possible last rules.
  * [Chapter 1](chapter-01/index.html#ch01-s4)
*
  * [induction on derivations](glossary/index.html#term-induction-on-derivations)
  * $`P(D)`
  * Use the strictly smaller trees above the last rule.
  * [Chapter 1](chapter-01/index.html#ch01-s5)
*
  * [command determinacy](glossary/index.html#term-command-determinacy)
  * —
  * A fixed command started in a fixed initial state has at most one final state.
  * [Chapter 3](chapter-03/index.html#ch03-s2)
*
  * [partial function and its graph](glossary/index.html#term-partial-function-and-its-graph)
  * —
  * An input can have zero or one output.
  * [Chapter 3](chapter-03/index.html#ch03-s3)
*
  * [totality](glossary/index.html#term-totality)
  * —
  * Every input has an output.
  * [Chapter 1](chapter-01/index.html#ch01-s5)
:::

# Bridge: what Chapters 1–2 built, and the map of semantics
%%%
tag := "ch03-bridge"
%%%

*Motivation.* Chapter 1 gave arithmetic expressions two descriptions. The function $`\mathrm{eval}(e,\sigma)` computes an integer by structural recursion on $`e`. The judgment $`\sigma\vdash e\Downarrow n` is defined by inference rules. [Chapter 1, Theorem 1.7](chapter-01/index.html#ch01-s5) tied every derivation to the function, and Corollary 1.8 concluded that each expression has exactly one value in each state. Uniqueness came almost for free: a function returns one value for each input.

Chapter 2 built commands on top of expressions and defined $`\sigma\vdash c\Downarrow\sigma'` by six inference rules ([Definition 2.3](chapter-02/index.html#ch02-s2)). No function stands behind this judgment. It is a _relation_: the least set of triples closed under the rules. A relation may link one input to several outputs, or to none. [Chapter 2, §2.4](chapter-02/index.html#ch02-s4) already showed that $`\Omega=\mathsf{while\ true\ do\ skip}` links every state to nothing. This chapter asks the opposite question: can a command link one state to _two different_ final states? Proving that it cannot is the same as proving that $`\Downarrow`, for each fixed command, is the graph of a partial function.

*Table 3.A (Function versus relation).*

:::table +header
*
  * Aspect
  * Chapter 1: $`\mathrm{eval}(e,\sigma)`
  * Chapter 2: $`\sigma\vdash c\Downarrow\sigma'`
*
  * Defined by
  * structural recursion on $`e`
  * six inference rules (an inductively defined relation)
*
  * At most one result?
  * automatic: it is a function
  * must be proved (Theorem 3.7)
*
  * At least one result?
  * yes: $`\mathrm{eval}` is total
  * no: $`\Omega` has none (Example 3.10)
*
  * Main proof tool
  * structural induction on $`e`
  * induction on derivations (Lemma 3.5)
:::

*The map.* The semantics of programming languages has three branches. _Operational semantics_ describes how a program runs; it comes in a big-step form, which relates a whole run to its result, and a small-step form, which relates successive configurations. _Denotational semantics_ assigns each program a mathematical object, built compositionally from the objects of its parts. _Axiomatic semantics_ describes a program by the assertions about states that it guarantees. Part 1 studies all three for the single language IMP, so that they can be compared on the same programs. Part 2 then turns to functions, types, control and effects; Part 3 to logical relations, domains and PCF.

*Table 3.B (Map of Part 1).*

:::table +header
*
  * Branch
  * Central object
  * Question it answers
  * Chapters
*
  * Operational, big-step
  * $`\sigma\vdash c\Downarrow\sigma'`
  * Which final state does a complete run reach?
  * 1–3
*
  * Operational, small-step
  * $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`
  * What happens at each step, including infinite runs?
  * 4–5
*
  * Program equivalence
  * $`c\equiv c'`
  * When do two commands behave alike?
  * 6
*
  * Denotational
  * state transformer $`\Sigma\to\Sigma_\bot`
  * Which mathematical function does $`c` denote?
  * 7–9
*
  * Axiomatic
  * $`\{P\}\,c\,\{Q\}`
  * Which properties of states does $`c` guarantee?
  * 10–12
*
  * Wrap-up, Appendix A
  * compiler, static analyses
  * How are the semantics used?
  * 13
:::

*IMP syntax and rules recalled.* Throughout this chapter we work with the IMP syntax and big-step semantics already defined in Chapters 1–2 (and collected on the IMP card, [A.1](imp-card/index.html#imp-a1)–[A.5](imp-card/index.html#imp-a5)): arithmetic expressions and states ([Chapter 1, Definitions 1.1–1.3](chapter-01/index.html#ch01-s1)), Boolean expressions and commands ([Chapter 2, Definitions 2.1–2.2](chapter-02/index.html#ch02-s1)), and the six rules of the execution judgment $`\sigma\vdash c\Downarrow\sigma'` ([Chapter 2, Definition 2.3](chapter-02/index.html#ch02-s2)): (Skip) and (Asgn) have no execution premises, (Seq) links two premises through an intermediate state $`\sigma_1`, (If) runs the branch $`k` chosen by $`B(b,\sigma)`, and (WhileF) and (WhileT) test the side condition $`B(b,\sigma)=\mathsf{false}` or $`\mathsf{true}` on $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`. Only the execution judgments above a rule bar require subderivations.

*Definition 3.1 (Deterministic, total, partial function).* Let $`R\subseteq X\times Y` be a relation.

1. $`R` is _deterministic_ if $`(x,y)\in R` and $`(x,y')\in R` imply $`y=y'`.
2. $`R` is _total_ if every $`x\in X` has some $`y` with $`(x,y)\in R`.
3. A _partial function_ from $`X` to $`Y` assigns at most one output to each input; its _graph_ is the set of its input–output pairs. A relation is deterministic exactly when it is the graph of a partial function.

A command $`c` is _deterministic_ when the relation $`\{(\sigma,\sigma')\mid\sigma\vdash c\Downarrow\sigma'\}` is deterministic.

# Inversion: reading a tree backwards
%%%
tag := "ch03-inversion"
%%%

*Example 3.2 (Two trees for one command).* Run `x := 1; x := 2` twice from the same state $`\sigma`, naming the intermediate states independently. In $`D` call them $`\sigma_1` and $`\sigma'`; in $`E` call them $`\sigma_2` and $`\sigma''`.

$$`D:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_1}\qquad\dfrac{}{\sigma_1\vdash x:=2\Downarrow\sigma'}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma'}`

$$`E:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_2}\qquad\dfrac{}{\sigma_2\vdash x:=2\Downarrow\sigma''}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma''}`

Cover the top of $`E` and look only at its conclusion. Which rule could have placed a semicolon outermost? (Skip), (Asgn) and (If) conclude with commands of their own shapes, and both loop rules conclude with a while command. Only (Seq) fits. So even unseen, $`E` contains a tree for `x := 1` and a tree for `x := 2`, joined at some state. Uncover the conclusion of the left subtree: only (Asgn) fits, so its output is $`\sigma[x\mapsto1]`. Hence $`\sigma_1=\sigma_2=\sigma[x\mapsto1]`, and the right leaves give $`\sigma'=\sigma_1[x\mapsto2]=\sigma_2[x\mapsto2]=\sigma''`.

This backward reading is *inversion* ([Chapter 1, §1.3](chapter-01/index.html#ch01-s4)). Applying a rule moves from premises to a conclusion; inversion moves from a derivable conclusion to the premises that must have produced it. In Chapter 1 it recovered how the parts of an expression were evaluated; here it recovers the state passed from one command to the next.

:::annotatedFormula
*Reading sequence inversion*

$$`\sigma\vdash(c_1;c_2)\Downarrow\sigma'\ \Longrightarrow\ \exists\sigma_1,\ \sigma\vdash c_1\Downarrow\sigma_1\ \land\ \sigma_1\vdash c_2\Downarrow\sigma'`

* Begin with a derivation of the judgment on the left. The outer semicolon picks the (Seq) rule.
* $`\sigma_1` is the witness recovered from the last rule. It is the first command’s output and the second command’s input.
* The two judgments on the right come with premise trees. They account for the same final state $`\sigma'` as the original tree.
:::

*Lemma 3.3 (Inversion for execution).* Let $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`.

1. If $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`, then $`\sigma'=\sigma`.
2. If $`\sigma\vdash(c_1;c_2)\Downarrow\sigma'`, then there is $`\sigma_1` with $`\sigma\vdash c_1\Downarrow\sigma_1` and $`\sigma_1\vdash c_2\Downarrow\sigma'` ([Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3)).
3. If $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\Downarrow\sigma'`, then $`\sigma\vdash k\Downarrow\sigma'` for the branch $`k` selected by $`B(b,\sigma)`.
4. If $`\sigma\vdash W\Downarrow\sigma'`, then either $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`, or $`B(b,\sigma)=\mathsf{true}` and there is $`\sigma_1` with $`\sigma\vdash c_1\Downarrow\sigma_1` and $`\sigma_1\vdash W\Downarrow\sigma'`.

*Proof.* A derivation ends with some rule of [Chapter 2, Definition 2.3](chapter-02/index.html#ch02-s2) whose conclusion matches the judgment. For skip, sequence and conditional, exactly one rule has a conclusion of that shape, and its premises are the ones listed. For a loop two rules match, (WhileF) and (WhileT); their side conditions name the two values of $`B(b,\sigma)`, and since $`B` is a function exactly one of them holds. $`\square`

:::disclosure
Lean 4 formalization · skipInversion, sequenceExecution, ifInversion, whileInversion

```signature
theorem PLBook.IMP.skipInversion
    {s t : PLBook.IMP.store} (run : PLBook.IMP.cexec s .SKIP t) : t = s
```

```signature
theorem PLBook.IMP.sequenceExecution
    {s : PLBook.IMP.store} {c d : PLBook.IMP.com} {t : PLBook.IMP.store} :
    PLBook.IMP.cexec s (.SEQ c d) t ↔
      ∃ u, PLBook.IMP.cexec s c u ∧ PLBook.IMP.cexec u d t
```

```signature
theorem PLBook.IMP.ifInversion
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {c d : PLBook.IMP.com}
    {t : PLBook.IMP.store} (run : PLBook.IMP.cexec s (.IFTHENELSE b c d) t) :
    PLBook.IMP.cexec s (if PLBook.IMP.beval s b then c else d) t
```

```signature
theorem PLBook.IMP.whileInversion
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {c : PLBook.IMP.com}
    {t : PLBook.IMP.store} (run : PLBook.IMP.cexec s (.WHILE b c) t) :
    (PLBook.IMP.beval s b = false ∧ t = s) ∨
      (PLBook.IMP.beval s b = true ∧ ∃ u, PLBook.IMP.cexec s c u ∧ PLBook.IMP.cexec u (.WHILE b c) t)
```

`sequenceExecution` is the biconditional (`↔`) of Chapter 2, Lemma 2.6. Here we use its forward direction to recover the intermediate state and the two component derivations. The reverse direction joins those derivations with `cexec_seq`. The proof of each inversion direction starts with `cases run`, which rules out constructors whose command shape does not match and exposes the premises of the remaining cases. [skipInversion](lean/Determinacy.html#skipInversion) · [sequenceExecution](lean/Determinacy.html#sequenceExecution) · [ifInversion](lean/Determinacy.html#ifInversion) · [whileInversion](lean/Determinacy.html#whileInversion)
:::

*Lemma 3.4 (Assignment result).* For all $`\sigma,x,e,\sigma'`, if $`\sigma\vdash x:=e\Downarrow\sigma'` then $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`.

*Proof.* (Asgn) is the only rule of [Chapter 2, Definition 2.3](chapter-02/index.html#ch02-s2) whose conclusion is an assignment. A derivation of $`\sigma\vdash x:=e\Downarrow\sigma'` therefore consists of that rule alone, and its conclusion forces $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. $`\square`

:::disclosure
Lean 4 formalization · assignmentResult

```signature
theorem PLBook.IMP.assignmentResult
    {s : PLBook.IMP.store} {x : PLBook.IMP.ident} {a : PLBook.IMP.aexp}
    {t : PLBook.IMP.store} (run : PLBook.IMP.cexec s (.ASSIGN x a) t) :
    t = PLBook.IMP.update x (PLBook.IMP.aeval s a) s
```

Case analysis on `run` leaves only the `cexec_assign` constructor, closing the goal by `rfl`. [View full proof in Determinacy.lean](lean/Determinacy.html#assignmentResult)
:::

Notice what inversion does _not_ say: it recovers the premises of one given tree, but it does not by itself compare two trees. That comparison needs induction.

# Two kinds of induction
%%%
tag := "ch03-s1"
%%%

Recall from [Chapter 2, Definition 2.8](chapter-02/index.html#ch02-s4) the _height_ of a derivation: zero for a rule without execution premises, and one plus the largest height of the immediate execution subderivations otherwise. In Example 3.2 each leaf has height 0 and each root height 1.

*Lemma 3.5 (Induction on execution derivations).* Let $`P` be a property of derivations. Suppose that for every rule of [Chapter 2, Definition 2.3](chapter-02/index.html#ch02-s2) and every derivation $`D` ending with that rule, $`P(D)` follows from $`P(D_i)` for all immediate execution subderivations $`D_i` of $`D`. Then $`P(D)` holds for every derivation $`D`.

*Proof.* We show by strong induction on $`h\in\mathbb N` that $`P(D)` holds for every $`D` of height $`h`.

1. Fix $`h` and assume $`P(D')` for every derivation $`D'` of height less than $`h`.
2. Let $`D` have height $`h`. If its last rule is (Skip), (Asgn) or (WhileF), it has no execution premises and the hypothesis of the lemma gives $`P(D)` outright.
3. Otherwise each immediate execution subderivation $`D_i` has height at most $`h-1` by the definition of height, so step 1 supplies $`P(D_i)`.
4. The hypothesis for the last rule turns these into $`P(D)`. $`\square`

The six rules give six cases. (Skip), (Asgn) and (WhileF) give no induction hypotheses, (If) gives one, and (Seq) and (WhileT) give two each. For (WhileT) the schema reads

$$`\frac{\begin{gathered}D_1:\sigma\vdash c_1\Downarrow\sigma_1\qquad D_2:\sigma_1\vdash W\Downarrow\sigma'\\P(D_1)\qquad P(D_2)\end{gathered}}{P(D)}\qquad(D:\sigma\vdash W\Downarrow\sigma').`

*Example 3.6 (Where structural induction on commands stalls).* Try to prove determinacy by structural induction on $`c`. In the case $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1` the only immediate subcommand is $`c_1`, so we get an induction hypothesis about the body. But after one iteration the remaining run is again a run of $`W`, from the new state $`\sigma_1`. Structural induction gives no induction hypothesis about $`W` itself, because $`W` is not smaller than $`W`. Induction on derivations does: $`D_2` runs the same command $`W`, yet its tree is strictly lower than $`D`.

*Table 3.C (Structural induction versus induction on derivations).*

:::table +header
*
  * Aspect
  * Structural induction on $`c`
  * Induction on derivations $`D`
*
  * Objects
  * syntax trees of commands
  * execution trees
*
  * Cases
  * 5 constructors
  * 6 rules
*
  * Induction hypotheses for
  * immediate subcommands
  * immediate premise derivations
*
  * What decreases
  * size of the command
  * height of the derivation
*
  * Loop case
  * induction hypothesis for the body only
  * induction hypotheses for the body run and for the rest of the loop run
*
  * Determinacy
  * stalls at the loop
  * succeeds (Theorem 3.7)
*
  * Test case
  * An expression $`e_1+e_2` gives hypotheses for $`e_1` and $`e_2`.
  * The recursive premise of (WhileT) gives a hypothesis for a shorter run of the same $`W`.
:::

# Determinacy
%%%
tag := "ch03-s2"
%%%

*Theorem 3.7 (Determinacy).* For every $`c,\sigma,\sigma',\sigma''`, if $`\sigma\vdash c\Downarrow\sigma'` and $`\sigma\vdash c\Downarrow\sigma''`, then $`\sigma'=\sigma''`.

Before the proof we must choose the induction property. Return to the two trees of Example 3.2, and let $`D_1`, $`E_1` be their left leaves, both for the first command $`c_1`. The left leaf of $`D` ends in the intermediate state $`\sigma_1`; the left leaf of $`E` ends in the intermediate state $`\sigma_2`, not in the final state $`\sigma''`. To compare the left leaves first, the induction hypothesis about $`D_1` must accept $`E_1`.

*Example 3.8 (Fixing the final state fails).* Suppose we fix $`\sigma''` before the induction. For $`D:\sigma\vdash c\Downarrow\sigma'` we obtain the weaker property

$$`P_{\sigma''}(D)\coloneqq(\sigma\vdash c\Downarrow\sigma'')\Rightarrow\sigma'=\sigma''.`

For the first command of the sequence this reads $`P_{\sigma''}(D_1):(\sigma\vdash c_1\Downarrow\sigma'')\Rightarrow\sigma_1=\sigma''`. But $`E_1` ends in $`\sigma_2`. In Example 3.2, $`c_1` assigns 1 to $`x`, so $`\sigma_2=\sigma[x\mapsto1]`, whereas $`\sigma''=\sigma_2[x\mapsto2]`. Since $`\sigma_2(x)=1` and $`\sigma''(x)=2`, the two states differ, and $`E_1` cannot supply the premise $`\sigma\vdash c_1\Downarrow\sigma''`. The induction hypothesis is true but useless. Quantifying the final state _inside_ the property lets us use $`\sigma_2` here.

*Proof strategy.* We apply Lemma 3.5 to the first derivation only, with the induction property

$$`P(D)\coloneqq\forall\sigma'',\ (\sigma\vdash c\Downarrow\sigma'')\Rightarrow\sigma'=\sigma'',`

where $`\sigma,c,\sigma'` are read from the conclusion of $`D`. Three decisions shape the proof. (i) We induct on $`D`, not on $`c`, because of Example 3.6. (ii) We keep $`\sigma''` universally quantified, because of Example 3.8; each premise induction hypothesis can then be instantiated at whatever final state the matching premise of the second tree has. (iii) The second derivation is never inducted on; we only invert it (Lemma 3.3). Each premise starts in its own state, which we read from its own conclusion; in Chapter 1, by contrast, one state stayed fixed throughout an expression derivation.

*Proof.* By Lemma 3.5 it suffices to treat the last rule of $`D`. In each case fix $`\sigma''` and a second derivation $`E:\sigma\vdash c\Downarrow\sigma''`; we show $`\sigma'=\sigma''`. We name bound states $`\sigma'''` to keep them apart from the fixed $`\sigma''`.

*Case (Skip).* Then $`\sigma'=\sigma`, and Lemma 3.3(1) applied to $`E` gives $`\sigma''=\sigma`.

*Case (Asgn).* Lemma 3.4 applied to $`D` and to $`E` gives $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]=\sigma''`.

*Case (Seq).* Here $`c=c_1;c_2`, and for some $`\sigma_1` the premises are $`D_1:\sigma\vdash c_1\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`, with induction hypotheses

$$`\begin{aligned}
P(D_1)&:\ \forall\sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow\sigma_1=\sigma''',\\
P(D_2)&:\ \forall\sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''.
\end{aligned}`

1. Invert $`E` by Lemma 3.3(2): there are $`\sigma_2`, $`E_1:\sigma\vdash c_1\Downarrow\sigma_2` and $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`.
2. Instantiate $`P(D_1)` at $`\sigma'''=\sigma_2` and apply it to $`E_1`. This gives $`\sigma_1=\sigma_2`.
3. Replace the starting state $`\sigma_2` of $`E_2` by $`\sigma_1`, using the equation of step 2 from right to left. Now $`E_2` proves $`\sigma_1\vdash c_2\Downarrow\sigma''`.
4. Instantiate $`P(D_2)` at $`\sigma'''=\sigma''` and apply it to the rewritten $`E_2`. This gives $`\sigma'=\sigma''`.

*Case (If).* Here $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`, and the premise is $`D_1:\sigma\vdash k\Downarrow\sigma'` with $`P(D_1):\forall\sigma''',\ (\sigma\vdash k\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''`. Inverting $`E` by Lemma 3.3(3) gives $`E_1:\sigma\vdash k\Downarrow\sigma''` _with the same $`k`_, since $`B` is a function of the guard and the common initial state. Applying $`P(D_1)` at $`\sigma''` to $`E_1` gives $`\sigma'=\sigma''`.

*Case (WhileF).* Then $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`. (WhileT) would require $`B(b,\sigma)=\mathsf{true}`, so by Lemma 3.3(4) $`E` also ends with (WhileF), and $`\sigma''=\sigma=\sigma'`.

*Case (WhileT).* Here $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`, $`B(b,\sigma)=\mathsf{true}`, and for some $`\sigma_1` the premises are $`D_1:\sigma\vdash c_1\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`, with induction hypotheses

$$`\begin{aligned}
P(D_1)&:\ \forall\sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow\sigma_1=\sigma''',\\
P(D_2)&:\ \forall\sigma''',\ (\sigma_1\vdash W\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''.
\end{aligned}`

1. Since $`B(b,\sigma)=\mathsf{true}`, $`E` cannot end with (WhileF). By Lemma 3.3(4) there are $`\sigma_2`, $`E_1:\sigma\vdash c_1\Downarrow\sigma_2` and $`E_2:\sigma_2\vdash W\Downarrow\sigma''`.
2. Apply $`P(D_1)` at $`\sigma'''=\sigma_2` to $`E_1`: $`\sigma_1=\sigma_2`.
3. As in the sequence case, rewrite $`E_2` right to left to obtain $`\sigma_1\vdash W\Downarrow\sigma''`.
4. Apply $`P(D_2)` at $`\sigma'''=\sigma''` to the rewritten $`E_2`: $`\sigma'=\sigma''`.

The induction hypothesis $`P(D_2)` concerns the very same command $`W`; this is exactly the induction hypothesis missing in Example 3.6.

This establishes $`P(D)` for every $`D`. Given the two derivations of the theorem, apply $`P(D)` at $`\sigma''` to $`E` to conclude $`\sigma'=\sigma''`. $`\square`

:::disclosure
Lean 4 formalization · deterministic

```signature
theorem PLBook.IMP.deterministic
    {s : PLBook.IMP.store} {c : PLBook.IMP.com} {t u : PLBook.IMP.store}
    (first : PLBook.IMP.cexec s c t) (other : PLBook.IMP.cexec s c u) : t = u
```

The proof runs `induction first generalizing u`, matching Example 3.8 by keeping the second final store universally quantified, and inverts `other` with `cases other` in each of the six cases. [View full proof in Determinacy.lean](lean/Determinacy.html#deterministic)
:::

# Scope: determinacy without totality
%%%
tag := "ch03-s3"
%%%

*Whole states.* Theorem 3.7 compares complete states, as functions ([A.2](imp-card/index.html#imp-a2)). Take $`x\neq y` and run `x := y; y := x + 1` from $`\sigma` and from $`\tau` with $`\sigma(y)=\tau(y)=5`. Both runs end with 5 at $`x` and 6 at $`y`, but if $`\sigma(z)\neq\tau(z)` for a third name $`z`, the final states still differ at $`z`. Step 3 of the sequence case relies on equality of whole states to substitute one intermediate state for the other.

*Corollary 3.9 (Execution is a partial function).* For each command $`c`, the relation $`\{(\sigma,\sigma')\mid\sigma\vdash c\Downarrow\sigma'\}` is the graph of a partial function from states to states.

*Proof.* By Theorem 3.7, for each $`\sigma` the set $`\{\sigma'\mid\sigma\vdash c\Downarrow\sigma'\}` is empty or a singleton. Define the function at $`\sigma` to be its unique element when there is one, and leave it undefined otherwise; its graph is the given relation (Definition 3.1). $`\square`

:::disclosure
Lean 4 formalization · execPartialFunction

```signature
theorem PLBook.IMP.execPartialFunction (c : PLBook.IMP.com) (s : PLBook.IMP.store) :
    ∀ t u, PLBook.IMP.cexec s c t → PLBook.IMP.cexec s c u → t = u
```

This one-line corollary delegates directly to `deterministic`, exposing the partial-function uniqueness property for each fixed command and initial store. [View full proof in Determinacy.lean](lean/Determinacy.html#execPartialFunction)
:::

*Example 3.10 (Divergence is deterministic but not total).* Let $`\Omega=\mathsf{while\ true\ do\ skip}`. The least-height argument of [Chapter 2, §2.4](chapter-02/index.html#ch02-s4) shows that no derivation of $`\sigma\vdash\Omega\Downarrow\sigma'` exists. From each state the set of final states is empty, so it has at most one element: $`\Omega` is deterministic, vacuously. It is not total. So the execution relation of IMP is deterministic but not total, the distinction already anticipated by [Chapter 1, Corollary 1.8](chapter-01/index.html#ch01-s5).

:::disclosure
Lean 4 formalization · omegaNoRun

```signature
theorem PLBook.IMP.omegaNoRun (s t : PLBook.IMP.store) :
    ¬ PLBook.IMP.cexec s (.WHILE .TRUE .SKIP) t
```

Generalizing the command with `generalize hc : com.WHILE .TRUE .SKIP = c at h` lets induction on `h` refute `cexec_while_done` by `simp [beval]` and pass the contradiction through the recursive loop hypothesis in `cexec_while_loop`. [View full proof in Determinacy.lean](lean/Determinacy.html#omegaNoRun)
:::

Why does one property hold and the other fail? Determinacy depends only on how the rules are shaped; totality depends on whether the rules can be applied finitely many times.

To test the distinction, compare `skip` with $`\Omega` at any state $`\sigma`. The former has one final state, $`\sigma`. For the latter, any putative finite tree would have to end in (WhileT) and contain a smaller tree for the same judgment, so a shortest tree cannot exist. In both cases there is at most one result. Only `skip` has a result.

*Table 3.D (Determinacy versus totality).*

:::table +header
*
  * Aspect
  * Determinacy (at most one result)
  * Totality (at least one result)
*
  * Holds for IMP commands?
  * yes (Theorem 3.7)
  * no (Example 3.10)
*
  * Reason
  * for each command shape at most one rule applies in a given state, and inputs of premises are fixed by earlier premises
  * a derivation must be finite; $`\Omega` would need an infinite tree
*
  * What breaks it
  * two rules applicable to the same configuration (Example 3.11)
  * a loop whose guard never becomes false
*
  * Proof method
  * induction on the first derivation
  * refutation by least height
:::

*Example 3.11 (A nondeterministic extension).* Extend IMP with `choose c or d`, with one rule taking any result of $`c` from $`\sigma` and another taking any result of $`d` from $`\sigma`. Then `choose (x := 0) or (x := 1)` has two final states differing at $`x`, so Theorem 3.7 fails. Also, `choose skip or Ω` has exactly one final state, its initial state, although choosing the loop runs forever. Theorem 3.7 only compares _terminating_ runs; it says nothing about whether a terminating run excludes an infinite one from the same input.

# Bridge to small-step semantics: what big-step cannot say
%%%
tag := "ch03-next"
%%%

A big-step judgment records only finished runs. Consequently:

1. It cannot distinguish a run that goes on forever from the absence of any applicable rule; both appear as the absence of a derivation.
2. It cannot express the claim left open by Example 3.11, that a terminating run excludes an infinite run from the same input.
3. It gives no intermediate states to reason about, which later chapters need for concurrency, exceptions and machine-level compilation.

[Chapter 4](chapter-04/index.html#ch04-s1) therefore introduces _configurations_ $`\langle c,\sigma\rangle`, pairs of a residual command and the current state, and a one-step _transition_ relation between them. A run becomes a finite or [infinite path](chapter-04/index.html#ch04-s3) of transitions, and divergence becomes a positive statement: an infinite path exists. That chapter proves that [each configuration has at most one successor](chapter-04/index.html#ch04-progress), the small-step counterpart of Theorem 3.7, and [Chapter 5](chapter-05/index.html#ch05-s1) proves that the two operational semantics agree on terminating runs.

The proof technique of this chapter also returns. Ask three questions of every such proof: which premises does inversion recover from the second tree? Which smaller trees of the first give induction hypotheses? Which states must those hypotheses let us choose? The last question reappears in the compiler chapters (Appendix A), where proofs about compiled code quantify over code positions and jump distances inside the induction property.

# Exercises
%%%
tag := "ch03-s4"
number := false
%%%

*3.1.* In the sequence case of Theorem 3.7, write the induction hypothesis for the run of $`c_2`, including its quantifier. Locate the equality that permits its use and state in which direction it is used.

*3.2.* Add `choose c or d` as in Example 3.11. (a) Give a counterexample with one variable. (b) Attempt the choice case of Theorem 3.7 in the style of the (If) case: invert both derivations and compare their last rules. Identify the sentence of the (If) case that can no longer be justified when $`D` and $`E` end with different choice rules.

*3.3.* Prove that two terminating runs of a conditional with the same guard, branches and initial state have the same final state, assuming both branches are deterministic.

*3.4.* Prove: if $`\sigma\vdash\mathsf{while}\ b\ \mathsf{do}\ c\Downarrow\sigma'` then $`B(b,\sigma')=\mathsf{false}`. Which induction do you need, and which induction hypothesis does the (WhileT) case use?

*3.5.* In Theorem 3.7, suppose we fix $`\sigma''` before the induction (as in Example 3.8) and try to prove the (WhileT) case. Write down the weaker induction hypothesis $`P_{\sigma''}(D_1)` for the body run, and exhibit a concrete loop $`W` and initial state $`\sigma` where $`E_1` cannot supply its premise.

*Further problem.* Recall from Definition 3.1 that a command is deterministic when _every_ initial state has at most one final state. Add to the conditional `if b then c else d` the rule: if $`B(b,\sigma)=\mathsf{false}`, then $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d\Downarrow\sigma`. Fix $`b,c,d` with $`c` and $`d` deterministic. Give an exact condition on $`d` under which the extended conditional is deterministic at all initial states; check also the states where $`d` has no terminating run.

::::proofExercise
In the sequence case of Theorem 3.7, let $`D` and $`E` derive two executions of $`c_1;c_2` from $`\sigma` ending in $`\sigma'` and $`\sigma''`, respectively. Assume the induction hypotheses for the two premise trees of $`D`. Use them to prove $`\sigma'=\sigma''`.

:::disclosure
Hint

Name the intermediate state in $`D` as $`\sigma_1`. Invert $`E` by Lemma 3.3(2) and call its intermediate state $`\sigma_2`.
:::

:::disclosure
Premises

Instantiate the first induction hypothesis at $`\sigma_2` and apply it to the left premise of $`E`. This gives $`\sigma_1=\sigma_2`.
:::

:::disclosure
Conclusion

Use this equality from right to left to rewrite the right premise of $`E` as an execution of $`c_2` from $`\sigma_1`. Apply the second induction hypothesis at $`\sigma''` to obtain $`\sigma'=\sigma''`.
:::

:::disclosure
Proof outline

For $`D:\sigma\vdash c\Downarrow\sigma'`, take $`P(D)\coloneqq\forall \sigma'',\ (\sigma\vdash c\Downarrow\sigma'')\Rightarrow \sigma'=\sigma''`. Quantify $`\sigma''` inside the induction property so the first induction hypothesis can be applied at the intermediate state and the second at the final state.
:::
::::

# Reading for the Seminar
%%%
tag := "ch03-s5"
number := false
%%%

*Definitions · 10 minutes.* Draw two sequence derivations with independently named intermediate states (Example 3.2). Read the outer universal quantifier of Theorem 3.7 aloud.

*Joint proof · 30 minutes.* Write $`P(D)` on the board. Invite one person to invert $`E`, a second to apply the first induction hypothesis, and a third to rewrite and apply the second induction hypothesis.

*Proof review · 20 minutes.* Repeat the argument for (WhileT) and identify precisely which induction hypothesis is missing in Example 3.6. Use Exercise 3.2 to test the proof.

*Facilitator’s hint.* Mark the starting state of each premise of the second derivation $`E`. Hold the second induction hypothesis fixed and ask what its argument must prove.

# Solutions and Further Reading
%%%
tag := "ch03-s6"
number := false
%%%

*3.1.* The induction hypothesis is $`\forall\sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''`. Inversion gives $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`; the first induction hypothesis gives $`\sigma_1=\sigma_2`, used right to left to change the start of $`E_2` to $`\sigma_1`; then instantiate at $`\sigma'''=\sigma''`.

*3.2.* (a) `choose (x := 0) or (x := 1)` from any state. (b) Inversion correctly lists both choice rules for $`E`. What fails is the analogue of the sentence in the (If) case: “with the same $`k`, since $`B` is a function of the guard and the common initial state.” Nothing forces $`E` to use the same rule as $`D`, so the induction hypothesis about one branch cannot be applied to a run of the other.

*3.3.* Invert both derivations by Lemma 3.3(3). Each yields a run of the selected branch $`k`; both select the same $`k` because $`B(b,\sigma)` is determined by $`b` and $`\sigma`. Determinacy of $`k` finishes the proof.

*3.4.* Use induction on derivations (Lemma 3.5), with the property: if the command of $`D` is a loop $`\mathsf{while}\ b\ \mathsf{do}\ c`, then $`B(b,\sigma')=\mathsf{false}` at the final state of $`D`. Cases other than the loop rules are vacuous. In (WhileF) the side condition gives it, since $`\sigma'=\sigma`. In (WhileT) use the induction hypothesis for $`D_2`, which runs the same loop to the same final state. Structural induction on $`c` would again lack this induction hypothesis.

:::disclosure
Lean 4 formalization · whileExitGuard

```signature
theorem PLBook.IMP.whileExitGuard
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {c : PLBook.IMP.com}
    {t : PLBook.IMP.store} (h : PLBook.IMP.cexec s (.WHILE b c) t) :
    PLBook.IMP.beval t b = false
```

Generalizing the loop command with `generalize hc : com.WHILE b c = w at h`, induction on `h` closes `cexec_while_done` directly with the guard hypothesis and propagates the claim through `ihLoop` in `cexec_while_loop`. [View full proof in Determinacy.lean](lean/Determinacy.html#whileExitGuard)
:::

*3.5.* The weaker induction hypothesis is $`P_{\sigma''}(D_1):(\sigma\vdash c_1\Downarrow\sigma'')\Rightarrow\sigma_1=\sigma''`. Take $`W=\mathsf{while}\ (x\le 1)\ \mathsf{do}\ (x:=x+1)` starting at $`\sigma(x)=0`. The whole loop finishes in $`\sigma''=\sigma[x\mapsto2]`, whereas the first body run $`E_1` finishes in $`\sigma_2=\sigma[x\mapsto1]`. Since $`\sigma_2(x)=1\neq2=\sigma''(x)`, $`E_1` cannot supply the premise $`\sigma\vdash c_1\Downarrow\sigma''`.

*Further problem.* Counterexample: guard false, $`d` is `x := 1`, $`\sigma(x)=0`; the ordinary rule gives $`\sigma[x\mapsto1]`, while the new rule gives $`\sigma`. Exact condition: for every $`\sigma` with $`B(b,\sigma)=\mathsf{false}` and every $`\sigma'`, if $`\sigma\vdash d\Downarrow\sigma'` then $`\sigma'=\sigma`. Necessity: both results are derivable, so determinacy forces them equal. Sufficiency: with a true guard both derivations use the true branch $`c`; with a false guard every result is $`\sigma`, either from the new rule or by the condition. Where $`d` diverges, the new rule supplies the only terminating result, so no further obligation arises.

Compare the introduction and elimination of inductive predicates in _The Hitchhiker’s Guide to Logical Verification_, §9.4; when reading a mechanized proof, check which variables remain universally quantified after induction. Nipkow and Klein prove the corresponding result for their IMP in _Concrete Semantics_, §7.2.5. [Lean course materials](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709) · [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf)

*Further reading · Bounded execution.* An interpreter with a fuel bound searches for derivations up to a given height and reports a result only after building a complete tree. Raising the bound can reveal a result that was unavailable before, but by Theorem 3.7 a larger successful run can never certify a different state. Inferring from a failed bounded search that no final state exists would require that every successful tree fit within the bound; a bound justified only by the size of the source command cannot guarantee this for loops whose iteration count depends on the input.

# Sources and Formalization
%%%
tag := "ch03-notes"
number := false
%%%

The execution relation is the six big-step rules of Xavier Leroy’s compiler verification course, ported to Lean in `PLBook/IMP/Language.lean` (as [`aexp`](lean/Language.html#aexp), [`bexp`](lean/Language.html#bexp), [`com`](lean/Language.html#com), [`store`](lean/Language.html#store), [`aeval`](lean/Language.html#aeval), [`beval`](lean/Language.html#beval) and [`cexec`](lean/Language.html#cexec)). Nipkow and Klein prove the corresponding theorem for their IMP in _Concrete Semantics_, §7.2.5. [Source and proof references](imp-card/index.html#imp-sources) · [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf)

* *Lemma 3.3.* Formulated in this book (part (2) is Chapter 2, Lemma 2.6). Lean: [`skipInversion`](lean/Determinacy.html#skipInversion), [`sequenceExecution`](lean/Determinacy.html#sequenceExecution), [`ifInversion`](lean/Determinacy.html#ifInversion), [`whileInversion`](lean/Determinacy.html#whileInversion) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 3.4.* Formulated in this book. Lean: [`assignmentResult`](lean/Determinacy.html#assignmentResult) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 3.5.* Formulated in this book. Paper proof only (§3.3 justifies it by strong induction on height; in Lean the principle is built into induction on [`cexec`](lean/Language.html#cexec)).
* *Theorem 3.7.* Formulated in this book; corresponds to CS Lemma 7.9. Lean: [`deterministic`](lean/Determinacy.html#deterministic), where `induction first generalizing u` keeps $`\sigma''` quantified · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 3.9.* Formulated in this book. Lean: [`execPartialFunction`](lean/Determinacy.html#execPartialFunction) · [IMP card references](imp-card/index.html#imp-sources).
* *Example 3.10.* Formulated in this book. Lean: [`omegaNoRun`](lean/Determinacy.html#omegaNoRun) · [IMP card references](imp-card/index.html#imp-sources).
* *Exercise 3.4.* Formulated in this book. Lean: [`whileExitGuard`](lean/Determinacy.html#whileExitGuard) · [IMP card references](imp-card/index.html#imp-sources).
