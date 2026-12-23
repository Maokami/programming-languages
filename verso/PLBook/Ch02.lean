import PLBook.Disclosure
import PLBook.IMP.Determinacy

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Big-Step Semantics of Commands" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

:::chapterGuide
*In this chapter.* Part 1 · operational semantics · big-step branch, building on the arithmetic expressions and states of [Chapter 1](chapter-01/index.html).

*Goal.* Define Boolean guards, commands, and the six big-step execution rules; invert sequential composition and use derivation height to show why a nonterminating loop has no final state.

*Next.* [Chapter 3](chapter-03/index.html) proves that this big-step relation is deterministic by induction on derivations and places it on the map of semantics.
:::

*Lean 4* · [Determinacy.lean](lean/Determinacy.html) (4 declarations)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * Where
*
  * [command](glossary/index.html#term-command)
  * $`c,d`
  * An instruction that runs in a state.
  * [§2.1](chapter-02/index.html#ch02-s1)
*
  * [Boolean guard](glossary/index.html#term-guard)
  * $`B(b,\sigma)`
  * A test that reads the state and returns a Boolean.
  * [§2.1](chapter-02/index.html#ch02-s1)
*
  * [execution judgment](glossary/index.html#term-execution-judgment)
  * $`\sigma\vdash c\Downarrow\sigma'`
  * The command finishes in the stated output state.
  * [§2.2](chapter-02/index.html#ch02-s2)
*
  * [side condition](glossary/index.html#term-side-condition)
  * $`B(b,\sigma)=\mathsf{true}`
  * A test for applying a rule, checked by calculation.
  * [§2.2](chapter-02/index.html#ch02-s2)
*
  * [derived rule](glossary/index.html#term-derived-rule)
  * $`\mathsf{(IfTrue)},\mathsf{(IfFalse)}`
  * A rule justified by the defining rules.
  * [§2.2](chapter-02/index.html#ch02-s2)
*
  * [derivation height](glossary/index.html#term-height-of-a-derivation)
  * $`h(D)`
  * The number of edges on the longest path to a leaf.
  * [§2.4](chapter-02/index.html#ch02-s4)
:::

In Chapter 1 we designed a small language of arithmetic expressions for a calculator. Suppose `x` holds 8. Ask the calculator for the value of `x + 3` twice. It answers 11 both times. An expression such as `(x + 4) - (y + 1)` can read several values from the state, but evaluating it leaves each value where it was.

How would we add the integers from 1 through the value stored in `n` while keeping a running sum? Read `s := 0; i := 0; while i < n do (i := i + 1; s := s + i)` from left to right. Each time around the loop we store the next integer in `i`, then add it to `s`. When `n` is 3, the loop finishes with 3 at `i` and 6 at `s`. An arithmetic expression has no instruction for storing a new value or repeating a calculation. In an imperative language we can write such instructions. An instruction we execute is called a *command*.

To build IMP we keep the expressions, states, state updates, and evaluation function of Chapter 1 (Definitions 1.1–1.3). We add tests that can tell us which branch to take or when to stop a loop, and five ways of forming commands. Extending a small language this way lets us ask which facts about the old language still hold for the new one.

What should count as the result of a command? Start with 8 at `x` and run `x := 1; y := x + 3`. The second assignment reads the 1 stored by the first, so it puts 4 at `y`. It needs the state left by the first assignment. That tells us what a command should return when it finishes. A loop raises a further question: what if it never finishes?

This chapter introduces the tests and commands of IMP and gives six rules for reading $`\sigma\vdash c\Downarrow\sigma'` as a claim that running $`c` from $`\sigma` finishes in $`\sigma'`. We build execution trees by naming the intermediate states and checking the tests. Then we read the sequence rule in both directions to show exactly how two executions fit together, and use the height of a tree to explain why one loop has no final state.

# Syntax, guards, and states
%%%
tag := "ch02-s1"
%%%

Trace `x := 1; y := x + 3` on paper, keeping track of both variables this time. Suppose `y` starts at 0, and write their values in the order `(x,y)`. Before either instruction the pair is `(8,0)`. After `x := 1` it is `(1,0)`. The second instruction reads the 1, adds 3, and writes the sum at `y`, leaving `(1,4)`. The pair in the middle tells us which addition the program actually performs.

In Chapter 1 a state supplied the values of names throughout the evaluation of an expression. Here each command that finishes supplies a state for the next command. The three pairs above show just the two names we looked at. If a third name `z` held 9 at the start, it still holds 9 in the middle and at the end. Write $`\sigma` for the initial state. The middle state is $`\sigma[x\mapsto1]`: ask it about `x` and it gives 1, ask it about any other name and it gives the answer $`\sigma` would have given. This whole state is available to the next command. A state records the values of *all* names. Giving only the changed coordinates specifies the final state provided the other coordinates are understood to agree with the initial state.

IMP builds commands in five ways. Read each example as an instruction.

* `skip` finishes immediately and leaves every value alone.
* `x := x + 1` reads the old value of `x`, adds one, and stores the sum at `x`.
* `x := 1; y := x + 3` runs the instruction on the left first and the one on the right next.
* `if x = 0 then y := 1 else y := 2` tests the current value of `x` and executes the selected assignment.
* `while x < 2 do x := x + 1` tests `x` before each increment. Starting at 0, it increments twice. Starting at 2, it finishes without an increment.

In the conditional, `x = 0` decides which branch to run. In the loop, `x < 2` decides whether to run the body again. The Boolean expression that controls a conditional or loop is its *guard*. First we list the tests we can write, then the commands that use them.

*Definition 2.1 (Boolean expressions).* A Boolean expression is a finite tree having one of six forms:

$$`b ::= \mathsf{true}\mid\mathsf{false}\mid(e_1=e_2)\mid(e_1\le e_2)\mid\neg b\mid(b_1\land b_2).`

Its value $`B(b,\sigma)` is a Boolean. Inside a guard, $`\mathsf{true}` and $`\mathsf{false}` are constant expressions, and $`=, \le, \neg, \land` are symbols of the language. Evaluating the constants gives $`B(\mathsf{true},\sigma)=\mathsf{true}` and $`B(\mathsf{false},\sigma)=\mathsf{false}`. On the right of these equalities and of every side condition $`B(b,\sigma)=\ldots` below, the names $`\mathsf{true}` and $`\mathsf{false}` denote the two meta-level Boolean values. For example, $`B(x\le2,\sigma)=\mathsf{true}` exactly when the integers $`\sigma(x)` and 2 satisfy $`\sigma(x)\le2`. Comparisons test the integer values of both operands in $`\sigma`. Negation exchanges true and false. Conjunction returns true exactly when both operands return true. In programs, $`e_1<e_2` abbreviates $`\neg(e_2\le e_1)`, $`e_1\ne e_2` abbreviates $`\neg(e_1=e_2)`, and $`b_1\lor b_2` abbreviates $`\neg(\neg b_1\land\neg b_2)`.

Written as six equations by structural recursion on $`b` (formalized in Lean as `beval s b`):

$$`\begin{aligned}
B(\mathsf{true},\sigma)&=\mathsf{true}\\
B(\mathsf{false},\sigma)&=\mathsf{false}\\
B(e_1=e_2,\sigma)&=\bigl(\mathrm{eval}(e_1,\sigma)=\mathrm{eval}(e_2,\sigma)\bigr)\\
B(e_1\le e_2,\sigma)&=\bigl(\mathrm{eval}(e_1,\sigma)\le\mathrm{eval}(e_2,\sigma)\bigr)\\
B(\neg b,\sigma)&=\neg B(b,\sigma)\\
B(b_1\land b_2,\sigma)&=B(b_1,\sigma)\land B(b_2,\sigma).
\end{aligned}`

Test `x = 0` twice with 1 stored at `x`. Both tests return false and `x` still holds 1. A guard in IMP can only read the state. The assignment `x := 0` changes the state, so it cannot occupy the guard position.

*Definition 2.2 (Commands).* A command is a finite tree built by the following five forms:

$$`c ::= \mathsf{skip}\mid x:=e\mid(c_1;c_2)\mid
\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\mid
\mathsf{while}\ b\ \mathsf{do}\ c.`

Each of the five forms has its own role. $`\mathsf{skip}` does nothing and leaves the state unchanged. The assignment $`x:=e` evaluates $`e` in the current state and stores the result in $`x`; it is the only form that changes the state directly. $`(c_1;c_2)` is *sequencing*: run $`c_1`, then run $`c_2` from the state that $`c_1` produced (Section 2.2 gives its rule). The conditional $`\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2` evaluates the guard $`b` and runs $`c_1` if it holds and $`c_2` otherwise. The loop $`\mathsf{while}\ b\ \mathsf{do}\ c` runs the body $`c` again and again as long as the guard $`b` holds, and stops once it fails; a loop may never stop. The names $`c_1` and $`c_2` stand for any two commands, in sequencing and in the conditional alike. $`b` is the place for a guard. Each branch of the conditional and the loop body ($`c`) can hold a whole command, including another conditional or loop. Parentheses fix the parse of nested commands.

# The execution relation
%%%
tag := "ch02-s2"
%%%

The execution rules give an operational semantics for commands. We first describe a complete, terminating execution by a single judgment. [Chapter 4](chapter-04/index.html#ch04-s1) will describe what remains to be executed after one step.

Chapter 1 wrote $`\sigma\vdash e\Downarrow n` for evaluation. For a command $`c`, the *execution judgment* $`\sigma\vdash c\Downarrow\sigma'` asserts that $`c`, started in state $`\sigma`, terminates in state $`\sigma'`.

Read the command judgment aloud: “Start in $`\sigma`, run $`c` to completion, and finish in $`\sigma'`.” Compare the answers for `x + 3` and `y := x + 3` when `x` holds 1. For the expression we write 4 to the right of the arrow. For the assignment we write $`\sigma[y\mapsto4]` there. If the next command asks about `x`, that state can still answer it. The prime marks the state we finish in, even when its values happen to agree with all the starting values.

*Definition 2.3 (Execution judgment).* In a *big-step semantics*, a judgment relates an entire computation to its result. The following six rules define $`\sigma\vdash c\Downarrow\sigma'`. The judgment holds precisely when it has a finite derivation. Skip leaves the state unchanged. Assignment evaluates the right-hand side in the initial state using the function $`\mathrm{eval}` of Definition 1.3. By Theorem 1.7, requiring an expression derivation for the assigned value would give exactly the same update. The rules likewise compute guards with $`B`. *Sequencing* runs the second command from the final state of the first: the sequence rule binds its two premises through the intermediate state $`\sigma_1`.

$$`\frac{}{\sigma\vdash\mathsf{skip}\Downarrow\sigma}\ \mathsf{(Skip)}\qquad
\frac{}{\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]}\ \mathsf{(Asgn)}`

Read the left rule straight across its conclusion: the two copies of $`\sigma` say that `skip` preserves every lookup. In the right rule, first find the integer in the old state, then update the destination. For `x := x + 1` with `x` initially 8, the lookup in the expression gives 8 and the lookup after the update gives 9.

$$`\frac{\sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash d\Downarrow\sigma'}{\sigma\vdash(c;d)\Downarrow\sigma'}\ \mathsf{(Seq)}`

Follow $`\sigma_1` across the top line. The first premise produces it and the second takes it as input. Once the two match, the bottom line can report the result of the second command as the result of the whole sequence.

For $`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`, let $`k` denote $`c` when $`B(b,\sigma)` is true and $`d` otherwise. There is one conditional rule:

$$`\frac{\sigma\vdash k\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}\ \mathsf{(If)}`

Read the conditional rule by asking which branch the test selects in the starting state. One branch execution supplies the entire result. In the example with `if x = 0` above, a starting value of 0 requires the tree for `y := 1`.

Write $`W=\mathsf{while}\ b\ \mathsf{do}\ c`. The guard tests above the lines below are *side conditions*. Evaluate the Boolean function to check each equality. Only the execution judgments above a line, the rule's execution premises, require subderivations. A false guard ends the loop. A true guard requires both an execution of the body and a further execution of the loop starting in the body’s final state.

$$`\frac{B(b,\sigma)=\mathsf{false}}{\sigma\vdash W\Downarrow\sigma}\ \mathsf{(WhileF)}\qquad
\frac{B(b,\sigma)=\mathsf{true}\quad \sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash W\Downarrow\sigma'}{\sigma\vdash W\Downarrow\sigma'}\ \mathsf{(WhileT)}`

We refer to the six rules as the skip, assignment, sequence, conditional, loop exit and loop iteration rules, labelled (Skip), (Asgn), (Seq), (If), (WhileF) and (WhileT).

:::annotatedFormula
*Reading the loop iteration rule `(WhileT)`*

$$`\frac{B(b,\sigma)=\mathsf{true}\quad \sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash W\Downarrow\sigma'}{\sigma\vdash W\Downarrow\sigma'}`

* *Side condition.* Check $`B(b,\sigma)=\mathsf{true}` by calculation. It needs no subderivation.
* *Body premise.* In $`\sigma\vdash c\Downarrow\sigma_1`, run the body once to obtain the intermediate state.
* *Recursive premise.* In $`\sigma_1\vdash W\Downarrow\sigma'`, test the same loop’s guard again in the new state.
* *Conclusion.* $`\sigma\vdash W\Downarrow\sigma'` connects the initial and final states of the whole loop.
:::

Start the loop from §2.1 at `x` equal to 0. Which rule applies after the first increment? At `x` equal to 1, `x < 2` is still true, so only the loop iteration rule fits.

In the loop iteration rule, executing the body supplies $`\sigma_1`. The recursive premise tests the guard anew in $`\sigma_1`. The command in that premise is syntactically identical to the command at the root. A finite derivation may therefore have several nodes labelled with the same command.

:::figureDiagram "ch02-bigstep-flow"
Above, locate the $`\sigma_1` shared by the premises. Below, starting at 0 for `x` gives three guard tests and two runs of the body. Leaves have height 0, so the derivation has height 2 (§2.4).
:::

*Table 2.A (Expression evaluation versus big-step command execution).*

:::table +header
*
  * Aspect
  * Expression evaluation ([Chapter 1](chapter-01/index.html))
  * Command execution (this chapter)
*
  * Form
  * function $`\mathrm{eval}(e,\sigma)` / judgment $`\sigma\vdash e\Downarrow n`
  * inductive judgment $`\sigma\vdash c\Downarrow\sigma'`
*
  * Input
  * expression $`e` and state $`\sigma`
  * command $`c` and initial state $`\sigma`
*
  * Result
  * integer $`n\in\mathbb Z`
  * final state $`\sigma'\in\Sigma`
*
  * State changes?
  * no (reads $`\sigma` only)
  * may change (assignments update $`\sigma`; `skip` and `x := x` leave it unchanged)
*
  * Always terminates?
  * yes (total function, [Corollary 1.8](chapter-01/index.html#ch01-s5))
  * no (loops may diverge, Proposition 2.9)
*
  * Subderivations
  * strictly smaller expression trees
  * loop premise repeats the same command $`W`
*
  * Lean 4 counterpart
  * `aeval s e` ([`Arithmetic.lean`](lean/Arithmetic.html))
  * `cexec s c t` ([`Determinacy.lean`](lean/Determinacy.html))
:::

*Lemma 2.4 (Derived conditional rules).* Fixing the value of $`B(b,\sigma)` as true or as false gives two *derived rules*. Each instance follows by one application of the single conditional rule. Both derived rules keep the guard $`b` in the command and record its value as a side condition.

$$`\frac{B(b,\sigma)=\mathsf{true}\quad \sigma\vdash c\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}
\qquad
\frac{B(b,\sigma)=\mathsf{false}\quad \sigma\vdash d\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}`

*Proof.* For the left rule the selected command is $`c`, so its given derivation supplies the premise of the conditional rule (If). The right rule follows by the same calculation with $`d`. Conversely, the single conditional rule is the only rule whose conclusion is a conditional. Inverting a derivation of $`\sigma\vdash I\Downarrow\sigma'` therefore gives a derivation of $`\sigma\vdash k\Downarrow\sigma'` for the selected command $`k`, before we distinguish the two Boolean values. $`\square`

:::disclosure
Lean 4 formalization · ifTrue, ifFalse

```signature
theorem PLBook.IMP.ifTrue
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {c : PLBook.IMP.com}
    {t : PLBook.IMP.store} {d : PLBook.IMP.com}
    (guard : PLBook.IMP.beval s b = true) (branch : PLBook.IMP.cexec s c t) :
    PLBook.IMP.cexec s (.IFTHENELSE b c d) t
```

```signature
theorem PLBook.IMP.ifFalse
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {d : PLBook.IMP.com}
    {t : PLBook.IMP.store} {c : PLBook.IMP.com}
    (guard : PLBook.IMP.beval s b = false) (branch : PLBook.IMP.cexec s d t) :
    PLBook.IMP.cexec s (.IFTHENELSE b c d) t
```

Each proof simplifies the `if beval s b then c else d` branch using the guard hypothesis and applies the single constructor `cexec.cexec_ifthenelse`. [View ifTrue](lean/Determinacy.html#ifTrue) · [View ifFalse](lean/Determinacy.html#ifFalse)
:::

A rule can be read as a method for checking a proposed result. Consider `if x < y then x := y else y := x` in a state with $`(\sigma(x),\sigma(y))=(2,5)` for distinct names $`x,y`. By [A.4](imp-card/index.html#imp-a4) the guard $`x<y` abbreviates $`\neg(y\le x)`. Since $`5\le2` is false, the guard is true, so $`k` is `x := y` and the single conditional rule requires a derivation of $`\sigma\vdash x:=y\Downarrow\sigma'`. Its final state is forced by the assignment rule, with coordinates `(5,5)` and all other names preserved. This reasoning eliminates an incorrect candidate such as `(5,2)` even though that candidate contains the two original integers.

# Sequencing
%%%
tag := "ch02-s3"
%%%

*Example 2.5 (Worked derivation for a sequence).* Let $`x \neq y`, let $`\sigma(x) = 8`, and put $`\sigma_1 = \sigma\left\lbrack {x\mapsto 1} \right\rbrack` and $`\sigma' = \sigma_1\left\lbrack {y\mapsto 4} \right\rbrack`. The assignment rule gives $`\sigma \vdash x \mathrel{:=} 1 \Downarrow \sigma_1`. Since $`\sigma_1(x) = 1`, the equation for addition gives $`\operatorname{eval}\left( {x + 3,\sigma_1} \right) = 4` and the assignment rule gives $`\sigma_1 \vdash y \mathrel{:=} x + 3 \Downarrow \sigma'`. The sequence rule combines these derivations. In particular $`\sigma'(x) = 1`, $`\sigma'(y) = 4`, and $`\sigma'(z) = \sigma(z)` for any other name $`z`. Replacing $`\sigma_1` with $`\sigma` in the second calculation yields 11, a useful way to detect a disconnected pair of premise trees.

$$`\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_1}\qquad
\dfrac{}{\sigma_1\vdash y:=x+3\Downarrow\sigma'}}
{\sigma\vdash(x:=1\,;\,y:=x+3)\Downarrow\sigma'}`

Reading upwards from the root recovers this very $`\sigma_1` as the state shared by the two premises.

:::disclosure
*Quick check.* If `x` starts at 8, does `y := x + 3` read 8 or 1?

It reads 1 in $`\sigma_1`, the state left by the first assignment. Thus `y` gets 4.

If you got 11, you started the second premise in the initial state $`\sigma`.
:::

*Lemma 2.6 (Sequence inversion).* For all commands $`c,d` and states $`\sigma,\sigma'`,

$$`\sigma \vdash c\ \text{;}\ d \Downarrow \sigma'\Longleftrightarrow\exists \sigma_1 \in \Sigma,\; (\sigma \vdash c \Downarrow \sigma_1) \land (\sigma_1 \vdash d \Downarrow \sigma').`

Here $`\exists` reads “there is,” and $`\land` joins the two claims that must hold for the same state. A state $`\sigma_1` for which both hold is a *witness*.

*Proof.* Suppose $`D` is a derivation of $`\sigma\vdash(c;d)\Downarrow\sigma'`. Examine its last rule.

1. The command in the conclusion of $`D` is a sequence. Among the six rules of Definition 2.3, only the sequence rule has a sequence in its conclusion. By inversion (Chapter 1, §1.3), $`D` ends with the sequence rule applied to the commands $`c,d` and the states $`\sigma,\sigma'`.
2. That rule has premises $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash d\Downarrow\sigma'` for some state $`\sigma_1`. The two premise derivations witness the right side.
3. Conversely, take the state $`\sigma_1` and the derivations of $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash d\Downarrow\sigma'` supplied on the right. Apply the sequence rule. The tree is finite because both of its subtrees are finite. $`\square`

:::disclosure
Lean 4 formalization · sequenceExecution

```signature
theorem PLBook.IMP.sequenceExecution
    {s : PLBook.IMP.store} {c d : PLBook.IMP.com} {t : PLBook.IMP.store} :
    PLBook.IMP.cexec s (.SEQ c d) t ↔
      ∃ u, PLBook.IMP.cexec s c u ∧ PLBook.IMP.cexec u d t
```

The forward direction performs case analysis on `cexec s (.SEQ c d) t` to expose the intermediate store `u` from `cexec_seq`; the reverse direction applies `cexec.cexec_seq` directly. [View full proof in Determinacy.lean](lean/Determinacy.html#sequenceExecution)
:::

Lemma 2.6 states that every derivation of a sequence contains such a state. Comparing the witnesses of two different trees is the subject of [Chapter 3](chapter-03/index.html).

An intermediate state is hidden by the conclusion even when it contains information absent at both endpoints. For an explicit instance, initialize `x` to zero and execute `x := 1; x := 0`. Both the initial and the final state have zero at `x`. Neither can be used as the witness required by the sequence rule: the conclusion of the first assignment forces one at that coordinate. The hidden state contains exactly the information the second premise must receive.

# Loop derivations and nontermination
%%%
tag := "ch02-s4"
%%%

*Example 2.7 (A terminating loop derivation).* Let $`W` denote `while x < 1 do x := x + 1`, and take an initial state $`\sigma` with $`\sigma(x) = 0`. By [A.4](imp-card/index.html#imp-a4), $`e_1<e_2` abbreviates $`\neg(e_2\le e_1)`, so this guard tests $`\neg(1\le x)`. Write $`\sigma_1 = \sigma\left\lbrack {x\mapsto 1} \right\rbrack`. In $`\sigma` the guard is true and the body has an assignment derivation ending in $`\sigma_1`. In $`\sigma_1` the guard is false, so the loop exit rule gives $`\sigma_1 \vdash W \Downarrow \sigma_1`. Writing $`b` for the guard, we can see both tests in the tree:

$$`\frac{B(b,\sigma)=\mathsf{true}\qquad
\dfrac{}{\sigma\vdash x:=x+1\Downarrow\sigma_1}\qquad
\dfrac{B(b,\sigma_1)=\mathsf{false}}{\sigma_1\vdash W\Downarrow\sigma_1}}
{\sigma\vdash W\Downarrow\sigma_1}`

*Definition 2.8 (Height of an execution derivation).* A derivation has height zero when its last rule has no execution premises. Otherwise it is one plus the greatest height of an immediate execution subderivation.

In Example 2.7 the derivations ending with the assignment and loop exit rules each have height zero. The derivation joining them by the loop iteration rule has height one. The Boolean tests are side conditions in Definition 2.3.

Building the loop tree above took one iteration. What makes that search stop? To construct a tree for a loop in a known input state, the guard determines which last rule could apply. A true guard still leaves a new loop judgment as a premise. Selecting the correct rule again and again may generate an infinite list of outstanding obligations. An execution judgment demands a finite tree in which all such branches close. By contrast, given a *completed* candidate tree, every node can be checked against its constructor and local guard conditions in a finite traversal.

What would the tree look like for `while true do skip`? Checking the guard says to enter the body. Executing `skip` brings us back to exactly the state where we checked it. Draw one more level and the same unfinished loop appears again. In the tree just above, reaching 1 made `x < 1` false and justified an exit leaf. Here the guard always says to continue. To turn this observation into a proof, imagine someone hands us a finished tree and look at the part that claims to finish the remaining loop.

The relation gives information about terminating executions.

Does the absence of a finite tree mean that execution is stuck? A big-step judgment needs a final state, so a run that goes on forever also lacks a tree. The small steps of [Chapter 4](chapter-04/index.html#ch04-s1) reveal the difference. A stuck configuration has no next step despite unfinished work. The loop `while true do skip` always has another step.

*Proposition 2.9 (Nontermination of $`\Omega`).* Write $`\Omega=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`. For all states $`\sigma,\sigma'\in\Sigma`, no finite derivation has conclusion $`\sigma\vdash\Omega\Downarrow\sigma'`.

*Proof.* Suppose there were such a derivation, and choose one of least height for those endpoints $`\sigma,\sigma'`. Only the loop exit rule and the loop iteration rule conclude a loop judgment. The loop exit rule needs $`B(\mathsf{true},\sigma)=\mathsf{false}`, but the constant has value true, so the last rule is the loop iteration rule. Its body premise is $`\sigma\vdash\mathsf{skip}\Downarrow\sigma_1` for some state $`\sigma_1`. Only the skip rule concludes a skip judgment, so inversion gives $`\sigma_1=\sigma`. Its loop premise is therefore $`\sigma\vdash\Omega\Downarrow\sigma'`, the very same judgment, and by Definition 2.8 its subderivation has smaller height. This contradicts the choice of a derivation of least height. $`\square` (Formalized in Lean as [`omegaNoRun`](lean/Determinacy.html#omegaNoRun), proved directly by induction on derivations in [Chapter 3, Example 3.10](chapter-03/index.html#ch03-s3).)

*Scope, limits, and bridge.* Big-step semantics captures every _terminating_ run concisely: a judgment $`\sigma\vdash c\Downarrow\sigma'` summarizes the whole computation from initial state to final state, and Lemma 2.6 lets us recover the intermediate state of a finished sequence. Its limit is equally clear: a diverging command such as `while true do skip` has no finite derivation at all, so big-step judgments cannot represent what happens during a nonterminating run, nor expose intermediate states along a computation. Two questions therefore lead directly out of this chapter. First, taking up the other half of [Chapter 1, Corollary 1.8](chapter-01/index.html#ch01-s5), if a command _does_ have a finite derivation from $`\sigma`, is its final state unique? [Chapter 3](chapter-03/index.html) proves determinacy by induction on derivations. Second, to follow a run step by step—including runs that never finish—[Chapter 4](chapter-04/index.html#ch04-s1) introduces one-step transitions and infinite paths.

# Exercises
%%%
tag := "ch02-s5"
number := false
%%%

*2.1.* Start at $`\sigma(x) = 2` and execute `y := x; x := x + y`, with distinct names. Write down the entire intermediate and final states as updates of $`\sigma`.

*2.2.* Prove that `skip; d` and $`d` have the same terminating initial–final state pairs.

*2.3.* Construct the loop derivation in §2.4 starting from $`\sigma(x) = - 1`. How many uses of each loop rule appear?

*Further problem.* Add a simultaneous assignment `(x,y) := (e,f)` for distinct names. Give a big-step rule by evaluating both expressions in the input state. Derive its result when it swaps `x` and `y`. Characterize exactly when the two successive assignments `x := y; y := x` have that same result.

::::proofExercise
From the all-zero state $`\sigma`, derive the execution of `x := 1; y := x + 3`. Recover the intermediate state by reading your derivation from its root.

:::disclosure
Hint

Choose the state between the two commands.
:::

:::disclosure
Premises

The first assignment yields $`\sigma_1=\sigma[x\mapsto1]`. The second reads $`\sigma_1(x)`, so it yields $`\sigma'=\sigma_1[y\mapsto4]`.
:::

:::disclosure
Conclusion

Sequencing joins the two premises at $`\sigma_1` to derive $`\sigma\vdash(x:=1;\ y:=x+3)\Downarrow\sigma'`.
:::

:::disclosure
Proof outline

Use the two assignment axioms as leaves and join them with the sequence rule. Reading up from the root, the left leaf ends and the right leaf starts in $`\sigma_1=\sigma[x\mapsto1]`. This is where the second assignment reads 1 and computes 4.
:::
::::

# Reading for the Seminar
%%%
tag := "ch02-s6"
number := false
%%%

*Definitions · 10 minutes.* Write the state update and the sequence rule. Give the initial value 8 and leave the intermediate state unnamed.

*Joint proof · 30 minutes.* Ask two participants to derive the assignments in §2.3. The second chooses its input by reading the first conclusion. Join both premises and prove Lemma 2.6 in both directions.

*Proof review · 20 minutes.* Change the order of the assignments. Identify which premise still has the old input. Ask a reader to reconstruct the loop exit in §2.4.

*Facilitator’s hint.* Write three state columns labelled initial, intermediate, final. Match each judgment to two endpoints before evaluating its expression.

# Solutions and Further Reading
%%%
tag := "ch02-s7"
number := false
%%%

*2.1.* The middle state is $`\sigma_1 = \sigma\left\lbrack {y\mapsto 2} \right\rbrack`. Both $`\sigma_1(x)` and $`\sigma_1(y)` equal 2, so the final state is $`\sigma_1\left\lbrack {x\mapsto 4} \right\rbrack`. All names outside the two updated coordinates retain their original values.

*2.2.* Lemma 2.6 yields a witness $`\sigma_1`. Inverting the skip rule forces $`\sigma_1 = \sigma`, leaving $`\sigma \vdash d \Downarrow \sigma'`. In the reverse direction choose $`\sigma_1 = \sigma`, use the skip rule and the given derivation for $`d`, and apply the sequence rule.

*2.3.* The first body execution sets $`x` to 0 and the second sets it to 1. Build the proof from the final state upwards with one application of the loop exit rule and two applications of the loop iteration rule. Each loop iteration also needs its own body derivation.

*Further problem.* Let `a = eval(e,σ)` and `b = eval(f,σ)`. The new rule concludes that the command executes from `σ` to `σ[x ↦ a][y ↦ b]`. There are no command premises. Both expressions have already been evaluated in `σ`, and distinctness of the destination names ensures that either order of the two updates gives the same state. For a swap substitute `e = y` and `f = x`. At the two names the resulting state has values `σ(y)` and `σ(x)` respectively; all other names keep their old values.

For the sequence, the first assignment produces `σ₁ = σ[x ↦ σ(y)]`. The second reads `σ₁(x) = σ(y)` and writes that value to `y`. Its result thus has `σ(y)` in both positions. Equality at `y` with the simultaneous result forces `σ(x) = σ(y)`. Conversely, if this equality holds, comparison at each of the two destinations and every other name proves equality of the full states. Commutation of updates at distinct destinations alone does not justify sequential evaluation of the expressions.

*Further reading · Reordering and regrouping commands.*

State updates give a short calculation for detecting when two writes can be reordered. Fix distinct names `x` and `y`, and fix integers `a` and `b`. Compare the states obtained by writing `a` at `x` and `b` at `y` in opposite orders. To prove equality of the resulting functions, choose any name `z`. If it is `x`, both functions return `a`. If it is `y`, both return `b`. Every other lookup reaches the original state in either function. This establishes commutation for writes of *already determined integers* at distinct coordinates.

The corresponding claim about commands requires more. Run `x := 1; y := x` from a state where `x` holds zero. The writes address distinct names, yet the second right-hand side obtains its integer from the first updated state. In the reverse order `y` receives zero. A proof of commutation for command syntax therefore has to justify that each right-hand side yields the same integer after the other write. The coincidence lemma ([Chapter 1, Lemma 1.10](chapter-01/index.html#ch01-s3)) supplies this fact when neither command writes a free variable of the other expression. This separates two questions that are easy to collapse: which coordinate receives an update, and which coordinates determine the integer to be written.

Lemma 2.6 permits a short proof of reassociation. Invert a derivation of `(c₁; c₂); c₃` twice to expose states `σ₁` and `σ₂` such that `c₁` runs from the initial state to `σ₁`, `c₂` runs from `σ₁` to `σ₂`, and `c₃` runs from `σ₂` to the final state. Assemble the last two derivations first, producing a derivation of `c₂; c₃` from `σ₁`. Combine that with the first derivation to obtain an execution of `c₁; (c₂; c₃)`. The converse reassembles the same three pieces in the opposite grouping. This argument changes the internal tree shape while preserving its intermediate *states* and the order of the constituent computations.

Here is the intermediate-state calculation on two integer coordinates. The first command copies the left coordinate to the right; the second adds the two current values into the left coordinate. Giving the second function the original input would instead leave the original right coordinate in the sum.

Writing $`(a,b)` for the two initial values, the calculation is $`(a,b)\mapsto(a,a)\mapsto(a+a,a)`.

*Further reading · Assignment rules.*

[Theorem 1.7](chapter-01/index.html#ch01-s5) also allows an assignment rule with an explicit expression premise.

$$`\frac{\sigma \vdash e \Downarrow n}{\sigma \vdash x \mathrel{:=} e \Downarrow \sigma[x\mapsto n]}`

For example, if $`\sigma(x)=3`, the premise for `x := x + 4` yields $`n=7`. The conclusion updates the old state only after obtaining that integer. Either form derives the same final states. Given an expression derivation, Theorem 1.7 identifies its result with the value in the assignment rule. Conversely, the theorem supplies a derivation for that computed value. The assignment rule displayed in Definition 2.3 is the one used to count command derivations in [Chapter 3](chapter-03/index.html). Recording the expression premise adds a subtree to the full derivation.

Winskel obtains the value of the right-hand side from an expression premise in his assignment rule (p. 20). Nipkow and Klein write $`(c,s)\Rightarrow t` for command execution and use their evaluator `aval a s` directly in the conclusion of the assignment rule (p. 78). [Winskel, §2.4](https://doi.org/10.7551/mitpress/3054.001.0001) · [Concrete Semantics, §7.2.1, Fig. 7.1](https://concrete-semantics.org/concrete-semantics.pdf#page=88)

*Further reading · Counting loop iterations.*

For the incrementing loop above, one can count the necessary rule uses without fixing the values of any unrelated variables. If the initial value of `x` is an integer `j ≤ 1`, the number of body executions is `1 − j`. Prove this by induction on that natural number. At zero the old value is already one. The guard is false, so the loop exit rule gives a derivation with no assignments. At a positive distance the old value is below one. The assignment rule increases it by one, preserving all other lookups, and the new distance is the previous distance minus one. The induction hypothesis supplies a complete loop derivation from that intermediate state. Place the assignment and recursive derivations beneath the loop iteration rule. This constructs a tree and counts its body executions at the same time.

For initial values larger than one, the guard is also false and the final value is the initial one. Thus the postcondition `x = 1` needs an input hypothesis even though the loop terminates for every integer. The result for arbitrary inputs is `x = max(j,1)` with the unchanged coordinates inherited from the original state. A single worked trace would not reveal the distinction between those two specifications.

For the source presentation of the single conditional rule, see the [IMP language card](imp-card/index.html#imp-sources). For exercises using a different arithmetic model, see [_The Hitchhiker’s Guide to Logical Verification_, §9.3](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709).

# Sources and Formalization
%%%
tag := "ch02-notes"
number := false
%%%

The guards, commands and six execution rules follow Leroy’s IMP. Nipkow and Klein derive the sequence equivalence for their execution relation. [Source and proof references](imp-card/index.html#imp-sources) · [Concrete Semantics, pp. 81–82](https://concrete-semantics.org/concrete-semantics.pdf#page=91)

* *Lemma 2.4.* Formulated in this book. Corresponds to CS IfTrue, IfFalse. Lean: [`ifTrue`](lean/Determinacy.html#ifTrue), [`ifFalse`](lean/Determinacy.html#ifFalse) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 2.6.* Formulated in this book. Corresponds to CS §7.2.3. Lean: [`sequenceExecution`](lean/Determinacy.html#sequenceExecution) · [IMP card references](imp-card/index.html#imp-sources).
* *Proposition 2.9.* Formulated in this book. Lean: [`omegaNoRun`](lean/Determinacy.html#omegaNoRun) (also discussed in [Chapter 3, Example 3.10](chapter-03/index.html#ch03-s3)) · [IMP card references](imp-card/index.html#imp-sources).
