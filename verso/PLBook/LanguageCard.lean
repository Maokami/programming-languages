import VersoManual

open Verso.Genre Manual

#doc (Manual) "IMP Language Card" =>
%%%
tag := "imp-card"
file := "imp-card"
number := false
%%%

In IMP, $`x+1` is an expression and $`x:=x+1` is a command. If $`\sigma(x)=3`, the two judgments read as follows.

* $`\sigma\vdash x+1\Downarrow 4` gives the integer computed in the original state. See [expression syntax](imp-card/index.html#imp-a1), [states](imp-card/index.html#imp-a2) and [evaluation rules](imp-card/index.html#imp-a3).
* $`\sigma\vdash x:=x+1\Downarrow\sigma[x\mapsto4]` gives the entire final state. See [guards and commands](imp-card/index.html#imp-a4) and [execution rules](imp-card/index.html#imp-a5).

To follow individual transitions, use [A.6](imp-card/index.html#imp-a6).

*Metavariables.* $`x,y,z` range over variable names, $`n` over integers, $`e` over arithmetic expressions, $`b` over Boolean expressions and $`c,d` over commands. $`\sigma,\sigma',\sigma''` range over states and $`\sigma_1,\sigma_2` name intermediate states in command derivations. In expression judgments, $`m,n,n_1,n_2` denote integers. $`p,q,r` range over configurations.

# A.1 Arithmetic expressions · Session 1
%%%
tag := "imp-a1"
number := false
%%%

Let $`x` range over variable names (strings) and $`n` over mathematical integers. An expression is a finite tree built with four constructors:

$$`e ::= n \mid x \mid (e_1+e_2) \mid (e_1-e_2).`

This grammar describes exactly the finite trees built from these four constructors. A minus sign at an internal node denotes binary subtraction. A negative integer at a leaf is a literal.

*Structural induction* proves a property $`P(e)` by considering each constructor. At a binary node, the claims $`P(e_1)` and $`P(e_2)` for its two immediate children are the *induction hypotheses*.

Write $`V=\mathrm{Name}` for the set of strings, $`\mathbb Z` for the set of integers and $`E` for the set of expression trees.

*Free variables.* The function $`\operatorname{FV}:E\rightarrow\mathcal{P}(V)` assigns a set of variable names to each expression. Here $`\mathcal{P}(V)` is the set of all subsets of $`V`, $`\varnothing` is the empty set, and $`\cup` denotes set union. Define

$$`\begin{aligned}
\mathrm{FV}(n)&=\varnothing & \mathrm{FV}(x)&=\{x\}\\
\mathrm{FV}(e_1+e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2)\\
\mathrm{FV}(e_1-e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2).
\end{aligned}`

# A.2 States and update · Session 1
%%%
tag := "imp-a2"
number := false
%%%

An IMP program starts in an initial state supplied as input. In our model this state assigns an integer to every variable name. Reading a variable before the program first assigns to it gives the value supplied by the initial state. Each state is a function defined on every name, that is, a *total function* $`\sigma:\mathrm{Name}\to\mathbb Z`. Write $`\Sigma` for the set of states. The update $`\sigma[x\mapsto n]` is the function whose value at $`x` is $`n` and whose value at each other name $`y` is $`\sigma(y)`. Equality of states means equality at every name.

# A.3 Expression evaluation · Session 1
%%%
tag := "imp-a3"
number := false
%%%

The evaluation function is defined by *structural recursion*. There is one equation per constructor, and recursive calls are made only on immediate children. At each binary node it obtains the two operand values in the same state.

$$`\begin{aligned}
\mathrm{eval}(n,\sigma)&=n & \mathrm{eval}(x,\sigma)&=\sigma(x)\\
\mathrm{eval}(e_1+e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)\\
\mathrm{eval}(e_1-e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma).
\end{aligned}`

*Evaluation judgment.* Write $`\sigma\vdash e\Downarrow n` when the judgment has a finite derivation by the following rules. An *inference rule* puts its premises above the line and its conclusion below. A rule with no premises is an *axiom*. A *derivation* is a finite tree of rule applications whose root is the judgment proved and whose children derive the premise judgments. If $`D` is a derivation whose root is the judgment $`J`, we write $`D:J` and say that $`D` derives $`J`.

$$`\frac{}{\sigma\vdash n\Downarrow n}\qquad\frac{}{\sigma\vdash x\Downarrow\sigma(x)}`

$$`\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1+e_2\Downarrow n_1+n_2}
\qquad\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1-e_2\Downarrow n_1-n_2}`

We refer to the four rules as the literal axiom, the variable axiom, the addition rule and the subtraction rule. Relative to the evaluator, soundness says every derivable result is the computed result; completeness says the computed result has a derivation. [Theorem 1.7](chapter-01/index.html#ch01-s5) proves both directions.

For example, if $`\sigma(x)=2`, the variable axiom and the literal axiom supply the premises for $`\sigma\vdash x-3\Downarrow -1`. *Inversion* recovers the possible last rules of a derivation, together with the premises and equalities forced by their conclusions.

# A.4 Guards and commands · Session 2
%%%
tag := "imp-a4"
number := false
%%%

A Boolean expression has one of six forms:

$$`b ::= \mathsf{true}\mid\mathsf{false}\mid(e_1=e_2)\mid(e_1\le e_2)\mid\neg b\mid(b_1\land b_2).`

Its value $`B(b,\sigma)` is a Boolean. Inside a guard, $`\mathsf{true}` and $`\mathsf{false}` are constant expressions, and $`=, \le, \neg, \land` are symbols of the language. Evaluating the constants gives $`B(\mathsf{true},\sigma)=\mathsf{true}` and $`B(\mathsf{false},\sigma)=\mathsf{false}`. On the right of these equalities and of every side condition $`B(b,\sigma)=\ldots` below, the names $`\mathsf{true}` and $`\mathsf{false}` denote the two meta-level Boolean values. Comparisons test the integer values of both operands in $`\sigma`. Negation exchanges true and false. Conjunction returns true exactly when both operands return true. In programs, $`e_1<e_2` abbreviates $`\neg(e_2\le e_1)`, $`e_1\ne e_2` abbreviates $`\neg(e_1=e_2)`, and $`b_1\lor b_2` abbreviates $`\neg(\neg b_1\land\neg b_2)`.

$$`c ::= \mathsf{skip}\mid x:=e\mid(c_1;c_2)\mid
\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\mid
\mathsf{while}\ b\ \mathsf{do}\ c.`

The Boolean expression controlling a conditional or loop is its *guard*. In an if-command, the position after if takes a Boolean expression, while the positions after then and else take commands. These kinds of phrase, distinguished by where the grammar allows them to appear, are called *syntactic categories*.

# A.5 Big-step execution · Session 2
%%%
tag := "imp-a5"
number := false
%%%

In a *big-step semantics*, a judgment relates an entire computation to its result. The following six rules define $`\sigma\vdash c\Downarrow\sigma'`. The judgment holds precisely when it has a finite derivation. Skip leaves the state unchanged. Assignment evaluates the right-hand side in the initial state. *Sequencing* runs the second command from the final state of the first: the sequence rule binds its two premises through the intermediate state $`\sigma_1`.

$$`\frac{}{\sigma\vdash\mathsf{skip}\Downarrow\sigma}\qquad
\frac{}{\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]}`

$$`\frac{\sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash d\Downarrow\sigma'}{\sigma\vdash(c;d)\Downarrow\sigma'}`

For $`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`, let $`k` denote $`c` when $`B(b,\sigma)` is true and $`d` otherwise. There is one conditional rule:

$$`\frac{\sigma\vdash k\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}`

Fixing the value of $`B(b,\sigma)`, as true or as false, gives a *derived rule*: each of its instances follows by one application of the defining rule. The guard $`b` itself is not replaced.

Write $`W=\mathsf{while}\ b\ \mathsf{do}\ c`. The guard tests above the lines below are *side conditions*. Evaluate the Boolean function to check each equality. Only the execution judgments above a line, the rule's execution premises, require subderivations. A false guard ends the loop. A true guard requires both an execution of the body and a further execution of the loop starting in the body’s final state.

$$`\frac{B(b,\sigma)=\mathsf{false}}{\sigma\vdash W\Downarrow\sigma}\qquad
\frac{B(b,\sigma)=\mathsf{true}\quad \sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash W\Downarrow\sigma'}{\sigma\vdash W\Downarrow\sigma'}`

We refer to the six rules as the skip, assignment, sequence, conditional, loop exit and loop iteration rules.

The *height of an execution derivation* is zero when its last rule has no execution premises. Otherwise it is one plus the greatest height of an immediate execution subderivation.

# A.6 Transitions and paths · Chapter 4
%%%
tag := "imp-a6"
number := false
%%%

A *configuration* $`\langle c,\sigma\rangle` consists of a residual command $`c` (the work still to do) and the current state $`\sigma`. Write $`p\to q` for one *step* (or transition) from configuration $`p` to configuration $`q`. We call $`q` a *successor* of $`p`. Assignment evaluates its right-hand side in the current state and steps to skip with the updated state.

$$`\frac{}{\langle x:=e,\sigma\rangle\to\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle}`

A sequence with skip on the left steps to its right command. A step of its left command lifts through the sequence, carrying the resulting state with it.

$$`\frac{}{\langle \mathsf{skip};d,\sigma\rangle\to\langle d,\sigma\rangle}
\qquad\frac{\langle c,\sigma\rangle\to\langle c',\sigma'\rangle}{\langle c;d,\sigma\rangle\to\langle c';d,\sigma'\rangle}`

For $`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`, let $`k` be the branch selected by $`B(b,\sigma)` as in Chapter 2, Definition 2.3. For $`W=\mathsf{while}\ b\ \mathsf{do}\ c`, a false guard exits and a true guard exposes the body.

$$`\frac{}{\langle I,\sigma\rangle\to\langle k,\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{false}}{\langle W,\sigma\rangle\to\langle\mathsf{skip},\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{true}}{\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle}`

Skip itself has no outgoing step. We refer to the six rules as the small-step assignment rule, the skip-discarding rule, the lifting rule, and the small-step conditional, loop exit and loop iteration rules.

The following rules define $`p\to^*q`: stay at $`p`, or take a first step and follow a finite path from its successor.

$$`\frac{}{p\to^*p}\qquad\frac{p\to r\quad r\to^*q}{p\to^*q}`

Write $`p\to^n q` when there are configurations $`p_0,\ldots,p_n` with $`p_0=p`, $`p_n=q` and $`p_i\to p_{i+1}` for every $`0\le i<n`. Thus $`n` counts edges and the list contains $`n+1` configurations.

Command $`c` terminates from $`\sigma` with result $`\sigma'` when $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`.

An *infinite path* from $`p` is witnessed by a function $`f` from natural numbers to configurations with $`f(0)=p` and $`f(i)\to f(i+1)` for every $`i`. The coinductive presentation uses the greatest predicate $`X` under inclusion satisfying $`X(r)\iff\exists q,\ r\to q\land X(q)` for configurations $`r`.

# Source and proof references
%%%
tag := "imp-sources"
number := false
%%%

These references document the formalization. They are optional for seminar preparation. [Lean source index](lean/index.html)

*Source.* The shared definitions follow the Lean port of Xavier Leroy’s _Compiler Verification_ course at revision `a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01`. The evaluation judgment in [A.3](imp-card/index.html#imp-a3) is formulated in this book on the same syntax. [IMP definitions](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean) · [Paths](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Sequences.lean)

* A state $`\sigma` has type [`store`](lean/Language.html#store) in Lean. $`\mathrm{eval}(e,\sigma)`, $`B(b,\sigma)` and $`\sigma[x\mapsto n]` correspond to [`aeval s e`](lean/Language.html#aeval), [`beval s b`](lean/Language.html#beval) and [`update x n s`](lean/Language.html#update).
* $`\sigma\vdash c\Downarrow\sigma'` corresponds to [`cexec s c t`](lean/Language.html#cexec). The conditional rule is [`cexec_ifthenelse`](lean/Language.html#cexec_ifthenelse).
* One step is [`red`](lean/Language.html#red). The finite closure is [`star`](lean/Language.html#star). The two presentations of an infinite path are [`infseq_with_function`](lean/Language.html#infseq_with_function) and [`infseq`](lean/Language.html#infseq).
* Definition 1.5 is [`PLBook.IMP.Evaluates`](lean/Arithmetic.html#Evaluates). In [`PLBook.IMP.Arithmetic`](lean/Arithmetic.html), membership in the free-variable set (Definition 1.9) is [`occurs`](lean/Arithmetic.html#occurs). Lemma 1.10 is [`coincidence`](lean/Arithmetic.html#coincidence), Corollary 1.11 is [`updateIrrelevant`](lean/Arithmetic.html#updateIrrelevant), Theorem 1.7 is [`correspondence`](lean/Arithmetic.html#correspondence), and Corollary 1.8 is [`uniqueValue`](lean/Arithmetic.html#uniqueValue), all in the namespace [`PLBook.IMP`](lean/index.html). Expression substitution and its evaluation lemma are [Definition 10.1 and Lemma 10.3](chapter-10/index.html#ch10-s2).
* Lemma 2.6 is [`PLBook.IMP.sequenceExecution`](lean/Determinacy.html#sequenceExecution) on the shared execution relation.
* The proof module [`PLBook.IMP.Determinacy`](lean/Determinacy.html) checks Lemma 3.3 with [`skipInversion`](lean/Determinacy.html#skipInversion), [`sequenceExecution`](lean/Determinacy.html#sequenceExecution), [`ifInversion`](lean/Determinacy.html#ifInversion) and [`whileInversion`](lean/Determinacy.html#whileInversion), Lemma 3.4 with [`PLBook.IMP.assignmentResult`](lean/Determinacy.html#assignmentResult), Theorem 3.7 with [`PLBook.IMP.deterministic`](lean/Determinacy.html#deterministic), Corollary 3.9 with [`PLBook.IMP.execPartialFunction`](lean/Determinacy.html#execPartialFunction), Example 3.10 with [`PLBook.IMP.omegaNoRun`](lean/Determinacy.html#omegaNoRun), and Exercise 3.4 with [`PLBook.IMP.whileExitGuard`](lean/Determinacy.html#whileExitGuard) on the shared execution relation. The two derived conditional rules of Lemma 2.4 are [`PLBook.IMP.ifTrue`](lean/Determinacy.html#ifTrue) and [`PLBook.IMP.ifFalse`](lean/Determinacy.html#ifFalse).
* In [`PLBook.IMP.Paths`](lean/Paths.html), Lemma 4.7 is [`finiteIffLength`](lean/Paths.html#finiteIffLength) on [`PathOfLength`](lean/Paths.html#PathOfLength), Lemma 4.12 is [`progress`](lean/Paths.html#progress) (corresponding to Leroy’s [`red_progress`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L317)), Lemma 4.13 is [`stepDeterminacy`](lean/Paths.html#stepDeterminacy), Example 4.16 is [`skipLoopInfinite`](lean/Paths.html#skipLoopInfinite) on [`infseq_with_function`](lean/Language.html#infseq_with_function), and Corollary 4.17 is [`omegaNoTerminate`](lean/Paths.html#omegaNoTerminate). [Progress for IMP commands](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L315-L335)
* For Chapter 5 in [`PLBook.IMP.Paths`](lean/Paths.html), Definition 5.2 and Lemma 5.3 are [`ectx`](lean/Paths.html#ectx), [`ectx.plug`](lean/Paths.html#ectx.plug) and [`stepInContext`](lean/Paths.html#stepInContext); Lemma 5.6 is [`liftLength`](lean/Paths.html#liftLength) (preserving exact length, compare Leroy’s [`red_seq_steps`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L342)); Lemma 5.7 is [`sequencePath`](lean/Paths.html#sequencePath); Theorem 5.8 is [`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence) (compare Leroy’s [`cexec_to_reds`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L363) and [`reds_to_cexec`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L399)); Lemma 5.10 is [`executionBeforeStep`](lean/Paths.html#executionBeforeStep) (compare [`red_append_cexec`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L390)); Lemma 5.11 is [`executionBeforePath`](lean/Paths.html#executionBeforePath); and Corollary 5.13 is [`terminalUnique`](lean/Paths.html#terminalUnique). [Sequence context in IMP](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L340-L356) · [Forward implication](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L361-L385) · [Backward step and reverse implication](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L388-L405)
* In [`PLBook.IMP.Equivalence`](lean/Equivalence.html), Definition 6.2 is [`Equivalent`](lean/Equivalence.html#Equivalent), Theorem 6.7 is [`loopUnfolding`](lean/Equivalence.html#loopUnfolding), Lemma 6.9 is [`equivalentBeforeSuffix`](lean/Equivalence.html#equivalentBeforeSuffix), Definition 6.10 is [`ccontext`](lean/Equivalence.html#ccontext) with [`ccontext.plug`](lean/Equivalence.html#ccontext.plug), Lemma 6.13 is [`equivalentAfterPrefix`](lean/Equivalence.html#equivalentAfterPrefix), Lemma 6.14 is [`equivalentInThen`](lean/Equivalence.html#equivalentInThen) and [`equivalentInElse`](lean/Equivalence.html#equivalentInElse), Theorem 6.15 is [`whileBodySubset`](lean/Equivalence.html#whileBodySubset) and [`equivalentWhileBody`](lean/Equivalence.html#equivalentWhileBody), and Theorem 6.16 is [`equivalentCongruence`](lean/Equivalence.html#equivalentCongruence).
* In [`PLBook.IMP.Denotation`](lean/Denotation.html), an outcome is an optional IMP state. The strict extension, flat order, pointwise order and finite approximations adapt the definitions in the seminar’s `Lecture/S02Order.lean` to arbitrary IMP guards and body meanings. Theorem 7.8 is [`sequencingAssoc`](lean/Denotation.html#sequencingAssoc), Corollary 7.9 is [`commandSequencingAssoc`](lean/Denotation.html#commandSequencingAssoc), Lemma 7.11 is [`flatLe_refl`](lean/Denotation.html#flatLe_refl), [`flatLe_antisymm`](lean/Denotation.html#flatLe_antisymm), [`flatLe_trans`](lean/Denotation.html#flatLe_trans), [`meaningLe_refl`](lean/Denotation.html#meaningLe_refl), [`meaningLe_antisymm`](lean/Denotation.html#meaningLe_antisymm) and [`meaningLe_trans`](lean/Denotation.html#meaningLe_trans), Lemma 7.12 is [`meaningLe_iff_graph`](lean/Denotation.html#meaningLe_iff_graph), Lemma 7.13 is [`intermediateStore`](lean/Denotation.html#intermediateStore), Lemma 7.14 is [`sequencingMono`](lean/Denotation.html#sequencingMono), Lemma 7.17 is [`outcomeChainCases`](lean/Denotation.html#outcomeChainCases), Theorem 7.19 is [`chainSup_isLub`](lean/Denotation.html#chainSup_isLub) and Example 7.20 is [`trueSkip_every_fixed`](lean/Denotation.html#trueSkip_every_fixed).
* In the same module, Lemma 8.2 is [`unfoldLoop_case1`](lean/Denotation.html#unfoldLoop_case1), [`unfoldLoop_case2`](lean/Denotation.html#unfoldLoop_case2) and [`unfoldLoop_case3`](lean/Denotation.html#unfoldLoop_case3); Definition 8.5 and Lemma 8.6 are [`CompletedRun`](lean/Denotation.html#CompletedRun), [`stageCount_run`](lean/Denotation.html#stageCount_run) and [`stageCount_inv`](lean/Denotation.html#stageCount_inv); Lemmas 8.7 and 8.8 are [`unfoldMono`](lean/Denotation.html#unfoldMono) and [`approxIncreasing`](lean/Denotation.html#approxIncreasing); Theorem 8.13 is [`loopLeastFixed`](lean/Denotation.html#loopLeastFixed) and [`whileDenotationLeastFixed`](lean/Denotation.html#whileDenotationLeastFixed); and Theorem 8.15 is [`unfoldContinuous`](lean/Denotation.html#unfoldContinuous). Its loop denotation is the pointwise supremum of the finite approximations.
* Lemma 9.4 is [`intermediateStore`](lean/Denotation.html#intermediateStore) in [`PLBook.IMP.Denotation`](lean/Denotation.html). In [`PLBook.IMP.Correspondence`](lean/Correspondence.html), Theorem 9.6 is [`executionIffDenotation`](lean/Correspondence.html#executionIffDenotation), Corollary 9.7 is [`graphAndDivergence`](lean/Correspondence.html#graphAndDivergence), Corollary 9.8 is [`equivalentIffDenoteEq`](lean/Correspondence.html#equivalentIffDenoteEq) and Corollary 9.10 is [`threeSemanticsAgreement`](lean/Correspondence.html#threeSemanticsAgreement).
* In [`PLBook.IMP.Hoare`](lean/Hoare.html), Lemmas 10.3 and 10.9 are [`evalSubst`](lean/Hoare.html#evalSubst) and [`writtenSubst`](lean/Hoare.html#writtenSubst). The two clauses of Theorem 10.10 are [`assignmentValid`](lean/Hoare.html#assignmentValid) and [`writtenAssignmentValid`](lean/Hoare.html#writtenAssignmentValid). Lemma 10.11 is [`assignmentPrecondition`](lean/Hoare.html#assignmentPrecondition), and Lemma 10.12 is [`validSequence`](lean/Hoare.html#validSequence) and [`validConsequence`](lean/Hoare.html#validConsequence). Definition 10.14 is [`wlp`](lean/Hoare.html#wlp), Theorem 10.15 is [`validIffWlp`](lean/Hoare.html#validIffWlp), Corollary 10.16 is [`wlpValid`](lean/Hoare.html#wlpValid), Lemma 10.17 is [`wlpMono`](lean/Hoare.html#wlpMono), and Theorem 10.18 is [`wlpSkip`](lean/Hoare.html#wlpSkip), [`wlpAssign`](lean/Hoare.html#wlpAssign), [`wlpSeq`](lean/Hoare.html#wlpSeq) and [`wlpIf`](lean/Hoare.html#wlpIf).
* In the same module, Theorem 11.6 is [`hoareSound`](lean/Hoare.html#hoareSound) for the six rules of [`Hoare`](lean/Hoare.html#Hoare), Lemma 11.7 is [`wlpWhile`](lean/Hoare.html#wlpWhile), Corollary 11.8 is [`invariantPostFixed`](lean/Hoare.html#invariantPostFixed), Definitions 11.9–11.10 are [`acom`](lean/Hoare.html#acom), [`acom.erase`](lean/Hoare.html#acom.erase), [`pre`](lean/Hoare.html#pre) and [`vc`](lean/Hoare.html#vc), and Theorem 11.11 is [`vcSound`](lean/Hoare.html#vcSound) and [`vcSoundValid`](lean/Hoare.html#vcSoundValid). For Chapter 12, Theorem 12.7 is [`totalHoareSound`](lean/Hoare.html#totalHoareSound) for [`TotalHoare`](lean/Hoare.html#TotalHoare), Definition 12.9 is [`wp`](lean/Hoare.html#wp) alongside [`wlp`](lean/Hoare.html#wlp), Lemma 12.10 is [`validIffWlp`](lean/Hoare.html#validIffWlp) and [`totalValidIffWp`](lean/Hoare.html#totalValidIffWp), and Lemma 12.11 is [`wpIffWlpAndTerm`](lean/Hoare.html#wpIffWlpAndTerm) and [`totalValid_valid`](lean/Hoare.html#totalValid_valid).
* Theorem 32.4 is [`PLBook.IMP.uniqueFold`](lean/Fold.html#uniqueFold) and Lemma 32.8 is [`PLBook.IMP.foldFusion`](lean/Fold.html#foldFusion) in [`PLBook.IMP.Fold`](lean/Fold.html). It includes existence, uniqueness and fusion for all four constructors of [`aexp`](lean/Language.html#aexp). The operations take values in an arbitrary type.
* Appendix A.4–A.5 follow the constant propagation chapter of the course. An abstract state is a [`Store`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L220). The relation $`\sigma\in\gamma(A)` is [`matches' s A`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L221). The order, the join and $`\{\}` are [`Le`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L228), [`Join`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L233) and [`Top`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L231). $`\mathrm{eval}^{\sharp}` and $`B^{\sharp}` are [`Aeval`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L293) and [`Beval`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L300), the update $`A[x\mapsto a]` is [`Update`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L355), and $`f^{\sharp}_{c}(A)` is [`Cexec A c`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L431), whose loop clause iterates at most [`num_iter = 20`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L403) times. Lemma A.4.3 is [`matches_Le`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L245), [`Le_Join_l`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L266), [`Le_Join_r`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L268) and [`Le_Top`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L249). Lemma A.4.5 is [`Aeval_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L312) and [`Beval_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L327). Lemma A.4.7 is [`fixpoint_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L411). Theorem A.4.8 is [`Cexec_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L447). [Constant propagation](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean)
* The simplifying constructors of Definition A.5.1 are [`mk_PLUS`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L43), [`mk_MINUS`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L58), [`mk_EQUAL`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L117), [`mk_LESSEQUAL`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L123), [`mk_NOT`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L129) and [`mk_AND`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L136), with the auxiliary [`mk_PLUS_CONST`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L30). Definitions A.5.2–A.5.3 are [`cp_aexp`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L532), [`cp_bexp`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L541), [`mk_IFTHENELSE`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L168), [`mk_WHILE`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L174) and [`cp_com`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L582). Lemma A.5.1 is [`mk_PLUS_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L95), [`mk_MINUS_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L103), [`mk_EQUAL_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L144), [`mk_LESSEQUAL_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L149), [`mk_NOT_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L154) and [`mk_AND_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L159). Lemma A.5.2 is [`cp_aexp_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L555) and [`cp_bexp_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L563). Lemma A.5.3 is [`cexec_mk_IFTHENELSE`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L179), [`cexec_mk_WHILE_done`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L185) and [`cexec_mk_WHILE_loop`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L191). Theorem A.5.4 is [`cp_com_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L602).
* Appendix A.6–A.7 follow the liveness and dead code chapter. A set of names is an [`IdentSet`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L13), a hash set. The development assumes one axiom, [`union_characterisation`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L25): a name is in a union exactly when it is in one of the two sets. $`\mathrm{FV}(b)` and $`\mathrm{RV}(c)` are [`fv_bexp b`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L48) and [`fv_com c`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L57). $`\mathrm{iter}(F,D,n,X)` is [`deadcode_fixpoint_rec F D n X`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L70), and $`\mathrm{iter}(F,D,20,\varnothing)` is [`deadcode_fixpoint F D`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L77). $`\mathrm{live}(c,L)` is [`live c L`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L100). Lemma A.6.4 is [`fixpoint_charact'`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L80) and [`fixpoint_upper_bound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L88). Lemma A.6.5 is [`live_upper_bound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L117). Theorem A.6.6 is [`live_while_charact`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L123). [Liveness and dead code](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean)
* $`\mathrm{elim}(c,L)` is [`dce c L`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L133), and $`\sigma|_X=\sigma''|_X` is [`agree X s u`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L147). Lemma A.7.1 is [`beval_agree`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L171). Theorem A.7.2 is [`dce_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L208).
