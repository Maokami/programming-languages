import PLBook.Disclosure
import PLBook.IMP.Equivalence

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Program Equivalence and Congruence" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

:::chapterGuide
*In this chapter.* Part 1 · operational semantics (big-step). This is the last operational chapter before the denotational chapters ([Chapters 7–9](chapter-07/index.html)).

*Limit of Chapter 5.* [Chapter 5](chapter-05/index.html) showed that big-step trees and small-step paths describe the same terminating executions _of one command_. It never compared two _different_ commands.

*Next.* Loop unfolding (§6.2) is an equation that every loop satisfies. [Chapter 7](chapter-07/index.html) asks whether a command’s meaning can be _defined_ as a solution of such an equation.
:::

*Lean 4* · [Equivalence.lean](lean/Equivalence.html) (8 theorems; Lemma 6.12, Theorem 6.18 and Corollary 6.19 are paper-only)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [program equivalence](glossary/index.html#term-program-equivalence)
  * $`c\equiv d`
  * The same initial and final state pairs admit terminating runs.
  * [Chapter 6](chapter-06/index.html#ch06-s1)
*
  * [loop unfolding](glossary/index.html#term-loop-unfolding)
  * $`W, U`
  * Expose one guard check and keep the original loop after the body.
  * [Chapter 6](chapter-06/index.html#ch06-s2)
*
  * [command context](glossary/index.html#term-command-context)
  * $`C[\ ]`
  * A command with one hole in a command position.
  * [Chapter 6](chapter-06/index.html#ch06-s4)
*
  * [congruence](glossary/index.html#term-congruence)
  * —
  * Replacing equivalent commands preserves equivalence in a context.
  * [Chapter 6](chapter-06/index.html#ch06-s4)
*
  * [observation](glossary/index.html#term-observation)
  * —
  * The part of a run’s behavior used to compare programs.
  * [Chapter 6](chapter-06/index.html#ch06-s1)
:::

# When are two programs the same?
%%%
tag := "ch06-s1"
%%%

A compiler may replace `while b do c` by `if b then (c; while b do c) else skip`. The new command tests the guard. If the guard is true, it runs the body once and then the original loop. If the guard is false, it runs `skip`. Its syntax tree is larger, and its derivations use different rules. Is the replacement allowed?

Every optimization pass, every refactoring tool and every compiler-correctness theorem rests on an answer to the question _when are two programs the same?_ The question runs through the whole book. Its answer always has two ingredients: an *observation*, which says what we look at in a run, and a _quantification_, which says from which initial states and inside which surrounding programs we look.

*Table 6.A (The question across the book).*

:::table +header
*
  * Where
  * Programs compared
  * Observation
  * Quantified over
*
  * This chapter (Definition 6.2)
  * two IMP commands
  * the entire final state of each terminating run
  * all initial states
*
  * Dead-assignment elimination ([Appendix A.7](appendix-a7/index.html))
  * a command and its optimized version
  * the values of a chosen set of names
  * initial states that agree on a computed set of names
*
  * Representation independence ([Chapter 31](chapter-31/index.html))
  * two implementations of an abstract type
  * the number a client returns
  * all well-typed clients
*
  * Contextual equivalence ([Chapter 37](chapter-37/index.html))
  * two PCF terms
  * a number or truth value
  * all closing contexts of ground type
:::

[Chapter 5](chapter-05/index.html) compared two descriptions, a tree and a path, of the executions of one command and found the same initial–final state pairs. We now use those pairs to compare different commands.

*Example 6.1 (An overwritten assignment).* Let $`x` and $`y` be distinct names. Compare `x := 0; x := y + 1` with `x := y + 1`. Fix a state $`\sigma`. In the first command the sequence rule passes through $`\sigma_1=\sigma[x\mapsto 0]`. Since $`x\neq y`, $`\sigma_1(y)=\sigma(y)`, so the second assignment writes $`\sigma(y)+1`. The first command ends in $`\sigma_1[x\mapsto\sigma(y)+1]`, the second in $`\sigma[x\mapsto\sigma(y)+1]`. Both hold $`\sigma(y)+1` at $`x` and $`\sigma(z)` at every other name $`z`, so they are equal. Only the first command passes through $`\sigma_1`.

Replace `y + 1` by `x + 1` and the agreement fails. From a state with $`\sigma(x)=4`, `x := 0; x := x + 1` ends with 1 in $`x`, while `x := x + 1` ends with 5. The second assignment now reads the value written by the first.

*Definition 6.2 (Program equivalence).* For a command $`c` let

$$`\mathrm{Exec}(c)=\{(\sigma,\sigma')\in\Sigma\times\Sigma\mid\sigma\vdash c\Downarrow\sigma'\}.`

Commands $`c` and $`d` are _equivalent_, written $`c\equiv d`, if $`\mathrm{Exec}(c)=\mathrm{Exec}(d)`, that is,

$$`c\equiv d\iff\forall\sigma,\sigma'\in\Sigma,\ \bigl(\sigma\vdash c\Downarrow\sigma'\iff\sigma\vdash d\Downarrow\sigma'\bigr).`

The relation $`\equiv` is *program equivalence*. It is reflexive, symmetric and transitive, because equality of sets is. By [Chapter 3, Corollary 3.9](chapter-03/index.html#ch03-s3), $`\mathrm{Exec}(c)` is the graph of a partial function.

*Observation.* An *observation* is what a notion of equivalence compares about a run. Definition 6.2 observes the entire final state of each terminating execution. It does not observe intermediate states such as $`\sigma_1` above, the shape of a derivation, or the number of steps. An initial state from which a command has no terminating execution contributes no pair. By [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2), each $`\sigma` is the first component of at most one pair in $`\mathrm{Exec}(c)`. So $`c\equiv d` says: from each $`\sigma`, either neither command terminates, or both do and their final states are equal.

*Example 6.3 ($`x := x + 0\equiv\mathsf{skip}`).* The only rule whose conclusion has an assignment at the root is the assignment rule, so every execution of `x := x + 0` from $`\sigma` ends in $`\sigma[x\mapsto\sigma(x)+0]=\sigma`. The only rule for skip also ends in $`\sigma`. Both sets of pairs equal $`\{(\sigma,\sigma)\mid\sigma\in\Sigma\}`. In the transitions of [A.6](imp-card/index.html#imp-a6) the assignment takes one step and skip takes none; Definition 6.2 does not observe this difference.

*Equivalence versus refinement.* Equality in Definition 6.2 requires both inclusions. A *refinement* requires only one: every behavior of the implementation must be permitted by the specification. One must then say what counts as a behavior and which program supplies it. The correctness theorem for compiled commands ([Appendix A.3, Theorem A.3.2](appendix-a3/index.html#app-a3-s2)), for example, starts from a terminating source run and constructs a target run; its direction and its observation are part of its statement.

# Loop unfolding
%%%
tag := "ch06-s2"
%%%

*Definition 6.4 (Loop unfolding).* Fix a guard $`b` and a command $`c`, and write

$$`W=\mathsf{while}\ b\ \mathsf{do}\ c,\qquad U=\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}.`

$`U` is the _unfolding_ of $`W`, and the rewrite from $`W` to $`U` is *loop unfolding*. The $`W` inside $`U` is the same fixed loop; $`U` is not defined recursively.

The intuition mirrors the two loop rules. If $`B(b,\sigma)=\mathsf{true}`, $`U` runs $`c` and then $`W`, as the loop iteration rule does. If $`B(b,\sigma)=\mathsf{false}`, $`U` runs skip and stays in $`\sigma`, as the loop exit rule does.

*Example 6.5 (One iteration, two trees).* Take the loop of [Chapter 2 (§2.4)](chapter-02/index.html#ch02-s4): $`b` is `x < 1`, $`c` is `x := x + 1`, and $`\sigma(x)=0`. Put $`\sigma_1=\sigma[x\mapsto1]`. The guard is true in $`\sigma` and false in $`\sigma_1`. The derivation for $`W` ends with the loop iteration rule:

$$`\frac{B(x<1,\sigma)=\mathsf{true}\qquad\dfrac{}{\sigma\vdash x:=x+1\Downarrow\sigma_1}\qquad\dfrac{B(x<1,\sigma_1)=\mathsf{false}}{\sigma_1\vdash W\Downarrow\sigma_1}}{\sigma\vdash W\Downarrow\sigma_1}`

The same two subderivations, joined by the sequence rule and the derived rule for a true guard, give a derivation for $`U`:

$$`\frac{B(x<1,\sigma)=\mathsf{true}\qquad\dfrac{\dfrac{}{\sigma\vdash x:=x+1\Downarrow\sigma_1}\qquad\dfrac{B(x<1,\sigma_1)=\mathsf{false}}{\sigma_1\vdash W\Downarrow\sigma_1}}{\sigma\vdash(x:=x+1;W)\Downarrow\sigma_1}}{\sigma\vdash U\Downarrow\sigma_1}`

The leaves are the same; only the joining rules differ. The subderivation of $`\sigma_1\vdash W\Downarrow\sigma_1` appears unchanged in both trees. The general proof performs the same rearrangement.

Check the false branch as well. Starting at $`x=1` in Example 6.5, $`W` exits and $`U` takes the skip branch. For an always-true guard and a skip body, unfolding still leaves the original divergent loop in the true branch. Replacing that branch with a single execution of skip instead would introduce a terminating run.

For $`U`, the derived conditional rules of [Chapter 2, Lemma 2.4](chapter-02/index.html#ch02-s2) read

$$`\frac{B(b,\sigma)=\mathsf{true}\quad\sigma\vdash(c;W)\Downarrow\sigma'}{\sigma\vdash U\Downarrow\sigma'}\qquad\frac{B(b,\sigma)=\mathsf{false}\quad\sigma\vdash\mathsf{skip}\Downarrow\sigma'}{\sigma\vdash U\Downarrow\sigma'}`

*Lemma 6.6 (Inversion facts).* For all $`\sigma,\sigma'`:

1. A derivation of $`\sigma\vdash W\Downarrow\sigma'` ends with the loop exit rule or the loop iteration rule.
2. A derivation of $`\sigma\vdash U\Downarrow\sigma'` ends with the conditional rule, whose premise derives $`\sigma\vdash k\Downarrow\sigma'`, where $`k` is $`c;W` if $`B(b,\sigma)=\mathsf{true}` and skip otherwise.
3. If $`\sigma\vdash(c;W)\Downarrow\sigma'`, there is $`\sigma_1` with $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash W\Downarrow\sigma'`.
4. If $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`, then $`\sigma'=\sigma`.

*Proof.* Facts 1, 2 and 4 are inversion ([Chapter 3, Lemma 3.3](chapter-03/index.html#ch03-inversion)): only the listed rules have a loop, a conditional, or skip at the root of their conclusion. Fact 3 is [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3). $`\square`

*Theorem 6.7 (Loop unfolding).* For every guard $`b`, command $`c` and states $`\sigma,\sigma'`,

$$`\sigma\vdash W\Downarrow\sigma'\iff\sigma\vdash U\Downarrow\sigma'.`

Hence $`W\equiv U`.

*Proof strategy.* In each direction, invert the last rule of the given derivation and place its premises under other rules. No induction is needed: the loop premise is _moved_ into the new tree, not _transformed_. §6.4 shows what changes when it must be transformed.

*Proof.* Write $`D:J` for “$`D` is a derivation of $`J`”.

*Forward, iteration case.* Suppose $`D:\sigma\vdash W\Downarrow\sigma'` ends with the loop iteration rule.

1. Its premises give $`B(b,\sigma)=\mathsf{true}`, a state $`\sigma_1`, $`D_1:\sigma\vdash c\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`.
2. The sequence rule applied to $`D_1` and $`D_2` gives $`\sigma\vdash(c;W)\Downarrow\sigma'`.
3. The derived rule for a true guard gives $`\sigma\vdash U\Downarrow\sigma'`.

*Forward, exit case.* Suppose $`D` ends with the loop exit rule.

1. Its side condition and conclusion give $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`.
2. The skip rule gives $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`.
3. The derived rule for a false guard gives $`\sigma\vdash U\Downarrow\sigma'`.

By Lemma 6.6(1) there are no other cases.

*Reverse.* Let $`E:\sigma\vdash U\Downarrow\sigma'`.

1. By Lemma 6.6(2), $`E` has a premise $`\sigma\vdash k\Downarrow\sigma'` with $`k` selected by $`B(b,\sigma)`.
2. If $`B(b,\sigma)=\mathsf{true}`, then $`k=c;W`, and Lemma 6.6(3) gives $`\sigma_1` with $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash W\Downarrow\sigma'`.
3. These two judgments and $`B(b,\sigma)=\mathsf{true}` are the premises of the loop iteration rule, which gives $`\sigma\vdash W\Downarrow\sigma'`.
4. If $`B(b,\sigma)=\mathsf{false}`, then $`k=\mathsf{skip}`, Lemma 6.6(4) gives $`\sigma'=\sigma`, and the loop exit rule gives $`\sigma\vdash W\Downarrow\sigma'`.

Both directions hold for all $`\sigma,\sigma'`, so $`\mathrm{Exec}(W)=\mathrm{Exec}(U)`. $`\square`

:::disclosure
Lean 4 formalization · loopUnfolding

```signature
theorem PLBook.IMP.loopUnfolding (b : PLBook.IMP.bexp) (c : PLBook.IMP.com)
    (s t : PLBook.IMP.store) :
    PLBook.IMP.cexec s (.WHILE b c) t ↔
      PLBook.IMP.cexec s (.IFTHENELSE b (.SEQ c (.WHILE b c)) .SKIP) t
```

Splits the forward direction by `cases run` using `ifFalse` and `ifTrue`, and inverts the conditional in the reverse direction by case splitting on `beval s b` and applying `sequenceExecution`. [View full proof in Equivalence.lean](lean/Equivalence.html#loopUnfolding)
:::

*Scope.* The theorem has no termination hypothesis. Take $`b` true and $`c` skip. By [Chapter 2 (§2.4)](chapter-02/index.html#ch02-s4), $`W` has no terminating execution; by the reverse direction neither has $`U`. Both sets of pairs are empty, hence equal. The unfolding must keep the loop: replacing $`c;W` by $`c` alone gives a command that is not equivalent to $`W` (Exercise 6.2). Compare the loop iteration case of the determinacy proof in [Chapter 3](chapter-03/index.html#ch03-s2), where the loop premise had to be compared with a second derivation and therefore needed an induction hypothesis.

*Example 6.8 (The small-step view).* In the transitions of [A.6](imp-card/index.html#imp-a6), if $`B(b,\sigma)=\mathsf{true}` then $`\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle` and, by the conditional step, $`\langle U,\sigma\rangle\to\langle c;W,\sigma\rangle`. If the guard is false, both step to $`\langle\mathsf{skip},\sigma\rangle`. By inversion each configuration has exactly this one transition, and neither $`W` nor $`U` is skip. So a finite path from either to $`\langle\mathsf{skip},\sigma'\rangle` begins with that transition and continues from the same configuration. Hence $`\langle W,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle` exactly when $`\langle U,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`, with paths of equal length. [Chapter 5, Theorem 5.8](chapter-05/index.html#ch05-s3) turns this into a second proof of Theorem 6.7. The small-step loop rule is itself one loop unfolding. Example 6.3, by contrast, relates commands whose paths have different lengths: path length is not observed.

# Replacement before a suffix
%%%
tag := "ch06-s3"
%%%

An unfolded loop usually sits inside a larger program. Take the loop of Example 6.5 followed by `y := x` with $`y\neq x`. From $`\sigma(x)=0` the loop ends in $`\sigma_1` and the suffix in $`\sigma_1[y\mapsto1]`. By Theorem 6.7, $`U` also ends in $`\sigma_1`, and the same suffix derivation completes a run of `U; y := x`.

*Lemma 6.9 (Replacement before a suffix).* For all commands $`c,d,a`: if $`c\equiv d`, then $`(c;a)\equiv(d;a)`.

*Proof.*

1. Fix $`\sigma,\sigma'` with $`\sigma\vdash(c;a)\Downarrow\sigma'`.
2. [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) gives $`\sigma_1` with $`\sigma\vdash c\Downarrow\sigma_1` and $`\sigma_1\vdash a\Downarrow\sigma'`.
3. Since $`c\equiv d`, $`\sigma\vdash d\Downarrow\sigma_1`.
4. The sequence rule gives $`\sigma\vdash(d;a)\Downarrow\sigma'`.
5. The converse is the same argument with $`c,d` exchanged ($`\equiv` is symmetric). $`\square`

:::disclosure
Lean 4 formalization · equivalentBeforeSuffix

```signature
theorem PLBook.IMP.equivalentBeforeSuffix (c d a : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c d) :
    PLBook.IMP.Equivalent (.SEQ c a) (.SEQ d a)
```

Unfolds sequential execution via `sequenceExecution` and rewrites the left command’s relation using `eq`. [View full proof in Equivalence.lean](lean/Equivalence.html#equivalentBeforeSuffix)
:::

With Theorem 6.7 this gives $`(W;a)\equiv(U;a)` for every $`a`.

*Why the entire state is observed.* Step 3 hands the entire intermediate state $`\sigma_1` to the suffix. Suppose we observed only the final value of one name $`x`. For $`y\neq x`, `y := 1` and `y := 2` would count as equivalent, since both leave $`x` unchanged. The suffix `x := y` separates them. With that weaker observation Lemma 6.9 would fail. Dead-assignment elimination ([Appendix A.7](appendix-a7/index.html)) observes only a chosen set of names, and compensates by comparing runs from states that agree on a computed set of names.

# Congruence: replacement in any position
%%%
tag := "ch06-s4"
%%%

Lemma 6.9 replaces a command in one position: to the left of a semicolon. An optimizer rewrites anywhere, for example inside the body of a loop. Consider

$$`\mathsf{while}\ x<10\ \mathsf{do}\ (y:=y+0;\ x:=x+1).`

Example 6.3 says $`y:=y+0\equiv\mathsf{skip}`. May we replace it inside the loop body? We need a general principle: _replacing a subcommand by an equivalent one gives an equivalent command._

:::annotatedFormula
*Filling a command hole*

$$`C=\square;\,d\qquad C[c]=c;\,d`

* $`\square` marks one place where a command can go.
* $`d` is fixed by the context. It stays to the right of the semicolon after filling.
* $`C[c]` is a complete command. With an equivalent replacement $`c'`, congruence gives $`C[c]\equiv C[c']`.
:::

*Definition 6.10 (Command contexts).* *Command contexts* are given by the grammar

$$`C::=\square\mid C;d\mid d;C\mid\mathsf{if}\ b\ \mathsf{then}\ C\ \mathsf{else}\ d\mid\mathsf{if}\ b\ \mathsf{then}\ d\ \mathsf{else}\ C\mid\mathsf{while}\ b\ \mathsf{do}\ C`

where $`d` ranges over commands and $`b` over guards. Each context has exactly one hole $`\square`. $`C[c]` is the command obtained by putting $`c` in the hole. In the example, $`C=\mathsf{while}\ x<10\ \mathsf{do}\ (\square;\ x:=x+1)`, and we compare $`C[y:=y+0]` with $`C[\mathsf{skip}]`.

*Definition 6.11 (Congruence).* An equivalence relation $`R` on commands is a *congruence* if $`c\mathrel{R}c'` implies, for all commands $`d` and guards $`b`,

$$`(c;d)\mathrel{R}(c';d),\quad(d;c)\mathrel{R}(d;c'),\quad(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)\mathrel{R}(\mathsf{if}\ b\ \mathsf{then}\ c'\ \mathsf{else}\ d),`

$$`(\mathsf{if}\ b\ \mathsf{then}\ d\ \mathsf{else}\ c)\mathrel{R}(\mathsf{if}\ b\ \mathsf{then}\ d\ \mathsf{else}\ c'),\quad(\mathsf{while}\ b\ \mathsf{do}\ c)\mathrel{R}(\mathsf{while}\ b\ \mathsf{do}\ c').`

*Lemma 6.12 (One layer suffices).* If $`R` is a congruence and $`c\mathrel{R}c'`, then $`C[c]\mathrel{R}C[c']` for every context $`C`.

*Proof strategy.* Contexts are finite syntax trees, and each production of Definition 6.10 adds one layer, which Definition 6.11 handles. So we use structural induction on $`C`.

*Proof.*

1. If $`C=\square`, then $`C[c]=c\mathrel{R}c'=C[c']`.
2. If $`C=C_1;d`, the induction hypothesis gives $`C_1[c]\mathrel{R}C_1[c']`, and the first clause of Definition 6.11 gives $`(C_1[c];d)\mathrel{R}(C_1[c'];d)`.
3. The other four productions are handled the same way, each by its own clause. $`\square`

So to show that $`\equiv` is a congruence we need five one-layer facts. Lemma 6.9 is the first. Two more are short.

*Lemma 6.13 (Replacement after a prefix).* If $`c\equiv d`, then $`(a;c)\equiv(a;d)`.

*Proof.*

1. Let $`\sigma\vdash(a;c)\Downarrow\sigma'`. [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) gives $`\sigma_1` with $`\sigma\vdash a\Downarrow\sigma_1` and $`\sigma_1\vdash c\Downarrow\sigma'`.
2. Since $`c\equiv d`, $`\sigma_1\vdash d\Downarrow\sigma'`.
3. The sequence rule gives $`\sigma\vdash(a;d)\Downarrow\sigma'`; exchange $`c,d` for the converse. $`\square`

:::disclosure
Lean 4 formalization · equivalentAfterPrefix

```signature
theorem PLBook.IMP.equivalentAfterPrefix (a c d : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c d) :
    PLBook.IMP.Equivalent (.SEQ a c) (.SEQ a d)
```

Inverts sequential execution via `sequenceExecution` and transports the second subderivation at the intermediate store using `eq`. [View full proof in Equivalence.lean](lean/Equivalence.html#equivalentAfterPrefix)
:::

*Lemma 6.14 (Replacement in a branch).* If $`c\equiv c'`, then $`(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)\equiv(\mathsf{if}\ b\ \mathsf{then}\ c'\ \mathsf{else}\ d)`, and likewise for the else branch.

*Proof.*

1. Inverting the conditional rule, $`\sigma\vdash(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)\Downarrow\sigma'` holds exactly when $`\sigma\vdash k\Downarrow\sigma'`, where $`k` is $`c` if $`B(b,\sigma)=\mathsf{true}` and $`d` otherwise.
2. If the guard is true, $`\sigma\vdash c\Downarrow\sigma'\iff\sigma\vdash c'\Downarrow\sigma'` by $`c\equiv c'`. If it is false, both sides select the same $`d`.
3. In either case the conditional rule gives the other command. The else branch is symmetric. $`\square`

:::disclosure
Lean 4 formalization · equivalentInThen, equivalentInElse

```signature
theorem PLBook.IMP.equivalentInThen (b : PLBook.IMP.bexp) (c c' d : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c c') :
    PLBook.IMP.Equivalent (.IFTHENELSE b c d) (.IFTHENELSE b c' d)
```

```signature
theorem PLBook.IMP.equivalentInElse (b : PLBook.IMP.bexp) (c d d' : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent d d') :
    PLBook.IMP.Equivalent (.IFTHENELSE b c d) (.IFTHENELSE b c d')
```

Each lemma inverts `cexec_ifthenelse`, splits on `beval s b`, and transports the matching branch using `eq` while keeping the other branch unchanged. [equivalentInThen](lean/Equivalence.html#equivalentInThen) · [equivalentInElse](lean/Equivalence.html#equivalentInElse)
:::

*Theorem 6.15 (Replacement inside a loop body).* Let $`c\equiv c'`, $`W=\mathsf{while}\ b\ \mathsf{do}\ c` and $`W'=\mathsf{while}\ b\ \mathsf{do}\ c'`. Then $`W\equiv W'`.

*Why case analysis is not enough.* Try the strategy of Theorem 6.7 and invert the last rule of $`D:\sigma\vdash W\Downarrow\sigma'`. In the iteration case the premises are $`D_1:\sigma\vdash c\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`. The hypothesis $`c\equiv c'` converts $`D_1`. But $`D_2` is again a judgment about $`W`, and we need one about $`W'`: converting $`D_2` is the very problem we started with. A loop may run its body any number of times, so no fixed number of case splits suffices. Structural induction on the command does not help either, because the conclusion and the premise $`D_2` mention the _same_ command $`W`. What does shrink is the derivation: $`D_2` has smaller height than $`D`. So we use induction on derivations ([Chapter 3, Lemma 3.5](chapter-03/index.html#ch03-s1)), with the induction property

$$`P(D)\ :=\ \sigma\vdash W'\Downarrow\sigma'\qquad\text{for }D:\sigma\vdash W\Downarrow\sigma'.`

*Proof.* By induction on the height of $`D`.

*Exit case.* Suppose $`D` ends with the loop exit rule.

1. Then $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`.
2. The loop exit rule for $`W'` has the same guard $`b`, so it gives $`\sigma\vdash W'\Downarrow\sigma`.

*Iteration case.* Suppose $`D` ends with the loop iteration rule.

1. Its premises are $`B(b,\sigma)=\mathsf{true}`, $`D_1:\sigma\vdash c\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`.
2. From $`D_1` and $`c\equiv c'`, $`\sigma\vdash c'\Downarrow\sigma_1`.
3. $`D_2` has smaller height than $`D`, so the induction hypothesis $`P(D_2)` gives $`\sigma_1\vdash W'\Downarrow\sigma'`.
4. The loop iteration rule for $`W'`, applied to $`B(b,\sigma)=\mathsf{true}` and steps 2–3, gives $`\sigma\vdash W'\Downarrow\sigma'`.

This proves $`\mathrm{Exec}(W)\subseteq\mathrm{Exec}(W')`. Since $`c'\equiv c` by symmetry, the same proof with $`c,c'` exchanged gives the converse. $`\square`

:::disclosure
Lean 4 formalization · whileBodySubset, equivalentWhileBody

```signature
theorem PLBook.IMP.whileBodySubset {b : PLBook.IMP.bexp} {c c' : PLBook.IMP.com}
    (eq : PLBook.IMP.Equivalent c c') :
    ∀ {s t : PLBook.IMP.store} {w : PLBook.IMP.com},
      PLBook.IMP.cexec s w t → w = .WHILE b c → PLBook.IMP.cexec s (.WHILE b c') t
```

```signature
theorem PLBook.IMP.equivalentWhileBody (b : PLBook.IMP.bexp) (c c' : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c c') :
    PLBook.IMP.Equivalent (.WHILE b c) (.WHILE b c')
```

`whileBodySubset` generalizes the loop command to `w` and inducts on `cexec s w t`, converting the body premise via `eq` and the recursive loop premise via `ih2`; `equivalentWhileBody` applies it in both directions. [whileBodySubset](lean/Equivalence.html#whileBodySubset) · [equivalentWhileBody](lean/Equivalence.html#equivalentWhileBody)
:::

Each guard test reads the same state on both sides; only the derivations of the bodies differ. Unlike in Theorem 6.7, the loop premise $`D_2` is transformed, and the induction hypothesis performs the transformation.

*Table 6.B (Three proof methods in this chapter).*

:::table +header
*
  * Aspect
  * Theorem 6.7 (unfolding)
  * Lemma 6.12 (contexts)
  * Theorem 6.15 (loop body)
*
  * Method
  * case analysis on the last rule
  * structural induction on $`C`
  * induction on derivations (height)
*
  * What shrinks
  * nothing needs to
  * the context (syntax)
  * the derivation (execution)
*
  * Loop premise $`D_2`
  * moved unchanged
  * —
  * transformed from $`W` to $`W'` by the induction hypothesis
*
  * Why this method
  * the new tree reuses every premise
  * contexts are finite trees
  * the body runs unboundedly often; the command does not shrink
:::

*Theorem 6.16 (Program equivalence is a congruence).* $`\equiv` is a congruence. Consequently, if $`c\equiv c'` then $`C[c]\equiv C[c']` for every context $`C`.

*Proof.* $`\equiv` is an equivalence relation (§6.1). The five clauses of Definition 6.11 are Lemma 6.9, Lemma 6.13, Lemma 6.14 (both branches) and Theorem 6.15. The consequence is Lemma 6.12. $`\square`

:::disclosure
Lean 4 formalization · ccontext, ccontext.plug, equivalentCongruence

```signature
theorem PLBook.IMP.equivalentCongruence (C : PLBook.IMP.ccontext) {c c' : PLBook.IMP.com}
    (eq : PLBook.IMP.Equivalent c c') :
    PLBook.IMP.Equivalent (C.plug c) (C.plug c')
```

`ccontext` encodes the six-production grammar of Definition 6.10, and structural induction on `C` dispatches each constructor to `equivalentBeforeSuffix`, `equivalentAfterPrefix`, `equivalentInThen`, `equivalentInElse` and `equivalentWhileBody`. [View full proof in Equivalence.lean](lean/Equivalence.html#equivalentCongruence)
:::

In the example above, Example 6.3 and Theorem 6.16 give $`C[y:=y+0]\equiv C[\mathsf{skip}]`.

*Example 6.17 (Repeated unfolding).* Theorem 6.7 applies again to the copy of $`W` inside $`U`, so $`W\equiv U`. The context $`\mathsf{if}\ b\ \mathsf{then}\ (c;\square)\ \mathsf{else}\ \mathsf{skip}` and Theorem 6.16 give $`U\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;U)\ \mathsf{else}\ \mathsf{skip}`, hence $`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;U)\ \mathsf{else}\ \mathsf{skip}`. Each copy of the guard is tested in its own state. For the loop of Example 6.5 from $`\sigma(x)=0`, the first test reads $`\sigma`, where `x < 1` holds, and the second reads $`\sigma_1`, where it fails; the result is $`\sigma_1`. Evaluating both tests in $`\sigma` would run the body twice and end with 2 in $`x`.

# Three notions of sameness
%%%
tag := "ch06-s5"
%%%

A rewrite can change the syntax while preserving each observation. Fix an observation name $`r`. In each command context and from each initial state, compare the sets of final values in $`r` with the hole filled by each candidate in turn. Big-step equivalence compares whole final states. Theorem 6.16 carries that equivalence through every context, so the observed sets agree. Conversely, agreement in the contexts $`\square;(r:=y)` lets Theorem 6.18 recover big-step equivalence by reading every name $`y` through $`r`.

*Table 6.1 (What stays the same after unfolding).*

:::table +header
*
  * Comparison
  * Test
  * One unfolding of the loop
*
  * Syntactic identity
  * Same constructor tree
  * The loop and the conditional have different outer constructors.
*
  * Big-step equivalence
  * Same terminating state pairs for every input
  * The true branch runs the body and the original loop. The false branch leaves the state unchanged.
*
  * Contextual equivalence
  * Same set of final values at the fixed name $`r` for every context and initial state
  * By Theorem 6.16, unfolding preserves whole final states in every context, so it preserves the observed values. Theorem 6.18 gives the converse through suffix contexts.
:::

*Table 6.C (Equivalence, congruence, observational equivalence).*

:::table +header
*
  * Notion
  * What it is
  * What is observed
  * Quantified over
  * In this book
*
  * Program equivalence $`\equiv`
  * a relation between two commands
  * entire final state of terminating runs
  * initial states
  * Definition 6.2
*
  * Congruence
  * a _property_ of a relation
  * —
  * all contexts $`C`
  * Definition 6.11; Theorem 6.16 for $`\equiv`
*
  * Observational (contextual) equivalence
  * a relation defined through contexts
  * one small observation (one name; a ground value)
  * all contexts and initial states
  * Theorem 6.18 for IMP; Chapters 31 and 37
:::

Program equivalence is chosen by us, and congruence must then be proved (Theorem 6.16). Contextual equivalence is defined so that it is automatically preserved by contexts, but checking it directly means quantifying over all contexts. In IMP the two coincide.

*Theorem 6.18 (One name and one suffix suffice).* Fix a name $`r`. For a command $`c`, a state $`\sigma` and a name $`y`, let $`O(c,\sigma,y)` be the set of values $`\sigma''(r)` such that $`\sigma\vdash c;(r:=y)\Downarrow\sigma''`. Then $`c\equiv d` if and only if $`O(c,\sigma,y)=O(d,\sigma,y)` for all $`\sigma` and $`y`.

*Proof.*

1. By [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) and the assignment rule, $`O(c,\sigma,y)=\{\sigma'(y)\mid\sigma\vdash c\Downarrow\sigma'\}`.
2. If $`c\equiv d`, the right-hand side of step 1 is the same for $`c` and $`d`.
3. Conversely, assume equal observations and let $`\sigma\vdash c\Downarrow\sigma'`. Then $`O(c,\sigma,y)\neq\emptyset`, so $`O(d,\sigma,y)\neq\emptyset`, and $`d` has a terminating execution from $`\sigma`, say to $`\sigma''`.
4. By determinacy ([Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2)), $`O(c,\sigma,y)=\{\sigma'(y)\}` and $`O(d,\sigma,y)=\{\sigma''(y)\}` for every $`y`. Hence $`\sigma'(y)=\sigma''(y)` for every $`y`, so $`\sigma'=\sigma''` and $`\sigma\vdash d\Downarrow\sigma'`.
5. Exchanging $`c` and $`d` gives the other inclusion. $`\square`

Now call $`c` and $`d` _contextually equivalent_ if, for every context $`C` and state $`\sigma`, $`C[c]` and $`C[d]` can leave the same set of final values in $`r` from $`\sigma`. If $`c\equiv d`, Theorem 6.16 gives $`C[c]\equiv C[d]`, so the final values agree. Conversely, the contexts $`\square;(r:=y)` and Theorem 6.18 give $`c\equiv d`. So in IMP, $`\equiv` is exactly contextual equivalence for this observation.

*Scope.* Step 4 fixes one final state $`\sigma''` for all names, and this needs determinacy. Add the choice command of [Chapter 3, Example 3.11](chapter-03/index.html#ch03-s3). One command sets the values at $`x,y` to $`(0,0)` or $`(1,1)`; another sets them to $`(0,1)` or $`(1,0)`. Each name alone shows the values 0 and 1 after either command, yet only the first can end with equal values at $`x` and $`y`. In [Chapter 31](chapter-31/index.html) and [Chapter 37](chapter-37/index.html) the contexts contain functions and types, and showing that a relational or denotational criterion implies contextual equivalence becomes a major theorem.

# Bridge: the loop as an equation
%%%
tag := "ch06-s6"
%%%

Theorem 6.7 says more than that two commands agree. It says that $`W` _satisfies an equation_ in which $`W` occurs on both sides.

*Corollary 6.19 (Loop equation).* For a relation $`X\subseteq\Sigma\times\Sigma` put

$$`\Phi(X)=\{(\sigma,\sigma)\mid B(b,\sigma)=\mathsf{false}\}\cup\{(\sigma,\sigma')\mid B(b,\sigma)=\mathsf{true},\ \exists\sigma_1.\ (\sigma,\sigma_1)\in\mathrm{Exec}(c),\ (\sigma_1,\sigma')\in X\}.`

Then $`\mathrm{Exec}(W)=\Phi(\mathrm{Exec}(W))`.

*Proof.*

1. By Theorem 6.7, $`(\sigma,\sigma')\in\mathrm{Exec}(W)` if and only if $`\sigma\vdash U\Downarrow\sigma'`.
2. By Lemma 6.6(2),(4) and the conditional and skip rules, $`\sigma\vdash U\Downarrow\sigma'` if and only if either $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`, or $`B(b,\sigma)=\mathsf{true}` and $`\sigma\vdash(c;W)\Downarrow\sigma'`.
3. By Lemma 6.6(3) and the sequence rule, $`\sigma\vdash(c;W)\Downarrow\sigma'` if and only if some $`\sigma_1` has $`(\sigma,\sigma_1)\in\mathrm{Exec}(c)` and $`(\sigma_1,\sigma')\in\mathrm{Exec}(W)`. $`\square`

*Example 6.20 (Too many solutions).* Let $`b` be true and $`c` be skip. Then $`\mathrm{Exec}(c)` is the identity, and $`\Phi(X)=X` for _every_ relation $`X`. Every relation solves the equation, yet $`\mathrm{Exec}(W)=\emptyset`, the smallest one. The equation alone does not determine the loop; execution picks the least solution.

This raises the question of the next three chapters. Can we _define_ the meaning of `while b do c` directly as a distinguished solution of its unfolding equation, computed from the meanings of $`b` and $`c` alone, without any derivations? [Chapter 7](chapter-07/index.html) replaces relations by state transformers $`\Sigma\to\Sigma_\bot` and orders them by information. [Chapter 8](chapter-08/index.html) obtains the loop’s meaning as the least fixed point of the unfolding operator, and [Chapter 9](chapter-09/index.html) proves that this meaning agrees with execution.

# Exercises
%%%
tag := "ch06-s7"
number := false
%%%

*6.1.* Prove $`((c_1;c_2);c_3)\equiv(c_1;(c_2;c_3))`. Name both intermediate states $`\sigma_1,\sigma_2`.

*6.2.* Refute $`(\mathsf{while}\ b\ \mathsf{do}\ c)\equiv(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ \mathsf{skip})`. Give a guard, a body and an initial state from which both terminate, and compute both final states. _Optional hint:_ you may keep a body of the form `x := x + 1` and look for a guard and initial state for which the guard is still true after one run of the body.

*6.3.* Suppose IMP had an output command. One loop emits an output and then runs forever; another runs forever silently. Does Definition 6.2 distinguish them? What additional observation would?

*6.4.* Prove $`(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ c)\equiv c`. Here a _step_ means applying or inverting the last rule of a derivation, not a small-step transition. Which property of the single conditional rule makes each direction one such step?

*6.5.* Let $`c\sim d` hold when $`c` and $`d` terminate from exactly the same initial states. Show that $`\sim` is an equivalence relation but not a congruence.

*6.6.* Prove $`(\mathsf{while}\ b\ \mathsf{do}\ c)\equiv(\mathsf{while}\ b\ \mathsf{do}\ (\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ \mathsf{skip}))`. Note that the bodies are _not_ equivalent; why does Theorem 6.15 not apply, and which step of its proof still works?

*6.7.* For $`b` equal to `x <= 0` and $`c` equal to `skip`, compute $`\Phi` of Corollary 6.19 and describe all its solutions. Which one is $`\mathrm{Exec}(W)`?

*Further problem.* Decide whether $`\mathsf{if}\ b\ \mathsf{then}\ (c;a)\ \mathsf{else}\ (d;a)` and $`(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d);a` are equivalent for all commands. Then compare $`\mathsf{if}\ b\ \mathsf{then}\ (a;c)\ \mathsf{else}\ (a;d)` with $`a;(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)`. First mark in which state each command evaluates the guard. Give one sufficient condition on $`a` and $`b` (a necessary condition is not required) and a counterexample when it fails.

::::proofExercise
Without looking at §6.2, construct a derivation for $`U` from a derivation for $`W`, in both possible last-rule cases (Theorem 6.7).

:::disclosure
Hint

Invert the last rule of $`D:\sigma\vdash W\Downarrow\sigma'` using Lemma 6.6(1): it ends either with the loop iteration rule or with the loop exit rule.
:::

:::disclosure
Premises

In the iteration case you obtain $`B(b,\sigma)=\mathsf{true}`, $`D_1:\sigma\vdash c\Downarrow\sigma_1`, and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`. In the exit case you obtain $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`.
:::

:::disclosure
Conclusion

In the iteration case join $`D_1` and $`D_2` by the sequence rule and apply the true-guard derived conditional rule. In the exit case apply the skip rule and the false-guard derived conditional rule.
:::

:::disclosure
Proof outline

Case analysis on the last rule, with no induction. The recursive loop derivation $`D_2` is moved unchanged into the new tree rather than transformed; by contrast, Theorem 6.15 needs induction on derivations because it transforms $`D_2` into a derivation for $`W'`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch06-s8"
number := false
%%%

*Definitions · 10 minutes.* Write $`W` and $`U`, state Theorem 6.7 with both state quantifiers explicit, and review Table 6.A on what Definition 6.2 observes.

*Joint proof · 30 minutes.* Prove Theorem 6.7 (both directions) and Lemma 6.9, then contrast with Theorem 6.15 (loop body congruence) using Table 6.B to highlight why Theorem 6.15 needs induction on derivations.

*Proof review · 20 minutes.* Test Exercise 6.2 and Exercise 6.5 (an equivalence that fails congruence), then walk through Theorem 6.16 and Example 6.20 to bridge to [Chapter 7](chapter-07/index.html).

*Facilitator’s hint.* Put the loop premise $`D_2:\sigma_1\vdash W\Downarrow\sigma'` on the board twice—once for Theorem 6.7 (moved unchanged) and once for Theorem 6.15 (transformed to $`W'` by the induction hypothesis).

# Solutions and Further Reading
%%%
tag := "ch06-s9"
number := false
%%%

*6.1.* [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3) twice gives $`\sigma\vdash c_1\Downarrow\sigma_1`, $`\sigma_1\vdash c_2\Downarrow\sigma_2`, $`\sigma_2\vdash c_3\Downarrow\sigma'`. Regroup with the sequence rule twice; the converse regroups the same three derivations.

*6.2.* Guard `x < 2`, body `x := x + 1`, $`\sigma(x)=0`. The conditional ends with 1 in $`x`, the loop with 2. Other names are unchanged.

*6.3.* No: both sets of pairs are empty. An observation recording outputs produced so far, also on nonterminating runs, separates them.

*6.4.* The premise of the conditional rule is $`\sigma\vdash k\Downarrow\sigma'` with $`k` the selected branch; both branches are $`c`, so $`k=c` whatever the guard. One inversion, respectively one rule application, suffices.

*6.5.* $`\sim` is an equivalence because it compares sets. `x := 0` $`\sim` `x := 1` (both always terminate), but in the context $`\square;\ \mathsf{while}\ x=1\ \mathsf{do}\ \mathsf{skip}` the first terminates everywhere and the second nowhere.

*6.6.* Induction on the height of $`D:\sigma\vdash W\Downarrow\sigma'` as in Theorem 6.15. In the iteration case $`B(b,\sigma)=\mathsf{true}`, so the conditional selects $`c` and $`\sigma\vdash c\Downarrow\sigma_1` converts by the conditional rule (and back by inversion). Only equivalence _from states where the guard is true_ is used.

*6.7.* $`\Phi(X)=\{(\sigma,\sigma)\mid\sigma(x)>0\}\cup\{(\sigma,\sigma')\in X\mid\sigma(x)\le0\}`. The solutions are exactly the relations whose pairs starting at $`\sigma(x)>0` are the identity pairs, with arbitrary pairs starting at $`\sigma(x)\le0`. $`\mathrm{Exec}(W)` is the least: the identity on $`\sigma(x)>0`.

*Further problem.* The suffix version is an equivalence: in each branch invert the conditional and [Chapter 2, Lemma 2.6](chapter-02/index.html#ch02-s3), then regroup. For the prefix version, the first command tests $`b` in $`\sigma`, the second in the state $`\sigma_1` after $`a`. It suffices that $`a` preserves the guard: $`\sigma\vdash a\Downarrow\sigma_1` implies $`B(b,\sigma_1)=B(b,\sigma)`. Counterexample: guard `x = 0`, prefix `x := 1`, branches `y := 1` and `y := 2`, $`x\neq y`, $`\sigma(x)=0`.

*Further reading.* T. Nipkow and G. Klein, [_Concrete Semantics_](https://concrete-semantics.org/concrete-semantics.pdf#page=92), §7.2.4: the same equivalence of commands, with Lemmas 7.3–7.6 and 7.8 (loop unfolding, replacement inside loops, congruence); Exercises 7.5–7.6 for further equivalences of conditionals and loops. B. C. Pierce et al., _Software Foundations_, Vol. 2 (_Programming Language Foundations_), chapter _Equiv_: behavioral equivalence and congruence for Imp, mechanized in Coq/Rocq. G. Winskel, _The Formal Semantics of Programming Languages_ (MIT Press, 1993): equivalence of IMP commands in operational and denotational form.

# Sources and Formalization
%%%
tag := "ch06-notes"
number := false
%%%

The execution rules follow Leroy’s IMP as presented in [A.5](imp-card/index.html#imp-a5). Definition 6.2 is [`Equivalent`](lean/Equivalence.html#Equivalent) and Definition 6.10 is [`ccontext`](lean/Equivalence.html#ccontext) with [`ccontext.plug`](lean/Equivalence.html#ccontext.plug) in `PLBook/IMP/Equivalence.lean`. [Source and proof references](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.2.4](https://concrete-semantics.org/concrete-semantics.pdf#page=92)

* *Theorem 6.7.* Formulated in this book; corresponds to CS Lemma 7.3. Lean: [`loopUnfolding`](lean/Equivalence.html#loopUnfolding) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 6.9.* Formulated in this book. Lean: [`equivalentBeforeSuffix`](lean/Equivalence.html#equivalentBeforeSuffix) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 6.12.* Formulated in this book. Paper proof only ([§6.4](chapter-06/index.html#ch06-s4); instantiated for [`Equivalent`](lean/Equivalence.html#Equivalent) in [`equivalentCongruence`](lean/Equivalence.html#equivalentCongruence)).
* *Lemma 6.13.* Formulated in this book. Lean: [`equivalentAfterPrefix`](lean/Equivalence.html#equivalentAfterPrefix) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 6.14.* Formulated in this book. Lean: [`equivalentInThen`](lean/Equivalence.html#equivalentInThen), [`equivalentInElse`](lean/Equivalence.html#equivalentInElse) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 6.15.* Formulated in this book; corresponds to CS Lemma 7.5. Lean: [`whileBodySubset`](lean/Equivalence.html#whileBodySubset), [`equivalentWhileBody`](lean/Equivalence.html#equivalentWhileBody) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 6.16.* Formulated in this book; corresponds to the congruence remark of CS §7.2.4. Lean: [`equivalentCongruence`](lean/Equivalence.html#equivalentCongruence) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 6.18.* Formulated in this book. Paper proof only ([§6.5](chapter-06/index.html#ch06-s5)).
* *Corollary 6.19.* Formulated in this book. Paper proof only ([§6.6](chapter-06/index.html#ch06-s6)).
