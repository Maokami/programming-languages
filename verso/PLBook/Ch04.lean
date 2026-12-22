import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Small-Step Semantics and Infinite Paths" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

:::chapterGuide
*In this chapter.* Part 1 · operational semantics · small-step branch. [Chapters 2–3](chapter-02/index.html) gave the big-step style; [Chapter 5](chapter-05/index.html) proves that the two styles agree on terminating runs.

*Limit of Chapter 3.* A big-step judgment $`\sigma\vdash c\Downarrow\sigma'` records only finished runs. [Chapter 3’s determinacy theorem](chapter-03/index.html#ch03-s2) compares two _finished_ runs and is silent about a loop such as $`\Omega=\mathsf{while\ true\ do\ skip}`.

*Next.* This chapter supplies single steps, finite paths, progress, determinacy of a step, and infinite paths. [Chapter 5](chapter-05/index.html) proves $`\sigma\vdash c\Downarrow\sigma'` if and only if $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`, and [Chapter 6](chapter-06/index.html) compares programs.
:::

*Lean 4* · [Paths.lean](lean/Paths.html) (5 declarations; Theorems 4.19 and 4.21 are paper-only)

*Motivation: following a run one step at a time.* [Chapter 2 (§2.4)](chapter-02/index.html#ch02-s4) showed that $`\Omega` has no big-step execution tree. That is all the big-step semantics can say about it: there is _no_ derivation. What would we see if we followed $`\Omega` one instruction at a time, as a debugger does? The first guard test leaves the state alone and places the body `skip` in front of the loop. Discarding that `skip` brings us back to where we started. The run is an endless two-configuration cycle.

[Chapter 3](chapter-03/index.html#ch03-s3) also left a question open. Its determinacy theorem ([Theorem 3.7](chapter-03/index.html#ch03-s2)) says that two _terminating_ executions of the same command from the same state agree. Could one run from a given start terminate while another diverges? The big-step semantics cannot even state that question, because it has no object that represents a nonterminating run.

A *small-step semantics* (an *operational semantics* of individual steps) fills both gaps. Each rule describes one step that a command can take in a state. The expression evaluation function $`\mathrm{eval}` of [Chapter 1](chapter-01/index.html#ch01-s2) is used unchanged to compute the right-hand side of an assignment; what is new is a record of how the state and the _remaining_ command change, one step at a time.

*Table 4.A (Big-step versus small-step).*

:::table +header
*
  * Aspect
  * Big-step (Ch. 2–3)
  * Small-step (this chapter)
*
  * Judgment form
  * $`\sigma\vdash c\Downarrow\sigma'`
  * $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`
*
  * One derivation records
  * an entire terminating run
  * one step of a run
*
  * Termination
  * a derivation exists
  * a finite path to $`\langle\mathsf{skip},\sigma'\rangle` exists
*
  * Nontermination
  * only _absence_ of derivations
  * _presence_ of an infinite path
*
  * Intermediate states
  * invisible
  * every configuration on a path
*
  * Stuck (error) versus loop
  * indistinguishable: both have no derivation
  * distinct: a stuck configuration has no successor; a diverging one has an infinite path
*
  * Typical proof techniques
  * induction on derivations, inversion
  * structural induction on commands, induction on path length, closed sets for infinite paths
:::

The last two rows are the point of the chapter. In Part 2 the distinction between _stuck_ and _diverging_ becomes the content of type safety ([Chapter 17](chapter-17/index.html)).

*Roadmap.* §4.1 defines configurations and the step relation. §4.2 joins steps into finite paths and defines termination. §4.3 proves that every unfinished IMP command has exactly one next step. §4.4 describes infinite runs, first by indexing them with natural numbers and then by step-closed sets, and proves that every IMP configuration either terminates or diverges, never both.

# Configurations and the step relation
%%%
tag := "ch04-s1"
%%%

*Definition 4.1 (Residual command).* A *residual command* is an IMP command ([Chapter 2, Definition 2.2](chapter-02/index.html#ch02-s1)) read as the work that still remains to be done. The residual command $`\mathsf{skip}` means that no work remains.

*Definition 4.2 (Configuration).* A *configuration* is a pair $`\langle c,\sigma\rangle` of a residual command $`c` and a state $`\sigma`. We write $`p,q,r` for configurations.

*Definition 4.3 (Step relation).* The _step relation_ (or *transition* relation) $`p\to q` is the least relation closed under the following six rules ([A.6](imp-card/index.html#imp-a6)). When $`p\to q` we call $`q` a _successor_ of $`p`. Write $`W` for $`\mathsf{while}\ b\ \mathsf{do}\ c`.

$$`\frac{}{\langle x:=e,\sigma\rangle\to\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle}\ (\text{assign})`

$$`\frac{}{\langle \mathsf{skip};d,\sigma\rangle\to\langle d,\sigma\rangle}\ (\text{skip-discard})\qquad\frac{\langle c,\sigma\rangle\to\langle c',\sigma'\rangle}{\langle c;d,\sigma\rangle\to\langle c';d,\sigma'\rangle}\ (\text{lift})`

$$`\frac{}{\langle \mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,\sigma\rangle\to\langle k,\sigma\rangle}\ (\text{if}),\quad k=\begin{cases}c_1 & B(b,\sigma)=\mathsf{true}\\ c_2 & B(b,\sigma)=\mathsf{false}\end{cases}`

$$`\frac{B(b,\sigma)=\mathsf{false}}{\langle W,\sigma\rangle\to\langle\mathsf{skip},\sigma\rangle}\ (\text{loop exit})\qquad\frac{B(b,\sigma)=\mathsf{true}}{\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle}\ (\text{loop iteration})`

No rule has a conclusion starting at $`\langle\mathsf{skip},\sigma\rangle`. We refer to the six rules as the small-step assignment rule, the skip-discarding rule, the lifting rule, and the small-step conditional, loop exit and loop iteration rules.

Two design choices deserve attention. First, only the _left_ operand of a sequence can step; there is no rule for stepping the right operand while the left one waits. Second, the loop iteration rule installs a fresh copy of the body before the next guard test. Some books instead _unfold_ a loop to `if b then (c; W) else skip` in one unconditional step. That convention changes step counts; this book uses Definition 4.3 throughout (see also Example 4.14).

*Example 4.4 (One step, three rule applications).* Let $`a` be `x := 1`, $`c` be `y := x`, $`d` be `z := 0`, and $`\tau=\sigma[x\mapsto1]`. To find the first step of $`(a;c);d`, follow left children down to $`a`, then read the tree from the assignment axiom downwards:

$$`\dfrac{\dfrac{\dfrac{}{\langle a,\sigma\rangle\to\langle\mathsf{skip},\tau\rangle}}{\langle a;c,\sigma\rangle\to\langle\mathsf{skip};c,\tau\rangle}}{\langle(a;c);d,\sigma\rangle\to\langle(\mathsf{skip};c);d,\tau\rangle}`

Three rule applications (one assignment, two lifts) justify _one_ step of the whole command. The derivation never inspects $`d`. Which rules justify the _next_ step is Exercise 4.4.

# Finite paths and termination
%%%
tag := "ch04-s2"
%%%

*Definition 4.5 (Finite path).* The *finite path* relation $`p\to^*q` is defined inductively by two rules: stay at $`p`, or take a first step and continue.

$$`\frac{}{p\to^*p}\ (\text{zero})\qquad\frac{p\to r\quad r\to^*q}{p\to^*q}\ (\text{step})`

We write $`p\to^n q` when there are configurations $`p_0,\ldots,p_n` with $`p_0=p`, $`p_n=q`, and $`p_i\to p_{i+1}` for every $`0\le i<n`. Each $`p_i\to p_{i+1}` is an _edge_; $`n` counts edges, and the list has $`n+1` configurations.

*Example 4.6 (A complete three-step path).* Let $`a` be `x := 2`, $`d` be `y := x` with $`x\ne y`, $`\sigma_1=\sigma[x\mapsto2]` and $`\sigma'=\sigma_1[y\mapsto2]`. Then

$$`\langle a;d,\sigma\rangle\to\langle\mathsf{skip};d,\sigma_1\rangle\to\langle d,\sigma_1\rangle\to\langle\mathsf{skip},\sigma'\rangle.`

The first edge lifts the assignment step of $`a`; the second discards skip without changing the state; the third executes $`d`, which reads 2 from $`x`. The big-step tree for the same command has two assignment leaves and one sequence root: one tree versus three edges.

*Lemma 4.7 (Length of a finite path).* For all configurations $`p,q`, $`p\to^*q\iff\exists n\in\mathbb N,\ p\to^n q`.

*Proof strategy.* The two sides are built differently, so each direction uses the induction that matches its hypothesis: induction on the derivation of $`p\to^*q` for ($`\Rightarrow`), and induction on $`n` for ($`\Leftarrow`). In the second direction the induction property must quantify over the start $`p`, because the induction hypothesis will be applied at the _successor_ $`r`, not at $`p`.

*Proof.*

1. ($`\Rightarrow`) Induct on a derivation $`D` of $`p\to^*q` with property $`\exists n,\ p\to^n q`.
2. If $`D` ends with (zero), then $`q=p`; take $`n=0` and the one-entry list $`p`.
3. If $`D` ends with (step) from $`p\to r` and $`r\to^*q`, the induction hypothesis for the tail gives $`r\to^j q`. Prepending $`p\to r` gives $`p\to^{j+1}q`.
4. ($`\Leftarrow`) Induct on $`n` with $`Q(n)\coloneqq\forall p,q,\ p\to^n q\Rightarrow p\to^*q`.
5. For $`n=0` the endpoints coincide; use (zero).
6. For $`n=j+1` split off the first edge $`p\to r`. The remaining $`j` edges give $`r\to^j q`, so $`Q(j)` at start $`r` gives $`r\to^*q`. Rule (step) reattaches $`p\to r`. $`\square`

:::disclosure
Lean 4 formalization · finiteIffLength

```signature
theorem PLBook.IMP.finiteIffLength
    {α : Sort u} {R : α → α → Prop} {p q : α} :
    PLBook.IMP.star R p q ↔ ∃ n, PLBook.IMP.PathOfLength R n p q
```

The forward direction inducts on `star R p q` to accumulate the edge count in `PathOfLength`; the reverse direction inducts on `PathOfLength` to rebuild `star`. [View full proof in Paths.lean](lean/Paths.html#finiteIffLength)
:::

*Definition 4.8 (Termination).* Command $`c` _terminates_ from $`\sigma` with result $`\sigma'` when $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`. A configuration $`p` _terminates_ if $`p\to^*\langle\mathsf{skip},\sigma'\rangle` for some $`\sigma'`.

Example 4.6 terminates after three steps. Stopping after two edges gives a finite path too, but its residual command $`d` still has work to do. Rule (zero) makes $`\to^*` reflexive (so $`\mathsf{skip}` terminates in zero steps), and joining two paths at a common configuration makes it transitive while adding their lengths. For instance, `if true then (x := 2; y := x) else skip` reaches $`\langle a;d,\sigma\rangle` in one step; joining with Example 4.6 gives four edges and five configurations.

# Progress and determinacy of a step
%%%
tag := "ch04-progress"
%%%

*Definition 4.9 (Irreducible configuration).* A configuration $`p` is _irreducible_ if it has no successor: there is no $`q` with $`p\to q`.

*Definition 4.10 (Stuck configuration).* A configuration is _stuck_ if it is irreducible and its residual command is not $`\mathsf{skip}`.

*Definition 4.11 (Maximal finite path).* A finite path $`p\to^n q` is _maximal_ if $`q` is irreducible, that is, no further edge can be appended. A maximal finite path ends either at skip (the run terminated) or at a stuck configuration.

Can an unfinished IMP command get stuck? Can it have two different next steps? These are two separate questions, contrasted in Table 4.B.

*Table 4.B (Progress versus determinacy of a step).*

:::table +header
*
  * Aspect
  * Progress (Lemma 4.12)
  * Determinacy (Lemma 4.13)
*
  * Says
  * a successor _exists_ unless the command is skip
  * there is _at most one_ successor
*
  * Rules out
  * stuck configurations
  * branching runs
*
  * Proof
  * structural induction on $`c`
  * structural induction on $`c`, two steps generalized
*
  * Sequence case uses
  * induction hypothesis for the left operand
  * induction hypothesis for the left operand; skip-discard and lift never compete
*
  * Broken by
  * adding `abort` (no rule)
  * adding a second loop rule (Example 4.14)
:::

*Lemma 4.12 (Progress of commands).* For every command $`c` and state $`\sigma`, either $`c=\mathsf{skip}` or there are $`d,\sigma'` with $`\langle c,\sigma\rangle\to\langle d,\sigma'\rangle`. Hence no IMP configuration is stuck.

*Proof strategy.* Only the lift rule has a step as a premise, and that premise concerns the left child. So structural induction on $`c` suffices, with the state universally quantified inside the induction property:

$$`P(c)\coloneqq\forall\sigma,\ c=\mathsf{skip}\ \lor\ \exists d,\sigma',\ \langle c,\sigma\rangle\to\langle d,\sigma'\rangle.`

*Proof.*

1. $`c=\mathsf{skip}`: the first alternative holds.
2. $`c=(x:=e)`: rule (assign) gives a successor.
3. $`c` a conditional: rule (if) steps to the branch selected by $`B(b,\sigma)`.
4. $`c=W`: if $`B(b,\sigma)=\mathsf{false}` use (loop exit), otherwise (loop iteration).
5. $`c=c_1;c_2`: we must show the second alternative. Apply $`P(c_1)` at $`\sigma`.
6. If $`c_1=\mathsf{skip}`, (skip-discard) gives $`\langle\mathsf{skip};c_2,\sigma\rangle\to\langle c_2,\sigma\rangle`.
7. Otherwise $`P(c_1)` supplies $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma'\rangle`, and (lift) gives $`\langle c_1;c_2,\sigma\rangle\to\langle c_1';c_2,\sigma'\rangle`. Neither case needs a step of $`c_2`. $`\square`

:::disclosure
Lean 4 formalization · progress

```signature
theorem PLBook.IMP.progress (c : PLBook.IMP.com) (s : PLBook.IMP.store) :
    c = .SKIP ∨ ∃ d t, PLBook.IMP.red (c, s) (d, t)
```

Structural induction on `c` handles the base forms directly and splits on the left induction hypothesis in the `SEQ` case to choose `red_seq_done` or `red_seq_step`. [View full proof in Paths.lean](lean/Paths.html#progress)
:::

*Lemma 4.13 (Determinacy of a step).* If $`p\to q` and $`p\to r`, then $`q=r`.

*Proof strategy.* Write $`p=\langle c,\sigma\rangle` and use structural induction on $`c` with the induction property

$$`D(c)\coloneqq\forall\sigma,q,r,\ (\langle c,\sigma\rangle\to q)\land(\langle c,\sigma\rangle\to r)\Rightarrow q=r.`

The state and both successors are quantified _inside_ $`D(c)`, because in the sequence case we apply the induction hypothesis for $`c_1` to two steps whose successors are not yet known to be equal. In each case we list every rule whose conclusion can start with the given command (inversion) and compare.

*Proof.*

1. $`c=\mathsf{skip}`: no rule concludes a step from skip, so there is nothing to compare.
2. $`c=(x:=e)`: only (assign) applies. Both successors are $`\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle`, since $`\mathrm{eval}` is a function.
3. $`c` a conditional: only (if) applies, and the same value $`B(b,\sigma)` selects the same branch.
4. $`c=W`: the two loop rules have contradictory side conditions. The single value $`B(b,\sigma)` allows exactly one of them, so both steps used the same rule and have the same successor.
5. $`c=\mathsf{skip};c_2`: (lift) would need a premise $`\langle\mathsf{skip},\sigma\rangle\to\ldots`, which no rule provides (case 1). So both steps are (skip-discard), and both reach $`\langle c_2,\sigma\rangle`. In particular, skip-discard and lift never compete.
6. $`c=c_1;c_2` with $`c_1\neq\mathsf{skip}`: (skip-discard) does not match, so both steps are (lift), with premises $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma'\rangle` and $`\langle c_1,\sigma\rangle\to\langle c_1'',\sigma''\rangle`. By $`D(c_1)`, $`c_1'=c_1''` and $`\sigma'=\sigma''`. Appending the unchanged $`c_2` gives equal successors. $`\square`

:::disclosure
Lean 4 formalization · stepDeterminacy

```signature
theorem PLBook.IMP.stepDeterminacy
    {p q r : PLBook.IMP.com × PLBook.IMP.store}
    (h₁ : PLBook.IMP.red p q) (h₂ : PLBook.IMP.red p r) : q = r
```

Induction on `h₁` generalizing `r` mirrors the six cases above: `cases h₂` rules out impossible combinations (such as a step from `.SKIP`) and applies the induction hypothesis in `red_seq_step`. [View full proof in Paths.lean](lean/Paths.html#stepDeterminacy)
:::

Progress gives every non-skip configuration a successor; Lemma 4.13 makes it unique. Unlike [Chapter 3’s determinacy theorem](chapter-03/index.html#ch03-s2), which needs two _completed_ executions, Lemma 4.13 applies at every step of every run, finished or not.

*Example 4.14 (A convention that breaks determinacy).* Suppose we kept our loop iteration rule and _also_ added the unfolding rule $`\langle W,\sigma\rangle\to\langle\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip},\sigma\rangle`. Then $`\langle\Omega,\sigma\rangle` has the two syntactically different successors $`\langle\mathsf{skip};\Omega,\sigma\rangle` and $`\langle\mathsf{if\ true\ then}\ (\mathsf{skip};\Omega)\ \mathsf{else\ skip},\sigma\rangle`. Case 4 of the proof fails. Each convention alone is deterministic; mixing them is not.

# Infinite paths
%%%
tag := "ch04-s3"
%%%

*Definition 4.15 (Infinite path, divergence).* An *infinite path* from $`p` is a function $`f:\mathbb N\to\mathrm{Config}` with $`f(0)=p` and $`f(i)\to f(i+1)` for every $`i`. A configuration *diverges* when an infinite path starts at it.

*Example 4.16 (An infinite path indexed by the natural numbers).* Fix $`\sigma` and put $`p=\langle\Omega,\sigma\rangle`, $`p'=\langle\mathsf{skip};\Omega,\sigma\rangle`. Since $`B(\mathsf{true},\sigma)=\mathsf{true}`, (loop iteration) gives $`p\to p'`, and (skip-discard) gives $`p'\to p`. Set $`f(2i)=p` and $`f(2i+1)=p'`. At an even index the required edge is $`p\to p'`. At an odd index $`2i+1` the next index is $`2(i+1)`, so the required edge is $`p'\to p`. Since $`f(0)=p`, $`f` is an infinite path and $`p` diverges.

:::disclosure
Lean 4 formalization · skipLoopInfinite

```signature
theorem PLBook.IMP.skipLoopInfinite (s : PLBook.IMP.store) :
    PLBook.IMP.infseq_with_function PLBook.IMP.red (.WHILE .TRUE .SKIP, s)
```

The proof exhibits the alternating function `fun i => if i % 2 = 0 then head else body` and verifies each step by parity using `red_while_loop` and `red_seq_done`. [View full proof in Paths.lean](lean/Paths.html#skipLoopInfinite)
:::

The function shows that _one_ infinite run exists. That $`\Omega` has no terminating run is a separate claim.

*Corollary 4.17 ($`\Omega` does not terminate).* For every $`\sigma` there is no $`\sigma'` with $`\langle\Omega,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`.

*Proof.*

1. By induction on $`n` show: if $`p\to^n q` then $`q\in\{p,p'\}`. For $`n=0`, $`q=p`.
2. For $`n=j+1`, the configuration before the last edge lies in $`\{p,p'\}` by the induction hypothesis (induct on the path written as prefix plus last edge, which Definition 4.5’s list form allows). By Lemma 4.13 the unique successor of $`p` is $`p'` and that of $`p'` is $`p`.
3. By Lemma 4.7 any $`p\to^*q` has some length $`n`, so $`q\in\{p,p'\}`.
4. Neither $`p` nor $`p'` has residual command skip. $`\square`

:::disclosure
Lean 4 formalization · omegaNoTerminate

```signature
theorem PLBook.IMP.omegaNoTerminate (s t : PLBook.IMP.store) :
    ¬ PLBook.IMP.star PLBook.IMP.red (.WHILE .TRUE .SKIP, s) (.SKIP, t)
```

An auxiliary induction on `star` shows that every configuration reachable from `(.WHILE .TRUE .SKIP, s)` stays in the two-element cycle using `stepDeterminacy`, so it can never equal `(.SKIP, t)`. [View full proof in Paths.lean](lean/Paths.html#omegaNoTerminate)
:::

The set $`\{p,p'\}` deserves a name: each of its members has a successor inside the set. This gives a way to describe infinite runs without choosing indices.

*Definition 4.18 (Step-closed set).* A set $`S` of configurations is *step-closed* if every $`r\in S` has some successor $`q` with $`q\in S`. The successor may be _any_ member of $`S`, including $`r` itself.

The last sentence matters. In a transition system whose only edge is $`r\to r`, the one-element set $`\{r\}` is step-closed, and $`r` diverges via the constant function $`f(i)=r`. (No IMP configuration steps to itself, Exercise 4.9, but the definition must not exclude this case.)

*Theorem 4.19 (Closed sets and infinite paths).* An IMP configuration $`p` diverges if and only if $`p` belongs to some step-closed set.

*Proof strategy.* ($`\Rightarrow`) is immediate: take the range of the path. For ($`\Leftarrow`) we build $`f` by recursion on $`\mathbb N`, maintaining the invariant $`f(n)\in S`. Determinacy (Lemma 4.13) makes each next value _forced_, so no choice among successors is needed.

*Proof.*

1. ($`\Rightarrow`) Given an infinite path $`f` from $`p`, let $`S=\{f(i)\mid i\in\mathbb N\}`. Then $`p=f(0)\in S`, and $`f(i)\in S` has the successor $`f(i+1)\in S`.
2. ($`\Leftarrow`) Let $`S` be step-closed with $`p\in S`. Define $`f(0)=p` and $`f(n+1)=` the unique successor of $`f(n)`.
3. This is well defined while $`f(n)\in S`: closure gives a successor in $`S`, and Lemma 4.13 says it is the only successor. So $`f(n+1)` exists and lies in $`S`; by induction on $`n`, $`f(n)\in S` for all $`n`.
4. By construction $`f(0)=p` and $`f(n)\to f(n+1)`. $`\square`

Unfolding this recursion for $`S=\{p,p'\}` yields exactly the even/odd function of Example 4.16. In a nondeterministic system step 2 must _choose_ a successor in $`S` at each stage (see Exercise 4.8).

*Example 4.20 (Divergence without repetition).* Let $`W` be `while true do x := x + 1` with body $`a`, and let $`\sigma_i` agree with $`\sigma` except $`\sigma_i(x)=i`. The infinite set $`S=\{\langle W,\sigma_i\rangle,\langle a;W,\sigma_i\rangle,\langle\mathsf{skip};W,\sigma_{i+1}\rangle\mid i\in\mathbb N\}` is step-closed, so $`\langle W,\sigma_0\rangle` diverges although no configuration repeats.

*Theorem 4.21 (Termination–divergence dichotomy).* Every IMP configuration $`p` either terminates or diverges, and not both.

*Proof.*

1. (At least one.) Let $`N` be the set of configurations with no finite path to any $`\langle\mathsf{skip},\sigma'\rangle`. Suppose $`p` does not terminate, that is, $`p\in N`.
2. $`N` is step-closed: if $`r\in N`, its command is not skip (else the zero path terminates), so Lemma 4.12 gives a successor $`q`. If $`q` had a path to skip, rule (step) would give one from $`r`; hence $`q\in N`.
3. By Theorem 4.19, $`p` diverges.
4. (Not both.) Let $`f` be an infinite path from $`p` and $`p=p_0\to\cdots\to p_n=\langle\mathsf{skip},\sigma'\rangle`. By induction on $`i\le n`, $`f(i)=p_i`: $`f(0)=p_0`, and Lemma 4.13 identifies $`f(i+1)` with $`p_{i+1}`.
5. Then $`f(n)=\langle\mathsf{skip},\sigma'\rangle\to f(n+1)`, which no rule allows. $`\square`

*Scope and bridge.* Step 4 uses determinacy essentially: in a nondeterministic language an infinite path can coexist with a terminating run from the same input. Step 2 uses progress essentially: with an `abort` command, failure to reach skip can mean a finite stuck run (Further problem). [Chapter 5](chapter-05/index.html) connects Definition 4.8 to the big-step semantics; by Theorem 4.21, absence of a big-step derivation for IMP will then mean exactly divergence.

## Nondeterminism and Concurrent Interleaving
%%%
tag := "ch04-interleaving"
%%%

Which assignment wins in `(x := 1) ∥ (x := 2)`? For this subsection only, extend IMP with $`c_1\parallel c_2`. Both commands share one state. At each step choose a side that can move. The other command stays in place and sees the updated state on its next turn.

$$`\frac{\langle c_1,\sigma\rangle\to\langle c'_1,\sigma'\rangle}{\langle c_1\parallel c_2,\sigma\rangle\to\langle c'_1\parallel c_2,\sigma'\rangle}`

$$`\frac{\langle c_2,\sigma\rangle\to\langle c'_2,\sigma'\rangle}{\langle c_1\parallel c_2,\sigma\rangle\to\langle c_1\parallel c'_2,\sigma'\rangle}`

Write $`s=\mathsf{skip}`. When both sides finish, take one final step $`\langle s\parallel s,\sigma\rangle\to\langle s,\sigma\rangle`. Let $`a` be `x := 1`, $`b` be `x := 2` and $`\sigma_i=\sigma[x\mapsto i]`. Start with $`x=0` and try each first step.

$$`\begin{aligned}
\langle a\parallel b,\sigma_0\rangle &\to\langle s\parallel b,\sigma_1\rangle\to\langle s\parallel s,\sigma_2\rangle\to\langle s,\sigma_2\rangle,\\
\langle a\parallel b,\sigma_0\rangle &\to\langle a\parallel s,\sigma_2\rangle\to\langle s\parallel s,\sigma_1\rangle\to\langle s,\sigma_1\rangle.
\end{aligned}`

The first successors differ, so Lemma 4.13 fails for this extension. Even the final values differ. The last writer leaves $`x=2` on the first path and $`x=1` on the second.

Can `(x := x + 1) ∥ (x := x + 1)` lose an increment? The assignment rule of Definition 4.3 combines the read and the write in one atomic step. Either order gives $`0\to1\to2` for the value of $`x`. To model threads that load and store separately, use distinct temporary variables in `(u := x; x := u + 1) ∥ (v := x; x := v + 1)`. Track just the assignments.

1. Both sides load before either writes. `u := x` and `v := x` give $`u=v=0`.
2. The left side executes `x := u + 1` and writes $`x=1`.
3. The right side executes `x := v + 1` using its saved zero and writes $`x=1` again.

Running either side to completion before starting the other would give $`x=2`. Chapter 2 has no `∥` in its grammar. Its big-step judgment gives the final state of either thread run alone or of a fixed sequence of assignments. The small-step rules above generate the interleavings of the parallel command by choosing which thread steps next.

# Exercises
%%%
tag := "ch04-s4"
number := false
%%%

*4.1.* How many steps does `if true then skip else x := 1` take to terminate? Compare with `skip` using Definition 4.8.

*4.2.* Show that no path of positive length starts at $`\langle\mathsf{skip},\sigma\rangle`. Does $`\to^*` nevertheless relate it to itself? Is the zero-length path from it maximal (Definition 4.11)?

*4.3.* For the loop of Example 4.20, write $`f(3i)`, $`f(3i+1)`, $`f(3i+2)` explicitly and justify every edge.

*4.4.* In Example 4.4, derive the _second_ step of $`(a;c);d` from $`\langle(\mathsf{skip};c);d,\tau\rangle`. Name the rule at each node. How many rule applications, and how many steps of the whole command?

*4.5.* Call the configurations of Example 4.6 $`p_0,\ldots,p_3`. (a) Build a derivation of $`p_0\to^*p_3` by starting from $`p_3\to^*p_3` and prepending the three edges from the end. (b) Apply the ($`\Rightarrow`) proof of Lemma 4.7 to that derivation and record the length it assigns to _each_ of the four subderivations, from the zero-step one up.

*4.6.* Suppose two steps start at $`\langle c;d,\sigma\rangle`. Can one be skip-discard while the other is lift? Using Lemma 4.13 for $`c`, prove both successors agree.

*4.7.* Let $`\Omega` be as above and $`p=\langle(\mathsf{skip};\Omega);x:=1,\sigma\rangle`. (a) Derive its step; count rule applications and steps separately. (b) Show it is the only step by checking every rule. (c) Show $`p` diverges and decide whether `x := 1` is ever executed.

*4.8.* A transition system has configurations $`r,s,t` and edges $`r\to r`, $`r\to s`, $`s\to t`. (a) Which configurations lie in some step-closed set? Prove membership and non-membership. (b) Does Lemma 4.13’s conclusion hold? (c) Can the recursion of Theorem 4.19 be used at $`r` as stated? What must be added?

*4.9.* Prove that no IMP configuration steps to itself: $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle` implies $`c'\neq c`.

*Further problem.* Add `abort`, a command with no rule, keeping skip as the only successful result. Starting from `(x := 1); abort`, exhibit a maximal finite path (Definition 4.11). Which lemma of this chapter fails? Which step of Theorem 4.21 fails? May one conclude that a run is infinite merely because it cannot reach skip?

::::proofExercise
Prove progress for $`c_1;c_2` (Lemma 4.12). What successor can you exhibit if $`c_1` is skip? What if $`c_1` can take a step?

:::disclosure
Hint

Apply the progress induction hypothesis to the left operand $`c_1` at the given state $`\sigma`.
:::

:::disclosure
Premises

Either $`c_1=\mathsf{skip}`, or $`\langle c_1,\sigma\rangle\to\langle d,\tau\rangle` for some $`d,\tau`.
:::

:::disclosure
Conclusion

In the first case (skip-discard) reaches $`\langle c_2,\sigma\rangle`. In the second (lift) reaches $`\langle d;c_2,\tau\rangle`. Each case gives a successor of the whole sequence.
:::

:::disclosure
Proof outline

Use structural induction on the command with the property $`P(c)` from Lemma 4.12. Fix the input state $`\sigma` for the sequence. Applying $`P(c_1)` at $`\sigma` gives exactly the two cases above, so the proof needs only the left induction hypothesis.
:::
::::

# Reading for the Seminar
%%%
tag := "ch04-s5"
number := false
%%%

*Definitions · 10 minutes.* Mark command, state and arrow on Example 4.6, and review Table 4.A.

*Joint proof · 30 minutes.* Prove the sequence cases of Lemmas 4.12 and 4.13, then work through Example 4.16 and Corollary 4.17 ([§4.4](chapter-04/index.html#ch04-s3)).

*Proof review · 20 minutes.* Work through Exercise 4.8 and the Further problem to contrast stuck configurations with diverging runs.

*Facilitator’s hint.* After one true loop step the residual command is a sequence. Consult the leftmost command before choosing the next rule.

# Solutions and Further Reading
%%%
tag := "ch04-s6"
number := false
%%%

*4.1.* One step to $`\langle\mathsf{skip},\sigma\rangle`; skip terminates by the zero path. Both have result $`\sigma`.

*4.2.* A positive path has a first edge, but no conclusion of Definition 4.3 starts at skip. Rule (zero) still gives $`\to^*`; the zero path is maximal since skip is irreducible.

*4.3.* $`f(3i)=\langle W,\sigma_i\rangle`, $`f(3i+1)=\langle a;W,\sigma_i\rangle`, $`f(3i+2)=\langle\mathsf{skip};W,\sigma_{i+1}\rangle`; edges by loop iteration, lift of assign, skip-discard.

*4.4.* Hint: the outer left child is not skip, so only one rule fits at the root; look at its premise. Answer: skip-discard gives $`\langle\mathsf{skip};c,\tau\rangle\to\langle c,\tau\rangle`; lift gives $`\langle(\mathsf{skip};c);d,\tau\rangle\to\langle c;d,\tau\rangle`. Two applications, one step.

*4.5.* Start with $`p_3\to^*p_3` by (zero) and prepend the edges from $`p_2`, $`p_1`, $`p_0`. Lemma 4.7 assigns lengths 0 (at $`p_3`), 1, 2, 3 (at $`p_0`).

*4.6.* No: skip-discard needs $`c=\mathsf{skip}`, lift needs a step of $`c`, and skip has none. Then argue as in cases 5–6 of Lemma 4.13.

*4.7.* (a) Lift over skip-discard: $`p\to\langle\Omega;x:=1,\sigma\rangle`; two applications, one step. (b) The left child $`\mathsf{skip};\Omega` is not skip, so only lift applies; inside, only skip-discard applies. (c) Invariant by length: every reachable configuration is $`\langle u;x:=1,\sigma\rangle` with $`u\in\{\Omega,\mathsf{skip};\Omega\}`, a step-closed set; $`u` is never skip, so `x := 1` never runs.

*4.8.* (a) Only $`r`: $`\{r\}` is step-closed (the successor is $`r` itself). $`t` is irreducible, so it lies in no step-closed set; $`s`’s only successor is $`t`, so neither does $`s`. (b) No: $`r\to r` and $`r\to s`. (c) “The unique successor” is undefined at $`r`; one must choose a successor _in_ $`S` at each stage.

*4.9.* Hint: induct on the step derivation. Skip-discard yields a proper subterm $`d` of $`\mathsf{skip};d`; (if) yields a proper subterm; assign and loop rules change the outermost constructor; for lift, $`c_1'\ne c_1` by the induction hypothesis.

*Further problem.* Starting from `(x := 1); abort`, the forced edges are $`\langle(x:=1);\mathsf{abort},\sigma\rangle\to\langle\mathsf{skip};\mathsf{abort},\sigma[x\mapsto1]\rangle\to\langle\mathsf{abort},\sigma[x\mapsto1]\rangle`, where no rule applies. Lemma 4.12 fails at $`\langle\mathsf{abort},\sigma[x\mapsto1]\rangle`, hence step 2 of Theorem 4.21 fails; reaching no skip is compatible with a finite stuck run.

*Further reading · General coinduction.* The predicate $`X` defined as the greatest (under inclusion) solution of $`X(r)\iff\exists q,\ r\to q\land X(q)` is the union $`U` of all step-closed sets: every member of $`U` has a successor in $`U`; if $`r` has a successor in $`U`, adjoining $`r` preserves closure, so $`r\in U`; every solution is step-closed and so contained in $`U`. This proof method is *coinduction*, and Lean’s [`infseq`](lean/Language.html#infseq) in `PLBook/IMP/Language.lean` is declared this way (`coinductive_fixpoint`). General greatest-fixed-point reasoning returns in later parts of the book.

*Further reading · Texts.* Reynolds, [_Theories of Programming Languages_](https://www.cs.cmu.edu/~jcr/tpl-toc.html), ch. 6 compares transition rules. Nipkow and Klein, [_Concrete Semantics_](https://concrete-semantics.org/concrete-semantics.pdf), §7.3 treats small-step semantics of IMP.

# Sources and Formalization
%%%
tag := "ch04-notes"
number := false
%%%

The six transition rules and progress follow Leroy’s IMP, ported to Lean in `PLBook/IMP/Language.lean` (as [`red`](lean/Language.html#red), [`star`](lean/Language.html#star), [`infseq_with_function`](lean/Language.html#infseq_with_function) and [`infseq`](lean/Language.html#infseq)). [Source and proof references](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3](https://concrete-semantics.org/concrete-semantics.pdf)

* *Lemma 4.7.* Formulated in this book. Lean: [`finiteIffLength`](lean/Paths.html#finiteIffLength) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 4.12.* Source: Leroy’s IMP; corresponds to CS Lemma 7.17. Lean: [`progress`](lean/Paths.html#progress) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 4.13.* Formulated in this book. Lean: [`stepDeterminacy`](lean/Paths.html#stepDeterminacy) · [IMP card references](imp-card/index.html#imp-sources).
* *Example 4.16.* Formulated in this book. Lean: [`skipLoopInfinite`](lean/Paths.html#skipLoopInfinite) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 4.17.* Formulated in this book. Lean: [`omegaNoTerminate`](lean/Paths.html#omegaNoTerminate) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 4.19.* Formulated in this book. Paper proof only ([§4.4](chapter-04/index.html#ch04-s3)).
* *Theorem 4.21.* Formulated in this book. Paper proof only ([§4.4](chapter-04/index.html#ch04-s3)).
