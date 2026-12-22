import PLBook.Disclosure
import PLBook.IMP.Denotation

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Finite Approximations of a Loop and Least Fixed Points" =>
%%%
tag := "ch08"
file := "chapter-08"
%%%

:::chapterGuide
*In this chapter.* Part 1 · denotational semantics, second of three chapters ([Chapters 7–9](chapter-07/index.html)). Operational semantics ([Chapters 2–6](chapter-02/index.html)) is behind us; axiomatic semantics ([Chapters 10–12](chapter-10/index.html)) is ahead.

*Limit of Chapter 7.* [Chapter 7, Definition 7.6](chapter-07/index.html#ch07-s2) gives a state transformer $`f_c` to every command except `while`, and the loop-unfolding equation of [Chapter 6](chapter-06/index.html#ch06-s6) has many solutions ([Example 7.20](chapter-07/index.html#ch07-s6)).

*Next.* [Chapter 9](chapter-09/index.html) compares the least fixed point $`f_W` built here with big-step execution, proving that the denotational and operational meanings agree.
:::

*Lean 4* · [Denotation.lean](lean/Denotation.html) (10 declarations)

# Motivation: the loop equation does not choose a meaning
%%%
tag := "ch08-s1"
%%%

[Chapter 7](chapter-07/index.html) gave each loop-free command a meaning $`f_c:\Sigma\to\Sigma_\bot` by structural recursion ([Definition 7.6](chapter-07/index.html#ch07-s2)). The sequencing clause used the strict extension $`g^\dagger` ([Definition 7.5](chapter-07/index.html#ch07-s2)), which sends $`\bot` to $`\bot`. One clause is missing: the loop $`W=\mathsf{while}\ b\ \mathsf{do}\ c`.

[Chapter 6](chapter-06/index.html#ch06-s2) proved ([Theorem 6.7](chapter-06/index.html#ch06-s2)) that $`W` and $`\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}` have the same executions. If the meaning of $`W` is to respect that fact, then by the clauses of Definition 7.6 it must satisfy the *loop equation*

$$`f_W(\sigma)=\begin{cases} f_W^\dagger\bigl(f_c(\sigma)\bigr) & \text{if } B(b,\sigma)=\mathsf{true},\\ \sigma & \text{if } B(b,\sigma)=\mathsf{false}.\end{cases}\qquad(\star)`

Two problems appear at once.

1. *It is not a definition.* The unknown $`f_W` occurs on both sides, so $`(\star)` is not a structural recursion: $`W` is not an immediate part of itself.
2. *It has too many solutions.* For $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}` the body is the identity, and $`(\star)` says $`f_W(\sigma)=f_W(\sigma)`. Every state transformer solves it ([Chapter 7, Example 7.20](chapter-07/index.html#ch07-s6)), including the identity, which claims that the loop returns at once. The least-height argument of [Chapter 2, §2.4](chapter-02/index.html#ch02-s4) shows that this loop has no terminating execution at all.

This chapter chooses one solution in a principled way. Start from the state transformer that knows no results, unfold the loop a finite number of times, and take the limit. Three tools from Chapter 7 do the work: outcomes $`\Sigma_\bot=\Sigma\cup\{\bot\}`, the information order $`\sqsubseteq` ([Definition 7.10](chapter-07/index.html#ch07-s4)), and least upper bounds of increasing sequences ([Lemma 7.17](chapter-07/index.html#ch07-s5), [Theorem 7.19](chapter-07/index.html#ch07-s5)).

# The unfolding operator and its approximations
%%%
tag := "ch08-s2"
%%%

*Intuition.* Take $`W=\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1`. By [A.4](imp-card/index.html#imp-a4) the guard $`x<2` abbreviates $`\neg(2\le x)`, so it is true exactly when $`\sigma(x)<2`. Since the body always returns a state, $`(\star)` becomes

$$`f_W(\sigma)=\begin{cases} \sigma & \text{if } \sigma(x)\ge2,\\ f_W\bigl(\sigma[x\mapsto \sigma(x)+1]\bigr) & \text{if } \sigma(x)<2.\end{cases}`

Replace $`f_W` on the right by a _proposed_ meaning $`h` for the remaining iterations. The right side becomes an operation that turns $`h` into a new state transformer.

*Definition 8.1 (Unfolding operator).* Fix $`W=\mathsf{while}\ b\ \mathsf{do}\ c` and the meaning $`f_c` of its body. For a state transformer $`h`, define the state transformer $`F(h)` by

$$`F(h)(\sigma)=\begin{cases} h^\dagger\bigl(f_c(\sigma)\bigr) & \text{if } B(b,\sigma)=\mathsf{true},\\ \sigma & \text{if } B(b,\sigma)=\mathsf{false}.\end{cases}`

$`F` is the *unfolding operator* of $`W`. It depends only on $`b` and $`f_c`; since $`c` is an immediate part of $`W`, $`f_c` is already available by structural recursion. In words, $`F(h)` is the meaning that [Definition 7.6](chapter-07/index.html#ch07-s2) gives to $`\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}` when $`h` is used as the meaning of $`W`.

*Lemma 8.2 (Three cases of $`F`).* For every state transformer $`h` and state $`\sigma`, exactly one of the following holds.

1. $`B(b,\sigma)=\mathsf{false}`, and $`F(h)(\sigma)=\sigma`.
2. $`B(b,\sigma)=\mathsf{true}` and $`f_c(\sigma)=\bot`, and $`F(h)(\sigma)=\bot`.
3. $`B(b,\sigma)=\mathsf{true}` and $`f_c(\sigma)=\sigma_1\in\Sigma`, and $`F(h)(\sigma)=h(\sigma_1)`.

*Proof.* Split on $`B(b,\sigma)` and, when it is true, on $`f_c(\sigma)`; then apply the two equations $`h^\dagger(\bot)=\bot` and $`h^\dagger(\sigma_1)=h(\sigma_1)` of [Definition 7.5](chapter-07/index.html#ch07-s2). $`\square`

:::disclosure
Lean 4 formalization · `unfoldLoop_case1`, `unfoldLoop_case2`, `unfoldLoop_case3`

```signature
theorem PLBook.IMP.unfoldLoop_case1
    (b : PLBook.IMP.bexp) (body h : PLBook.IMP.Meaning) (s : PLBook.IMP.store)
    (hg : PLBook.IMP.beval s b = false) :
    PLBook.IMP.unfoldLoop b body h s = some s
```

```signature
theorem PLBook.IMP.unfoldLoop_case2
    (b : PLBook.IMP.bexp) (body h : PLBook.IMP.Meaning) (s : PLBook.IMP.store)
    (hg : PLBook.IMP.beval s b = true) (hb : body s = none) :
    PLBook.IMP.unfoldLoop b body h s = none
```

```signature
theorem PLBook.IMP.unfoldLoop_case3
    (b : PLBook.IMP.bexp) (body h : PLBook.IMP.Meaning) (s m : PLBook.IMP.store)
    (hg : PLBook.IMP.beval s b = true) (hb : body s = some m) :
    PLBook.IMP.unfoldLoop b body h s = h m
```

Each branch unfolds `unfoldLoop` and `extend` under the given guard and body outcome equations using `simp`. [`unfoldLoop_case1`](lean/Denotation.html#unfoldLoop_case1) · [`unfoldLoop_case2`](lean/Denotation.html#unfoldLoop_case2) · [`unfoldLoop_case3`](lean/Denotation.html#unfoldLoop_case3)
:::

Only case 3 consults $`h`, and only at the single state $`\sigma_1`. This one fact drives every proof below.

*Definition 8.3 (Approximations and stage).* The *approximations* of $`W` are the state transformers $`w_n` defined by

$$`w_0(\sigma)=\bot\quad\text{for every }\sigma,\qquad w_{n+1}=F(w_n).`

The index $`n` is the *stage* of $`w_n`. Thus $`w_n=F^n(w_0)`: the loop unfolded $`n` times with nothing known beyond.

*Example 8.4 (Approximations of a counting loop).* For $`W=\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1`, take $`\sigma(x)=1` and $`\sigma_1=\sigma[x\mapsto2]`. Case 3 gives $`w_2(\sigma)=w_1(\sigma_1)`. The guard is false at $`\sigma_1`, so case 1 gives $`w_1(\sigma_1)=\sigma_1`. Hence $`w_2(\sigma)=\sigma[x\mapsto2]`. The same calculation at three inputs gives the following table.

$$`\begin{array}{c|cccc} \sigma(x) & w_0(\sigma) & w_1(\sigma) & w_2(\sigma) & w_3(\sigma)\\ \hline 2 & \bot & \sigma & \sigma & \sigma\\ 1 & \bot & \bot & \sigma[x\mapsto2] & \sigma[x\mapsto2]\\ 0 & \bot & \bot & \bot & \sigma[x\mapsto2] \end{array}`

In _this_ table, $`\bot` means that the stage is too small to reach the exit. In general $`w_n(\sigma)=\bot` says only that stage $`n` produces no final state: if the body diverges or the loop never exits, the entry is $`\bot` at every stage (Exercise 8.6).

# What a stage counts
%%%
tag := "ch08-s3"
%%%

In Example 8.4 a result first appears at stage 1 from $`\sigma(x)=2` (no body), at stage 2 from $`\sigma(x)=1` (one body) and at stage 3 from $`\sigma(x)=0` (two bodies). The general rule is the core link between approximations and execution, so we state and prove it here.

*Definition 8.5 (Run of $`k` completed bodies).* A list of states $`\sigma_0,\ldots,\sigma_k` is a _run of $`k` completed bodies from $`\sigma`_ if $`\sigma_0=\sigma`, if $`B(b,\sigma_i)=\mathsf{true}` and $`f_c(\sigma_i)=\sigma_{i+1}` for every $`i<k`, and if $`B(b,\sigma_k)=\mathsf{false}`.

*Lemma 8.6 (Stage count).* (a) If $`\sigma_0,\ldots,\sigma_k` is a run of $`k` completed bodies from $`\sigma`, then $`w_n(\sigma)=\bot` for $`n\le k` and $`w_n(\sigma)=\sigma_k` for $`n\ge k+1`. (b) If $`w_n(\sigma)=\sigma'` is a state, then there is a run from $`\sigma` ending in $`\sigma'` with fewer than $`n` completed bodies.

Why $`k+1` and not $`k`? A run of $`k` bodies tests the guard $`k+1` times, and the last, false test is itself one application of $`F` (case 1). The stage counts guard tests, not bodies. Table 8.A separates the three numbers that are easily confused when one body completes and we move from $`\sigma` to $`\sigma_1=f_c(\sigma)`.

*Table 8.A (Three numbers after one completed body).*

:::table +header
*
  * Quantity
  * Change after one completed body
*
  * stage index needed to see the result
  * decreases by 1: $`w_{n+1}(\sigma)=w_n(\sigma_1)`
*
  * bodies remaining until exit (terminating run)
  * decreases by 1
*
  * bodies completed so far
  * increases by 1
:::

*Proof strategy.* In (a), one body moves the start from $`\sigma` to $`\sigma_1`, so the induction property must quantify over the starting state and the run, just as the internal quantifier of [Chapter 3](chapter-03/index.html#ch03-s2) did. We induct on $`k`. In (b) the stage drops by one under case 3, so we induct on $`n`, again for all $`\sigma`.

*Proof of (a).* Let $`R(k)` be: for every $`\sigma` and every run $`\sigma_0,\ldots,\sigma_k` from $`\sigma`, $`w_n(\sigma)=\bot` for $`n\le k` and $`w_n(\sigma)=\sigma_k` for $`n\ge k+1`.

1. *Base $`R(0)`.* Here $`\sigma_0=\sigma` and $`B(b,\sigma)=\mathsf{false}`. Stage 0 gives $`\bot`. For $`n\ge1`, $`w_n(\sigma)=F(w_{n-1})(\sigma)=\sigma` by case 1 of Lemma 8.2.
2. *Step.* Assume $`R(k)` and take a run $`\sigma_0,\ldots,\sigma_{k+1}` from $`\sigma`. Then $`B(b,\sigma)=\mathsf{true}`, $`f_c(\sigma)=\sigma_1`, and $`\sigma_1,\ldots,\sigma_{k+1}` is a run of $`k` completed bodies from $`\sigma_1`.
3. Stage 0 gives $`w_0(\sigma)=\bot`. Case 3 gives $`w_{n+1}(\sigma)=w_n(\sigma_1)` for every $`n`.
4. By $`R(k)` at $`\sigma_1`, $`w_n(\sigma_1)` is $`\bot` for $`n\le k` and $`\sigma_{k+1}` for $`n\ge k+1`. Shifting the index by one, $`w_m(\sigma)` is $`\bot` for $`m\le k+1` and $`\sigma_{k+1}` for $`m\ge k+2`. This is $`R(k+1)`. $`\square`

*Proof of (b).* Let $`S(n)` be: for all $`\sigma,\sigma'`, if $`w_n(\sigma)=\sigma'` then some run from $`\sigma` ends in $`\sigma'` with fewer than $`n` completed bodies.

1. *Base $`S(0)`.* $`w_0(\sigma)=\bot` is never a state.
2. *Step.* Assume $`S(n)` and $`w_{n+1}(\sigma)=F(w_n)(\sigma)=\sigma'`. Split by Lemma 8.2.
3. Case 1: $`\sigma'=\sigma` and the one-element list $`\sigma` is a run of $`0<n+1` bodies.
4. Case 2: the outcome is $`\bot`, contradicting $`w_{n+1}(\sigma)=\sigma'`.
5. Case 3: $`w_n(\sigma_1)=\sigma'`. By $`S(n)` some run from $`\sigma_1` ends in $`\sigma'` with $`k<n` bodies. Placing $`\sigma` in front gives a run from $`\sigma` with $`k+1<n+1` bodies, since $`B(b,\sigma)=\mathsf{true}` and $`f_c(\sigma)=\sigma_1`. $`\square`

:::disclosure
Lean 4 formalization · `stageCount_run`, `stageCount_inv`

```signature
theorem PLBook.IMP.stageCount_run
    {b : PLBook.IMP.bexp} {body : PLBook.IMP.Meaning} {k : Nat}
    {s t : PLBook.IMP.store} (run : PLBook.IMP.CompletedRun b body k s t) :
    (∀ n, n ≤ k → PLBook.IMP.approx b body n s = none) ∧
    (∀ n, k + 1 ≤ n → PLBook.IMP.approx b body n s = some t)
```

```signature
theorem PLBook.IMP.stageCount_inv
    {b : PLBook.IMP.bexp} {body : PLBook.IMP.Meaning} {n : Nat}
    {s t : PLBook.IMP.store} (h : PLBook.IMP.approx b body n s = some t) :
    ∃ k, k < n ∧ PLBook.IMP.CompletedRun b body k s t
```

`stageCount_run` inducts on the inductive `CompletedRun` relation (Definition 8.5), rewriting `approx` via `unfoldLoop_case1` and `unfoldLoop_case3`; `stageCount_inv` inducts on `n` generalizing `s` and `t`, prepending one `.step` in case 3. [`stageCount_run`](lean/Denotation.html#stageCount_run) · [`stageCount_inv`](lean/Denotation.html#stageCount_inv)
:::

Part (b) says that no stage invents a result the loop does not reach.

# Increasing approximations and the meaning of a loop
%%%
tag := "ch08-s4"
%%%

Read each row of Example 8.4 from left to right: each entry is $`\bot` or equals the entry to its right. In the information order this is $`w_0\sqsubseteq w_1\sqsubseteq w_2\sqsubseteq w_3` at these states. A later stage never revises a result; it can only add results. The next two lemmas prove this for every loop.

*Lemma 8.7 (Monotonicity of the unfolding operator).* If $`h\sqsubseteq h'` then $`F(h)\sqsubseteq F(h')`.

*Proof.* Fix $`\sigma` and use Lemma 8.2. In case 1 both sides are $`\sigma`. In case 2 both are $`\bot`. In case 3 the sides are $`h(\sigma_1)` and $`h'(\sigma_1)`, and $`h(\sigma_1)\sqsubseteq h'(\sigma_1)` is the hypothesis at $`\sigma_1`. $`\square`

:::disclosure
Lean 4 formalization · unfoldMono

```signature
theorem PLBook.IMP.unfoldMono
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning)
    {f g : PLBook.IMP.Meaning} (le : PLBook.IMP.MeaningLe f g) :
    PLBook.IMP.MeaningLe (PLBook.IMP.unfoldLoop b body f) (PLBook.IMP.unfoldLoop b body g)
```

Fixes a store `s`, splits on `beval s b` and `body s`, closes the false and `none` cases by `FlatLe`, and applies `le m` in case 3. [View full proof in Denotation.lean](lean/Denotation.html#unfoldMono)
:::

*Lemma 8.8 (Increasing approximations).* For every natural number $`n`, $`w_n\sqsubseteq w_{n+1}`.

*Proof.* Induction on $`n` with $`P(n)\coloneqq(w_n\sqsubseteq w_{n+1})`.

1. $`P(0)`: $`w_0(\sigma)=\bot\sqsubseteq w_1(\sigma)` for every $`\sigma`.
2. Assume $`P(n)` as the induction hypothesis. Lemma 8.7 gives $`F(w_n)\sqsubseteq F(w_{n+1})`, which by Definition 8.3 is $`w_{n+1}\sqsubseteq w_{n+2}`, that is, $`P(n+1)`. $`\square`

:::disclosure
Lean 4 formalization · approxIncreasing

```signature
theorem PLBook.IMP.approxIncreasing
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning) (n : Nat) :
    PLBook.IMP.MeaningLe (PLBook.IMP.approx b body n) (PLBook.IMP.approx b body (n + 1))
```

Induction on `n`: the base case `0` holds because `approx b body 0` is `none` everywhere, and the step applies `unfoldMono` to the induction hypothesis. [View full proof in Denotation.lean](lean/Denotation.html#approxIncreasing)
:::

*Definition 8.9 (Meaning of a loop).* At each state the outcomes $`w_0(\sigma)\sqsubseteq w_1(\sigma)\sqsubseteq\cdots` increase by Lemma 8.8. Define

$$`f_W(\sigma)=\bigsqcup_{n\ge0}w_n(\sigma).`

By [Chapter 7, Lemma 7.17](chapter-07/index.html#ch07-s5), $`f_W(\sigma)=\sigma'` if some $`w_n(\sigma)` is the state $`\sigma'`, and $`f_W(\sigma)=\bot` if every $`w_n(\sigma)` is $`\bot`. By [Chapter 7, Theorem 7.19](chapter-07/index.html#ch07-s5), $`f_W` is the least upper bound of the $`w_n` in the order on state transformers. Adding the clause $`f_{\mathsf{while}\ b\ \mathsf{do}\ c}=f_W` to [Definition 7.6](chapter-07/index.html#ch07-s2) gives a meaning to every command by structural recursion.

*Example 8.10 (No single stage suffices).* For the counting loop, $`f_W(\sigma)=\sigma[x\mapsto\max(\sigma(x),2)]`. From $`\sigma(x)=j\le2` the result first appears at stage $`3-j` (Lemma 8.6 with $`k=2-j`). So for each $`n\ge1` the state with $`\sigma(x)=2-n` has $`w_n(\sigma)=\bot` while $`f_W(\sigma)` is a state. No single approximation equals $`f_W`; the limit is genuinely needed.

# The least fixed point
%%%
tag := "ch08-s5"
%%%

*Definition 8.11 (Fixed point, least fixed point).* A *fixed point* of $`F` is a state transformer $`g` with $`F(g)=g`. A *least fixed point* is a fixed point $`g_0` with $`g_0\sqsubseteq g` for every fixed point $`g`. There is at most one, since two least fixed points lie below each other and $`\sqsubseteq` is antisymmetric ([Chapter 7, Lemma 7.11](chapter-07/index.html#ch07-s4)).

By Definition 8.1, $`g` is a fixed point of $`F` exactly when $`g` solves the loop equation $`(\star)`.

*Example 8.12 (Many fixed points).* Let $`W=\mathsf{while}\ 0<x\ \mathsf{do}\ \mathsf{skip}`. The guard abbreviates $`\neg(x\le0)` and the body returns its input, so case 3 has $`\sigma_1=\sigma`:

$$`F(h)(\sigma)=\begin{cases} \sigma & \text{if } \sigma(x)\le0,\\ h(\sigma) & \text{if } \sigma(x)>0.\end{cases}`

$`F(g)=g` says only $`g(\sigma)=\sigma` when $`\sigma(x)\le0`. The identity is a fixed point, and so is $`\ell` of [Chapter 7, Example 7.3](chapter-07/index.html#ch07-s1), with $`\ell(\sigma)=\sigma` if $`\sigma(x)\le0` and $`\ell(\sigma)=\bot` otherwise. The identity wrongly claims termination from $`\sigma(x)=1`. The approximations pick $`\ell`: $`w_1=F(w_0)=\ell` and $`F(\ell)=\ell`, so $`w_n=\ell` for $`n\ge1` and $`f_W=\ell`. Moreover $`\ell\sqsubseteq g` for every fixed point $`g`: both return $`\sigma` when $`\sigma(x)\le0`, and $`\ell(\sigma)=\bot` otherwise. So $`\ell` is the least fixed point. Note that $`\sqsubseteq` compares two outcomes at the same state; it never compares states by the size of $`x`.

*Theorem 8.13 (Least fixed point).* Let $`W=\mathsf{while}\ b\ \mathsf{do}\ c` have unfolding operator $`F` and approximations $`w_n`, and let $`f_W=\bigsqcup_n w_n` (Definition 8.9). Then (a) $`F(f_W)=f_W`, and (b) $`f_W\sqsubseteq g` for every state transformer $`g` with $`F(g)=g`.

Part (a) says that $`f_W` solves the loop equation; part (b) says it is the least solution, the one that claims no result it cannot justify.

*Proof strategy.* For (a) we must prove an equality of functions, so we fix a state $`\sigma` and compare two outcomes. Lemma 8.2 splits on $`\sigma`; cases 1 and 2 are constant in $`h`, and in case 3 the heart of the proof is the _shift_ $`w_{n+1}(\sigma)=w_n(\sigma_1)`: the sequence at $`\sigma` is the sequence at $`\sigma_1` delayed by one stage. For (b) the only information about $`g` is $`F(g)=g`, which interacts with $`w_{n+1}=F(w_n)`; so we show every stage lies below $`g` by induction on $`n`, and then use that a least upper bound lies below every upper bound.

*Proof of (a).* Fix $`\sigma` and split by Lemma 8.2 at $`\sigma`.

*Case 1:* $`B(b,\sigma)=\mathsf{false}`.

1. $`F(f_W)(\sigma)=\sigma`, and $`w_{n+1}(\sigma)=F(w_n)(\sigma)=\sigma` for every $`n`.
2. The outcomes at $`\sigma` are $`\bot,\sigma,\sigma,\ldots`, so $`f_W(\sigma)=\sigma` by [Lemma 7.17](chapter-07/index.html#ch07-s5).

*Case 2:* $`B(b,\sigma)=\mathsf{true}` and $`f_c(\sigma)=\bot`.

1. $`F(f_W)(\sigma)=\bot` and $`w_{n+1}(\sigma)=\bot` for every $`n`.
2. Every outcome at $`\sigma` is $`\bot`, so $`f_W(\sigma)=\bot`.

*Case 3:* $`B(b,\sigma)=\mathsf{true}` and $`f_c(\sigma)=\sigma_1\in\Sigma`. The shift gives

$$`\begin{array}{c|ccccc} n & 0 & 1 & 2 & 3 & \cdots\\ \hline w_n(\sigma) & \bot & w_0(\sigma_1) & w_1(\sigma_1) & w_2(\sigma_1) & \cdots \end{array}`

1. $`F(f_W)(\sigma)=f_W(\sigma_1)`, so we must show $`f_W(\sigma)=f_W(\sigma_1)`.
2. The outcomes $`w_n(\sigma_1)` increase (Lemma 8.8), so by [Lemma 7.17](chapter-07/index.html#ch07-s5) either all are $`\bot`, or $`w_k(\sigma_1)=\sigma'` for some $`k` and some state $`\sigma'`.
3. If all are $`\bot`, then $`f_W(\sigma_1)=\bot`, and every outcome at $`\sigma` is $`\bot` by the shift, so $`f_W(\sigma)=\bot`.
4. If $`w_k(\sigma_1)=\sigma'`, then $`f_W(\sigma_1)=\sigma'`, and $`w_{k+1}(\sigma)=\sigma'` by the shift. The outcomes at $`\sigma` increase and include $`\sigma'`, so $`f_W(\sigma)=\sigma'` by [Lemma 7.17](chapter-07/index.html#ch07-s5).

In every case $`F(f_W)(\sigma)=f_W(\sigma)`; as $`\sigma` was arbitrary, $`F(f_W)=f_W`. $`\square`

*Proof of (b).* Let $`F(g)=g` and let $`Q(n)\coloneqq(w_n\sqsubseteq g)`.

1. $`Q(0)`: $`w_0(\sigma)=\bot\sqsubseteq g(\sigma)` for every $`\sigma`.
2. Assume $`Q(n)` as the induction hypothesis. Lemma 8.7 gives $`F(w_n)\sqsubseteq F(g)`, that is, $`w_{n+1}\sqsubseteq g`. So $`Q(n+1)`.
3. Fix $`\sigma`. By $`Q(n)` for all $`n`, $`g(\sigma)` is an upper bound of the $`w_n(\sigma)`, so the least upper bound satisfies $`f_W(\sigma)\sqsubseteq g(\sigma)`. Hence $`f_W\sqsubseteq g`. $`\square`

:::disclosure
Lean 4 formalization · loopLeastFixed, whileDenotationLeastFixed

```signature
theorem PLBook.IMP.loopLeastFixed
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning) :
    PLBook.IMP.unfoldLoop b body (PLBook.IMP.loopMeaning b body) =
      PLBook.IMP.loopMeaning b body ∧
    ∀ g, PLBook.IMP.unfoldLoop b body g = g →
      PLBook.IMP.MeaningLe (PLBook.IMP.loopMeaning b body) g
```

```signature
theorem PLBook.IMP.whileDenotationLeastFixed
    (b : PLBook.IMP.bexp) (c : PLBook.IMP.com) :
    PLBook.IMP.unfoldLoop b (PLBook.IMP.denote c) (PLBook.IMP.denote (.WHILE b c)) =
      PLBook.IMP.denote (.WHILE b c) ∧
    ∀ g, PLBook.IMP.unfoldLoop b (PLBook.IMP.denote c) g = g →
      PLBook.IMP.MeaningLe (PLBook.IMP.denote (.WHILE b c)) g
```

In `loopLeastFixed`, part (a) compares outcomes using `chainSup_some` and shifts the stage witness `n` to `n + 1` via `intermediateStore` in the `true` branch; part (b) uses `chainSup_isLub` and induction on `n` with `unfoldMono`. `whileDenotationLeastFixed` specializes `loopLeastFixed` to `denote c`. [loopLeastFixed](lean/Denotation.html#loopLeastFixed) · [whileDenotationLeastFixed](lean/Denotation.html#whileDenotationLeastFixed)
:::

On a first reading, stop here and test Theorem 8.13 on Example 8.12. At $`x=1`, why does the identity solve the equation while the least solution returns $`\bot`? Once you can answer from the stages $`w_n`, go straight to [Chapter 9](chapter-09/index.html) to compare them with executions.

On a second reading, ask which parts of the proof work for other operators. Monotonicity keeps the stages in order. To conclude that applying the operator commutes with taking their least upper bound, we use continuity.

# Monotonicity, continuity and Kleene iteration
%%%
tag := "ch08-s6"
%%%

Part (b) used only Lemma 8.7. Part (a) used more: in case 3, $`F(h)(\sigma)` depends on $`h` only through the single outcome $`h(\sigma_1)`. The general name for this extra property is continuity.

*Definition 8.14 (Monotone and continuous operator).* An operator $`\Phi` on state transformers is _monotone_ if $`h\sqsubseteq h'` implies $`\Phi(h)\sqsubseteq\Phi(h')`. A monotone $`\Phi` is a *continuous operator* if $`\Phi(\bigsqcup_n h_n)=\bigsqcup_n\Phi(h_n)` for every increasing sequence $`h_0\sqsubseteq h_1\sqsubseteq\cdots`, where both least upper bounds are taken state by state ([Theorem 7.19](chapter-07/index.html#ch07-s5)). Monotonicity makes $`\Phi(h_n)` increasing, so the right side exists.

Informally: combine the approximations and then apply $`\Phi`, or apply $`\Phi` at each stage and then combine; continuity says the two orders agree.

*Theorem 8.15 (The unfolding operator is continuous).* For every increasing sequence $`h_n` of state transformers, $`F(\bigsqcup_n h_n)=\bigsqcup_n F(h_n)`.

For a fixed input, the guard and the body already settle the first two cases. In the remaining case we need only one row of the sequence, the row for the state after the body.

:::disclosure
Second reading · Continuity in the three cases

*Proof.* Fix $`\sigma` and use Lemma 8.2.

1. Case 1: both sides are $`\sigma` (the right side is the least upper bound of the constant sequence $`\sigma`).
2. Case 2: both sides are $`\bot`.
3. Case 3: $`F(\bigsqcup_n h_n)(\sigma)=(\bigsqcup_n h_n)(\sigma_1)=\bigsqcup_n h_n(\sigma_1)=\bigsqcup_n F(h_n)(\sigma)`, using that least upper bounds of state transformers are taken state by state ([Theorem 7.19](chapter-07/index.html#ch07-s5)). $`\square`
:::

:::disclosure
Lean 4 formalization · unfoldContinuous

```signature
theorem PLBook.IMP.unfoldContinuous
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning) (h : Nat → PLBook.IMP.Meaning)
    (inc : ∀ n, PLBook.IMP.MeaningLe (h n) (h (n + 1))) :
    PLBook.IMP.unfoldLoop b body (PLBook.IMP.chainSup h) =
      PLBook.IMP.chainSup (fun n ↦ PLBook.IMP.unfoldLoop b body (h n))
```

Builds monotonicity of `fun n ↦ unfoldLoop b body (h n)` via `unfoldMono`, then compares outcomes at every store `s` using `chainSup_some` across the three cases of `beval s b` and `body s`. [View full proof in Denotation.lean](lean/Denotation.html#unfoldContinuous)
:::

This gives a second proof of Theorem 8.13(a): $`F(f_W)=\bigsqcup_n F(w_n)=\bigsqcup_n w_{n+1}`. At each state, $`w_0(\sigma)=\bot` lies below every outcome, so the sequences $`(w_{n+1}(\sigma))_n` and $`(w_n(\sigma))_n` have the same upper bounds and hence the same least upper bound (Exercise 8.8). Since this holds at every state, the two pointwise least upper bounds are the same state transformer: $`\bigsqcup_n w_{n+1}=f_W`.

*Example 8.16 (A monotone operator that is not continuous).* Call $`h` _total_ if $`h(\sigma)\ne\bot` for every $`\sigma`. Let $`\Phi(h)=\mathrm{id}` if $`h` is total and $`\Phi(h)` be the constantly-$`\bot` state transformer otherwise. $`\Phi` is monotone: if $`h\sqsubseteq h'` and $`h` is total, then $`h'=h`, because a state lies below only itself; if $`h` is not total, $`\Phi(h)` is bottom everywhere. Now let $`h_n(\sigma)=\sigma` if $`|\sigma(x)|\le n` and $`\bot` otherwise. Each $`h_n` is not total, but $`\bigsqcup_n h_n=\mathrm{id}` is. So $`\Phi(\bigsqcup_n h_n)=\mathrm{id}` while $`\bigsqcup_n\Phi(h_n)` is bottom everywhere. $`\Phi` notices a property of the limit that no finite stage has.

To see the gap, try to find a single stage that works for every input. At stage $`n`, choose $`\sigma(x)=n+1`. That missing input makes $`\Phi(h_n)=\bot` at every stage, where $`\bot` here denotes the everywhere-undefined function. Fix the input first, though, and it eventually appears. Hence $`\Phi(\bigsqcup_n h_n)=\mathrm{id}`.

*Table 8.B (Monotone versus continuous).*

:::table +header
*
  * Aspect
  * Monotone
  * Continuous
*
  * Condition
  * $`h\sqsubseteq h'\Rightarrow\Phi(h)\sqsubseteq\Phi(h')`
  * monotone and preserves least upper bounds of increasing sequences
*
  * Intuition
  * more input information never removes output information
  * each piece of output information depends on finitely many stages of input
*
  * What it gives for $`\bot,\Phi(\bot),\Phi^2(\bot),\ldots`
  * the sequence increases; its limit lies below every fixed point (Theorem 8.13(b), Lemma 8.8)
  * in addition the limit is a fixed point (Theorem 8.13(a))
*
  * For $`F`
  * Lemma 8.7
  * Theorem 8.15
*
  * Failing example
  * —
  * $`\Phi` of Example 8.16
:::

*Table 8.C (Two views of the loop meaning).*

:::table +header
*
  * Aspect
  * Kleene iteration (from below)
  * All solutions of $`(\star)`
*
  * Object
  * the chain $`w_n=F^n(w_0)` and its limit
  * the set of fixed points of $`F`
*
  * Starting point
  * the state transformer that knows nothing
  * any guessed $`g`
*
  * Reading
  * each stage allows one more guard test
  * each solution is a consistent claim about the loop
*
  * Result
  * $`f_W=\bigsqcup_n w_n`
  * many candidates (Example 8.12)
*
  * Link
  * Theorem 8.13: $`f_W` is the least of the candidates
  * every fixed point lies above $`f_W`
*
  * Finite stage?
  * not in general (Example 8.10, Exercise 8.5)
  * —
:::

The general form of Theorem 8.13 is Kleene’s fixed-point theorem: on a domain (a partial order with a least element in which every increasing sequence has a least upper bound), every continuous function $`f` has the least fixed point $`\bigsqcup_n f^n(\bot)`. [Chapter 33](chapter-33/index.html) develops domains in general; here we proved the instance directly.

# Scope, counterexamples and the bridge to Chapter 9
%%%
tag := "ch08-s7"
%%%

* *The limit is infinite.* For $`\mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-2` every input has a finite first stage, yet $`w_n\ne w_{n+1}` for every $`n` (Exercise 8.5). Iterations that stop at a finite stage, such as the bounded iteration of the static analyses in [Appendix A.4–A.7](appendix-a4/index.html), rely on orders without infinite strictly increasing chains; $`\Sigma\to\Sigma_\bot` is not such an order.
* *$`\bot` merges two ways to diverge.* A diverging body (case 2) and a loop that never exits (case 3 forever) both give $`\bot` (Exercise 8.6). The denotation records _that_ no final state exists, not _why_.
* *Stages belong to one loop.* For nested loops each loop has its own sequence of approximations; neither index counts machine steps (Exercise 8.7).
* *Bridge to Chapter 9.* Lemma 8.6 already relates stages to runs of the body meaning. [Chapter 9](chapter-09/index.html) uses Theorem 8.13 and induction on derivations to prove $`f_c(\sigma)=\sigma'` exactly when $`\sigma\vdash c\Downarrow\sigma'`. [Chapter 33](chapter-33/index.html) returns to least fixed points with Scott induction, and [Chapter 34](chapter-34/index.html) interprets PCF’s `fix` the same way.

# Exercises
%%%
tag := "ch08-s8"
number := false
%%%

*8.1.* For a loop whose guard is false at every state and whose body gives $`\bot` at every state, compute $`w_0`, $`w_1`, $`w_2` and $`f_W`.

*8.2.* For $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`, exhibit two different fixed points of $`F` and identify the least one. Compare it with $`f_W`.

*8.3.* Show that if $`f_W(\sigma)` is a state $`\sigma'`, then $`w_n(\sigma)=\sigma'` for some $`n`. Which property of the information order does the argument use?

*8.4.* Suppose only $`F(g)\sqsubseteq g`. Show $`f_W\sqsubseteq g`. Which step of the proof of Theorem 8.13(b) changes?

*8.5.* Let $`W=\mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-2`. Using Lemma 8.6, find for each input the first stage at which $`w_n(\sigma)` is a state, and compute that state. Does the increasing sequence of approximations stop changing at one finite stage on all inputs?

*8.6.* Let the body be $`\mathsf{while}\ y\ne0\ \mathsf{do}\ \mathsf{skip}` and the outer guard $`0<x`. Compute $`w_n(\sigma)` at $`\sigma(x)=0`; at $`\sigma(x)=1,\sigma(y)=1`; and at $`\sigma(x)=1,\sigma(y)=0`. Which case of Lemma 8.2 applies at each?

*8.7.* Consider $`\mathsf{while}\ 0<x\ \mathsf{do}\ \bigl((\mathsf{while}\ 0<y\ \mathsf{do}\ y:=y-1);\ x:=0\bigr)` from $`\sigma(x)=1`, $`\sigma(y)=100`. At which stage of the outer loop does the result first appear? At which stage of the inner loop?

*8.8.* Let $`h_0\sqsubseteq h_1\sqsubseteq\cdots` be an increasing sequence of state transformers. Prove $`\bigsqcup_n h_{n+1}=\bigsqcup_n h_n` by working at one state.

::::proofExercise
Prove the fixed-point equation for $`f_W` in Theorem 8.13(a). In each of the three cases of Lemma 8.2, compare the outcomes at successive stages.

:::disclosure
Proof outline

(a) At each state, compare the sequence $`w_n(\sigma)` with the sequence $`w_n(\sigma_1)` using the shift $`w_{n+1}(\sigma)=w_n(\sigma_1)` and [Chapter 7, Lemma 7.17](chapter-07/index.html#ch07-s5). (b) Prove $`Q(n)\coloneqq(w_n\sqsubseteq g)` by induction on $`n` with Lemma 8.7, then take the least upper bound at each state.
:::
::::

# Reading for the Seminar
%%%
tag := "ch08-s9"
number := false
%%%

*Definitions · 10 minutes.* Write the three cases of the unfolding operator (Lemma 8.2). Fill the table of stages 0 to 3 at $`\sigma(x)=0,1,2` for $`\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1` (Example 8.4).

*Joint proof · 30 minutes.* Prove Theorem 8.13(a). Give one case to each of three people. In case 3, write the outcomes at $`\sigma` and at $`\sigma_1` in two rows and shift the second row one stage to the right.

*Proof review · 20 minutes.* Prove Theorem 8.13(b) by induction on $`n`, writing $`Q(n)` and its induction hypothesis. Use Example 8.12 ($`\mathsf{while}\ 0<x\ \mathsf{do}\ \mathsf{skip}`) to show why part (a) alone does not determine the meaning of a loop. Compare Theorem 8.15 with Example 8.16 to see why continuity is strictly stronger than monotonicity.

*Facilitator’s hint.* Fix one state before comparing two state transformers. Keep the stage $`n` of an approximation separate from the number of completed bodies of a run (Table 8.A): after one body, the stage needed and the remaining bodies decrease by one, while the number of completed bodies increases by one.

# Solutions and Further Reading
%%%
tag := "ch08-s10"
number := false
%%%

*8.1.* Case 1 applies everywhere, so $`F(h)(\sigma)=\sigma` for every $`h`. Stage 0 is constantly $`\bot`; stages 1 and 2 and $`f_W` all equal $`\mathrm{id}`. The body is never consulted.

*8.2.* Here $`F(h)(\sigma)=h^\dagger(\sigma)=h(\sigma)`, so every state transformer is a fixed point, for example constantly-$`\bot` and $`\mathrm{id}`. Constantly-$`\bot` lies below every state transformer, so it is the least fixed point; every $`w_n` is constantly $`\bot`, so $`f_W` equals it, as Theorem 8.13 requires.

*8.3.* By Lemma 8.8 and [Lemma 7.17](chapter-07/index.html#ch07-s5), either all $`w_n(\sigma)` are $`\bot` (then $`f_W(\sigma)=\bot`) or some $`w_n(\sigma)` is a state equal to $`f_W(\sigma)`. The argument uses that a state lies below only itself, so an increasing sequence that reaches a state stays there.

*8.4.* Only step 2 changes: $`w_{n+1}=F(w_n)\sqsubseteq F(g)\sqsubseteq g`, by Lemma 8.7 and transitivity. Step 3 is unchanged.

*8.5.* If $`\sigma(x)\le0`: first stage 1, result $`\sigma`. If $`\sigma(x)=2j` with $`j\ge1`: $`j` completed bodies, first stage $`j+1`, result $`\sigma[x\mapsto0]`. If $`\sigma(x)=2j+1` with $`j\ge0`: $`j+1` bodies, first stage $`j+2`, result $`\sigma[x\mapsto-1]`. The sequence never stops changing at one finite stage: for $`n\ge1`, $`\sigma(x)=2n` gives $`w_n(\sigma)=\bot\ne w_{n+1}(\sigma)`, and $`w_0\ne w_1` at $`\sigma(x)\le0`.

*8.6.* At $`\sigma(x)=0`: case 1, $`w_n(\sigma)=\sigma` for $`n\ge1`. At $`\sigma(x)=1,\sigma(y)=1`: the body gives $`\bot`, so case 2 applies and $`w_n(\sigma)=\bot` for all $`n` without consulting $`h`. At $`\sigma(x)=1,\sigma(y)=0`: case 3 applies with $`\sigma_1=\sigma`, so $`w_{n+1}(\sigma)=w_n(\sigma)` and induction gives $`\bot` for all $`n`.

*8.7.* The outer loop completes one body, so its result first appears at outer stage 2. The inner loop completes 100 bodies, first returning at inner stage 101.

*8.8.* At each $`\sigma`, $`h_0(\sigma)\sqsubseteq h_1(\sigma)`, so every upper bound of $`(h_{n+1}(\sigma))_n` is an upper bound of $`(h_n(\sigma))_n` and conversely; equal sets of upper bounds have equal least elements. Conclude pointwise by [Theorem 7.19](chapter-07/index.html#ch07-s5).

*Further reading · Sources.* Reynolds, _Theories of Programming Languages_, §§2.3–2.4, defines domains and continuous functions and proves the least fixed-point theorem in general. Nipkow and Klein, _Concrete Semantics_, §11.1, define loop meanings as relations: Example 11.2 treats $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`, Example 11.14 computes the approximations of a countdown loop, Lemma 11.13 proves continuity, and Theorem 10.29 defines the least fixed point as an intersection for monotone functions on sets. Leroy’s compiler-verification course, `Fixpoints.lean`, computes a least fixed point by finite iteration from a least element in orders without infinite strictly increasing chains. [Reynolds, contents](https://www.cs.cmu.edu/~jcr/tpl-toc.html) · [Concrete Semantics, §11.1](https://concrete-semantics.org/concrete-semantics.pdf#page=190) · [Leroy’s course, fixed points](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Fixpoints.lean)

*Further reading · Special lecture S2.* The organizer’s special lecture [S2 (order, approximation and fixed points)](static/slides/s2/index.html) proves the least fixed-point theorem for continuous functions in general and obtains the loop meaning of this chapter as an instance.

# Sources and Formalization
%%%
tag := "ch08-notes"
number := false
%%%

Reynolds, _Theories of Programming Languages_, §2.4, proves the least fixed-point theorem for continuous functions and uses it to define the meaning of a loop as a state transformer. Here we prove the instance for the unfolding operator of a loop directly and also verify continuity. Definitions 8.1, 8.3, 8.5 and 8.9 correspond to [`unfoldLoop`](lean/Denotation.html#unfoldLoop), [`approx`](lean/Denotation.html#approx), [`CompletedRun`](lean/Denotation.html#CompletedRun) and [`loopMeaning`](lean/Denotation.html#loopMeaning) (with `denote (.WHILE b c) = loopMeaning b (denote c)`) in `PLBook/IMP/Denotation.lean`. [Reynolds, contents](https://www.cs.cmu.edu/~jcr/tpl-toc.html) · [Concrete Semantics, §11.1.2, p. 185](https://concrete-semantics.org/concrete-semantics.pdf#page=195)

* *Lemma 8.2.* Formulated in this book. Lean: [`unfoldLoop_case1`](lean/Denotation.html#unfoldLoop_case1), [`unfoldLoop_case2`](lean/Denotation.html#unfoldLoop_case2), [`unfoldLoop_case3`](lean/Denotation.html#unfoldLoop_case3) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 8.6.* Formulated in this book. Lean: [`stageCount_run`](lean/Denotation.html#stageCount_run), [`stageCount_inv`](lean/Denotation.html#stageCount_inv) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 8.7.* Formulated in this book; corresponds to CS Lemma 11.3. Lean: [`unfoldMono`](lean/Denotation.html#unfoldMono) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 8.8.* Formulated in this book. Lean: [`approxIncreasing`](lean/Denotation.html#approxIncreasing) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 8.13.* Source: Reynolds §2.4, specialized to loop unfolding; corresponds to CS Theorem 11.12. Lean: [`loopLeastFixed`](lean/Denotation.html#loopLeastFixed), [`whileDenotationLeastFixed`](lean/Denotation.html#whileDenotationLeastFixed) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 8.15.* Formulated in this book; corresponds to CS Lemma 11.13. Lean: [`unfoldContinuous`](lean/Denotation.html#unfoldContinuous) · [IMP card references](imp-card/index.html#imp-sources).
