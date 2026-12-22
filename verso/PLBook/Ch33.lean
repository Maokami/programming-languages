import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Function Domains and Scott Induction" =>
%%%
tag := "ch33"
file := "chapter-33"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF), right after the initial algebras and unique folds of [Chapter 32](chapter-32/index.html). This chapter returns to the flat information orders and least fixed points of [Chapters 7–8](chapter-07/index.html) and lifts them from IMP state transformers to arbitrary domains.

*Goal.* Define domains, continuous functions and function domains $`[D\to E]`, prove the least fixed-point theorem for every continuous function, and prove Scott (fixed-point) induction for admissible properties.

*Next.* [Chapter 34](chapter-34/index.html) uses function domains and least fixed points to give a denotational meaning to the recursive programs of PCF, and [Chapters 35–36](chapter-35/index.html) use Scott induction to prove computational adequacy.
:::

*Lean 4* · Paper proof only (6 numbered results: Lemma 33.4, Theorem 33.5, Theorem 33.6, Lemma 33.8, Theorem 33.10, Lemma 33.11; see [Sources and Formalization](chapter-33/index.html#ch33-notes)).

# Motivation: a recursive definition seen in stages
%%%
tag := "ch33-s0"
%%%

Coming straight from loop approximations? Recall the [order on state transformers (§7.4)](chapter-07/index.html#ch07-s4) and [the loop approximation sequence (§8.2)](chapter-08/index.html#ch08-s2). An extra unfolding can supply an answer for another starting state. Here it can supply an answer for another argument. Chapter 32 gives a comparison with induction on syntax and can be read separately.

Consider the recursive definition

$$`z(0)=0,\qquad z(k+1)=z(k)\qquad(k\in\mathbb N).`

Read as a program, $`z` counts its argument down to zero and returns zero. A machine that may unfold the definition at most $`n` times answers at the inputs $`0,\ldots,n-1` and has no answer yet at the others. Each such partial answer is a function on all inputs, with $`\bot` where the answer is missing.

[Chapter 8](chapter-08/index.html) met exactly this situation for one kind of object: the meaning of an IMP `while` loop was the least upper bound of approximations $`w_0, w_1, w_2,\ldots`, each a state transformer. [Chapter 32](chapter-32/index.html) met a different kind of recursion: a fold over a finite, inductively generated structure, whose meaning is pinned down uniquely by structural induction. The countdown $`z` is neither. Its arguments are natural numbers, which are inductive, but the _function_ $`z` is obtained as a limit of partial functions, and in [Chapter 34](chapter-34/index.html) the arguments themselves will be functions. This chapter asks three questions.

1. How are partial answers of higher type — functions — compared by definedness?
2. Is the least upper bound of an increasing sequence of such functions again a function of the same kind?
3. Which properties of the approximations survive at the least upper bound?

The answers are: _pointwise order_, _function domains_ (Theorem 33.6), and _admissible properties_ proved by _Scott induction_ (Theorem 33.10). For a compiler engineer the third answer is the important one: it is the precise rule for when an invariant checked at every iteration bound may be claimed for the recursive function itself.

# Domains and continuous functions
%%%
tag := "ch33-s1"
%%%

## Intuition: the countdown table
%%%
tag := "ch33-s1-intuition"
%%%

Before any general definition we compute the stages of $`z` by hand.

Think of a grid with one row per function stage $`n` and one column per input $`i`. A whole row is one function approximation. Down a column, the input stays fixed while the answer becomes more defined. The printed table below transposes this grid: stages run across the top and its input $`k` runs down the left.

*Example 33.1 (Countdown approximations).* Let $`\mathbb N_\bot=\mathbb N\cup\{\bot\}`. For each stage $`n` define $`z_n:\mathbb N_\bot\to\mathbb N_\bot` by $`z_n(\bot)=\bot` and, for $`k\in\mathbb N`,

$$`z_n(k)=\begin{cases}0 & \text{if } k<n,\\ \bot & \text{if } k\ge n.\end{cases}`

We say that a function $`g` _answers_ at $`k` when $`g(k)\ne\bot`. The function $`z_n` answers exactly at the inputs that $`n` unfoldings reach.

$$`\begin{array}{c|cccc|c} k & z_0(k) & z_1(k) & z_2(k) & z_3(k) & z(k)\\ \hline 0 & \bot & 0 & 0 & 0 & 0\\ 1 & \bot & \bot & 0 & 0 & 0\\ 2 & \bot & \bot & \bot & 0 & 0 \end{array}`

Each row starts at $`\bot` and, from stage $`k+1` on, is $`0`. Read along a row, information only grows. Read down a column, $`z_n` answers on more inputs than $`z_{n-1}`. The limit $`z` answers everywhere, yet $`z\ne z_n` for every $`n`, because $`z_n(n)=\bot` while $`z(n)=0`. The stage at which an answer appears _depends on the input_; this single fact drives every subtle step in this chapter.

## Definitions
%%%
tag := "ch33-s1-defs"
%%%

Chapter 7 ordered outcomes by definedness, and we keep its direction throughout Part 3 ([Chapter 7, Definition 7.10](chapter-07/index.html#ch07-s4)). Read $`d\sqsubseteq d'` as “$`d` is less defined than or equal to $`d'`”. The less defined element is on the left, $`\bot` is the least element, and a least upper bound lies above every element of its sequence. On $`\mathbb N_\bot` put $`d\sqsubseteq d'` when $`d=\bot` or $`d=d'`. Then $`\bot\sqsubseteq3` and $`\bot\sqsubseteq5`, while $`3` and $`5` are incomparable. The order does not compare numbers by size.

*Definition 33.2 (Domain).* A *domain* is a set $`D` with a relation $`\sqsubseteq` such that

1. $`\sqsubseteq` is reflexive, antisymmetric and transitive, as listed for outcomes in [Chapter 7, §7.4](chapter-07/index.html#ch07-s4);
2. $`D` has a least element $`\bot_D`, that is, $`\bot_D\sqsubseteq d` for every $`d\in D`;
3. every increasing sequence $`d_0\sqsubseteq d_1\sqsubseteq\cdots` in $`D` has a least upper bound $`\bigsqcup_n d_n` in the sense of [Chapter 7, Definition 7.15](chapter-07/index.html#ch07-s5).

We write $`\bot` for $`\bot_D` when the domain is clear. Following the Cambridge notes, an increasing sequence is called a *chain*. (The word _domain_ is new here: the domain $`\mathrm{dom}(\Gamma)` of a typing context and the domain type of a function type in [Chapter 19](chapter-19/index.html#ch19) are not domains in this sense.) Domains in this sense are often called _pointed ω-cpos_, or simply _cpos_.

For any set $`X`, the *flat domain* $`X_\bot=X\cup\{\bot\}` has $`d\sqsubseteq d'` when $`d=\bot` or $`d=d'`. The outcomes $`\Sigma_\bot` of Chapter 7 are the case $`X=\Sigma`, and $`\mathbb N_\bot` is the case $`X=\mathbb N`. The proof of [Chapter 7, Lemma 7.17](chapter-07/index.html#ch07-s5) uses only that an element other than $`\bot` lies below itself alone, so it applies to every flat domain: an increasing sequence in $`X_\bot` is $`\bot` at every index, with least upper bound $`\bot`, or it reaches some $`x\in X` at an index $`k` and stays there, with least upper bound $`x`. Hence $`X_\bot` is a domain. The state transformers form a domain by [Chapter 7, Theorem 7.19](chapter-07/index.html#ch07-s5); their least element returns $`\bot` at every state.

A program cannot test whether its argument is $`\bot`, because a computation that has not finished cannot be observed to have failed. Consider $`\delta:\mathbb N_\bot\to\mathbb N_\bot` with $`\delta(\bot)=0` and $`\delta(k)=\bot` for every $`k\in\mathbb N`. Then $`\bot\sqsubseteq3`, but $`\delta(\bot)=0\not\sqsubseteq\bot=\delta(3)`: more information about the input gives less information about the output. The next definition excludes such functions.

*Definition 33.3 (Monotone, strict and continuous functions).* Let $`D` and $`E` be domains and $`f:D\to E`.

1. $`f` is *monotone* if $`d\sqsubseteq d'` implies $`f(d)\sqsubseteq f(d')`, for all $`d,d'\in D`.
2. $`f` is *strict* if $`f(\bot_D)=\bot_E`.
3. $`f` is *continuous* if it is monotone and, for every increasing sequence $`d_0\sqsubseteq d_1\sqsubseteq\cdots` in $`D`, $`f(\bigsqcup_n d_n)=\bigsqcup_n f(d_n)`.

Monotonicity makes $`f(d_n)` increasing, so the right side exists. [Chapter 8, §8.6](chapter-08/index.html#ch08-s6) stated the same condition for operators on state transformers, and _strict_ is the word of [Chapter 7, Definition 7.5](chapter-07/index.html#ch07-s2). Every constant function is continuous, because both sides equal the constant. A continuous function need not be strict.

*Lemma 33.4 (Functions out of a flat domain).* Let $`X_\bot` be a flat domain and $`E` a domain. Every monotone function $`f:X_\bot\to E` is continuous.

*Proof strategy.* A chain in a flat domain is eventually constant, so its least upper bound is one of its elements; monotonicity then makes the image of that element the least upper bound of the image chain.

*Proof.*

1. Let $`d_0\sqsubseteq d_1\sqsubseteq\cdots` be increasing in $`X_\bot`. By Lemma 7.17 for $`X_\bot`, there is an index $`k` with $`d_i\sqsubseteq d_k` for every $`i` and $`\bigsqcup_i d_i=d_k` (if every $`d_i=\bot`, take $`k=0`).
2. By monotonicity $`f(d_i)\sqsubseteq f(d_k)` for every $`i`, so $`f(d_k)` is an upper bound of the $`f(d_i)`.
3. Every upper bound of the $`f(d_i)` lies above $`f(d_k)`, which is one of them. So $`\bigsqcup_i f(d_i)=f(d_k)=f(\bigsqcup_i d_i)`. $`\square`

## The least fixed-point theorem
%%%
tag := "ch33-s1-lfp"
%%%

[Chapter 8](chapter-08/index.html#ch08-s4) built the meaning of a loop by starting from the everywhere-$`\bot` state transformer and applying the unfolding operator repeatedly; [Theorem 8.13](chapter-08/index.html#ch08-s5) proved the least upper bound to be the least fixed point. The argument works for every continuous function on every domain. For $`f:D\to D` put $`f^0(\bot)=\bot` and $`f^{n+1}(\bot)=f(f^n(\bot))`. A *fixed point* of $`f` is a $`d` with $`f(d)=d`; a *least fixed point* is a fixed point below every fixed point.

*Theorem 33.5 (Least fixed point; Kleene).* Let $`D` be a domain and $`f:D\to D` continuous.

* (a) $`f^0(\bot)\sqsubseteq f^1(\bot)\sqsubseteq f^2(\bot)\sqsubseteq\cdots`.
* (b) $`\mathrm{lfp}(f)\coloneqq\bigsqcup_n f^n(\bot)` satisfies $`f(\mathrm{lfp}(f))=\mathrm{lfp}(f)`.
* (c) For every $`d\in D` with $`f(d)\sqsubseteq d`, $`\mathrm{lfp}(f)\sqsubseteq d`. In particular $`\mathrm{lfp}(f)` is the least fixed point of $`f`.

*Proof strategy.* Parts (a) and (c) are ordinary inductions on the stage $`n`, each with its own explicit predicate. Part (b) is where continuity is used: $`f` commutes with the least upper bound, and shifting a chain by one index does not change its least upper bound.

*Proof.*

1. (a) Let $`R(n)\coloneqq f^n(\bot)\sqsubseteq f^{n+1}(\bot)`. $`R(0)` holds because $`\bot` is least. Assume the induction hypothesis $`R(n)`. Monotonicity gives $`f(f^n(\bot))\sqsubseteq f(f^{n+1}(\bot))`, which is $`R(n+1)`.
2. (b) By continuity and (a), $`f(\mathrm{lfp}(f))=\bigsqcup_n f(f^n(\bot))=\bigsqcup_n f^{n+1}(\bot)`.
3. The sequences $`(f^n(\bot))_n` and $`(f^{n+1}(\bot))_n` have the same upper bounds, since the only extra element $`f^0(\bot)=\bot` lies below everything. So they have the same least upper bound, $`\mathrm{lfp}(f)`.
4. (c) Fix $`d` with $`f(d)\sqsubseteq d`, and let $`S(n)\coloneqq f^n(\bot)\sqsubseteq d`. $`S(0)` holds because $`\bot` is least. Assume $`S(n)`. Monotonicity and the hypothesis give $`f^{n+1}(\bot)=f(f^n(\bot))\sqsubseteq f(d)\sqsubseteq d`, which is $`S(n+1)`.
5. So $`d` is an upper bound of the chain, and $`\mathrm{lfp}(f)\sqsubseteq d`. A fixed point $`d` satisfies $`f(d)\sqsubseteq d` by reflexivity, so $`\mathrm{lfp}(f)` lies below every fixed point. $`\square`

The unfolding operator of a loop is continuous on the domain of state transformers ([Chapter 8, Theorem 8.15](chapter-08/index.html#ch08-s6)); with $`f` that operator, $`f^n(\bot)` is the approximation $`w_n` and $`\mathrm{lfp}(f)` is $`f_W`. Theorem 8.13 is this instance (Checked in Lean in Chapter 8). Exercise 33.4 re-derives it for one loop.

# Function domains
%%%
tag := "ch33-s2"
%%%

Return to Example 33.1. Comparing functions input by input, $`z_0\sqsubseteq z_1\sqsubseteq\cdots`. At input $`k` the row is $`\bot` up to stage $`k` and $`0` afterwards, so by Lemma 7.17 its least upper bound is $`0`; at $`\bot` every entry is $`\bot`. Each $`z_n` sends $`\bot` to $`\bot` and is therefore monotone, hence continuous by Lemma 33.4. The question is whether the pointwise limit $`z` stays inside the continuous functions — in general, not only for flat arguments.

*Theorem 33.6 (Function domain).* Let $`D` and $`E` be domains, and let $`[D\to E]` be the set of continuous functions from $`D` to $`E`, ordered pointwise: $`g\sqsubseteq g'` when $`g(d)\sqsubseteq g'(d)` for every $`d\in D`. Then $`[D\to E]` is a domain, its least element is the constant function with value $`\bot_E`, and every increasing sequence $`g_0\sqsubseteq g_1\sqsubseteq\cdots` in $`[D\to E]` has its least upper bound computed at each input:

$$`\Bigl(\bigsqcup_n g_n\Bigr)(d)=\bigsqcup_n g_n(d)\qquad\text{for every }d\in D.`

*Proof strategy.* Order axioms and the pointwise least upper bound $`h` are inherited input by input from $`E`, exactly as for state transformers in Theorem 7.19. The real work is to show $`h` is _continuous_, which needs a swap of two least upper bounds: one over stages $`n` and one over a chain $`d_i` in $`D`. Continuity of each $`g_n` is what makes the swap legal.

*Proof.*

1. Reflexivity, antisymmetry and transitivity hold at each input because they hold in $`E`, and equality at every input is equality of functions. The constant function with value $`\bot_E` is continuous and lies below every $`g`.
2. Let $`g_0\sqsubseteq g_1\sqsubseteq\cdots` be increasing. At each $`d` the $`g_n(d)` increase, so $`h(d)\coloneqq\bigsqcup_n g_n(d)` exists in $`E`. As in Theorem 7.19, $`h` is an upper bound of the $`g_n`, and $`h\sqsubseteq g'` for every upper bound $`g'`. It remains to show $`h\in[D\to E]`.
3. $`h` is monotone. Let $`d\sqsubseteq d'`. For every $`n`, $`g_n(d)\sqsubseteq g_n(d')\sqsubseteq h(d')`, so $`h(d')` bounds the $`g_n(d)`, and $`h(d)\sqsubseteq h(d')`.
4. Let $`d_0\sqsubseteq d_1\sqsubseteq\cdots` be increasing in $`D` with least upper bound $`d`. By step 3 the $`h(d_i)` increase; put $`r=\bigsqcup_i h(d_i)`. We must show $`h(d)=r`.
5. Each $`d_i\sqsubseteq d`, so step 3 gives $`h(d_i)\sqsubseteq h(d)`. Hence $`r\sqsubseteq h(d)`.
6. Fix $`n`. For every $`i`, $`g_n(d_i)\sqsubseteq h(d_i)\sqsubseteq r`. Continuity of $`g_n` gives $`g_n(d)=\bigsqcup_i g_n(d_i)\sqsubseteq r`. This is the only use of continuity of the $`g_n` (Example 33.12 shows why it is needed).
7. Step 6 holds for every $`n`, so $`r` bounds the $`g_n(d)` and $`h(d)\sqsubseteq r`. With step 5 and antisymmetry, $`h(d)=r`. $`\square`

Now the recursive definition of $`z` becomes a function on the domain $`[\mathbb N_\bot\to\mathbb N_\bot]`. As in [Chapter 8, §8.2](chapter-08/index.html#ch08-s2), replace $`z` on the right by a candidate $`g` and read the right side as an operation on $`g`. The first clause says that the program needs its argument.

*Definition 33.7 (Countdown operator).* For $`g\in[\mathbb N_\bot\to\mathbb N_\bot]` define $`F(g):\mathbb N_\bot\to\mathbb N_\bot` by

$$`F(g)(\bot)=\bot,\qquad F(g)(0)=0,\qquad F(g)(k+1)=g(k)\quad(k\in\mathbb N).`

*Lemma 33.8 (Countdown operator).*

* (a) For every $`g\in[\mathbb N_\bot\to\mathbb N_\bot]`, $`F(g)\in[\mathbb N_\bot\to\mathbb N_\bot]`.
* (b) $`F:[\mathbb N_\bot\to\mathbb N_\bot]\to[\mathbb N_\bot\to\mathbb N_\bot]` is continuous.
* (c) $`F^n(\bot)=z_n` for every $`n`. Hence $`\mathrm{lfp}(F)=z`, and by Theorem 33.5 $`z` is the least fixed point of $`F`.

*Proof strategy.* (a) uses Lemma 33.4; (b) checks continuity input by input using the pointwise formula of Theorem 33.6; (c) is induction on $`n`.

*Proof.*

1. (a) Let $`d\sqsubseteq d'`. Then $`d=\bot` or $`d=d'`. If $`d=\bot`, $`F(g)(d)=\bot\sqsubseteq F(g)(d')`; if $`d=d'` there is nothing to show. So $`F(g)` is monotone, hence continuous by Lemma 33.4.
2. (b) Monotone: let $`g\sqsubseteq g'`. At $`\bot` and $`0` the functions $`F(g)` and $`F(g')` agree, and $`F(g)(k+1)=g(k)\sqsubseteq g'(k)=F(g')(k+1)`.
3. Continuous: let $`g_0\sqsubseteq g_1\sqsubseteq\cdots` have least upper bound $`h`. By Theorem 33.6 it suffices to show $`F(h)(d)=\bigsqcup_n F(g_n)(d)` for each $`d`. At $`\bot` both sides are $`\bot`, at $`0` both are $`0`, and at $`k+1`, Theorem 33.6 gives $`F(h)(k+1)=h(k)=\bigsqcup_n g_n(k)=\bigsqcup_n F(g_n)(k+1)`.
4. (c) Let $`T(n)\coloneqq F^n(\bot)=z_n`. Both sides of $`T(0)` return $`\bot` everywhere. Assume $`T(n)`; then $`F^{n+1}(\bot)=F(z_n)`. At $`\bot` it gives $`\bot`; at $`0` it gives $`0=z_{n+1}(0)`; at $`k+1` it gives $`z_n(k)`, which is $`0` exactly when $`k<n`, i.e. when $`k+1<n+1`. So $`F(z_n)=z_{n+1}`, which is $`T(n+1)`.
5. The least upper bound of the $`z_n` is $`z`, computed above. $`\square`

## Flat IMP domains versus function domains
%%%
tag := "ch33-s2-table"
%%%

The comparison below is the reason this chapter exists in Part 3: nothing in Chapters 7–8 needed a domain whose elements are themselves continuous functions on a non-flat domain.

*Table 33.1 (Flat IMP domains versus higher-order function domains).*

:::table +header
*
  * Axis
  * Flat IMP domains (Chapters 7–8)
  * Higher-order function domains (Chapter 33)
*
  * Typical element
  * An outcome in $`\Sigma_\bot`, or a state transformer $`\Sigma\to\Sigma_\bot`
  * A continuous function in $`[D\to E]`, where $`D` may itself be a function domain
*
  * Shape of the order
  * Flat on outcomes; pointwise over a _set_ of states
  * Pointwise over a _domain_ of arguments, which may have long chains
*
  * Least upper bound of a chain
  * Reached at a finite index at each state (Lemma 7.17)
  * Computed pointwise (Theorem 33.6); at a non-flat argument it need not be reached
*
  * Continuity of elements
  * Not required: every function on the set $`\Sigma` qualifies
  * Required; the limit is continuous only because each $`g_n` is (Theorem 33.6, step 6)
*
  * Fixed-point operator
  * Loop unfolding $`F_W` (Chapter 8, Definition 8.1)
  * Any continuous $`f:D\to D`, e.g. the countdown $`F` (Definition 33.7) or PCF’s `fix` (Chapter 34)
*
  * Formalization status
  * Checked in Lean (Chapters 7–8)
  * Paper proof only
:::

# Scott induction
%%%
tag := "ch33-s3"
%%%

Every entry of the table in Example 33.1 is $`0` or $`\bot`; in the order of $`\mathbb N_\bot` this says $`z_n(d)\sqsubseteq0` at every input $`d`. Here we could compute $`z` and read off $`z(d)\sqsubseteq0`. For most recursive definitions the approximations have no closed formula. We want to prove a property of the least fixed point by three checks that never compute the approximations: at $`\bot`, through one application of the operator, and through least upper bounds.

Try the claim “some natural-number input still has no answer.” At every finite stage $`n`, input $`n` witnesses the claim. At the limit every natural-number input has an answer. $`\forall n\,\exists x` allows the unanswered input to move, whereas $`\exists x\,\forall n` would require one input to stay unanswered forever. A property that survives passage to the limit needs a separate check.

*Definition 33.9 (Chain-closed and admissible properties).* Let $`D` be a domain and $`P` a property of elements of $`D`.

1. $`P` is *chain-closed* if for every increasing sequence $`d_0\sqsubseteq d_1\sqsubseteq\cdots` in $`D`, $`(\forall n,\ P(d_n))\Rightarrow P(\bigsqcup_n d_n)`.
2. $`P` is *admissible* if it is chain-closed and $`P(\bot)` holds.
3. A function $`f:D\to D` _preserves_ $`P` if $`P(d)\Rightarrow P(f(d))` for every $`d\in D`.

A subset $`\mathcal A\subseteq D` is admissible if the property $`d\in\mathcal A` is admissible.

*Theorem 33.10 (Scott induction, also called fixed-point induction).* Let $`D` be a domain, $`f:D\to D` continuous, and $`P` an admissible property of elements of $`D`. If $`f` preserves $`P`, then $`P(\mathrm{lfp}(f))`.

*Proof strategy.* There are two inductions stacked on top of each other. Ordinary induction on the stage $`n` reaches every finite approximation $`f^n(\bot)`, but never the limit, which may differ from all of them (Example 33.1). Chain-closure is the extra rule that carries $`P` across the limit. Note what is _not_ inducted on: neither the syntax of a program nor the structure of $`D` — only the natural-number stage.

*Proof.* We must show $`P(\mathrm{lfp}(f))` with $`\mathrm{lfp}(f)=\bigsqcup_n f^n(\bot)` (Theorem 33.5). Define the induction property

$$`Q(n)\quad\coloneqq\quad P\bigl(f^n(\bot)\bigr).`

1. Base. $`f^0(\bot)=\bot`, and $`P(\bot)` holds because $`P` is admissible. So $`Q(0)`.
2. Step. Assume the induction hypothesis $`Q(n):\ P(f^n(\bot))`. Preservation at $`d=f^n(\bot)` gives $`P(f(f^n(\bot)))`, which is $`Q(n+1)` because $`f^{n+1}(\bot)=f(f^n(\bot))`.
3. By steps 1–2 and induction on $`n`, $`\forall n,\ P(f^n(\bot))`.
4. By Theorem 33.5(a), $`f^0(\bot)\sqsubseteq f^1(\bot)\sqsubseteq\cdots` is increasing (this uses monotonicity of $`f`).
5. Apply chain-closure (Definition 33.9, clause 1) to the chain of step 4 with the premise of step 3. This gives $`P(\bigsqcup_n f^n(\bot))`, i.e. $`P(\mathrm{lfp}(f))`.
6. By Theorem 33.5(b)–(c), $`\mathrm{lfp}(f)` is the least fixed point of $`f`; continuity of $`f` is used only here. $`\square`

*Lemma 33.11 (The countdown answers zero).* Let $`z=\mathrm{lfp}(F)` for the countdown operator $`F`. Then $`z(d)\sqsubseteq0` for every $`d\in\mathbb N_\bot`; that is, at each input $`z` returns $`0` or $`\bot`.

*Proof strategy.* Apply Theorem 33.10 in the domain $`[\mathbb N_\bot\to\mathbb N_\bot]` (Theorem 33.6) to the continuous $`F` (Lemma 33.8(b)). The formula for $`z_n` is never used. The delicate check is chain-closure, where the input must be fixed _before_ stages are compared.

*Proof.* Let

$$`P(g)\quad\coloneqq\quad\forall d\in\mathbb N_\bot,\ g(d)\sqsubseteq0.`

1. $`P(\bot)`. The least element of $`[\mathbb N_\bot\to\mathbb N_\bot]` is the constant $`\bot` function (Theorem 33.6), and $`\bot\sqsubseteq0`.
2. Chain-closure. Let $`g_0\sqsubseteq g_1\sqsubseteq\cdots` with $`P(g_n)` for every $`n`, and $`h=\bigsqcup_n g_n`. Fix $`d\in\mathbb N_\bot`. By $`P(g_n)`, $`g_n(d)\sqsubseteq0` for all $`n`, so $`0` bounds the chain $`(g_n(d))_n`. By Theorem 33.6, $`h(d)=\bigsqcup_n g_n(d)\sqsubseteq0`. As $`d` was arbitrary, $`P(h)`.
3. Preservation. Assume $`P(g)`. If $`d=\bot`, $`F(g)(\bot)=\bot\sqsubseteq0`. If $`d=0`, $`F(g)(0)=0\sqsubseteq0`. If $`d=k+1`, $`F(g)(k+1)=g(k)\sqsubseteq0` by $`P(g)` at $`k`.
4. By steps 1–2, $`P` is admissible. Theorem 33.10 with step 3 gives $`P(\mathrm{lfp}(F))=P(z)`. $`\square`

Lemma 33.8(c) confirms the result, since $`z(\bot)=\bot` and $`z(k)=0`. This particular $`P` has the form $`g\sqsubseteq c_0` with $`c_0` the constant-$`0` function, so Theorem 33.5(c) would also give it from $`F(c_0)\sqsubseteq c_0`. Exercise 33.4 proves a property with no such form, where Scott induction is genuinely needed.

## Structural/initial-algebra induction versus Scott induction
%%%
tag := "ch33-s3-table"
%%%

*Table 33.2 (Structural/initial-algebra induction versus Scott induction).*

:::table +header
*
  * Axis
  * Structural / initial-algebra induction (Chapter 32)
  * Admissible Scott fixed-point induction (Chapter 33)
*
  * What the object is
  * A finite tree, the least set closed under constructors
  * The least fixed point $`\bigsqcup_n f^n(\bot)` of a continuous map, possibly infinite in content
*
  * Cases to check
  * One case per constructor, with an induction hypothesis for each immediate subterm
  * $`P(\bot)`; preservation $`P(d)\Rightarrow P(f(d))`; chain-closure
*
  * Is every element reached in finitely many steps?
  * Yes: every tree is built by finitely many constructor applications
  * No: the limit may differ from every $`f^n(\bot)` (Example 33.1)
*
  * Extra side condition
  * None; every property may be proved this way
  * $`P` must be admissible; existentials and negations can fail (Example 33.12)
*
  * Uniqueness statement
  * The fold is the _unique_ algebra homomorphism (Chapter 32)
  * $`\mathrm{lfp}` is the _least_ fixed point; other fixed points may exist
*
  * Formalization in this book
  * Checked in Lean (Chapter 32)
  * Paper proof only
:::

Compare also [the coinduction argument for infinite paths in Chapter 4](chapter-04/index.html#ch04-s3): there a set of configurations closed under taking successors witnesses membership in a _greatest_ fixed point. Scott induction is its dual for _least_ fixed points, with chain-closure as the price of reaching the limit from below.

# Scope, counterexamples and bridge
%%%
tag := "ch33-s4"
%%%

*Example 33.12 (What fails without the hypotheses).*

1. _Chain-closure cannot be dropped._ Let $`U(g)\coloneqq\exists k\in\mathbb N,\ g(k)=\bot`. $`U(\bot)` holds, and $`F` preserves $`U`: if $`g(k)=\bot`, then $`F(g)(k+1)=g(k)=\bot`. Yet $`z(k)=0` for every $`k`, so $`U(z)` fails. By Theorem 33.10, $`U` is not chain-closed. The witness for $`U(z_n)` is $`k=n`, which moves as $`n` grows: $`\forall n\,\exists k,\ z_n(k)=\bot` is true, while $`\exists k\,\forall n,\ z_n(k)=\bot` is false. Chain-closure is the hypothesis that forces us to check this exchange of quantifiers.
2. _Negation breaks chain-closure._ “Not $`z\sqsubseteq g`” holds at every $`z_n` and fails at $`z`.
3. _Monotone is not continuous._ Let $`\mathbb N_\omega` be $`\mathbb N` in its usual order with a top $`\omega` added; it is a domain. Let $`u:\mathbb N_\omega\to\mathbb B_\bot` with $`u(k)=\bot` and $`u(\omega)=\mathrm{tt}`. Then $`u` is monotone, but $`u(\bigsqcup_k k)=\mathrm{tt}\ne\bot=\bigsqcup_k u(k)`. Without continuity of the $`g_n`, step 6 of Theorem 33.6 fails, and without continuity of $`f`, Theorem 33.5(b) fails: add $`\omega+1` above $`\omega` and let $`f(k)=k+1`, $`f(\omega)=f(\omega+1)=\omega+1`; then $`\bigsqcup_n f^n(0)=\omega` but $`f(\omega)=\omega+1`.
4. _Leaving the function domain._ Change the first clause to $`F'(g)(\bot)=0`. Then $`F'(\bot)(\bot)=0` but $`F'(\bot)(1)=\bot`, so $`F'(\bot)` is not monotone. Lemma 33.8(a) is exactly the check that rules this out.

*Useful rules for admissibility.* Since checking chain-closure by hand is the error-prone step, we record rules that are used in Chapters 35–36 (Cambridge notes §4.2). For continuous $`g,g':D\to E`, the properties $`g(d)\sqsubseteq g'(d)` and $`g(d)=g'(d)` are chain-closed in $`d`. Conjunctions (even infinite ones) of chain-closed properties are chain-closed. A property “$`Q_d(g(d))` for every $`d`” of $`g\in[D\to E]`, with each $`Q_d` chain-closed, is chain-closed because least upper bounds are pointwise — step 2 of Lemma 33.11 is this rule. Every property of a flat domain is chain-closed, because chains there reach their least upper bound.

*What the theorems do not say.* Theorem 33.10 proves properties of the _least_ fixed point only. For the identity $`I:\mathbb N_\bot\to\mathbb N_\bot` with $`I(d)=d`, the admissible property $`P(d)\coloneqq(d=\bot)` is preserved by $`I` and holds at $`\mathrm{lfp}(I)=\bot`, yet fails at every other fixed point $`0,1,2,\ldots` of $`I`. The theorem also says nothing about how many unfoldings an answer takes, and it concerns meanings rather than executions: whether $`\mathrm{lfp}` agrees with what a machine actually computes is a separate theorem.

*Bridge to Chapter 34.* [Chapter 34](chapter-34/index.html) defines PCF, whose terms include higher-order recursive functions $`\mathsf{fix}\ (\lambda f.\,t)`. Their denotations live in function domains over function domains, and $`\mathsf{fix}` is interpreted by $`\mathrm{lfp}` of Theorem 33.5. Chapter 34 proves soundness (execution implies equal meaning); the converse direction, computational adequacy in [Chapters 35–36](chapter-35/index.html), defines a formal approximation relation by recursion on types and proves it closed under least upper bounds — that closure step is exactly an admissibility argument, and Scott induction then carries the relation to $`\mathsf{fix}`.

# Exercises
%%%
tag := "ch33-s5"
number := false
%%%

*33.1.* Find the least $`n` with $`z_n(4)=0`. Show that the same $`n` does not work at input $`5`.

*33.2.* Let $`\mathrm{Fin}(g)` say that $`\{k\in\mathbb N\mid g(k)\ne\bot\}` is finite. Check that $`\mathrm{Fin}(\bot)` holds, that $`F` preserves $`\mathrm{Fin}`, and that $`\mathrm{Fin}(z)` fails. Which hypothesis of Theorem 33.10 fails? Exhibit a chain that shows it.

*33.3.* Give a continuous function $`\mathbb N_\bot\to\mathbb N_\bot` that is not strict. Which part of Definition 33.3 permits it?

*33.4.* Let $`W=\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1` from Chapter 8, with unfolding operator $`F_W` (Definition 8.1). (a) Show $`F_W` continuous on state transformers and $`\mathrm{lfp}(F_W)=f_W`. (b) Prove by Theorem 33.10, without the formula for $`f_W`, that for every state $`\sigma`, if $`f_W(\sigma)` is a state $`\sigma'` then $`\sigma'(x)\ge2`. Which step uses Lemma 7.17?

*Further problem (fixed-point transfer).* Let $`f:D\to D`, $`g:E\to E` be continuous and $`h:D\to E` continuous and strict with $`h(f(d))=g(h(d))` for all $`d`. Prove $`h(\mathrm{lfp}(f))=\mathrm{lfp}(g)`. Show the conclusion can fail when $`h` is not strict.

::::proofExercise
Prove Scott induction (Theorem 33.10), then apply it to the countdown in Lemma 33.11. Check the least element, closure under chains at a fixed input, and preservation in each clause of Definition 33.7.

:::disclosure
Proof outline

Prove $`Q(n)\coloneqq P(f^n(\bot))` by induction on $`n`: base from $`P(\bot)`, step from preservation. The $`f^n(\bot)` form a chain (Theorem 33.5(a)), so chain-closure gives $`P` at its least upper bound, which Theorem 33.5 identifies as the least fixed point.
:::
::::

:::disclosure
Hint for 33.4(b)

Take $`P(h)\coloneqq\forall\sigma\,\forall\sigma',\ h(\sigma)=\sigma'\Rightarrow\sigma'(x)\ge2`. For chain-closure, a defined value of the limit at $`\sigma` is already a value of some stage, because outcomes form a flat domain.
:::

# Reading for the Seminar
%%%
tag := "ch33-s6"
number := false
%%%

*Definitions · 10 minutes.* State the order direction aloud: the left side is less defined. Write the three clauses of $`F`. Fill the table of Example 33.1 for $`k=0,1,2` and stages 0–3, and read one row from left to right. Point to the row of Table 33.1 that says where continuity is required.

*Joint proof · 30 minutes.* On the board: Theorem 33.10 in its six steps, writing $`Q(n)` and its induction hypothesis; then Lemma 33.11, with one person on $`P(\bot)`, one on chain-closure at a fixed input, one on preservation. Theorem 33.6 (steps 4–7) is assigned as self-study reading; the presenter only states where continuity of $`g_n` enters.

*Proof review · 20 minutes.* Check the hypotheses of Theorem 33.10 for $`U` (Example 33.12, item 1), locate the failing one, and write both quantifier orders. Repeat with Exercise 33.2. Close by filling Table 33.2 from memory.

*Facilitator’s hint.* For a claim about all inputs, fix one input first; the stage at which an answer appears may depend on it. Before applying chain-closure, name the chain it is applied to.

# Solutions and Further Reading
%%%
tag := "ch33-s7"
number := false
%%%

*33.1.* $`z_n(4)=0` exactly when $`4<n`, so the least stage is $`5`. At input $`5`, $`z_5(5)=\bot`; the least stage there is $`6`. No single stage serves every input.

*33.2.* $`\mathrm{Fin}(\bot)`: $`\bot` answers nowhere. If $`\mathrm{Fin}(g)`, $`F(g)` answers at $`0` and at the $`k+1` where $`g` answers — a finite set. $`\mathrm{Fin}(z)` fails since $`z` answers everywhere. $`F` is continuous, so by Theorem 33.10 chain-closure must fail; the chain $`z_0\sqsubseteq z_1\sqsubseteq\cdots` shows it, each $`z_n` answering at exactly $`0,\ldots,n-1`.

*33.3.* The constant $`c_0` with value $`0`: monotone since $`0\sqsubseteq0`, and both sides of the continuity equation equal $`0`. Definition 33.3 asks for monotonicity and preservation of least upper bounds, not $`f(\bot)=\bot`; strictness is a separate clause.

*33.4.* (a) Monotonicity is Lemma 8.7. Let $`h=\bigsqcup_n h_n`, computed state by state (Theorem 7.19). Fix $`\sigma`. If $`\sigma(x)\ge2`, $`F_W(h)(\sigma)=\sigma=\bigsqcup_n F_W(h_n)(\sigma)`. Otherwise with $`\sigma_1=\sigma[x\mapsto\sigma(x)+1]`, case 3 of Lemma 8.2 gives $`F_W(h)(\sigma)=h(\sigma_1)=\bigsqcup_n h_n(\sigma_1)=\bigsqcup_n F_W(h_n)(\sigma)`. So $`F_W` is continuous, $`F_W^n(\bot)=w_n`, and $`\mathrm{lfp}(F_W)=f_W` by Definition 8.9. (b) With $`P` as in the hint: $`P(\bot)` since $`\bot` returns no state. Chain-closure: if $`h(\sigma)=\sigma'`, Lemma 7.17 gives $`h_n(\sigma)=\sigma'` for some $`n`, and $`P(h_n)` applies. Preservation: if $`\sigma(x)\ge2`, $`F_W(h)(\sigma)=\sigma`; otherwise $`F_W(h)(\sigma)=h(\sigma_1)` and $`P(h)` at $`\sigma_1` applies. Lemma 7.17 is used in chain-closure. This $`P` is not of the form $`h\sqsubseteq d`: two distinct final states would both need to lie below $`d(\sigma)`, and distinct states have no common upper bound. Chapter 8’s formula $`f_W(\sigma)=\sigma[x\mapsto\max(\sigma(x),2)]` agrees.

*Further problem.* Prove $`V(n)\coloneqq h(f^n(\bot_D))=g^n(\bot_E)` by induction: $`V(0)` is strictness; from $`V(n)`, $`h(f^{n+1}(\bot_D))=g(h(f^n(\bot_D)))=g^{n+1}(\bot_E)`. Continuity of $`h` then gives $`h(\mathrm{lfp}(f))=\bigsqcup_n g^n(\bot_E)=\mathrm{lfp}(g)`. Counterexample: $`D=E=\{\bot,1\}`, $`f=g=\mathrm{id}`, $`h` constantly $`1`; both least fixed points are $`\bot` but $`h(\bot)=1`. The induction fails at $`V(0)`.

*Further reading.* The Cambridge notes treat Scott induction for subsets rather than properties and give further closure rules (§4.2) and worked examples (§4.3). Winskel, Chapter 8, presents the same material with complete partial orders; Nipkow and Klein, §11.1, prove the least fixed-point theorem for sets ordered by inclusion.

# Sources and Formalization
%%%
tag := "ch33-notes"
number := false
%%%

Cambridge _Denotational Semantics_ lecture notes for 2025–26 (version of 5 December 2024): function domains in §3.3 (Definition 15); chain-closed and admissible subsets, Scott induction, examples and closure rules in §§4.1–4.3. Definition 33.9 follows their Theorem 17(i)–(ii) and Remark 4; a property $`P` here corresponds to the subset where $`P` holds. The least fixed-point theorem for continuous functions is their Theorem 6. Nipkow and Klein prove the least fixed-point theorem for continuous functions on sets ordered by inclusion. [Cambridge notes](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf) · [Concrete Semantics, §11.1.2, p. 185](https://concrete-semantics.org/concrete-semantics.pdf#page=195)

* *Lemma 33.4 (Functions out of a flat domain).* Formulated in this book. Paper proof only ([§33.2](chapter-33/index.html#ch33-s1-defs)).
* *Theorem 33.5 (Least fixed point; Kleene).* Source: Cambridge notes, Theorem 6; corresponds to CS Theorem 11.12. Paper proof only ([§33.2](chapter-33/index.html#ch33-s1-lfp)). Its IMP instance, [Chapter 8, Theorem 8.13](chapter-08/index.html#ch08-s5), is Checked in Lean.
* *Theorem 33.6 (Function domain).* Source: Cambridge notes §3.3, Definition 15 and its proof. Paper proof only ([§33.3](chapter-33/index.html#ch33-s2)).
* *Lemma 33.8 (Countdown operator).* Formulated in this book. Paper proof only ([§33.3](chapter-33/index.html#ch33-s2)).
* *Theorem 33.10 (Scott induction).* Source: Cambridge notes, Theorem 17. Paper proof only ([§33.4](chapter-33/index.html#ch33-s3)).
* *Lemma 33.11 (The countdown answers zero).* Formulated in this book. Paper proof only ([§33.4](chapter-33/index.html#ch33-s3)).

No Lean module covers this chapter yet; all six numbered results are proved on paper.
