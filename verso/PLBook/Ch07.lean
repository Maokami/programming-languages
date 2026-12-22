import PLBook.Disclosure
import PLBook.IMP.Denotation

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "State Transformers and the Information Order" =>
%%%
tag := "ch07"
file := "chapter-07"
%%%

:::chapterGuide
*In this chapter.* Part 1 · denotational semantics, first of three chapters ([Chapter 7](chapter-07/index.html) state transformers → [Chapter 8](chapter-08/index.html) finite approximations and least fixed points → [Chapter 9](chapter-09/index.html) agreement with operational semantics).

*Limit of Chapter 6.* [Chapter 6](chapter-06/index.html) compared execution relations for program equivalence and showed that every `while` loop satisfies its unfolding equation, but a command still had no meaning computed from the meanings of its parts.

*Next.* [Chapter 8](chapter-08/index.html) uses the information order and least upper bounds of this chapter to select the least solution of the loop equation as the meaning of a loop.
:::

*Lean 4* · [Denotation.lean](lean/Denotation.html) (14 declarations; Lemma 7.4 is definitional in Lean)

*Motivation: from an equation to a meaning.* [Chapter 6](chapter-06/index.html#ch06-s6) ended with loop unfolding ([Theorem 6.7](chapter-06/index.html#ch06-s2)). For $`W=\mathsf{while}\ b\ \mathsf{do}\ c`,

$$`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}.`

Read this as an equation in which $`W` occurs on both sides. Suppose every command had a mathematical meaning, an object computed from the meanings of its immediate parts. Then the meaning of $`W` would have to _solve_ the equation. This suggests a different way to define the semantics of a language: instead of deriving executions with inference rules, give each phrase a mathematical object, called its *denotation*, and give a loop the meaning of a distinguished solution of its equation. This is *denotational semantics*, the second of the three branches on the map of the Preface (operational, denotational, axiomatic).

To carry out this plan we need two things.

* *(R1) One object per command.* The meaning of $`c` must be a single mathematical object, so that an equation between meanings makes sense.
* *(R2) Compositionality.* The meaning of $`c;d` must be computed from the meanings of $`c` and $`d` alone, without looking inside their syntax.

[Chapter 3](chapter-03/index.html#ch03-s3) already gives a candidate for (R1). By command determinacy ([Theorem 3.7](chapter-03/index.html#ch03-s2) and [Corollary 3.9](chapter-03/index.html#ch03-s3)), $`\mathrm{Exec}(c)` is the graph of a partial function on states. The command `x := x + 1` produces a final state from every initial state. The command `while 0 < x do skip` returns its initial state when $`\sigma(x)\le0` and has no terminating execution when $`\sigma(x)>0`. Two questions remain. What does the meaning return when there is no final state? What does the second command of a sequence do when the first returns nothing? Sections 7.1 and 7.2 answer them. Sections 7.4 and 7.5 then build the order that [Chapter 8](chapter-08/index.html) needs to say _which_ solution of the loop equation is the right one.

*Table 7.A (Three presentations of the behavior of a command).*

:::table +header
*
  * Aspect
  * Execution relation ([Ch. 2](chapter-02/index.html))
  * Partial function ([Ch. 3](chapter-03/index.html))
  * State transformer (this chapter)
*
  * Object
  * $`\mathrm{Exec}(c)\subseteq\Sigma\times\Sigma`
  * $`\Sigma\rightharpoonup\Sigma`
  * total $`f_c:\Sigma\to\Sigma_\bot`
*
  * No final state from $`\sigma`
  * no pair with first component $`\sigma`
  * undefined at $`\sigma`
  * $`f_c(\sigma)=\bot`
*
  * Sequencing
  * sequence rule with an intermediate state
  * composition of partial functions
  * $`f_d^{\dagger}\circ f_c` (Definition 7.5)
*
  * How defined
  * inference rules, least relation
  * determinacy theorem
  * structural recursion on $`c` (Definition 7.6)
*
  * Loops
  * two loop rules, derivations of any height
  * inherited from the relation
  * least upper bound ([Ch. 8](chapter-08/index.html))
:::

# Outcomes and state transformers
%%%
tag := "ch07-s1"
%%%

*Intuition.* Let $`W_0` be `while 0 < x do skip`. By [A.4](imp-card/index.html#imp-a4) its guard abbreviates $`\neg(x\le0)`, so it is true exactly when $`\sigma(x)>0`. If $`\sigma(x)\le0`, the loop exit rule of [A.5](imp-card/index.html#imp-a5) gives $`\sigma\vdash W_0\Downarrow\sigma`. If $`\sigma(x)>0`, there is no final state: the least-height argument of [Chapter 2, §2.4](chapter-02/index.html#ch02-s4) applies unchanged, because the body `skip` returns the same state and the guard stays true. So the executions of $`W_0` form the graph of a partial function defined exactly at the states with $`\sigma(x)\le0`. We want a value to return at the other states as well.

*Definition 7.1 (Outcome).* Let $`\bot`, read *bottom*, be an element that is not a state. Put $`\Sigma_{\bot}=\Sigma\cup\{\bot\}`. An *outcome* is an element of $`\Sigma_{\bot}`: either a state or $`\bot`. As the result of a command, $`\bot` records that there is no final state, that is, nontermination.

*Definition 7.2 (State transformer).* A *state transformer* is a total function $`f:\Sigma\to\Sigma_{\bot}`. Two state transformers $`f,g` are equal when $`f(\sigma)=g(\sigma)` for every state $`\sigma`. The _graph_ of $`f` is $`\mathrm{graph}(f)=\{(\sigma,\sigma')\in\Sigma\times\Sigma\mid f(\sigma)=\sigma'\}`.

The graph contains only pairs of states; inputs at which $`f` returns $`\bot` contribute nothing.

*Example 7.3 (A partial loop as a state transformer).* Define $`\ell(\sigma)=\sigma` if $`\sigma(x)\le0` and $`\ell(\sigma)=\bot` if $`\sigma(x)>0`. Then $`\mathrm{graph}(\ell)=\mathrm{Exec}(W_0)`. [Chapter 8](chapter-08/index.html#ch08-s5) assigns $`W_0` exactly the meaning $`\ell`.

The next lemma makes precise the claim that a state transformer is “a partial function written as a total one”.

*Lemma 7.4 (State transformers and partial functions).* For a partial function $`p:\Sigma\rightharpoonup\Sigma` let $`\hat p(\sigma)=p(\sigma)` where $`p` is defined and $`\hat p(\sigma)=\bot` elsewhere. For a state transformer $`f` let $`\check f` be the partial function defined at $`\sigma` exactly when $`f(\sigma)\ne\bot`, with value $`f(\sigma)` there. Then $`p\mapsto\hat p` and $`f\mapsto\check f` are mutually inverse bijections, and $`\mathrm{graph}(\hat p)=\mathrm{graph}(p)`.

*Proof strategy.* Two maps are mutually inverse when both composites are identities. Both sides are functions, so we compare them input by input and split on whether the input gives a state or $`\bot`. No induction is involved.

*Proof.*

1. Let $`p` be a partial function. $`\check{\hat p}` is defined at $`\sigma` if and only if $`\hat p(\sigma)\ne\bot`, if and only if $`p` is defined at $`\sigma`, and there its value is $`\hat p(\sigma)=p(\sigma)`. Hence $`\check{\hat p}=p`.
2. Let $`f` be a state transformer and fix $`\sigma`. If $`f(\sigma)=\bot`, then $`\check f` is undefined at $`\sigma`, so $`\hat{\check f}(\sigma)=\bot=f(\sigma)`. If $`f(\sigma)=\sigma_1` is a state, then $`\check f(\sigma)=\sigma_1` and $`\hat{\check f}(\sigma)=\sigma_1`. Hence $`\hat{\check f}=f`.
3. Since $`\sigma'` in a graph pair is a state, $`\hat p(\sigma)=\sigma'` holds if and only if $`p` is defined at $`\sigma` with value $`\sigma'`. So the graphs coincide. $`\square`

The two presentations carry the same information. The advantage of the total one is practical: a state transformer returns a value at _every_ input, and that value can be passed to another function and split by cases.

# Meanings of loop-free commands
%%%
tag := "ch07-s2"
%%%

*Intuition.* Suppose a command $`c` is followed by `y := 7`, and write $`f_c` for its state transformer. If $`f_c(\sigma)` is a state $`\sigma_1`, the sequence should return $`\sigma_1[y\mapsto7]`. If $`f_c(\sigma)=\bot`, no state ever reaches the assignment, and the sequence should return $`\bot`. Ordinary function application cannot express this: the state transformer of `y := 7` accepts only states, and $`\bot` is not a state.

*Definition 7.5 (Strict extension and sequencing).* For a state transformer $`g`, its *strict extension* $`g^{\dagger}:\Sigma_{\bot}\to\Sigma_{\bot}` is given by two equations:

$$`g^{\dagger}(\bot)=\bot,\qquad g^{\dagger}(\sigma')=g(\sigma')\quad\text{for every state }\sigma'.`

The word _strict_ means that $`\bot` is sent to $`\bot`. The *sequencing* of $`f` followed by $`g` is the state transformer $`g^{\dagger}\circ f`, where $`(g^{\dagger}\circ f)(\sigma)=g^{\dagger}(f(\sigma))`. The state transformer that runs first is written on the right.

*Definition 7.6 (Meaning of a loop-free command).* For each command $`c` of the grammar of [Chapter 2](chapter-02/index.html#ch02-s1) ([A.4](imp-card/index.html#imp-a4)) that contains no `while`, define its *meaning of a command* $`f_c:\Sigma\to\Sigma_{\bot}` by *structural recursion* on $`c`:

$$`\begin{aligned}
f_{\mathsf{skip}}(\sigma)&=\sigma, & f_{x:=e}(\sigma)&=\sigma[x\mapsto\mathrm{eval}(e,\sigma)],\\
f_{c;d}&=f_d^{\dagger}\circ f_c, & f_{\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d}(\sigma)&=\begin{cases}f_c(\sigma)&B(b,\sigma)=\mathsf{true}\\ f_d(\sigma)&B(b,\sigma)=\mathsf{false}.\end{cases}
\end{aligned}`

Each clause uses only the meanings of the immediate parts; this is compositionality, requirement (R2). [Chapter 8](chapter-08/index.html#ch08-s4) adds a clause for loops and leaves these four unchanged. Loop-free commands never return $`\bot` (Exercise 7.5); $`\bot` enters only through loops, which is why our examples borrow $`\ell` from Example 7.3.

*Example 7.7 (Sequencing two assignments and a partial prefix).* Take `x := 1; y := x + 3` from [Chapter 2, §2.3](chapter-02/index.html#ch02-s3), with $`x\ne y`, and put $`\sigma_1=\sigma[x\mapsto1]`. Then

$$`f_{x:=1;\,y:=x+3}(\sigma)=f_{y:=x+3}^{\dagger}(\sigma_1)=f_{y:=x+3}(\sigma_1)=\sigma_1[y\mapsto4].`

The middle step uses the second equation of Definition 7.5, because $`\sigma_1` is a state. The result is the final state of the derivation in Chapter 2. Now let the prefix be $`\ell` and let $`g` be the meaning of `y := 7`, again with $`x\ne y`. The sequencing $`g^{\dagger}\circ\ell` returns $`\sigma[y\mapsto7]` when $`\sigma(x)\le0`. When $`\sigma(x)>0` it returns $`g^{\dagger}(\bot)=\bot`, and $`g` is never applied.

# Associativity of sequencing
%%%
tag := "ch07-s3"
%%%

*Intuition.* Let $`x\ne y`, let $`f=\ell`, let $`g` be the meaning of `y := 7` and let $`h` be the meaning of `x := x - 1`. At a state with $`\sigma(x)=0`, the grouping $`h^{\dagger}\circ(g^{\dagger}\circ f)` first forms $`g^{\dagger}(\sigma)=\sigma[y\mapsto7]` and returns $`\sigma[y\mapsto7][x\mapsto-1]`. The grouping $`(h^{\dagger}\circ g)^{\dagger}\circ f` applies $`(h^{\dagger}\circ g)^{\dagger}` to the state $`\sigma` and returns $`h^{\dagger}(g(\sigma))`, the same state. At a state with $`\sigma(x)=1`, $`f(\sigma)=\bot`, and both groupings return $`\bot` without consulting $`g` or $`h`.

*Theorem 7.8 (Associativity of sequencing).* For all state transformers $`f,g,h`,

$$`h^{\dagger}\circ(g^{\dagger}\circ f)=(h^{\dagger}\circ g)^{\dagger}\circ f.`

On the right, $`h^{\dagger}\circ g` maps a state to an outcome, so it is a state transformer and has a strict extension.

*Proof strategy.* By Definition 7.2, equality of state transformers is checked state by state. At a fixed state the only unknown that matters is the outcome $`f(\sigma)`, which by Definition 7.1 is either $`\bot` or a state. So a two-case split suffices; there is nothing recursive to induct on.

*Proof.* We must show, for every state $`\sigma`, $`h^{\dagger}(g^{\dagger}(f(\sigma)))=(h^{\dagger}\circ g)^{\dagger}(f(\sigma))`. Fix $`\sigma`.

*Case 1 ($`f(\sigma)=\bot`: the first part does not terminate).*

1. The left side is $`h^{\dagger}(g^{\dagger}(\bot))`; the first equation of Definition 7.5 for $`g` gives $`g^{\dagger}(\bot)=\bot`.
2. The first equation for $`h` gives $`h^{\dagger}(\bot)=\bot`, so the left side is $`\bot`.
3. The right side is $`(h^{\dagger}\circ g)^{\dagger}(\bot)`; the first equation for the state transformer $`h^{\dagger}\circ g` gives $`\bot`.
4. Both sides equal $`\bot`.

*Case 2 ($`f(\sigma)=\sigma_1`, a state: the first part terminates).*

1. The second equation for $`g` at $`\sigma_1` gives $`g^{\dagger}(\sigma_1)=g(\sigma_1)`, so the left side is $`h^{\dagger}(g(\sigma_1))`.
2. The second equation for $`h^{\dagger}\circ g` at $`\sigma_1` gives the right side $`(h^{\dagger}\circ g)(\sigma_1)`.
3. By the definition of $`\circ`, $`(h^{\dagger}\circ g)(\sigma_1)=h^{\dagger}(g(\sigma_1))`.
4. Both sides equal $`h^{\dagger}(g(\sigma_1))`.

The two sides agree at every state. $`\square`

:::disclosure
Lean 4 formalization · sequencingAssoc

```signature
theorem PLBook.IMP.sequencingAssoc (f g h : PLBook.IMP.Meaning) :
    PLBook.IMP.extend h ∘ (PLBook.IMP.extend g ∘ f) =
      PLBook.IMP.extend (PLBook.IMP.extend h ∘ g) ∘ f
```

Uses `funext s` and splits `cases f s`; both the `none` branch and the `some` branch reduce definitionally by `rfl`. [View full proof in Denotation.lean](lean/Denotation.html#sequencingAssoc)
:::

Case 2 never asks whether $`g(\sigma_1)` is a state or $`\bot`: both sides have become the same expression $`h^{\dagger}(g(\sigma_1))`, whatever its value. Splitting on $`g(\sigma_1)` as well gives a correct but longer proof. The two cases also show $`(h^{\dagger}\circ g)^{\dagger}=h^{\dagger}\circ g^{\dagger}` as functions on $`\Sigma_{\bot}`; since ordinary composition is associative, this identity is the whole content of Theorem 7.8.

*Corollary 7.9 (Associativity of command sequencing).* For all loop-free commands $`c_1,c_2,c_3`, $`f_{(c_1;c_2);c_3}=f_{c_1;(c_2;c_3)}`.

*Proof.*

1. By the sequencing clause of Definition 7.6 applied twice, $`f_{(c_1;c_2);c_3}=f_{c_3}^{\dagger}\circ(f_{c_2}^{\dagger}\circ f_{c_1})`.
2. Likewise $`f_{c_1;(c_2;c_3)}=(f_{c_3}^{\dagger}\circ f_{c_2})^{\dagger}\circ f_{c_1}`.
3. Theorem 7.8 with $`f=f_{c_1}`, $`g=f_{c_2}`, $`h=f_{c_3}` equates the two. $`\square`

:::disclosure
Lean 4 formalization · commandSequencingAssoc

```signature
theorem PLBook.IMP.commandSequencingAssoc
    (a b c : PLBook.IMP.com)
    (_ : PLBook.IMP.LoopFree a) (_ : PLBook.IMP.LoopFree b) (_ : PLBook.IMP.LoopFree c) :
    PLBook.IMP.denote (.SEQ (.SEQ a b) c) = PLBook.IMP.denote (.SEQ a (.SEQ b c))
```

Instantiates `sequencingAssoc` directly with `denote a`, `denote b`, and `denote c`; the `LoopFree` hypotheses are unused in the proof term because the sequencing clause is identical for all commands. [View full proof in Denotation.lean](lean/Denotation.html#commandSequencingAssoc)
:::

The proof uses only the sequencing clause, so once [Chapter 8](chapter-08/index.html) defines the meaning of loops it applies to all commands. The two commands are different syntax trees with the same meaning.

*Table 7.B (Regrouping a sequence: operational versus denotational proof).*

:::table +header
*
  * Aspect
  * Operational ([Ch. 2](chapter-02/index.html#ch02-s7), regrouping derivations)
  * Denotational (Corollary 7.9)
*
  * Objects compared
  * derivation trees for $`(c_1;c_2);c_3` and $`c_1;(c_2;c_3)`
  * two functions $`\Sigma\to\Sigma_\bot`
*
  * Main step
  * invert the sequence rule twice, reassemble around two intermediate states
  * unfold Definition 7.6, apply Theorem 7.8
*
  * Nontermination
  * no derivation, nothing to transport
  * handled by $`g^{\dagger}(\bot)=\bot`
*
  * Induction needed
  * no (inversion only)
  * no (case split on $`f(\sigma)`)
:::

Keep the loop `while 0 < x do skip` of Example 7.3, with meaning $`\ell`. What does appending `y := x + 3` change? Let $`g` be the meaning of the assignment, $`f=g^\dagger\circ\ell` and $`\sigma_i=\sigma[x\mapsto i]`, with $`x\ne y`.

:::table +header
*
  * $`\sigma_i(x)`
  * $`\ell(\sigma_i)`
  * $`f(\sigma_i)`
*
  * $`0`
  * $`\sigma_0`
  * $`\sigma_0[y\mapsto3]`
*
  * $`1`
  * $`\bot`
  * $`\bot`
:::

Each result cell gives one outcome. At $`x=0` the loop exits immediately and the assignment sets $`y=3`. At $`x=1` the loop never exits. Read the last column over all inputs for the partial function represented by $`f`. Its graph contains $`(\sigma_0,\sigma_0[y\mapsto3])` and no pair starting at $`\sigma_1`.

On a first reading, follow this pair through Lemma 7.12 and Theorem 7.19. Each better approximation must keep every pair already found. The least upper bound of an increasing sequence collects exactly the pairs that appear at some stage. On a second reading, use Lemma 7.17 to explain why a pair, once found, persists.

# The information order
%%%
tag := "ch07-s4"
%%%

*Intuition.* Let $`f(\sigma)=\sigma` when $`\sigma(x)=0` and $`f(\sigma)=\bot` otherwise. Let $`f'(\sigma)=\sigma` when $`\sigma(x)\in\{0,1\}` and $`f'(\sigma)=\bot` otherwise. Wherever $`f` returns a state, $`f'` returns the same state, and $`f'` returns a state at more inputs. We say $`f'` is _more defined_ than $`f`. A state transformer that returns $`\sigma[y\mapsto\sigma(y)+1]` at the states with $`\sigma(x)=0` changes a result that $`f` already gives; it is neither more nor less defined than $`f`.

*Definition 7.10 (Information order).* For outcomes $`r,r'` define

$$`r\sqsubseteq r'\quad:\Longleftrightarrow\quad r=\bot\ \text{or}\ r=r'.`

Read $`r\sqsubseteq r'` as “$`r` is less defined than or equal to $`r'`”. For state transformers, $`f\sqsubseteq f'` when $`f(\sigma)\sqsubseteq f'(\sigma)` for every state $`\sigma` (the _pointwise_ order). The least outcome is $`\bot`; two different states are incomparable; the least state transformer returns $`\bot` everywhere.

*Lemma 7.11 (Partial order).* $`\sqsubseteq` is reflexive, antisymmetric and transitive on outcomes, and therefore also on state transformers.

*Proof.* Split on whether the left outcome is $`\bot`.

1. Reflexivity: $`r=r`.
2. Antisymmetry: assume $`r\sqsubseteq r'` and $`r'\sqsubseteq r`. If $`r\ne\bot` then $`r=r'`. If $`r=\bot`, then $`r'\sqsubseteq\bot` gives $`r'=\bot` or $`r'=r`; either way $`r'=r`.
3. Transitivity: assume $`r\sqsubseteq r'\sqsubseteq r''`. If $`r=\bot` we are done; otherwise $`r=r'` and $`r'\sqsubseteq r''` is the claim.
4. For state transformers each property holds at every state, hence pointwise. $`\square`

:::disclosure
Lean 4 formalization · `flatLe_refl`, `flatLe_antisymm`, `flatLe_trans`, `meaningLe_refl`, `meaningLe_antisymm`, `meaningLe_trans`

```signature
theorem PLBook.IMP.flatLe_refl (a : PLBook.IMP.Outcome) : PLBook.IMP.FlatLe a a
```

```signature
theorem PLBook.IMP.flatLe_antisymm {a b : PLBook.IMP.Outcome}
    (h₁ : PLBook.IMP.FlatLe a b) (h₂ : PLBook.IMP.FlatLe b a) : a = b
```

```signature
theorem PLBook.IMP.flatLe_trans {a b c : PLBook.IMP.Outcome}
    (h₁ : PLBook.IMP.FlatLe a b) (h₂ : PLBook.IMP.FlatLe b c) : PLBook.IMP.FlatLe a c
```

```signature
theorem PLBook.IMP.meaningLe_refl (f : PLBook.IMP.Meaning) : PLBook.IMP.MeaningLe f f
```

```signature
theorem PLBook.IMP.meaningLe_antisymm {f g : PLBook.IMP.Meaning}
    (h₁ : PLBook.IMP.MeaningLe f g) (h₂ : PLBook.IMP.MeaningLe g f) : f = g
```

```signature
theorem PLBook.IMP.meaningLe_trans {f g h : PLBook.IMP.Meaning}
    (h₁ : PLBook.IMP.MeaningLe f g) (h₂ : PLBook.IMP.MeaningLe g h) : PLBook.IMP.MeaningLe f h
```

Each flat-order law splits the disjunction `FlatLe` by cases, and the three pointwise laws lift them state by state (with `funext` for antisymmetry). [`flatLe_refl`](lean/Denotation.html#flatLe_refl) · [`flatLe_antisymm`](lean/Denotation.html#flatLe_antisymm) · [`flatLe_trans`](lean/Denotation.html#flatLe_trans) · [`meaningLe_refl`](lean/Denotation.html#meaningLe_refl) · [`meaningLe_antisymm`](lean/Denotation.html#meaningLe_antisymm) · [`meaningLe_trans`](lean/Denotation.html#meaningLe_trans)
:::

The next lemma is the precise link between the information order and partial functions: going up means _adding pairs to the graph, never changing one_.

*Lemma 7.12 (Information order is graph inclusion).* $`f\sqsubseteq f'` if and only if $`\mathrm{graph}(f)\subseteq\mathrm{graph}(f')`. Equivalently, under Lemma 7.4, $`\check f` is a restriction of $`\check{f'}`.

*Proof.*

1. ($`\Rightarrow`) Let $`(\sigma,\sigma')\in\mathrm{graph}(f)`. Then $`f(\sigma)=\sigma'\ne\bot`, so $`f(\sigma)\sqsubseteq f'(\sigma)` forces $`f'(\sigma)=\sigma'`.
2. ($`\Leftarrow`) Fix $`\sigma`. If $`f(\sigma)=\bot`, then $`f(\sigma)\sqsubseteq f'(\sigma)`. Otherwise $`f(\sigma)=\sigma'`, the pair $`(\sigma,\sigma')` is in $`\mathrm{graph}(f)\subseteq\mathrm{graph}(f')`, so $`f'(\sigma)=\sigma'=f(\sigma)`. $`\square`

:::disclosure
Lean 4 formalization · `meaningLe_iff_graph`

```signature
theorem PLBook.IMP.meaningLe_iff_graph (f f' : PLBook.IMP.Meaning) :
    PLBook.IMP.MeaningLe f f' ↔ ∀ s t, f s = some t → f' s = some t
```

The forward direction rules out `f s = none` against `f s = some t`; the reverse direction splits `cases f s` into `none` (`Or.inl rfl`) and `some t`. [View full proof in Denotation.lean](lean/Denotation.html#meaningLe_iff_graph)
:::

*Lemma 7.13 (Intermediate state).* $`(\sigma,\sigma')\in\mathrm{graph}(g^{\dagger}\circ f)` if and only if there is a state $`\sigma_1` with $`(\sigma,\sigma_1)\in\mathrm{graph}(f)` and $`(\sigma_1,\sigma')\in\mathrm{graph}(g)`. That is, the graph of a sequencing is the relational composition of the graphs.

*Proof.* Split on $`f(\sigma)`.

1. If $`f(\sigma)=\bot`, then $`g^{\dagger}(f(\sigma))=\bot`, so the left side fails; and no $`\sigma_1` has $`f(\sigma)=\sigma_1`, so the right side fails.
2. If $`f(\sigma)=\sigma_1`, then $`g^{\dagger}(f(\sigma))=g(\sigma_1)`; both sides say $`g(\sigma_1)=\sigma'`, the witness being forced to be $`\sigma_1`. $`\square`

:::disclosure
Lean 4 formalization · intermediateStore

```signature
theorem PLBook.IMP.intermediateStore
    (g h : PLBook.IMP.Meaning) (s t : PLBook.IMP.store) :
    PLBook.IMP.extend h (g s) = some t ↔ ∃ m, g s = some m ∧ h m = some t
```

A one-line case split `cases g s <;> simp [extend]` discharges both `none` and `some m`. [View full proof in Denotation.lean](lean/Denotation.html#intermediateStore)
:::

This has the shape of the sequence rule of [A.5](imp-card/index.html#imp-a5): an intermediate state links the two parts. [Chapter 9](chapter-09/index.html) uses it to compare $`f_c` with $`\mathrm{Exec}(c)`.

*Lemma 7.14 (Sequencing preserves the order).* If $`f\sqsubseteq f'` and $`g\sqsubseteq g'`, then $`g^{\dagger}\circ f\sqsubseteq {g'}^{\dagger}\circ f'`.

*Proof strategy.* By Lemma 7.12 it suffices to transport graph pairs, and Lemma 7.13 reduces a pair of a sequencing to one pair of each part.

:::disclosure
Second reading · Transporting a pair through a sequence

*Proof.*

1. Let $`(\sigma,\sigma')\in\mathrm{graph}(g^{\dagger}\circ f)`. By Lemma 7.13 there is $`\sigma_1` with $`f(\sigma)=\sigma_1` and $`g(\sigma_1)=\sigma'`.
2. By Lemma 7.12 and $`f\sqsubseteq f'`, $`f'(\sigma)=\sigma_1`; by $`g\sqsubseteq g'`, $`g'(\sigma_1)=\sigma'`.
3. By Lemma 7.13, $`(\sigma,\sigma')\in\mathrm{graph}({g'}^{\dagger}\circ f')`.
4. Lemma 7.12 converts the inclusion back to $`\sqsubseteq`. $`\square`
:::

:::disclosure
Lean 4 formalization · sequencingMono

```signature
theorem PLBook.IMP.sequencingMono
    {f f' g g' : PLBook.IMP.Meaning}
    (hf : PLBook.IMP.MeaningLe f f') (hg : PLBook.IMP.MeaningLe g g') :
    PLBook.IMP.MeaningLe (PLBook.IMP.extend g ∘ f) (PLBook.IMP.extend g' ∘ f')
```

Unpacks the intermediate store via `intermediateStore`, transports both components using `hf` and `hg`, and reassembles with `intermediateStore`. [View full proof in Denotation.lean](lean/Denotation.html#sequencingMono)
:::

A state result already produced by a sequencing survives when either part becomes more defined. [Chapter 8](chapter-08/index.html) builds the meaning of a loop from state transformers that become more defined step by step, and Lemma 7.14 is what keeps that sequence increasing.

*Table 7.C (Two readings of $`\bot`).*

:::table +header
*
  * Aspect
  * $`\bot` in a meaning $`f_c(\sigma)` (this chapter)
  * $`\bot` in an approximation ([Ch. 8](chapter-08/index.html))
*
  * Reads as
  * no final state: nontermination
  * final state not yet known at this stage
*
  * May later become a state?
  * no; $`f_c` is final
  * yes; a later stage may replace it
*
  * Order role
  * a bottom result of a fixed function
  * the provisional starting point of an increasing sequence
:::

*Table 7.D (Information order versus precision order).*

:::table +header
*
  * Aspect
  * Information order (Definition 7.10)
  * Precision order (abstract interpretation, [Appendix A.4](appendix-a4/index.html))
*
  * Moving upward
  * adds information: $`\bot` becomes a state
  * forgets information: a known integer becomes “unknown”
*
  * Least / greatest element
  * $`\bot` is least
  * the empty abstract state is greatest
*
  * Use
  * define loop meanings as least upper bounds
  * over-approximate all runs soundly
:::

# Least upper bounds
%%%
tag := "ch07-s5"
%%%

*Definition 7.15 (Increasing sequence, upper bound, least upper bound).* A sequence $`r_0,r_1,\ldots` of outcomes is an *increasing sequence* if $`r_n\sqsubseteq r_{n+1}` for every $`n`. An *upper bound* is an outcome $`r'` with $`r_n\sqsubseteq r'` for every $`n`. A *least upper bound* is an upper bound below every upper bound; by antisymmetry (Lemma 7.11) there is at most one, written $`\bigsqcup_n r_n`. The same words apply to sequences of state transformers with the pointwise order.

*Example 7.16 (Increasing and non-increasing sequences).* For a state $`\sigma'`, the sequence $`\bot,\bot,\sigma',\sigma',\ldots` is increasing with least upper bound $`\sigma'`. For different states $`\sigma',\sigma''`, the sequence $`\bot,\sigma',\sigma'',\ldots` is not increasing, because $`\sigma'\not\sqsubseteq\sigma''`.

*Lemma 7.17 (Increasing sequences of outcomes).* Let $`r_0\sqsubseteq r_1\sqsubseteq\cdots` be an increasing sequence of outcomes. Either $`r_n=\bot` for every $`n`, and then $`\bigsqcup_n r_n=\bot`; or there are an index $`k` and a state $`\sigma'` with $`r_n=\bot` for $`n<k` and $`r_n=\sigma'` for $`n\ge k`, and then $`\bigsqcup_n r_n=\sigma'`.

*Proof strategy.* An increasing sequence in this order can change at most once, from $`\bot` to a state. We locate the first state with a least-index argument, then show by induction on $`n\ge k` that the state persists.

:::disclosure
Second reading · Finding the first stage that returns a state

*Proof.*

1. If every $`r_n` is $`\bot`, then $`\bot` is an upper bound and lies below every outcome, so it is the least upper bound.
2. Otherwise let $`k` be the least index at which $`r_k` is a state, and put $`\sigma'=r_k`. Then $`r_n=\bot` for $`n<k`.
3. For $`n\ge k` prove $`P(n)\coloneqq(r_n=\sigma')` by induction from $`k`. $`P(k)` holds by choice. If $`P(n)`, then $`\sigma'=r_n\sqsubseteq r_{n+1}` and $`\sigma'\ne\bot` give $`r_{n+1}=\sigma'`.
4. Every $`r_n` is $`\bot` or $`\sigma'`, so $`\sigma'` is an upper bound.
5. Any upper bound $`r'` satisfies $`\sigma'=r_k\sqsubseteq r'`. Hence $`\sigma'` is least. $`\square`
:::

:::disclosure
Lean 4 formalization · outcomeChainCases

```signature
theorem PLBook.IMP.outcomeChainCases
    (r : Nat → PLBook.IMP.Outcome)
    (inc : ∀ n, PLBook.IMP.FlatLe (r n) (r (n + 1))) :
    ((∀ n, r n = none) ∧ PLBook.IMP.IsLub r none) ∨
    ∃ k t, (∀ n, n < k → r n = none) ∧ (∀ n, k ≤ n → r n = some t) ∧
      PLBook.IMP.IsLub r (some t)
```

Splits classically on whether every `r n` is `none`; in the defined branch, strong induction finds the least returning index `k`, and monotonicity keeps `r n = some t` for all `n ≥ k`. [View full proof in Denotation.lean](lean/Denotation.html#outcomeChainCases)
:::

*Example 7.18 (A state-dependent index).* For state transformers the index $`k` may depend on the state. Let $`g_n(\sigma)=\sigma` when $`\lvert\sigma(x)\rvert<n` and $`g_n(\sigma)=\bot` otherwise. Then $`g_0` is the least state transformer and $`g_n\sqsubseteq g_{n+1}`. At a fixed state, $`g_n(\sigma)=\bot` for $`n\le\lvert\sigma(x)\rvert` and $`g_n(\sigma)=\sigma` from $`n=\lvert\sigma(x)\rvert+1` on, so by Lemma 7.17 the least upper bound there is $`\sigma`. State by state, the least upper bound is the identity, yet no single $`g_n` equals it: at a state with $`\sigma(x)=n`, $`g_n` still returns $`\bot`.

*Theorem 7.19 (Least upper bounds of state transformers).* Every increasing sequence $`g_0\sqsubseteq g_1\sqsubseteq\cdots` of state transformers has a least upper bound, computed state by state:

$$`\Bigl(\bigsqcup_n g_n\Bigr)(\sigma)=\bigsqcup_n g_n(\sigma).`

*Proof.*

1. At each $`\sigma`, the pointwise order makes $`g_0(\sigma)\sqsubseteq g_1(\sigma)\sqsubseteq\cdots` an increasing sequence. Lemma 7.17 gives its least upper bound; call it $`g(\sigma)`.
2. Then $`g_n(\sigma)\sqsubseteq g(\sigma)` for all $`n,\sigma`, so $`g` is an upper bound.
3. If $`h` is any upper bound, $`h(\sigma)` bounds the outcomes $`g_n(\sigma)`, so $`g(\sigma)\sqsubseteq h(\sigma)` for every $`\sigma`, that is, $`g\sqsubseteq h`. $`\square`

:::disclosure
Lean 4 formalization · `chainSup_isLub`

```signature
theorem PLBook.IMP.chainSup_isLub
    (g : Nat → PLBook.IMP.Meaning)
    (inc : ∀ n, PLBook.IMP.MeaningLe (g n) (g (n + 1))) :
    (∀ n, PLBook.IMP.MeaningLe (g n) (PLBook.IMP.chainSup g)) ∧
    (∀ f, (∀ n, PLBook.IMP.MeaningLe (g n) f) → PLBook.IMP.MeaningLe (PLBook.IMP.chainSup g) f) ∧
    ∀ s, PLBook.IMP.chainSup g s = PLBook.IMP.outcomeSup (fun n ↦ g n s) ∧
      PLBook.IMP.IsLub (fun n ↦ g n s) (PLBook.IMP.chainSup g s)
```

Applies the outcome-level least upper bound `outcomeSup_isLub` at each state `s` and packages upper-bound, leastness, and pointwise characterization together. [View full proof in Denotation.lean](lean/Denotation.html#chainSup_isLub)
:::

# Scope, a counterexample, and the bridge to Chapter 8
%%%
tag := "ch07-s6"
%%%

*Scope.* A state transformer has one outcome per input. This works because IMP is deterministic ([Chapter 3](chapter-03/index.html#ch03-s2)). A language with nondeterministic choice needs a set of outcomes per input, and the order and least upper bounds change accordingly (see Solutions and Further Reading).

*The loop equation.* For a guard $`b` and a body meaning $`f_c`, define the *unfolding operator* on state transformers

$$`F(g)(\sigma)=\begin{cases}g^{\dagger}(f_c(\sigma))&B(b,\sigma)=\mathsf{true}\\ \sigma&B(b,\sigma)=\mathsf{false}.\end{cases}`

It is the clause of Definition 7.6 for $`\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}`, with the unknown meaning of $`W` replaced by $`g`. Loop unfolding from [Chapter 6](chapter-06/index.html#ch06-s2) says the meaning of $`W` should satisfy $`f_W=F(f_W)`.

*Example 7.20 (The equation alone does not determine the meaning).* Let $`b=\mathsf{true}` and $`c=\mathsf{skip}`. For every state transformer $`g` and every $`\sigma`, $`F(g)(\sigma)=g^{\dagger}(f_{\mathsf{skip}}(\sigma))=g^{\dagger}(\sigma)=g(\sigma)`. So _every_ state transformer solves the equation. Operationally, `while true do skip` has no terminating execution from any state, so its intended meaning is the state transformer that is $`\bot` everywhere: the _least_ solution in the information order.

:::disclosure
Lean 4 formalization · `trueSkip_every_fixed`

```signature
theorem PLBook.IMP.trueSkip_every_fixed (g : PLBook.IMP.Meaning) :
    PLBook.IMP.unfoldLoop .TRUE (PLBook.IMP.denote .SKIP) g = g
```

Applies `funext s` and simplifies `unfoldLoop`, `beval`, `denote`, and `extend` directly to `g s`. [View full proof in Denotation.lean](lean/Denotation.html#trueSkip_every_fixed)
:::

[Chapter 8](chapter-08/index.html) turns this observation into the definition. It starts from the least state transformer, applies $`F` repeatedly, shows using Lemma 7.14 that the stages form an increasing sequence, takes their least upper bound by Theorem 7.19, and proves that this is the least fixed point of $`F`. [Chapter 9](chapter-09/index.html) then shows that its graph is $`\mathrm{Exec}(W)`.

# Exercises
%%%
tag := "ch07-s7"
number := false
%%%

*7.1.* A _comparison relation_ $`\preceq` on outcomes is proposed: $`\bot\preceq r` for every outcome $`r`, and for states $`\sigma'\preceq\sigma''` when $`\sigma'(x)\le\sigma''(x)`; nothing else. Extend it pointwise to state transformers. (a) Show that $`\preceq` is reflexive and transitive but not antisymmetric, so it is only a preorder. (b) Independently of (a), show that $`f\preceq f'` allows $`f'` to change a state result of $`f`, and find the step of Lemma 7.14 that fails.

*7.2.* Prove that the meaning of skip is a unit for sequencing: $`f^{\dagger}\circ f_{\mathsf{skip}}=f` and $`f_{\mathsf{skip}}^{\dagger}\circ f=f` for every state transformer $`f`. Treat the states where $`f` returns $`\bot` explicitly.

*7.3.* Find state transformers $`f`, $`g` and $`g'` with $`g\ne g'` but $`g^{\dagger}\circ f={g'}^{\dagger}\circ f`. State a necessary and sufficient condition on the states where $`g` and $`g'` differ.

*7.4.* In the intuition of §7.3 at a state with $`\sigma(x)=0`, replace $`g` by the state transformer that is $`\bot` everywhere. Compute both groupings and mark where $`\bot` first appears. Explain how this matches the remark that Case 2 of Theorem 7.8 need not split on $`g(\sigma_1)`.

*7.5.* Prove by *structural induction* that $`f_c(\sigma)` is a state for every loop-free command $`c` and every state $`\sigma`.

*7.6.* Using Lemmas 7.4 and 7.13, show that for partial functions $`p,q`, $`\widehat{q\circ p}=\hat q^{\dagger}\circ\hat p`, where $`q\circ p` is composition of partial functions.

*Further problem.* Two state transformers $`f,g` need not be comparable. Characterize exactly when they have a common upper bound, and construct their least upper bound in that case. Compare the criterion with Lemma 7.17, where the sequence is increasing.

::::proofExercise
Prove associativity in Theorem 7.8 at one state $`\sigma`. Compare both bracketings when $`f(\sigma)=\bot` and when $`f(\sigma)=\sigma_1`.

:::disclosure
Proof outline

Two state transformers are equal when they agree at every state. Fix $`\sigma` and split on the outcome $`f(\sigma)`. In each case apply the two equations of strict extension until both sides become the same expression. No induction is needed.
:::
::::

# Reading for the Seminar
%%%
tag := "ch07-s8"
number := false
%%%

*Definitions · 10 minutes.* Write the types $`f:\Sigma\to\Sigma_{\bot}` and $`g^{\dagger}:\Sigma_{\bot}\to\Sigma_{\bot}` on the board. Compute the suffix `y := 7` after a terminating prefix and after $`\ell` (Example 7.3), and read off the two equations of Definition 7.5.

*Joint proof · 30 minutes.* Write the goal of Theorem 7.8 at one state $`\sigma`. One participant works Case 1 and another Case 2, each naming the equation used at every step. Check that $`h^{\dagger}\circ g` is a state transformer before taking its strict extension. Derive Corollary 7.9 by unfolding Definition 7.6.

*Proof review · 20 minutes.* Draw Lemmas 7.12–7.13 on the board as pictures of graphs, check Lemma 7.14, compute the least upper bound of Example 7.18, and discuss Example 7.20 to motivate [Chapter 8](chapter-08/index.html).

*Facilitator’s hint.* Fix one state and split on $`f(\sigma)` before applying anything else. Under each expression, write what it is: a state, an outcome, or a function.

# Solutions and Further Reading
%%%
tag := "ch07-s9"
number := false
%%%

*7.1.* (a) Reflexivity and transitivity follow from $`\le` on $`\mathbb Z` and $`\bot` being least. Two states that agree at $`x` but differ at another name $`y` satisfy both $`\sigma'\preceq\sigma''` and $`\sigma''\preceq\sigma'`, violating antisymmetry. (b) Fix $`\sigma` and let $`f(\sigma)=\sigma_1` with $`\sigma_1(x)=2`, $`f'(\sigma)=\sigma_1[x\mapsto3]`, and let $`f,f'` agree elsewhere. Let $`g` return its input when $`x=2` and $`\bot` otherwise. Then $`g^{\dagger}(f(\sigma))` is a state while $`g^{\dagger}(f'(\sigma))=\bot`, and a state is not $`\preceq\bot`. Step 2 of Lemma 7.14 fails because $`f'(\sigma)=\sigma_1` no longer follows from $`f\preceq f'` (Lemma 7.12 fails for $`\preceq`).

*7.2.* At a state $`\sigma`, $`f^{\dagger}(f_{\mathsf{skip}}(\sigma))=f^{\dagger}(\sigma)=f(\sigma)` by the second equation of strict extension. For the other order, split on $`f(\sigma)`: if $`f(\sigma)=\bot` then $`f_{\mathsf{skip}}^{\dagger}(\bot)=\bot=f(\sigma)`; if $`f(\sigma)=\sigma_1` is a state, then $`f_{\mathsf{skip}}^{\dagger}(\sigma_1)=f_{\mathsf{skip}}(\sigma_1)=\sigma_1=f(\sigma)`.

*7.3.* Let $`f` be the meaning of `x := 0`, let $`g` be the meaning of skip, and let $`g'(\sigma)=\sigma` when $`\sigma(x)=0` and $`g'(\sigma)=\bot` otherwise. Every state returned by $`f` has $`x=0`, where $`g` and $`g'` agree. The necessary and sufficient condition is that $`g(\sigma_1)=g'(\sigma_1)` for every state $`\sigma_1` that $`f` returns at some input; both directions follow by splitting on $`f(\sigma)`.

*7.4.* Left grouping: $`g^{\dagger}(\sigma)=\bot`, then $`h^{\dagger}(\bot)=\bot`. Right grouping: $`(h^{\dagger}\circ g)^{\dagger}(\sigma)=(h^{\dagger}\circ g)(\sigma)=h^{\dagger}(g(\sigma))=h^{\dagger}(\bot)=\bot`. In both groupings, $`\bot` first appears as $`g(\sigma)`, inside the common expression $`h^{\dagger}(g(\sigma_1))`.

*7.5.* Structural induction on $`c`. For `skip` and `x := e`, Definition 7.6 returns a state immediately. For `c; d`, the induction hypothesis for $`c` gives a state $`\sigma_1=f_c(\sigma)`, and then the induction hypothesis for $`d` at $`\sigma_1` gives a state $`f_d(\sigma_1)=f_d^{\dagger}(\sigma_1)=f_{c;d}(\sigma)`. For a conditional, the guard selects one branch and its induction hypothesis applies at $`\sigma`.

*7.6.* By Lemma 7.4 it suffices to show $`\mathrm{graph}(\widehat{q\circ p})=\mathrm{graph}(\hat q^{\dagger}\circ\hat p)` (since $`f\mapsto\mathrm{graph}(f)` is injective by Lemma 7.4). By Lemma 7.13, $`(\sigma,\sigma')\in\mathrm{graph}(\hat q^{\dagger}\circ\hat p)` if and only if some state $`\sigma_1` has $`(\sigma,\sigma_1)\in\mathrm{graph}(\hat p)=\mathrm{graph}(p)` and $`(\sigma_1,\sigma')\in\mathrm{graph}(\hat q)=\mathrm{graph}(q)`, which is exactly the definition of $`(\sigma,\sigma')\in\mathrm{graph}(q\circ p)=\mathrm{graph}(\widehat{q\circ p})`.

*Further problem.* Fix an input $`\sigma` and examine three cases: both results $`\bot`, exactly one a state, both states. A common upper bound exists if and only if $`f(\sigma)=g(\sigma)` wherever both return states (two different states have no common upper bound). In that case define $`h(\sigma)=f(\sigma)` when $`f(\sigma)` is a state and $`h(\sigma)=g(\sigma)` otherwise; lifting pointwise as in Theorem 7.19 shows that $`h` is the least upper bound. In an increasing sequence this agreement is automatic (Lemma 7.17); an arbitrary pair need not have it.

*Further reading · Sources and extensions.* J. C. Reynolds, _Theories of Programming Languages_, §§2.2–2.3, is the original source for outcomes, strict extension and the flat order used here. G. Winskel, [_The Formal Semantics of Programming Languages_](https://doi.org/10.7551/mitpress/3054.001.0001) (1993), presents the denotational semantics of IMP using partial functions, that is, graphs ordered by inclusion (compare Lemma 7.12). In functional programming, strict extension is the “bind” of the option type, and Theorem 7.8 is one of its standard monad laws; E. Moggi’s work on notions of computation and monads develops this view for general effects. For nondeterministic languages, one outcome per input no longer suffices, and Plotkin’s powerdomain construction provides the standard extension. [Reynolds, contents](https://www.cs.cmu.edu/~jcr/tpl-toc.html)

# Sources and Formalization
%%%
tag := "ch07-notes"
number := false
%%%

The outcomes, strict extension, command meanings and information order follow John C. Reynolds, _Theories of Programming Languages_, §§2.2–2.3, applied to the commands of [A.4](imp-card/index.html#imp-a4). Definitions 7.1, 7.2, 7.5, 7.6, 7.10 and 7.15 correspond to [`Outcome`](lean/Denotation.html#Outcome), [`Meaning`](lean/Denotation.html#Meaning), [`extend`](lean/Denotation.html#extend), [`denote`](lean/Denotation.html#denote), [`FlatLe`](lean/Denotation.html#FlatLe), [`MeaningLe`](lean/Denotation.html#MeaningLe) and [`IsLub`](lean/Denotation.html#IsLub) in `PLBook/IMP/Denotation.lean`. [Reynolds, contents](https://www.cs.cmu.edu/~jcr/tpl-toc.html)

* *Lemma 7.4.* Formulated in this book. Paper proof only ([§7.1](chapter-07/index.html#ch07-s1); in Lean it is definitional because [`Outcome`](lean/Denotation.html#Outcome) is `Option store`).
* *Theorem 7.8.* Source: Reynolds §§2.2–2.3, strict extension. Lean: [`sequencingAssoc`](lean/Denotation.html#sequencingAssoc) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 7.9.* Source: Reynolds §§2.2–2.3, the sequencing clause. Lean: [`commandSequencingAssoc`](lean/Denotation.html#commandSequencingAssoc) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 7.11.* Formulated in this book. Lean: [`flatLe_refl`](lean/Denotation.html#flatLe_refl), [`flatLe_antisymm`](lean/Denotation.html#flatLe_antisymm), [`flatLe_trans`](lean/Denotation.html#flatLe_trans), [`meaningLe_refl`](lean/Denotation.html#meaningLe_refl), [`meaningLe_antisymm`](lean/Denotation.html#meaningLe_antisymm), [`meaningLe_trans`](lean/Denotation.html#meaningLe_trans) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 7.12.* Formulated in this book. Lean: [`meaningLe_iff_graph`](lean/Denotation.html#meaningLe_iff_graph) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 7.13.* Formulated in this book. Lean: [`intermediateStore`](lean/Denotation.html#intermediateStore) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 7.14.* Formulated in this book. Lean: [`sequencingMono`](lean/Denotation.html#sequencingMono) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 7.17.* Formulated in this book. Lean: [`outcomeChainCases`](lean/Denotation.html#outcomeChainCases) · [IMP card references](imp-card/index.html#imp-sources).
* *Theorem 7.19.* Formulated in this book. Lean: [`chainSup_isLub`](lean/Denotation.html#chainSup_isLub) · [IMP card references](imp-card/index.html#imp-sources).
* *Example 7.20.* Formulated in this book. Lean: [`trueSkip_every_fixed`](lean/Denotation.html#trueSkip_every_fixed) · [IMP card references](imp-card/index.html#imp-sources).
