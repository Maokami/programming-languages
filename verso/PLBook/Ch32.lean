import PLBook.Disclosure
import PLBook.IMP.Fold
import PLBook.Category.Algebra

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Initial Algebras, Fold, and Categorical Connections" =>
%%%
tag := "ch32"
file := "chapter-32"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF), returning to the arithmetic expressions of [Chapter 1](chapter-01/index.html) and the recursive types of [Chapter 21](chapter-21/index.html) after the logical relations of [Chapters 30–31](chapter-30/index.html).

*Goal.* Prove that four constructor equations determine exactly one function on expression trees (the _fold_), prove the fold fusion law, recast both as initiality of an $`F`-algebra for an endofunctor, and derive Lambek’s lemma.

*Next.* [Chapter 33](chapter-33/index.html) replaces sets and initial algebras by complete partial orders and least fixed points, supplying the setting needed to give meaning to general recursion in PCF ([Chapters 34–36](chapter-34/index.html)).
:::

*Lean 4* · [Fold.lean](lean/Fold.html), [Algebra.lean](lean/Algebra.html) (3 of 6 numbered results checked: Theorem 32.4, Lemma 32.8, Lemma 32.13; Corollaries 32.5, 32.7 and Theorem 32.12 are paper proofs; see [Sources and Formalization](chapter-32/index.html#ch32-notes)).

# Motivation: one tree, many readings
%%%
tag := "ch32-s0"
%%%

What did we build at each node of a [client tree](chapter-31/index.html#ch31-s1)? Leave the counter state open and the result for $`k` is a function $`d\mapsto\mathrm{obs}(k,d)` in $`A\to\mathbb N`. The leaf $`\mathsf{done}` gives the read operation $`g`. If a child gives $`h`, then $`\mathsf{adv}` gives $`h\circ f`, since we increment before running the child. At $`\mathsf{test}`, apply the first child’s function to $`d` if $`g(d)=0` and the second child’s function to the same state otherwise.

These three choices determine a unique fold. Once two candidates agree on the children, the rule for the parent forces them to agree there too. How much of that argument survives if we change both the tree and the result?

Fix a state $`\sigma` with $`\sigma(x)=3`. The expression $`x+4` evaluates to seven. Its syntax tree has three nodes: a variable leaf, a literal leaf, and an addition at the root. Evaluation works from the leaves up. It looks up $`x`, reads the literal $`4`, and adds the two results at the root.

A compiler engineer reads the same tree many other ways. A pretty-printer produces a string. A register allocator counts nodes. A dependency analysis collects free variables. A code generator emits a list of stack instructions ([Appendix A.1](appendix-a1/index.html#app-a1-s1)). Every one of these passes has the same shape. It chooses a result for each leaf, and it chooses how to combine two child results at each binary node.

[Chapter 1, §1.2](chapter-01/index.html#ch01-s2) defined evaluation by four such equations and stated, without a general argument, that they determine a unique function. This chapter supplies that argument. It answers the following question: _if we choose new operations for the same constructors, how can we rule out a second function that satisfies the same equations?_

The answer has two layers. The first is concrete. Structural induction proves existence and uniqueness for the four constructors of Chapter 1 (Theorem 32.4) and yields a fusion law (Lemma 32.8), both checked in [`Fold.lean`](lean/Fold.html). The second is categorical. The same argument works for _every_ inductive datatype once we describe one layer of the datatype by an endofunctor $`F`. The result is the notion of an _initial $`F`-algebra_, whose structure map is always a bijection (Lambek’s lemma, Lemma 32.13, checked in [`Algebra.lean`](lean/Algebra.html)). This general view explains three things: why `fold`/`unfold` appear for iso-recursive types in [Chapter 21](chapter-21/index.html#ch21), why some “datatypes” cannot exist, and how [Chapter 33](chapter-33/index.html#ch33)’s least fixed points generalize the same pattern.

# Four operations on a set
%%%
tag := "ch32-s1"
%%%

We start with hand computations and leave the definitions for later.

*Evaluation at a fixed state.* Interpret a variable by lookup in $`\sigma`, a literal by its integer, and the root by integer addition. For $`x+4` this gives $`3+4=7`. For $`x-4` we use subtraction at the root and get $`-1`. The results lie in $`\mathbb Z`.

*Node counting.* Give each leaf the count $`1`. Combine child counts $`i,j` by $`1+i+j` at either binary node. Both $`x+4` and $`x-4` have three nodes. The results lie in $`\mathbb N`.

*Leaf words.* Take finite words over the letters `N` and `X` as results. Send every literal to `N` and every variable to `X`. At a binary node, concatenate the two child words in order. Then $`\operatorname{add}(\operatorname{var}(x),\operatorname{lit}(7))` gives `XN` and $`\operatorname{add}(\operatorname{lit}(7),\operatorname{var}(x))` gives `NX`. Integer addition gives these two trees the same value in every state, so this reading separates trees that evaluation identifies.

Write $`E` for the expressions of [Chapter 1, Definition 1.1](chapter-01/index.html#ch01-s1) and $`V` for the set of variable names (strings).

*Definition 32.1 (Expression operations).* An *expression algebra* is a set $`A` together with four operations

$$`L:\mathbb Z\to A,\qquad V_A:V\to A,\qquad P,M:A\times A\to A.`

The operations need not satisfy any law. No associativity, commutativity or identity is assumed.

*Example 32.2 (Three algebras).* Table 32.1 collects the three readings above as expression algebras.

*Table 32.1 (Three expression algebras).*

:::table +header
*
  * Reading
  * Carrier $`A`
  * $`L(n)`
  * $`V_A(x)`
  * $`P(a,b)`
  * $`M(a,b)`
*
  * Evaluation at $`\sigma`
  * $`\mathbb Z`
  * $`n`
  * $`\sigma(x)`
  * $`a+b`
  * $`a-b`
*
  * Node count
  * $`\mathbb N`
  * $`1`
  * $`1`
  * $`1+a+b`
  * $`1+a+b`
*
  * Leaf word
  * $`\{N,X\}^*`
  * `N`
  * `X`
  * $`ab`
  * $`ab`
:::

There is a fourth algebra with a distinguished role. The _tree algebra_ has carrier $`E` itself, and its operations are the constructors $`\operatorname{lit},\operatorname{var},\operatorname{add},\operatorname{sub}`. For example, its addition operation builds an addition node from the two given trees.

The trees $`\operatorname{add}(\operatorname{lit}(1),\operatorname{lit}(2))` and $`\operatorname{lit}(3)` evaluate to $`3` in every state, but their node counts are $`3` and $`1`. The tree algebra keeps these two trees distinct. Because it imposes no laws, it can be read in every expression algebra, including ones whose operations, like subtraction, are neither associative nor commutative.

*Definition 32.3 (Constructor equations; fold).* Let $`A` be an expression algebra. A function $`h:E\to A` satisfies the *constructor equations* for $`A` if, for every integer $`n`, every name $`x`, and all $`e_1,e_2\in E`,

$$`\begin{aligned}
h(\operatorname{lit} n)&=L(n) & h(\operatorname{var} x)&=V_A(x)\\
h(\operatorname{add}(e_1,e_2))&=P(h(e_1),h(e_2)) & h(\operatorname{sub}(e_1,e_2))&=M(h(e_1),h(e_2)).
\end{aligned}`

A function satisfying all four equations is called a *fold* for $`A`. At a binary node the operation receives the left child’s result first and the right child’s result second.

# Existence and uniqueness of the fold
%%%
tag := "ch32-s2"
%%%

Consider how two candidate folds $`g,h` could be compared on $`(x+1)+2`. The addition equation at the root expresses each of $`g((x+1)+2)` and $`h((x+1)+2)` through the values at $`x+1` and $`2`. So agreement at the root follows from agreement at those two children. At $`x+1` the same step reduces agreement to the leaves $`x` and $`1`, where both functions are fixed by the leaf equations. Structural induction packages this repeated reduction.

*Theorem 32.4 (Existence and uniqueness of a fold).* For every expression algebra $`(A,L,V_A,P,M)` there exists a function $`h:E\to A` satisfying the constructor equations of Definition 32.3. Moreover, for every $`g:E\to A` satisfying the same equations, $`g=h`.

*Proof strategy.* Existence is a definition by structural recursion. Each clause of the recursive definition _is_ one of the four equations, and the recursion terminates because children have smaller height. Uniqueness is a structural induction on $`e\in E` ([Chapter 1, §1.1](chapter-01/index.html#ch01-s1)) with predicate $`Q(e)\coloneqq g(e)=h(e)`. The quantification over $`g` is fixed _outside_ the induction. We never need to vary $`g` or $`A`, so no generalization of the induction hypothesis is required. The two binary cases are the only ones that use induction hypotheses.

*Proof.* Existence. Define $`h` by structural recursion:

1. $`h(\operatorname{lit} n)\coloneqq L(n)` and $`h(\operatorname{var} x)\coloneqq V_A(x)`.
2. $`h(\operatorname{add}(e_1,e_2))\coloneqq P(h(e_1),h(e_2))` and $`h(\operatorname{sub}(e_1,e_2))\coloneqq M(h(e_1),h(e_2))`.
3. Every recursive call is on an immediate child, whose height is strictly smaller. So $`h` is defined on every finite tree, and each of the four equations holds by definition.

Uniqueness. Fix $`g:E\to A` satisfying the equations. We prove $`\forall e\in E.\ Q(e)` by structural induction.

1. Case $`e=\operatorname{lit} n`. Then $`g(e)=L(n)=h(e)`, by $`g`’s equation and $`h`’s definition.
2. Case $`e=\operatorname{var} x`. Then $`g(e)=V_A(x)=h(e)`.
3. Case $`e=\operatorname{add}(e_1,e_2)`. The induction hypotheses are $`Q(e_1):\ g(e_1)=h(e_1)` and $`Q(e_2):\ g(e_2)=h(e_2)`.
4. $`g`’s addition equation gives $`g(e)=P(g(e_1),g(e_2))`.
5. Rewrite the left argument with $`Q(e_1)` and the right argument with $`Q(e_2)` to obtain $`P(h(e_1),h(e_2))`.
6. By $`h`’s definition this equals $`h(e)`, which proves $`Q(e)`.
7. Case $`e=\operatorname{sub}(e_1,e_2)`. With the same hypotheses, $`g(e)=M(g(e_1),g(e_2))=M(h(e_1),h(e_2))=h(e)`.

Since $`g(e)=h(e)` for every $`e`, function extensionality gives $`g=h`. $`\square`

For the compiler proof in [Appendix A.1](appendix-a1/index.html#app-a1-s2), Theorem 32.4 is the result you need. You can skip to [Table 32.2](chapter-32/index.html#ch32-s4-p-8b5532938985) to compare structural induction on finite trees with Scott induction, then go straight to the appendix or [Chapter 33](chapter-33/index.html). For the categorical generalization, read on through [$`F`-algebras and initiality](chapter-32/index.html#ch32-s4) to Lambek’s lemma (Lemma 32.13).

Here the functor $`F` describes one layer of a tree. In [Definition 33.7](chapter-33/index.html#ch33-s2), the countdown operator $`F` takes a candidate function $`g` to its next approximation $`F(g)`.

:::disclosure
Lean 4 formalization · PLBook.IMP.uniqueFold

```signature
theorem PLBook.IMP.uniqueFold {A : Type u} (ops : PLBook.IMP.Operations A) :
    ∃ h, PLBook.IMP.constructorEquations ops h ∧
      ∀ g, PLBook.IMP.constructorEquations ops g → g = h
```

The witness is the structurally recursive `fold ops`, whose four equations hold by `rfl`. Uniqueness applies `funext` followed by `induction e`, rewriting each binary case with the competitor’s equation and the two induction hypotheses. The structure `Operations` bundles the four operations of Definition 32.1 over `aexp` constructors `CONST`, `VAR`, `PLUS`, `MINUS`.

[View full proof in Fold.lean](lean/Fold.html#uniqueFold)
:::

# Evaluation as a fold, homomorphisms, and initiality
%%%
tag := "ch32-s3"
%%%

The evaluation algebra of Example 32.2 depends on a single fixed state. To interpret all states at once, the result of a variable must record its value at _every_ state. So take the carrier $`A=\Sigma\to\mathbb Z`, where $`\Sigma` is the set of states ([Chapter 1, Definition 1.2](chapter-01/index.html#ch01-s1)). The four operations are:

* a literal gives the constant function $`\sigma\mapsto n`;
* a variable gives the lookup $`\sigma\mapsto\sigma(x)`;
* addition is pointwise sum, $`(q,r)\mapsto(\sigma\mapsto q(\sigma)+r(\sigma))`;
* subtraction is pointwise difference.

In this algebra the fold sends $`x+4` to $`\sigma\mapsto\sigma(x)+4`.

*Corollary 32.5 (Denotation is a fold; compositionality).* The map $`e\mapsto\llbracket e\rrbracket\coloneqq(\sigma\mapsto\mathrm{eval}(e,\sigma))` is the unique fold into the function algebra $`\Sigma\to\mathbb Z`.

*Proof.* By [Chapter 1, Definition 1.3](chapter-01/index.html#ch01-s2), $`\mathrm{eval}` satisfies its four defining equations at every state. Read pointwise in $`\sigma`, these are exactly the constructor equations for the function algebra. Theorem 32.4 then identifies $`\llbracket\cdot\rrbracket` with the fold. $`\square`

This is the precise content of the word _compositional_ in Chapter 1. The meaning of a parent node is computed from the meanings of its children alone.

*Definition 32.6 (Homomorphism; initial algebra).* Let $`A` and $`B` be expression algebras. A function $`\varphi:A\to B` is a *homomorphism* if it preserves all four operations, that is, for all $`n,x,a,a'`,

$$`\varphi(L_A n)=L_B n,\quad \varphi(V_A x)=V_B x,\quad \varphi(P_A(a,a'))=P_B(\varphi a,\varphi a'),\quad \varphi(M_A(a,a'))=M_B(\varphi a,\varphi a').`

An algebra $`I` is an *initial algebra* if for every algebra $`A` there exists exactly one homomorphism $`I\to A`.

For a map out of the tree algebra, “homomorphism” and “satisfies the constructor equations” are the same condition. Theorem 32.4 therefore reads:

*Corollary 32.7 (The tree algebra is initial).* For every expression algebra $`A` there exists exactly one homomorphism from the tree algebra $`E` to $`A`, namely the fold of Definition 32.3. $`\square`

In categorical language this unique map is called the *catamorphism* into $`A`, often written $`(\!|A|\!)`. We keep the name _fold_.

The uniqueness half of initiality is a reusable proof principle. Any map that satisfies the constructor equations _is_ the fold, so we can identify two functions by checking local equations instead of writing a fresh induction.

*Lemma 32.8 (Fusion).* Let $`h_A:E\to A` be the fold into $`A`, and let $`\varphi:A\to B` be a homomorphism. Then $`\varphi\circ h_A=h_B`, where $`h_B` is the fold into $`B`.

*Proof strategy.* Do not induct. Instead, show that $`\varphi\circ h_A` satisfies $`B`’s constructor equations and appeal to the uniqueness half of Theorem 32.4.

*Proof.*

1. Leaves: $`\varphi(h_A(\operatorname{lit} n))=\varphi(L_A n)=L_B n`, and similarly $`\varphi(h_A(\operatorname{var} x))=V_B x`.
2. Addition: $`\varphi(h_A(\operatorname{add}(e_1,e_2)))=\varphi(P_A(h_A e_1,h_A e_2))=P_B(\varphi(h_A e_1),\varphi(h_A e_2))`.
3. Subtraction: the same calculation with $`M_A,M_B`.
4. So $`\varphi\circ h_A` satisfies the constructor equations for $`B`. By the uniqueness part of Theorem 32.4, $`\varphi\circ h_A=h_B`. $`\square`

:::disclosure
Lean 4 formalization · PLBook.IMP.foldFusion

```signature
theorem PLBook.IMP.foldFusion {α : Type u} {β : Type v}
    (A : PLBook.IMP.Operations α) (B : PLBook.IMP.Operations β)
    (φ : α → β) (hφ : A.Hom B φ) :
    φ ∘ PLBook.IMP.fold A = PLBook.IMP.fold B
```

Following the paper proof directly without a fresh induction: `hφ` verifies that `φ ∘ fold A` satisfies `constructorEquations B`, and the uniqueness half of `uniqueFold B` identifies it with `fold B`.

[View full proof in Fold.lean](lean/Fold.html#foldFusion)
:::

For instance, evaluation at a fixed state $`\sigma` gives the homomorphism $`q\mapsto q(\sigma)` from the function algebra to the fixed-state algebra $`\mathbb Z`. Fusion shows that “fold into functions, then apply to $`\sigma`” equals “fold directly into $`\mathbb Z` with lookup in $`\sigma`”, for every tree at once. On $`x-4` with $`\sigma(x)=3`, both routes give $`-1`. Compiler writers use the same lemma to merge two consecutive passes over a tree into one.

# The categorical generalization: $`F`-algebras
%%%
tag := "ch32-s4"
%%%

Nothing in the proof of Theorem 32.4 depended on there being _four_ constructors, or on their particular arities. We now abstract the “shape of one layer of a tree” into a functor. We work in the category $`\mathbf{Set}`: its objects are sets and its arrows are functions.

*Definition 32.9 (Endofunctor; the expression functor).* An _endofunctor_ $`F` on $`\mathbf{Set}` assigns to each set $`X` a set $`F X` and to each function $`f:X\to Y` a function $`F f:F X\to F Y`, such that $`F(\mathrm{id}_X)=\mathrm{id}_{FX}` and $`F(g\circ f)=F g\circ F f`. The _expression functor_ is

$$`F_E X\;=\;\mathbb Z\;+\;V\;+\;X\times X\;+\;X\times X,`

where $`+` is tagged disjoint union. On arrows it acts by $`F_E f(\mathrm{in}_1 n)=\mathrm{in}_1 n`, $`F_E f(\mathrm{in}_2 x)=\mathrm{in}_2 x`, and applies $`f` to both components in the two product summands. An element of $`F_E X` is “one node whose children are labelled by elements of $`X`”.

*Definition 32.10 ($`F`-algebra; homomorphism; initial algebra).* For an endofunctor $`F`, an _$`F`-algebra_ is a pair $`(A,\alpha)` with $`\alpha:F A\to A`. A *homomorphism* $`\varphi:(A,\alpha)\to(B,\beta)` is a function $`\varphi:A\to B` such that

$$`\varphi\circ\alpha\;=\;\beta\circ F\varphi\qquad\text{(as maps } FA\to B).`

An $`F`-algebra $`(I,\mathrm{in})` is an *initial algebra* if for every $`F`-algebra $`(A,\alpha)` there exists exactly one homomorphism $`(\!|\alpha|\!):(I,\mathrm{in})\to(A,\alpha)`, the *catamorphism* or *fold*.

*Example 32.11 (Four operations are one algebra map).* An expression algebra in the sense of Definition 32.1 is the same as an $`F_E`-algebra. Given $`L,V_A,P,M`, form their _copairing_ $`[L,V_A,P,M]:F_E A\to A`, which applies $`L` on the first summand, $`V_A` on the second, and so on. Conversely, restricting $`\alpha` to each summand recovers the four operations. Unfolding the homomorphism square summand by summand gives exactly the four equations of Definition 32.6. The second summand, for example, gives $`\varphi(V_A x)=V_B x`, and the third gives $`\varphi(P_A(a,a'))=P_B(\varphi a,\varphi a')`.

Other familiar datatypes arise from other functors:

* $`F X=1+X` has the natural numbers with $`[\mathsf{zero},\mathsf{succ}]` as initial algebra. A fold out of it is iteration: $`h(0)=z`, $`h(k+1)=s(h(k))`.
* $`F X=1+\mathbb Z\times X` has the lists of integers with $`[\mathsf{nil},\mathsf{cons}]` as initial algebra, and its folds are `foldr`.

*Theorem 32.12 (Expression trees are the initial $`F_E`-algebra).* Let $`\mathrm{in}_E=[\operatorname{lit},\operatorname{var},\operatorname{add},\operatorname{sub}]:F_E E\to E`. Then $`(E,\mathrm{in}_E)` is an initial $`F_E`-algebra.

*Proof.* By Example 32.11, $`F_E`-algebras correspond to expression algebras, and the homomorphisms of the two notions are the same functions. Under this correspondence, the statement is exactly Corollary 32.7, which follows from Theorem 32.4. $`\square`

The same proof works for every _polynomial_ functor, that is, every finite sum of finite products of constant sets and copies of $`X`. The initial algebra is the set of finite trees whose nodes have the shapes listed by $`F`. Existence is structural recursion and uniqueness is structural induction.

*Lambek’s lemma: the initial algebra is a fixed point.* Intuitively, an expression tree _is_ one layer of the functor applied to trees. Splitting a tree into its root constructor and children loses nothing, and rebuilding it gives the original tree back. Initiality forces this to hold in general.

*Lemma 32.13 (Lambek).* If $`(I,\mathrm{in})` is an initial $`F`-algebra, then $`\mathrm{in}:F I\to I` is a bijection. Hence $`I\cong F I`.

*Proof strategy.* We want an inverse $`\mathrm{out}:I\to FI`. Initiality only lets us build maps _out of_ $`I` into algebras, so we turn $`FI` into an algebra and take the fold. Then we use uniqueness on homomorphisms $`I\to I` and apply the functor laws.

*Proof.*

1. $`(FI,F\,\mathrm{in})` is an $`F`-algebra, since $`F\,\mathrm{in}:F(FI)\to FI`. Let $`\mathrm{out}:I\to FI` be the unique homomorphism, so $`\mathrm{out}\circ\mathrm{in}=F\,\mathrm{in}\circ F\,\mathrm{out}`.
2. $`\mathrm{in}` is itself a homomorphism $`(FI,F\,\mathrm{in})\to(I,\mathrm{in})`, because the required square $`\mathrm{in}\circ F\,\mathrm{in}=\mathrm{in}\circ F\,\mathrm{in}` holds trivially.
3. Homomorphisms compose, so $`\mathrm{in}\circ\mathrm{out}:(I,\mathrm{in})\to(I,\mathrm{in})` is a homomorphism. So is $`\mathrm{id}_I`. By uniqueness of homomorphisms out of the initial algebra, $`\mathrm{in}\circ\mathrm{out}=\mathrm{id}_I`.
4. By step 1 and the functor laws, $`\mathrm{out}\circ\mathrm{in}=F\,\mathrm{in}\circ F\,\mathrm{out}=F(\mathrm{in}\circ\mathrm{out})=F(\mathrm{id}_I)=\mathrm{id}_{FI}`.
5. Steps 3 and 4 show that $`\mathrm{in}` and $`\mathrm{out}` are mutually inverse. $`\square`

:::disclosure
Lean 4 formalization · PLBook.Category.lambek

```signature
theorem PLBook.Category.lambek {F : Type u → Type u} [Functor F] [LawfulFunctor F]
    (I : PLBook.Category.FAlg F) (hI : PLBook.Category.IsInitial I) :
    ∃ out : I.carrier → F I.carrier,
      (∀ x, I.alg (out x) = x) ∧ (∀ y, out (I.alg y) = y)
```

In pure Lean 4 using `[LawfulFunctor F]`: construct `FI := ⟨F I.carrier, (I.alg <$> ·)⟩`, obtain `out` from `hI FI`, deduce `I.alg ∘ out = id` from `hI I` and `FAlg.isHom_comp`/`FAlg.isHom_id`, and rewrite `out (I.alg y)` via `comp_map` and `id_map`.

[View full proof in Algebra.lean](lean/Algebra.html#lambek)
:::

For expressions, $`\mathrm{out}` is pattern matching. It sends $`\operatorname{add}(e_1,e_2)` to $`\mathrm{in}_3(e_1,e_2)`.

*Connections: recursive types (Chapter 21) and least fixed points (Chapter 33).*

*Recursive types.* In [Chapter 21](chapter-21/index.html#ch21) an iso-recursive type $`\mu X.\,T` comes with two term formers, `fold` ($`T[\mu X.T/X]\to\mu X.T`) and `unfold` in the opposite direction, and the type system treats them as mutually inverse. Read through Lemma 32.13, these are $`\mathrm{in}` and $`\mathrm{out}`. A type such as $`\mathsf{List}=\mu X.\,\mathsf{Unit}+\mathsf{Int}\times X` names the initial algebra of $`F X=1+\mathbb Z\times X`, and its constructors $`\mathsf{nil},\mathsf{cons}` are $`\mathrm{in}` restricted to each summand.

The names clash. Chapter 21’s `fold` is the one-layer constructor $`\mathrm{in}`, while this chapter’s _fold_ is the whole-tree catamorphism $`(\!|\alpha|\!)`. The catamorphism is definable from Chapter 21’s primitives by general recursion: $`(\!|\alpha|\!)=\mathsf{fix}\,(\lambda h.\ \alpha\circ F h\circ\mathsf{unfold})`. Initiality is what guarantees that this recursion has exactly one solution and that the solution is total. With general recursion, as in PCF, the type $`\mu X.T` admits diverging and infinite values, and that guarantee fails. This is the gap [Chapter 33](chapter-33/index.html#ch33) addresses.

*Least fixed points.* For a polynomial functor the initial algebra is built by iteration from the empty set:

$$`E_0=\varnothing,\qquad E_{k+1}=F_E(E_k),\qquad E=\textstyle\bigcup_k E_k,`

where $`E_k` contains the trees of height less than $`k` (identified along the evident inclusions). This is the same pattern as the Kleene chain $`\bot\sqsubseteq f(\bot)\sqsubseteq f^2(\bot)\sqsubseteq\cdots` of [Chapter 8](chapter-08/index.html#ch08). Initiality is the set-level analogue of “least fixed point”. [Chapter 33](chapter-33/index.html#ch33) makes the analogy exact in complete partial orders.

*Table 32.2 (Initial algebra versus least fixed point).*

:::table +header
*
  * Aspect
  * Initial algebra (this chapter)
  * Least fixed point ([Ch. 8](chapter-08/index.html), [Ch. 33](chapter-33/index.html))
*
  * Ambient structure
  * Category $`\mathbf{Set}`, endofunctor $`F`
  * domain $`D`, continuous function $`f:D\to D`
*
  * Object characterized
  * $`(I,\mathrm{in})` with $`I\cong FI` (Lemma 32.13)
  * $`\mathrm{lfp}(f)`, with $`f(\mathrm{lfp}(f))=\mathrm{lfp}(f)`
*
  * “Least / initial” means
  * a unique homomorphism into every algebra
  * $`\mathrm{lfp}(f)\sqsubseteq d` for every $`d` with $`f(d)\sqsubseteq d`
*
  * Construction
  * $`\bigcup_k F^k(\varnothing)`
  * $`\bigsqcup_k f^k(\bot)`
*
  * Proof principle
  * uniqueness of fold / structural induction
  * Scott (fixed-point) induction
*
  * Handles non-termination?
  * No: all values are finite trees, all folds are total
  * Yes: $`\bot` represents divergence
:::

The concrete and categorical views of this chapter also deserve a side-by-side summary.

*Table 32.3 (Concrete versus categorical view of expression folds).*

:::table +header
*
  * Aspect
  * Concrete view (§§32.2–32.4)
  * Categorical view (§32.5)
*
  * Algebra
  * set with $`L,V_A,P,M`
  * $`\alpha:F_E A\to A`
*
  * Homomorphism
  * four preservation equations
  * one square $`\varphi\circ\alpha=\beta\circ F\varphi`
*
  * Main theorem
  * Theorem 32.4 ([`Fold.lean`](lean/Fold.html#uniqueFold))
  * Theorem 32.12 and Lemma 32.13 ([`Algebra.lean`](lean/Algebra.html#lambek))
*
  * Reach
  * one datatype
  * every polynomial functor (naturals, lists, trees, ADTs)
:::

# Scope, counterexamples, and the bridge to Chapter 33
%%%
tag := "ch32-s5"
%%%

Theorem 32.4 says nothing about structures that are not finite trees. Three counterexamples mark its limits.

*Example 32.14 (When initiality fails).*

1. *Cyclic objects.* Enlarge $`E` by an object $`q` with $`q=\operatorname{add}(q,q)`. The node-counting equations would require a natural number $`k=1+2k`, which does not exist. The existence half of the proof used the fact that every child is strictly smaller. Cyclic or infinite trees break that, and they are naturally described by _final coalgebras_, not initial algebras.
2. *Laws on the carrier.* If we quotient $`E` by $`\operatorname{add}(e_1,e_2)=\operatorname{add}(e_2,e_1)`, the leaf-word algebra no longer yields a well-defined fold, because `XN` $`\neq` `NX`. The tree algebra is initial precisely because it satisfies no laws.
3. *Non-polynomial functors.* The powerset functor $`\mathcal P` has no initial algebra. If $`(I,\mathrm{in})` were one, Lemma 32.13 would give a bijection $`I\cong\mathcal P(I)`, which contradicts Cantor’s theorem. A “datatype whose elements are sets of itself” therefore cannot exist as an inductive type.

The third counterexample has a counterpart in types. Recursion through the left of an arrow, as in $`\mu X.\,X\to\mathbb Z`, is not polynomial, and in $`\mathbf{Set}` it suffers the same cardinality problem. Untyped lambda calculus needs exactly such a “type”, $`D\cong D\to D`.

*Bridge to Chapter 33.* [Chapter 21](chapter-21/index.html#ch21)’s `fix` and PCF’s general recursion produce programs that may diverge. Their meanings cannot live in plain sets with total folds. [Chapter 33](chapter-33/index.html#ch33) moves to complete partial orders and continuous functions, where every continuous map has a least fixed point and Scott induction plays the role that the uniqueness of fold plays here. That move is what makes the denotational semantics of PCF ([Chapter 34](chapter-34/index.html)) and its computational adequacy proof ([Chapters 35–36](chapter-35/index.html)) possible.

# Exercises
%%%
tag := "ch32-s6"
number := false
%%%

*32.1.* Give the four operations for a fold that returns the set of variable names occurring in a tree.

*32.2.* Using Lemma 32.8, prove that for every state $`\sigma` and every $`e`, $`\llbracket e\rrbracket(\sigma)` equals the fold of $`e` into the fixed-state algebra of Example 32.2. Check that $`q\mapsto q(\sigma)` is a homomorphism.

*32.3.* Show that the node-counting equations have no solution on $`E\cup\{q\}`, where $`q=\operatorname{add}(q,q)`.

*32.4 (Simultaneous folds).* Let $`A,B` be expression algebras. Define operations on $`A\times B` so that one fold produces both original folds. Prove this using uniqueness. Explain why the argument fails if the product’s addition swaps its arguments in the second coordinate only.

*32.5.* For $`F X=1+X`, write the homomorphism square for $`(\mathbb N,[0,\mathsf{succ}])\to(A,[z,s])` and show that the fold is iteration. Then compute $`\mathrm{out}` of Lemma 32.13 explicitly.

*32.6.* Express `foldr` on integer lists as a catamorphism for $`F X=1+\mathbb Z\times X`, and state the fusion law (Lemma 32.8) for lists.

::::proofExercise
(a) Let $`g,h:E\to A` satisfy the same four constructor equations. At an addition node $`\operatorname{add}(e_1,e_2)`, use the two induction hypotheses to show $`g(\operatorname{add}(e_1,e_2))=h(\operatorname{add}(e_1,e_2))` (Theorem 32.4). (b) Prove step 3 of Lemma 32.13: that $`\mathrm{in}\circ\mathrm{out}` is an $`F`-algebra homomorphism $`(I,\mathrm{in})\to(I,\mathrm{in})`.

:::disclosure
Hint

For (a), start with the addition equation for $`g` and identify the two arguments to $`P`. For (b), compose the two squares $`\mathrm{out}\circ\mathrm{in}=F\,\mathrm{in}\circ F\,\mathrm{out}` and $`\mathrm{in}\circ F\,\mathrm{in}=\mathrm{in}\circ F\,\mathrm{in}`, using the functor composition law $`F(\mathrm{in}\circ\mathrm{out})=F\,\mathrm{in}\circ F\,\mathrm{out}`.
:::

:::disclosure
Proof outline

Part (a): chain $`g(\operatorname{add}(e_1,e_2))=P(g e_1,g e_2)=P(h e_1,h e_2)=h(\operatorname{add}(e_1,e_2))` (steps 4–6 of Theorem 32.4). Part (b): $`(\mathrm{in}\circ\mathrm{out})\circ\mathrm{in}=\mathrm{in}\circ(\mathrm{out}\circ\mathrm{in})=\mathrm{in}\circ(F\,\mathrm{in}\circ F\,\mathrm{out})=\mathrm{in}\circ F(\mathrm{in}\circ\mathrm{out})`, which is the homomorphism square for $`\mathrm{in}\circ\mathrm{out}:(I,\mathrm{in})\to(I,\mathrm{in})`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch32-s7"
number := false
%%%

*Definitions · 10 minutes.* Draw the tree for $`x+4`. Fill in Table 32.1 for all three algebras, then rewrite one row as a single map $`F_E A\to A` (Example 32.11).

*Joint proof · 30 minutes.* At the board, prove Theorem 32.4 (doing the addition case of uniqueness in full; the subtraction case is identical). Then prove Lemma 32.13 using only initiality—the one genuinely categorical proof in the chapter.

*Proof review · 20 minutes.* Run Lemma 32.8 on $`x-4` with $`\sigma(x)=3`. Discuss Example 32.14, especially the powerset argument, and relate $`\mathrm{in}/\mathrm{out}` to `fold`/`unfold` of [Chapter 21](chapter-21/index.html).

*Facilitator’s hint.* For uniqueness, keep the result set arbitrary and fix the competing function before starting the induction. Apply the competitor’s own equation first, and only then the child induction hypotheses. For Lambek’s lemma, insist on writing every square explicitly; skipping a square hides the only use of the functor laws.

# Solutions and Further Reading
%%%
tag := "ch32-s8"
number := false
%%%

*32.1.* Use subsets of $`V` as the carrier: $`L(n)=\varnothing`, $`V_A(x)=\{x\}`, and $`P=M=\cup`.

*32.2.* $`\mathrm{ev}_\sigma(q)=q(\sigma)` sends a constant function to its constant, a lookup to $`\sigma(x)`, and a pointwise sum to the sum of the values, so it is a homomorphism. Lemma 32.8 gives $`\mathrm{ev}_\sigma\circ\llbracket\cdot\rrbracket=h_\sigma`.

*32.3.* The value $`k` at $`q` would satisfy $`k=1+2k`, which no natural number does. Theorem 32.4 relied on the children of a finite tree having strictly smaller height.

*32.4.* Define $`L(n)=(L_A n,L_B n)`, $`V(x)=(V_A x,V_B x)`, $`P((a,b),(a',b'))=(P_A(a,a'),P_B(b,b'))`, and $`M` componentwise in the same order. Both projections are homomorphisms, so by Lemma 32.8 each projection of the product fold equals the corresponding component fold. With swapping, the second projection is a homomorphism only if $`P_B(b',b)=P_B(b,b')`. Take $`B` to be strings with concatenation and decimal literals: on $`1+2` the true fold gives `"12"` and the swapped component gives `"21"`.

*32.5.* The square says $`h(0)=z` and $`h(k+1)=s(h(k))`. The map $`\mathrm{out}` sends $`0\mapsto\mathrm{in}_1(\ast)` and $`k+1\mapsto\mathrm{in}_2(k)`, which is the predecessor with a zero test.

*32.6.* $`\mathrm{foldr}\ z\ c=(\!|[z,c]|\!)`. Fusion: if $`\varphi(z)=z'` and $`\varphi(c(n,a))=c'(n,\varphi a)`, then $`\varphi\circ\mathrm{foldr}\ z\ c=\mathrm{foldr}\ z'\ c'`.

*Compiler preview.* The expression compiler of [machine card B.6](machine-card/index.html#machine-b6) is a fold into lists of stack instructions. Leaves give $`[\mathsf{load}(x)]` and $`[\mathsf{push}(n)]`, and the root concatenates the children’s code and appends $`\mathsf{plus}`. [Appendix A.1](appendix-a1/index.html#app-a1-s1) proves it correct by comparing two folds through the uniqueness of Theorem 32.4.

*Further reading.* The organizer’s special lecture [S1 (initial algebras)](static/slides/s1/index.html#/15) presents the categorical formulation in slides. For compositional interpretation, see [Reynolds, §§1.1–1.2](https://www.cs.cmu.edu/~jcr/tpl-toc.html). Final coalgebras, the dual of this chapter that handles infinite and cyclic data, are an optional extension and are not needed later in the book.

# Sources and Formalization
%%%
tag := "ch32-notes"
number := false
%%%

The uniqueness and categorical arguments follow the organizer’s special lecture S1 on initial algebras. The four constructor equations are stated for the string names and expression trees of Leroy’s IMP. [Source and proof references](imp-card/index.html#imp-sources)

* *Theorem 32.4 (Existence and uniqueness of a fold).* Formulated in this book. Lean: [`PLBook.IMP.uniqueFold`](lean/Fold.html#uniqueFold) ([§32.3](chapter-32/index.html#ch32-s2); [IMP card references](imp-card/index.html#imp-sources)).
* *Corollary 32.5 (Denotation is a fold; compositionality).* Formulated in this book. Paper proof only ([§32.4](chapter-32/index.html#ch32-s3)).
* *Corollary 32.7 (The tree algebra is initial).* Formulated in this book. Paper proof only ([§32.4](chapter-32/index.html#ch32-s3)).
* *Lemma 32.8 (Fusion).* Formulated in this book. Lean: [`PLBook.IMP.foldFusion`](lean/Fold.html#foldFusion) ([§32.4](chapter-32/index.html#ch32-s3)).
* *Theorem 32.12 (Expression trees are the initial $`F_E`-algebra).* Formulated in this book. Paper proof only ([§32.5](chapter-32/index.html#ch32-s4)).
* *Lemma 32.13 (Lambek).* Standard categorical lemma (Lambek 1968). Lean: [`PLBook.Category.lambek`](lean/Algebra.html#lambek) ([§32.5](chapter-32/index.html#ch32-s4)).

Lean modules: [PLBook/IMP/Fold.lean](lean/Fold.html), [PLBook/Category/Algebra.lean](lean/Algebra.html).
