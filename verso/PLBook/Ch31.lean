import PLBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Binary Logical Relations and Representation Independence" =>
%%%
tag := "ch31"
file := "chapter-31"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF), directly following the unary logical relation and strong normalization of [Chapter 30](chapter-30/index.html) and building on the existential packages of [Chapter 26](chapter-26/index.html).

*Goal.* Lift a relation between two representations of an abstract type to every type, prove the fundamental theorem of this binary logical relation, and derive representation independence for counter clients.

*Next.* [Chapter 32](chapter-32/index.html) studies the uniqueness of fold over initial algebras, and [Chapters 33–36](chapter-33/index.html) replace sets by domains so that relations of this kind can handle recursion and connect meaning with evaluation.
:::

*Lean 4* · [CounterClients](lean/CounterClients.html), [TypedCounter](lean/TypedCounter.html) (all 3 numbered results checked: Lemma 31.3, Theorem 31.8, Corollary 31.9; see [Sources and Formalization](chapter-31/index.html#ch31-notes)).

[Chapter 26](chapter-26/index.html#ch26-s2) hid the representation of a counter behind the type $`\mathit{Counter}`. A second package of the same type can represent the count $`n` by a pair of numbers. A client unpacks either package without knowing which one it unpacked. The client of [Chapter 26, Example 26.8](chapter-26/index.html#ch26-s2) evaluates to $`\mathsf{succ}\ 0` with both packages. Does _every_ client give the same result with both?

Typing alone cannot answer. A package whose read operation always returns $`0` also has type $`\mathit{Counter}`, and the same client gives $`0` with it. So the answer depends on how the two packages behave, not only on their types. This chapter answers the question by choosing a relation between the two representations and checking it once per operation. The tool is a *binary logical relation*: the two-argument sibling of the unary predicate of [Chapter 30](chapter-30/index.html).

# Two counters and a relation
%%%
tag := "ch31-s1"
%%%

Try two states by hand. A `Nat` counter holds $`3` and a `Nat × Nat` counter holds $`(3,0)`. Both read as three because the pair counter reads only its first component. Tick once. The states are now $`4` and $`(4,1)`, and both read as four. Did the second component ever affect the answer?

*Motivation: two packages of one type.* [Chapter 26, §26.2](chapter-26/index.html#ch26-s2) defined the interface and the first package:

$$`T_{\mathrm c}=X\times((X\to X)\times(X\to\mathsf{Nat})),\qquad\mathit{Counter}=\{\exists X,T_{\mathrm c}\},\qquad\mathit{counter}=\{{*}\mathsf{Nat},v_0\}\ \mathsf{as}\ \mathit{Counter},`

where $`v_0=\{0,\{\mathit{inc},\mathit{read}\}\}`, $`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x` and $`\mathit{read}=\lambda x{:}\mathsf{Nat}.x`. The second package keeps the count in the first component of a pair. The second component also counts the increments, and no operation reads it:

$$`\mathit{inc}'=\lambda y{:}\mathsf{Nat}\times\mathsf{Nat}.\{\mathsf{succ}\ y.1,\ \mathsf{succ}\ y.2\},\qquad\mathit{read}'=\lambda y{:}\mathsf{Nat}\times\mathsf{Nat}.y.1,`

$$`v_0'=\{\{0,0\},\{\mathit{inc}',\mathit{read}'\}\},\qquad\mathit{counter}'=\{{*}\mathsf{Nat}\times\mathsf{Nat},v_0'\}\ \mathsf{as}\ \mathit{Counter}.`

The typing rules of [C.2–C.4](lambda-card/index.html#lambda-c2) give $`v_0'` the type $`[X\mapsto\mathsf{Nat}\times\mathsf{Nat}]T_{\mathrm c}`, so T-Pack ([C.7](lambda-card/index.html#lambda-c7)) gives $`\vdash\mathit{counter}':\mathit{Counter}`. The client $`\mathsf{let}\ \{X,c\}=\mathit{counter}'\ \mathsf{in}\ c.2.2\ (c.2.1\ c.1)` reaches $`\{\mathsf{succ}\ 0,\mathsf{succ}\ 0\}.1` and then the value $`\mathsf{succ}\ 0`, exactly as the Chapter 26 client does with $`\mathit{counter}`.

*Intuition: “represents the same count”.* Read Nat as the set $`\mathbb N` and pairs as ordered pairs. The _natural counter_ has the start value $`0\in\mathbb N`, the increment $`n\mapsto n+1` and the read operation $`n\mapsto n`. The _pair counter_ has the start value $`(0,0)\in\mathbb N\times\mathbb N`, the increment $`(a,b)\mapsto(a+1,b+1)` and the read operation $`(a,b)\mapsto a`. A number $`n` and a pair $`(a,b)` represent the same count when $`n=a`. Write

$$`n\approx(a,b)\iff n=a\qquad(n,a,b\in\mathbb N).`

So $`3\approx(3,3)` and also $`3\approx(3,0)`: the relation ignores the second component, which no operation reads. The start values are related, since $`0\approx(0,0)`. The two increments map related elements to related elements, and the two read operations give equal numbers on related elements. [§31.4](chapter-31/index.html#ch31-s4) checks these facts in detail.

Keep two columns in mind, one per implementation, with related elements on the same row:

*Table 31.1 (Side-by-side trace of the natural and pair counters).*

:::table +header
*
  * Natural counter
  * Pair counter
  * Related by $`\approx`?
*
  * $`0`
  * $`(0,0)`
  * yes
*
  * $`1` (after one tick)
  * $`(1,1)`
  * yes
*
  * read gives $`1`
  * read gives $`1`
  * equal numbers
:::

*Client trees: a first, term-free client language.* A client that only ticks and reads can be described without terms.

*Definition 31.1 (Client trees and counter observation).* A *client tree* records, at each node, whether the client returns the current count, ticks the counter and continues, or tests whether the count is zero:

$$`k ::= \mathsf{done}\mid\mathsf{adv}\ k\mid\mathsf{test}\ k\ k`

Let $`A` be a set with functions $`f:A\to A` (the increment) and $`g:A\to\mathbb N` (the read operation). The *counter observation* $`\mathrm{obs}(k,d)\in\mathbb N` of a tree $`k` from an element $`d\in A` is defined by structural recursion on $`k`:

$$`\begin{aligned}
\mathrm{obs}(\mathsf{done},d)&=g(d),\\
\mathrm{obs}(\mathsf{adv}\ k_1,d)&=\mathrm{obs}(k_1,f(d)),\\
\mathrm{obs}(\mathsf{test}\ k_1\ k_2,d)&=\mathrm{obs}(k_1,d)\text{ if }g(d)=0,\text{ and }\mathrm{obs}(k_2,d)\text{ otherwise.}
\end{aligned}`

For a second set $`A'` with $`f':A'\to A'` and $`g':A'\to\mathbb N`, write $`\mathrm{obs}'` for the observation built from $`f'` and $`g'`. An observation is a number the client can see, in the sense of program observation used for program equivalence in [Chapter 6](chapter-06/index.html#ch06-s1).

*Example 31.2 (A testing client).* Take $`k=\mathsf{test}\ (\mathsf{adv}\ \mathsf{done})\ \mathsf{done}` and the natural counter from $`0`. The reading $`g(0)` is $`0`, so

$$`\mathrm{obs}(k,0)=\mathrm{obs}(\mathsf{adv}\ \mathsf{done},0)=\mathrm{obs}(\mathsf{done},1)=1.`

For the pair counter from $`(0,0)`, the reading is $`0` as well, and $`\mathrm{obs}'(k,(0,0))=\mathrm{obs}'(\mathsf{adv}\ \mathsf{done},(0,0))=\mathrm{obs}'(\mathsf{done},(1,1))=1`.

*Lemma 31.3 (Client trees agree on related elements).* Let $`A,f,g` and $`A',f',g'` be as in Definition 31.1, and let $`R\subseteq A\times A'`. Suppose

* (a) for all $`d\in A` and $`d'\in A'`, if $`d\mathrel{R}d'` then $`f(d)\mathrel{R}f'(d')`;
* (b) for all $`d\in A` and $`d'\in A'`, if $`d\mathrel{R}d'` then $`g(d)=g'(d')`.

Then for every client tree $`k` and all $`d\in A`, $`d'\in A'` with $`d\mathrel{R}d'`, we have $`\mathrm{obs}(k,d)=\mathrm{obs}'(k,d')`.

*Proof strategy.* Induct on the structure of $`k`. The induction property must quantify over _all_ related pairs, not just the start values: in the case $`\mathsf{adv}\ k_1`, the subtree runs from the new pair $`(f(d),f'(d'))`. With the pair fixed in advance, the induction hypothesis would be about the wrong elements.

*Proof.* By structural induction on $`k`, with the induction property

$$`Q(k)\coloneqq\forall d\in A,\ \forall d'\in A',\ d\mathrel{R}d'\Rightarrow\mathrm{obs}(k,d)=\mathrm{obs}'(k,d').`

1. *Case $`\mathsf{done}`.* Fix $`d\mathrel{R}d'`. Both sides are $`g(d)` and $`g'(d')`, equal by (b).
2. *Case $`\mathsf{adv}\ k_1`*, with induction hypothesis $`Q(k_1)`. Fix $`d\mathrel{R}d'`. By (a), $`f(d)\mathrel{R}f'(d')`. Applying $`Q(k_1)` to this new pair gives $`\mathrm{obs}(k_1,f(d))=\mathrm{obs}'(k_1,f'(d'))`, which by Definition 31.1 is the claim.
3. *Case $`\mathsf{test}\ k_1\ k_2`*, with induction hypotheses $`Q(k_1)` and $`Q(k_2)`. Fix $`d\mathrel{R}d'`. By (b), $`g(d)=g'(d')`, so $`g(d)=0` exactly when $`g'(d')=0` and both sides select the same subtree $`k_i`. Applying $`Q(k_i)` to $`(d,d')` gives the claim. $`\square`

For the two counters, take $`R` to be $`\approx` and start from $`0\approx(0,0)`.

What if we choose the starting state later? Each tree $`k` now gives a function $`d\mapsto\mathrm{obs}(k,d)`. [Chapter 32](chapter-32/index.html#ch32-s0) calls this way of building a result from the children a fold.

In the Lean proof of Lemma 31.3, look for `induction k generalizing s t`. The words `generalizing s t` let us apply the induction hypothesis to the two new states after a tick.

:::disclosure
Lean 4 formalization · CounterClients.simulation

```lean
namespace CounterClients
inductive Client where
  | read
  | next (rest : Client)
  | branchZero (yes no : Client)

def observe {S : Type} (step : S → S) (readout : S → Nat) :
    Client → S → Nat
  | .read, s => readout s
  | .next k, s => observe step readout k (step s)
  | .branchZero yes no, s =>
    if readout s = 0 then observe step readout yes s
    else observe step readout no s

theorem simulation {S T : Type} (ss : S → S) (ts : T → T)
    (sr : S → Nat) (tr : T → Nat) (R : S → T → Prop)
    (stepEq : ∀ s t, R s t → R (ss s) (ts t))
    (readEq : ∀ s t, R s t → sr s = tr t)
    (k : Client) (s : S) (t : T) (h : R s t) :
    observe ss sr k s = observe ts tr k t := by
  induction k generalizing s t with
  | read => exact readEq s t h
  | next k ih => exact ih _ _ (stepEq s t h)
  | branchZero yes no ihYes ihNo =>
    simp only [observe, readEq s t h]
    split
    · exact ihYes _ _ h
    · exact ihNo _ _ h
end CounterClients
```

The constructors `read`, `next`, `branchZero` correspond to $`\mathsf{done}`, $`\mathsf{adv}`, $`\mathsf{test}`; a set is a Lean type and a relation is a two-argument predicate. Strategy: `induction k generalizing s t` matches the quantification of $`Q(k)` over all related pairs.

[View full proof in CounterClients](lean/CounterClients.html#simulation)
:::

# Meaning of types and terms
%%%
tag := "ch31-s2"
%%%

*Motivation: clients that pass operations around.* A client tree cannot hand an operation to a function. The following term does. Its variables $`\mathit{start}`, $`\mathit{tick}` and $`\mathit{get}` stand for the start value, the increment and the read operation. It passes the increment to a function that applies its argument twice:

$$`t_{\mathrm h}=\mathit{get}\ (u\ \mathit{tick}),\qquad u=\lambda h{:}X\to X.\,h\ (h\ \mathit{start}).`

The function $`u` receives an operation on the hidden type. Lemma 31.3 says nothing about it. To compare the results of such clients, we give each type a set and each typed term an element of that set.

*Definition 31.4 (Client fragment).* The types and terms of the *client fragment* are

$$`T ::= X\mid\mathsf{Nat}\mid T\to T\qquad\qquad t ::= x\mid\lambda x{:}T.t\mid t\ t`

Here $`X` is one fixed type variable. The typing judgment $`\Gamma\vdash t:T` is derived by T-Var, T-Abs and T-App of [C.3](lambda-card/index.html#lambda-c3), with contexts that bind term variables only. The type $`X` behaves like a base type; it stands for the abstract type in the body of an unpacking ([C.7](lambda-card/index.html#lambda-c7)). The *counter context* is

$$`\Gamma_{\mathrm{ctr}}=\mathit{start}{:}X,\ \mathit{tick}{:}X\to X,\ \mathit{get}{:}X\to\mathsf{Nat}.`

A *client body* is a term $`t` with $`\Gamma_{\mathrm{ctr}}\vdash t:T` for some type $`T` of the fragment.

A client $`\mathsf{let}\ \{X,c\}=p\ \mathsf{in}\ t_2` of [Chapter 26](chapter-26/index.html#ch26-s2) uses the package through $`c.1`, $`c.2.1` and $`c.2.2`. If $`t_2` uses $`c` only in these three forms and lies otherwise in the fragment, replacing them by $`\mathit{start}`, $`\mathit{tick}` and $`\mathit{get}` gives a client body. The Chapter 26 body $`c.2.2\ (c.2.1\ c.1)` becomes $`\mathit{get}\ (\mathit{tick}\ \mathit{start})`.

For example, $`\Gamma_{\mathrm{ctr}}\vdash t_{\mathrm h}:\mathsf{Nat}`. T-Var and T-App twice give $`\Gamma_{\mathrm{ctr}},h{:}X\to X\vdash h\ (h\ \mathit{start}):X`. T-Abs gives $`\Gamma_{\mathrm{ctr}}\vdash u:(X\to X)\to X`. T-App with $`\mathit{tick}:X\to X` gives $`u\ \mathit{tick}:X`, and T-App with $`\mathit{get}:X\to\mathsf{Nat}` gives Nat.

*Definition 31.5 (Meaning of types and terms).* Let $`A` be a set, the meaning of $`X`. The *meaning* of a type is a set:

$$`\llbracket X\rrbracket_A=A,\qquad\llbracket\mathsf{Nat}\rrbracket_A=\mathbb N,\qquad\llbracket T_1\to T_2\rrbracket_A=\text{the set of all functions from }\llbracket T_1\rrbracket_A\text{ to }\llbracket T_2\rrbracket_A.`

An *environment* for a context $`\Gamma` at $`A` is a function $`\rho` on $`\mathrm{dom}(\Gamma)` with $`\rho(x)\in\llbracket T\rrbracket_A` for each binding $`x{:}T` of $`\Gamma`. The environment $`\rho[x\mapsto d]` maps $`x` to $`d` and agrees with $`\rho` at every other variable. For a derivation of $`\Gamma\vdash t:T` and an environment $`\rho` for $`\Gamma` at $`A`, the *meaning* $`\llbracket t\rrbracket_A\rho\in\llbracket T\rrbracket_A` is defined by recursion on the derivation:

$$`\begin{aligned}
\llbracket x\rrbracket_A\rho&=\rho(x)&&\textsf{T-Var}\\
\llbracket\lambda x{:}T_1.t_2\rrbracket_A\rho&=\text{the function }d\mapsto\llbracket t_2\rrbracket_A(\rho[x\mapsto d])\text{ on }\llbracket T_1\rrbracket_A&&\textsf{T-Abs}\\
\llbracket t_1\ t_2\rrbracket_A\rho&=(\llbracket t_1\rrbracket_A\rho)(\llbracket t_2\rrbracket_A\rho)&&\textsf{T-App}
\end{aligned}`

Each clause gives an element of the right set. At T-Var, the binding $`x{:}T` gives $`\rho(x)\in\llbracket T\rrbracket_A`. At T-Abs, $`\rho[x\mapsto d]` is an environment for $`\Gamma,x{:}T_1` for each $`d\in\llbracket T_1\rrbracket_A`, since $`x\notin\mathrm{dom}(\Gamma)` ([C.3](lambda-card/index.html#lambda-c3)), so the body has a meaning in $`\llbracket T_2\rrbracket_A`. At T-App, the operator means a function from $`\llbracket T_{11}\rrbracket_A` to $`\llbracket T_{12}\rrbracket_A` and the operand an element of $`\llbracket T_{11}\rrbracket_A`. Every function counts and the fragment has no recursion, so every typed term has a meaning. The meaning does not evaluate the term; it reads the term as a description of an element of a set—a small instance of denotational semantics in the sense of [Chapter 9](chapter-09/index.html#ch09).

*Example 31.6 (Meaning of $`t_{\mathrm h}` in both counters).* The two counters give two environments for $`\Gamma_{\mathrm{ctr}}`, one at $`\mathbb N` and one at $`\mathbb N\times\mathbb N`:

$$`\rho_{\mathrm N}:\quad\mathit{start}\mapsto 0,\quad\mathit{tick}\mapsto(n\mapsto n+1),\quad\mathit{get}\mapsto(n\mapsto n),`

$$`\rho_{\mathrm P}:\quad\mathit{start}\mapsto(0,0),\quad\mathit{tick}\mapsto((a,b)\mapsto(a+1,b+1)),\quad\mathit{get}\mapsto((a,b)\mapsto a).`

In $`\rho_{\mathrm N}[h\mapsto\varphi]`, the body $`h\ (h\ \mathit{start})` means $`\varphi(\varphi(0))`. So $`\llbracket u\rrbracket_{\mathbb N}\rho_{\mathrm N}` is the function $`\varphi\mapsto\varphi(\varphi(0))`. Applied to $`n\mapsto n+1` it gives $`2`, and the read gives $`\llbracket t_{\mathrm h}\rrbracket_{\mathbb N}\rho_{\mathrm N}=2`. Likewise $`\llbracket u\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}` is $`\varphi'\mapsto\varphi'(\varphi'((0,0)))`; applied to the increment it gives $`(2,2)`, and the read gives $`\llbracket t_{\mathrm h}\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}=2`.

The two meanings of $`u` are functions on _different_ sets, so they cannot be equal. Yet $`t_{\mathrm h}` yields the same number. The next section names the correspondence between the two meanings of $`u`.

# The logical relation and the fundamental theorem
%%%
tag := "ch31-s3"
%%%

Fix two sets $`A,A'` and a relation $`R\subseteq A\times A'`. In the running example, $`A=\mathbb N`, $`A'=\mathbb N\times\mathbb N` and $`R` is $`\approx`.

*Definition 31.7 (Binary logical relation).* For each type $`T` of the fragment, a relation $`R_T\subseteq\llbracket T\rrbracket_A\times\llbracket T\rrbracket_{A'}` is defined by recursion on $`T`:

$$`R_X=R,\qquad R_{\mathsf{Nat}}=\{(n,n)\mid n\in\mathbb N\},`

$$`\varphi\mathrel{R_{T_1\to T_2}}\varphi'\iff\text{for all }d\in\llbracket T_1\rrbracket_A\text{ and }d'\in\llbracket T_1\rrbracket_{A'},\ d\mathrel{R_{T_1}}d'\Rightarrow\varphi(d)\mathrel{R_{T_2}}\varphi'(d').`

The family $`(R_T)_T` is the *logical relation* built from $`R`. Environments $`\rho` for $`\Gamma` at $`A` and $`\rho'` for $`\Gamma` at $`A'` are *related environments*, written $`\rho\mathrel{R_\Gamma}\rho'`, if $`\rho(x)\mathrel{R_T}\rho'(x)` for every binding $`x{:}T` of $`\Gamma`.

At $`X` the logical relation is the chosen relation. At Nat it is equality, because a number is what a client observes. At an arrow type it says that related arguments give related results. The arrow clause uses only $`R_{T_1}` and $`R_{T_2}` at smaller types, so the recursion on $`T` is well founded—exactly as for the unary predicate of [Chapter 30](chapter-30/index.html#ch30-s3).

Take $`R` to be $`\approx` and write $`\approx_T` for $`R_T`. Unfolding the arrow clause, $`\rho_{\mathrm N}(\mathit{tick})\approx_{X\to X}\rho_{\mathrm P}(\mathit{tick})` says that the two increments map related elements to related elements, and $`\rho_{\mathrm N}(\mathit{get})\approx_{X\to\mathsf{Nat}}\rho_{\mathrm P}(\mathit{get})` says that the two reads give equal numbers on related elements. These are hypotheses (a) and (b) of Lemma 31.3. So $`\rho_{\mathrm N}\approx_{\Gamma_{\mathrm{ctr}}}\rho_{\mathrm P}` says: the start values are related, and (a) and (b) hold.

*Unary versus binary logical relations.* The relation of Definition 31.7 has the same two-layer shape as the reducibility predicate of [Chapter 30](chapter-30/index.html#ch30-s3). Table 31.2 records what changes when one term becomes two interpretations.

*Table 31.2 (Unary versus binary logical relations).*

:::table +header
*
  * Axis
  * Unary logical relation ([Chapter 30](chapter-30/index.html))
  * Binary logical relation (this chapter)
*
  * Arity
  * a predicate on _one_ term of type $`T`
  * a relation between _two_ meanings of type $`T`
*
  * Objects related
  * open or closed terms under full β-reduction $`\leadsto`
  * meanings $`\llbracket t\rrbracket_A\rho` and $`\llbracket t\rrbracket_{A'}\rho'` in two set interpretations
*
  * Base clause
  * $`R_{\mathsf B}=\mathrm{SN}` (every reduction path is finite)
  * $`X`: the chosen relation $`R`; Nat: equality
*
  * Arrow clause
  * $`t\in R_{T_1\to T_2}\iff\forall u\in R_{T_1}.\ t\,u\in R_{T_2}` (implying $`t\in\mathrm{SN}` via CR1)
  * related arguments give related results
*
  * Environments / substitutions
  * reducible substitutions $`\gamma\models\Gamma` (terms in $`R_{T_i}`)
  * related environments $`\rho\mathrel{R_\Gamma}\rho'`
*
  * Fundamental result
  * every well-typed term under $`\gamma\models\Gamma` lies in $`R_T` ([Lemma 30.13](chapter-30/index.html#ch30-s5))
  * every well-typed term is related to itself (Theorem 31.8)
*
  * Target property
  * strong normalization of STLC ([Theorem 30.14](chapter-30/index.html#ch30-s5))
  * representation independence (Corollary 31.9)
*
  * Why plain induction fails
  * $`f\in\mathrm{SN}` says nothing about calling $`f`
  * equality is meaningless between different sets $`A`, $`A'`
:::

Both proofs test a function on arguments satisfying the hypothesis, and both must strengthen the induction property to quantify over environments or substitutions.

*Theorem 31.8 (Fundamental theorem).* For all sets $`A,A'`, every relation $`R\subseteq A\times A'`, every derivation of $`\Gamma\vdash t:T` in the client fragment, and all environments $`\rho` for $`\Gamma` at $`A` and $`\rho'` for $`\Gamma` at $`A'`: if $`\rho\mathrel{R_\Gamma}\rho'`, then $`\llbracket t\rrbracket_A\rho\mathrel{R_T}\llbracket t\rrbracket_{A'}\rho'`.

*Proof strategy.* Fix $`A`, $`A'` and $`R`, and use induction on derivations (not on $`t` or $`T`): the meaning of Definition 31.5 is defined by recursion on derivations, so its clauses match the cases. The property must quantify over all related environments, because the abstraction case applies the induction hypothesis to two _extended_ environments $`\rho[x\mapsto d]` and $`\rho'[x\mapsto d']`, not to the original ones. This is the same generalization as in Lemma 31.3 (case $`\mathsf{adv}`), [Chapter 30, Lemma 30.13](chapter-30/index.html#ch30-s5), and [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2).

*Proof.* We prove $`P(D)` for every derivation $`D` by induction on derivations, with

$$`P(D)\coloneqq\forall\rho,\rho',\ \rho\mathrel{R_\Gamma}\rho'\Rightarrow\llbracket t\rrbracket_A\rho\mathrel{R_T}\llbracket t\rrbracket_{A'}\rho',`

where $`\Gamma,t,T` are read from the conclusion $`\Gamma\vdash t:T` of $`D`, and $`\rho,\rho'` range over environments for $`\Gamma` at $`A` and at $`A'`.

*Case T-Var.* Then $`t=x` with $`x{:}T` in $`\Gamma`.

1. Fix $`\rho\mathrel{R_\Gamma}\rho'`.
2. By Definition 31.5 the two meanings are $`\rho(x)` and $`\rho'(x)`.
3. By Definition 31.7 of related environments, $`\rho(x)\mathrel{R_T}\rho'(x)`.

*Case T-App.* Then $`t=t_1\ t_2`, $`T=T_{12}`, and the premises are $`D_1:\Gamma\vdash t_1:T_{11}\to T_{12}` and $`D_2:\Gamma\vdash t_2:T_{11}`, with induction hypotheses

$$`\begin{aligned}
P(D_1)&:\quad\forall\rho,\rho',\ \rho\mathrel{R_\Gamma}\rho'\Rightarrow\llbracket t_1\rrbracket_A\rho\mathrel{R_{T_{11}\to T_{12}}}\llbracket t_1\rrbracket_{A'}\rho',\\
P(D_2)&:\quad\forall\rho,\rho',\ \rho\mathrel{R_\Gamma}\rho'\Rightarrow\llbracket t_2\rrbracket_A\rho\mathrel{R_{T_{11}}}\llbracket t_2\rrbracket_{A'}\rho'.
\end{aligned}`

1. Fix $`\rho\mathrel{R_\Gamma}\rho'`.
2. $`P(D_1)` relates the two meanings of $`t_1` at $`T_{11}\to T_{12}`; $`P(D_2)` relates the two meanings of $`t_2` at $`T_{11}`.
3. The arrow clause of Definition 31.7, applied to the pair from step 2, gives $`(\llbracket t_1\rrbracket_A\rho)(\llbracket t_2\rrbracket_A\rho)\mathrel{R_{T_{12}}}(\llbracket t_1\rrbracket_{A'}\rho')(\llbracket t_2\rrbracket_{A'}\rho')`.
4. By Definition 31.5 these are the two meanings of $`t_1\ t_2`.

*Case T-Abs.* Then $`t=\lambda x{:}T_1.t_2`, $`T=T_1\to T_2`, and the premise is $`D_2:\Gamma,x{:}T_1\vdash t_2:T_2`, with induction hypothesis

$$`P(D_2):\quad\forall\eta,\eta',\ \eta\mathrel{R_{\Gamma,x:T_1}}\eta'\Rightarrow\llbracket t_2\rrbracket_A\eta\mathrel{R_{T_2}}\llbracket t_2\rrbracket_{A'}\eta'.`

1. Fix $`\rho\mathrel{R_\Gamma}\rho'`. By the arrow clause we must show: for all $`d\in\llbracket T_1\rrbracket_A` and $`d'\in\llbracket T_1\rrbracket_{A'}` with $`d\mathrel{R_{T_1}}d'`, we have $`\llbracket t_2\rrbracket_A(\rho[x\mapsto d])\mathrel{R_{T_2}}\llbracket t_2\rrbracket_{A'}(\rho'[x\mapsto d'])`. Fix such $`d` and $`d'`.
2. The extended environments are related at $`\Gamma,x{:}T_1`. At $`x` they give $`d` and $`d'`, related at $`T_1`. At each binding $`y{:}S` of $`\Gamma` they give $`\rho(y)` and $`\rho'(y)`, because $`y\neq x`, and these are related at $`S` because $`\rho\mathrel{R_\Gamma}\rho'`.
3. Applying $`P(D_2)` with $`\eta=\rho[x\mapsto d]` and $`\eta'=\rho'[x\mapsto d']` gives the claim of step 1. $`\square`

In `TypedCounter.fundamental`, the line `apply ih (extend ρ x) (extend η y)` is step 3 of the abstraction case of Theorem 31.8. The induction hypothesis for the body takes both extended environments.

:::disclosure
Lean 4 formalization · TypedCounter.fundamental

```lean
namespace TypedCounter

inductive Ty where
  | rep | nat | arr (a b : Ty)

def Val (S : Type) : Ty → Type
  | .rep => S
  | .nat => Nat
  | .arr a b => Val S a → Val S b

def Rel {S T : Type} (R : S → T → Prop) :
    (a : Ty) → Val S a → Val T a → Prop
  | .rep => R
  | .nat => Eq
  | .arr a b => fun f g =>
      ∀ x y, Rel R a x y → Rel R b (f x) (g y)

inductive Var : List Ty → Ty → Type where
  | here : Var (a :: Γ) a
  | there : Var Γ a → Var (b :: Γ) a

inductive Term : List Ty → Ty → Type where
  | var : Var Γ a → Term Γ a
  | lam : Term (a :: Γ) b → Term Γ (.arr a b)
  | app : Term Γ (.arr a b) → Term Γ a → Term Γ b

abbrev Env (S : Type) (Γ : List Ty) :=
  ∀ {a}, Var Γ a → Val S a

def extend (ρ : Env S Γ) (x : Val S a) : Env S (a :: Γ)
  | _, .here => x
  | _, .there i => ρ i

def denote {S : Type} : Term Γ a → Env S Γ → Val S a
  | .var i, ρ => ρ i
  | .lam body, ρ => fun x => denote body (extend ρ x)
  | .app f u, ρ => denote f ρ (denote u ρ)

def EnvRel (R : S → T → Prop) (ρ : Env S Γ) (η : Env T Γ) :=
  ∀ {a} (i : Var Γ a), Rel R a (ρ i) (η i)

theorem fundamental (R : S → T → Prop) (e : Term Γ a)
    (ρ : Env S Γ) (η : Env T Γ) (h : EnvRel R ρ η) :
    Rel R a (denote e ρ) (denote e η) := by
  induction e with
  | var i => exact h i
  | app f u ihf ihu => exact ihf ρ η h _ _ (ihu ρ η h)
  | lam body ih =>
    intro x y hxy
    apply ih (extend ρ x) (extend η y)
    intro t i
    cases i with
    | here => exact hxy
    | there j => exact h j

end TypedCounter
```

A typing derivation is represented directly as a `Term` indexed by its context and type; variables are positions counted from the most recent binding, so names play no role. `Val`, `Rel`, `extend`, `denote` and `EnvRel` follow Definitions 31.5 and 31.7. Strategy: induction on the intrinsically typed term; the `lam` case applies the induction hypothesis to `extend ρ x` and `extend η y`, mirroring step 3 of the abstraction case.

[View full proof in TypedCounter](lean/TypedCounter.html#fundamental)
:::

# Representation independence
%%%
tag := "ch31-s4"
%%%

Two implementations of an abstract type enjoy *representation independence* when every client gives the same observable result with either of them. Here an implementation of the counter is an environment for $`\Gamma_{\mathrm{ctr}}`, and the observable result of a client body of type Nat is its meaning, a number.

*Corollary 31.9 (Representation independence).* Let $`\rho` and $`\rho'` be environments for $`\Gamma_{\mathrm{ctr}}` at sets $`A` and $`A'`, and let $`R\subseteq A\times A'`. Suppose

* (i) $`\rho(\mathit{start})\mathrel{R}\rho'(\mathit{start})`;
* (ii) for all $`d\in A` and $`d'\in A'` with $`d\mathrel{R}d'`: $`\rho(\mathit{tick})(d)\mathrel{R}\rho'(\mathit{tick})(d')`;
* (iii) for all $`d\in A` and $`d'\in A'` with $`d\mathrel{R}d'`: $`\rho(\mathit{get})(d)=\rho'(\mathit{get})(d')`.

Then $`\llbracket t\rrbracket_A\rho=\llbracket t\rrbracket_{A'}\rho'` for every client body $`t` with $`\Gamma_{\mathrm{ctr}}\vdash t:\mathsf{Nat}`. Moreover, (i)–(iii) hold for $`\rho_{\mathrm N}`, $`\rho_{\mathrm P}` and $`\approx`.

*Proof strategy.* Unfold $`\rho\mathrel{R_{\Gamma_{\mathrm{ctr}}}}\rho'` through Definition 31.7: it is literally (i)–(iii). Then apply Theorem 31.8 at type Nat, where the relation is equality. The remaining work is to check (i)–(iii) for the two concrete counters; the only nontrivial one is the increment.

*Proof.*

1. By Definition 31.7, $`\rho\mathrel{R_{\Gamma_{\mathrm{ctr}}}}\rho'` requires $`\rho(\mathit{start})\mathrel{R_X}\rho'(\mathit{start})`, $`\rho(\mathit{tick})\mathrel{R_{X\to X}}\rho'(\mathit{tick})` and $`\rho(\mathit{get})\mathrel{R_{X\to\mathsf{Nat}}}\rho'(\mathit{get})`.
2. Since $`R_X=R` and $`R_{\mathsf{Nat}}` is equality, the arrow clause turns these three requirements into (i), (ii) and (iii). So $`\rho\mathrel{R_{\Gamma_{\mathrm{ctr}}}}\rho'`.
3. Theorem 31.8 with $`\Gamma=\Gamma_{\mathrm{ctr}}` and $`T=\mathsf{Nat}` gives $`\llbracket t\rrbracket_A\rho\mathrel{R_{\mathsf{Nat}}}\llbracket t\rrbracket_{A'}\rho'`, which is the claimed equality.

It remains to check (i)–(iii) for $`\rho_{\mathrm N}`, $`\rho_{\mathrm P}` and $`\approx`.

*The increment (ii).* We show $`\rho_{\mathrm N}(\mathit{tick})\approx_{X\to X}\rho_{\mathrm P}(\mathit{tick})`.

4. Here $`A=\mathbb N` and $`A'=\mathbb N\times\mathbb N`. Fix $`n\in\mathbb N` and $`(a,b)\in\mathbb N\times\mathbb N` with $`n\approx(a,b)`. By the definition of $`\approx`, $`n=a`.
5. By the definitions of $`\rho_{\mathrm N}` and $`\rho_{\mathrm P}`, $`\rho_{\mathrm N}(\mathit{tick})(n)=n+1` and $`\rho_{\mathrm P}(\mathit{tick})(a,b)=(a+1,b+1)`.
6. By the definition of $`\approx`, $`n+1\approx(a+1,b+1)` holds if and only if $`n+1=a+1`.
7. From $`n=a` in step 4, $`n+1=a+1`. So $`n+1\approx(a+1,b+1)`.
8. The numbers $`n,a,b` were arbitrary, so (ii) holds.

*The start value (i).* $`0\approx(0,0)` holds because $`0=0`.

*The read operation (iii).* Fix $`n\approx(a,b)`, so $`n=a`. Then $`\rho_{\mathrm N}(\mathit{get})(n)=n` and $`\rho_{\mathrm P}(\mathit{get})(a,b)=a`, which are equal. $`\square`

Why does `repIndep` end with just `fundamental R e ρ η h`? In Corollary 31.9 the client returns a natural number, so the relation at the result type is already equality.

:::disclosure
Lean 4 formalization · TypedCounter.repIndep and natPair\_envRel

```lean
namespace TypedCounter

def ctr : List Ty := [.arr .rep .nat, .arr .rep .rep, .rep]

theorem repIndep (R : S → T → Prop) (e : Term ctr .nat)
    (ρ : Env S ctr) (η : Env T ctr) (h : EnvRel R ρ η) :
    denote e ρ = denote e η :=
  fundamental R e ρ η h

def mkCounterEnv {S : Type} (start : S)
    (tick : S → S) (get : S → Nat) : Env S ctr
  | _, .here => get
  | _, .there .here => tick
  | _, .there (.there .here) => start

def natCounterEnv : Env Nat ctr :=
  mkCounterEnv 0 (fun n => n + 1) (fun n => n)

def pairCounterEnv : Env (Nat × Nat) ctr :=
  mkCounterEnv (0, 0) (fun p => (p.1 + 1, p.2 + 1))
    (fun p => p.1)

theorem natPair_envRel :
    EnvRel (fun (n : Nat) (p : Nat × Nat) => n = p.1)
      natCounterEnv pairCounterEnv := by
  intro a i
  cases i with
  | here =>
    intro n p h
    exact h
  | there j =>
    cases j with
    | here =>
      intro n p h
      exact congrArg (· + 1) h
    | there k =>
      cases k with
      | here => rfl
      | there m => cases m

theorem natPair_repIndep (e : Term ctr .nat) :
    denote e natCounterEnv = denote e pairCounterEnv :=
  repIndep _ e natCounterEnv pairCounterEnv natPair_envRel

end TypedCounter
```

`ctr` encodes $`\Gamma_{\mathrm{ctr}}` with `get`, `tick`, `start` in reverse binding order. `repIndep` instantiates `fundamental` at `.nat` (where `Rel R .nat` is `Eq`), and `natPair_envRel` verifies (iii), (ii) and (i) by case analysis on the three context variables.

[`repIndep`](lean/TypedCounter.html#repIndep) · [`natPair_envRel`](lean/TypedCounter.html#natPair_envRel)
:::

For $`t_{\mathrm h}`, Corollary 31.9 gives $`\llbracket t_{\mathrm h}\rrbracket_{\mathbb N}\rho_{\mathrm N}=\llbracket t_{\mathrm h}\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}` without computing either side; Example 31.6 computed $`2` for both. Inside the proof, Theorem 31.8 relates the two meanings of $`u` at $`(X\to X)\to X`: the functions $`\varphi\mapsto\varphi(\varphi(0))` and $`\varphi'\mapsto\varphi'(\varphi'((0,0)))` map related increments to related elements (Exercise 31.1).

*Scope, counterexamples and the bridge onward.* The quantifier over clients in Corollary 31.9 ranges over the typed fragment of Definition 31.4. Within it, a client may manipulate the hidden type through the supplied operations, and even pass them to higher-order functions. At the hidden type $`X` the two representations need only be related; at the observable type Nat the relation is equality.

*Example 31.10 (Four limits of Corollary 31.9).*

1. *The result type matters.* The client body $`\mathit{start}` has type $`X`. Theorem 31.8 gives only $`0\approx(0,0)`, and the two meanings—a number and a pair—differ. The escape condition of [Chapter 26](chapter-26/index.html#ch26) rejects every client whose result type mentions $`X`. For a type $`T` without $`X`, the relation $`R_T` is equality (Exercise 31.3), so every client body whose type satisfies the escape condition has equal meanings in related environments.
2. *Meanings, not evaluations.* The corollary compares meanings. To conclude that every client _evaluates_ to the same value with $`\mathit{counter}` and $`\mathit{counter}'`, we also need that evaluation computes meaning. [Chapters 35–36](chapter-35/index.html) prove such a theorem, computational adequacy, for PCF. For the Chapter 26 client the two agree: it evaluates to $`\mathsf{succ}\ 0` with both packages, and its body $`\mathit{get}\ (\mathit{tick}\ \mathit{start})` means $`1` in both environments.
3. *The fragment is small.* Numbers and pairs each add cases to the proof of Theorem 31.8 (Exercises 31.3 and 31.4). Recursion needs the domains of [Chapters 33–34](chapter-33/index.html): with $`\mathsf{fix}` ([Chapter 21](chapter-21/index.html#ch21)), terms may diverge and “the set of all functions” no longer gives every term a meaning. Type abstraction needs relational interpretations of quantified types (see Further Reading).
4. *The relation must be found.* Theorem 31.8 holds for every $`R`, but the corollary needs an $`R` satisfying (i)–(iii). If some client body of type Nat has different meanings in $`\rho` and $`\rho'`, no such relation exists: take $`\rho_{\mathrm Z}` equal to $`\rho_{\mathrm P}` except that $`\mathit{get}` is constantly $`0`; then $`\mathit{get}\ (\mathit{tick}\ \mathit{start})` means $`1` versus $`0` (Exercise 31.2).

*Bridge to Chapter 32.* The relation $`R_T` was defined by recursion on types, and Lemma 31.3 was proved by structural induction on client trees whose observation is a fold. [Chapter 32](chapter-32/index.html#ch32) makes this second pattern precise: client trees, expressions and their observations are instances of initial algebras, and “every algebra homomorphism out of an initial algebra is unique” explains why structural recursion like $`\mathrm{obs}` is well defined. [Chapters 33–36](chapter-33/index.html) then return to logical relations, now between domain elements and closed PCF terms, to prove computational adequacy—the missing link of limit 2 above.

# Exercises
%%%
tag := "ch31-s5"
number := false
%%%

*31.1.* Let $`u=\lambda h{:}X\to X.\,h\ (h\ \mathit{start})`. (a) Show directly from Definition 31.7 that $`\llbracket u\rrbracket_{\mathbb N}\rho_{\mathrm N}\approx_{(X\to X)\to X}\llbracket u\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}`. (b) What does Theorem 31.8 give for the client body $`\mathit{tick}\ \mathit{start}`? Is it an equality?

*31.2.* Let $`\rho_{\mathrm Z}` agree with $`\rho_{\mathrm P}` except that $`\rho_{\mathrm Z}(\mathit{get})` is the constant function $`(a,b)\mapsto 0`. (a) Find a client body of type Nat whose meanings in $`\rho_{\mathrm N}` and $`\rho_{\mathrm Z}` differ. (b) Conclude that no relation $`R\subseteq\mathbb N\times(\mathbb N\times\mathbb N)` satisfies (i)–(iii) of Corollary 31.9 for $`\rho_{\mathrm N}` and $`\rho_{\mathrm Z}`. (c) For $`R` equal to $`\approx`, which condition fails, and at which pair?

*31.3.* (a) Show by induction on $`T`: if $`X` does not occur in $`T`, then $`\llbracket T\rrbracket_A=\llbracket T\rrbracket_{A'}` and $`R_T` is equality on this set. (b) Add the constant $`0` and the form $`\mathsf{succ}\ t` of [C.2](lambda-card/index.html#lambda-c2) to the fragment, with rules T-Zero and T-Succ and meanings $`\llbracket 0\rrbracket_A\rho=0` and $`\llbracket\mathsf{succ}\ t_1\rrbracket_A\rho=\llbracket t_1\rrbracket_A\rho+1`. Prove the two new cases of Theorem 31.8.

*31.4.* Add the product type $`T\times T`, pairs and projections of [C.4](lambda-card/index.html#lambda-c4) to the fragment, with $`\llbracket T_1\times T_2\rrbracket_A=\llbracket T_1\rrbracket_A\times\llbracket T_2\rrbracket_A`. Give the clause for $`R_{T_1\times T_2}` and prove the cases T-Pair and T-Proj1. Then show that the two packages of §31.1 give related environments for the context $`c{:}T_{\mathrm c}`.

*31.5 (Unary versus binary).* Take $`A'=A` and let $`R` be the equality relation on $`A`. (a) Show by structural induction on $`T` that $`R_T` is the equality relation on $`\llbracket T\rrbracket_A` (for every $`\varphi,\varphi'\in\llbracket T\rrbracket_A`, $`\varphi\mathrel{R_T}\varphi'` if and only if $`\varphi=\varphi'`). (b) Compare with the unary predicate of [Chapter 30](chapter-30/index.html): given a unary predicate $`S_T` on $`\llbracket T\rrbracket_A`, which binary relation on $`\llbracket T\rrbracket_A\times\llbracket T\rrbracket_A` encodes membership in $`S_T`?

*Further problem.* A third package of type $`\mathit{Counter}` has representation Nat, start value $`\mathsf{succ}\ 0`, increment $`\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x` and read operation $`\lambda x{:}\mathsf{Nat}.\mathsf{pred}\ x`. As sets: start value $`1`, increment $`m\mapsto m+1`, read $`m\mapsto m-1` for $`m\geq 1` and $`0\mapsto 0`. Find a relation between the natural counter and this counter that satisfies (i)–(iii), and conclude for client trees and client bodies. Is equality on $`\mathbb N` such a relation?

::::proofExercise
The counter (§31.4). Write the two implementations as environments $`\rho_{\mathrm N}` (representation $`\mathbb N`) and $`\rho_{\mathrm P}` (representation $`\mathbb N\times\mathbb N`), and the relation $`n\approx(a,b)\iff n=a`. Prove in five numbered steps that the two increments are related at $`X\to X`. The start value and the read operation take one line each.

:::disclosure
Proof outline

Give each type a set and each typed term an element of that set (Definition 31.5). Lift $`R` to every type: $`R` itself at $`X`, equality at Nat, and at an arrow type, related arguments give related results (Definition 31.7). Theorem 31.8 is proved by induction on derivations. Its induction property quantifies over related environments, because the abstraction case applies the induction hypothesis to two extended environments. For Corollary 31.9, the three conditions say exactly that the two environments are related, and the relation at Nat is equality.
:::
::::

# Reading for the Seminar
%%%
tag := "ch31-s6"
number := false
%%%

*Definitions · 10 minutes.* Write the two counters as $`\rho_{\mathrm N}` and $`\rho_{\mathrm P}`, and the relation $`\approx`. Write $`\llbracket T\rrbracket_A` for $`X`, Nat and $`X\to X`. Compute the meaning of $`t_{\mathrm h}` in both environments (Example 31.6). Put Table 31.2 on the side board as a reminder of [Chapter 30](chapter-30/index.html).

*Joint proof · 30 minutes.* Write Definition 31.7 and unfold it at $`X\to X` and $`X\to\mathsf{Nat}`. Prove the increment case of Corollary 31.9 (steps 4–8), the start value and the read in one line each, and the application of Theorem 31.8 to $`t_{\mathrm h}`. With remaining time, do the abstraction case of Theorem 31.8, keeping both extended environments on the board. These two cases are the board core; the variable and application cases and Lemma 31.3 are self-study reading.

*Proof review · 20 minutes.* Do Exercise 31.2: replace the read of the pair counter by the constant zero function and find the failing condition. Explain why the induction property of Theorem 31.8 quantifies over environments, comparing case $`\mathsf{adv}\ k_1` of Lemma 31.3. The System F remark under Further Reading is optional.

*Facilitator’s hint.* Keep two columns on the board, one per implementation, and write related elements on the same row. To check a relation at an arrow type, take one row of related arguments and produce one row of related results.

# Solutions and Further Reading
%%%
tag := "ch31-s7"
number := false
%%%

*31.1.* (a) $`\llbracket u\rrbracket_{\mathbb N}\rho_{\mathrm N}` is $`\varphi\mapsto\varphi(\varphi(0))` and $`\llbracket u\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}` is $`\varphi'\mapsto\varphi'(\varphi'((0,0)))`. Fix $`\varphi\approx_{X\to X}\varphi'`. Since $`0\approx(0,0)`, the arrow clause gives $`\varphi(0)\approx\varphi'((0,0))`; applying it again gives $`\varphi(\varphi(0))\approx\varphi'(\varphi'((0,0)))`. This is the arrow clause at $`(X\to X)\to X`. (b) $`\Gamma_{\mathrm{ctr}}\vdash\mathit{tick}\ \mathit{start}:X`, so Theorem 31.8 gives $`1\approx(1,1)`. The meanings are a number and a pair, not equal. A client cannot return this value, because its type mentions $`X`.

*31.2.* (a) $`\mathit{get}\ (\mathit{tick}\ \mathit{start})` means $`1` in $`\rho_{\mathrm N}` and $`0` in $`\rho_{\mathrm Z}`. (b) If some $`R` satisfied (i)–(iii), Corollary 31.9 would give $`1=0`. (c) (i) and (ii) hold as in §31.4, since $`\rho_{\mathrm Z}` agrees with $`\rho_{\mathrm P}` at $`\mathit{start}` and $`\mathit{tick}`. (iii) fails at $`1\approx(1,1)`: left read $`1`, right read $`0`. It holds at the pairs $`0\approx(0,b)`.

*31.3.* (a) If $`X` does not occur in $`T`, then $`T` is Nat or $`T=T_1\to T_2` with $`X` in neither. For Nat, both sets are $`\mathbb N` and $`R_{\mathsf{Nat}}` is equality. For an arrow, the induction hypotheses give $`\llbracket T_i\rrbracket_A=\llbracket T_i\rrbracket_{A'}` with equality as $`R_{T_i}` ($`i=1,2`). So the two function sets coincide, and $`\varphi\mathrel{R_{T_1\to T_2}}\varphi'` says $`\varphi(d)=\varphi'(d)` for every $`d`; two functions on the same set are equal exactly when they agree everywhere. (b) T-Zero: both meanings are $`0`, related at Nat. T-Succ: the premise has type Nat, so the induction hypothesis gives $`\llbracket t_1\rrbracket_A\rho=\llbracket t_1\rrbracket_{A'}\rho'` for related $`\rho,\rho'`; adding one gives equal numbers.

*31.4.* Define $`(d_1,d_2)\mathrel{R_{T_1\times T_2}}(d_1',d_2')` iff $`d_1\mathrel{R_{T_1}}d_1'` and $`d_2\mathrel{R_{T_2}}d_2'`. The pair $`\{t_1,t_2\}` means $`(\llbracket t_1\rrbracket_A\rho,\llbracket t_2\rrbracket_A\rho)`; $`t_1.1` means the first component of $`\llbracket t_1\rrbracket_A\rho`. T-Pair: the two induction hypotheses relate the components. T-Proj1: the induction hypothesis relates the pairs, and the product clause relates their first components. For $`c{:}T_{\mathrm c}`, the environments map $`c` to $`(0,(n\mapsto n+1,\ n\mapsto n))` and to $`((0,0),((a,b)\mapsto(a+1,b+1),\ (a,b)\mapsto a))`; by the product and arrow clauses these are related at $`T_{\mathrm c}` exactly when (i)–(iii) hold, as §31.4 checked.

*31.5.* (a) With $`A'=A` and $`R` the equality on $`A`, Exercise 31.3(a) extends to all types including $`X`: at $`X` and $`\mathsf{Nat}`, $`R_T` is equality; at $`T_1\to T_2`, the induction hypotheses make $`R_{T_1}` and $`R_{T_2}` equality, so $`\varphi\mathrel{R_{T_1\to T_2}}\varphi'` says $`\forall d.\ \varphi(d)=\varphi'(d)`, which by function extensionality is $`\varphi=\varphi'`. (b) A unary predicate $`S_T` corresponds to the binary relation restricted to the diagonal, $`\{(d,d)\mid S_T(d)\}`; a binary relation can encode a unary one in this way, but not conversely.

*Further problem.* Relate $`n` to $`m` when $`m=n+1`. (i) $`0` is related to $`1`. (ii) If $`m=n+1`, then $`m+1=(n+1)+1`. (iii) If $`m=n+1`, then $`m\geq 1` and the right read gives $`m-1=n`, the left read. Lemma 31.3 and Corollary 31.9 apply. Equality fails (i), since $`0\neq 1`. Both representation sets are $`\mathbb N`; the relation, not the set, records which elements represent the same count.

*Further reading · System F.* Theorem 31.8 gives the single type variable $`X` the relation $`R` and keeps Nat fixed. Reynolds’s abstraction theorem extends this to System F ([Chapter 26](chapter-26/index.html#ch26)). Each type variable, bound by $`\forall` or $`\exists`, is interpreted by an arbitrary relation, and the arrow clause stays as in Definition 31.7. Two values of a universal type are related when, for every two types and every relation between them, their instances are related. Two packages of an existential type are related when some relation between their representations relates their components—Corollary 31.9 built into the logical relation. For all of System F the meaning of types can no longer be plain sets, and the relations are usually defined on closed terms through evaluation. Example: let $`p` be a closed term of type $`\forall X.X\to X` in System F without recursion. Fix a type, a value $`a` of it, and the relation relating $`a` only to $`a`. The two instances of $`p` are related at $`X\to X`, so applying both to $`a` gives related results, each equal to $`a`: $`p` behaves as the identity. Pfenning’s notes develop representation independence and parametricity along these lines. [Pfenning, Representation Independence, §1.](https://www.cs.cmu.edu/~fp/courses/15814-f25/lectures/16-independence.pdf) [Pfenning, Parametricity.](https://www.cs.cmu.edu/~fp/courses/15814-f19/lectures/16-parametricity.pdf)

*Further reading · From normalization to relations.* [Chapter 30](chapter-30/index.html) used Tait and Girard’s reducibility candidates over full β-reduction, where the arrow clause $`t\in R_{T_1\to T_2}\iff\forall u\in R_{T_1}.\ t\,u\in R_{T_2}` already forces $`t\in\mathrm{SN}` via CR1 (and Pierce, _Types and Programming Languages_, §12.1, gives a closed-term CBV variant). Definition 31.7 keeps the same arrow-clause pattern—“good arguments produce good results”—and doubles the arity to compare two interpretations.

# Sources and Formalization
%%%
tag := "ch31-notes"
number := false
%%%

The statements and proofs are this book’s, over the set meaning of Definition 31.5. They follow Frank Pfenning’s lecture notes on representation independence, whose §3 chooses a relation between two representations of an abstract type. TAPL §24.2 builds a counter as an abstract data type with records; [Chapter 26](chapter-26/index.html) and this chapter write it with pairs. The inline Lean code in §31.1, §31.3 and §31.4 checks all three numbered results. [Pfenning, Representation Independence, §3.](https://www.cs.cmu.edu/~fp/courses/15814-f25/lectures/16-independence.pdf) [Pfenning, Parametricity.](https://www.cs.cmu.edu/~fp/courses/15814-f19/lectures/16-parametricity.pdf)

* *Lemma 31.3 (Client trees agree on related elements).* Formulated in this book. Lean: [`CounterClients.simulation`](lean/CounterClients.html#simulation) ([§31.1](chapter-31/index.html#ch31-s1)).
* *Theorem 31.8 (Fundamental theorem).* Formulated in this book. Lean: [`TypedCounter.fundamental`](lean/TypedCounter.html#fundamental) ([§31.3](chapter-31/index.html#ch31-s3)).
* *Corollary 31.9 (Representation independence).* Formulated in this book. Lean: [`TypedCounter.repIndep`](lean/TypedCounter.html#repIndep), [`TypedCounter.natPair_envRel`](lean/TypedCounter.html#natPair_envRel), [`TypedCounter.natPair_repIndep`](lean/TypedCounter.html#natPair_repIndep) ([§31.4](chapter-31/index.html#ch31-s4)).

Lean modules: [CounterClients](lean/CounterClients.html), [TypedCounter](lean/TypedCounter.html).
