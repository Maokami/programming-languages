import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Linear and Ownership Types" =>
%%%
tag := "ch28"
file := "chapter-28"
%%%

:::chapterGuide
*In this chapter.* Part 2 · control and effects. Make the structural rules of contexts explicit, remove weakening and contraction to build the dual-context linear lambda calculus ([C.9](lambda-card/index.html#lambda-c9)), prove linear substitution and resource safety, and compare linear and affine types with Rust’s ownership model.

*Limit of Chapters 18–27.* Every typing rule since [Chapter 18](chapter-18/index.html) lets a variable be used any number of times: weakening ([Chapter 18, Lemma 18.9](chapter-18/index.html#ch18-s2)) and silent context copying make the type system blind to how often a value is used. [Chapter 25](chapter-25/index.html) showed that aliasing one cell is fine for type safety, yet makes “who may free this cell” unanswerable.

*Next.* [Chapter 29](chapter-29/index.html) collects what type safety does and does not guarantee; this chapter supplies a second guarantee, _resource safety_, proved with the same progress-and-preservation pattern.
:::

We start from a small typed function calculus and build a standalone substructural calculus (C.9, Row 10). Separate unrestricted and linear contexts track exact use; the affine variant permits discarding a resource. The stores and control operators of earlier chapters are outside these rules. All six results are on paper, with zero results verified in Lean 4; resource safety concerns this calculus.

*Lean 4* · Paper proof only (6 numbered lemmas, theorems and corollaries: Lemmas 28.11–28.14, Theorem 28.15, Corollary 28.17; see [Sources and Formalization](chapter-28/index.html#ch28-notes)).

# Motivation: resources that must be used exactly once
%%%
tag := "ch28-s1"
%%%

Engineers manage values that are not freely copyable:

* *Memory.* A heap block must be freed exactly once. Freeing it zero times leaks; freeing it twice corrupts the allocator; using it after freeing reads garbage.
* *Locks.* An acquired lock must be released exactly once on every path.
* *Handles.* A file descriptor, DMA buffer, or hardware channel must be closed once, and nobody may write to it after it is closed.

In the typed language of [Chapters 17–26](chapter-17/index.html) (cards [C.2](lambda-card/index.html#lambda-c2)–[C.6](lambda-card/index.html#lambda-c6)), none of these disciplines can be stated. The term

$$`\lambda h{:}\mathsf{Handle}.\ \{\mathsf{close}\ h,\ \mathsf{close}\ h\}`

is well typed by T-Abs and T-Pair, because the context $`h{:}\mathsf{Handle}` is copied unchanged into both premises. The term $`\lambda h{:}\mathsf{Handle}.\ \mathsf{unit}` is also well typed: T-Unit ignores the context, which is exactly the content of weakening.

The question of this chapter is: _which rules of the type system let a variable be duplicated or discarded, and what do we gain by removing them?_ The answer is that these permissions are three *structural rules*, and that a calculus without them proves a theorem—every linear variable is used exactly once—that ordinary type safety cannot express.

# Structural rules made explicit
%%%
tag := "ch28-s2"
%%%

In the presentation of [C.3](lambda-card/index.html#lambda-c3), the structural behaviour of contexts is _admissible_: it is never written as a rule but proved as a lemma. [Chapter 18](chapter-18/index.html#ch18-s2) proved permutation (Lemma 18.7) and weakening (Lemma 18.9); contraction is hidden in the fact that T-App and T-If pass the same $`\Gamma` to every premise. To remove these behaviours, we first state them as explicit rules.

*Definition 28.1 (Structural rules).* For a typing judgment $`\Gamma\vdash t:T` over contexts that are sequences, the three structural rules are

$$`\frac{\Gamma_1,y{:}U,x{:}S,\Gamma_2\vdash t:T}{\Gamma_1,x{:}S,y{:}U,\Gamma_2\vdash t:T}\;\textsf{S-Exch}\qquad
\frac{\Gamma\vdash t:T}{\Gamma,x{:}U\vdash t:T}\;\textsf{S-Weak}\qquad
\frac{\Gamma,x_1{:}U,x_2{:}U\vdash t:T}{\Gamma,x{:}U\vdash [x_1\mapsto x][x_2\mapsto x]t:T}\;\textsf{S-Contr}`

with $`x\notin\mathrm{dom}(\Gamma)` in S-Weak and S-Contr.

*Example 28.2.* In the C.3 system, the judgment $`h{:}\mathsf{Handle}\vdash\{\mathsf{close}\ h,\mathsf{close}\ h\}:\mathsf{Unit}\times\mathsf{Unit}` can be read as: derive $`h_1{:}\mathsf{Handle},h_2{:}\mathsf{Handle}\vdash\{\mathsf{close}\ h_1,\mathsf{close}\ h_2\}:\mathsf{Unit}\times\mathsf{Unit}` (each variable used once), then apply S-Contr. Likewise $`h{:}\mathsf{Handle}\vdash\mathsf{unit}:\mathsf{Unit}` is $`\vdash\mathsf{unit}:\mathsf{Unit}` followed by S-Weak. So “close twice” _is_ contraction and “never close” _is_ weakening.

*Definition 28.3 (Substructural type systems).* A type system is *substructural* if it omits at least one of S-Exch, S-Weak, S-Contr (for some types). Table 28.1 summarizes the standard family.

*Table 28.1 (The substructural family).*

:::table +header
*
  * System
  * Exchange
  * Weakening (discard)
  * Contraction (copy)
  * Discipline on a variable
*
  * Ordinary (unrestricted, C.3)
  * yes
  * yes
  * yes
  * any number of uses
*
  * Affine
  * yes
  * yes
  * no
  * at most once
*
  * Relevant
  * yes
  * no
  * yes
  * at least once
*
  * Linear
  * yes
  * no
  * no
  * exactly once
*
  * Ordered
  * no
  * no
  * no
  * exactly once, in order
:::

This chapter develops linear types in detail and affine types in §28.7; relevant and ordered systems are included only for orientation.

# The linear lambda calculus
%%%
tag := "ch28-s3"
%%%

We keep exchange, so contexts are treated as finite _sets_ of bindings with distinct variables (in [Chapter 18](chapter-18/index.html#ch18-s2) permutation was admissible; here we build it into the definition of contexts). We drop weakening and contraction from the linear part, and recover unrestricted use through an explicit modality $`!`.

*Definition 28.4 (Syntax of linear types and terms).*

$$`T ::= \mathsf{Unit}\mid \mathsf{Bool}\mid T\multimap T\mid T\otimes T\mid\ !T`

$$`t ::= x\mid \mathsf{unit}\mid \mathsf{true}\mid\mathsf{false}\mid \mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid \lambda x{:}T.t\mid t\ t\mid \{t,t\}\mid \mathsf{let}\ \{x,y\}=t\ \mathsf{in}\ t\mid\ !t\mid \mathsf{let}\ !x=t\ \mathsf{in}\ t`

$$`v ::= \mathsf{unit}\mid\mathsf{true}\mid\mathsf{false}\mid \lambda x{:}T.t\mid \{v,v\}\mid\ !t`

$`T_1\multimap T_2` (“lollipop”) is the type of *linear functions*: they use their argument exactly once. $`T_1\otimes T_2` is the *tensor* pair: both components are consumed together by the pattern $`\mathsf{let}\ \{x,y\}=t_1\ \mathsf{in}\ t_2`, which binds $`x` and $`y` in $`t_2`. There are no projections $`t.1`, $`t.2`, because a projection would discard the other component. $`!T` (“of course $`T`”) is the type of *unrestricted* values; $`\mathsf{let}\ !x=t_1\ \mathsf{in}\ t_2` binds $`x` in $`t_2` as an unrestricted variable. Free variables $`\mathrm{FV}`, alpha-equivalence and capture-avoiding substitution extend [C.1](lambda-card/index.html#lambda-c1)/[C.3](lambda-card/index.html#lambda-c3), the two `let` forms being binders.

_Notation note on $`!`._ The linear modality $`!T` and promotion form $`!t` are unrelated to the reference dereference operator $`{!}t` of [C.6](lambda-card/index.html#lambda-c6). Where references and linear modalities are discussed together (§28.9 and Exercise 28.7), we keep the C.6 spacing $`{!}r` for dereference and write $`!T`, $`!t`, and $`\mathsf{let}\ !x=\cdots` for the modality.

*Definition 28.5 (Dual contexts and context split).* A judgment has the form $`\Delta;\Gamma\vdash t:T`, where:

* $`\Delta` is the *unrestricted context*: bindings $`x{:}T` that may be used any number of times, including zero;
* $`\Gamma` is the *linear context*: bindings that must be used exactly once;
* $`\mathrm{dom}(\Delta)\cap\mathrm{dom}(\Gamma)=\varnothing`.

We write $`\Gamma=\Gamma_1\uplus\Gamma_2` (*context split*) when $`\Gamma=\Gamma_1\cup\Gamma_2` and $`\mathrm{dom}(\Gamma_1)\cap\mathrm{dom}(\Gamma_2)=\varnothing`. Every linear binding goes to exactly one side. Because contexts are finite sets with distinct variables, disjoint union $`\uplus` has identity $`\varnothing` and is commutative and associative whenever the participating domains are pairwise disjoint: if $`(\Gamma_a\uplus\Gamma_b)\uplus\Gamma_c` is defined, then $`\Gamma_a\uplus(\Gamma_b\uplus\Gamma_c)` and $`(\Gamma_a\uplus\Gamma_c)\uplus\Gamma_b` are defined and equal to it.

_Convention on binders and fresh names._ The binder rules below extend $`\Gamma` or $`\Delta` with a variable $`x`. As in C.3, the extension is formed only when $`x\notin\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)`, renaming a bound variable when necessary. When a proof below (Lemma 28.11) chooses a _fresh_ variable, it picks one occurring nowhere in the entire derivation under construction, and when two premises introduce fresh variables, their introduced variable sets are pairwise disjoint and disjoint from all contexts.

*Definition 28.6 (Linear typing rules; [C.9](lambda-card/index.html#lambda-c9)).*

$$`\frac{}{\Delta;\,x{:}T\vdash x:T}\;\textsf{L-Var}\qquad
\frac{x{:}T\in\Delta}{\Delta;\,\varnothing\vdash x:T}\;\textsf{L-UVar}`

$$`\frac{}{\Delta;\varnothing\vdash\mathsf{unit}:\mathsf{Unit}}\;\textsf{L-Unit}\qquad
\frac{}{\Delta;\varnothing\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{L-True}\qquad
\frac{}{\Delta;\varnothing\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{L-False}`

$$`\frac{\Delta;\Gamma_1\vdash t_1:\mathsf{Bool}\quad \Delta;\Gamma_2\vdash t_2:T\quad \Delta;\Gamma_2\vdash t_3:T}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T}\;\textsf{L-If}`

$$`\frac{\Delta;\Gamma,x{:}T_1\vdash t_2:T_2}{\Delta;\Gamma\vdash\lambda x{:}T_1.t_2:T_1\multimap T_2}\;\textsf{L-Abs}\qquad
\frac{\Delta;\Gamma_1\vdash t_1:T_{11}\multimap T_{12}\quad\Delta;\Gamma_2\vdash t_2:T_{11}}{\Delta;\Gamma_1\uplus\Gamma_2\vdash t_1\,t_2:T_{12}}\;\textsf{L-App}`

$$`\frac{\Delta;\Gamma_1\vdash t_1:T_1\quad\Delta;\Gamma_2\vdash t_2:T_2}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\{t_1,t_2\}:T_1\otimes T_2}\;\textsf{L-Pair}\qquad
\frac{\Delta;\Gamma_1\vdash t_1:T_1\otimes T_2\quad\Delta;\Gamma_2,x{:}T_1,y{:}T_2\vdash t_2:T}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{let}\ \{x,y\}=t_1\ \mathsf{in}\ t_2:T}\;\textsf{L-LetPair}`

$$`\frac{\Delta;\varnothing\vdash t:T}{\Delta;\varnothing\vdash\ !t:\ !T}\;\textsf{L-Bang}\qquad
\frac{\Delta;\Gamma_1\vdash t_1:\ !T_1\quad \Delta,x{:}T_1;\Gamma_2\vdash t_2:T}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{let}\ !x=t_1\ \mathsf{in}\ t_2:T}\;\textsf{L-LetBang}`

In a conditional, the guard uses $`\Gamma_1` and L-If checks both branches with the same disjoint share $`\Gamma_2`. With a linear `x:Unit` in $`\Gamma_2`, `if true then x else x` is accepted: the selected branch uses `x` once. In `if true then x else unit`, the else branch would discard `x`, so the rule rejects the term even though that branch would not run. Likewise, substitution follows the share containing the binding: it applies to both branch premises if the binding belongs to their common share.

Read the rules against card C.3:

1. *L-Var demands the linear context be exactly $`x{:}T`.* In T-Var any context containing $`x{:}T` suffices; that is weakening built into the leaf. Here an unused extra linear binding makes the leaf inapplicable.
2. *Every multi-premise rule splits $`\Gamma`.* T-App copies $`\Gamma`; L-App divides it. That is the removal of contraction.
3. *$`\Delta` is copied everywhere,* and L-UVar uses an unrestricted variable without consuming anything. So $`\Delta` keeps all three structural rules.
4. *L-If gives both branches the same $`\Gamma_2`.* Only one branch runs, so each branch must consume the same linear resources. This is an _additive_ use, not a split.
5. *L-Bang requires an empty linear context.* A value that may be copied cannot capture something that must be used once.

*Example 28.7 (Accepted).* With $`\Delta=\varnothing`:

$$`\frac{\dfrac{\dfrac{}{\varnothing;\,y{:}T_2\vdash y:T_2}\;\textsf{L-Var}\quad\dfrac{}{\varnothing;\,x{:}T_1\vdash x:T_1}\;\textsf{L-Var}}{\varnothing;\,x{:}T_1,y{:}T_2\vdash\{y,x\}:T_2\otimes T_1}\;\textsf{L-Pair}}{\varnothing;\,\varnothing\vdash \lambda x{:}T_1.\lambda y{:}T_2.\{y,x\}:T_1\multimap T_2\multimap T_2\otimes T_1}\;\textsf{L-Abs}\times 2`

The split at L-Pair is $`\{x{:}T_1,y{:}T_2\}=\{y{:}T_2\}\uplus\{x{:}T_1\}`.

*Example 28.8 (Rejected).* $`\lambda x{:}T.\{x,x\}` has no type $`T\multimap T\otimes T`: L-Pair would need $`x{:}T=\Gamma_1\uplus\Gamma_2` with both $`\Gamma_i` containing $`x`, impossible. $`\lambda x{:}T.\mathsf{unit}` has no type $`T\multimap\mathsf{Unit}`: L-Abs needs $`\varnothing;x{:}T\vdash\mathsf{unit}:\mathsf{Unit}`, but L-Unit requires an empty linear context. These are Example 28.2’s “close twice” and “never close”, now refused.

*Example 28.9 (Recovering copying through $`!`).*

$$`\varnothing;\varnothing\vdash\lambda z{:}\,!T.\ \mathsf{let}\ !x=z\ \mathsf{in}\ \{x,x\}:\ !T\multimap T\otimes T.`

L-LetBang moves $`x` into $`\Delta`; both components use L-UVar with an empty linear context, and $`\varnothing\uplus\varnothing=\varnothing`. Duplication is permitted only for values _declared_ duplicable.

*Table 28.2 (Ordinary function versus linear function).*

:::table +header
*
  * Aspect
  * $`T_1\to T_2` (C.3)
  * $`T_1\multimap T_2`
  * $`!T_1\multimap T_2`
*
  * Argument may be discarded
  * yes
  * no
  * yes
*
  * Argument may be copied
  * yes
  * no
  * yes
*
  * Context in application
  * copied to both sides
  * split $`\Gamma_1\uplus\Gamma_2`
  * split; argument built in empty $`\Gamma`
*
  * Logical reading ([Ch. 20](chapter-20/index.html))
  * intuitionistic implication
  * linear implication
  * Girard’s embedding of $`\to`
:::

The last column is the standard translation of intuitionistic $`T_1\to T_2` into $`!T_1\multimap T_2` (stated here without proof).

# Evaluation
%%%
tag := "ch28-s4"
%%%

*Definition 28.10 (Call-by-value evaluation).* Congruence rules are those of C.1–C.2 (E-App1, E-App2, E-If) plus left-to-right congruences for pairs (E-Pair1, E-Pair2) and for the scrutinee of each `let` (E-LetPair1, E-LetBang1). Computation rules are E-IfTrue, E-IfFalse, and

$$`\frac{}{(\lambda x{:}T.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}\qquad
\frac{}{\mathsf{let}\ \{x,y\}=\{v_1,v_2\}\ \mathsf{in}\ t\to[x\mapsto v_1][y\mapsto v_2]t}\;\textsf{E-LetPair}`

$$`\frac{}{\mathsf{let}\ !x=\ !t_1\ \mathsf{in}\ t_2\to[x\mapsto t_1]t_2}\;\textsf{E-LetBang}`

Note that $`!t` is a value and E-LetBang substitutes the _unevaluated_ body $`t_1`: a duplicable value is a suspended computation that every use runs afresh. An alternative design evaluates under $`!` so that only $`!v` is a value; that choice changes E-LetBang to substitute values only, while keeping the same Lemma 28.12 because every value is a term.

# Key results
%%%
tag := "ch28-s5"
%%%

Four lemmas generalize [Chapter 18](chapter-18/index.html) to split contexts; the main theorem then states both type safety and resource safety.

*Lemma 28.11 (Linear substitution).* If $`\Delta;\Gamma_1,x{:}U\vdash t:T` and $`\Delta;\Gamma_2\vdash s:U`, and $`\Gamma_1\uplus\Gamma_2` is defined, then $`\Delta;\Gamma_1\uplus\Gamma_2\vdash[x\mapsto s]t:T`.

*Lemma 28.12 (Unrestricted substitution).* If $`\Delta,x{:}U;\Gamma\vdash t:T` and $`\Delta;\varnothing\vdash s:U`, then $`\Delta;\Gamma\vdash[x\mapsto s]t:T`.

*Lemma 28.13 (Unrestricted weakening).* If $`\Delta;\Gamma\vdash t:T` and $`y\notin\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)`, then $`\Delta,y{:}U;\Gamma\vdash t:T`, by a derivation of the same height.

There is deliberately _no_ linear weakening lemma: Example 28.8 is its counterexample.

*Lemma 28.14 (Linear variables occur once per branch choice).* Suppose $`\Delta;\Gamma\vdash t:T`. Then:

* (a) $`\mathrm{FV}(t)\subseteq\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)`.
* (b) For every $`x\in\mathrm{dom}(\Gamma)` and every choice of one branch (`then` or `else`) at each `if` subterm of $`t`, $`x` occurs free _exactly once_ in the resulting branch slice of $`t`. In particular, if $`t` contains no `if`, $`x` occurs free in $`t` exactly once.

*Theorem 28.15 (Type safety and resource safety for the linear calculus).*

* (a) _Progress._ If $`\varnothing;\varnothing\vdash t:T`, then $`t` is a value or $`t\to t'` for some $`t'`.
* (b) _Preservation with exact linear context._ If $`\Delta;\Gamma\vdash t:T` and $`t\to t'`, then $`\Delta;\Gamma\vdash t':T`—with the _same_ linear context $`\Gamma`.
* (c) _Resource safety._ Consequently, for every closed well-typed $`t` and every reduct $`t'` with $`t\to^* t'`: whenever a subterm of $`t'` is typed in a sub-derivation with a linear binding $`x{:}U`, $`x` is consumed by its body exactly once in every branch choice in the sense of Lemma 28.14—no linear resource introduced by a binder is ever duplicated or silently dropped by evaluation.

Part (c) is the precise form of “used exactly once” we can prove in a pure substitution calculus; §28.9 discusses why stronger, run-time formulations need a resource-instrumented operational semantics.

# Proof strategy and proofs
%%%
tag := "ch28-s6"
%%%

*Proof strategy.* Preservation (b) reduces, as in [Chapter 19](chapter-19/index.html#ch19-s4), to substitution at each computation rule. What is new is that the induction must _track the split_. We prove Lemma 28.13 and Lemma 28.14 first by direct induction on derivations (neither depends on substitution). Then in Lemma 28.11 we induct on the derivation $`D` of $`\Delta;\Gamma_1,x{:}U\vdash t:T`, with $`\Gamma_1`, $`\Gamma_2`, and $`s` universally quantified inside the induction property—exactly the lesson of [Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3), because L-Abs extends $`\Gamma_1`. At every splitting rule, $`x{:}U` lands in _exactly one_ premise; we apply the induction hypothesis to that premise with $`\Gamma_2` and leave the other premise untouched (using Lemma 28.14(a) to see that $`x` is not free there). No weakening of the linear context is ever needed, which is why the lemma holds without S-Weak. The only weakening used is for the unrestricted context $`\Delta`, supplied by Lemma 28.13.

*Proof of Lemma 28.13.* Induction on derivations of $`\Delta;\Gamma\vdash t:T`. Since $`\Delta` is copied in every rule, each rule is reapplied with $`\Delta,y{:}U`. At binders (L-Abs, L-LetPair, L-LetBang), rename the bound variable if it equals $`y` (as in [Chapter 18, Lemma 18.8](chapter-18/index.html#ch18-s2)). L-Var and L-UVar never inspect absent bindings. $`\square`

*Proof of Lemma 28.14.* Induction on derivations of $`\Delta;\Gamma\vdash t:T`.

1. *Leaves.* At L-Var, $`t=x` and $`\Gamma=\{x{:}T\}`, so $`\mathrm{FV}(x)=\{x\}` and $`x` occurs free once. At L-UVar, L-Unit, L-True, L-False, $`\Gamma=\varnothing`, so (b) is vacuous and (a) holds immediately.
2. *Splitting rules (L-App, L-Pair, L-LetPair, L-LetBang).* Both premises satisfy (a), so their union (minus any bound variables) lies in $`\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma_1\uplus\Gamma_2)`. For (b), given $`x\in\mathrm{dom}(\Gamma_1\uplus\Gamma_2)`, disjointness puts $`x` in exactly one of $`\Gamma_1` or $`\Gamma_2`. By (a) and disjointness of $`\Delta`, $`\Gamma_1`, $`\Gamma_2`, $`x` is not free in the other subterm, so every branch choice has $`1+0=1` free occurrence of $`x`.
3. *L-If.* Here $`\Gamma=\Gamma_1\uplus\Gamma_2`. If $`x\in\mathrm{dom}(\Gamma_1)`, then $`x` occurs once in any branch slice of $`t_1` and not free in $`t_2` or $`t_3` (by (a)). If $`x\in\mathrm{dom}(\Gamma_2)`, then $`x` is not free in $`t_1` and occurs once in every branch slice of $`t_2` and once in every branch slice of $`t_3`; choosing either branch gives $`0+1=1` free occurrence of $`x`.
4. *L-Abs and L-Bang.* At L-Abs, the bound variable $`y` is distinct from every $`x\in\mathrm{dom}(\Gamma)`, so free occurrences of $`x` in $`\lambda y{:}T_1.t_2` equal those in $`t_2`. At L-Bang, $`\Gamma=\varnothing`, so (b) is vacuous and (a) follows from the premise. $`\square`

*Proof of Lemma 28.11.* Let

$$`S(D)\coloneqq\forall\Gamma_1,\Gamma_2,s.\ D:\Delta;\Gamma_1,x{:}U\vdash t:T\ \wedge\ \Delta;\Gamma_2\vdash s:U\ \wedge\ \Gamma_1\uplus\Gamma_2\text{ defined}\Rightarrow \Delta;\Gamma_1\uplus\Gamma_2\vdash[x\mapsto s]t:T.`

By alpha-equivalence assume every bound variable of $`t` is fresh in the sense of Definition 28.5 (in particular distinct from $`x` and not in $`\mathrm{FV}(s)\cup\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma_2)`). Split on the last rule of $`D`:

1. *L-Var.* The linear context is exactly $`x{:}U`, so $`\Gamma_1=\varnothing`, $`t=x`, $`T=U`. Then $`[x\mapsto s]x=s` and $`\varnothing\uplus\Gamma_2=\Gamma_2`; the second hypothesis is the goal.
2. *L-UVar, L-Unit, L-True, L-False.* Their linear context is empty, so it cannot contain $`x{:}U`. These cases are impossible. (In the ordinary system these were the cases where substitution did nothing; here they cannot arise, because every linear binding must be used.)
3. *L-App.* $`t=t_1\,t_2` and $`\Gamma_1,x{:}U=\Gamma_a\uplus\Gamma_b` with premises $`D_1:\Delta;\Gamma_a\vdash t_1:T_{11}\multimap T` and $`D_2:\Delta;\Gamma_b\vdash t_2:T_{11}`. Since $`\uplus` is disjoint, $`x` lies in exactly one of $`\Gamma_a,\Gamma_b`. Say $`\Gamma_a=\Gamma_a',x{:}U` (the other case is symmetric). By Lemma 28.14(a), $`x\notin\mathrm{FV}(t_2)`, so $`[x\mapsto s]t_2=t_2`. Since $`\Gamma_1=\Gamma_a'\uplus\Gamma_b` and $`\Gamma_1\uplus\Gamma_2` is defined, $`\Gamma_a'\uplus\Gamma_2` is defined. $`S(D_1)` gives $`\Delta;\Gamma_a'\uplus\Gamma_2\vdash[x\mapsto s]t_1:T_{11}\multimap T`. L-App with $`D_2` gives the goal over $`(\Gamma_a'\uplus\Gamma_2)\uplus\Gamma_b=\Gamma_1\uplus\Gamma_2`, using associativity and commutativity of $`\uplus` (Definition 28.5).
4. *L-Pair.* Identical to step 3.
5. *L-If.* $`\Gamma_1,x{:}U=\Gamma_a\uplus\Gamma_b`, with guard over $`\Gamma_a` and both branches over $`\Gamma_b`. If $`x\in\mathrm{dom}(\Gamma_a)`, substitute in the guard as in step 3; by Lemma 28.14(a), $`x` is not free in either branch. If $`x\in\mathrm{dom}(\Gamma_b)`, apply the induction hypothesis to _both_ branch derivations with the same $`\Gamma_2` while leaving the guard untouched, then reapply L-If. Here $`s` is duplicated syntactically into the two branches, which remains resource-safe because the two branches are additive alternatives—only one runs—matching Lemma 28.14(b).
6. *L-Abs.* $`t=\lambda y{:}T_1.t_2`, premise $`D_2:\Delta;\Gamma_1,x{:}U,y{:}T_1\vdash t_2:T_2`, $`y` fresh. Apply $`S(D_2)` with $`\Gamma_1,y{:}T_1` in place of $`\Gamma_1` (this is why $`\Gamma_1` is quantified inside $`S`); $`(\Gamma_1,y{:}T_1)\uplus\Gamma_2` is defined because $`y\notin\mathrm{dom}(\Gamma_2)`. Reapply L-Abs; $`[x\mapsto s](\lambda y{:}T_1.t_2)=\lambda y{:}T_1.[x\mapsto s]t_2` since $`y\notin\mathrm{FV}(s)`.
7. *L-LetPair.* Split as in step 3. If $`x` is in the scrutinee’s part, substitute there. If $`x` is in the body’s part, combine steps 3 and 6: the body context is $`\Gamma_b',x{:}U,y_1{:}T_1,y_2{:}T_2` with $`y_1,y_2` fresh.
8. *L-LetBang.* Split as in step 3. If $`x` is in the body part, the body’s unrestricted context is $`\Delta,z{:}T_1`; first apply Lemma 28.13 to $`\Delta;\Gamma_2\vdash s:U` to obtain $`\Delta,z{:}T_1;\Gamma_2\vdash s:U` ($`z` fresh), then apply the induction hypothesis.
9. *L-Bang.* Its linear context is empty, so it cannot contain $`x{:}U`: impossible. $`\square`

*Proof of Lemma 28.12.* Induction on derivations of $`\Delta,x{:}U;\Gamma\vdash t:T`, with $`\Gamma` universally quantified. Here $`x` is unrestricted: at L-UVar on $`x` the linear context is empty and we use $`\Delta;\varnothing\vdash s:U` directly; at splitting rules both premises keep $`\Delta,x{:}U` and we apply the induction hypothesis to _both_, which is legitimate precisely because $`s` was typed with an empty linear context—copying $`s` copies no linear resource. At binders of $`\Delta` (L-LetBang) apply Lemma 28.13 to $`s`. All other cases follow [Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3). $`\square`

*Proof of Theorem 28.15(b).* Induction on derivations of $`t\to t'`.

1. *Congruence rules (E-App1, E-App2, E-If, E-Pair1, E-Pair2, E-LetPair1, E-LetBang1).* Inversion of the typing rule gives the split; the induction hypothesis preserves the type of the stepping subterm _with the same linear sub-context_, so the original split is reused unchanged.
2. *E-AppAbs.* $`t=(\lambda x{:}T_{11}.t_{12})\,v_2`. Inversion of L-App gives $`\Gamma=\Gamma_1\uplus\Gamma_2` with $`\Delta;\Gamma_1\vdash\lambda x{:}T_{11}.t_{12}:T_{11}\multimap T` and $`\Delta;\Gamma_2\vdash v_2:T_{11}`. Inversion of L-Abs gives $`\Delta;\Gamma_1,x{:}T_{11}\vdash t_{12}:T`. Lemma 28.11 gives $`\Delta;\Gamma_1\uplus\Gamma_2\vdash[x\mapsto v_2]t_{12}:T`.
3. *E-LetPair.* Inversion of L-LetPair and L-Pair gives $`\Gamma=(\Gamma_a\uplus\Gamma_b)\uplus\Gamma_c` with $`v_1` over $`\Gamma_a`, $`v_2` over $`\Gamma_b`, and body over $`\Gamma_c,x{:}T_1,y{:}T_2`. Apply Lemma 28.11 twice (first $`y`, then $`x`), using associativity of $`\uplus`.
4. *E-LetBang.* Inversion of L-LetBang and L-Bang gives $`\Gamma=\varnothing\uplus\Gamma_2=\Gamma_2`, $`\Delta;\varnothing\vdash t_1:T_1`, and $`\Delta,x{:}T_1;\Gamma_2\vdash t_2:T`. Lemma 28.12 gives $`\Delta;\Gamma_2\vdash[x\mapsto t_1]t_2:T`.
5. *E-IfTrue and E-IfFalse.* Inversion of L-If and L-True/L-False shows the guard has empty linear context, so $`\Gamma_1=\varnothing` and $`\Gamma=\Gamma_2`; the chosen branch is typed over $`\Gamma_2`. $`\square`

*Proof of Theorem 28.15(a) and (c).* Part (a) follows [Chapter 19, Theorem 19.8](chapter-19/index.html#ch19-s3) with canonical forms extended: a closed value of type $`T_1\multimap T_2` is an abstraction, of $`T_1\otimes T_2` is a pair of values, and of $`!T` is $`!t`. Part (c): by induction on steps using (b), every reduct $`t'` has $`\varnothing;\varnothing\vdash t':T`, and Lemma 28.14 applies to every sub-derivation. $`\square`

Together, Lemma 28.11 and Theorem 28.15 form *Row 10 · Linear and affine types · Chapter 28* of the safety table ([C.8](lambda-card/index.html#lambda-c8)), recording the standalone substructural calculus ([C.9](lambda-card/index.html#lambda-c9)) with context splitting $`\Gamma_1\uplus\Gamma_2`.

# Affine types
%%%
tag := "ch28-s7"
%%%

*Definition 28.16 (Affine calculus).* The affine calculus replaces all five leaf rules (L-Var, L-UVar, L-Unit, L-True, L-False) and the conclusion of L-Bang by versions that allow an arbitrary unused linear context $`\Gamma`—for example, $`\Delta;\Gamma,x{:}T\vdash x:T`, $`\Delta;\Gamma\vdash x:T` (when $`x{:}T\in\Delta`), $`\Delta;\Gamma\vdash\mathsf{unit}:\mathsf{Unit}`, and from $`\Delta;\varnothing\vdash t:T` conclude $`\Delta;\Gamma\vdash\ !t:\ !T` (keeping the premise of L-Bang empty so that $`!t` still cannot capture affine resources). Equivalently, it adds the structural weakening rule S-Weak for the linear context. It keeps the split $`\uplus`, so contraction is still absent.

*Corollary 28.17 (Affine substitution and safety).* Lemmas 28.11–28.12 and Theorem 28.15(a)–(b) hold for the affine calculus, with “exactly once” in Lemma 28.14(b) and Theorem 28.15(c) weakened to “at most once”. _Proof sketch:_ linear weakening (if $`\Delta;\Gamma\vdash t:T` and $`\Gamma\uplus\Gamma'` is defined, then $`\Delta;\Gamma\uplus\Gamma'\vdash t:T`) is admissible by induction on derivations: the five affine leaf rules and affine L-Bang’s conclusion absorb $`\Gamma'`, while the remaining rules forward $`\Gamma'` to a premise (or both branches of L-If). In Lemma 28.11, step 1 (L-Var on $`x`) now allows nonempty $`\Gamma_1` and uses linear weakening by $`\Gamma_1` on $`s`; step 2 (other leaves) and step 9 (L-Bang, whose premise still has empty linear context) have $`x\notin\mathrm{FV}(t)`, so $`[x\mapsto s]t=t` and replacing $`x{:}U` by $`\Gamma_2` closes each case. Lemma 28.12 uses linear weakening at L-UVar, and Theorem 28.15(b) uses linear weakening at E-IfTrue, E-IfFalse, and E-LetBang to retain any affine context discarded by the guard or by $`!t_1`. $`\square`

Affine types model “may be dropped, never copied”: a value can be moved away, and if it is dropped some implicit action (such as a destructor) handles it.

# Ownership and borrowing: an informal correspondence
%%%
tag := "ch28-s8"
%%%

_This section is an analogy, not a formalization._ The Rust borrow checker includes lifetimes, non-lexical liveness analysis, two-phase borrows, interior mutability and `unsafe` code; none of this is modelled here, and we claim no theorem about Rust.

* *Ownership ≈ affine variables.* Moving a `Vec<u8>` into a function makes the old name unusable: contraction is refused. Letting it go out of scope is permitted: the compiler inserts `drop`, so weakening is allowed at the cost of an implicit destructor call.
* *`Copy` types ≈ $`!`.* Types such as `u32` and `&T` behave as values in $`\Delta`.
* *Shared borrows `&T` ≈ temporarily duplicable views.* They resemble a restricted $`!` scoped by a lifetime while the original owner is frozen; no construct in §28.3 captures lifetimes.
* *Mutable borrows `&mut T` ≈ a linear capability that must be returned.* One can mimic a mutable borrow in the linear calculus by threading: a function $`T\multimap(R\otimes T)` takes the resource and returns it with a result.

*Table 28.3 (Ordinary, affine, linear, and Rust ownership compared).*

:::table +header
*
  * Aspect
  * Ordinary (C.3)
  * Affine (Def. 28.16)
  * Linear (Def. 28.6)
  * Rust ownership (informal)
*
  * Copy a variable
  * free
  * forbidden
  * forbidden
  * only `Copy` types
*
  * Discard a variable
  * free
  * allowed
  * forbidden
  * allowed; `drop` inserted
*
  * Duplicable values
  * all
  * via $`!`
  * via $`!`
  * `Copy`, `&T`
*
  * Resource release
  * not tracked
  * at most once
  * exactly once, explicit
  * at most once, implicit `Drop`
*
  * Typical engineering use
  * pure values
  * move semantics
  * must-close handles, session channels
  * heap memory, `MutexGuard`, file handles
*
  * Status in this book
  * proved ([Ch. 19](chapter-19/index.html))
  * Corollary 28.17
  * Theorem 28.15
  * analogy only
:::

The lock example illustrates the difference. In Rust, `MutexGuard` is affine and releasing happens in `Drop`. A _linear_ lock type would force the program to call `unlock` explicitly on every path—exactly what L-If’s shared branch context enforces.

# Scope, counterexamples, and the bridge to Chapter 29
%%%
tag := "ch28-s9"
%%%

* *No linear weakening (contrast with Chapter 18).* [Chapter 18, Lemma 18.9](chapter-18/index.html#ch18-s2) holds here for $`\Delta` only (Lemma 28.13); Example 28.8 refutes it for $`\Gamma`.
* *References break naive linearity.* Suppose we extend Definition 28.6 with [C.6](lambda-card/index.html#lambda-c6)’s references naively: allocation gives $`\Delta;\Gamma\vdash\mathsf{ref}\ t:\mathsf{Ref}\ T` from $`\Delta;\Gamma\vdash t:T`, a reference binding enters the unrestricted context $`\Delta` (from $`\Delta;\Gamma_1\vdash t_1:\mathsf{Ref}\ T` and $`\Delta,r{:}\mathsf{Ref}\ T;\Gamma_2\vdash t_2:U`, conclude $`\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{let}\ r=t_1\ \mathsf{in}\ t_2:U`), and C.6 dereference $`{!}t` reads a cell without consuming it ($`\Delta;\Gamma\vdash{!}t:T` from $`\Delta;\Gamma\vdash t:\mathsf{Ref}\ T`). Under these rules, $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{let}\ r=\mathsf{ref}\ h\ \mathsf{in}\ \{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}` is well typed (by L-Var, L-UVar, and L-Pair over $`\varnothing\uplus\varnothing`), yet evaluates to two copies of the linear handle $`h` while leaving it in the store. Sound references must restrict unrestricted aliasing to cells of unrestricted contents (such as $`!U`) and forbid non-consuming reads of linear contents (Exercise 28.7).
* *Recursion.* [Chapter 21](chapter-21/index.html)’s $`\mathsf{fix}` needs its function argument inside $`!`; a linear $`\mathsf{fix}` would unfold a linear value arbitrarily many times.
* *What Theorem 28.15(c) does not say.* Our evaluation substitutes; it has no explicit `free` or `close` operation, so “the handle is closed exactly once” is a statement about variable uses, not about a run-time log of operations. A resource-instrumented operational semantics (such as a store whose cells are removed on consumption) is needed for that stronger theorem.

*Table 28.4 (Type safety versus resource safety).*

:::table +header
*
  * Aspect
  * Type safety ([Ch. 19](chapter-19/index.html))
  * Resource safety (Theorem 28.15(c))
*
  * Excludes
  * stuck terms
  * duplicated or discarded linear resources
*
  * Key lemma
  * substitution with weakening
  * substitution preserving the split
*
  * Context in preservation
  * same $`\Gamma` (may grow by weakening)
  * exactly the same linear $`\Gamma`
:::

[Chapter 29](chapter-29/index.html) collects what type safety _says_: it rules out stuck states, and nothing more. This chapter shows that by tuning the structural rules a type system can establish a second class of guarantees—about resource usage—with the same progress-and-preservation proof shape.

# Exercises
%%%
tag := "ch28-ex"
number := false
%%%

*28.1.* (★) Derive $`\varnothing;\varnothing\vdash\lambda p{:}T_1\otimes T_2.\ \mathsf{let}\ \{x,y\}=p\ \mathsf{in}\ \{y,x\}:T_1\otimes T_2\multimap T_2\otimes T_1`, writing every context split. _Hint:_ the only nontrivial split is at L-Pair.

*28.2.* (★) Show that no linear typing derivation types $`\lambda f{:}T\multimap T.\lambda x{:}T.f\,(f\,x)` at $`(T\multimap T)\multimap T\multimap T`, and give a version using $`!` that is typable. _Hint:_ $`f` would need to appear in both sides of a split.

*28.3.* (★★) Prove Lemma 28.13 in full, including the renaming case at L-LetPair.

*28.4.* (★★) Complete step 7 of the proof of Lemma 28.11 (L-LetPair), stating which linear context goes to which premise.

*28.5.* (★★) Prove that in the affine calculus (Definition 28.16) linear weakening is admissible and Lemma 28.11 holds, pinpointing where linear weakening is used. _Hint:_ check all six modified rules (including L-UVar and L-Bang), as well as L-Var on $`x` when $`\Gamma_1` is nonempty.

*28.6.* (★★) Design a linear $`\mathsf{Handle}` API: $`\mathsf{open}:\mathsf{Unit}\multimap\mathsf{Handle}`, $`\mathsf{write}:\mathsf{Handle}\multimap\mathsf{Bool}\multimap\mathsf{Handle}`, $`\mathsf{close}:\mathsf{Handle}\multimap\mathsf{Unit}`. Type a program that writes twice then closes, and show that a program that writes after closing is untypable.

*28.7.* (★★★) Write out the full typing derivation showing that the naive reference rules of §28.9 accept $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{let}\ r=\mathsf{ref}\ h\ \mathsf{in}\ \{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}`. Then design sound reference rules for the linear calculus and show that both aliasing and non-consuming reads of linear contents are excluded. _Hint:_ either allow unrestricted aliasing and C.6 dereference only when the stored type is unrestricted (such as $`\mathsf{Ref}\ (!U)`), or keep $`\mathsf{Ref}\ T` linear and replace $`{!}r` on linear contents with a consuming `free` or a linear `swap`.

*28.8.* (★★★) Why does L-If share $`\Gamma_2` between branches instead of splitting it? Give a program that becomes untypable under splitting and one that leaks or duplicates a resource if the two branches use different contexts.

::::proofExercise
(a) Prove the L-App and L-If cases (steps 3 and 5) of Lemma 28.11 (linear substitution), stating where Lemma 28.14(a) and associativity/commutativity of $`\uplus` are used. (b) Prove the E-AppAbs and E-LetPair cases of Theorem 28.15(b) (preservation with exact linear context).

:::disclosure
Proof outline

Lemma 28.11 (L-App): disjointness puts $`x` in exactly one of $`\Gamma_a,\Gamma_b`; Lemma 28.14(a) shows $`x` is not free in the other subterm; apply the IH to the subterm containing $`x` and reassemble $`(\Gamma_a'\uplus\Gamma_2)\uplus\Gamma_b=\Gamma_1\uplus\Gamma_2`. Lemma 28.11 (L-If): if $`x\in\mathrm{dom}(\Gamma_b)`, apply the IH to both branches with the same $`\Gamma_2` and reapply L-If. Theorem 28.15(b): invert L-App + L-Abs (or L-LetPair + L-Pair) and invoke Lemma 28.11 once (or twice), keeping the exact linear context $`\Gamma`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch28-seminar"
number := false
%%%

*Definitions · 10 minutes.* Write Definition 28.1 (S-Exch, S-Weak, S-Contr) and Table 28.1, then check Example 28.2 and Example 28.8 to see why “close twice” is contraction and “never close” is weakening.

*Joint proof · 30 minutes.* Prove Lemma 28.14(a)–(b) for L-App and L-If, then prove steps 1–6 of Lemma 28.11 (focusing on L-App and L-If) and steps 2–4 of Theorem 28.15(b).

*Proof review · 20 minutes.* Contrast linear and affine systems via Corollary 28.17 and Table 28.3, walk through the §28.9 reference counterexample, and compare Table 28.4 with [Chapter 19](chapter-19/index.html). Lemmas 28.12–28.13 and Exercise 28.4 are self-study.

*Facilitator’s hint.* Ask why step 5 of Lemma 28.11 duplicates $`s` syntactically without breaking linearity: L-If’s branches are mutually exclusive at run time, so only one copy of $`s` can ever execute.

# Solutions and Further Reading
%%%
tag := "ch28-sol"
number := false
%%%

*28.1.* At the outer L-Abs, extend to $`\varnothing;p{:}T_1\otimes T_2`. At L-LetPair, split $`\{p{:}T_1\otimes T_2\}=\{p{:}T_1\otimes T_2\}\uplus\varnothing`: the scrutinee uses L-Var on $`p`, and the body is typed under $`\varnothing;x{:}T_1,y{:}T_2`. At L-Pair, split $`\{x{:}T_1,y{:}T_2\}=\{y{:}T_2\}\uplus\{x{:}T_1\}` and finish with L-Var on $`y` and on $`x`.

*28.2.* Applying L-Abs twice requires $`\varnothing;f{:}T\multimap T,x{:}T\vdash f\,(f\,x):T`. L-App must split $`\{f,x\}=\Gamma_1\uplus\Gamma_2` with $`f\in\mathrm{dom}(\Gamma_1)` (to type the outer $`f`) and $`f\in\mathrm{dom}(\Gamma_2)` (to type $`f\,x`), contradicting $`\mathrm{dom}(\Gamma_1)\cap\mathrm{dom}(\Gamma_2)=\varnothing`. With $`!`, the term $`\lambda f{:}\,!(T\multimap T).\,\lambda x{:}T.\,\mathsf{let}\ !g=f\ \mathsf{in}\ g\,(g\,x)` has type $`!(T\multimap T)\multimap T\multimap T`: L-LetBang moves $`g` into $`\Delta` and $`x` is used once in the inner application.

*28.3.* Induct on derivations of $`\Delta;\Gamma\vdash t:T`. In the L-LetPair case, the premise is $`\Delta;\Gamma_2,x_1{:}T_1,x_2{:}T_2\vdash t_2:T`. If $`y\in\{x_1,x_2\}`, first rename the colliding binder to a fresh variable not in $`\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)\cup\{y,x_1,x_2\}` (height-preserving renaming as in [Chapter 18, Lemma 18.8](chapter-18/index.html#ch18-s2)); then $`y` is disjoint from the extended context, so the induction hypothesis gives $`\Delta,y{:}U;\Gamma_2,x_1'{:}T_1,x_2'{:}T_2\vdash t_2':T` of the same height, and L-LetPair concludes.

*28.4.* Let $`\Gamma_1,x{:}U=\Gamma_a\uplus\Gamma_b` with $`D_1:\Delta;\Gamma_a\vdash t_1:T_1\otimes T_2` and $`D_2:\Delta;\Gamma_b,y_1{:}T_1,y_2{:}T_2\vdash t_2:T` ($`y_1,y_2` fresh). If $`\Gamma_a=\Gamma_a',x{:}U`, then $`x\notin\mathrm{FV}(t_2)` by Lemma 28.14(a); $`S(D_1)` yields $`\Delta;\Gamma_a'\uplus\Gamma_2\vdash[x\mapsto s]t_1:T_1\otimes T_2`, and L-LetPair with $`D_2` yields the goal over $`(\Gamma_a'\uplus\Gamma_2)\uplus\Gamma_b=\Gamma_1\uplus\Gamma_2`. If $`\Gamma_b=\Gamma_b',x{:}U`, then $`x\notin\mathrm{FV}(t_1)`; apply $`S(D_2)` with $`\Gamma_b',y_1{:}T_1,y_2{:}T_2` in place of $`\Gamma_1` (valid since $`y_1,y_2\notin\mathrm{dom}(\Gamma_2)`), yielding $`\Delta;(\Gamma_b'\uplus\Gamma_2),y_1{:}T_1,y_2{:}T_2\vdash[x\mapsto s]t_2:T`, and L-LetPair with $`D_1` yields the goal over $`\Gamma_a\uplus(\Gamma_b'\uplus\Gamma_2)=\Gamma_1\uplus\Gamma_2`.

*28.5.* First prove linear weakening: if $`\Delta;\Gamma\vdash t:T` and $`\Gamma\uplus\Gamma'` is defined (and disjoint from $`\Delta`), then $`\Delta;\Gamma\uplus\Gamma'\vdash t:T`. Induct on derivations: the five affine leaf rules (L-Var, L-UVar, L-Unit, L-True, L-False) and affine L-Bang’s conclusion absorb $`\Gamma'` directly (L-Bang’s premise remains $`\Delta;\varnothing\vdash t_1:T_1`), L-Abs renames its binder away from $`\Gamma'` and uses the IH, splitting rules route $`\Gamma'` into one premise, and L-If passes $`\Gamma'` to the guard (or to both branches). Then in Lemma 28.11: at step 1 (L-Var on $`x`), $`\Gamma_1` may now be nonempty, so apply linear weakening by $`\Gamma_1` to $`\Delta;\Gamma_2\vdash s:U` to get $`\Delta;\Gamma_1\uplus\Gamma_2\vdash s:U`; at step 2 (L-Var on $`z\neq x`, L-UVar, L-Unit, L-True, L-False) and step 9 (L-Bang, whose empty-linear-context premise implies $`x\notin\mathrm{FV}(t_1)` by Lemma 28.14(a)), we have $`[x\mapsto s]t=t`, and replacing $`x{:}U` by $`\Gamma_2` in the conclusion context directly gives $`\Delta;\Gamma_1\uplus\Gamma_2\vdash t:T` (equivalently, re-derive over $`\Gamma_1` and apply linear weakening by $`\Gamma_2`). Note why affine L-Bang is necessary for preservation: under $`\varnothing;x{:}\mathsf{Unit}`, the term $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ !\mathsf{unit}\ \mathsf{else}\ !\mathsf{unit}` steps to $`!\mathsf{unit}`, which stays typable under $`\varnothing;x{:}\mathsf{Unit}` precisely because affine L-Bang allows unused affine bindings in its conclusion.

*28.6.* Threading the handle through each write gives $`\lambda u{:}\mathsf{Unit}.\,\mathsf{close}\ (\mathsf{write}\ (\mathsf{write}\ (\mathsf{open}\ u)\ \mathsf{true})\ \mathsf{false}):\mathsf{Unit}\multimap\mathsf{Unit}` (or using `let`-style beta-redexes to name intermediate handles $`h_0,h_1,h_2`). Writing after closing, such as $`(\lambda u{:}\mathsf{Unit}.\,\mathsf{write}\ h\ \mathsf{true})\ (\mathsf{close}\ h)`, requires $`h` in both premises of L-App, which is rejected by context splitting.

*28.7.* Under the naive rules of §28.9, split $`\{h{:}\mathsf{Handle}\}=\{h{:}\mathsf{Handle}\}\uplus\varnothing`. For the left premise of naive `let`, L-Var gives $`\varnothing;h{:}\mathsf{Handle}\vdash h:\mathsf{Handle}` and naive allocation gives $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{ref}\ h:\mathsf{Ref}\ \mathsf{Handle}`. For the right premise under $`r{:}\mathsf{Ref}\ \mathsf{Handle};\varnothing`, L-UVar gives $`r:\mathsf{Ref}\ \mathsf{Handle}` and naive dereference gives $`{!}r:\mathsf{Handle}`; applying L-Pair over $`\varnothing\uplus\varnothing` yields $`r{:}\mathsf{Ref}\ \mathsf{Handle};\varnothing\vdash\{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}`. Combining the two premises by naive `let` yields $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{let}\ r=\mathsf{ref}\ h\ \mathsf{in}\ \{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}`. To restore resource safety, there are two complementary designs: (a) _Unrestricted references to unrestricted contents only:_ allow allocation $`\Delta;\Gamma\vdash\mathsf{ref}\ t:\mathsf{Ref}\ (!U)` from $`\Delta;\Gamma\vdash t:\ !U`, unrestricted binding into $`\Delta`, and non-consuming dereference $`{!}t` only when the stored type is unrestricted (of the form $`!U`); since $`\mathsf{Handle}` is not of the form $`!U`, $`\mathsf{ref}\ h` cannot enter $`\Delta` or be read with $`{!}r`. (b) _Linear references to arbitrary linear contents $`T`:_ keep $`\mathsf{Ref}\ T` linear (so $`r{:}\mathsf{Ref}\ T` stays in $`\Gamma`, never $`\Delta`, and L-Pair cannot use $`r` in both components), and replace non-consuming $`{!}r` and overwriting $`r\mathrel{:=}t` (which would copy or silently drop the stored linear value) with ownership-moving operations: a consuming $`\mathsf{free}:\mathsf{Ref}\ T\multimap T` and a linear $`\mathsf{swap}:\mathsf{Ref}\ T\otimes T\multimap\mathsf{Ref}\ T\otimes T`. Under either design, the counterexample is untypable and no linear handle can be duplicated through the store.

*28.8.* If L-If split $`\Gamma_2` into $`\Gamma_2'\uplus\Gamma_2''` across the `then` and `else` branches, then $`\lambda h{:}\mathsf{Handle}.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{close}\ h\ \mathsf{else}\ \mathsf{close}\ h` would become untypable because $`h` cannot appear in both $`\Gamma_2'` and $`\Gamma_2''`. Conversely, if the two branches were allowed unrelated linear contexts $`\Gamma_2` and $`\Gamma_3`, then $`\lambda h{:}\mathsf{Handle}.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{close}\ h\ \mathsf{else}\ \mathsf{unit}` would type-check and silently leak $`h` whenever $`b=\mathsf{false}`.

*Further reading.* Girard, “Linear Logic” (1987); Wadler, “Linear types can change the world!” (1990); Walker, “Substructural Type Systems”, Chapter 1 of Pierce (ed.), _Advanced Topics in Types and Programming Languages_ (2005), whose dual-context presentation this chapter follows in spirit; Harper, _Practical Foundations for Programming Languages_. For Rust, the Rust Reference and the RustBelt project (Jung et al., 2018) give a real formal account; this chapter does not reproduce it.

# Sources and Formalization
%%%
tag := "ch28-notes"
number := false
%%%

Walker, “Substructural Type Systems”, in Pierce (ed.), _Advanced Topics in Types and Programming Languages_ (2005), Ch. 1; Girard (1987); Wadler (1990). [Source sections](lambda-card/index.html#lambda-sources)

* *Lemma 28.11 (Linear substitution).* Formulated in this book following Walker (ATTAPL Ch. 1). Paper proof only ([§28.6](chapter-28/index.html#ch28-s6)).
* *Lemma 28.12 (Unrestricted substitution).* Formulated in this book following Walker (ATTAPL Ch. 1). Paper proof only ([§28.6](chapter-28/index.html#ch28-s6)).
* *Lemma 28.13 (Unrestricted weakening).* Formulated in this book following Walker (ATTAPL Ch. 1). Paper proof only ([§28.6](chapter-28/index.html#ch28-s6)).
* *Lemma 28.14 (Linear variables occur once per branch choice).* Formulated in this book. Paper proof only ([§28.6](chapter-28/index.html#ch28-s6)).
* *Theorem 28.15 (Type safety and resource safety).* Formulated in this book following Walker (ATTAPL Ch. 1). Paper proof only ([§28.6](chapter-28/index.html#ch28-s6)).
* *Corollary 28.17 (Affine substitution and safety).* Formulated in this book. Paper proof only ([§28.7](chapter-28/index.html#ch28-s7)).

No Lean module covers this chapter yet; all results in this chapter are paper proofs.
