import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Computational Adequacy II: Fundamental Theorem and Proof" =>
%%%
tag := "ch36"
file := "chapter-36"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF), directly after [Chapter 35](chapter-35/index.html), which stated computational adequacy and defined the formal approximation relation $`\lhd_T`.

*Goal.* Prove the fundamental theorem for $`\lhd_T` by induction on typing derivations, and derive computational adequacy for PCF from it.

*Next.* [Chapter 37](chapter-37/index.html) uses adequacy to compare denotational and contextual equivalence, and asks the converse question of full abstraction (parallel or).
:::

*Lean 4* · Paper proof only (5 numbered results: Lemma 36.3, Lemma 36.4, Theorem 36.6, Theorem 36.7, Corollary 36.8; see [Sources and Formalization](chapter-36/index.html#ch36-notes)).

# Motivation: why the proof needs open terms
%%%
tag := "ch36-s0"
%%%

Chapter 35 stated computational adequacy (Theorem 35.2): if $`t` is a closed PCF term with $`\vdash t:\mathsf{Nat}` and $`\llbracket t\rrbracket =n`, then $`t\Downarrow\overline{n}`, and similarly at $`\mathsf{Bool}`. It reduced this to one claim: $`\llbracket t\rrbracket \lhd_T t` for every closed term $`t` of every type $`T`. At $`\mathsf{Nat}`, Definition 35.6 unfolds $`\llbracket t\rrbracket \lhd_{\mathsf{Nat}} t` into exactly the adequacy statement.

For a compiler engineer this is the familiar question “does the interpreter agree with the reference semantics?”, asked in the hard direction. Soundness (Theorem 34.11) says that whatever the evaluator produces, the mathematics predicts. Adequacy says that whatever the mathematics predicts at ground type, the evaluator actually produces. The second direction is harder because it must _construct_ an evaluation derivation, and for $`\mathsf{fix}` the derivation is built by unfolding a recursive definition an unknown number of times.

A naive proof by induction on the closed term $`t` fails at the first abstraction. To handle $`\lambda y{:}S.\,t_1` we must say something about the body $`t_1`, and $`t_1` has a free variable $`y`. The meaning $`\llbracket t_1\rrbracket ` needs an environment; the term $`t_1` needs a substitution to become closed. So the statement we prove by induction is about _open_ terms, with each free variable receiving a semantic element on the left of $`\lhd` and a closed term on the right, the two related. This is the same generalization as in the fundamental theorem of [Chapter 31](chapter-31/index.html), and the same move as [Chapter 3](chapter-03/index.html#ch03-s2)’s quantification over the final state inside the induction predicate.

# Related environments and closing substitutions
%%%
tag := "ch36-s1"
%%%

## A hand example first
%%%
tag := "ch36-s1-example"
%%%

*Example 36.1 (An application under related pairs).* Take the context $`y{:}\mathsf{Nat}\to\mathsf{Nat},\,x{:}\mathsf{Nat}` and the term $`y\,x`. Give the variables semantic values by the environment $`\rho(y)=i`, $`\rho(x)=5`, and closed terms by the substitution of $`I` for $`y` and $`\overline{5}` for $`x`, with $`i` the identity on $`\mathbb{N}_\bot` and $`I=\lambda z{:}\mathsf{Nat}.\,z` (Chapter 35, [§35.2](chapter-35/index.html#ch35-s2)).

1. Both pairs are related: $`i\lhd_{\mathsf{Nat}\to\mathsf{Nat}}I` by §35.2, and $`5\lhd_{\mathsf{Nat}}\overline{5}` since $`\overline{5}\Downarrow\overline{5}`.
2. The meaning of the term is $`\llbracket y\,x\rrbracket \rho=\rho(y)(\rho(x))=i(5)=5`.
3. The term after substitution is $`I\,\overline{5}`.
4. The arrow clause of $`i\lhd I`, applied to the related pair $`(5,\overline{5})`, gives $`i(5)\lhd_{\mathsf{Nat}}I\,\overline{5}`, i.e. $`I\,\overline{5}\Downarrow\overline{5}`.

The argument used nothing about $`i`, $`I`, $`5` or $`\overline{5}` except the two relations of step 1. The same four lines work for every related choice of values and closed terms. That uniformity is exactly what the application case of the general proof records.

## The formal definitions
%%%
tag := "ch36-s1-defs"
%%%

*Definition 36.2 (Closing substitution; related environment and substitution).* Let $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`.

1. A *closing substitution* for $`\Gamma` is a list $`\vec{u}=u_1,\ldots,u_k` of closed terms with $`\vdash u_i:T_i` for every $`i`.
2. For a term $`t`, the term $`[\vec{x}\mapsto\vec{u}]t` replaces each free occurrence of each $`x_i` in $`t` by $`u_i`.
3. An environment $`\rho` for $`\Gamma` (a map with $`\rho(x_i)\in\llbracket T_i\rrbracket `) and a closing substitution $`\vec{u}` for $`\Gamma` are _related_, written $`\rho\lhd_\Gamma\vec{u}`, if $`\rho(x_i)\lhd_{T_i}u_i` for every $`i\in\{1,\ldots,k\}`.

When $`k=0`, there is exactly one environment (the empty one) and one closing substitution (the empty list), and they are related vacuously.

*Lemma 36.3 (Closing substitutions).* Let $`\vec{u}` be a closing substitution for $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`.

* (a) If $`\Gamma\vdash t:T`, then $`\vdash[\vec{x}\mapsto\vec{u}]t:T`.
* (b) Substitution commutes with every term former; e.g. $`[\vec{x}\mapsto\vec{u}](t_1\,t_2)=([\vec{x}\mapsto\vec{u}]t_1)\,([\vec{x}\mapsto\vec{u}]t_2)` and $`[\vec{x}\mapsto\vec{u}](\mathsf{fix}\ t_1)=\mathsf{fix}\,([\vec{x}\mapsto\vec{u}]t_1)`.
* (c) If $`y\notin\{x_1,\ldots,x_k\}`, then $`[\vec{x}\mapsto\vec{u}](\lambda y{:}S.\,t_1)=\lambda y{:}S.\,[\vec{x}\mapsto\vec{u}]t_1`, and for every closed $`u`, $`[y\mapsto u]([\vec{x}\mapsto\vec{u}]t_1)=[\vec{x}\mapsto\vec{u},\,y\mapsto u]t_1`.

*Proof.*

1. Because every $`u_i` is closed, no variable capture can occur, and replacing the $`x_i` simultaneously or one at a time gives the same term.
2. Part (a) is the type-preserving substitution lemma of [Chapter 18](chapter-18/index.html) applied once per variable. For PCF its proof has one extra case, $`\mathsf{fix}`, which is handled like $`\mathsf{succ}`: one premise, no binder.
3. Part (b) is the definition of substitution, clause by clause.
4. Part (c): the abstraction clause of substitution passes under $`\lambda y` because no $`u_i` contains $`y` free; and since $`[\vec{x}\mapsto\vec{u}]t_1` contains no $`x_i` free, substituting $`u` for $`y` afterwards is the same as substituting all $`k+1` closed terms at once. $`\square`

## Admissibility, recalled in the form used here
%%%
tag := "ch36-s1-admissible"
%%%

The fixed-point case will need Scott induction ([Chapter 33, §33.4](chapter-33/index.html#ch33-s3)), which requires an admissible set. Chapter 35 proved the two facts we need; we restate them as one lemma about the sets that the proof uses.

*Lemma 36.4 (Approximation sets are admissible).* For every type $`T` and every closed term $`w` with $`\vdash w:T`, the set

$$`\mathcal{A}_w=\{d\in\llbracket T\rrbracket \mid d\lhd_T w\}`

contains $`\bot` and is closed under least upper bounds of increasing chains: if $`d_0\sqsubseteq d_1\sqsubseteq\cdots` and $`d_j\lhd_T w` for all $`j`, then $`\bigsqcup_j d_j\lhd_T w`. Hence $`\mathcal{A}_w` is admissible.

*Proof.* The first claim is Lemma 35.8(a), the second Lemma 35.8(b), both instantiated at the closed term $`w`. Admissibility in the sense of Chapter 33 (Definition 33.9) is precisely “contains $`\bot` and is closed under least upper bounds of chains”. $`\square`

Note what is fixed: the _term_ $`w`. Only the semantic element varies along the chain. Lemma 36.4 says nothing about a set in which the term changes from stage to stage.

We also use, unchanged, the *closure under evaluation* lemma of Chapter 35 (*Lemma 35.9*): if $`d\lhd_T t'` and every value of $`t'` is a value of $`t` (i.e. $`t'\Downarrow v` implies $`t\Downarrow v`), then $`d\lhd_T t`. It holds at every type $`T`, including function types.

# The fundamental theorem: statement and strategy
%%%
tag := "ch36-s2"
%%%

## A warm-up for the recursive case
%%%
tag := "ch36-s2-warmup"
%%%

*Example 36.5 (Fixed point by hand).* Let $`K=\mathsf{fix}\ G` be the closed term of Chapter 34, §34.1, with $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`. All relations in this example are at $`\mathsf{Nat}\to\mathsf{Nat}`; we omit the subscript. Assume (as the induction will provide) $`\llbracket G\rrbracket \lhd G` at the higher type. Let $`g_0=\bot` and $`g_{j+1}=\llbracket G\rrbracket (g_j)`.

1. $`g_0\lhd K` by Lemma 36.4 (first part).
2. Suppose $`g_j\lhd K`. The arrow clause of $`\llbracket G\rrbracket \lhd G` at the related pair $`(g_j,K)` gives $`g_{j+1}\lhd G\,K`.
3. Every value of $`G\,K` is a value of $`K` (rule B-Fix, [§35.3](chapter-35/index.html#ch35-s3)), so Lemma 35.9 gives $`g_{j+1}\lhd K`.
4. By induction on $`j`, $`g_j\lhd K` for all $`j`, and Lemma 36.4 (second part) gives $`\llbracket K\rrbracket =\bigsqcup_j g_j\lhd K`.

The term $`K` is the same at every stage; only the semantic element climbs the chain. Scott induction packages steps 1–4: for a continuous $`f` on a domain $`D` and an admissible $`\mathcal{A}\subseteq D`, if $`f(d)\in\mathcal{A}` for every $`d\in\mathcal{A}`, then $`\mathrm{lfp}(f)\in\mathcal{A}` (Theorem 33.10).

## Statement
%%%
tag := "ch36-s2-statement"
%%%

*Theorem 36.6 (Fundamental theorem for the formal approximation relation).* Let $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k` and $`\Gamma\vdash t:T`. For every environment $`\rho` for $`\Gamma` and every closing substitution $`\vec{u}` for $`\Gamma`, if $`\rho\lhd_\Gamma\vec{u}` then

$$`\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t.`

This is Theorem 30 of the Cambridge notes (“fundamental property”). Its shape is that of the fundamental theorem of [Chapter 31](chapter-31/index.html): every well-typed term is related to itself — here its meaning on the left and its closed instance on the right.

## Proof strategy overview
%%%
tag := "ch36-s2-strategy"
%%%

* *What we induct on.* The typing derivation $`\mathcal{D}` of $`\Gamma\vdash t:T`, not the type $`T`. The relation $`\lhd_T` itself was defined by recursion on types in Chapter 35; the theorem is proved by induction on derivations.
* *Why plain induction fails.* If $`\rho,\vec{u}` were fixed before the induction, the abstraction case would be stuck: its premise lives in the larger context $`\Gamma,y{:}S`, and the pair $`(d,u)` for $`y` is chosen only _inside_ the case (Exercise 36.3). So $`\rho` and $`\vec{u}` are universally quantified _inside_ the induction predicate.
* *Where the real work is.* Variables, constants and arithmetic are bookkeeping. Application uses the arrow clause directly. Abstraction uses the generalized hypothesis on an extended pair plus Lemma 35.9. Fixed point uses Scott induction on the admissible set $`\mathcal{A}_w` of Lemma 36.4 plus one unfolding by B-Fix.

The induction predicate on a derivation with conclusion $`\Gamma\vdash t:T` is

$$`P(\Gamma\vdash t:T)\coloneqq\forall\rho,\ \forall\vec{u},\ \rho\lhd_\Gamma\vec{u}\Rightarrow\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t.`

# Step-by-step proof: the non-recursive cases
%%%
tag := "ch36-s3"
%%%

In each case fix $`\rho` and $`\vec{u}` with $`\rho\lhd_\Gamma\vec{u}`. For any term $`t'` write $`t'^{*}` for $`[\vec{x}\mapsto\vec{u}]t'`. The clauses of $`\llbracket\cdot\rrbracket ` are those of Definition 34.8 and the evaluation rules those of Definition 34.4.

For a first reading of Theorem 36.6, track the two sides of the relation. In T-Abs, choose $`d\lhd_S u` for the new variable $`y`. Extend the environment to $`\rho[y\mapsto d]` and the substitution to $`(\vec{u},u)`. They are still related, so the induction hypothesis applies to the body.

In [T-Fix](chapter-36/index.html#ch36-s4), let $`f` be the meaning of the operand and $`h` its closed instance. Keep $`w=\mathsf{fix}\ h` fixed on the right as the left climbs from $`\bot`. Given $`d\lhd_T w`, the arrow clause gives $`f(d)\lhd_T h\,w`. Since every value of $`h\,w` is a value of $`w` by B-Fix, Lemma 35.9 gives $`f(d)\lhd_T w` again. By admissibility (Lemma 36.4), Scott induction now gives $`\mathrm{lfp}(f)\lhd_T w`.

:::disclosure
Second reading: remaining non-recursive cases of Theorem 36.6 (variables through conditionals)

*Variable.* $`t=x_i`, $`T=T_i`.

1. $`\llbracket x_i\rrbracket \rho=\rho(x_i)` and $`x_i^{*}=u_i`.
2. The assumption $`\rho\lhd_\Gamma\vec{u}` gives $`\rho(x_i)\lhd_{T_i}u_i`, which is the claim.

*Constants.* $`t=0`.

1. $`\llbracket 0\rrbracket \rho=0` and $`0^{*}=0`.
2. By Definition 35.6 at $`\mathsf{Nat}`, we must show: for every $`n`, if $`0=n` then $`0\Downarrow\overline{n}`. The only such $`n` is $`0`, and $`0\Downarrow 0` by B-Value. The constants $`\mathsf{true}`, $`\mathsf{false}` are identical at $`\mathsf{Bool}`.

*Successor.* $`t=\mathsf{succ}\ t_1`, induction hypothesis: $`\llbracket t_1\rrbracket \rho\lhd_{\mathsf{Nat}}t_1^{*}`.

1. Suppose $`\llbracket \mathsf{succ}\ t_1\rrbracket \rho=m`. Since the successor of $`\bot` is $`\bot`, $`\llbracket t_1\rrbracket \rho=n` with $`m=n+1`.
2. The induction hypothesis gives $`t_1^{*}\Downarrow\overline{n}`.
3. B-Succ gives $`\mathsf{succ}\ t_1^{*}\Downarrow\overline{n+1}`, and $`(\mathsf{succ}\ t_1)^{*}=\mathsf{succ}\ t_1^{*}` by Lemma 36.3(b).

*Predecessor.* $`t=\mathsf{pred}\ t_1`, same induction hypothesis.

1. If $`\llbracket \mathsf{pred}\ t_1\rrbracket \rho=n`, then $`\llbracket t_1\rrbracket \rho=n+1`, since the predecessor of $`0` and of $`\bot` is $`\bot`.
2. The induction hypothesis gives $`t_1^{*}\Downarrow\mathsf{succ}\ \overline{n}`, and B-PredSucc gives $`\mathsf{pred}\ t_1^{*}\Downarrow\overline{n}`.

The zero test is Exercise 36.2.

*Conditional.* $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, induction hypotheses: $`\llbracket t_1\rrbracket \rho\lhd_{\mathsf{Bool}}t_1^{*}`, $`\llbracket t_2\rrbracket \rho\lhd_T t_2^{*}`, $`\llbracket t_3\rrbracket \rho\lhd_T t_3^{*}`.

1. If $`\llbracket t_1\rrbracket \rho=\bot`, then $`\llbracket t\rrbracket \rho=\bot`, and $`\bot\lhd_T t^{*}` by Lemma 36.4.
2. If $`\llbracket t_1\rrbracket \rho=\mathrm{tt}`, then $`\llbracket t\rrbracket \rho=\llbracket t_2\rrbracket \rho`, and the first induction hypothesis gives $`t_1^{*}\Downarrow\mathsf{true}`.
3. With that premise, B-IfTrue turns every derivation of $`t_2^{*}\Downarrow v` into one of $`t^{*}\Downarrow v`; so every value of $`t_2^{*}` is a value of $`t^{*}`.
4. Lemma 35.9 moves $`\llbracket t_2\rrbracket \rho\lhd_T t_2^{*}` to $`\llbracket t_2\rrbracket \rho\lhd_T t^{*}`.
5. The case $`\mathrm{ff}` is symmetric, using B-IfFalse and $`t_3`.

Because $`T` may be a function type, the clause of Definition 35.6 cannot be checked directly in step 4; Lemma 35.9 does it uniformly at every type.

:::

*Application.* $`t=t_1\,t_2`, premises $`\Gamma\vdash t_1:S\to T`, $`\Gamma\vdash t_2:S`.

1. The induction hypotheses give $`\llbracket t_1\rrbracket \rho\lhd_{S\to T}t_1^{*}` and $`\llbracket t_2\rrbracket \rho\lhd_S t_2^{*}`.
2. Apply the arrow clause of the first relation to the related pair $`(\llbracket t_2\rrbracket \rho,\,t_2^{*})`: $`\llbracket t_1\rrbracket \rho\,(\llbracket t_2\rrbracket \rho)\lhd_T t_1^{*}\,t_2^{*}`.
3. The left side is $`\llbracket t_1\,t_2\rrbracket \rho`; the right side is $`(t_1\,t_2)^{*}` by Lemma 36.3(b).

This is Example 36.1 with the specific pairs replaced by arbitrary related ones.

*Abstraction.* $`t=\lambda y{:}S.\,t_1`, premise $`\Gamma,y{:}S\vdash t_1:U`, $`T=S\to U`. Rename $`y` if necessary so that $`y\notin\{x_1,\ldots,x_k\}`. The induction hypothesis is

$$`P(\Gamma,y{:}S\vdash t_1:U):\quad\forall\rho',\ \forall\vec{u}',\ \rho'\lhd_{\Gamma,y:S}\vec{u}'\Rightarrow\llbracket t_1\rrbracket \rho'\lhd_U[\vec{x},y\mapsto\vec{u}']t_1.`

1. By Lemma 36.3(c), $`t^{*}=\lambda y{:}S.\,t_1^{*}`. Fix a related pair $`d\lhd_S u`. We must show $`\llbracket t\rrbracket \rho\,(d)\lhd_U(\lambda y{:}S.\,t_1^{*})\,u`.
2. By the abstraction clause, $`\llbracket t\rrbracket \rho\,(d)=\llbracket t_1\rrbracket (\rho[y\mapsto d])`.
3. $`\rho[y\mapsto d]\lhd_{\Gamma,y:S}(\vec{u},u)`: at each $`x_i` by assumption, at $`y` because $`d\lhd_S u`.
4. Apply the induction hypothesis to this _extended_ pair: $`\llbracket t_1\rrbracket (\rho[y\mapsto d])\lhd_U[\vec{x}\mapsto\vec{u},\,y\mapsto u]t_1`, and this term is $`[y\mapsto u]t_1^{*}` by Lemma 36.3(c).
5. Every value of $`[y\mapsto u]t_1^{*}` is a value of $`(\lambda y{:}S.\,t_1^{*})\,u`: B-App has first premise $`\lambda y{:}S.\,t_1^{*}\Downarrow\lambda y{:}S.\,t_1^{*}` (an abstraction is a value) and second premise $`[y\mapsto u]t_1^{*}\Downarrow v`.
6. Lemma 35.9, applied to steps 4 and 5, gives $`\llbracket t\rrbracket \rho\,(d)\lhd_U(\lambda y{:}S.\,t_1^{*})\,u`. Since $`(d,u)` was arbitrary, $`\llbracket t\rrbracket \rho\lhd_{S\to U}t^{*}`.

Step 4 is where the generalization pays: the induction hypothesis is used at a pair that did not exist when the case began.

# Step-by-step proof: the fixed-point case
%%%
tag := "ch36-s4"
%%%

*Fixed point.* The derivation ends with T-Fix: $`t=\mathsf{fix}\ t_1`, premise $`\Gamma\vdash t_1:T\to T`. The induction hypothesis is

$$`P(\Gamma\vdash t_1:T\to T):\quad\forall\rho',\ \forall\vec{u}',\ \rho'\lhd_\Gamma\vec{u}'\Rightarrow\llbracket t_1\rrbracket \rho'\lhd_{T\to T}[\vec{x}\mapsto\vec{u}']t_1.`

Write $`f=\llbracket t_1\rrbracket \rho`, $`h=t_1^{*}`, $`w=\mathsf{fix}\ h`. By Lemma 36.3(a)–(b), $`w=(\mathsf{fix}\ t_1)^{*}`, $`\vdash h:T\to T` and $`\vdash w:T`, both closed.

1. By the fixed-point clause, $`\llbracket \mathsf{fix}\ t_1\rrbracket \rho=\mathrm{lfp}(f)`, with $`f` continuous on $`\llbracket T\rrbracket `. We must show $`\mathrm{lfp}(f)\lhd_T w`.
2. Apply the induction hypothesis to the given pair $`\rho,\vec{u}`: $`f\lhd_{T\to T}h`.
3. Let $`\mathcal{A}=\mathcal{A}_w=\{d\in\llbracket T\rrbracket \mid d\lhd_T w\}`. By Lemma 36.4, $`\mathcal{A}` is admissible.
4. By Scott induction (Theorem 33.10) for $`f` and $`\mathcal{A}`, it suffices to show $`\forall d\in\mathcal{A},\ f(d)\in\mathcal{A}`. Fix $`d` with $`d\lhd_T w`.
5. Apply the arrow clause of step 2 to the related pair $`(d,w)`: $`f(d)\lhd_T h\,w`.
6. By B-Fix, a derivation of $`h\,(\mathsf{fix}\ h)\Downarrow v` becomes a derivation of $`\mathsf{fix}\ h\Downarrow v`. Since $`\mathsf{fix}\ h=w`, every value of $`h\,w` is a value of $`w`.
7. Lemma 35.9 applied to step 5 with step 6 gives $`f(d)\lhd_T w`, i.e. $`f(d)\in\mathcal{A}`.
8. Scott induction gives $`\mathrm{lfp}(f)\in\mathcal{A}`, i.e. $`\llbracket \mathsf{fix}\ t_1\rrbracket \rho\lhd_T(\mathsf{fix}\ t_1)^{*}`.

This completes the induction and proves Theorem 36.6. $`\square`

In step 5 the term $`w` appears twice: as the term being approximated and as the argument given to $`h`. This works because $`\mathcal{A}` is the set for the single term $`w`; if the term were allowed to change stage by stage, Lemma 36.4 would not apply. Step 6 is the only use of B-Fix in the whole proof, as §35.1 predicted there must be one (Exercise 36.4).

# Computational adequacy
%%%
tag := "ch36-s5"
%%%

*Theorem 36.7 (Computational adequacy; Theorem 35.2).* Let $`t` be closed. If $`\vdash t:\mathsf{Nat}` and $`\llbracket t\rrbracket =n`, then $`t\Downarrow\overline{n}`. If $`\vdash t:\mathsf{Bool}` and $`\llbracket t\rrbracket =\mathrm{tt}` (resp. $`\mathrm{ff}`), then $`t\Downarrow\mathsf{true}` (resp. $`t\Downarrow\mathsf{false}`).

*Proof strategy.* Instantiate Theorem 36.6 at the empty context and unfold Definition 35.6 at ground type.

*Proof.*

1. Apply Theorem 36.6 with $`k=0`. The empty environment and empty substitution are related, since Definition 36.2 then requires nothing.
2. The empty substitution leaves $`t` unchanged, so $`\llbracket t\rrbracket \lhd_{\mathsf{Nat}}t`.
3. Definition 35.6 at $`\mathsf{Nat}`, used with $`n=\llbracket t\rrbracket `, gives $`t\Downarrow\overline{n}`.
4. At $`\mathsf{Bool}`, the clause gives $`t\Downarrow\mathsf{true}` from $`\mathrm{tt}` and $`t\Downarrow\mathsf{false}` from $`\mathrm{ff}`. $`\square`

For $`K\,\overline{1}`, the approximation computation of Chapter 34 gives $`\llbracket K\,\overline{1}\rrbracket =0`, and Theorem 36.7 yields a derivation of $`K\,\overline{1}\Downarrow\overline{0}`. The derivation built by hand in Chapter 34 is one such derivation; the two accounts check each other.

*Corollary 36.8 (Ground divergence is exactly $`\bot`).* For closed $`\vdash t:\mathsf{Nat}`: $`\llbracket t\rrbracket =\bot` if and only if there is no $`v` with $`t\Downarrow v`.

*Proof.*

1. ($`\Leftarrow`, contrapositive.) If $`t\Downarrow v`, then $`v` has type $`\mathsf{Nat}` (Definition 34.4 forms $`t\Downarrow v` only at one shared type), so $`v=\overline{n}`. Soundness (Theorem 34.11) gives $`\llbracket t\rrbracket =n\ne\bot`.
2. ($`\Rightarrow`, contrapositive.) If $`\llbracket t\rrbracket \ne\bot`, then $`\llbracket t\rrbracket =n` for some $`n`, and Theorem 36.7 gives $`t\Downarrow\overline{n}`. $`\square`

Direction 1 uses soundness, direction 2 adequacy. The relation $`\bot\lhd_{\mathsf{Nat}}t` alone says nothing (Exercise 36.1).

## Soundness, adequacy, full abstraction
%%%
tag := "ch36-s5-tables"
%%%

*Table 36.1 (Soundness, computational adequacy, and full abstraction for PCF).*

:::table +header
*
  * Property
  * Direction of implication
  * Statement for PCF
  * Holds for PCF?
  * Where
*
  * Soundness
  * execution $`\Rightarrow` meaning
  * $`t\Downarrow v` implies $`\llbracket t\rrbracket =\llbracket v\rrbracket `
  * Yes
  * Theorem 34.11
*
  * Computational adequacy
  * meaning $`\Rightarrow` execution (ground types)
  * $`\llbracket t\rrbracket =n` implies $`t\Downarrow\overline{n}`
  * Yes
  * Theorem 36.7
*
  * Full abstraction
  * contextual equivalence $`\Leftrightarrow` semantic equality
  * $`t\cong_{\mathrm{ctx}}t'` iff $`\llbracket t\rrbracket =\llbracket t'\rrbracket `
  * No (only $`\Leftarrow` holds; parallel or)
  * Chapter 37
:::

The proof technique also deserves a contrast with Chapters 30–31 (Table 36.2):

*Table 36.2 (Three logical relations in Part 3).*

:::table +header
*
  * Logical relation
  * Arity / sides
  * Defined by
  * Fundamental theorem’s payoff
  * Recursion handled by
*
  * Unary (Ch. 30)
  * one term
  * recursion on types
  * strong normalization of STLC
  * no $`\mathsf{fix}` in the language
*
  * Binary (Ch. 31)
  * two semantic values
  * recursion on types
  * representation independence
  * no $`\mathsf{fix}`
*
  * Formal approximation $`\lhd_T` (Ch. 35–36)
  * semantic element vs. closed term
  * recursion on types
  * computational adequacy
  * Scott induction on admissible $`\mathcal{A}_w`
:::

# Scope, counterexamples and bridge
%%%
tag := "ch36-s6"
%%%

*What the theorem does not say.*

* _Only ground observations._ Adequacy is stated at $`\mathsf{Nat}` and $`\mathsf{Bool}`. At function types equal meanings do not give equal values.

*Example 36.9 (Same meaning, different values).* $`\lambda x{:}\mathsf{Nat}.\,x` and $`\lambda x{:}\mathsf{Nat}.\,(\lambda z{:}\mathsf{Nat}.\,z)\,x` both denote the identity on $`\mathbb{N}_\bot`. Each is a value and evaluates only to itself, and they are different terms. Equal meanings yield equal results only when the functions are applied to ground arguments and observed at ground type (the Further problem below).

* _Not quantitative._ Adequacy is an existence result. It gives no bound relating the approximation stage at which a number first appears to the size of the evaluation derivation. Observing $`\bot` for the first hundred stages proves nothing about divergence; one needs a proof that the limit is $`\bot`, and then Corollary 36.8 applies.
* _B-Fix is essential._ Removing B-Fix (the judgment $`\Downarrow^{-}` of §35.1) keeps every case of §36.4 but breaks step 6 of §36.5; $`K\,\overline{1}` then has meaning $`0` but no value (Exercise 36.4). Adequacy is a statement about the _pair_ (semantics, evaluator), not about the semantics alone.
* _Not the converse._ Adequacy implies that semantic equality entails contextual equivalence, but not that contextually equivalent terms have equal meanings.

*Bridge to Chapter 37.* Corollary 36.8 and the Further problem show that $`\llbracket t\rrbracket =\llbracket t'\rrbracket ` implies that $`t` and $`t'` agree in every ground observing context. [Chapter 37](chapter-37/index.html) asks whether the converse holds — whether the domain model has _only_ the distinctions programs can observe. The answer for PCF is no: the domain contains a parallel-or element that no PCF term defines, and it separates two terms that no PCF context can tell apart. That failure of full abstraction, and its repairs, close Part 3.

# Exercises
%%%
tag := "ch36-s7"
number := false
%%%

*36.1.* Let $`\vdash t:\mathsf{Nat}` and $`\llbracket t\rrbracket =\bot`. Does $`\llbracket t\rrbracket \lhd_{\mathsf{Nat}}t` by itself imply that $`t` has no value? Which theorem shows that it has none?

*36.2.* Write the zero-test case of Theorem 36.6 in the style of the successor case. Use B-IszeroZero and B-IszeroSucc.

*36.3.* Suppose $`\rho` and $`\vec{u}` were fixed before the induction, so that the property of a derivation with conclusion $`\Gamma\vdash t:T` were only $`\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t`. Which case of §36.4 can no longer be proved? Name the step that fails.

*36.4.* Replace $`\Downarrow` by $`\Downarrow^{-}` ([§35.1](chapter-35/index.html#ch35-s1)), which lacks B-Fix, in Definition 35.6, Lemmas 35.8 and 35.9, and the proof of Theorem 36.6. Which proofs still go through? Which step of §36.5 fails? Check against $`K\,\overline{1}`.

*Further problem.* Let $`t,t'` be closed of type $`\mathsf{Nat}\to\mathsf{Nat}` with $`\llbracket t\rrbracket =\llbracket t'\rrbracket `. Show that for every closed $`u` of type $`\mathsf{Nat}` and every $`n`, $`t\,u\Downarrow\overline{n}` if and only if $`t'\,u\Downarrow\overline{n}`.

::::proofExercise
Prove the fixed-point case of Theorem 36.6. Show which property of the approximations lets you pass to their least upper bound (§36.5).

:::disclosure
Proof outline

Induction on the typing derivation, with $`P(\Gamma\vdash t:T)\coloneqq\forall\rho,\ \forall\vec{u},\ \rho\lhd_\Gamma\vec{u}\Rightarrow\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t`. Application instantiates the arrow clause of the operator’s hypothesis with the operand’s pair. Abstraction applies the body’s hypothesis to an extended pair and returns with Lemma 35.9. The fixed point applies Scott induction to the admissible set $`\mathcal{A}_w` of Lemma 36.4 and unfolds once with B-Fix and Lemma 35.9. Adequacy is the case of the empty context.
:::
::::

# Reading for the Seminar
%%%
tag := "ch36-s8"
number := false
%%%

*Definitions · 10 minutes.* Write $`P` with its two inner quantifiers. Work Example 36.1 on the board and compare it with the application case.

*Joint proof · 30 minutes.* The fixed-point case. Begin with Example 36.5: $`g_0,g_1,g_2\lhd K`. Then one person sets up $`f,h,w,\mathcal{A}` (steps 1–4), another applies the induction hypothesis and B-Fix (steps 5–6), a third applies Lemma 35.9 and Scott induction (steps 7–8).

*Proof review · 20 minutes.* Derive Theorem 36.7 and apply it to $`K\,\overline{1}`. Locate the extended pair in the abstraction case. Use Exercise 36.4 to locate the one place B-Fix enters. Remaining cases (constants, pred, conditional) are self-study.

*Facilitator’s hint.* The term $`w` never changes. Only the semantic element moves along the increasing chain.

# Solutions and Further Reading
%%%
tag := "ch36-s9"
number := false
%%%

*36.1.* No. Lemma 36.4 gives $`\bot\lhd_{\mathsf{Nat}}t` for every closed $`t`. If $`t\Downarrow v`, then $`v=\overline{n}` and soundness (Theorem 34.11) gives $`\llbracket t\rrbracket =n`, contradicting $`\bot`. So $`t` has no value — by soundness, not adequacy (Corollary 36.8, direction 1).

*36.2.* $`t=\mathsf{iszero}\ t_1`, induction hypothesis $`\llbracket t_1\rrbracket \rho\lhd_{\mathsf{Nat}}t_1^{*}`. The meaning is $`\mathrm{tt}` if $`\llbracket t_1\rrbracket \rho=0`, $`\mathrm{ff}` if $`=n+1`, $`\bot` if $`=\bot`. If $`\mathrm{tt}`: the induction hypothesis gives $`t_1^{*}\Downarrow0`, B-IszeroZero gives $`\mathsf{iszero}\ t_1^{*}\Downarrow\mathsf{true}`. If $`\mathrm{ff}`: the induction hypothesis gives $`t_1^{*}\Downarrow\mathsf{succ}\ \overline{n}`, B-IszeroSucc gives $`\mathsf{false}`. The $`\bot` case has nothing to prove.

*36.3.* Abstraction, step 4. The induction hypothesis is needed at $`\rho[y\mapsto d]`, $`(\vec{u},u)`, where $`(d,u)` is chosen in step 1, after the induction hypothesis was formed. Moreover the premise has context $`\Gamma,y{:}S`; a fixed $`\rho` is not an environment for it, and fixing a value for $`y` in advance would fix $`d` too early.

*36.4.* Lemma 35.8 uses no evaluation rule and Lemma 35.9 uses only B-App, so both survive. §36.4 uses only B-Value, B-Succ, B-PredSucc, B-IszeroZero, B-IszeroSucc, B-IfTrue, B-IfFalse, B-App, all kept. Step 6 of §36.5 fails. For $`K`, $`\llbracket K\rrbracket \lhd K` under $`\Downarrow^{-}` would require $`K\,\overline{1}\Downarrow^{-}\overline{0}` at $`(1,\overline{1})`, but §35.1 showed $`K\,\overline{1}` has no $`\Downarrow^{-}` value.

*Further problem.* $`\llbracket t\,u\rrbracket =\llbracket t\rrbracket (\llbracket u\rrbracket )=\llbracket t'\rrbracket (\llbracket u\rrbracket )=\llbracket t'\,u\rrbracket `. If $`t\,u\Downarrow\overline{n}`, soundness gives $`\llbracket t'\,u\rrbracket =n`, and Theorem 36.7 gives $`t'\,u\Downarrow\overline{n}`. The converse is symmetric. Example 36.9 shows values may still differ.

*Further reading · Stages and derivations.* For $`t=\mathsf{fix}\ h:\mathsf{Nat}\to\mathsf{Nat}`, if a program computes $`f^{j}(\bot)(k)` and finds 3 at stage $`j`, then $`\llbracket t\,\overline{k}\rrbracket =3` and adequacy supplies a derivation of $`t\,\overline{k}\Downarrow\overline{3}`, but nothing relates $`j` to the derivation’s size. Step-indexed logical relations make such a relation explicit; they are beyond this book.

*Further reading · Full abstraction.* [Chapter 37, §37.5](chapter-37/index.html#ch37-s5) takes up the converse question; its Further Reading gives sources (Plotkin’s parallel or; game semantics).

# Sources and Formalization
%%%
tag := "ch36-notes"
number := false
%%%

Cambridge _Denotational Semantics_ lecture notes 2025–26 (version of 5 December 2024). [Cambridge notes](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *Definition 36.2 (Closing substitution).* Source: Cambridge notes, closing substitutions in the proof of Theorem 30.
* *Lemma 36.3 (Closing substitutions).* Source: substitution lemma ([Chapter 18](chapter-18/index.html); TAPL §9.3) extended with $`\mathsf{fix}`. Paper proof only ([§36.2](chapter-36/index.html#ch36-s1)).
* *Lemma 36.4 (Approximation sets are admissible).* Source: Cambridge notes, Lemmas 32–33 (repackaging Lemma 35.8). Paper proof only ([§36.2](chapter-36/index.html#ch36-s1)).
* *Theorem 36.6 (Fundamental theorem for the formal approximation relation).* Source: Cambridge notes, Theorem 30. Paper proof only ([§36.4](chapter-36/index.html#ch36-s3)–[§36.5](chapter-36/index.html#ch36-s4)).
* *Theorem 36.7 (Computational adequacy).* Source: Cambridge notes, Theorem 31 (= Theorem 35.2). Paper proof only ([§36.6](chapter-36/index.html#ch36-s5)).
* *Corollary 36.8 (Ground divergence is exactly $`\bot`).* Source: Cambridge notes, discussion after Theorem 31. Paper proof only ([§36.6](chapter-36/index.html#ch36-s5)).

No Lean module covers this chapter yet; all five numbered results are proved on paper.
