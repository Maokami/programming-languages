import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Unary Logical Relations and Strong Normalization of STLC" =>
%%%
tag := "ch30"
file := "chapter-30"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF) begins here with the first chapter on _logical relations_—a family of predicates (here unary) defined by structural recursion on types and proved to hold of every well-typed term.

*Limit of Chapter 29.* [Chapter 29](chapter-29/index.html) gathered progress and preservation into type safety: a closed well-typed term never gets stuck. Type safety does _not_ say that evaluation ever stops.

*Next.* [Chapter 31](chapter-31/index.html) replaces the unary predicate $`R_T` by a binary relation between two interpretations of a term and proves representation independence by the same two-layer pattern.
:::

*Lean 4* · Paper proof only (6 numbered results: Lemma 30.9, Corollary 30.10, Lemma 30.11, Lemma 30.13, Theorem 30.14, Corollary 30.15; see [Sources and Formalization](chapter-30/index.html#ch30-notes)).

# Motivation: safety is not termination
%%%
tag := "ch30-s1"
%%%

[Chapter 19, Theorem 19.8](chapter-19/index.html#ch19-s3) proved two facts for the simply typed language of [C.2–C.3](lambda-card/index.html#lambda-c2). First, a closed well-typed term is a value or can take a step. Second, a step preserves the type. Iterating these two facts gives the safety statement of [Chapter 29](chapter-29/index.html#ch29-s2): every term reachable from $`\vdash t:T` is a value or steps again.

This leaves two possibilities open: the run ends at a value, or it continues forever. Safety cannot tell them apart. An infinite run of well-typed terms violates neither progress nor preservation. In the untyped calculus of [C.1](lambda-card/index.html#lambda-c1) we have $`\Omega=(\lambda x.x\,x)(\lambda x.x\,x)\to\Omega`. [Chapter 21](chapter-21/index.html) adds $`\mathsf{fix}`, and with it a _well-typed_ term that diverges. Termination is therefore a property of a specific type system, and the type system must be used to prove it.

This chapter proves that in the pure simply typed lambda calculus (STLC) _every reduction sequence from a well-typed term is finite_. This holds for every reduction strategy and even for reductions inside the body of a lambda abstraction. The property is called *strong normalization*.

*Why plain induction fails.* The first attempt is induction on the typing derivation, with the claim “$`\Gamma\vdash t:T` implies $`t\in\mathrm{SN}`.” Consider the case T-App. The induction hypotheses give $`t_1\in\mathrm{SN}` and $`t_2\in\mathrm{SN}`. We must show $`t_1\,t_2\in\mathrm{SN}`. Suppose $`t_1` reduces to $`\lambda x{:}S.\,s` and $`t_2` reduces to $`u`. Then $`t_1\,t_2` reaches $`[x\mapsto u]s`. This term is not a subterm of $`t_1\,t_2`, and substitution can copy $`u` many times. Nothing we know about $`t_1` ensures that applying it to a normalizing argument gives a normalizing result.

*Example 30.1 (SN is not closed under application).* Let $`\delta=\lambda x.x\,x`. Then $`\delta\in\mathrm{SN}`, since it is a normal form. Yet $`\delta\,\delta=\Omega` does not normalize. Because $`\delta` is untyped, this example does not refute the typed theorem. It does show that the predicate “SN” is too weak to carry through the application case: the hypothesis “$`t_1\in\mathrm{SN}`” says nothing about $`t_1` _as a function_.

*Tait’s idea.* Strengthen the induction hypothesis so that at an arrow type it says what the term does _when applied_. At type $`T_1\to T_2`, a term is “reducible” if applying it to any reducible argument of type $`T_1` produces a reducible result of type $`T_2`. Such a predicate is defined by structural recursion on the _type_, and the main lemma is then proved by induction on the _typing derivation_. Every logical relation in Part 3 has this two-layer shape.

# The language and full reduction
%%%
tag := "ch30-s2"
%%%

To keep the proof focused, we work with the pure STLC over one base type. [§30.7](chapter-30/index.html#ch30-s7) explains how to add Booleans, natural numbers and products.

*Definition 30.2 (Syntax of $`\lambda_\to`).* The types and terms of pure STLC are

$$`T ::= \mathsf{B}\mid T\to T\qquad\qquad t ::= x\mid \lambda x{:}T.t\mid t\ t`

Here $`\mathsf{B}` is an uninhabited base type with no constants. Contexts, free variables, alpha-equivalence and capture-avoiding substitution are those of [C.1](lambda-card/index.html#lambda-c1) and [C.3](lambda-card/index.html#lambda-c3). Typing uses T-Var, T-Abs and T-App of [C.3](lambda-card/index.html#lambda-c3) without change.

Call-by-value evaluation from [C.1](lambda-card/index.html#lambda-c1) never steps under $`\lambda`. Strong normalization is a claim about _every_ reduction strategy, so we use the most liberal one-step relation available.

*Definition 30.3 (Full β-reduction).* The relation $`t\leadsto t'` is defined inductively by four rules:

$$`\frac{}{(\lambda x{:}T.t_{12})\,t_2\leadsto[x\mapsto t_2]t_{12}}\;\textsf{R-Beta}\qquad\frac{t_1\leadsto t_1'}{t_1\,t_2\leadsto t_1'\,t_2}\;\textsf{R-App1}`

$$`\frac{t_2\leadsto t_2'}{t_1\,t_2\leadsto t_1\,t_2'}\;\textsf{R-App2}\qquad\frac{t\leadsto t'}{\lambda x{:}T.t\leadsto\lambda x{:}T.t'}\;\textsf{R-Abs}`

The operand of R-Beta can be any term, and R-App2 does not require $`t_1` to be a value. Every CBV step (E-App1, E-App2, E-AppAbs) and every CBN step (N-App1, N-AppAbs) is a $`\leadsto`-step. We write $`t\leadsto^*t'` for the reflexive transitive closure of $`\leadsto`. The rule names R-\* are collected in [C.1](lambda-card/index.html#lambda-c1).

*Definition 30.4 (Strong normalization).* The set $`\mathrm{SN}` of strongly normalizing terms is defined inductively by the single rule

$$`\frac{\forall t'.\ (t\leadsto t' \Rightarrow t'\in\mathrm{SN})}{t\in\mathrm{SN}}\;\textsf{SN-Intro}`

Equivalently, $`t\in\mathrm{SN}` when there is no infinite reduction sequence $`t\leadsto t_1\leadsto t_2\leadsto\cdots`. For $`t\in\mathrm{SN}`, let $`\nu(t)\in\mathbb N` be the length of the longest reduction sequence starting from $`t`. Because every finite term has only finitely many subterms and therefore only finitely many one-step reducts, König’s lemma guarantees that $`\nu(t)` is finite and that $`t\leadsto t'` implies $`\nu(t')<\nu(t)`. Equivalently, every proof below that inducts on $`\nu(t)` can be phrased directly as induction on the accessibility derivation of $`t\in\mathrm{SN}` via SN-Intro.

*Example 30.5 (Strong normalization is stronger than CBV termination).* Let $`I=\lambda y{:}\mathsf{B}.y`. Consider $`(\lambda f{:}\mathsf{B}\to\mathsf{B}.\,\lambda z{:}\mathsf{B}.\,f\,(f\,z))\,I`. Since $`I` and the body are already normal, the only first step is R-Beta at the root, yielding $`\lambda z{:}\mathsf{B}.\,I\,(I\,z)`. Under R-Abs we may contract either the inner redex $`I\,z` or the outer redex $`I\,(I\,z)`; both reach $`\lambda z{:}\mathsf{B}.\,I\,z` and then the normal form $`\lambda z{:}\mathsf{B}.z`. Hence $`\nu=3`. By contrast, the CBV evaluation of [C.3](lambda-card/index.html#lambda-c3) stops after a single step at $`\lambda z{:}\mathsf{B}.\,I\,(I\,z)` because it is already a value.

*Definition 30.6 (Neutral term).* A term is *neutral* if it is not an abstraction, that is, if it is a variable $`x` or an application $`t_1\,t_2`. The key property is immediate: if $`n` is neutral, then $`n\,u` is never a redex at the root, so every one-step reduct of $`n\,u` comes from R-App1 inside $`n` or R-App2 inside $`u`.

# The reducibility predicate
%%%
tag := "ch30-s3"
%%%

*Definition 30.7 (Reducibility candidates $`R_T`; Tait).* Define a set $`R_T` of terms by structural recursion on the type $`T`:

$$`R_{\mathsf{B}} = \mathrm{SN}\qquad\qquad R_{T_1\to T_2}=\{\,t \mid \forall u\in R_{T_1}.\ t\,u\in R_{T_2}\,\}.`

A term in $`R_T` is called *reducible at $`T`*.

The definition is well founded because each clause on the right mentions only the strictly smaller types $`T_1` and $`T_2`. Notice two features: first, $`R_T` is an _untyped_ predicate—membership $`t\in R_T` does not require $`\Gamma\vdash t:T` (for instance, the closed normal form $`\lambda z{:}\mathsf{B}.z` lies in $`R_{\mathsf{B}}=\mathrm{SN}` even though its type is $`\mathsf{B}\to\mathsf{B}`); second, the arrow clause quantifies over the _whole_ set $`R_{T_1}`, including open terms. That quantification is what closes the gap exposed by Example 30.1 (Exercise 30.3 contrasts this with a typed, closed-term variant).

*Example 30.8 (The identity is reducible).* We check $`I=\lambda y{:}\mathsf{B}.y\in R_{\mathsf{B}\to\mathsf{B}}`. Take any $`u\in R_{\mathsf{B}}=\mathrm{SN}`. Every one-step reduct of $`I\,u` either contracts the root to $`u` (R-Beta) or reduces inside $`u` to $`I\,u'` with $`u\leadsto u'` (R-App2). By induction on $`\nu(u)`, every such reduct lies in $`\mathrm{SN}`, so $`I\,u\in\mathrm{SN}` by SN-Intro. Lemma 30.11 below generalizes this calculation to every abstraction.

*Table 30.1 (What $`\mathrm{SN}` and $`R_T` each carry).*

:::table +header
*
  * Aspect
  * Plain predicate $`\mathrm{SN}`
  * Reducibility $`R_T`
*
  * Defined by
  * induction on reduction (Definition 30.4)
  * structural recursion on the type $`T` (Definition 30.7)
*
  * Depends on $`T`?
  * no
  * yes
*
  * Arrow-type information
  * none
  * applying it to any reducible argument gives a reducible result
*
  * Closed under application?
  * no (Example 30.1)
  * yes, by definition at arrow types
*
  * Main lemma proved by
  * — (fails at T-App)
  * induction on typing derivations (Lemma 30.13)
:::

# Closure properties (CR1–CR3)
%%%
tag := "ch30-s4"
%%%

Suppose $`t\in R_{S\to T}`. Can we rule out an infinite reduction of $`t` (CR1)? Every step would also be possible in $`t\,x`. We could then use strong normalization at the smaller type $`T`, but the arrow clause only gives $`t\,x\in R_T` once we have $`x\in R_S`.

How can we get that first argument? Admit a neutral term whenever all its one-step reducts are reducible (CR3). A variable $`x` is neutral and has no steps to check.

Now suppose $`n` is neutral and all its one-step reducts belong to $`R_{S\to T}`. To prove CR3 at this arrow type, test $`n\,u` with $`u\in R_S`. What if the argument moves first? A step $`u\leadsto u'` leaves us with $`n\,u'`. To repeat the argument we need $`u'\in R_S`. CR2 guarantees this.

To use $`R_T` inside an induction on typing derivations, we need three structural properties of every set $`R_T`: every reducible term strongly normalizes, reducibility is preserved forward by reduction, and a neutral term is reducible whenever all of its one-step reducts are.

*Lemma 30.9 (Reducibility properties, CR1–CR3).* For every type $`T`:

* *(CR1)* $`R_T\subseteq\mathrm{SN}`.
* *(CR2)* If $`t\in R_T` and $`t\leadsto t'`, then $`t'\in R_T`.
* *(CR3)* If $`n` is neutral and every one-step reduct $`n'` of $`n` lies in $`R_T`, then $`n\in R_T`.

*Corollary 30.10 (Variables are reducible).* Every variable $`x` lies in $`R_T` for every type $`T`.

*Proof.* A variable is neutral and has no one-step reducts, so the premise of CR3 holds vacuously. $`\square`

*Proof strategy for Lemma 30.9.* All three properties are proved _together_ by structural induction on $`T`, with induction property $`P(T)\coloneqq\text{CR1}(T)\wedge\text{CR2}(T)\wedge\text{CR3}(T)`. Simultaneous induction is essential: the arrow case of CR1 needs a witness in $`R_{T_1}`, which comes from CR3 at $`T_1` (Corollary 30.10), while the arrow case of CR3 needs CR1 and CR2 at $`T_1`. No single property passes the arrow case alone. Inside the arrow case of CR3 there is a second, inner induction on $`\nu(u)`.

Watch what gets smaller. The outer induction proves all three properties together and passes from an arrow type to its component types. In the inner induction for CR3 the type stays fixed, but $`\nu(u')<\nu(u)` lets us handle the argument step. Later, the fundamental lemma (Lemma 30.13) starts a separate induction on the typing derivation, passing from a rule to its premises.

*Proof of Lemma 30.9.*

*Case $`T=\mathsf{B}`.* Here $`R_{\mathsf B}=\mathrm{SN}`.

1. *CR1.* Immediate since $`R_{\mathsf B}=\mathrm{SN}`.
2. *CR2.* If $`t\in\mathrm{SN}` and $`t\leadsto t'`, then inversion of SN-Intro gives $`t'\in\mathrm{SN}`.
3. *CR3.* The hypothesis states that every $`n'` with $`n\leadsto n'` lies in $`\mathrm{SN}`, which is the exact premise of SN-Intro, so $`n\in\mathrm{SN}`.

*Case $`T=T_1\to T_2`.* The induction hypotheses are $`P(T_1)` (CR1–CR3 for $`T_1`) and $`P(T_2)` (CR1–CR3 for $`T_2`).

4. *CR1.* Let $`t\in R_{T_1\to T_2}` and pick any variable $`x`. By CR3 for $`T_1` (vacuously, since $`x` is neutral with no reducts), $`x\in R_{T_1}`. By Definition 30.7, $`t\,x\in R_{T_2}`, and by CR1 for $`T_2`, $`t\,x\in\mathrm{SN}`. Any infinite reduction $`t\leadsto t_1\leadsto\cdots` lifts by R-App1 to an infinite reduction $`t\,x\leadsto t_1\,x\leadsto\cdots`, contradicting $`t\,x\in\mathrm{SN}`. Hence $`t\in\mathrm{SN}`.
5. *CR2.* Let $`t\in R_{T_1\to T_2}` and $`t\leadsto t'`. Fix $`u\in R_{T_1}`. Then $`t\,u\in R_{T_2}`, and R-App1 gives $`t\,u\leadsto t'\,u`. By CR2 for $`T_2`, $`t'\,u\in R_{T_2}`. Since $`u` was arbitrary, $`t'\in R_{T_1\to T_2}`.
6. *CR3.* Let $`n` be neutral with every one-step reduct $`n'` of $`n` in $`R_{T_1\to T_2}`. We must show $`n\,u\in R_{T_2}` for every $`u\in R_{T_1}`. By CR1 for $`T_1`, every $`u\in R_{T_1}` lies in $`\mathrm{SN}`, so $`\nu(u)` is defined. We prove $`Q(m)\coloneqq\forall u\in R_{T_1},\ \nu(u)=m\Rightarrow n\,u\in R_{T_2}` by strong induction on $`m\in\mathbb N`.
7. Fix $`u\in R_{T_1}` with $`\nu(u)=m`. The application $`n\,u` is neutral, so by CR3 for $`T_2` it suffices to show that every one-step reduct of $`n\,u` lies in $`R_{T_2}`. Because $`n` is not an abstraction, R-Beta does not apply at the root (Definition 30.6), leaving two cases:
   * (a) $`n\,u\leadsto n'\,u` by R-App1 with $`n\leadsto n'`. By hypothesis $`n'\in R_{T_1\to T_2}`, so Definition 30.7 gives $`n'\,u\in R_{T_2}`.
   * (b) $`n\,u\leadsto n\,u'` by R-App2 with $`u\leadsto u'`. By CR2 for $`T_1`, $`u'\in R_{T_1}`, and $`\nu(u')<\nu(u)=m`. The inner induction hypothesis $`Q(\nu(u'))` gives $`n\,u'\in R_{T_2}`.
8. Hence every reduct of $`n\,u` lies in $`R_{T_2}`, so CR3 for $`T_2` gives $`n\,u\in R_{T_2}`. Since $`u\in R_{T_1}` was arbitrary, $`n\in R_{T_1\to T_2}`. $`\square`

Look back at step 4: proving CR1 at an arrow type requires knowing that $`R_{T_1}` is nonempty. Corollary 30.10, derived from CR3, supplies a variable witness uniformly for every type $`T_1`—and later lets us instantiate Lemma 30.13 on open terms via the identity substitution, even when $`\mathsf B` has no closed inhabitants (Exercise 30.3). That is why CR1–CR3 are proved together.

*Backward closure (head expansion).* The fundamental lemma needs one more closure property: if the _contractum_ of a β-redex is reducible, then so is the redex itself. This is the logical-relation counterpart of the head-expansion lemma used for Small-to-Big correspondence in [Chapter 5](chapter-05/index.html).

*Lemma 30.11 (Weak head expansion).* Suppose $`[x\mapsto u]s\in R_{T_2}` and $`u\in\mathrm{SN}`. Then $`(\lambda x{:}T_1.s)\,u\in R_{T_2}`.

*Proof strategy.* The redex $`r=(\lambda x{:}T_1.s)\,u` is neutral, so by CR3 at $`T_2` it suffices to show that every one-step reduct of $`r` lies in $`R_{T_2}`. A reduct may reduce inside $`s` or inside $`u`. Substitution preserves one-step reduction in $`s` ($`s\leadsto s'\Rightarrow[x\mapsto u]s\leadsto[x\mapsto u]s'`) and preserves multi-step reduction in $`u` ($`u\leadsto u'\Rightarrow[x\mapsto u]s\leadsto^*[x\mapsto u']s`, proved in Exercise 30.4 by structural induction on $`s`). From the first fact and $`[x\mapsto u]s\in\mathrm{SN}` (CR1), any infinite reduction of $`s` would lift to an infinite reduction of $`[x\mapsto u]s`, so $`s\in\mathrm{SN}` as well. Thus both $`\nu(s)` and $`\nu(u)` are finite natural numbers, and we induct lexicographically on the pair $`(\nu(s),\nu(u))\in\mathbb N\times\mathbb N`: either $`\nu(s)` strictly decreases, or $`\nu(s)` stays fixed and $`\nu(u)` strictly decreases.

*Proof.* We prove by lexicographic induction on $`(\nu(s),\nu(u))` that for all $`s,u\in\mathrm{SN}` with $`[x\mapsto u]s\in R_{T_2}`, we have $`(\lambda x{:}T_1.s)\,u\in R_{T_2}`.

1. Let $`r=(\lambda x{:}T_1.s)\,u`. Since $`r` is an application, it is neutral. By CR3 at $`T_2`, it suffices to show $`r'\in R_{T_2}` for every $`r'` with $`r\leadsto r'`.
2. By inversion on $`\leadsto` (Definition 30.3), there are three cases:
   * (a) *R-Beta.* $`r'=[x\mapsto u]s`. This lies in $`R_{T_2}` by hypothesis.
   * (b) *R-App1 above R-Abs.* $`r'=(\lambda x{:}T_1.s')\,u` with $`s\leadsto s'`. By Exercise 30.4, $`[x\mapsto u]s\leadsto[x\mapsto u]s'`, so CR2 gives $`[x\mapsto u]s'\in R_{T_2}`. Also $`s'\in\mathrm{SN}` with $`\nu(s')<\nu(s)`, so the pair $`(\nu(s'),\nu(u))` is lexicographically smaller than $`(\nu(s),\nu(u))`, and the induction hypothesis gives $`r'\in R_{T_2}`.
   * (c) *R-App2.* $`r'=(\lambda x{:}T_1.s)\,u'` with $`u\leadsto u'`. By Exercise 30.4, $`[x\mapsto u]s\leadsto^*[x\mapsto u']s` (one step for each free occurrence of $`x` in $`s`, possibly zero). Applying CR2 once per step gives $`[x\mapsto u']s\in R_{T_2}`. Since $`u'\in\mathrm{SN}` and $`\nu(u')<\nu(u)` while $`\nu(s)` is unchanged, the pair $`(\nu(s),\nu(u'))` is lexicographically smaller than $`(\nu(s),\nu(u))`, and the induction hypothesis gives $`r'\in R_{T_2}`.
3. Therefore every one-step reduct of $`r` lies in $`R_{T_2}`, so CR3 gives $`r\in R_{T_2}`. $`\square`

*Why $`u\in\mathrm{SN}` is indispensable.* Case (c) is the exact place where $`u\in\mathrm{SN}` is used. If $`x\notin\mathrm{FV}(s)`, then $`u` disappears from $`[x\mapsto u]s=s`. Reducibility of the contractum then says nothing about $`u`, and an untyped divergent $`u` would prevent $`(\lambda x{:}T_1.s)\,u` from normalizing (Exercise 30.5). In the fundamental lemma below we always have $`u\in R_{T_1}\subseteq\mathrm{SN}`, so the hypothesis is always satisfied.

# The fundamental lemma
%%%
tag := "ch30-s5"
%%%

Just as in the computational-adequacy proof of [Chapter 36, Definition 36.2](chapter-36/index.html#ch36-s1), an induction over typing derivations must pass through the body of an abstraction, which has a free variable. We therefore prove a statement about open terms under every suitable substitution.

*Definition 30.12 (Reducible substitution).* Let $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`. A *reducible substitution* for $`\Gamma` is a list $`\gamma=u_1,\ldots,u_k` of terms (not necessarily closed) with $`u_i\in R_{T_i}` for each $`i`. We write $`\gamma\models\Gamma`, write $`\gamma(t)` for the simultaneous capture-avoiding substitution $`[\vec x\mapsto\vec u]t`, and write $`\gamma,x{\mapsto}u` for the extension of $`\gamma` to $`\Gamma,x{:}T_1`.

Because the $`u_i` may contain free variables, the abstraction case must rename the bound variable to a fresh name: choose $`x\notin\mathrm{dom}(\Gamma)\cup\bigcup_i\mathrm{FV}(u_i)`, as permitted by the alpha-equivalence convention of [C.1](lambda-card/index.html#lambda-c1). Then $`\gamma(\lambda x{:}T_1.s)=\lambda x{:}T_1.\gamma(s)` and $`[x\mapsto u](\gamma(s))=(\gamma,x{\mapsto}u)(s)`. (By contrast, [Chapter 36](chapter-36/index.html#ch36-s1) uses only closed terms $`u_i`, where no variable capture can occur.)

*Lemma 30.13 (Fundamental lemma).* If $`\Gamma\vdash t:T`, then for every reducible substitution $`\gamma\models\Gamma`, we have $`\gamma(t)\in R_T`.

*Proof strategy.* Induct on the typing derivation $`\mathcal D`, with the induction property

$$`P(\Gamma\vdash t:T)\;\coloneqq\;\forall\gamma.\ \gamma\models\Gamma\Rightarrow\gamma(t)\in R_T.`

The substitution $`\gamma` is quantified _inside_ $`P`. The T-Abs case applies the induction hypothesis for the body to an _extended_ substitution $`\gamma,x{\mapsto}u` for an arbitrary $`u\in R_{T_1}`, not to the $`\gamma` fixed at the start of the case. This is the same quantifier placement used for the final state in [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2).

*Proof.* Fix $`\gamma\models\Gamma` in each case.

1. *Case T-Var.* Then $`t=x_i` and $`T=T_i`. By definition of $`\gamma\models\Gamma`, $`\gamma(x_i)=u_i\in R_{T_i}`.
2. *Case T-App.* Then $`t=t_1\,t_2` with premises $`\Gamma\vdash t_1:T_{11}\to T` and $`\Gamma\vdash t_2:T_{11}`. The induction hypotheses give $`\gamma(t_1)\in R_{T_{11}\to T}` and $`\gamma(t_2)\in R_{T_{11}}`. By the arrow clause of Definition 30.7, $`\gamma(t_1)\,\gamma(t_2)=\gamma(t_1\,t_2)\in R_T`. (This is the exact case that failed in §30.1; the definition of $`R_T` makes it immediate.)
3. *Case T-Abs.* Then $`t=\lambda x{:}T_1.s` and $`T=T_1\to T_2`, with premise $`\Gamma,x{:}T_1\vdash s:T_2`, where $`x` is chosen fresh as above so that $`\gamma(\lambda x{:}T_1.s)=\lambda x{:}T_1.\gamma(s)`. By Definition 30.7 we must show: for every $`u\in R_{T_1}`, $`(\lambda x{:}T_1.\gamma(s))\,u\in R_{T_2}`.
4. Fix $`u\in R_{T_1}`. Then $`(\gamma,x{\mapsto}u)\models\Gamma,x{:}T_1`. Instantiating the induction hypothesis for the premise at this extended substitution gives $`(\gamma,x{\mapsto}u)(s)=[x\mapsto u](\gamma(s))\in R_{T_2}`.
5. By CR1 (Lemma 30.9), $`u\in\mathrm{SN}`. Lemma 30.11 therefore gives $`(\lambda x{:}T_1.\gamma(s))\,u\in R_{T_2}`.
6. Since $`u\in R_{T_1}` was arbitrary, $`\gamma(\lambda x{:}T_1.s)\in R_{T_1\to T_2}`. $`\square`

*Theorem 30.14 (Strong normalization of STLC).* If $`\Gamma\vdash t:T` in $`\lambda_\to`, then $`t\in\mathrm{SN}`.

*Proof.*

1. Let $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`, and let $`\mathrm{id}` be the identity substitution mapping each $`x_i` to itself.
2. By Corollary 30.10, $`x_i\in R_{T_i}` for every $`i`, so $`\mathrm{id}\models\Gamma`.
3. Lemma 30.13 gives $`\mathrm{id}(t)=t\in R_T`.
4. CR1 (Lemma 30.9) gives $`t\in\mathrm{SN}`. $`\square`

*Corollary 30.15 (Call-by-value evaluation terminates).* If $`\vdash t:T` is a closed well-typed term of $`\lambda_\to`, then every CBV evaluation sequence $`t\to t_1\to\cdots` is finite and ends at a value.

*Proof.* Every CBV step $`\to` is a full β-step $`\leadsto` (Definition 30.3), so an infinite CBV sequence would contradict Theorem 30.14. By preservation and progress ([Chapter 19, Theorem 19.8](chapter-19/index.html#ch19-s3)), every reachable term stays closed and well typed, so the final normal form is a value. (Because $`\mathsf{B}` is uninhabited in pure $`\lambda_\to`, no closed term has type $`\mathsf{B}`, so every closed well-typed term has an arrow type and evaluates to an abstraction; when Booleans or natural numbers are added as in §30.7, the same argument yields Boolean or numeric values as well.) $`\square`

# How the pieces fit
%%%
tag := "ch30-s6"
%%%

Table 30.2 summarizes the dependency chain of the strong normalization proof, and Table 30.3 contrasts syntactic type safety with strong normalization.

*Table 30.2 (Architecture of the strong normalization proof).*

:::table +header
*
  * Step
  * Statement
  * Induction used
  * Uses
*
  * (1)
  * CR1: $`R_T\subseteq\mathrm{SN}`
  * simultaneous on $`T`
  * CR3 at $`T_1` (variable witness)
*
  * (2a)
  * CR2: forward closure
  * on $`T`
  * —
*
  * (2b)
  * CR3: neutral closure
  * on $`T`, inner on $`\nu(u)`
  * CR1, CR2 at $`T_1`
*
  * (2c)
  * Weak head expansion (Lemma 30.11)
  * lexicographic on $`(\nu(s),\nu(u))`
  * CR2, CR3, Exercise 30.4
*
  * (3)
  * Fundamental lemma (Lemma 30.13)
  * on typing derivation
  * Definition 30.7, Lemma 30.11
*
  * (4)
  * Strong normalization (Theorem 30.14)
  * —
  * identity substitution, CR1
:::

*Table 30.3 (Type safety versus strong normalization).*

:::table +header
*
  * Aspect
  * Progress + Preservation ([Ch. 19](chapter-19/index.html), [Ch. 29](chapter-29/index.html))
  * Strong normalization (Theorem 30.14)
*
  * Claim
  * never gets stuck
  * never reduces infinitely
*
  * Target terms
  * closed, well-typed terms
  * open or closed, well-typed terms
*
  * Reduction relation
  * CBV $`\to`
  * every strategy, full $`\leadsto`
*
  * Proof technique
  * induction on derivations + inversion + substitution lemma
  * unary logical relation + fundamental lemma
*
  * Survives $`\mathsf{fix}` ([Ch. 21](chapter-21/index.html))?
  * yes
  * no
*
  * Survives references ([Ch. 25](chapter-25/index.html))?
  * yes (with $`\Sigma`)
  * no (Landin’s knot)
:::

# Scope, counterexamples, and bridge to Chapter 31
%%%
tag := "ch30-s7"
%%%

Four boundaries mark the scope of Theorem 30.14 and point to extensions.

* *General recursion breaks SN.* The operator $`\mathsf{fix}` of [Chapter 21](chapter-21/index.html) is well typed at every $`T\to T`, and $`\mathsf{fix}\,(\lambda x{:}T.x)` reduces to itself forever. The fundamental lemma fails in the case T-Fix: we would need $`\mathsf{fix}\,f\in R_T` from $`f\in R_{T\to T}`, which is circular (Exercise 30.8). [Chapters 33–36](chapter-33/index.html) respond by replacing termination predicates with _formal approximation_ relations indexed by domain elements.
* *Recursive types break SN.* With a negative recursive type $`\mu X.X\to\mathsf{B}` ([Chapter 21](chapter-21/index.html)), the self-application term $`\delta` of Example 30.1 becomes typable, and Definition 30.7 is no longer well founded on the structure of types.
* *Base types and products.* To add Bool and Nat ([C.2](lambda-card/index.html#lambda-c2)), set $`R_{\mathsf{Bool}}=R_{\mathsf{Nat}}=\mathrm{SN}`. Constants are normal forms, and $`\mathsf{if}`, $`\mathsf{succ}`, $`\mathsf{pred}`, $`\mathsf{iszero}` each receive a head-expansion lemma (Exercise 30.6). Neutrality must then exclude _every_ introduction form (abstractions, Booleans, numerals, pairs) so that CR3 continues to hold. For products ([C.4](lambda-card/index.html#lambda-c4)), set $`R_{T_1\times T_2}=\{t\mid t.1\in R_{T_1}\text{ and }t.2\in R_{T_2}\}` (Exercise 30.7).
* *System F.* For System F ([Chapter 26](chapter-26/index.html)), quantifying $`R_{\forall X.T}` over all _sets of terms satisfying CR1–CR3_ (Girard’s reducibility candidates) yields strong normalization of System F. That is why CR1–CR3 are packaged and named together.

*Table 30.4 (Unary versus binary logical relations).*

:::table +header
*
  * Aspect
  * Unary (this chapter)
  * Binary ([Chapter 31](chapter-31/index.html))
*
  * Object at type $`T`
  * a set $`R_T` of terms
  * a relation $`\mathcal R_T` on pairs of meanings
*
  * Arrow clause
  * $`u\in R_{T_1}\Rightarrow t\,u\in R_{T_2}`
  * $`d\mathrel{\mathcal R_{T_1}}d'\Rightarrow \varphi(d)\mathrel{\mathcal R_{T_2}}\varphi'(d')`
*
  * Base clause
  * $`\mathrm{SN}` (every reduction path finite)
  * chosen relation $`R` at $`X`; equality at $`\mathsf{Nat}`
*
  * Fundamental theorem
  * every typed term lies in $`R_T` under any $`\gamma\models\Gamma`
  * every typed term is related to itself in related environments
*
  * Typical payoff
  * strong normalization, termination
  * representation independence, parametricity, program equivalence
*
  * Context generalization
  * one reducible substitution $`\gamma\models\Gamma`
  * a pair of related environments $`\rho\mathrel{\mathcal R_\Gamma}\rho'`
:::

*Bridge to Chapter 31.* [Chapter 31](chapter-31/index.html) doubles the arity of the logical relation: instead of testing one term for strong normalization, it relates two interpretations of an abstract counter. Even its first-order warm-up ([Chapter 31, Lemma 31.3](chapter-31/index.html#ch31-s1)) already exhibits the same quantifier move: quantifying over _all_ related pairs inside $`Q(k)` plays the exact role that quantifying over $`\gamma` inside $`P` played in Lemma 30.13.

# Exercises
%%%
tag := "ch30-s8"
number := false
%%%

*30.1 (★).* Show that $`\mathrm{SN}` is closed under $`\leadsto` and under taking subterms.

*30.2 (★).* Compute $`\nu(t_0)` for $`t_0=(\lambda f{:}\mathsf B\to\mathsf B.\,f\,(f\,y))\,(\lambda z{:}\mathsf B.z)`, and list all maximal $`\leadsto`-reduction paths starting from $`t_0`.

*30.3 (★★).* Compare Definition 30.7 with a _typed, closed-term_ variant defined by $`R_{\mathsf B}^{\mathrm{typed}}=\{t\mid \varnothing\vdash t:\mathsf B\text{ and }t\in\mathrm{SN}\}` and $`R_{T_1\to T_2}^{\mathrm{typed}}=\{t\mid \varnothing\vdash t:T_1\to T_2\text{ and }\forall u\in R_{T_1}^{\mathrm{typed}}.\ t\,u\in R_{T_2}^{\mathrm{typed}}\}` (without an explicit $`t\in\mathrm{SN}` clause at arrow types). Explain (a) why restricting Definition 30.7 itself to closed terms does _not_ make $`R_{\mathsf B}` empty, and (b) where step 4 of CR1 in Lemma 30.9 and the deduction of Theorem 30.14 for open judgments such as $`x{:}\mathsf B\vdash x:\mathsf B` fail under $`R_T^{\mathrm{typed}}`.

*30.4 (★★).* Prove that capture-avoiding substitution respects full β-reduction: (a) if $`s\leadsto s'` then $`[x\mapsto u]s\leadsto[x\mapsto u]s'`; (b) if $`u\leadsto u'` then $`[x\mapsto u]s\leadsto^*[x\mapsto u']s`.

*30.5 (★★).* Give a concrete term showing that Lemma 30.11 fails when the hypothesis $`u\in\mathrm{SN}` is dropped.

*30.6 (★★).* Extend $`\lambda_\to` with $`\mathsf{Bool}` and $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, and state the extra head-expansion lemma needed for the T-If case of Lemma 30.13.

*30.7 (★★★).* Add product types $`T_1\times T_2` with pairs and projections ([C.4](lambda-card/index.html#lambda-c4)), define $`R_{T_1\times T_2}=\{t\mid t.1\in R_{T_1}\text{ and }t.2\in R_{T_2}\}`, and prove CR1–CR3 for $`R_{T_1\times T_2}`.

*30.8 (★★★).* Explain precisely which case of Lemma 30.13 breaks when T-Fix is added, and prove that no choice of family $`R_T` satisfying CR1 can repair it.

::::proofExercise
Prove the arrow case of CR1 and CR3 in Lemma 30.9 (steps 4 and 6–8), and then prove the T-Abs case of the Fundamental Lemma 30.13 (steps 3–6), stating explicitly where Corollary 30.10, CR1, and Lemma 30.11 enter.

:::disclosure
Proof outline

In Lemma 30.9 at $`T_1\to T_2`: for CR1, apply $`t\in R_{T_1\to T_2}` to a variable $`x\in R_{T_1}` (Corollary 30.10 via CR3 for $`T_1`), use CR1 for $`T_2` to get $`t\,x\in\mathrm{SN}`, and lift any infinite reduction of $`t` by R-App1. For CR3, fix $`u\in R_{T_1}` (so $`u\in\mathrm{SN}` by CR1 for $`T_1`) and run an inner induction on $`\nu(u)` to show every reduct of the neutral term $`n\,u` lies in $`R_{T_2}`, using CR2 for $`T_1` when $`u\leadsto u'`. In Lemma 30.13 at T-Abs: rename $`x` fresh, fix $`u\in R_{T_1}`, apply the body’s induction hypothesis to the extended substitution $`\gamma,x{\mapsto}u` to obtain $`[x\mapsto u](\gamma(s))\in R_{T_2}`, note $`u\in\mathrm{SN}` by CR1, and conclude by weak head expansion (Lemma 30.11).
:::
::::

# Reading for the Seminar
%%%
tag := "ch30-s9"
number := false
%%%

*Definitions · 10 minutes.* Write the four full β-reduction rules (Definition 30.3), SN-Intro (Definition 30.4), neutral terms (Definition 30.6), and the reducibility predicate $`R_T` (Definition 30.7). Show Example 30.1 on the board so everyone sees why plain SN fails at T-App.

*Joint proof · 30 minutes.* Prove the arrow case of CR1 and CR3 (Lemma 30.9, steps 4 and 6–8) on the board, pointing out the simultaneous induction and the inner induction on $`\nu(u)`. Then prove Lemma 30.13 (T-App and T-Abs) and derive Theorem 30.14 via the identity substitution. Self-study reading: Lemma 30.11 (weak head expansion) and Exercise 30.4.

*Proof review · 20 minutes.* Work through Exercise 30.5 (why $`u\in\mathrm{SN}` is needed in Lemma 30.11) and Exercise 30.3 (distinguishing untyped reducibility from typed closed-term reducibility, and why open variables are needed). Close with Table 30.3 and Table 30.4 to bridge into [Chapter 31](chapter-31/index.html).

*Facilitator’s hint.* Keep the two inductions visually separate on the board: _recursion on types_ defines $`R_T` and proves CR1–CR3; _induction on typing derivations_ proves the fundamental lemma.

# Solutions and Further Reading
%%%
tag := "ch30-s10"
number := false
%%%

*30.1.* Closure under $`\leadsto` is inversion of SN-Intro. For subterms, induct on the syntax of $`t`: any infinite reduction of a subterm $`s` of $`t` lifts step by step through R-App1, R-App2, and R-Abs to an infinite reduction of $`t`, contradicting $`t\in\mathrm{SN}`.

*30.2.* Write $`I=\lambda z{:}\mathsf B.z`. Because $`I` and $`f\,(f\,y)` are normal, the unique first step is R-Beta at the root: $`t_0\leadsto I\,(I\,y)`. From $`I\,(I\,y)` there are two redexes: (1) outer R-Beta gives $`I\,(I\,y)\leadsto I\,y\leadsto y`; (2) inner R-App2/R-Beta gives $`I\,(I\,y)\leadsto I\,y\leadsto y`. Thus there are two distinct maximal reduction paths (corresponding to outer-first vs. inner-first reduction at step 2), both of length 3, so $`\nu(t_0)=3`.

*30.3.* (a) Definition 30.7 imposes no typing requirement on membership in $`R_{\mathsf B}=\mathrm{SN}`. Even restricted to closed terms, the closed normal form $`\lambda z{:}\mathsf B.z` (whose type is $`\mathsf B\to\mathsf B`, not $`\mathsf B`) still lies in $`\mathrm{SN}`, so untyped closed $`R_{\mathsf B}` is not empty. (b) In pure $`\lambda_\to` with uninhabited $`\mathsf B`, however, no closed term satisfies $`\varnothing\vdash t:\mathsf B`, so the typed closed-term set $`R_{\mathsf B}^{\mathrm{typed}}` is empty. Without an explicit $`t\in\mathrm{SN}` clause at arrow types, step 4 of Lemma 30.9 at $`T=\mathsf B\to\mathsf B` breaks because no witness $`u\in R_{\mathsf B}^{\mathrm{typed}}` exists to form $`t\,u` (every closed term of type $`\mathsf B\to\mathsf B` satisfies the arrow clause vacuously). Moreover, for an open judgment such as $`x{:}\mathsf B\vdash x:\mathsf B`, no closing substitution into $`R_{\mathsf B}^{\mathrm{typed}}` exists at all, so Theorem 30.14 for open terms cannot follow from a closed-term fundamental lemma. Keeping open terms—with variable witnesses supplied uniformly by CR3 and Corollary 30.10—both keeps every $`R_T` nonempty and provides the identity substitution $`\mathrm{id}\models\Gamma` for open terms (whereas adding a base constant of type $`\mathsf B` only inhabits closed $`R_{\mathsf B}^{\mathrm{typed}}` and still does not supply $`\mathrm{id}` for open terms).

*30.4.* (a) Induct on the derivation of $`s\leadsto s'`. For R-Beta, $`[x\mapsto u]((\lambda y{:}T.s_1)\,s_2)=(\lambda y{:}T.[x\mapsto u]s_1)\,([x\mapsto u]s_2)\leadsto [y\mapsto[x\mapsto u]s_2][x\mapsto u]s_1=[x\mapsto u]([y\mapsto s_2]s_1)` after renaming $`y` fresh ($`y\neq x` and $`y\notin\mathrm{FV}(u)`), using the substitution composition lemma ([Chapter 15, Lemma 15.21](chapter-15/index.html#ch15-s6)). The congruence cases R-App1, R-App2, R-Abs follow immediately from the induction hypothesis. (b) Induct on the structure of $`s` (modulo alpha-equivalence): for $`s=x` one step gives $`u\leadsto u'`; for $`s=y\neq x` zero steps; for $`s=s_1\,s_2` combine the two multi-step sequences via R-App1 and R-App2; for $`s=\lambda y{:}T.s_1` (with $`y` renamed fresh) lift the multi-step sequence via R-Abs.

*30.5.* Take $`s=y` (a variable with $`y\neq x`), $`T_2=\mathsf B`, and $`u=\Omega=(\lambda z.z\,z)\,(\lambda z.z\,z)`. Then $`[x\mapsto\Omega]y=y\in R_{\mathsf B}=\mathrm{SN}` (Corollary 30.10), yet $`(\lambda x{:}T_1.y)\,\Omega` has an infinite reduction sequence via R-App2 ($`\Omega\leadsto\Omega\leadsto\cdots`), so it is not in $`\mathrm{SN}` and hence not in $`R_{\mathsf B}`.

*30.6.* Add R-IfTrue, R-IfFalse, and congruence rules R-If1, R-If2, R-If3 for $`\mathsf{if}`. The constants $`\mathsf{true}` and $`\mathsf{false}` are not neutral, while $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3` is neutral. The required head-expansion lemma is: if $`t_1\in\mathrm{SN}`, $`t_2\in R_T`, and $`t_3\in R_T`, then $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\in R_T` (proved by lexicographic induction on $`(\nu(t_1),\nu(t_2),\nu(t_3))` using CR3).

*30.7.* Exclude pairs $`\{t_1,t_2\}` from neutral terms, while projections $`t.1`, $`t.2` are neutral. CR1: if $`t\in R_{T_1\times T_2}` then $`t.1\in R_{T_1}\subseteq\mathrm{SN}`; any infinite reduction of $`t` lifts to $`t.1` via R-Proj1, so $`t\in\mathrm{SN}`. CR2: if $`t\leadsto t'` then $`t.i\leadsto t'.i` so CR2 at $`T_i` gives $`t'\in R_{T_1\times T_2}`. CR3: if $`n` is neutral with all reducts in $`R_{T_1\times T_2}`, then $`n.1` is neutral and cannot trigger R-PairBeta1 at the root; every reduct has the form $`n'.1` with $`n\leadsto n'`, which lies in $`R_{T_1}`, so CR3 at $`T_1` gives $`n.1\in R_{T_1}` (and symmetrically $`n.2\in R_{T_2}`).

*30.8.* In Lemma 30.13, T-Fix requires showing $`\mathsf{fix}\,\gamma(t_1)\in R_T` from $`\gamma(t_1)\in R_{T\to T}`, which cannot be derived from CR1–CR3 because $`\mathsf{fix}\,(\lambda x{:}\mathsf B.x)` has type $`\mathsf B` under T-Fix and reduces infinitely to itself ($`\mathsf{fix}\,(\lambda x{:}\mathsf B.x)\leadsto(\lambda x{:}\mathsf B.x)\,(\mathsf{fix}\,(\lambda x{:}\mathsf B.x))\leadsto\mathsf{fix}\,(\lambda x{:}\mathsf B.x)`). Any family satisfying CR1 has $`R_{\mathsf B}\subseteq\mathrm{SN}`, so no such family can contain $`\mathsf{fix}\,(\lambda x{:}\mathsf B.x)`, making Lemma 30.13 impossible.

*Further reading.* The method of reducibility originates with W. W. Tait, “Intensional interpretations of functionals of finite type I”, _Journal of Symbolic Logic_ 32(2), 1967. The CR1–CR3 candidate axiomatization and neutral terms follow Jean-Yves Girard, Yves Lafont, and Paul Taylor, _Proofs and Types_, Chapter 6 (1989). Benjamin C. Pierce, _Types and Programming Languages_, §12.1 (2002), presents a closed-term weak-normalization variant for CBV; Robert Harper, _Practical Foundations for Programming Languages_, Chapter 46 (2nd ed., 2016), develops hereditary termination.

# Sources and Formalization
%%%
tag := "ch30-notes"
number := false
%%%

The presentation follows Tait (1967) and Girard, Lafont, and Taylor, _Proofs and Types_, Chapter 6, adapted to the notation of the [Lambda Language Card](lambda-card/index.html) ([C.1](lambda-card/index.html#lambda-c1), [C.3](lambda-card/index.html#lambda-c3)). The full β-reduction rule names R-Beta, R-App1, R-App2, R-Abs and SN-Intro are local to this book.

* *Lemma 30.9 (Reducibility properties, CR1–CR3).* Source: Girard–Lafont–Taylor, _Proofs and Types_, §6.2. Paper proof only ([§30.4](chapter-30/index.html#ch30-s4)).
* *Corollary 30.10 (Variables are reducible).* Source: Girard–Lafont–Taylor, _Proofs and Types_, §6.2. Paper proof only ([§30.4](chapter-30/index.html#ch30-s4)).
* *Lemma 30.11 (Weak head expansion).* Source: Girard–Lafont–Taylor, _Proofs and Types_, §6.3. Paper proof only ([§30.4](chapter-30/index.html#ch30-s4)).
* *Lemma 30.13 (Fundamental lemma).* Source: Tait (1967); Girard–Lafont–Taylor, _Proofs and Types_, §6.3. Paper proof only ([§30.5](chapter-30/index.html#ch30-s5)).
* *Theorem 30.14 (Strong normalization of STLC).* Source: Tait (1967); Girard–Lafont–Taylor, _Proofs and Types_, Theorem 6.3. Paper proof only ([§30.5](chapter-30/index.html#ch30-s5)).
* *Corollary 30.15 (Call-by-value evaluation terminates).* Formulated in this book from Theorem 30.14 and [Chapter 19, Theorem 19.8](chapter-19/index.html#ch19-s3). Paper proof only ([§30.5](chapter-30/index.html#ch30-s5)).

No Lean module covers this chapter yet; all six numbered results are proved on paper.
