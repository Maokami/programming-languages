import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Evaluation Strategies and Confluence" =>
%%%
tag := "ch15"
file := "chapter-15"
%%%

:::chapterGuide
*In this chapter.* Part 2 · operational semantics of the untyped lambda calculus. This chapter follows [Chapter 14](chapter-14/index.html) (binding and substitution) and precedes [Chapter 16](chapter-16/index.html) (environments, closures, CEK).

*Limit of Chapter 14.* [Chapter 14](chapter-14/index.html) tells us _how_ to substitute without capture, but not _when_ a redex may be contracted, or whether the choice matters.

*Next.* [Chapter 16](chapter-16/index.html) replaces textual substitution by environments and closures and turns the evaluation contexts of §15.8 into an abstract machine. [Chapter 17](chapter-17/index.html) adds types.
:::

*Lean 4* · Paper proof only (15 results: Theorems 15.8, 15.9, 15.11, and 15.16; Lemmas 15.14, 15.19–15.22, 15.25, 15.27, and 15.29; Corollaries 15.26, 15.28, and 15.30)

# Motivation: when may we substitute?
%%%
tag := "ch15-s1"
%%%

With the capture-avoiding substitution of [Chapter 14](chapter-14/index.html#ch14-s2) we can compute the body of a called function: $`(\lambda x.t_{12})\,t_2` becomes $`[x\mapsto t_2]t_{12}`. Substitution does not answer a second question: _must the argument be evaluated before it is substituted, even if the function never uses it?_ Take $`\Omega=(\lambda x.x\,x)\,(\lambda x.x\,x)`, a term that steps to itself forever, and the function $`\lambda y.\lambda z.z`, which ignores its argument. Call by value evaluates the operand of $`(\lambda y.\lambda z.z)\,\Omega` first and never returns. Call by name substitutes $`\Omega` unevaluated and discards it in one step.

This chapter answers three questions. (1) How do the two standard strategies differ, as rules and on concrete terms (§15.2–§15.4)? (2) If we drop strategies altogether and allow _any_ redex to be contracted, can different choices lead to different answers? The Church–Rosser theorem says no (§15.5–§15.6). (3) What does that theorem say, and not say, about call by value and call by name (§15.7)?

*Table 15.A (Evaluation strategies at a glance).*

:::table +header
*
  * Aspect
  * Call by value $`\to`
  * Call by name $`\to_{\mathrm n}`
  * Full $`\beta` ($`\to_\beta`)
  * Normal order
  * Call by need
*
  * Redex contracted
  * operand must be a value
  * any operand
  * any redex, anywhere
  * leftmost-outermost
  * like CBN, shares the operand
*
  * Operand evaluated before the call?
  * yes
  * never
  * not prescribed
  * never
  * at most once, on demand
*
  * Steps inside $`\lambda`?
  * no
  * no
  * yes
  * yes
  * no
*
  * At most one next term?
  * yes (Theorem 15.8)
  * yes (Theorem 15.9)
  * no (Example 15.3)
  * yes (unique leftmost-outermost redex)
  * —
*
  * On $`u=(\lambda y.\lambda z.z)\,\Omega\,\mathsf{id}`
  * next term is $`u` again; diverges (Theorem 15.11)
  * reaches $`\mathsf{id}` in 2 steps
  * can reach $`\mathsf{id}` or loop
  * reaches $`\mathsf{id}`
  * reaches $`\mathsf{id}`
*
  * Treated in this book
  * full
  * full
  * §15.5–§15.7
  * named only
  * named only
:::

# Terms, redexes and two strategies
%%%
tag := "ch15-s2"
%%%

*Definition 15.1 (Untyped terms and values).* Following [C.1](lambda-card/index.html#lambda-c1), terms and values are given by

$$`t ::= x\mid\lambda x.t\mid t\,t\qquad\qquad v ::= \lambda x.t.`

In this chapter a value is exactly an abstraction, and the metavariables $`v,v_1,v_2` range over values only. Application associates to the left. Terms are identified up to alpha-equivalence ([Chapter 14, Definition 14.2](chapter-14/index.html#ch14-s1)), and $`[x\mapsto s]t` is capture-avoiding substitution ([Definition 14.6](chapter-14/index.html#ch14-s2)).

*Definition 15.2 (Redex, contraction, evaluation strategy).* In an application $`t_1\,t_2`, $`t_1` is the *operator* and $`t_2` the *operand*. A *redex* is a term $`(\lambda x.t_{12})\,t_2`. *Contracting* it replaces it by $`[x\mapsto t_2]t_{12}`. An *evaluation strategy* is a set of one-step rules deciding which redex is contracted next.

*Example 15.3 (Three redexes).* Let $`\mathsf{id}=\lambda x.x`. The term $`\mathsf{id}\,(\mathsf{id}\,(\lambda z.\mathsf{id}\,z))` contains three redexes: the whole term, its operand $`\mathsf{id}\,(\lambda z.\mathsf{id}\,z)`, and $`\mathsf{id}\,z` inside the abstraction. Contracting the whole term gives $`[x\mapsto\mathsf{id}\,(\lambda z.\mathsf{id}\,z)]x=\mathsf{id}\,(\lambda z.\mathsf{id}\,z)`; contracting the operand gives the same term; contracting $`\mathsf{id}\,z` gives $`\mathsf{id}\,(\mathsf{id}\,(\lambda z.z))`. So if every redex were allowed, this term would have two different next terms.

*Definition 15.4 (Call by value).* The relation $`t\to t'` is the least relation closed under

$$`\frac{t_1\to t_1'}{t_1\,t_2\to t_1'\,t_2}\;\textsf{E-App1}\qquad\frac{t_2\to t_2'}{v_1\,t_2\to v_1\,t_2'}\;\textsf{E-App2}\qquad\frac{}{(\lambda x.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}`

The operator is evaluated first, the operand once the operator is a value, and a redex is contracted only when its operand is a value.

*Definition 15.5 (Call by name).* The relation $`t\to_{\mathrm n}t'` is the least relation closed under

$$`\frac{t_1\to_{\mathrm n}t_1'}{t_1\,t_2\to_{\mathrm n}t_1'\,t_2}\;\textsf{N-App1}\qquad\frac{}{(\lambda x.t_{12})\,t_2\to_{\mathrm n}[x\mapsto t_2]t_{12}}\;\textsf{N-AppAbs}`

No rule evaluates an operand. E-AppAbs and N-AppAbs are *computation rules*; the others are *congruence rules*.

*Definition 15.6 (Normal forms and paths).* For a one-step relation $`R`, a term $`t` is an $`R`-*normal form* if there is no $`t'` with $`t\mathrel{R}t'`. $`R^*` is zero or more $`R`-steps and $`R^k` exactly $`k` steps. We write $`\to^*`, $`\to^k`, $`\to_{\mathrm n}^*`.

Every rule of Definitions 15.4–15.5 concludes with an application on the left, so variables and abstractions have no step: _every value is a normal form_ under both strategies. The converse fails. The open term $`x\,\mathsf{id}` is an application with no step (its operator $`x` is neither a value nor steps), so it is a normal form that is not a value.

*Example 15.7 (Both strategies on Example 15.3).* Under call by value, E-AppAbs does not apply to the whole term, because the operand is an application, not a value. E-App1 needs a step of the operator $`\mathsf{id}`, a value. So the step is E-App2 _over_ E-AppAbs (top rule E-App2, premise derived by E-AppAbs):

$$`\mathsf{id}\,(\mathsf{id}\,(\lambda z.\mathsf{id}\,z))\to\mathsf{id}\,(\lambda z.\mathsf{id}\,z)\to\lambda z.\mathsf{id}\,z.`

Under call by name, N-AppAbs contracts the whole term at once, substituting the operand as it stands:

$$`\mathsf{id}\,(\mathsf{id}\,(\lambda z.\mathsf{id}\,z))\to_{\mathrm n}\mathsf{id}\,(\lambda z.\mathsf{id}\,z)\to_{\mathrm n}\lambda z.\mathsf{id}\,z.`

The paths pass through the same terms but contract different redexes first. Both stop at a value whose body still contains the redex $`\mathsf{id}\,z`.

# Determinacy: one next term
%%%
tag := "ch15-s3"
%%%

In Example 15.7 call by value had only one possible first step. The same check succeeds for every term.

*Theorem 15.8 (Determinacy of call by value).* For all $`t,t',t''`, if $`t\to t'` and $`t\to t''` then $`t'=t''`.

*Proof strategy.* We use induction on derivations for the first step $`D`. As in [Chapter 3, Theorem 3.7](chapter-03/index.html#ch03-s2), the second result is quantified _inside_ the induction property, so the induction hypothesis can be applied to whatever premise the second derivation has. The decisive fact in each case is that _values have no step_.

*Proof.* For $`D:t\to t'` let $`P(D)\coloneqq\forall s,\ (t\to s)\Rightarrow t'=s`. We prove $`P(D)` by induction on $`D`; fix $`s` and $`E:t\to s`.

1. *E-AppAbs.* $`t=(\lambda x.t_{12})\,v_2`, $`t'=[x\mapsto v_2]t_{12}`. $`E` cannot end with E-App1 (premise would be a step of the value $`\lambda x.t_{12}`) or E-App2 (premise would be a step of the value $`v_2`). So $`E` ends with E-AppAbs and $`s=t'`.
2. *E-App1.* $`t=t_1\,t_2`, $`t'=t_1'\,t_2`, premise $`D_1:t_1\to t_1'` with induction hypothesis $`P(D_1):\forall s_1,\ (t_1\to s_1)\Rightarrow t_1'=s_1`. E-App2 and E-AppAbs need $`t_1` to be a value, but $`t_1` steps. So $`E` ends with E-App1; inversion gives $`E_1:t_1\to t_1''` and $`s=t_1''\,t_2`. $`P(D_1)` applied to $`E_1` gives $`t_1'=t_1''`, hence $`t'=s`.
3. *E-App2.* $`t=v_1\,t_2`, $`t'=v_1\,t_2'`, premise $`D_2:t_2\to t_2'`. E-App1 would need a step of $`v_1`; E-AppAbs would need $`t_2` to be a value, but $`t_2` steps. So $`E` ends with E-App2, $`E_2:t_2\to t_2''`, $`s=v_1\,t_2''`, and $`P(D_2)` gives $`t_2'=t_2''`, hence $`t'=s`.
4. Apply $`P(D)` for the derivation of $`t\to t'` with $`s=t''`. $`\square`

*Theorem 15.9 (Determinacy of call by name).* For all $`t,t',t''`, if $`t\to_{\mathrm n}t'` and $`t\to_{\mathrm n}t''` then $`t'=t''`.

*Proof.* Same scheme with $`P_{\mathrm n}(D)\coloneqq\forall s,\ (t\to_{\mathrm n}s)\Rightarrow t'=s`.

1. *N-AppAbs.* $`t=(\lambda x.t_{12})\,t_2`. N-App1 would need a step of the value $`\lambda x.t_{12}`, so $`E` ends with N-AppAbs and $`s=[x\mapsto t_2]t_{12}=t'`.
2. *N-App1.* $`t=t_1\,t_2` with $`D_1:t_1\to_{\mathrm n}t_1'`. N-AppAbs would need $`t_1` to be an abstraction, which has no step. So $`E` ends with N-App1, $`E_1:t_1\to_{\mathrm n}t_1''`, and $`P_{\mathrm n}(D_1)` gives $`t_1'=t_1''`. $`\square`

Under each strategy the steps from a term therefore form a single path.

# An unused operand: divergence
%%%
tag := "ch15-s4"
%%%

The operand of $`\Omega` is a value, so E-AppAbs applies, and

$$`[x\mapsto\lambda x.x\,x](x\,x)=(\lambda x.x\,x)\,(\lambda x.x\,x)=\Omega.`

Thus $`\Omega\to\Omega`, and likewise $`\Omega\to_{\mathrm n}\Omega`; by Theorems 15.8 and 15.9 this is the only step.

*Definition 15.10 (Divergence).* A term $`t` *diverges* under call by value if there is no normal form $`s` with $`t\to^*s`; under call by name, if there is none with $`t\to_{\mathrm n}^*s`.

Divergence is _not_ “no value is reachable”: $`x\,\mathsf{id}` reaches no value but does not diverge, since it is itself a normal form (zero steps).

*Theorem 15.11 (Call by name returns where call by value diverges).* Let $`u=(\lambda y.\lambda z.z)\,\Omega\,\mathsf{id}`. (a) $`u\to_{\mathrm n}(\lambda z.z)\,\mathsf{id}\to_{\mathrm n}\mathsf{id}`, a value. (b) $`u\to u`, and for all $`k` and $`s`, $`u\to^k s` implies $`s=u`. Hence $`u` diverges under call by value, and no value is reachable from $`u`.

*Proof strategy.* (a) is a direct computation. For (b), exhibiting the loop $`u\to u` shows only that _one_ infinite path exists; to exclude another path that reaches a value we need determinacy, and then induction on path length.

$$`\frac{\dfrac{}{(\lambda y.\lambda z.z)\,\Omega\to_{\mathrm n}\lambda z.z}\;\textsf{N-AppAbs}}{u\to_{\mathrm n}(\lambda z.z)\,\mathsf{id}}\;\textsf{N-App1}\qquad\frac{\dfrac{\dfrac{}{\Omega\to\Omega}\;\textsf{E-AppAbs}}{(\lambda y.\lambda z.z)\,\Omega\to(\lambda y.\lambda z.z)\,\Omega}\;\textsf{E-App2}}{u\to u}\;\textsf{E-App1}`

*Proof.* $`u` parses as $`((\lambda y.\lambda z.z)\,\Omega)\,\mathsf{id}`.

1. N-AppAbs gives $`(\lambda y.\lambda z.z)\,\Omega\to_{\mathrm n}[y\mapsto\Omega](\lambda z.z)=\lambda z.z`, using $`z\neq y` and $`z\notin\mathrm{FV}(\Omega)=\varnothing`.
2. N-App1 over step 1 gives $`u\to_{\mathrm n}(\lambda z.z)\,\mathsf{id}`. $`\Omega` is discarded without a single step.
3. N-AppAbs gives $`(\lambda z.z)\,\mathsf{id}\to_{\mathrm n}\mathsf{id}`, a value. This proves (a).
4. E-AppAbs gives $`\Omega\to\Omega`.
5. The operator $`\lambda y.\lambda z.z` is a value, so E-App2 over 4, then E-App1, gives $`u\to u`.
6. By Theorem 15.8, any step $`u\to s_1` has $`s_1=u`.
7. Let $`Q(k)\coloneqq\forall s,\ (u\to^k s)\Rightarrow s=u`. $`Q(0)` is trivial. If $`u\to^{k+1}s`, it splits as $`u\to s_1\to^k s`; by 6, $`s_1=u`, so $`Q(k)` gives $`s=u`.
8. So every $`s` with $`u\to^*s` is $`u`, which is not a normal form by 5. Hence $`u` diverges; as values are normal forms, no value is reachable. $`\square`

The difference is one rule: N-AppAbs does not inspect its operand, E-AppAbs demands a value. A one-step check of $`u` reads: under call by value the next term is $`u` (not “no next term”); under call by name it is $`(\lambda z.z)\,\mathsf{id}`. Such a check does not replace steps 6–8.

*Scope.* Theorem 15.11 concerns one term. Call by name can also diverge ($`\mathsf{id}\,\Omega`, Exercise 15.3); when both reach values the values may differ (Exercise 15.2); step counts may differ (Exercise 15.1). Section 15.7 explains which of these differences confluence controls.

# Full β-reduction and confluence
%%%
tag := "ch15-s5"
%%%

On a first reading, follow one question. In Theorem 15.11, CBN discards $`\Omega` and returns while CBV loops. If we allow every β-step, can two finite paths from the same term always meet again? Read Theorem 15.16, see why one step on each side fails in Example 15.17, then follow the proof map in [§15.6](chapter-15/index.html#ch15-s6) to the complete development $`t^*` in Example 15.24. You can then go straight to the [CEK machine in Chapter 16](chapter-16/index.html) and return for the inductions.

Strategies forbid most redexes. Remove the restrictions and allow every redex, also under $`\lambda`. Determinacy is lost (Example 15.3), so the question becomes: _can two different choices lead to irreconcilable results?_

*Definition 15.12 (Full β-reduction).* $`t\to_\beta t'` is the least relation closed under

$$`\frac{}{(\lambda x.t_{12})\,t_2\to_\beta[x\mapsto t_2]t_{12}}\;\beta\quad\frac{t_1\to_\beta t_1'}{t_1\,t_2\to_\beta t_1'\,t_2}\;\beta\textsf{-App1}\quad\frac{t_2\to_\beta t_2'}{t_1\,t_2\to_\beta t_1\,t_2'}\;\beta\textsf{-App2}\quad\frac{t\to_\beta t'}{\lambda x.t\to_\beta\lambda x.t'}\;\beta\textsf{-Abs}`

*Definition 15.13 (Multi-step β-reduction).* $`\to_\beta^*` is the reflexive–transitive closure of $`\to_\beta`: $`t\to_\beta^*t'` if and only if $`t\to_\beta^k t'` for some $`k\ge 0`.

*Lemma 15.14 (Compatibility of $`\to_\beta^*`).* If $`t\to_\beta^*t'` then $`\lambda x.t\to_\beta^*\lambda x.t'`, $`t\,s\to_\beta^*t'\,s` and $`s\,t\to_\beta^*s\,t'`.

*Proof.* Induction on the number of steps; each step is lifted by $`\beta\textsf{-Abs}`, $`\beta\textsf{-App1}` or $`\beta\textsf{-App2}`. $`\square`

*Definition 15.15 (Diamond property; confluence).* A relation $`R` has the *diamond property* if whenever $`t\mathrel{R}t_1` and $`t\mathrel{R}t_2` there is $`u` with $`t_1\mathrel{R}u` and $`t_2\mathrel{R}u`. $`R` is *confluent* if $`R^*` has the diamond property.

*Theorem 15.16 (Church–Rosser).* $`\to_\beta` is confluent: if $`t\to_\beta^*t_1` and $`t\to_\beta^*t_2`, there is $`u` with $`t_1\to_\beta^*u` and $`t_2\to_\beta^*u`.

*Table 15.B (Determinacy versus confluence).*

:::table +header
*
  * Aspect
  * Determinacy (Theorems 15.8–15.9)
  * Confluence (Theorem 15.16)
*
  * Relation
  * one strategy, $`\to` or $`\to_{\mathrm n}`
  * full $`\to_\beta`
*
  * Claim
  * at most one next term
  * any two forks can be rejoined
*
  * Paths from a term
  * a single path
  * a branching tree whose finite branches can be rejoined
*
  * Proof
  * induction on derivations of one step
  * parallel reduction (§15.6)
*
  * Implies
  * —
  * uniqueness of normal forms (Corollary 15.28)
:::

Determinacy implies confluence (forks never happen), but not conversely.

*Example 15.17 (The one-step diamond fails: redex duplication).* Let $`t=(\lambda x.x\,x)\,(\mathsf{id}\,\mathsf{id})`. Then

$$`t\to_\beta(\mathsf{id}\,\mathsf{id})\,(\mathsf{id}\,\mathsf{id})\quad(\beta)\qquad t\to_\beta(\lambda x.x\,x)\,\mathsf{id}\quad(\beta\textsf{-App2}).`

The right term has exactly one successor, $`\mathsf{id}\,\mathsf{id}` (neither $`\lambda x.x\,x` nor $`\mathsf{id}` contains a redex). The left term is not itself a redex (its operator is an application); its successors are $`\mathsf{id}\,(\mathsf{id}\,\mathsf{id})` and $`(\mathsf{id}\,\mathsf{id})\,\mathsf{id}`. Neither equals $`\mathsf{id}\,\mathsf{id}`, and even allowing zero steps the sets $`\{(\lambda x.x\,x)\,\mathsf{id},\ \mathsf{id}\,\mathsf{id}\}` and $`\{(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id}),\ \mathsf{id}(\mathsf{id}\,\mathsf{id}),\ (\mathsf{id}\,\mathsf{id})\mathsf{id}\}` are disjoint. So neither $`\to_\beta` nor its reflexive closure has the diamond property. The cause: contracting the outer redex _copied_ the redex $`\mathsf{id}\,\mathsf{id}`, and one step can contract only one copy. The fork does join in two steps: $`(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id})\to_\beta\mathsf{id}\,(\mathsf{id}\,\mathsf{id})\to_\beta\mathsf{id}\,\mathsf{id}`. Hence a naive “tile the diamonds” argument with $`\to_\beta` does not work.

# Proving Church–Rosser by parallel reduction
%%%
tag := "ch15-s6"
%%%

Proof map (15.20 → 15.25 → 15.27 → 15.16). Keep the two copies in Example 15.17 in view. Parallel reduction can contract both together without changing which terms we can reach in finitely many steps. The triangle lemma gives every parallel successor the same target, $`t^*`. The strip argument joins one step with a whole path. Repeating it joins two paths, and translating back gives Church–Rosser.

*Proof strategy.* We introduce a relation $`\Rrightarrow` that may contract any set of _existing_ redexes simultaneously, including all copies at once. Then:

1. $`\to_\beta\subseteq{\Rrightarrow}\subseteq\to_\beta^*`, so $`{\Rrightarrow}^*={\to_\beta^*}` (Lemma 15.20).
2. $`\Rrightarrow` has the diamond property; in fact every $`t\Rrightarrow s` satisfies $`s\Rrightarrow t^*` for one fixed term $`t^*` (Lemma 15.25, Corollary 15.26).
3. The diamond property lifts from $`R` to $`R^*` (Lemma 15.27).
4. Combine: $`{\Rrightarrow}^*` has the diamond property, and it equals $`\to_\beta^*`.

The only genuinely lambda-specific work is in step 2, which needs a substitution lemma (Lemma 15.22).

*Definition 15.18 (Parallel reduction).* $`t\Rrightarrow t'` is the least relation closed under

$$`\frac{}{x\Rrightarrow x}\;\textsf{P-Var}\quad\frac{t\Rrightarrow t'}{\lambda x.t\Rrightarrow\lambda x.t'}\;\textsf{P-Abs}\quad\frac{t_1\Rrightarrow t_1'\quad t_2\Rrightarrow t_2'}{t_1\,t_2\Rrightarrow t_1'\,t_2'}\;\textsf{P-App}\quad\frac{t_{12}\Rrightarrow t_{12}'\quad t_2\Rrightarrow t_2'}{(\lambda x.t_{12})\,t_2\Rrightarrow[x\mapsto t_2']t_{12}'}\;\textsf{P-Beta}`

*Inversion.* Only P-Abs concludes with an abstraction on the left, so $`\lambda x.t\Rrightarrow w` implies $`w=\lambda x.t'` with $`t\Rrightarrow t'` (choosing the same bound variable $`x` by alpha-equivalence).

*Lemma 15.19 (Reflexivity).* $`t\Rrightarrow t` for every $`t`.

*Proof.* Structural induction on $`t` using P-Var, P-Abs, P-App. $`\square`

*Lemma 15.20 (Sandwich).* $`\to_\beta\subseteq{\Rrightarrow}\subseteq\to_\beta^*`. Consequently $`t\Rrightarrow^*t'` if and only if $`t\to_\beta^*t'`.

*Proof.*

1. $`\to_\beta\subseteq\Rrightarrow`: induction on derivations of $`\to_\beta`. Rule $`\beta` is P-Beta with premises from Lemma 15.19; each congruence rule is P-Abs or P-App with Lemma 15.19 for the unchanged part.
2. $`{\Rrightarrow}\subseteq\to_\beta^*`: induction on derivations of $`\Rrightarrow`. P-Var: zero steps. P-Abs, P-App: Lemma 15.14 and transitivity. P-Beta: $`(\lambda x.t_{12})\,t_2\to_\beta^*(\lambda x.t_{12}')\,t_2'` by the induction hypotheses and Lemma 15.14, then one $`\beta`-step to $`[x\mapsto t_2']t_{12}'`.
3. Taking reflexive–transitive closures of 1 and 2: $`\to_\beta^*\subseteq{\Rrightarrow}^*\subseteq(\to_\beta^*)^*=\to_\beta^*`. $`\square`

Note that $`\Rrightarrow` is not transitive (Exercise 15.6), which is why step 3 of the strategy is needed.

*Lemma 15.21 (Composition of substitutions).* If $`x\neq y` and $`y\notin\mathrm{FV}(s)`, then $`[x\mapsto s][y\mapsto w]t=[y\mapsto[x\mapsto s]w][x\mapsto s]t`.

:::disclosure
Second reading: detailed induction cases for substitution composition

*Proof sketch.* Induction on $`\mathrm{size}(t)`. (1) $`t=x`: both sides equal $`s`; the right side uses $`[y\mapsto[x\mapsto s]w]s=s` by [Chapter 14, Lemma 14.9](chapter-14/index.html#ch14-s3) because $`y\notin\mathrm{FV}(s)`. (2) $`t=y`: both sides equal $`[x\mapsto s]w`. (3) $`t=z` with $`z\notin\{x,y\}`: both sides are $`z`. (4) Application: induction hypotheses on both parts. (5) $`t=\lambda z.t_1`: rename $`z` fresh for $`x,y,s,w` and $`t_1` (renaming preserves size by [Chapter 14, Lemma 14.5](chapter-14/index.html#ch14-s1)), push both substitutions under $`\lambda z` without further renaming, and apply the induction hypothesis to the renamed body. $`\square`
:::

*Lemma 15.22 (Parallel substitution).* If $`t\Rrightarrow t'` and $`s\Rrightarrow s'`, then $`[x\mapsto s]t\Rrightarrow[x\mapsto s']t'`.

*Proof strategy.* Induction on derivations of $`t\Rrightarrow t'`, with $`s,s'` fixed; bound variables are chosen different from $`x` and outside $`\mathrm{FV}(s)\cup\mathrm{FV}(s')`, so substitution passes under them without renaming.

:::disclosure
Second reading: detailed induction cases for parallel substitution

*Proof.*

1. *P-Var, $`t=t'=x`.* $`[x\mapsto s]x=s\Rrightarrow s'=[x\mapsto s']x`.
2. *P-Var, $`t=t'=z\neq x`.* Both sides are $`z`; use P-Var.
3. *P-Abs.* $`t=\lambda y.t_1`, $`t'=\lambda y.t_1'`. By the choice of $`y`, $`[x\mapsto s]t=\lambda y.[x\mapsto s]t_1` and similarly for $`t'`; the induction hypothesis and P-Abs finish.
4. *P-App.* Induction hypotheses on both parts and P-App.
5. *P-Beta.* $`t=(\lambda y.t_{12})\,t_2`, $`t'=[y\mapsto t_2']t_{12}'`. Then $`[x\mapsto s]t=(\lambda y.[x\mapsto s]t_{12})\,([x\mapsto s]t_2)`. The induction hypotheses give $`[x\mapsto s]t_{12}\Rrightarrow[x\mapsto s']t_{12}'` and $`[x\mapsto s]t_2\Rrightarrow[x\mapsto s']t_2'`, so P-Beta yields $`[x\mapsto s]t\Rrightarrow[y\mapsto[x\mapsto s']t_2'][x\mapsto s']t_{12}'`. By Lemma 15.21 ($`y\neq x`, $`y\notin\mathrm{FV}(s')`) this equals $`[x\mapsto s'][y\mapsto t_2']t_{12}'=[x\mapsto s']t'`. $`\square`
:::

*Definition 15.23 (Complete development).* Define $`t^*` by structural recursion, contracting every redex present in $`t`:

$$`x^*=x\qquad(\lambda x.t)^*=\lambda x.t^*\qquad((\lambda x.t_{12})\,t_2)^*=[x\mapsto t_2^*]t_{12}^*\qquad(t_1\,t_2)^*=t_1^*\,t_2^*\ \text{ if }t_1\text{ is not an abstraction.}`

*Example 15.24.* For $`t` of Example 15.17: $`(\mathsf{id}\,\mathsf{id})^*=[x\mapsto\mathsf{id}]x=\mathsf{id}`, so $`t^*=[x\mapsto\mathsf{id}](x\,x)=\mathsf{id}\,\mathsf{id}`. Indeed both one-step reducts reach it in one parallel step: $`(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id})\Rrightarrow\mathsf{id}\,\mathsf{id}` (P-App over two P-Beta) and $`(\lambda x.x\,x)\,\mathsf{id}\Rrightarrow\mathsf{id}\,\mathsf{id}` (P-Beta).

Why stop at $`\mathsf{id}\,\mathsf{id}`? This application first becomes a redex when we put $`\mathsf{id}` in both positions of $`x\,x`. Complete development contracts the redexes of the original term. A new redex can remain at the meeting point.

*Lemma 15.25 (Triangle).* If $`t\Rrightarrow s` then $`s\Rrightarrow t^*`.

*Proof strategy.* Induction on derivations of $`t\Rrightarrow s`. The definition of $`t^*` distinguishes whether an application’s operator is an abstraction, so P-App splits into two cases.

:::disclosure
Second reading: detailed induction cases for the triangle lemma

*Proof.*

1. *P-Var.* $`s=x=t^*`; P-Var.
2. *P-Abs.* $`t=\lambda x.t_1`, $`s=\lambda x.s_1`. The induction hypothesis gives $`s_1\Rrightarrow t_1^*`; P-Abs gives $`s\Rrightarrow\lambda x.t_1^*=t^*`.
3. *P-App, $`t_1` not an abstraction.* $`t^*=t_1^*\,t_2^*`; induction hypotheses $`s_1\Rrightarrow t_1^*`, $`s_2\Rrightarrow t_2^*` and P-App.
4. *P-App, $`t_1=\lambda x.t_{12}`.* By the inversion remark after Definition 15.18 (aligning the bound variable to $`x` by alpha-equivalence), $`s_1=\lambda x.s_{12}` with $`t_{12}\Rrightarrow s_{12}`. The induction hypothesis for $`t_1\Rrightarrow s_1` gives $`\lambda x.s_{12}\Rrightarrow(\lambda x.t_{12})^*=\lambda x.t_{12}^*`. Applying the same inversion remark again with bound name $`x` yields $`s_{12}\Rrightarrow t_{12}^*`. With $`s_2\Rrightarrow t_2^*`, P-Beta gives $`s=(\lambda x.s_{12})\,s_2\Rrightarrow[x\mapsto t_2^*]t_{12}^*=t^*`.
5. *P-Beta.* $`t=(\lambda x.t_{12})\,t_2`, $`s=[x\mapsto s_2]s_{12}`. Induction hypotheses $`s_{12}\Rrightarrow t_{12}^*`, $`s_2\Rrightarrow t_2^*`; Lemma 15.22 gives $`s\Rrightarrow[x\mapsto t_2^*]t_{12}^*=t^*`. $`\square`
:::

*Corollary 15.26 (Diamond for $`\Rrightarrow`).* If $`t\Rrightarrow t_1` and $`t\Rrightarrow t_2` then $`t_1\Rrightarrow t^*` and $`t_2\Rrightarrow t^*`. $`\square`

*Lemma 15.27 (The diamond lifts to $`R^*`).* If $`R` has the diamond property, so does $`R^*`.

*Proof strategy.* First push one $`R`-step across an $`n`-step path (“strip”), then induct on the other path. As in Theorem 15.8, quantify the start term and the other path inside the induction property.

:::disclosure
Second reading: detailed induction cases for the strip and tiling arguments

*Proof.*

1. *Strip.* For all $`n`: if $`t\mathrel{R}s_1` and $`t\mathrel{R^n}s_2`, there is $`w` with $`s_1\mathrel{R^n}w` and $`s_2\mathrel{R}w`. Induction on $`n`: for $`0` take $`w=s_1`. For $`n+1` write $`t\mathrel{R^n}s_2'\mathrel{R}s_2`; the induction hypothesis gives $`w'` with $`s_1\mathrel{R^n}w'`, $`s_2'\mathrel{R}w'`; the diamond at $`s_2'` gives $`w` with $`w'\mathrel{R}w`, $`s_2\mathrel{R}w`.
2. *Tiling.* Let $`T(m)\coloneqq\forall t,s_1,n,s_2,\ (t\mathrel{R^m}s_1\wedge t\mathrel{R^n}s_2)\Rightarrow\exists w,\ s_1\mathrel{R^n}w\wedge s_2\mathrel{R^m}w`. $`T(0)`: take $`w=s_2`. For $`m+1` write $`t\mathrel{R}s_1'\mathrel{R^m}s_1`. Step 1 gives $`w'` with $`s_1'\mathrel{R^n}w'`, $`s_2\mathrel{R}w'`. $`T(m)` at start $`s_1'` gives $`w` with $`s_1\mathrel{R^n}w`, $`w'\mathrel{R^m}w`, so $`s_2\mathrel{R^{m+1}}w`. $`\square`
:::

*Proof of Theorem 15.16.* Let $`t\to_\beta^*t_1` and $`t\to_\beta^*t_2`. By Lemma 15.20, $`t\Rrightarrow^*t_1` and $`t\Rrightarrow^*t_2`. By Corollary 15.26 and Lemma 15.27 there is $`u` with $`t_1\Rrightarrow^*u`, $`t_2\Rrightarrow^*u`, and Lemma 15.20 turns these into $`\to_\beta^*`. $`\square`

# Consequences: normal forms and strategies
%%%
tag := "ch15-s7"
%%%

*Corollary 15.28 (Uniqueness of normal forms).* If $`t\to_\beta^*n_1` and $`t\to_\beta^*n_2` with $`n_1,n_2` both $`\to_\beta`-normal forms, then $`n_1=n_2`.

*Proof.* Theorem 15.16 gives $`u` with $`n_i\to_\beta^*u`. A normal form has only zero-step paths, so $`n_1=u=n_2`. $`\square`

*Lemma 15.29 (Strategies are sub-relations of full β).* $`t\to t'` implies $`t\to_\beta t'`, and $`t\to_{\mathrm n}t'` implies $`t\to_\beta t'`.

*Proof.* Induction on derivations: E-AppAbs and N-AppAbs are instances of $`\beta`; E-App1 and N-App1 are $`\beta\textsf{-App1}`; E-App2 is $`\beta\textsf{-App2}`. $`\square`

*Corollary 15.30 (Strategies agree up to joining).* If $`t\to^*v_1` and $`t\to_{\mathrm n}^*v_2`, there is $`u` with $`v_1\to_\beta^*u` and $`v_2\to_\beta^*u`. If moreover $`v_1,v_2` are $`\to_\beta`-normal forms, then $`v_1=v_2`.

*Proof.* Lemma 15.29 gives $`t\to_\beta^*v_i`; apply Theorem 15.16 and Corollary 15.28. $`\square`

*Example 15.31.* For $`(\lambda x.\lambda y.x)\,(\mathsf{id}\,\mathsf{id})` call by value returns $`\lambda y.\mathsf{id}` and call by name returns $`\lambda y.\mathsf{id}\,\mathsf{id}` (Exercise 15.2). These are different values, because neither strategy steps under $`\lambda`; but $`\lambda y.\mathsf{id}\,\mathsf{id}\to_\beta\lambda y.\mathsf{id}` by $`\beta\textsf{-Abs}`, as Corollary 15.30 predicts.

*Table 15.C (What confluence does and does not say about strategies).*

:::table +header
*
  * Confluence implies
  * Confluence does not imply
*
  * a $`\beta`-normal form, if reached, is the same whichever redexes are chosen (Corollary 15.28)
  * that a given strategy finds the normal form: $`u` has $`\beta`-normal form $`\mathsf{id}`, yet call by value diverges (Theorem 15.11)
*
  * CBV and CBN results are $`\beta`-joinable (Corollary 15.30)
  * that CBV and CBN return the same value (Example 15.31)
*
  * no strategy can reach a $`\beta`-normal form different from another strategy’s
  * anything about the number of steps (Exercises 15.1, 15.5)
:::

Two further facts are standard but not proved in this book. (i) *Normalization theorem:* if $`t` has a $`\beta`-normal form, normal-order (leftmost-outermost) reduction reaches it (Barendregt 1984). (ii) *Plotkin’s theorem:* if a closed term reaches a value under call by value, it also reaches a value under call by name (Plotkin 1975, via standardization). So no closed term behaves like $`u` with the strategies exchanged.

# Scope and bridge to Chapter 16
%%%
tag := "ch15-s8"
%%%

Both strategies locate the next redex by descending through congruence rules. This can be written once as an *evaluation context*, a term with one hole $`\square`:

$$`\text{CBN: }\mathcal E::=\square\mid\mathcal E\,t\qquad\text{CBV: }\mathcal E::=\square\mid\mathcal E\,t\mid v\,\mathcal E.`

A step decomposes a term as $`\mathcal E[r]` with $`r` a redex the strategy may contract, and contracts $`r` in place; determinacy says this decomposition is unique. [Chapter 16](chapter-16/index.html) makes this precise, and replaces copying substitution (whose cost Example 15.17 and Exercise 15.5 expose) by environments and closures, yielding the CEK machine. Call by need is the sharing version of call by name; it requires a store and is outside this chapter.

Here “unique” needs a separate argument. Determinacy alone tells us only that the next term is unique if it exists. Two different redex positions could in principle yield the same term. For a closed CBV application the context grammar forces us to look first in the operator, then in the operand once the operator is a value, and finally at the root when both are values. [Definition 16.6 and Lemma 16.8](chapter-16/index.html#ch16-s4) give the context rule and prove unique decomposition, respectively.

# Exercises
%%%
tag := "ch15-s9"
number := false
%%%

When naming rules, write each step as “top rule over premise rule(s)”, as in Example 15.7.

*15.1.* Evaluate $`(\lambda x.x\,x)\,(\mathsf{id}\,\mathsf{id})` under both strategies. Name the rules of each step and count the steps. At which step does call by name copy the operand?

*15.2.* Evaluate $`(\lambda x.\lambda y.x)\,(\mathsf{id}\,\mathsf{id})` under both strategies until a value is reached. Are the values the same term?

*15.3.* Show that $`\mathsf{id}\,\Omega` diverges under both strategies, and that $`\lambda z.\Omega` diverges under neither. Then (a) say which feature of Definitions 15.4–15.5 prevents reaching the $`\Omega` in the body, and (b) write one inference rule, in the format of Definition 15.4, that would allow it.

*15.4.* Let $`t=(\lambda y.\lambda z.y)\,\Omega`. Trace $`t` and $`t\,\mathsf{id}` under both strategies. Which of the four evaluations reach a value?

*15.5 (Cost of copying).* Let $`A_0=\mathsf{id}`, $`A_{k+1}=\mathsf{id}\,A_k`. Count the steps of $`(\lambda x.x\,x)\,A_k` to $`\mathsf{id}` under both strategies.

*15.6.* Show that $`\Rrightarrow` is not transitive: find $`t\Rrightarrow t_1\Rrightarrow t_2` with not $`t\Rrightarrow t_2`.

*15.7.* Prove Lemma 15.19, and write out case 3 of Lemma 15.22 explaining exactly where the choice $`y\notin\mathrm{FV}(s)\cup\mathrm{FV}(s')` is used.

::::proofExercise
Prove Theorem 15.11 (both parts) and Lemma 15.25 case 4 ($`t_1=\lambda x.t_{12}`): trace $`u=(\lambda y.\lambda z.z)\,\Omega\,\mathsf{id}` under call by name and call by value, prove by determinacy and induction on path length that call by value never leaves $`u`, and verify how the triangle lemma closes the P-App redex case via P-Beta.

:::disclosure
Proof outline

For Theorem 15.11: N-AppAbs inside N-App1 discards $`\Omega` without evaluating it, and a second N-AppAbs gives $`\mathsf{id}`. Under call by value, E-AppAbs gives $`\Omega\to\Omega`, and E-App2 and E-App1 lift this step to $`u\to u`. By Theorem 15.8 this is the only step from $`u`, and induction on $`k` proves $`Q(k)\coloneqq\forall s,\ (u\to^k s)\Rightarrow s=u`. For Lemma 15.25 case 4: use alpha-equivalence to align the bound variable $`x` in the inversion of $`\lambda x.t_{12}\Rrightarrow s_1` and again in the induction hypothesis $`\lambda x.s_{12}\Rrightarrow\lambda x.t_{12}^*`, then apply P-Beta with $`s_2\Rrightarrow t_2^*`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch15-s10"
number := false
%%%

*Definitions · 10 minutes.* Compare Definitions 15.4, 15.5, and 15.12 using Table 15.A. Work Example 15.7 on the board and check why every value is a normal form while $`x\,\mathsf{id}` is a normal form that is not a value.

*Joint proof · 30 minutes.* Prove Theorem 15.8 (determinacy of call by value) and Theorem 15.11 ($`u` diverges under CBV and returns $`\mathsf{id}` under CBN). Then walk through Example 15.17 (why one-step $`\to_\beta` fails the diamond) and prove Lemma 15.25 (the triangle lemma for parallel reduction), noting how Corollary 15.26 and Lemma 15.27 assemble Theorem 15.16. _Blackboard core:_ Theorem 15.11 and Lemma 15.25; Lemmas 15.19–15.22 and 15.27 are assigned as self-study reading.

*Proof review · 20 minutes.* Check Table 15.C against Exercises 15.1, 15.2, and 15.6. Ask which column of Table 15.C catches the error “confluence means call by value and call by name agree on termination.”

*Facilitator’s hint.* Keep two distinctions sharp on the board: _determinacy vs confluence_ (Table 15.B), and _values vs normal forms_ (which explains both why $`x\,\mathsf{id}` does not diverge and why Example 15.31 returns two distinct values that still join under $`\to_\beta`).

# Solutions and Further Reading
%%%
tag := "ch15-s11"
number := false
%%%

*15.1.* CBV, 3 steps: E-App2 over E-AppAbs to $`(\lambda x.x\,x)\,\mathsf{id}`; E-AppAbs to $`\mathsf{id}\,\mathsf{id}`; E-AppAbs to $`\mathsf{id}`. CBN, 4 steps: N-AppAbs copies the operand at step 1, giving $`(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id})`; N-App1 over N-AppAbs; N-AppAbs; N-AppAbs. Both reach $`\mathsf{id}`.

*15.2.* CBV: $`\to(\lambda x.\lambda y.x)\,\mathsf{id}\to\lambda y.\mathsf{id}`. CBN: $`\to_{\mathrm n}\lambda y.\mathsf{id}\,\mathsf{id}` in one step. Different terms; see Example 15.31.

*15.3.* CBV: E-App2 over $`\Omega\to\Omega` gives $`\mathsf{id}\,\Omega\to\mathsf{id}\,\Omega`; steps 6–8 of Theorem 15.11 apply. CBN: $`\mathsf{id}\,\Omega\to_{\mathrm n}\Omega`, which loops by Theorem 15.9. $`\lambda z.\Omega` is a value, a normal form in zero steps. (a) Every conclusion has an application on the left; no rule steps under $`\lambda`. (b) For example $`\dfrac{t\to t'}{\lambda x.t\to\lambda x.t'}`; with it $`\lambda z.\Omega` loops.

*15.4.* CBN: $`t\to_{\mathrm n}\lambda z.\Omega`, a value; $`t\,\mathsf{id}\to_{\mathrm n}(\lambda z.\Omega)\,\mathsf{id}\to_{\mathrm n}\Omega`, then diverges. CBV: $`t\to t` and $`t\,\mathsf{id}\to t\,\mathsf{id}`; both diverge. Only CBN on $`t` reaches a value.

*15.5.* By induction $`A_k` reaches $`\mathsf{id}` in exactly $`k` steps under either strategy. CBV: $`k+2`. CBN: $`1+k+1+k=2k+2`. Exercise 15.1 is $`k=1`.

*15.6.* $`(\lambda x.x\,x)\,\mathsf{id}\Rrightarrow\mathsf{id}\,\mathsf{id}\Rrightarrow\mathsf{id}`, but the only parallel reducts of $`(\lambda x.x\,x)\,\mathsf{id}` are itself and $`\mathsf{id}\,\mathsf{id}`: the redex $`\mathsf{id}\,\mathsf{id}` is _created_ by the step, not present before.

*15.7.* Hint: without the choice of $`y`, $`[x\mapsto s](\lambda y.t_1)` would first rename $`y`, and the induction hypothesis would not apply to the renamed body directly; alpha-equivalence lets us pick the representative.

*Further reading.*

* H. P. Barendregt, _The Lambda Calculus: Its Syntax and Semantics_ (North-Holland, 1984): confluence, standardization, normalization in full generality.
* M. Takahashi, “Parallel reductions in $`\lambda`-calculus”, _Information and Computation_ 118 (1995): the complete-development (triangle) proof followed in §15.6.
* G. D. Plotkin, “Call-by-name, call-by-value and the $`\lambda`-calculus”, _Theoretical Computer Science_ 1 (1975): Plotkin’s theorem of §15.7.
* D. Kozen, a short alternative proof of Church–Rosser ([PDF](https://www.cs.cornell.edu/kozen/Papers/ChurchRosser.pdf)).
* B. C. Pierce, _Types and Programming Languages_ (TAPL), §§5.1–5.3. [Source sections](lambda-card/index.html#lambda-sources)

# Sources and Formalization
%%%
tag := "ch15-notes"
number := false
%%%

TAPL §5.1 compares strategies; §5.3 gives the call-by-value rules; $`\Omega` and “diverge” are from TAPL §5.2. The parallel-reduction proof of Church–Rosser follows Takahashi (1995) and Barendregt (1984). No Lean declaration is cited in this chapter. [Source sections](lambda-card/index.html#lambda-sources)

* *Theorem 15.8 (Determinacy of call by value).* Formulated in this book (corresponds to TAPL §3.5). Paper proof only ([§15.3](chapter-15/index.html#ch15-s3)).
* *Theorem 15.9 (Determinacy of call by name).* Formulated in this book. Paper proof only ([§15.3](chapter-15/index.html#ch15-s3)).
* *Theorem 15.11 (Call by name returns where call by value diverges).* Formulated in this book. Paper proof only ([§15.4](chapter-15/index.html#ch15-s4)).
* *Lemma 15.14 (Compatibility of $`\to_\beta^*`).* Formulated in this book. Paper proof only ([§15.5](chapter-15/index.html#ch15-s5)).
* *Theorem 15.16 (Church–Rosser).* Source: Barendregt (1984) / Takahashi (1995). Paper proof only ([§15.6](chapter-15/index.html#ch15-s6)).
* *Lemma 15.19 (Reflexivity).* Source: Takahashi (1995). Paper proof only ([§15.6](chapter-15/index.html#ch15-s6)).
* *Lemma 15.20 (Sandwich).* Source: Takahashi (1995). Paper proof only ([§15.6](chapter-15/index.html#ch15-s6)).
* *Lemma 15.21 (Composition of substitutions).* Source: Barendregt (1984). Paper proof only (sketch, [§15.6](chapter-15/index.html#ch15-s6)).
* *Lemma 15.22 (Parallel substitution).* Source: Takahashi (1995). Paper proof only ([§15.6](chapter-15/index.html#ch15-s6)).
* *Lemma 15.25 (Triangle).* Source: Takahashi (1995). Paper proof only ([§15.6](chapter-15/index.html#ch15-s6)).
* *Corollary 15.26 (Diamond for $`\Rrightarrow`).* Source: Takahashi (1995). Paper proof only ([§15.6](chapter-15/index.html#ch15-s6)).
* *Lemma 15.27 (The diamond lifts to $`R^*`).* Source: Barendregt (1984). Paper proof only ([§15.6](chapter-15/index.html#ch15-s6)).
* *Corollary 15.28 (Uniqueness of normal forms).* Formulated in this book. Paper proof only ([§15.7](chapter-15/index.html#ch15-s7)).
* *Lemma 15.29 (Strategies are sub-relations of full β).* Formulated in this book. Paper proof only ([§15.7](chapter-15/index.html#ch15-s7)).
* *Corollary 15.30 (Strategies agree up to joining).* Formulated in this book. Paper proof only ([§15.7](chapter-15/index.html#ch15-s7)).
