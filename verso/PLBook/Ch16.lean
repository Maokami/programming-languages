import PLBook.Disclosure
import PLBook.Lambda.CEK

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Environments, Closures, and Evaluation Contexts (CEK)" =>
%%%
tag := "ch16"
file := "chapter-16"
%%%

:::chapterGuide
*In this chapter.* Part 2 · operational semantics of functions. This is the bridge from the substitution-based calculus ([Chapters 14–15](chapter-14/index.html)) to an environment-based abstract machine, and it is the last chapter of Part 2 without types.

*Limit of Chapters 14–15.* Rule E-AppAbs performs $`[x\mapsto v_2]t_{12}` as one atomic step that copies and renames whole terms, while the congruence rules re-derive the position of the next redex from the root at every step. No real implementation works this way.

*Next.* [Chapters 17–20](chapter-17/index.html) add types to the substitution semantics. Theorem 16.17 shows that the CEK machine computes the same answers, so the safety results proved there carry over to the machine. Later, [Chapter 27](chapter-27/index.html) (exceptions and CPS) reuses continuations as first-class data.
:::

*Lean 4* · [CEK.lean](lean/CEK.html) (5 theorems: determinacy, well-formedness preservation, administrative measure, progress, and Example 16.13 trace; unloading and simulation proofs are paper-only)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * Where
*
  * [environment](glossary/index.html#term-environment)
  * $`\rho[x\mapsto w]`
  * A finite map recording values for variables.
  * [§16.3](chapter-16/index.html#ch16-s3)
*
  * [closure](glossary/index.html#term-closure)
  * $`\langle\lambda x.t,\rho\rangle`
  * Function code paired with its environment at definition time.
  * [§16.3](chapter-16/index.html#ch16-s3)
*
  * [evaluation context](glossary/index.html#term-evaluation-context)
  * $`E[\square]`
  * What surrounds the term currently being evaluated.
  * [§16.4](chapter-16/index.html#ch16-s4)
*
  * [continuation](glossary/index.html#term-continuation)
  * $`\kappa`
  * A stack of pending operations, innermost first.
  * [§16.5](chapter-16/index.html#ch16-s5)
*
  * [frame](glossary/index.html#term-frame)
  * $`\mathsf{arg},\mathsf{fn}`
  * One pending operation on the stack.
  * [§16.5](chapter-16/index.html#ch16-s5)
*
  * [unloading](glossary/index.html#term-unloading)
  * $`\lVert S\rVert`
  * Recover a term by carrying out delayed substitutions and filling the hole.
  * [§16.6](chapter-16/index.html#ch16-s6)
:::

# Motivation: what substitution hides
%%%
tag := "ch16-s1"
%%%

[Chapter 15](chapter-15/index.html#ch15-s2) evaluated terms by call by value (CBV) with three rules: E-App1, E-App2, and E-AppAbs ([Lambda Card C.1](lambda-card/index.html#lambda-c1)). Each rule is simple, but read as an algorithm it has two hidden costs.

1. *Substitution is eager copying.* In $`(\lambda x.\,x\,x)\,v` the value $`v` is copied into two places. If $`v` is a large abstraction, each copy may also need its bound variables renamed ([Chapter 14](chapter-14/index.html#ch14-s2)).
2. *Finding the redex is repeated search.* A step deep inside $`t_1\,t_2` is derived through a tower of congruence rules. The next step rebuilds that tower from the root.

Compilers and interpreters avoid both costs.

* Against (1), they _delay_ substitution. They keep a table, the *environment*, that records which value each variable stands for. A variable is looked up only when it is reached.
* Against (2), they keep an explicit *continuation*, a stack of pending work, so the next redex is always at hand.

A function value then has to carry the table that was current when it was _created_, not the one current when it is _called_. Such a value is a *closure*.

[Chapter 5](chapter-05/index.html#ch05-s2) already met half of this idea. To lift a path of $`c` to a path of $`c;k`, it kept the suffix $`k` fixed and executed inside the hole of $`\square;k`. This chapter generalizes that sequence context in two stages: first to evaluation contexts $`E[\,]` for lambda terms, then to a first-order data structure $`\kappa` that a machine can manipulate.

# Intuition and a first example
%%%
tag := "ch16-s2"
%%%

Let $`\mathsf{K}=\lambda x.\lambda y.x`, and consider the closed term

$$`t_0 \;=\; (\mathsf{K}\;\mathsf{id})\;\mathsf{d}, \qquad \mathsf{id}=\lambda z.z,\quad \mathsf{d}=\lambda u.u\,u.`

*Substitution semantics.* E-App1 with E-AppAbs gives $`\mathsf{K}\,\mathsf{id}\to\lambda y.\mathsf{id}`, so $`t_0\to(\lambda y.\mathsf{id})\,\mathsf{d}\to\mathsf{id}`.

*Environment semantics.* Evaluating $`\mathsf{K}\,\mathsf{id}` does not build the term $`\lambda y.\mathsf{id}`. It builds the pair

$$`\langle \lambda y.x,\ \{x\mapsto \langle\lambda z.z,\varnothing\rangle\}\rangle,`

made of the code $`\lambda y.x` and an environment that says what $`x` means. Applying this closure to $`\mathsf{d}` extends that environment with $`y`. The body $`x` is then looked up and yields the closure of $`\mathsf{id}`.

*Example 16.1 (Why closures must capture their environment).* Let

$$`t_1=(\lambda x.\,(\lambda f.\,(\lambda x.\,f\,\mathsf{0'})\,\mathsf{1'})\,(\lambda y.x))\,\mathsf{2'},`

where $`\mathsf{0'},\mathsf{1'},\mathsf{2'}` are three pairwise distinct closed values that serve as labels (for instance $`\mathsf{n'}=\lambda a_1.\cdots\lambda a_{n+1}.a_1`, which are distinct up to alpha-equivalence because each binds a different number of parameters). Under substitution, $`\lambda y.x` becomes $`\lambda y.\mathsf{2'}` before $`f` is ever called, so the result is $`\mathsf{2'}`.

A naive interpreter that stores _only the code_ $`\lambda y.x` and, at the call, looks $`x` up in the _caller’s_ table finds the inner binding $`x=\mathsf{1'}` and returns $`\mathsf{1'}`. This is *dynamic scoping* (Definition 16.19). The two strategies disagree, so dynamic scoping is not a correct implementation of the substitution semantics. Closures restore agreement.

# Syntax, environments, and closures
%%%
tag := "ch16-s3"
%%%

We work with the untyped terms of [Lambda Card C.1](lambda-card/index.html#lambda-c1), restricted to _closed_ programs.

*Definition 16.2 (Terms and values, recalled).*

$$`t ::= x \mid \lambda x.t \mid t\,t \qquad v ::= \lambda x.t`

Terms are identified up to alpha-equivalence. $`\mathrm{FV}` and $`[x\mapsto s]t` are as in [Chapter 14](chapter-14/index.html#ch14-s1).

*Definition 16.3 (Environments and closures).* Machine values (closures) $`w` and environments $`\rho` are defined _simultaneously_ by induction:

$$`w ::= \langle \lambda x.t,\ \rho\rangle \qquad \rho ::= \varnothing \mid \rho[x\mapsto w].`

An environment is a finite map from variables to closures. In $`\rho[x\mapsto w]` the new binding _shadows_ any earlier binding of $`x`. We write $`\mathrm{dom}(\rho)` for the set of variables it binds and $`\rho(x)` for the last binding of $`x`.

Because the definition is inductive, every closure is a _finite_ tree. This is what makes the structural recursion of Definition 16.14 well founded.

In Example 16.1, the code $`\lambda y.x` alone cannot tell us which value to use for $`x`. Saving the environment when the function is created lets us look up $`x` there at call time, even if the caller has since rebound the name.

*Definition 16.4 (Well-formedness).* We define well-formedness of closures and environments simultaneously, by induction on Definition 16.3.

* A closure $`\langle\lambda x.t,\rho\rangle` is _well formed_ if $`\mathrm{FV}(\lambda x.t)\subseteq\mathrm{dom}(\rho)` and $`\rho` is well formed.
* An environment is _well formed_ if every closure in its range is well formed.
* A pair $`(t,\rho)` is well formed if $`\mathrm{FV}(t)\subseteq\mathrm{dom}(\rho)` and $`\rho` is well formed.

*Remark (environments are not typing contexts).* [Chapter 18](chapter-18/index.html#ch18-s1) uses typing contexts $`\Gamma`, which forbid repeated names by alpha-renaming. Environments instead allow repeated names, with shadowing, because the machine never renames. Rules that extend $`\rho` therefore need no freshness side condition. This is one practical gain of environments.

# Evaluation contexts: generalizing sequence contexts
%%%
tag := "ch16-s4"
%%%

*Definition 16.5 (CBV evaluation contexts).*

$$`E ::= \square \mid E\,t \mid v\,E`

$`E[t]` denotes $`E` with its unique hole replaced by $`t`. Filling a hole is literal replacement. It never renames, so it can capture variables. We only fill holes with terms whose free variables are not bound around the hole. This always holds here, because $`E` never places the hole under a $`\lambda`.

*Definition 16.6 (Context-based reduction).* $`t\to_{\mathrm{ctx}}t'` holds iff $`t=E[(\lambda x.t_{12})\,v_2]` and $`t'=E[[x\mapsto v_2]t_{12}]` for some $`E`, $`x`, $`t_{12}`, and $`v_2`.

*Lemma 16.7 (Contexts express the congruence rules).* For all $`t,t'`: $`t\to t'` (rules of C.1) iff $`t\to_{\mathrm{ctx}}t'`.

*Proof strategy.* For ($`\Rightarrow`) we induct on the derivation of $`t\to t'`: each congruence rule adds one frame to the context. For ($`\Leftarrow`) we induct on the structure of $`E`: each frame is undone by one congruence rule.

*Proof.*

1. ($`\Rightarrow`) _Case E-AppAbs._ Take $`E=\square`.
2. _Case E-App1_, with premise $`t_1\to t_1'`. The induction hypothesis gives $`t_1=E_1[r]` and $`t_1'=E_1[r']`. Put $`E=E_1\,t_2`.
3. _Case E-App2_, with premise $`t_2\to t_2'`. Symmetrically, put $`E=v_1\,E_2`.
4. ($`\Leftarrow`) _Case $`E=\square`._ The step is E-AppAbs.
5. _Case $`E=E_1\,t`._ The induction hypothesis gives $`E_1[r]\to E_1[r']`. E-App1 lifts this step.
6. _Case $`E=v\,E_1`._ E-App2 lifts the step in the same way. $`\square`

*Lemma 16.8 (Unique decomposition).* Every closed term $`t` is either a value, or equal to $`E[(\lambda x.t_{12})\,v_2]` for exactly one context $`E` and one redex.

*Proof sketch.* We use structural induction on $`t`. A closed term is not a variable. An abstraction is a value. For $`t_1\,t_2` there are three cases:

* If $`t_1` is not a value, decompose $`t_1` and use $`E\,t_2`.
* If $`t_1` is a value and $`t_2` is not, use $`v\,E`.
* If both are values, the term is itself a redex with $`E=\square`. The value $`t_1` is an abstraction because it is closed.

Uniqueness follows because the three cases are mutually exclusive, and values have no decomposition, since $`E` never enters a $`\lambda`. This is the determinacy result of [Chapter 15](chapter-15/index.html#ch15-s3) restated.

*Table 16.A (Comparison with Chapter 5).*

:::table +header
*
  * Aspect
  * Chapter 5 (IMP)
  * This chapter (λ, CBV)
*
  * Context
  * $`\square;k` (one frame shape)
  * $`E::=\square\mid E\,t\mid v\,E`
*
  * What fills the hole
  * the residual command
  * the term under evaluation
*
  * Lifting lemma
  * [Lemma 5.6](chapter-05/index.html#ch05-s2) (path lifting)
  * Lemma 16.7 / Exercise 16.4
*
  * Written inside-out as a stack
  * suffix $`k`
  * continuation $`\kappa` (Definition 16.9)
:::

# The CEK machine
%%%
tag := "ch16-s5"
%%%

Read $`E` from the hole outward and you get a stack of frames. That stack is the *K*ontinuation. CEK keeps the *C*ontrol (the current term), the *E*nvironment, and the continuation, following Felleisen and Friedman.

*Definition 16.9 (Continuations).*

$$`\kappa ::= \mathsf{halt} \mid \mathsf{arg}(t,\rho,\kappa) \mid \mathsf{fn}(w,\kappa)`

* $`\mathsf{arg}(t,\rho,\kappa)` means: “I am evaluating an operator; next evaluate the operand $`t` in $`\rho`.”
* $`\mathsf{fn}(w,\kappa)` means: “the operator evaluated to $`w`; I am evaluating its operand.”

*Definition 16.10 (States).* A state is either an _eval_ state $`\langle t,\rho,\kappa\rangle` or a _return_ state $`\langle\!\langle w,\kappa\rangle\!\rangle`. The initial state for a closed $`t` is $`\langle t,\varnothing,\mathsf{halt}\rangle`. A state $`\langle\!\langle w,\mathsf{halt}\rangle\!\rangle` is _final_.

*Definition 16.11 (CEK transitions $`\Rightarrow`).*

$$`\begin{array}{lll}
\langle x,\rho,\kappa\rangle & \Rightarrow \langle\!\langle \rho(x),\kappa\rangle\!\rangle & \textsf{M-Var}\quad (x\in\mathrm{dom}(\rho))\\
\langle \lambda x.t,\rho,\kappa\rangle & \Rightarrow \langle\!\langle \langle\lambda x.t,\rho\rangle,\kappa\rangle\!\rangle & \textsf{M-Abs}\\
\langle t_1\,t_2,\rho,\kappa\rangle & \Rightarrow \langle t_1,\rho,\mathsf{arg}(t_2,\rho,\kappa)\rangle & \textsf{M-App}\\
\langle\!\langle w,\mathsf{arg}(t_2,\rho,\kappa)\rangle\!\rangle & \Rightarrow \langle t_2,\rho,\mathsf{fn}(w,\kappa)\rangle & \textsf{M-Arg}\\
\langle\!\langle w_2,\mathsf{fn}(\langle\lambda x.t_{12},\rho'\rangle,\kappa)\rangle\!\rangle & \Rightarrow \langle t_{12},\rho'[x\mapsto w_2],\kappa\rangle & \textsf{M-Call}
\end{array}`

:::figureDiagram "ch16-cek-machine"
Follow the top frame from the return state. The `let` bindings and integer addition below the arrows are pseudocode for illustrating scope. Example 16.1 shows the same distinction with pure lambda terms.
:::

:::annotatedFormula
*Entering the function body with `M-Call`*

$$`\langle\!\langle w_2,\mathsf{fn}(\langle\lambda x.t_{12},\rho'\rangle,\kappa)\rangle\!\rangle \Rightarrow \langle t_{12},\rho'[x\mapsto w_2],\kappa\rangle`

* $`w_2` is the argument value just computed. On this machine it too is a closure.
* The function closure $`\langle\lambda x.t_{12},\rho'\rangle` taken from the frame carries the environment at definition time.
* In $`\rho'[x\mapsto w_2]` the new parameter binding shadows any earlier binding of the same name.
* $`\kappa` is the continuation left after popping the frame. The body returns its result to this same continuation.
:::

Three points about these rules:

* *Static scoping.* M-Call uses the closure’s _own_ environment $`\rho'`, never the caller’s.
* *No freshness condition.* No rule performs substitution or renaming, so no rule needs a fresh-variable side condition. (This contrasts with the constraint-generation rules of [Chapter 22](chapter-22/index.html). There, “fresh” means _never used anywhere in the whole generation_, and the sets of variables generated by different premises must be pairwise disjoint. That convention belongs before the constraint rules and is not needed here.)
* *Determinism by construction.* At most one rule applies to each state: the left-hand sides do not overlap.

*Lemma 16.12 (CEK determinacy).* For all states $`S,S_1,S_2`, if $`S\Rightarrow S_1` and $`S\Rightarrow S_2`, then $`S_1=S_2`. Consequently, if $`S\Rightarrow^*\langle\!\langle w_1,\mathsf{halt}\rangle\!\rangle` and $`S\Rightarrow^*\langle\!\langle w_2,\mathsf{halt}\rangle\!\rangle`, then $`w_1=w_2`.

*Proof.* Case analysis on the two derivations of $`S\Rightarrow S_1` and $`S\Rightarrow S_2`: each syntactic shape of $`S` matches at most one rule, and in `M-Var` the lookup $`\rho(x)` is a function. Multi-step uniqueness then follows by induction on the first run, using the fact that final states $`\langle\!\langle w,\mathsf{halt}\rangle\!\rangle` have no outgoing transition. $`\square`

:::disclosure
Lean 4 formalization · `step_det` and `star_det_final`

```signature
theorem PLBook.CEK.step_det
    {s s₁ s₂ : PLBook.CEK.State}
    (h₁ : PLBook.CEK.Step s s₁)
    (h₂ : PLBook.CEK.Step s s₂) : s₁ = s₂
```

```signature
theorem PLBook.CEK.star_det_final :
    ∀ {s : PLBook.CEK.State} {w₁ w₂ : PLBook.CEK.Clo},
      PLBook.CEK.Star s (PLBook.CEK.State.ret w₁ PLBook.CEK.Kont.halt) →
      PLBook.CEK.Star s (PLBook.CEK.State.ret w₂ PLBook.CEK.Kont.halt) →
      w₁ = w₂
```

One-step determinacy follows directly by case splitting on the two `Step` derivations; multi-step determinacy inducts on `Star` with the target generalized and applies `final_no_step` at the base case. [View full proof in CEK.lean](lean/CEK.html#step_det)
:::

*Example 16.13 (Trace of $`t_0=(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`).* Abbreviations:

* $`c_K=\langle\lambda x.\lambda y.x,\varnothing\rangle`, $`c_{id}=\langle\lambda z.z,\varnothing\rangle`, $`c_d=\langle\lambda u.u\,u,\varnothing\rangle`;
* $`\rho_1=\varnothing[x\mapsto c_{id}]`;
* $`c_1=\langle\lambda y.x,\rho_1\rangle`, $`\kappa_1=\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})`.

*Table 16.B (CEK trace of $`(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`).*

:::table +header
*
  * Step
  * State
  * Rule
*
  * 0
  * $`\langle(\mathsf{K}\,\mathsf{id})\,\mathsf{d},\varnothing,\mathsf{halt}\rangle`
  * `M-App`
*
  * 1
  * $`\langle\mathsf{K}\,\mathsf{id},\varnothing,\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})\rangle`
  * `M-App`
*
  * 2
  * $`\langle\mathsf{K},\varnothing,\mathsf{arg}(\mathsf{id},\varnothing,\kappa_1)\rangle`
  * `M-Abs`
*
  * 3
  * $`\langle\!\langle c_K,\mathsf{arg}(\mathsf{id},\varnothing,\kappa_1)\rangle\!\rangle`
  * `M-Arg`
*
  * 4
  * $`\langle\mathsf{id},\varnothing,\mathsf{fn}(c_K,\kappa_1)\rangle`
  * `M-Abs`
*
  * 5
  * $`\langle\!\langle c_{id},\mathsf{fn}(c_K,\kappa_1)\rangle\!\rangle`
  * `M-Call`
*
  * 6
  * $`\langle\lambda y.x,\rho_1,\kappa_1\rangle`
  * `M-Abs`
*
  * 7
  * $`\langle\!\langle c_1,\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})\rangle\!\rangle`
  * `M-Arg`
*
  * 8
  * $`\langle\mathsf{d},\varnothing,\mathsf{fn}(c_1,\mathsf{halt})\rangle`
  * `M-Abs`
*
  * 9
  * $`\langle\!\langle c_d,\mathsf{fn}(c_1,\mathsf{halt})\rangle\!\rangle`
  * `M-Call`
*
  * 10
  * $`\langle x,\rho_1[y\mapsto c_d],\mathsf{halt}\rangle`
  * `M-Var`
*
  * 11
  * $`\langle\!\langle c_{id},\mathsf{halt}\rangle\!\rangle`
  * final
:::

The substitution semantics took 2 steps, and the machine took 11. Exactly two of the machine’s steps (5 and 9) are `M-Call`, one for each E-AppAbs step. The other steps are “administrative”: they search for the redex and look up variables. Theorem 16.17 makes this correspondence precise.

:::disclosure
Lean 4 formalization · `example_t0_trace`

```signature
theorem PLBook.CEK.example_t0_trace :
    PLBook.CEK.Star
      (PLBook.CEK.State.ev PLBook.CEK.tmT0 PLBook.CEK.Env.nil PLBook.CEK.Kont.halt)
      (PLBook.CEK.State.ret
        (PLBook.CEK.Clo.mk "z" (PLBook.CEK.Tm.var "z") PLBook.CEK.Env.nil)
        PLBook.CEK.Kont.halt)
```

The proof replays the exact 11 constructors of Table 16.B from `tmT0` to the final closure for `id`. [View full proof in CEK.lean](lean/CEK.html#example_t0_trace)
:::

:::disclosure
*Quick check.* Does `M-Call` extend the caller’s environment or the closure’s $`\rho'`?

It extends the closure’s $`\rho'`. From row 9 to row 10 of Table 16.B we bind $`y` in $`\rho_1`, so looking up $`x` in the body still yields $`c_{id}`.
:::

# Correctness: the closure interpretation
%%%
tag := "ch16-s6"
%%%

To compare a machine state with a term, we read the closure back as a term by performing all the delayed substitutions.

Rows 10 and 11 of Table 16.B look different, yet both read back as $`\lambda z.z`. Lookup only reveals a value already recorded in the environment. Such an administrative step takes zero steps in the substitution semantics. By contrast, `M-Call` from row 9 to row 10 binds the argument to the parameter. Reading back reveals one reduction of a function application.

*Definition 16.14 (Unloading).* By simultaneous structural recursion on Definition 16.3:

$$`\begin{aligned}
\|\langle\lambda x.t,\rho\rangle\| &= \rho^*(\lambda x.t)\\
\rho^*(t) &= [x_1\mapsto\|w_1\|]\cdots[x_n\mapsto\|w_n\|]\,t \quad\text{for }\rho=\varnothing[x_1\mapsto w_1]\cdots[x_n\mapsto w_n]
\end{aligned}`

The innermost substitution is the _latest_ binding, $`x_n`. That one is applied first, so it wins over earlier bindings of the same name. Because every $`\|w_i\|` is closed (Lemma 16.15), the substitutions commute up to shadowing, and $`\rho^*(t)` is closed whenever $`(t,\rho)` is well formed.

Continuations unload to evaluation contexts:

$$`\|\mathsf{halt}\|=\square,\qquad \|\mathsf{arg}(t,\rho,\kappa)\|=\|\kappa\|[\square\,\rho^*(t)],\qquad \|\mathsf{fn}(w,\kappa)\|=\|\kappa\|[\|w\|\,\square].`

States unload to terms: $`\|\langle t,\rho,\kappa\rangle\|=\|\kappa\|[\rho^*(t)]` and $`\|\langle\!\langle w,\kappa\rangle\!\rangle\|=\|\kappa\|[\|w\|]`.

*Lemma 16.15 (Closedness).* If $`w` is well formed, then $`\|w\|` is a closed value. If $`(t,\rho)` is well formed, then $`\rho^*(t)` is closed.

*Proof sketch.* Simultaneous induction on Definition 16.3. Each $`[x_i\mapsto\|w_i\|]` removes $`x_i` from the free variables and adds none, since $`\|w_i\|` is closed by the induction hypothesis and [Chapter 14, Theorem 14.10](chapter-14/index.html#ch14-s3).

*Lemma 16.16 (Environment extension).* Suppose $`\langle\lambda x.t_{12},\rho'\rangle` and $`w_2` are well formed. Write $`\rho'^*(\lambda x.t_{12})=\lambda z.s` (with $`z` chosen fresh for $`\rho'` and $`t_{12}` by alpha-equivalence). Then

$$`(\rho'[x\mapsto w_2])^*(t_{12}) = [z\mapsto\|w_2\|]s.`

In particular, choosing the bound name $`x` itself to be fresh for $`\rho'` gives $`\rho'^*(\lambda x.t_{12})=\lambda x.\rho'^*(t_{12})` and $`(\rho'[x\mapsto w_2])^*(t_{12})=[x\mapsto\|w_2\|](\rho'^*(t_{12}))`.

*Proof sketch.* By alpha-equivalence of $`\lambda x.t_{12}`, rename the bound parameter to a variable $`z` not in $`\mathrm{dom}(\rho')` and not free in $`t_{12}` (so $`\lambda x.t_{12}=\lambda z.[x\mapsto z]t_{12}`). Because every closure in $`\rho'` unloads to a closed value (Lemma 16.15), $`z` does not occur free in any term substituted by $`\rho'^*`. Pushing $`\rho'^*` under $`\lambda z` therefore needs no further renaming, giving $`\rho'^*(\lambda z.t')=\lambda z.\rho'^*(t')`. Now iterate [Chapter 15, Lemma 15.21](chapter-15/index.html#ch15-s6) (composition of substitutions, valid because every substituted term is closed and $`z\notin\mathrm{dom}(\rho')`) across the bindings of $`\rho'` to commute $`[z\mapsto\|w_2\|]` past every binding in $`\rho'^*`.

*Theorem 16.17 (Correctness of CEK).* Let $`t` be closed and $`v` a value. Then

$$`t\to^* v \quad\iff\quad \exists w.\ \langle t,\varnothing,\mathsf{halt}\rangle\Rightarrow^*\langle\!\langle w,\mathsf{halt}\rangle\!\rangle \ \text{ and }\ \|w\|=v.`

*Proof strategy.* We relate each machine step to _zero or one_ substitution steps. One direction is a _simulation_; the other needs a measure.

* *Simulation.* Every machine step preserves well-formedness and either leaves the unloaded term unchanged (administrative steps) or performs exactly one $`\to` step (`M-Call`).
* *Measure.* Administrative steps cannot go on forever without an `M-Call`. Without this, the machine could stall forever on a term that $`\to` evaluates to a value.

The induction for ($`\Rightarrow`) is on the length of $`t\to^* v`, with the property quantified over _all_ states that unload to the current term. This is the same “quantify inside” lesson as [Chapter 3’s determinacy proof](chapter-03/index.html#ch03-s2): a fixed state would not match the next induction hypothesis.

*Proof.*

1. *(Invariant)* Every state reachable from $`\langle t,\varnothing,\mathsf{halt}\rangle` is well formed. _Case analysis on the five rules._ `M-Var` uses $`x\in\mathrm{dom}(\rho)`, which holds by the invariant. `M-Call` uses the closure’s well-formedness, which guarantees $`\mathrm{FV}(t_{12})\subseteq\mathrm{dom}(\rho')\cup\{x\}`.
2. *(Administrative steps)* For `M-Var`, `M-Abs`, `M-App`, and `M-Arg`, if $`S\Rightarrow S'` then $`\|S\|=\|S'\|`: `M-Var` uses $`\rho^*(x)=\|\rho(x)\|` by Definition 16.14; `M-Abs` uses $`\rho^*(\lambda x.t)=\|\langle\lambda x.t,\rho\rangle\|`; `M-App` uses $`\rho^*(t_1t_2)=\rho^*(t_1)\,\rho^*(t_2)` together with the plug equation for $`\mathsf{arg}`; and `M-Arg` unloads both sides to $`\|\kappa\|[\|w\|\,\rho^*(t_2)]`.
3. *(Call step)* For `M-Call`, $`\|S\|\to\|S'\|`. We have $`\|S\|=\|\kappa\|[(\lambda z.s)\,\|w_2\|]`, where $`\|w_2\|` is a value by Lemma 16.15. By Lemma 16.16, $`\|S'\|=\|\kappa\|[[z\mapsto\|w_2\|]s]`. Lemma 16.7, applied with $`E=\|\kappa\|`, gives one E-AppAbs step.
4. *(Measure)* Define $`m(\langle t,\rho,\kappa\rangle)=2|t|+|\kappa|` and $`m(\langle\!\langle w,\kappa\rangle\!\rangle)=|\kappa|`, where $`|t|` is the size of $`t` ([Chapter 14, Definition 14.4](chapter-14/index.html#ch14-s1)) and the continuation weight is given by $`|\mathsf{halt}|=0`, $`|\mathsf{arg}(t,\rho,\kappa)|=2|t|+1+|\kappa|`, and $`|\mathsf{fn}(w,\kappa)|=|\kappa|`. Each administrative step strictly decreases $`m` (by 2 on `M-Var`, by $`2|\lambda x.t|=2+2|t|\ge 4` on `M-Abs`, by 1 on `M-App`, and by 1 on `M-Arg`; see Exercise 16.8). Hence every maximal run of administrative steps is finite.
5. *(Progress of the machine)* A well-formed state that is not final has a transition. Case on the state: variables are in the domain by well-formedness; abstractions and applications always step; a return state with $`\mathsf{arg}` or $`\mathsf{fn}` on top steps because every closure wraps an abstraction.
6. *($`\Leftarrow`)* Given a run to $`\langle\!\langle w,\mathsf{halt}\rangle\!\rangle`, steps 2–3 give $`t=\|\langle t,\varnothing,\mathsf{halt}\rangle\|\to^*\|\langle\!\langle w,\mathsf{halt}\rangle\!\rangle\|=\|w\|`.
7. *($`\Rightarrow`)* We prove $`Q(n)` by induction on $`n`, where $`Q(n)` states: for all well-formed $`S`, if $`\|S\|\to^n v` then $`S\Rightarrow^*\langle\!\langle w,\mathsf{halt}\rangle\!\rangle` with $`\|w\|=v`. Given $`S`, run administrative steps; by step 4 they stop at some $`S_1` with $`\|S_1\|=\|S\|`. By step 5, $`S_1` is either final or about to take `M-Call`. If $`S_1` is final, then $`\|S_1\|` is a value, so $`n=0` because values are normal forms, giving $`v=\|S_1\|=\|w\|`. Otherwise $`S_1\Rightarrow S_2` by `M-Call` and $`\|S_1\|\to\|S_2\|`; since $`\|S_1\|` is a redex inside a context it is not a value, so $`n\ge 1`. By determinacy ([Chapter 15, Theorem 15.8](chapter-15/index.html#ch15-s3)), $`\|S_2\|\to^{n-1}v`, and $`Q(n-1)` applied to $`S_2` completes the induction.
8. Instantiate step 7 with the initial state $`\langle t,\varnothing,\mathsf{halt}\rangle`, whose unloading is $`\varnothing^*(t)=t`. $`\square`

:::disclosure
Lean 4 formalization · `wf_preservation`, `admin_measure_decreases`, and `progress`

```signature
theorem PLBook.CEK.wf_preservation
    {s s' : PLBook.CEK.State}
    (hwf : PLBook.CEK.WFState s)
    (hstep : PLBook.CEK.Step s s') : PLBook.CEK.WFState s'
```

```signature
theorem PLBook.CEK.admin_measure_decreases
    {s s' : PLBook.CEK.State}
    (h : PLBook.CEK.AdminStep s s') : s'.measure < s.measure
```

```signature
theorem PLBook.CEK.progress
    {s : PLBook.CEK.State}
    (hwf : PLBook.CEK.WFState s) :
    s.isFinal ∨ ∃ s', PLBook.CEK.Step s s'
```

These three theorems formalize steps 1, 4, and 5 of Theorem 16.17 directly over the CEK transition relation without named-variable substitution; the unloading equations and simulation steps (2–3 and 6–8) remain paper proofs. [View full proof in CEK.lean](lean/CEK.html#wf_preservation)
:::

*Corollary 16.18 (Divergence agrees).* A closed term $`t` diverges under CBV iff the machine runs forever from $`\langle t,\varnothing,\mathsf{halt}\rangle`.

*Proof.* Divergence of the machine means infinitely many `M-Call` steps (by step 4 of Theorem 16.17), hence an infinite $`\to` path by step 3. Conversely, if the machine halted, the result would contradict divergence by step 6 of Theorem 16.17 together with determinacy ([Chapter 15, Theorem 15.8](chapter-15/index.html#ch15-s3)). $`\square`

# Dynamic scoping: the counterexample made formal
%%%
tag := "ch16-s7"
%%%

*Definition 16.19 (Dynamic-scope machine).* Replace closures by bare abstractions. Keep one current environment, and change the call rule to

$$`\langle\!\langle w_2,\mathsf{fn}(\lambda x.t_{12},\kappa)\rangle\!\rangle_\rho \Rightarrow_{\mathrm{dyn}} \langle t_{12},\rho[x\mapsto w_2],\kappa\rangle,`

where $`\rho` is the environment at the _call site_.

*Theorem 16.20 (Failure of dynamic scoping).* Theorem 16.17 fails for $`\Rightarrow_{\mathrm{dyn}}`.

*Proof.* Run the term $`t_1` of Example 16.1. When $`f` is called, the caller’s environment maps $`x\mapsto\mathsf{1'}`, so the body $`x` of $`\lambda y.x` yields $`\mathsf{1'}`. But $`t_1\to^*\mathsf{2'}\ne\mathsf{1'}`. $`\square`

*Table 16.C (Substitution versus CEK closures versus dynamic scoping).*

:::table +header
*
  * Aspect
  * Substitution (Ch. 14–15)
  * CEK closures (this chapter)
  * Dynamic scope
*
  * Function value
  * $`\lambda x.t` (closed)
  * $`\langle\lambda x.t,\rho\rangle`
  * $`\lambda x.t` (open)
*
  * Free variable resolved at
  * substitution time
  * definition site (via $`\rho`)
  * call site
*
  * Renaming / freshness
  * needed (capture avoidance)
  * not needed
  * not needed
*
  * Cost of a β-step
  * copy of body
  * $`O(1)`, extend $`\rho`
  * $`O(1)`
*
  * Finding next redex
  * re-derive congruence tower
  * top of $`\kappa`
  * top of $`\kappa`
*
  * Agrees with C.1?
  * by definition
  * yes (Theorem 16.17)
  * no (Theorem 16.20)
:::

*Table 16.D (Evaluation context versus continuation).*

:::table +header
*
  * Aspect
  * $`E` (Definition 16.5)
  * $`\kappa` (Definition 16.9)
*
  * Orientation
  * outside-in (root to hole)
  * inside-out (hole to root)
*
  * Contents
  * terms
  * terms plus environments, closures
*
  * Role
  * specification (proofs)
  * implementation (machine)
*
  * Link
  * $`\|\kappa\|=E` (Definition 16.14)
  * inverse view of the same frames
:::

# Scope, limits, and bridge
%%%
tag := "ch16-s8"
%%%

* *Scope.* We treat only closed programs of untyped C.1 under CBV. Adding the constants of [C.2](lambda-card/index.html#lambda-c2) adds frames such as $`\mathsf{if}(t_2,t_3,\rho,\kappa)` and is routine (Exercise 16.6).
* *Space.* Closures can keep whole environments alive, and real implementations trim them to the free variables (_flat closures_). The machine is tail-recursive: `M-Call` does not push a frame.
* *Call by name* needs closures for _operands_ as well (_thunks_). The result is the Krivine machine, which is beyond this chapter.
* *Bridge.* [Chapters 17–20](chapter-17/index.html) prove safety for the substitution semantics. For pure untyped C.1, step 5 of Theorem 16.17 already guarantees that closed CEK runs never get stuck; once constants and conditionals are added (Exercise 16.6), Theorem 16.17 together with type safety guarantees that well-typed programs never reach a stuck CEK state (Exercise 16.7). In [Chapter 27](chapter-27/index.html) (exceptions and CPS), $`\kappa` becomes first-class: capturing $`\kappa` gives `call/cc`, and discarding frames up to a handler gives exceptions.

# Exercises
%%%
tag := "ch16-s9"
number := false
%%%

*16.1 (★).* Trace $`(\lambda x.x\,x)(\lambda y.y)` on the CEK machine. Count the `M-Call` steps and compare with $`\to`. _Hint:_ expect two calls.

*16.2 (★).* Give $`\|S\|` for every state in rows 3, 7, and 10 of Example 16.13, and check step 2 of the proof of Theorem 16.17.

*16.3 (★★).* Prove Lemma 16.8 in full. _Hint:_ structural induction; closedness rules out variables at the head.

*16.4 (★★).* Prove a lifting lemma: $`t\to^n t'` implies $`E[t]\to^n E[t']`. Compare with path lifting in [Chapter 5](chapter-05/index.html#ch05-s2).

*16.5 (★★).* Find the smallest closed term (by size, Definition 14.4) on which static CEK and the dynamic-scope machine of Definition 16.19 (started in the empty environment) disagree, under each observation criterion: (a) dynamic scope returns an open bare abstraction while static scope returns a closed value, (b) dynamic scope gets stuck on an unbound variable lookup, and (c) both machines halt at alpha-distinct closed values. _Hint:_ (a) and (b) need a closure whose captured variable leaves scope; (c) requires a free variable to be shadowed between definition and call.

*16.6 (★★).* Extend CEK with $`\mathsf{true},\mathsf{false},\mathsf{if}` (extending values with $`\mathsf{true},\mathsf{false}` and evaluation contexts with $`\mathsf{if}\ E\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`), and restate Theorem 16.17. _Hint:_ add one frame, its well-formedness clause, one unloading equation, and extend term size by $`|\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3|=1+|t_1|+|t_2|+|t_3|`.

*16.7 (★★★).* Note first why pure untyped C.1 needs no types for CEK progress (steps 1 and 5 of Theorem 16.17, [`progress`](lean/CEK.html#progress)). Now consider the Boolean-and-function sublanguage of [Chapter 19](chapter-19/index.html) (carrying lambda type annotations $`\lambda x{:}T.t` through closures and unloading, or equivalently erasing annotations when stepping on the machine of Exercise 16.6), where untyped runs can get stuck (for example, $`\mathsf{if}\ (\lambda x{:}\mathsf{Bool}.x)\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` or $`\mathsf{true}\ \mathsf{false}`). Using the extended Theorem 16.17 and type safety ([Chapter 19, Theorem 19.8](chapter-19/index.html#ch19-s3)), show that for every well-typed closed term $`t` every reachable extended CEK state is final or has a transition. _Hint:_ every reachable state $`S` unloads to a reduct $`\|S\|` of $`t`, which is well typed by preservation (Theorem 19.8(b)); combine canonical forms with step 5.

::::proofExercise
*16.8 (★★★ · Measure for administrative steps).* Complete step 4 of the proof of Theorem 16.17: verify that the measure $`m(\langle t,\rho,\kappa\rangle)=2|t|+|\kappa|`, $`m(\langle\!\langle w,\kappa\rangle\!\rangle)=|\kappa|` with $`|\mathsf{halt}|=0`, $`|\mathsf{arg}(t,\rho,\kappa)|=2|t|+1+|\kappa|`, and $`|\mathsf{fn}(w,\kappa)|=|\kappa|` strictly decreases on all four administrative rules (`M-Var`, `M-Abs`, `M-App`, `M-Arg`), and explain why assigning weight $`1` to $`\mathsf{fn}` frames would break `M-Arg`.

:::disclosure
Hint and check

Compute $`m(S)-m(S')` on each rule using $`|t_1\,t_2|=1+|t_1|+|t_2|` and $`|x|=1`:
`M-Var` drops $`2|x|=2`;
`M-Abs` drops $`2|\lambda x.t|=2+2|t|\ge 4`;
`M-App` replaces $`2(1+|t_1|+|t_2|)+|\kappa|` by $`2|t_1|+(2|t_2|+1+|\kappa|)`, dropping $`1`;
`M-Arg` replaces $`2|t_2|+1+|\kappa|` by $`2|t_2|+|\kappa|` because $`|\mathsf{fn}(w,\kappa)|=|\kappa|`, dropping $`1`.
If $`\mathsf{fn}` had weight $`1`, then `M-Arg` would preserve $`m` instead of decreasing it (unless $`\mathsf{arg}` carried $`+2`). Compare your calculation with [`admin_measure_decreases`](lean/CEK.html#admin_measure_decreases).
:::
::::

# Reading for the Seminar
%%%
tag := "ch16-s10"
number := false
%%%

*Definitions · 10 minutes.* Trace $`(\mathsf{K}\,\mathsf{id})\,\mathsf{d}` in Example 16.13 on the board without consulting Table 16.B, pointing out where each closure captures its environment and where `M-Call` restores it.

*Joint proof · 30 minutes.* Prove Lemma 16.7 and Theorem 16.17 steps 1–5 together, checking why the induction in step 7 must quantify over _all_ states unloading to the current term.

*Proof review · 20 minutes.* Run $`t_1` of Example 16.1 under both static and dynamic scoping (Theorem 16.20), and explain why closures fix the mismatch without needing any alpha-renaming at runtime.

# Solutions and Further Reading
%%%
tag := "ch16-s11"
number := false
%%%

*16.1.* Letting $`\omega_{\mathrm{id}}=\lambda x.x\,x` and $`\mathsf{id}=\lambda y.y`, the machine evaluates $`\omega_{\mathrm{id}}` to a closure, evaluates $`\mathsf{id}` to a closure $`c_{\mathrm{id}}`, executes the first `M-Call` into $`x\,x` with $`[x\mapsto c_{\mathrm{id}}]`, looks up $`x` twice, executes the second `M-Call` into $`y` with $`[y\mapsto c_{\mathrm{id}}]`, and returns $`c_{\mathrm{id}}`. Two `M-Call` steps match the two E-AppAbs steps $`(\lambda x.x\,x)\,\mathsf{id}\to\mathsf{id}\,\mathsf{id}\to\mathsf{id}`.

*16.2.* Row 3: $`\|\langle\!\langle c_K,\mathsf{arg}(\mathsf{id},\varnothing,\kappa_1)\rangle\!\rangle\|=(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`. Row 7: $`\|\langle\!\langle c_1,\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})\rangle\!\rangle\|=(\lambda y.\mathsf{id})\,\mathsf{d}`. Row 10: $`\|\langle x,\rho_1[y\mapsto c_d],\mathsf{halt}\rangle\|=\mathsf{id}`. Each adjacent administrative step keeps the unloaded term unchanged; only `M-Call` (steps 5 and 9) changes it.

*16.3.* By structural induction on $`t`. Since $`t` is closed, $`t\neq x`. If $`t=\lambda x.t_1`, then $`t` is a value; it has no decomposition $`E[r]` because $`E=\square` requires an application and both $`E\,s` and $`v\,E` are applications. If $`t=t_1\,t_2`, then $`t` is not a value and both $`t_1,t_2` are closed. By the induction hypothesis on $`t_1` and $`t_2`, exactly one of three mutually exclusive cases holds: (1) $`t_1` is not a value, so $`t_1=E_1[r]` uniquely, giving $`t=(E_1\,t_2)[r]`; no other context fits because $`E=\square` and $`v\,E_2` require $`t_1` to be a value. (2) $`t_1` is a value and $`t_2` is not, so $`t_2=E_2[r]` uniquely, giving $`t=(t_1\,E_2)[r]`; $`E=\square` requires $`t_2` to be a value and $`E_1\,t_2` would decompose the value $`t_1`. (3) Both $`t_1` and $`t_2` are values; since $`t_1` is a closed value, $`t_1=\lambda x.t_{12}`, so $`t=\square[(\lambda x.t_{12})\,t_2]` uniquely, as neither $`t_1` nor $`t_2` has a decomposition.

*16.4.* Induct on $`n`. For $`n=0`, $`E[t]=E[t]`. For $`n=j+1`, split off $`t\to t_1` and lift that single step with Lemma 16.7 to $`E[t]\to E[t_1]`; the induction hypothesis lifts $`t_1\to^j t'` to $`E[t_1]\to^j E[t']`.

*16.5.* Counting each variable, abstraction, and application as size $`1` (Definition 14.4), exhaustive comparison of closed terms from the empty environment yields the following minimal examples: (a) *Open dynamic result (size $`6`):* $`(\lambda x.\lambda y.x)\,(\lambda z.z)` takes $`6` steps in both machines, yielding $`\lambda y.\lambda z.z` statically versus the open bare abstraction $`\lambda y.x` (with free $`x`) dynamically; no closed term of size $`\le 5` reduces a beta-redex that leaves a free variable behind. (b) *Dynamic lookup stuck (size $`9`):* $`((\lambda x.\lambda y.x)\,(\lambda z.z))\,(\lambda z.z)` returns $`\lambda z.z` statically, whereas dynamically it applies $`\lambda y.x` in the empty caller environment and gets stuck looking up $`x`; smaller closed terms either return a value or lack the outer application needed to force the lookup. (c) *Distinct closed values via shadowing (size $`11`):* $`(\lambda x.\,(x\,(\lambda y.y))\,x)\,(\lambda x.\lambda y.x)`. Statically (and under CBV), $`x` is bound to $`\mathsf{K}=\lambda x.\lambda y.x`, $`x\,(\lambda y.y)` yields the closure $`\langle\lambda y.x,\{x\mapsto\lambda y.y\}\rangle`, and applying it to $`x` returns $`\lambda y.y`; dynamically, the inner call returns the bare abstraction $`\lambda y.x`, and calling it in the caller’s environment $`\{x\mapsto\mathsf{K}\}` looks up the caller’s $`x` and returns $`\mathsf{K}\neq\lambda y.y`. No closed term of size $`\le 10` halts at alpha-distinct closed values in both machines.

*16.6.* Extend values to $`v ::= \lambda x.t\mid\mathsf{true}\mid\mathsf{false}`, evaluation contexts to $`E ::= \square\mid E\,t\mid v\,E\mid\mathsf{if}\ E\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, machine values to $`w ::= \langle\lambda x.t,\rho\rangle\mid\mathsf{true}\mid\mathsf{false}`, and continuations with $`\mathsf{if}(t_2,t_3,\rho,\kappa)`. Extend well-formedness by declaring $`\mathsf{true},\mathsf{false}` well formed and $`\mathsf{if}(t_2,t_3,\rho,\kappa)` well formed whenever $`\mathrm{FV}(t_2)\cup\mathrm{FV}(t_3)\subseteq\mathrm{dom}(\rho)` with $`\rho,\kappa` well formed. Add five transitions: `M-True` ($`\langle\mathsf{true},\rho,\kappa\rangle\Rightarrow\langle\!\langle\mathsf{true},\kappa\rangle\!\rangle`), `M-False` (symmetrically), `M-If` ($`\langle\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3,\rho,\kappa\rangle\Rightarrow\langle t_1,\rho,\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle`), `M-IfTrue` ($`\langle\!\langle\mathsf{true},\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle\!\rangle\Rightarrow\langle t_2,\rho,\kappa\rangle`), and `M-IfFalse` ($`\langle\!\langle\mathsf{false},\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle\!\rangle\Rightarrow\langle t_3,\rho,\kappa\rangle`). Extend unloading by $`\|\mathsf{true}\|=\mathsf{true}`, $`\|\mathsf{false}\|=\mathsf{false}`, and $`\|\mathsf{if}(t_2,t_3,\rho,\kappa)\|=\|\kappa\|[\mathsf{if}\ \square\ \mathsf{then}\ \rho^*(t_2)\ \mathsf{else}\ \rho^*(t_3)]`. Theorem 16.17 then keeps the exact same statement for closed terms $`t` and values $`v` (abstractions or Booleans): extending term size with $`|\mathsf{true}|=|\mathsf{false}|=1` and $`|\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3|=1+|t_1|+|t_2|+|t_3|` and setting $`|\mathsf{if}(t_2,t_3,\rho,\kappa)|=|\kappa|`, the administrative steps `M-True`, `M-False`, and `M-If` strictly decrease $`m` (by $`2` on `M-True`/`M-False` and by $`2(1+|t_2|+|t_3|)\ge 6` on `M-If`), while `M-IfTrue` and `M-IfFalse` simulate E-IfTrue and E-IfFalse. In step 7 ($`\Rightarrow`), because untyped states can now get stuck on a type mismatch, the hypothesis $`\|S\|\to^n v` rules out stuck states at the end of an administrative run.

*16.7.* In pure untyped C.1, steps 1 and 5 of Theorem 16.17 (formalized as [`wf_initial`](lean/CEK.html#wf_initial), [`wf_preservation`](lean/CEK.html#wf_preservation), and [`progress`](lean/CEK.html#progress)) already show without types that every state reachable from a closed term is well formed and therefore final or able to step. In the Boolean-extended machine of Exercise 16.6, however, a well-formed state can get stuck at $`\langle\!\langle w_2,\mathsf{fn}(w_1,\kappa)\rangle\!\rangle` when $`w_1` is a Boolean, or at $`\langle\!\langle w,\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle\!\rangle` when $`w` is a closure. Restrict to the Boolean-and-function sublanguage of [Chapter 19](chapter-19/index.html) and carry the parameter annotation $`\lambda x{:}T_1.t` unchanged in closures and unloading (since transitions never inspect annotations, the extended Theorem 16.17 holds verbatim; equivalently, every run of the annotated machine erases step-for-step to Exercise 16.6). Now assume $`\vdash t:T` and let $`S` be reachable from $`\langle t,\varnothing,\mathsf{halt}\rangle`. By the extended simulation steps 1–3 of Theorem 16.17, $`S` is well formed and $`t=\|\langle t,\varnothing,\mathsf{halt}\rangle\|\to^*\|S\|`. Iterated preservation ([Chapter 19, Theorem 19.8(b)](chapter-19/index.html#ch19-s3)) gives $`\vdash\|S\|:T`. If $`S` is an eval state or has $`\mathsf{arg}` on top, it steps by well-formedness; if $`S=\langle\!\langle w,\mathsf{halt}\rangle\!\rangle`, it is final. In the two remaining cases, $`\|S\|=\|\kappa\|[\|w_1\|\,\|w_2\|]` or $`\|S\|=\|\kappa\|[\mathsf{if}\ \|w\|\ \mathsf{then}\ \rho^*(t_2)\ \mathsf{else}\ \rho^*(t_3)]`; inverting $`\vdash\|S\|:T` along the evaluation context $`\|\kappa\|` shows that $`\|w_1\|` has an arrow type (so canonical forms, [Lemma 19.7(a)](chapter-19/index.html#ch19-s2), forces $`w_1` to be a closure and `M-Call` fires) and $`\|w\|` has type Bool (so canonical forms, Lemma 19.7(c), forces $`w\in\{\mathsf{true},\mathsf{false}\}` and `M-IfTrue` or `M-IfFalse` fires). Thus $`S` is never stuck.

*16.8.* See the proof exercise disclosure and [`admin_measure_decreases`](lean/CEK.html#admin_measure_decreases).

*Further reading · Flat closures and the Krivine machine.* Real compilers avoid retaining dead bindings in closures by allocating a vector containing only the values of $`\mathrm{FV}(\lambda x.t)` (*flat closures*). For call by name, delaying argument evaluation pairs each unevaluated operand with its environment in a *thunk*, yielding the Krivine abstract machine.

# Sources and Formalization
%%%
tag := "ch16-notes"
number := false
%%%

* Matthias Felleisen and Daniel P. Friedman, _Control Operators, the SECD-Machine, and the λ-Calculus_, in _Formal Description of Programming Concepts III_ (1986), introduces the CEK machine.
* Matthias Felleisen and Robert Hieb, _The Revised Report on the Syntactic Theories of Sequential Control and State_, Theoretical Computer Science 103(2) (1992), develops evaluation-context calculi.
* Matthias Felleisen, Robert Bruce Findler, and Matthew Flatt, _Semantics Engineering with PLT Redex_ (MIT Press, 2009), gives a textbook treatment close to the presentation here.
* Peter J. Landin, _The Mechanical Evaluation of Expressions_, The Computer Journal 6(4) (1964), introduces the SECD machine, the historical ancestor of CEK.
* Daniel P. Friedman and Mitchell Wand, _Essentials of Programming Languages_ (3rd ed., MIT Press, 2008), and Shriram Krishnamurthi, _Programming Languages: Application and Interpretation_ (PLAI), present environment- and closure-based interpreters.

*Result status in this chapter.*

* *Lemma 16.7 (Contexts express the congruence rules).* Paper proof only ([§16.4](chapter-16/index.html#ch16-s4)).
* *Lemma 16.8 (Unique decomposition).* Paper proof only ([§16.4](chapter-16/index.html#ch16-s4)).
* *Lemma 16.12 (CEK determinacy).* Checked in Lean: [`step_det`](lean/CEK.html#step_det), [`final_no_step`](lean/CEK.html#final_no_step), [`star_det_final`](lean/CEK.html#star_det_final) ([§16.5](chapter-16/index.html#ch16-s5)).
* *Example 16.13 (Trace of $`(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`).* Checked in Lean: [`example_t0_trace`](lean/CEK.html#example_t0_trace) ([§16.5](chapter-16/index.html#ch16-s5)).
* *Lemma 16.15 (Closedness).* Paper proof only ([§16.6](chapter-16/index.html#ch16-s6)).
* *Lemma 16.16 (Environment extension).* Paper proof only ([§16.6](chapter-16/index.html#ch16-s6)).
* *Theorem 16.17 (Correctness of CEK).* Selected cases checked in Lean: steps 1, 4, and 5 via [`wf_preservation`](lean/CEK.html#wf_preservation), [`admin_measure_decreases`](lean/CEK.html#admin_measure_decreases), [`progress`](lean/CEK.html#progress), and [`wf_initial`](lean/CEK.html#wf_initial); unloading and simulation steps (2–3 and 6–8) are paper proof only ([§16.6](chapter-16/index.html#ch16-s6)).
* *Corollary 16.18 (Divergence agrees).* Paper proof only ([§16.6](chapter-16/index.html#ch16-s6)).
* *Theorem 16.20 (Failure of dynamic scoping).* Paper proof only ([§16.7](chapter-16/index.html#ch16-s7)).
