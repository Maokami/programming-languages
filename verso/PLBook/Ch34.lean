import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "PCF: Syntax, Types, Evaluation, and Denotational Soundness" =>
%%%
tag := "ch34"
file := "chapter-34"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF). This chapter builds on the function domains, least fixed points and Scott induction of [Chapter 33](chapter-33/index.html), and on the typed recursion `fix` of [Chapter 21](chapter-21/index.html).

*Goal.* Define the call-by-name recursive language PCF: its syntax, types, big-step evaluation and denotational meaning. Then prove that evaluation is sound: a term that evaluates to a value has the same meaning as that value.

*Next.* [Chapters 35–36](chapter-35/index.html#ch35-s1) prove the converse at ground type, computational adequacy. This chapter shows why soundness alone cannot give it.
:::

*Lean 4* · Paper proof only (4 numbered results: Lemma 34.9, Lemma 34.10, Theorem 34.11, Corollary 34.12; see [Sources and Formalization](chapter-34/index.html#ch34-notes)).

A recursive function can be run, and it can be given a meaning. Take the function $`K` of §34.1, which counts its argument down to zero and returns zero. Evaluating $`K\ \overline{1}` unfolds the recursive definition twice. To compute the meaning of $`K` at 1, we instead start from the function that knows no results and apply the recursive definition repeatedly. The approximation at stage 2 is the first that answers at input 1. A compiler engineer meets both computations daily: the interpreter runs the code, and an optimizer reasons about what the code _means_. If the two ever disagreed, a meaning-preserving rewrite could change the program’s output. This chapter defines both computations for PCF and proves that they never disagree on a terminating evaluation.

# PCF
%%%
tag := "ch34-s1"
%%%

PCF is the typed language of Booleans, natural numbers and functions from the [Lambda language card](lambda-card/index.html), with three changes. Evaluation is big-step and evaluates an application _by name_. The term $`\mathsf{pred}\ 0` has no evaluation. And there is a new way to express a recursive call: given a function body written in terms of a proposed recursive function, the *recursion operator* $`\mathsf{fix}` supplies the recursive function itself when the definition is unfolded.

Before the general definitions, here is the program we will follow through the whole chapter, written informally:

```
countdown x = if x == 0 then 0 else countdown (x - 1)
```

PCF has no named definitions, so it expresses `countdown` as the fixed point of a function $`G` that takes a candidate for `countdown` as an argument $`f`.

*Definition 34.1 (Types, terms and values).*

$$`T ::= \mathsf{Bool}\mid\mathsf{Nat}\mid T\to T`

$$`t ::= x\mid\lambda x{:}T.t\mid t\ t\mid\mathsf{true}\mid\mathsf{false}\mid\mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid 0\mid\mathsf{succ}\ t\mid\mathsf{pred}\ t\mid\mathsf{iszero}\ t\mid\mathsf{fix}\ t`

$$`v ::= \mathsf{true}\mid\mathsf{false}\mid nv\mid\lambda x{:}T.t\qquad\qquad nv ::= 0\mid\mathsf{succ}\ nv`

All forms except $`\mathsf{fix}\ t` are those of [C.2–C.3](lambda-card/index.html#lambda-c2) of the language card, with the same free variables, alpha-equivalence and capture-avoiding substitution ([Chapter 14](chapter-14/index.html)). The form $`\mathsf{fix}\ t` binds no variable, so $`[x\mapsto s](\mathsf{fix}\ t)=\mathsf{fix}\ ([x\mapsto s]t)`. For a natural number $`n`, the *numeral* $`\overline{n}` is the numeric value with $`n` successors: $`\overline{0}=0` and $`\overline{n+1}=\mathsf{succ}\ \overline{n}`. Every numeric value is a numeral.

*Definition 34.2 (Typing).* The judgment $`\Gamma\vdash t:T` is defined by the rules of [C.2](lambda-card/index.html#lambda-c2), the rules T-Var, T-Abs and T-App of [C.3](lambda-card/index.html#lambda-c3), and

$$`\frac{\Gamma\vdash t_1:T_1\to T_1}{\Gamma\vdash\mathsf{fix}\ t_1:T_1}\;\textsf{T-Fix}`

Each form of term is the conclusion of exactly one typing rule. So a term has at most one typing derivation in a given context, and at most one type.

*Example 34.3 (The countdown).* Let

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\ (\mathsf{pred}\ x),\qquad K=\mathsf{fix}\ G.`

Under $`f{:}\mathsf{Nat}\to\mathsf{Nat},x{:}\mathsf{Nat}` the conditional has type Nat. T-Abs twice gives $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`, and T-Fix with $`T_1=\mathsf{Nat}\to\mathsf{Nat}` gives $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`. The term $`G` describes a function in terms of a given function $`f`. The term $`K` is the function that $`G` describes in terms of itself. We call $`K` the _countdown_.

*Definition 34.4 (Evaluation).* The judgment $`t\Downarrow v`, read “$`t` evaluates to $`v`”, is defined by the following rules.

$$`\frac{}{v\Downarrow v}\;\textsf{B-Value}\qquad\frac{t_1\Downarrow nv_1}{\mathsf{succ}\ t_1\Downarrow\mathsf{succ}\ nv_1}\;\textsf{B-Succ}\qquad\frac{t_1\Downarrow\mathsf{succ}\ nv_1}{\mathsf{pred}\ t_1\Downarrow nv_1}\;\textsf{B-PredSucc}`

$$`\frac{t_1\Downarrow 0}{\mathsf{iszero}\ t_1\Downarrow\mathsf{true}}\;\textsf{B-IszeroZero}\qquad\frac{t_1\Downarrow\mathsf{succ}\ nv_1}{\mathsf{iszero}\ t_1\Downarrow\mathsf{false}}\;\textsf{B-IszeroSucc}`

$$`\frac{t_1\Downarrow\mathsf{true}\quad t_2\Downarrow v}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\Downarrow v}\;\textsf{B-IfTrue}\qquad\frac{t_1\Downarrow\mathsf{false}\quad t_3\Downarrow v}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\Downarrow v}\;\textsf{B-IfFalse}`

$$`\frac{t_1\Downarrow\lambda x{:}T_{11}.t_{12}\quad[x\mapsto t_2]t_{12}\Downarrow v}{t_1\ t_2\Downarrow v}\;\textsf{B-App}\qquad\frac{t_1\ (\mathsf{fix}\ t_1)\Downarrow v}{\mathsf{fix}\ t_1\Downarrow v}\;\textsf{B-Fix}`

Following the source, a judgment $`t\Downarrow v` is formed only when $`\vdash t:T` and $`\vdash v:T` for one type $`T`. A rule instance may be used only if each of its judgments has this form. So every term in a derivation is closed and typable, and by canonical forms (Definition 34.1 and Definition 34.2) every closed value of type Nat is a numeral $`\overline{n}` and every closed value of type Bool is $`\mathsf{true}` or $`\mathsf{false}`.

B-App substitutes the operand $`t_2` without evaluating it: this is call by name. B-Fix unfolds the recursion once: to evaluate $`\mathsf{fix}\ t_1`, evaluate $`t_1` applied to $`\mathsf{fix}\ t_1`. No rule evaluates the body of an abstraction. Unlike E-PredZero in [C.2](lambda-card/index.html#lambda-c2), there is no rule for $`\mathsf{pred}\ 0`; following the source, $`\mathsf{pred}\ 0` has no evaluation.

## Call-by-name PCF versus call-by-value STLC with fix
%%%
tag := "ch34-s1-table"
%%%

PCF is not the first recursive typed language in this book. [Chapter 21](chapter-21/index.html) added $`\mathsf{fix}` to the call-by-value simply typed lambda calculus, using small-step rules, and [Chapter 15](chapter-15/index.html) contrasted the two evaluation strategies in the untyped setting. Table 34.1 collects the differences that matter in this chapter.

*Table 34.1 (Call-by-value STLC + `fix` versus call-by-name PCF).*

:::table +header
*
  * Axis
  * CBV STLC + `fix` (Chapters 15, 21)
  * CBN PCF (this chapter)
*
  * Style of operational rules
  * Small-step $`t\to t'`, with congruence rules
  * Big-step $`t\Downarrow v`
*
  * When an argument is evaluated
  * Before the call: the operand must become a value
  * Never before the call; only when the body inspects it
*
  * Unfolding of `fix`
  * $`\mathsf{fix}\ (\lambda f.t)\to[f\mapsto\mathsf{fix}\ (\lambda f.t)]t` (E-FixBeta)
  * B-Fix: $`\mathsf{fix}\ t_1` evaluates as $`t_1\ (\mathsf{fix}\ t_1)`
*
  * $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega`
  * Diverges (operand $`\Omega` is evaluated first)
  * Evaluates to $`0` (Example 34.5)
*
  * $`\mathsf{pred}\ 0`
  * Steps to $`0` (E-PredZero)
  * No evaluation (stuck in the source’s convention)
*
  * Representative theorem
  * Progress and preservation (syntactic type safety)
  * Soundness of evaluation w.r.t. meaning (Theorem 34.11)
*
  * Natural denotational partner
  * Strict functions; lifted function spaces
  * All continuous functions $`\llbracket T_1\rrbracket\to\llbracket T_2\rrbracket`
:::

The last row is the one to remember. Under call by name, the meaning of a function may return a number even at the argument $`\bot`, because the argument may never be inspected. Exercise 34.4 shows what breaks when the call-by-value rule is paired with the call-by-name meanings of this chapter.

*Example 34.5 (A diverging term ignored).* Let $`\Omega=\mathsf{fix}\ (\lambda x{:}\mathsf{Nat}.x)`, so that $`\vdash\Omega:\mathsf{Nat}`. From here on $`\Omega` names this typed term, not the untyped term $`(\lambda x.x\,x)\,(\lambda x.x\,x)` of [C.1](lambda-card/index.html#lambda-c1), which has no type.

1. $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega\Downarrow 0` by B-App. Its first premise $`\lambda y{:}\mathsf{Nat}.0\Downarrow\lambda y{:}\mathsf{Nat}.0` holds by B-Value; its second is $`[y\mapsto\Omega]0=0\Downarrow 0`, also by B-Value. The operand $`\Omega` is never evaluated.
2. $`\Omega` itself has no evaluation. Suppose $`D` is a derivation of $`\Omega\Downarrow v` of least height (the height argument of [Chapter 2, §2.4](chapter-02/index.html#ch02-s4)). Since $`\Omega` is not a value, $`D` ends with B-Fix. Its premise $`(\lambda x{:}\mathsf{Nat}.x)\ \Omega\Downarrow v` ends with B-App, whose second premise is $`[x\mapsto\Omega]x=\Omega\Downarrow v`. That premise has a derivation of smaller height than $`D`, contradicting the choice of $`D`.

# Evaluating a recursive function
%%%
tag := "ch34-s2"
%%%

Substituting $`K` for $`f` in the body of $`G` gives the abstraction $`H`:

$$`H=\lambda x{:}\mathsf{Nat}.\,H_x,\qquad H_u=\mathsf{if}\ \mathsf{iszero}\ u\ \mathsf{then}\ 0\ \mathsf{else}\ K\ (\mathsf{pred}\ u).`

For a closed term $`u`, $`[x\mapsto u]H_x=H_u`.

Compare two accounts of $`K\ \overline{1}` before following the full derivation.

* Big-step evaluation: the first guard inspects 1 and takes the recursive branch. The recursive call passes the predecessor expression. Its guard inspects the resulting 0 and returns 0.
* Denotational approximations: $`g_0(1)=\bot,\quad g_1(1)=\bot,\quad g_2(1)=0`. The first unfolding supplies an answer at 0. The second uses that answer to supply one at 1. See [the meaning of the countdown](chapter-34/index.html#ch34-s3-countdown).

*Example 34.6 (Evaluating $`K\ \overline{1}`).* The following thirteen judgments form a derivation of $`K\ \overline{1}\Downarrow 0`. Each line names its rule and the lines of its premises.

:::disclosure
Full derivation of Example 34.6 (thirteen judgments)

1. $`G\Downarrow G` by B-Value.
2. $`H\Downarrow H` by B-Value.
3. $`G\ K\Downarrow H` by B-App from 1 and 2. The body of $`G` with $`K` for $`f` is $`H`.
4. $`K\Downarrow H` by B-Fix from 3, because $`K=\mathsf{fix}\ G` and $`G\ (\mathsf{fix}\ G)=G\ K`.
5. $`\overline{1}\Downarrow\mathsf{succ}\ 0` by B-Value, because $`\overline{1}=\mathsf{succ}\ 0`.
6. $`\mathsf{iszero}\ \overline{1}\Downarrow\mathsf{false}` by B-IszeroSucc from 5.
7. $`\mathsf{pred}\ \overline{1}\Downarrow 0` by B-PredSucc from 5.
8. $`\mathsf{iszero}\ (\mathsf{pred}\ \overline{1})\Downarrow\mathsf{true}` by B-IszeroZero from 7.
9. $`0\Downarrow 0` by B-Value.
10. $`H_{\mathsf{pred}\ \overline{1}}\Downarrow 0` by B-IfTrue from 8 and 9.
11. $`K\ (\mathsf{pred}\ \overline{1})\Downarrow 0` by B-App from 4 and 10.
12. $`H_{\overline{1}}\Downarrow 0` by B-IfFalse from 6 and 11.
13. $`K\ \overline{1}\Downarrow 0` by B-App from 4 and 12.

Line 4 is a premise twice, at lines 11 and 13. Drawn as a tree, the derivation contains two copies of lines 1–4, so B-Fix is used twice: once for the outer call and once for the recursive call. Neither copy assumes that a call of $`K` terminates, since lines 1–4 stop at the abstraction $`H`. Call by name passes $`\mathsf{pred}\ \overline{1}`, not $`0`, to the recursive call (line 11), and its value is computed only when the guard inspects it (line 7). The branch $`K\ (\mathsf{pred}\ (\mathsf{pred}\ \overline{1}))` is never evaluated, because B-IfTrue has no premise for it. For every $`n`, $`K\ \overline{n}\Downarrow 0` with $`n+1` uses of B-Fix (Exercise 34.2).
:::

# The meaning of a term
%%%
tag := "ch34-s3"
%%%

*Definition 34.7 (Domains and environments).* $`\mathbb{N}_\bot` is the flat domain of natural numbers ([Chapter 33, §33.2](chapter-33/index.html#ch33-s1)): the set $`\mathbb{N}` with a new least element $`\bot`, in which distinct numbers are incomparable. $`\mathbb{B}_\bot` is the flat domain on $`\mathbb{B}=\{\mathrm{tt},\mathrm{ff}\}`. Each type $`T` gives a domain $`\llbracket T\rrbracket`:

$$`\llbracket\mathsf{Nat}\rrbracket=\mathbb{N}_\bot,\qquad\llbracket\mathsf{Bool}\rrbracket=\mathbb{B}_\bot,\qquad\llbracket T_1\to T_2\rrbracket=\text{the continuous functions from }\llbracket T_1\rrbracket\text{ to }\llbracket T_2\rrbracket\text{, ordered pointwise.}`

As in the typed meanings of [Chapter 31](chapter-31/index.html#ch31-s2), an environment for a context $`\Gamma` is a function $`\rho` on $`\mathrm{dom}(\Gamma)` with $`\rho(x)\in\llbracket T\rrbracket` for each binding $`x{:}T` of $`\Gamma`. The empty context has one environment, the empty function $`\rho_\varnothing`. The environment $`\rho[x\mapsto d]` maps $`x` to $`d` and agrees with $`\rho` at every other variable. It updates an environment, whereas $`[x\mapsto s]t` substitutes in a term. The truth values $`\mathrm{tt},\mathrm{ff}` are distinct from the terms $`\mathsf{true},\mathsf{false}`, and the number $`n` is distinct from the numeral $`\overline{n}`.

*Definition 34.8 (Meaning).* For $`\Gamma\vdash t:T` and an environment $`\rho` for $`\Gamma`, the meaning $`\llbracket t\rrbracket\rho\in\llbracket T\rrbracket` is defined by structural recursion on $`t`. Here $`n` ranges over $`\mathbb{N}`.

$$`\begin{aligned}
&\llbracket x\rrbracket\rho=\rho(x)\qquad\llbracket 0\rrbracket\rho=0\qquad\llbracket\mathsf{true}\rrbracket\rho=\mathrm{tt}\qquad\llbracket\mathsf{false}\rrbracket\rho=\mathrm{ff}\\
&\llbracket\lambda x{:}T_1.t_2\rrbracket\rho=\text{the function }d\mapsto\llbracket t_2\rrbracket(\rho[x\mapsto d])\text{ on }\llbracket T_1\rrbracket\\
&\llbracket t_1\ t_2\rrbracket\rho=(\llbracket t_1\rrbracket\rho)(\llbracket t_2\rrbracket\rho)\\
&\llbracket\mathsf{fix}\ t_1\rrbracket\rho=\mathrm{lfp}(\llbracket t_1\rrbracket\rho)
\end{aligned}`

$$`\llbracket\mathsf{succ}\ t_1\rrbracket\rho=\begin{cases}n+1&\text{if }\llbracket t_1\rrbracket\rho=n\\\bot&\text{if }\llbracket t_1\rrbracket\rho=\bot\end{cases}\qquad\llbracket\mathsf{pred}\ t_1\rrbracket\rho=\begin{cases}n&\text{if }\llbracket t_1\rrbracket\rho=n+1\\\bot&\text{if }\llbracket t_1\rrbracket\rho\in\{0,\bot\}\end{cases}`

$$`\llbracket\mathsf{iszero}\ t_1\rrbracket\rho=\begin{cases}\mathrm{tt}&\text{if }\llbracket t_1\rrbracket\rho=0\\\mathrm{ff}&\text{if }\llbracket t_1\rrbracket\rho=n+1\\\bot&\text{if }\llbracket t_1\rrbracket\rho=\bot\end{cases}\qquad\llbracket\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\rrbracket\rho=\begin{cases}\llbracket t_2\rrbracket\rho&\text{if }\llbracket t_1\rrbracket\rho=\mathrm{tt}\\\llbracket t_3\rrbracket\rho&\text{if }\llbracket t_1\rrbracket\rho=\mathrm{ff}\\\bot&\text{if }\llbracket t_1\rrbracket\rho=\bot\end{cases}`

For a closed term $`t`, write $`\llbracket t\rrbracket` for $`\llbracket t\rrbracket\rho_\varnothing`. The abstraction clause must give a continuous function, and the fix clause needs $`\llbracket t_1\rrbracket\rho` to be continuous so that Kleene’s construction of $`\mathrm{lfp}` (Chapter 33, Theorem 33.5) applies. The source proves, by induction on $`t`, that $`\llbracket t\rrbracket\rho` is continuous in each value $`\rho(x)`. We use this fact without proof and say so explicitly: it is the one well-definedness obligation this chapter does not discharge. Three further facts follow from the clauses by structural induction. First, $`\llbracket\overline{n}\rrbracket=n` for every $`n`. Second, $`\llbracket t\rrbracket\rho` depends only on the values of $`\rho` at the free variables of $`t`, so $`\llbracket t\rrbracket\rho=\llbracket t\rrbracket` when $`t` is closed. Third, Definition 34.8 is _compositional_: each clause depends on immediate subterms only through their meanings, so replacing any subterm by another of equal meaning preserves the meaning of the enclosing context (used in Chapter 37, Theorem 37.9).

## The meaning of the countdown
%%%
tag := "ch34-s3-countdown"
%%%

Let $`F=\llbracket G\rrbracket`. For $`g\in\llbracket\mathsf{Nat}\to\mathsf{Nat}\rrbracket` and $`d\in\mathbb{N}_\bot`, the abstraction clause twice gives $`F(g)(d)=\llbracket\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\ (\mathsf{pred}\ x)\rrbracket\rho` with $`\rho=\rho_\varnothing[f\mapsto g][x\mapsto d]`. The iszero clause gives $`\mathrm{tt}` at $`d=0`, $`\mathrm{ff}` at $`d=k+1` and $`\bot` at $`d=\bot`. The conditional clause then gives three cases.

1. $`F(g)(\bot)=\bot`.
2. $`F(g)(0)=\llbracket 0\rrbracket\rho=0`.
3. $`F(g)(k+1)=\llbracket f\ (\mathsf{pred}\ x)\rrbracket\rho=g(\llbracket\mathsf{pred}\ x\rrbracket\rho)=g(k)`.

By the fix clause, $`\llbracket K\rrbracket=\mathrm{lfp}(F)=\bigsqcup_j g_j`, where $`g_0` is the least element of $`\llbracket\mathsf{Nat}\to\mathsf{Nat}\rrbracket` (the function with value $`\bot` everywhere) and $`g_{j+1}=F(g_j)`. We call $`g_j` the approximation of $`\llbracket K\rrbracket` at stage $`j`. The three cases are the three clauses of the countdown operator of [Chapter 33, §33.3](chapter-33/index.html#ch33-s2) (Definition 33.7 and Lemma 33.8), so $`g_j` is the function $`z_j` there. At input 1, case 3 and then case 2 give

$$`g_0(1)=\bot,\qquad g_1(1)=g_0(0)=\bot,\qquad g_2(1)=g_1(0)=F(g_0)(0)=0.`

The table shows the first four stages at four inputs.

$$`\begin{array}{c|cccc} j & g_j(\bot) & g_j(0) & g_j(1) & g_j(2)\\ \hline 0 & \bot & \bot & \bot & \bot\\ 1 & \bot & 0 & \bot & \bot\\ 2 & \bot & 0 & 0 & \bot\\ 3 & \bot & 0 & 0 & 0 \end{array}`

The first answer at input 1 appears at stage 2; the derivation of Example 34.6 used B-Fix twice. The pattern suggests the general statement.

*Lemma 34.9 (Approximations of the countdown).* For every natural number $`j`, $`g_j(\bot)=\bot`, and for every natural number $`k`, $`g_j(k)=0` if $`k<j` and $`g_j(k)=\bot` if $`k\ge j`. Consequently $`\llbracket K\rrbracket(\bot)=\bot`, and $`\llbracket K\ \overline{k}\rrbracket=\llbracket K\rrbracket(k)=0` for every natural number $`k`.

*Proof strategy.* The approximations are defined by recursion on the stage $`j`, so we induct on $`j`. Induction on the input $`k` alone fails: $`g_j(k+1)` is expressed through $`g_{j-1}(k)`, a different stage. So the property must quantify over all inputs $`k` for a fixed stage. The limit then follows pointwise.

*Proof.* By induction on $`j` with the property

$$`Q(j)\coloneqq g_j(\bot)=\bot\ \wedge\ \forall k\in\mathbb{N},\ \bigl(k<j\Rightarrow g_j(k)=0\bigr)\wedge\bigl(k\ge j\Rightarrow g_j(k)=\bot\bigr).`

1. _Base._ $`Q(0)` holds because $`g_0` has value $`\bot` everywhere and no $`k` satisfies $`k<0`.
2. _Step._ Assume the induction hypothesis $`Q(j)`. Case 1 gives $`g_{j+1}(\bot)=\bot`.
3. Case 2 gives $`g_{j+1}(0)=0`, and indeed $`0<j+1`.
4. Case 3 gives $`g_{j+1}(k+1)=g_j(k)`. By $`Q(j)` this is $`0` if $`k<j`, that is, if $`k+1<j+1`, and $`\bot` if $`k\ge j`, that is, if $`k+1\ge j+1`. So $`Q(j+1)` holds.
5. _Limit._ A least upper bound in a function domain is computed at each input (Chapter 33, Theorem 33.6). At $`\bot` every $`g_j` gives $`\bot`. At $`k` the values are $`\bot` for $`j\le k` and $`0` for $`j>k`, and their least upper bound in $`\mathbb{N}_\bot` is $`0`.
6. Finally $`\llbracket K\ \overline{k}\rrbracket=\llbracket K\rrbracket(\llbracket\overline{k}\rrbracket)=\llbracket K\rrbracket(k)` by the application clause and $`\llbracket\overline{k}\rrbracket=k`. $`\square`

# Soundness of evaluation
%%%
tag := "ch34-s4"
%%%

Lemma 34.9 gives $`\llbracket K\ \overline{1}\rrbracket=0`, and Example 34.6 derives $`K\ \overline{1}\Downarrow 0`. The two computations agree. Theorem 34.11 says that they always agree when evaluation terminates. Its B-App case needs one lemma, which relates substitution in a term to update of an environment. For example, substituting $`\overline{2}` for $`x` in $`\mathsf{succ}\ x` gives $`\llbracket\mathsf{succ}\ \overline{2}\rrbracket=3`, and the meaning of $`\mathsf{succ}\ x` in an environment that maps $`x` to $`\llbracket\overline{2}\rrbracket=2` is also $`3`.

*Lemma 34.10 (Substitution).* Let $`\Gamma,x{:}S\vdash t:T` and $`\vdash s:S`. Then for every environment $`\rho` for $`\Gamma`,

$$`\llbracket[x\mapsto s]t\rrbracket\rho=\llbracket t\rrbracket(\rho[x\mapsto\llbracket s\rrbracket]).`

The left side is defined because $`\Gamma\vdash[x\mapsto s]t:T` by the type-preserving substitution lemma of [Chapter 18](chapter-18/index.html), whose T-Fix case is immediate. The source states the property for an open term $`s`; we need only closed $`s`.

*Proof strategy.* Both sides are defined by structural recursion on $`t`, so we induct on the structure of $`t`. The context and environment change under a binder, so the property must quantify over every $`\Gamma`, $`T` and $`\rho`; otherwise the abstraction case could not use the hypothesis with $`\rho[y\mapsto d]`.

*Proof.* By induction on $`t`, with the property

$$`P(t)\coloneqq\forall\Gamma,T,\rho,\ (\Gamma,x{:}S\vdash t:T)\Rightarrow\llbracket[x\mapsto s]t\rrbracket\rho=\llbracket t\rrbracket(\rho[x\mapsto\llbracket s\rrbracket]).`

1. If $`t=x`, both sides are $`\llbracket s\rrbracket`, because $`s` is closed.
2. If $`t` is another variable $`y`, both sides are $`\rho(y)`.
3. If $`t=\lambda y{:}T_1.t_2`, rename $`y` so that $`y\neq x`; since $`s` is closed, no other renaming is needed. At each $`d\in\llbracket T_1\rrbracket` the left side gives $`\llbracket[x\mapsto s]t_2\rrbracket(\rho[y\mapsto d])`. The hypothesis $`P(t_2)` with the context $`\Gamma,y{:}T_1` (permuting bindings, Chapter 18) and the environment $`\rho[y\mapsto d]` gives $`\llbracket t_2\rrbracket(\rho[y\mapsto d][x\mapsto\llbracket s\rrbracket])`. Updates at the distinct variables $`x` and $`y` commute, so this is the right side at $`d`.
4. Every other form binds no variable. Substitution acts on each immediate subterm, and the clause for the form combines the meanings of the immediate subterms in the same environment. Apply $`P` to each immediate subterm. $`\square`

*Theorem 34.11 (Soundness of evaluation).* For every closed term $`t`, type $`T` and value $`v`, if $`\vdash t:T` and $`t\Downarrow v`, then $`\llbracket t\rrbracket=\llbracket v\rrbracket`.

*Proof strategy.* The terms in a derivation are not subterms of $`t`: B-App and B-Fix produce larger terms such as $`t_1\ (\mathsf{fix}\ t_1)`. So structural induction on $`t` fails at exactly the recursive cases, as it did for while loops in [Chapter 3](chapter-03/index.html). We induct on the derivation instead. Two cases carry the content: B-Fix uses the fixed-point equation, and B-App uses Lemma 34.10. The rest are direct calculations.

*Proof.* We prove $`P(D)` for every derivation $`D`, by induction on $`D`. For $`D` with conclusion $`t\Downarrow v`,

$$`P(D)\coloneqq\llbracket t\rrbracket=\llbracket v\rrbracket.`

Both sides are defined, because every judgment of a derivation concerns closed typable terms (Definition 34.4).

*Case B-Fix.* Then $`t=\mathsf{fix}\ t_1` with $`\vdash t_1:T\to T`, and the premise is $`D_1:t_1\ (\mathsf{fix}\ t_1)\Downarrow v`, with induction hypothesis

$$`P(D_1):\quad\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket=\llbracket v\rrbracket.`

Write $`f=\llbracket t_1\rrbracket`, a continuous function on $`\llbracket T\rrbracket`.

1. The fix clause of Definition 34.8 gives $`\llbracket\mathsf{fix}\ t_1\rrbracket=\mathrm{lfp}(f)`.
2. The fixed-point equation of Chapter 33 (Theorem 33.5(b)) gives $`\mathrm{lfp}(f)=f(\mathrm{lfp}(f))`.
3. By step 1, $`f(\mathrm{lfp}(f))=\llbracket t_1\rrbracket(\llbracket\mathsf{fix}\ t_1\rrbracket)`, and the application clause gives $`\llbracket t_1\rrbracket(\llbracket\mathsf{fix}\ t_1\rrbracket)=\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket`.
4. Apply $`P(D_1)`: $`\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket=\llbracket v\rrbracket`.

Together, $`\llbracket\mathsf{fix}\ t_1\rrbracket=\mathrm{lfp}(f)=f(\mathrm{lfp}(f))=\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket=\llbracket v\rrbracket`. Steps 1–3 prove the *unfolding equation* $`\llbracket\mathsf{fix}\ t_1\rrbracket=\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket`: it is the meaning of one use of B-Fix. Note that only the _fixed-point_ property of $`\mathrm{lfp}` is used here, never its _leastness_.

*Check on the countdown.* In Example 34.6, B-Fix is used at line 4, with $`t_1=G`. There the unfolding equation reads $`\llbracket K\rrbracket=\llbracket G\ K\rrbracket=F(\llbracket K\rrbracket)`, and the case concludes $`\llbracket K\rrbracket=\llbracket H\rrbracket`. Applied to line 13, the theorem gives $`\llbracket K\ \overline{1}\rrbracket=\llbracket 0\rrbracket=0`, which Lemma 34.9 obtains as $`\bigsqcup_j g_j(1)`, reached at $`g_2(1)=0`.

*Case B-App.* Then $`t=t_1\ t_2`, with premises $`D_1:t_1\Downarrow\lambda x{:}T_{11}.t_{12}` and $`D_2:[x\mapsto t_2]t_{12}\Downarrow v`. By Definition 34.4 and inversion of T-App and T-Abs, $`\vdash t_2:T_{11}` and $`x{:}T_{11}\vdash t_{12}:T`.

1. Application clause: $`\llbracket t_1\ t_2\rrbracket=\llbracket t_1\rrbracket(\llbracket t_2\rrbracket)`.
2. $`P(D_1)`: $`\llbracket t_1\rrbracket=\llbracket\lambda x{:}T_{11}.t_{12}\rrbracket`.
3. Abstraction clause: $`\llbracket\lambda x{:}T_{11}.t_{12}\rrbracket(\llbracket t_2\rrbracket)=\llbracket t_{12}\rrbracket(\rho_\varnothing[x\mapsto\llbracket t_2\rrbracket])`.
4. Lemma 34.10 with the empty context: this equals $`\llbracket[x\mapsto t_2]t_{12}\rrbracket`.
5. $`P(D_2)`: this equals $`\llbracket v\rrbracket`.

The operand $`t_2` is never evaluated. Its meaning enters only through Lemma 34.10, and it may be $`\bot`.

*Remaining cases.*

1. B-Value: $`t=v`.
2. B-IfTrue: $`P(D_1)` gives $`\llbracket t_1\rrbracket=\mathrm{tt}`, so the conditional clause gives $`\llbracket t\rrbracket=\llbracket t_2\rrbracket`, and $`P(D_2)` gives $`\llbracket t_2\rrbracket=\llbracket v\rrbracket`. B-IfFalse is symmetric.
3. In the four rules for numbers, $`nv_1` is a numeral $`\overline{n}`, so $`\llbracket nv_1\rrbracket=n`. B-Succ: $`P(D_1)` gives $`\llbracket t_1\rrbracket=n`, so $`\llbracket\mathsf{succ}\ t_1\rrbracket=n+1=\llbracket\mathsf{succ}\ nv_1\rrbracket`. B-PredSucc: $`P(D_1)` gives $`\llbracket t_1\rrbracket=n+1`, so $`\llbracket\mathsf{pred}\ t_1\rrbracket=n=\llbracket nv_1\rrbracket`.
4. B-IszeroZero and B-IszeroSucc: $`P(D_1)` gives $`\llbracket t_1\rrbracket=0` resp. $`n+1`, and the iszero clause gives $`\mathrm{tt}=\llbracket\mathsf{true}\rrbracket` resp. $`\mathrm{ff}=\llbracket\mathsf{false}\rrbracket`.

This proves $`P(D)` for every derivation $`D`, and hence the theorem. $`\square`

*Corollary 34.12 (Meaning $`\bot` forbids evaluation).* For every closed term $`t` with $`\vdash t:\mathsf{Nat}` or $`\vdash t:\mathsf{Bool}`, if $`\llbracket t\rrbracket=\bot`, then there is no value $`v` with $`t\Downarrow v`. In particular $`\Omega` has no evaluation.

*Proof.*

1. Suppose $`t\Downarrow v`. Then $`v` is a closed value of the same ground type, so by canonical forms (Definition 34.4) it is $`\mathsf{true}`, $`\mathsf{false}` or a numeral $`\overline{m}`.
2. Its meaning is $`\mathrm{tt}`, $`\mathrm{ff}` or $`m`, never $`\bot`.
3. Theorem 34.11 gives $`\llbracket t\rrbracket=\llbracket v\rrbracket\ne\bot`, a contradiction.
4. For $`\Omega`: $`\llbracket\Omega\rrbracket` is the least fixed point of the identity on $`\mathbb{N}_\bot`, which is $`\bot`. $`\square`

This recovers Example 34.5(2) without heights: a theorem about evaluations shows that a term has none.

# Scope: soundness is not adequacy
%%%
tag := "ch34-s5"
%%%

Theorem 34.11 runs in one direction only: _from evaluation to meaning_. The converse is what one actually wants when using the model to reason about programs: compute the meaning, then conclude what the program does. That converse is false in general and needs real work where it is true.

*Example 34.13 (The converse fails at function types).* The values $`\lambda x{:}\mathsf{Nat}.x` and $`\lambda x{:}\mathsf{Nat}.\mathsf{pred}\ (\mathsf{succ}\ x)` have the same meaning, the identity on $`\mathbb{N}_\bot` (check $`\bot`, $`0`, $`k+1` against Definition 34.8). But each evaluates only to itself. So “$`\llbracket t\rrbracket=\llbracket v\rrbracket` implies $`t\Downarrow v`” fails at type $`\mathsf{Nat}\to\mathsf{Nat}`.

At ground type the converse is true: if $`\vdash t:\mathsf{Nat}` and $`\llbracket t\rrbracket=n`, then $`t\Downarrow\overline{n}`. This is *computational adequacy*. Why can soundness not prove it? Look at the induction we used. It runs over derivations, which exist only when evaluation already succeeded; it has nothing to induct on when we start from a meaning. A direct structural induction on $`t` breaks at application: to show $`t_1\ t_2\Downarrow\overline{n}` from $`\llbracket t_1\rrbracket(\llbracket t_2\rrbracket)=n` we need to know how $`t_1` _behaves on arguments_, and Example 34.13 shows that a function’s own evaluation tells us nothing about that. And the B-Fix case used only $`\mathrm{lfp}(f)=f(\mathrm{lfp}(f))`, never that $`\mathrm{lfp}` is _least_; adequacy must use leastness, since any non-least fixed point would assign $`\Omega` a number it never produces. [Chapters 35–36](chapter-35/index.html#ch35-s1) resolve all three issues with a type-indexed *formal approximation relation* $`\lhd_T` between meanings and closed terms — a logical relation in the sense of Chapters 30–31 — proved by Scott induction (Chapter 33) for $`\mathsf{fix}`.

*Table 34.2 (Soundness, computational adequacy, and full abstraction for PCF).*

:::table +header
*
  * Property
  * Direction
  * Holds for PCF?
  * Where
*
  * Soundness
  * evaluation $`\Rightarrow` meaning
  * Yes, all types
  * Theorem 34.11
*
  * Computational adequacy
  * meaning $`\Rightarrow` evaluation, ground types
  * Yes
  * Chapters 35–36
*
  * Full abstraction
  * contextual equivalence $`\Leftrightarrow` equal meaning
  * No (parallel or)
  * Chapter 37
:::

A second limitation is visible in the countdown itself: the theorem predicts the value of $`K\ \overline{1}`, but not at which stage of approximation it appears, nor how many B-Fix steps evaluation takes. Soundness is about values, not cost.

# Exercises
%%%
tag := "ch34-s6"
number := false
%%%

*34.1.* Find the least stage $`j` with $`g_j(3)=0`. In the derivation of $`K\ \overline{3}\Downarrow 0`, list the terms that the guards inspect, the value each guard obtains, and the number of uses of B-Fix.

*34.2.* Prove $`K\ \overline{n}\Downarrow 0` for every natural number $`n`. Induction on $`n` with the property $`K\ \overline{n}\Downarrow 0` fails at the recursive call. Find the failing step, and strengthen the property to every closed $`u` with $`u\Downarrow\overline{n}`.

*34.3.* Evaluate $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega`. The meaning of $`\lambda y{:}\mathsf{Nat}.0` is the constant function $`c_0` with $`c_0(d)=0` for every $`d\in\mathbb{N}_\bot`. Compare $`c_0` with $`\llbracket K\rrbracket`. Use Theorem 34.11 to show that $`K\ \Omega` has no evaluation.

*34.4.* Replace B-App by a call-by-value rule with the three premises $`t_1\Downarrow\lambda x{:}T_{11}.t_{12}`, $`t_2\Downarrow v_2` and $`[x\mapsto v_2]t_{12}\Downarrow v`. Prove the new case of Theorem 34.11. Then find a closed term of type Nat whose meaning is a number but which has no evaluation under the new rule.

*Further problem.* Write $`\mathsf{not}\ u` for $`\mathsf{if}\ u\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`. Let $`E=\mathsf{fix}\ (\lambda f{:}\mathsf{Nat}\to\mathsf{Bool}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{not}\ (f\ (\mathsf{pred}\ x)))`, and let $`e_j` be the approximations of $`\llbracket E\rrbracket`. Prove by induction on $`j` that $`e_j(\bot)=\bot`, that $`e_j(k)` is $`\mathrm{tt}` for even $`k` and $`\mathrm{ff}` for odd $`k` when $`k<j`, and that $`e_j(k)=\bot` when $`k\ge j`. Then prove, without Chapters 35–36, that $`E\ \overline{n}\Downarrow\mathsf{true}` for even $`n` and $`E\ \overline{n}\Downarrow\mathsf{false}` for odd $`n`.

::::proofExercise
B-Fix. First derive $`K\ \overline{1}\Downarrow 0` for the countdown $`K` (Example 34.6) and compute its approximations $`g_0,g_1,g_2` at the inputs 0 and 1 (§34.3). Then prove the B-Fix case of Theorem 34.11 and read it at line 4 of the derivation.

:::disclosure
Proof outline

Induct on the derivation $`D` of $`t\Downarrow v` with $`P(D)\coloneqq\llbracket t\rrbracket=\llbracket v\rrbracket`. In each case compute $`\llbracket t\rrbracket` by the clause of Definition 34.8 for the conclusion, and apply the induction hypotheses to the premises. B-App uses Lemma 34.10 (substitution). B-Fix uses the fixed-point equation $`f(\mathrm{lfp}(f))=\mathrm{lfp}(f)`.
:::
::::

# Reading for the Seminar
%%%
tag := "ch34-s7"
number := false
%%%

*Definitions · 10 minutes.* Write the types of $`G` and $`K` (Example 34.3). Derive $`K\Downarrow H` (lines 1–4 of Example 34.6) and say why it assumes nothing about the termination of a call of $`K`. Write the clauses of Definition 34.8 for abstraction, application and $`\mathsf{fix}`. Read Table 34.1 aloud and predict the row for $`(\lambda y.0)\ \Omega`.

*Joint proof · 30 minutes.* One person builds the derivation of $`K\ \overline{1}\Downarrow 0` from the inner guard outward. A second computes $`g_0,g_1,g_2` at inputs 0 and 1 from the three cases of $`F`. A third proves the B-Fix case of Theorem 34.11 on the board and reads it at line 4. These are the blackboard cases; the remaining cases of Lemma 34.9 and Theorem 34.11 are self-study.

*Proof review · 20 minutes.* Prove the B-App case with Lemma 34.10. Use Exercise 34.4 to locate where call by name enters. Apply Corollary 34.12 to $`K\ \Omega`. Close with §34.5: name the three reasons soundness cannot prove adequacy.

*Facilitator’s hint.* Count the unfoldings of $`K` separately from the evaluation of the arithmetic. The input 0 still needs one unfolding.

# Solutions and Further Reading
%%%
tag := "ch34-s8"
number := false
%%%

*34.1.* The least stage is $`j=4`, by Lemma 34.9. The guards inspect $`\overline{3}`, $`\mathsf{pred}\ \overline{3}`, $`\mathsf{pred}\ (\mathsf{pred}\ \overline{3})` and $`\mathsf{pred}\ (\mathsf{pred}\ (\mathsf{pred}\ \overline{3}))`, which evaluate to $`\overline{3}`, $`\overline{2}`, $`\overline{1}` and $`0`. The first three guards give $`\mathsf{false}` and the last gives $`\mathsf{true}`. B-Fix is used four times, once per call of $`K`.

*34.2.* With the property $`K\ \overline{n}\Downarrow 0`, the step for $`n+1` must evaluate $`K\ (\mathsf{pred}\ \overline{n+1})`, whose argument is not the numeral $`\overline{n}`, so the hypothesis does not apply. Prove instead, by induction on $`n`, $`Q'(n)\coloneqq\forall u,\ (u\Downarrow\overline{n})\Rightarrow K\ u\Downarrow 0`. In both cases use B-App with line 4 of Example 34.6 as first premise, so it remains to derive $`H_u\Downarrow 0`. For $`n=0`, B-IszeroZero gives $`\mathsf{iszero}\ u\Downarrow\mathsf{true}`, and B-IfTrue with $`0\Downarrow 0` gives $`H_u\Downarrow 0`. For $`n+1`, $`u\Downarrow\mathsf{succ}\ \overline{n}` gives $`\mathsf{iszero}\ u\Downarrow\mathsf{false}` and $`\mathsf{pred}\ u\Downarrow\overline{n}`; $`Q'(n)` gives $`K\ (\mathsf{pred}\ u)\Downarrow 0`, and B-IfFalse gives $`H_u\Downarrow 0`. Take $`u=\overline{n}` with B-Value. Each call adds one copy of line 4, so B-Fix is used $`n+1` times.

*34.3.* $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega\Downarrow 0` as in Example 34.5. The functions $`c_0` and $`\llbracket K\rrbracket` agree at every natural number and differ at $`\bot`: $`c_0(\bot)=0`, while $`\llbracket K\rrbracket(\bot)=\bot` by Lemma 34.9. Since $`\llbracket K\ \Omega\rrbracket=\llbracket K\rrbracket(\bot)=\bot`, Corollary 34.12 shows $`K\ \Omega` has no evaluation. Operationally, the guard of $`H_\Omega` must evaluate $`\Omega`.

*34.4.* The induction hypotheses are $`\llbracket t_1\rrbracket=\llbracket\lambda x{:}T_{11}.t_{12}\rrbracket`, $`\llbracket t_2\rrbracket=\llbracket v_2\rrbracket` and $`\llbracket[x\mapsto v_2]t_{12}\rrbracket=\llbracket v\rrbracket`. Then $`\llbracket t_1\ t_2\rrbracket=\llbracket t_{12}\rrbracket(\rho_\varnothing[x\mapsto\llbracket t_2\rrbracket])=\llbracket t_{12}\rrbracket(\rho_\varnothing[x\mapsto\llbracket v_2\rrbracket])=\llbracket[x\mapsto v_2]t_{12}\rrbracket=\llbracket v\rrbracket` by Lemma 34.10 with $`s=v_2`. So call by value is still sound. But $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega` has meaning $`0` and no evaluation under the new rule. With these meanings, adequacy at Nat fails for call by value; a call-by-value model must use strict functions (see the last row of Table 34.1).

*Further problem.* The meaning of $`\mathsf{not}\ u` is $`\mathrm{ff}`, $`\mathrm{tt}` or $`\bot` when that of $`u` is $`\mathrm{tt}`, $`\mathrm{ff}` or $`\bot`. The operator of $`E` maps $`e` to the function with value $`\bot` at $`\bot`, $`\mathrm{tt}` at $`0`, and the negation of $`e(k)` at $`k+1`. Induct on $`j` as in Lemma 34.9: negation turns the parity of $`k` into that of $`k+1`, and preserves $`\bot`. For evaluations, strengthen as in 34.2 to all closed $`u` with $`u\Downarrow\overline{n}`, induct on $`n`, and unfold $`E` with B-Fix and B-App.

*Further reading · Different approximations, the same limit.* Replace the conditional in $`G` by $`\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ 0`. The new operator ignores $`g`, so its stage-1 approximation is already its least fixed point, equal to $`\llbracket K\rrbracket`. Equal meanings can have different approximation sequences.

*Further reading · Sources.* The Cambridge notes, chapter 6, also prove compositionality and use soundness to compare programs in all contexts. PCF comes from G. D. Plotkin, “LCF considered as a programming language”, _Theoretical Computer Science_ 5 (1977). Pierce, _Types and Programming Languages_, §11.11, adds $`\mathsf{fix}` to a call-by-value language with small-step rules (our Chapter 21). [Cambridge notes](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

# Sources and Formalization
%%%
tag := "ch34-notes"
number := false
%%%

Cambridge _Denotational Semantics_ lecture notes for 2025–26 (version of 5 December 2024), §§5.1–5.2 and chapter 6. They define PCF, its evaluation relation and its denotational semantics, and prove that evaluation is sound (their Theorem 28), which is Theorem 34.11. Lemma 34.10 specializes their Proposition 27 to a closed substituting term. We use their rules and semantic clauses and write terms in the notation of the Lambda language card. The countdown example, Lemma 34.9 and Corollary 34.12 are this book’s. [Cambridge notes](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *Lemma 34.9 (Approximations of the countdown).* Formulated in this book. Paper proof only ([§34.3](chapter-34/index.html#ch34-s3)).
* *Lemma 34.10 (Substitution).* Source: Cambridge notes §6.3, Proposition 27, specialized to a closed substituting term. Paper proof only ([§34.4](chapter-34/index.html#ch34-s4)).
* *Theorem 34.11 (Soundness of evaluation).* Source: Cambridge notes, Theorem 28. Paper proof only ([§34.4](chapter-34/index.html#ch34-s4)).
* *Corollary 34.12 (Meaning $`\bot` forbids evaluation).* Formulated in this book from Theorem 34.11. Paper proof only ([§34.4](chapter-34/index.html#ch34-s4)).

No Lean module covers this chapter yet; all four numbered results are proved on paper.
