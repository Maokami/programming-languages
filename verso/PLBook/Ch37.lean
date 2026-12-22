import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 3 Epilogue: Full Abstraction and Modern PL Horizons" =>
%%%
tag := "ch37"
file := "chapter-37"
%%%

:::chapterGuide
*In this chapter.* Part 3 (Logical relations, domain theory, PCF), right after [Chapters 35–36](chapter-35/index.html). Those chapters proved computational adequacy for PCF using the formal approximation relation.

*Goal.* Use adequacy to replace evaluation derivations by meaning calculations, and use parallel or to show where adequacy stops: the full abstraction problem.

*Beyond this book.* This chapter closes the book. It connects all 37 chapters and [Appendix A.1–A.7](appendix-a1/index.html) to modern research and machine verification: effect handlers, dependent types, and Lean 4 verified compilers and ISA specifications.
:::

*Lean 4* · Paper proof only (5 numbered results: Theorem 37.1, Lemma 37.4, Corollary 37.5, Theorem 37.9, Theorem 37.11; see [Sources and Formalization](chapter-37/index.html#ch37-notes)).

# Motivation: a derivation we would rather not build
%%%
tag := "ch37-s1"
%%%

[Chapter 34](chapter-34/index.html#ch34-s2) built a thirteen-line derivation of $`K\ \overline{1}\Downarrow 0` by hand. A program that adds two numbers by recursion needs a longer one. Evaluated at $`\overline{2}` and $`\overline{1}`, it calls itself three times. Each call adds a B-Fix node, two B-App nodes, and a conditional.

A compiler engineer meets the same problem in another form. To justify an optimization such as swapping the arguments of a commutative operation, one wants to argue about _what the code means_, not replay every execution.

[Chapters 35–36](chapter-35/index.html) gave the tool for this. Computational adequacy lets us go from a meaning back to an evaluation. This chapter uses it in three ways:

1. We compute a meaning and conclude what the program evaluates to (§37.2).
2. We show that two different programs have equal meanings, and conclude that they produce the same observations (§37.3).
3. We find exactly where this method stops. At function types, and for the converse question of full abstraction, adequacy is not enough (§37.4–§37.5).

The chapter ends with a map of the whole book (§37.6) and a horizon section (§37.7).

# Soundness, adequacy, and a worked meaning
%%%
tag := "ch37-s2"
%%%

Two theorems connect evaluation and meaning (Table 37.1).

* *Soundness* ([Chapter 34, Theorem 34.11](chapter-34/index.html#ch34-s4)) goes from evaluation to meaning. If $`\vdash t:T` and $`t\Downarrow v`, then $`\llbracket t\rrbracket=\llbracket v\rrbracket`.
* *Adequacy* goes back the other way, but only at ground types.

*Table 37.1 (Soundness, computational adequacy, and full abstraction).*

:::table +header
*
  * Direction
  * Theorem
  * Premises
  * Conclusion
  * Fails when
*
  * Evaluation $`\to` meaning
  * Soundness (Theorem 34.11)
  * $`\vdash t:T`, $`t\Downarrow v`
  * $`\llbracket t\rrbracket=\llbracket v\rrbracket`
  * never (for well-typed closed terms)
*
  * Meaning $`\to` evaluation
  * Adequacy (Theorems 35.2, 36.7)
  * closed, ground type, $`\llbracket t\rrbracket\neq\bot`
  * $`t\Downarrow\overline{n}` / $`\mathsf{true}` / $`\mathsf{false}`
  * function types; meaning $`\bot`
*
  * Contextual equivalence $`\Leftrightarrow` meaning equality
  * Full abstraction
  * closed, same type
  * both directions
  * PCF (parallel or, §37.5)
:::

*Theorem 37.1 (Computational adequacy, restated from Theorems 35.2 and 36.7).* Let $`t` be a closed term.

* If $`\vdash t:\mathsf{Nat}` and $`\llbracket t\rrbracket=n` for some $`n\in\mathbb{N}`, then $`t\Downarrow\overline{n}`.
* If $`\vdash t:\mathsf{Bool}` and $`\llbracket t\rrbracket=\mathrm{tt}`, then $`t\Downarrow\mathsf{true}`.
* If $`\vdash t:\mathsf{Bool}` and $`\llbracket t\rrbracket=\mathrm{ff}`, then $`t\Downarrow\mathsf{false}`.

Every use of the theorem checks three premises.

1. *The term is closed.* Evaluation is defined only for closed terms (Definition 34.4).
2. *The type is ground*, Nat or Bool. §37.4 shows that at function types, equal meanings do not give equal values.
3. *The meaning is a number or a truth value*, not $`\bot`. When the meaning is $`\bot`, adequacy concludes nothing. Soundness then shows that the term has no evaluation (Corollary 34.12 and [Chapter 36, Corollary 36.8](chapter-36/index.html#ch36-s5)).

*Definition 37.2 (Addition term).* Define

$$`J=\lambda p{:}\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \lambda y{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ y\ \mathsf{else}\ \mathsf{succ}\ (p\ (\mathsf{pred}\ x)\ y),\qquad A=\mathsf{fix}\ J.`

Write $`\Phi=\llbracket J\rrbracket` and $`a=\llbracket A\rrbracket=\mathrm{lfp}(\Phi)`. Write $`\mathit{inc}` for the function on $`\mathbb{N}_\bot` with $`\mathit{inc}(n)=n+1` and $`\mathit{inc}(\bot)=\bot`.

The arrow associates to the right and application to the left. Three uses of T-Abs and one of T-Fix give $`\vdash A:\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}`. Two uses of T-App then give $`\vdash A\ \overline{2}\ \overline{1}:\mathsf{Nat}`.

Let $`g\in\llbracket\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}\rrbracket` and $`d,e\in\mathbb{N}_\bot`. The clauses of Definition 34.8 give three cases, with $`\rho=\rho_\varnothing[p\mapsto g][x\mapsto d][y\mapsto e]`:

1. $`\Phi(g)(\bot)(e)=\bot`.
2. $`\Phi(g)(0)(e)=e`.
3. $`\Phi(g)(k+1)(e)=\mathit{inc}(g(k)(e))`, because $`\llbracket\mathsf{pred}\ x\rrbracket\rho=k`.

The fixed-point equation $`a=\Phi(a)` lets us read these cases with $`g=a`.

*Example 37.3 (Evaluating the sum by meaning).* We show $`A\ \overline{2}\ \overline{1}\Downarrow\overline{3}`.

1. The term $`A\ \overline{2}\ \overline{1}` is closed and has type Nat.
2. By $`a=\Phi(a)` and case 2, $`a(0)(1)=1`.
3. By case 3 with $`k=0`, $`a(1)(1)=\mathit{inc}(a(0)(1))=2`.
4. By case 3 with $`k=1`, $`a(2)(1)=\mathit{inc}(a(1)(1))=3`.
5. The application clause, used twice, gives $`\llbracket A\ \overline{2}\ \overline{1}\rrbracket=a(2)(1)=3`.
6. Theorem 37.1 at type Nat, with $`n=3`, gives $`A\ \overline{2}\ \overline{1}\Downarrow\overline{3}`.

We built no derivation. Adequacy says that a derivation exists; it does not say how large it is. Steps 2–4 used only the fixed-point equation, not the fact that $`a` is the _least_ fixed point.

Leastness matters when the equation does not determine the value. For $`\Omega=\mathsf{fix}\ (\lambda x{:}\mathsf{Nat}.x)`, every element of $`\mathbb{N}_\bot` satisfies the equation. Only leastness gives $`\llbracket\Omega\rrbracket=\bot`.

*Lemma 37.4 (Meaning of the addition term).* For all $`m,n\in\mathbb{N}`, $`a(m)(n)=m+n`. For every $`d\in\mathbb{N}_\bot`, $`a(\bot)(d)=\bot` and $`a(d)(\bot)=\bot`.

*Proof strategy.* The statement about $`a(\bot)(d)` is immediate from case 1. The remaining claims are proved by ordinary induction on the first argument $`m\in\mathbb{N}`. We do not use Scott induction, because the fixed-point equation already pins down every value at a number.

The induction predicate must carry both the $`\bot` case and the number case for the second argument. The step for $`m+1` uses the hypothesis at the same second argument $`e`, whether $`e` is $`\bot` or a number.

*Proof.*

1. Case 1 and $`a=\Phi(a)` give $`a(\bot)(d)=\bot` for every $`d`.
2. Define $`R(m)\coloneqq a(m)(\bot)=\bot\ \wedge\ \forall n\in\mathbb{N},\ a(m)(n)=m+n`.
3. _Base case._ Case 2 gives $`a(0)(e)=e` for every $`e\in\mathbb{N}_\bot`. Taking $`e=\bot` and $`e=n` gives $`R(0)`.
4. _Step._ Assume the induction hypothesis $`R(m)`. Case 3 gives $`a(m+1)(e)=\mathit{inc}(a(m)(e))`. At $`e=\bot`, $`R(m)` gives $`\mathit{inc}(\bot)=\bot`; at $`e=n`, $`R(m)` gives $`\mathit{inc}(m+n)=(m+1)+n`. Hence $`R(m+1)`.
5. Steps 1 and 3–4 together cover every $`d`, because $`d\in\mathbb{N}_\bot` is either $`\bot` or a number. $`\square`

# Equal meanings, equal observations
%%%
tag := "ch37-s3"
%%%

The terms $`A\ \overline{2}\ \overline{1}` and $`A\ \overline{1}\ \overline{2}` have different derivations. The first uses B-Fix three times; the second uses it twice. Yet both mean 3. The general fact uses both directions between evaluation and meaning.

*Corollary 37.5 (Equal meanings at type Nat).* Let $`t,t'` be closed terms with $`\vdash t:\mathsf{Nat}`, $`\vdash t':\mathsf{Nat}`, and $`\llbracket t\rrbracket=\llbracket t'\rrbracket`. Then for every $`n\in\mathbb{N}`, $`t\Downarrow\overline{n}` if and only if $`t'\Downarrow\overline{n}`.

*Proof strategy.* Go from evaluation to meaning by soundness, cross over by the premise, and return by adequacy. No induction is needed.

*Proof.* Fix $`n` and assume $`t\Downarrow\overline{n}`.

1. Theorem 34.11 gives $`\llbracket t\rrbracket=\llbracket\overline{n}\rrbracket=n`.
2. The premise gives $`\llbracket t'\rrbracket=n`.
3. Theorem 37.1 at type Nat gives $`t'\Downarrow\overline{n}`.
4. The converse is steps 1–3 with $`t` and $`t'` exchanged. $`\square`

*Example 37.6 (Commutativity of the addition term).* Let $`u,w` be any closed terms of type Nat.

By Lemma 37.4, $`a(d)(e)=a(e)(d)` for all $`d,e\in\mathbb{N}_\bot`. Both sides are $`m+n` on numbers and $`\bot` otherwise. The application clause therefore gives the equality

$$`\llbracket A\ u\ w\rrbracket=\llbracket A\ w\ u\rrbracket.`

Corollary 37.5 then gives, for every $`n`, $`A\ u\ w\Downarrow\overline{n}` if and only if $`A\ w\ u\Downarrow\overline{n}`.

We never needed to know whether $`u` or $`w` evaluates. Take $`u=\Omega` and $`w=\overline{0}`. Both terms mean $`\bot`, so neither has an evaluation, but they fail for different operational reasons. $`A\ \Omega\ \overline{0}` diverges in the guard. $`A\ \overline{0}\ \Omega` diverges in the result.

An operational proof would have to compare derivations of different shapes for every pair $`u,w`. This is the compiler engineer’s dream from §37.1: argument swapping justified by one equation.

# Where adequacy stops: functions and contexts
%%%
tag := "ch37-s4"
%%%

*Example 37.7 (Equal meanings, different values).* Compare $`\lambda x{:}\mathsf{Nat}.\ A\ x\ \overline{0}` with $`\lambda x{:}\mathsf{Nat}.\ x`. By Lemma 37.4, both mean the identity on $`\mathbb{N}_\bot`. But both terms are values, and a value evaluates only to itself. So equal meanings at a function type do not give equal values. Theorem 37.1 has no conclusion there.

What survives is equality under _ground observation_. That idea is the right notion of equivalence.

*Definition 37.8 (Closing context, contextual equivalence).* A _closing context_ $`C[\square]` for type $`T` is a term with one hole. Whenever the hole is filled with a closed term of type $`T`, the result is a closed term of ground type $`G\in\{\mathsf{Nat},\mathsf{Bool}\}`.

Two closed terms $`t,t'` of type $`T` are *contextually equivalent*, written $`t\cong t'`, when the following holds. For every closing context $`C` and every ground value $`v`, $`C[t]\Downarrow v` if and only if $`C[t']\Downarrow v`.

For example, the context $`C[\square]=\square\ \overline{0}` distinguishes the identity from $`\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`. The first gives $`\overline{0}`; the second gives $`\overline{1}`.

*Theorem 37.9 (Denotational equality implies contextual equivalence).* For all closed $`t,t'` of type $`T`, if $`\llbracket t\rrbracket=\llbracket t'\rrbracket`, then $`t\cong t'`.

*Proof strategy.* Compositionality carries the equality of meanings into any context. Corollary 37.5 (and its Bool analogue) then turns equality at ground type into agreement on observations.

*Proof.*

1. Let $`C` be a closing context of ground type $`G`.
2. By compositionality of Definition 34.8 (proved by structural induction on $`C`, matching Lemma 34.10 when a hole is filled by a closed term), $`\llbracket C[t]\rrbracket=\llbracket C[t']\rrbracket`: for every term with a hole, the meaning of the filled term depends on the filler only through its meaning.
3. If $`G=\mathsf{Nat}`, Corollary 37.5 gives $`C[t]\Downarrow\overline{n}\iff C[t']\Downarrow\overline{n}` for every $`n`.
4. If $`G=\mathsf{Bool}`, the same three steps work with Theorem 34.11 and the Bool clauses of Theorem 37.1.
5. Every ground value is a numeral or a Boolean (canonical forms), so every observation agrees. $`\square`

# The full abstraction problem and parallel or
%%%
tag := "ch37-s5"
%%%

*Full abstraction* asks for the converse of Theorem 37.9: whenever $`t\cong t'`, $`\llbracket t\rrbracket=\llbracket t'\rrbracket`. Equivalently, whenever two meanings differ, some context must tell the terms apart. Adequacy supplies no such context.

*Definition 37.10 (Parallel or).* Let $`\mathrm{por}\in\llbracket\mathsf{Bool}\to\mathsf{Bool}\to\mathsf{Bool}\rrbracket` be defined by

$$`\mathrm{por}(\mathrm{tt})(e)=\mathrm{tt},\quad \mathrm{por}(d)(\mathrm{tt})=\mathrm{tt},\quad \mathrm{por}(\mathrm{ff})(\mathrm{ff})=\mathrm{ff},\quad\text{and } \bot \text{ otherwise}.`

This function is monotone and continuous, so it lives in the domain. Intuitively, it runs both arguments “in parallel” and answers $`\mathrm{tt}` as soon as either one does.

:::table +header
*
  * Inputs
  * Left-first OR
  * Right-first OR
  * Constant true
  * Parallel $`\mathrm{por}`
*
  * $`(\mathrm{tt},\bot)`
  * $`\mathrm{tt}`
  * $`\bot`
  * $`\mathrm{tt}`
  * $`\mathrm{tt}`
*
  * $`(\bot,\mathrm{tt})`
  * $`\bot`
  * $`\mathrm{tt}`
  * $`\mathrm{tt}`
  * $`\mathrm{tt}`
*
  * $`(\mathrm{ff},\mathrm{ff})`
  * $`\mathrm{ff}`
  * $`\mathrm{ff}`
  * $`\mathrm{tt}`
  * $`\mathrm{ff}`
:::

*Theorem 37.11 (Plotkin 1977: PCF’s model is not fully abstract).*

1. No closed PCF term denotes $`\mathrm{por}`.
2. There are closed terms $`T_0,T_1:(\mathsf{Bool}\to\mathsf{Bool}\to\mathsf{Bool})\to\mathsf{Nat}` with $`T_0\cong T_1` and $`\llbracket T_0\rrbracket\neq\llbracket T_1\rrbracket`.

*Proof strategy.* Part 1: PCF evaluation is _sequential_. To use the meaning of $`f\ b_1\ b_2`, evaluation must commit to one argument first. On the input $`(\bot,\mathrm{tt})`, $`\mathrm{por}` needs the second argument; on $`(\mathrm{tt},\bot)`, it needs the first. Plotkin makes this precise with a sequentiality lemma proved by an activity-of-redex argument.

Part 2: Let each $`T_i\ f` test $`f` on $`(\mathrm{tt},\bot)`, $`(\bot,\mathrm{tt})`, and $`(\mathrm{ff},\mathrm{ff})`, then return $`i` if all three tests pass and diverge otherwise. Their meanings agree on every _definable_ $`f` (all of these diverge), which gives $`T_0\cong T_1` by part 1 and a definability argument. Their meanings differ at $`\mathrm{por}`.

*Proof.* Both parts require the sequentiality lemma. This is the one place where the book deliberately does not reproduce the argument; it is the subject of Plotkin’s original paper. We record the result as a cited theorem (Paper proof only, external). The _concept_, by contrast, is fully stated here. $`\square`

*Scope, counterexamples, and repairs.*

* Theorem 37.9 holds for PCF. Its converse fails, and *parallel or* is the witness.
* Plotkin also showed that adding a parallel conditional to PCF makes the same model fully abstract. In that repair, the language grows to fit the model.
* The alternative repair shrinks the model to fit the language. Game semantics (Abramsky–Jagadeesan–Malacaria; Hyland–Ong, 1990s) gives fully abstract models of sequential PCF. Milner showed there is a unique fully abstract order-extensional model, but its effective presentation is problematic: Loader proved that observational equivalence of finitary PCF is undecidable.

These are pointers to further study. The core lesson stays in this chapter: _meaning equality is sound for observation, but need not be complete._

# The whole book in one map
%%%
tag := "ch37-s6"
%%%

The same soundness/adequacy pattern recurs throughout the book (Table 37.2).

*Table 37.2 (The whole book in one map: Chapters 1–37 and Appendix A.1–A.7).*

:::table +header
*
  * Part
  * Object language
  * Central question
  * Representative theorem
  * Technique
*
  * 1 (Ch. 1–13)
  * IMP
  * How does a program run, what does it mean, what does it satisfy?
  * Big $`\Leftrightarrow` small step (Ch. 5), operational $`\Leftrightarrow` denotational (Ch. 9), Hoare soundness (Ch. 11)
  * structural / rule induction, fixed-point induction
*
  * Appendix A.1–A.7
  * IMP $`\to` stack machine
  * Does compilation/analysis preserve meaning?
  * compile correctness, analysis soundness
  * simulation, abstract interpretation
*
  * 2 (Ch. 14–29)
  * CBV $`\lambda`-calculus and extensions
  * Do well-typed programs go wrong?
  * progress + preservation (Ch. 17–19), HM inference (Ch. 22–23)
  * induction on typing, canonical forms, substitution lemmas
*
  * 3 (Ch. 30–37)
  * STLC, PCF
  * Do meanings match execution? When are programs equivalent?
  * strong normalization (Ch. 30), representation independence (Ch. 31), adequacy (Ch. 36)
  * logical relations, Scott induction, initial algebras
:::

Read across the rows, the book repeats one move: define a simpler mathematical object, prove that it agrees with execution in one direction (soundness), then prove the converse direction where it holds (adequacy / completeness). Each time, a counterexample marks the boundary. We met non-termination in [Chapter 4](chapter-04/index.html), function values in §37.4, and parallel or in §37.5.

# Horizons: modern PL and formal verification
%%%
tag := "ch37-s7"
%%%

* *Algebraic effects and handlers.* [Chapter 27](chapter-27/index.html)’s exceptions and CPS are special cases of a general idea. Effects are operations, and handlers interpret them, much like a fold ([Chapter 32](chapter-32/index.html)) over a free algebra. Languages such as OCaml 5 and Koka build on this. Its semantics combines the initial algebra methods of Chapter 32 with the logical relations of [Chapters 30–31](chapter-30/index.html).
* *Dependent types.* [Chapter 20](chapter-20/index.html)’s Curry–Howard correspondence, extended with types indexed by terms, gives the logic in which this book’s Lean proofs are written. Strong normalization ([Chapter 30](chapter-30/index.html)) is why such type checking terminates and why the logic is consistent.
* *Ownership and resources.* [Chapter 28](chapter-28/index.html)’s linear and affine judgments underlie Rust. Logical relations over separation logic (for example, the RustBelt line of work) extend [Chapter 31](chapter-31/index.html)’s binary relations to real systems code.
* *Verified compilers and ISA specifications.* [Appendix A.1–A.7](appendix-a1/index.html) proved that IMP compilation preserves terminating behavior. Industrial-scale versions (CompCert, CakeML) prove the same shape of theorem for realistic languages. Formal ISA specifications (such as the Sail models of RISC-V and Arm) supply the bottom semantics against which a compiler’s target is judged. The companion `lean4-compiler-verification` text continues this path in Lean 4.
* *Machine-checked metatheory.* Part 1 of this book is completely formalized in Lean 4. Extending that discipline to Parts 2–3 is ongoing; see each chapter’s Sources and Formalization section.

The reader who started with `eval` in [Chapter 1](chapter-01/index.html) now has the full toolkit. Operational rules say how programs run. Denotations say what they mean. Logics say what they satisfy. And theorems connect the three, with explicit boundaries.

# Exercises
%%%
tag := "ch37-s8"
number := false
%%%

*37.1.* Let $`L=\lambda x{:}\mathsf{Nat}.\ A\ x\ x`. Compute $`\llbracket L\ \overline{3}\rrbracket` with Lemma 37.4 and state what Theorem 37.1 gives. List the three premises you checked.

*37.2.* Compute $`\llbracket A\ \overline{0}\ (\mathsf{pred}\ \overline{0})\rrbracket`. Which theorem shows that the term has no evaluation, soundness or adequacy? In an attempted derivation, find the judgment that no rule concludes.

*37.3.* Check that $`\mathrm{por}` (Definition 37.10) is monotone. Write the PCF term for sequential or, $`\lambda b_1\,b_2.\ \mathsf{if}\ b_1\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ b_2`. Find an input on which its meaning differs from $`\mathrm{por}`.

*37.4 (Further problem).* Without Theorem 37.1, prove that $`u\Downarrow\overline{n}` implies $`A\ u\ \overline{0}\Downarrow\overline{n}`, by induction on $`n`. Then prove the same fact with Lemma 37.4 and Corollary 37.5. Compare what each proof gives.

::::proofExercise
Compute $`\llbracket A\ \overline{2}\ \overline{1}\rrbracket=3` and conclude $`A\ \overline{2}\ \overline{1}\Downarrow\overline{3}` (Example 37.3). Then prove Corollary 37.5 and apply it to $`A\ u\ w` and $`A\ w\ u` (Example 37.6).

:::disclosure
Proof outline

Meanings come from the clauses of Definition 34.8 and the fixed-point equation. Lemma 37.4 is an induction on the first argument of $`A`. Corollary 37.5 goes from evaluation to meaning by Theorem 34.11, and back by Theorem 37.1.
:::
::::

# Reading for the Seminar
%%%
tag := "ch37-s9"
number := false
%%%

*Definitions · 10 minutes.* Show Table 37.1 side by side. Write the three cases of $`\Phi`.

*Joint proof · 30 minutes.* One presenter does Example 37.3. A second proves Lemma 37.4 with $`R(m)` on the board. A third proves Corollary 37.5 and Theorem 37.9, steps 1–3.

*Review · 20 minutes.* Discuss Example 37.7 and parallel or (Definition 37.10, Exercise 37.3). Spend five minutes walking through the map in §37.6.

*Facilitator’s hint.* Every conclusion about evaluation passes through either soundness or adequacy. At each step, name the theorem used.

# Solutions and Further Reading
%%%
tag := "ch37-s10"
number := false
%%%

*37.1.* $`\llbracket L\ \overline{3}\rrbracket=a(3)(3)=6`. The three premises hold: the term is closed, its type is Nat, and the meaning 6 is a number. Hence $`L\ \overline{3}\Downarrow\overline{6}`.

*37.2.* $`\llbracket\mathsf{pred}\ \overline{0}\rrbracket=\bot`, so the meaning is $`a(0)(\bot)=\bot`. Soundness, not adequacy, shows there is no evaluation: an evaluation would end in some $`\overline{n}`, and soundness would then force the meaning $`n\neq\bot`. In an attempted derivation, no rule concludes $`\mathsf{pred}\ \overline{0}\Downarrow v`.

*37.3.* Monotonicity: each defined case is preserved when a $`\bot` argument is raised. The two meanings differ at $`(\bot,\mathrm{tt})`: sequential or gives $`\bot`, while $`\mathrm{por}` gives $`\mathrm{tt}`.

*37.4.* Use $`Q(n)\coloneqq\forall u,\ u\Downarrow\overline{n}\Rightarrow A\ u\ \overline{0}\Downarrow\overline{n}`, with B-Fix, B-IszeroSucc, B-PredSucc, and B-Succ in the step. Semantically, $`\llbracket A\ u\ \overline{0}\rrbracket=\llbracket u\rrbracket`, and Corollary 37.5 gives both directions at once.

*Further reading.* G. D. Plotkin, “LCF considered as a programming language”, _Theoretical Computer Science_ 5 (1977). The Cambridge _Denotational Semantics_ notes, Chapter 6 (denotational semantics and soundness for PCF) and Chapters 7–8 (computational adequacy and full abstraction). Glynn Winskel, _The Formal Semantics of Programming Languages_, Chapter 11 (higher-order typed languages; general domain theory is in Chapter 8); Thomas Streicher, _Domain-Theoretic Foundations of Functional Programming_ (World Scientific, 2006), Chapters 4–6 (Chapter 4 on computational adequacy, Chapter 5 on Milner’s context lemma, and Chapter 6 on the full abstraction problem for PCF).

# Sources and Formalization
%%%
tag := "ch37-notes"
number := false
%%%

Theorem 37.1 is Theorem 31 of the Cambridge _Denotational Semantics_ notes, 2025–26. The addition term is this book’s own. [Cambridge notes](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *Theorem 37.1 (Computational adequacy).* Restated from Theorems 35.2 and 36.7; see [Chapter 36 notes](chapter-36/index.html#ch36-notes). Paper proof only ([§37.2](chapter-37/index.html#ch37-s2)).
* *Lemma 37.4 (Meaning of the addition term).* Formulated in this book. Paper proof only ([§37.2](chapter-37/index.html#ch37-s2)).
* *Corollary 37.5 (Equal meanings at type Nat).* Formulated in this book from Theorem 34.11 and Theorem 37.1. Paper proof only ([§37.3](chapter-37/index.html#ch37-s3)).
* *Theorem 37.9 (Denotational equality implies contextual equivalence).* Source: Cambridge notes, chapter 6. Paper proof only ([§37.4](chapter-37/index.html#ch37-s4)).
* *Theorem 37.11 (PCF’s model is not fully abstract).* Source: Plotkin (1977). Paper proof only (external, no proof in this book; see [§37.5](chapter-37/index.html#ch37-s5)).

No Lean module covers this chapter yet; all five numbered results are proved on paper.
