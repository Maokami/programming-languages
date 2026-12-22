import PLBook.Disclosure
import PLBook.Lambda.Subtyping

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Subtyping and Variance" =>
%%%
tag := "ch24"
file := "chapter-24"
%%%

:::chapterGuide
*In this chapter.* Introduce records, `Top`, the subtype relation $`S<:T`, and subsumption (`T-Sub`); determine the variance of functions, records, and references; prove preservation and progress under subsumption; and show soundness and completeness of algorithmic subtyping.

*Limit of Chapters 17–23.* In Chapters 17–23 a term has the type its form dictates and `T-App` demands _equal_ types, so a function that reads only field $`x` rejects a record that also has a field $`y`.

*Next.* [Chapter 25](chapter-25/index.html) shows why $`\mathsf{Ref}\ T` must be invariant; [Chapter 26](chapter-26/index.html) adds explicit universal and existential quantification; [Chapter 29](chapter-29/index.html) places subsumption in the Part 2 safety picture.
:::

We return to C.2–C.3 without products or sums and add records, Top, and T-Sub as a standalone extension (C.5′, Row 6). Let-generalization and mutable stores are outside this calculus; references appear as a preview of variance. Lean 4 checks one of eight results, algorithmic subtyping equivalence. The term safety argument stays on paper.

*Lean 4* · [Subtyping.lean](lean/Subtyping.html) (1 of 8 numbered lemmas/theorems checked in Lean: Theorem 24.20, including `SubA.refl`, `SubA.trans`, and equivalence with declarative subtyping for base types, `Top`, arrows, and distinct-label records; see [Sources and Formalization](chapter-24/index.html#ch24-notes)).

# Motivation: typing is stricter than evaluation
%%%
tag := "ch24-s1"
%%%

Let $`f=\lambda r{:}\{x{:}\mathsf{Nat}\}.\,\mathsf{succ}\ (r.x)`. The function reads one field. Apply it to a record with two fields:

$$`f\ \{x{=}0,\ y{=}\mathsf{true}\}\ \to\ \mathsf{succ}\ (\{x{=}0,\ y{=}\mathsf{true}\}.x)\ \to\ \mathsf{succ}\ 0.`

The run never gets stuck. Yet the typing rules of [Chapter 19](chapter-19/index.html) reject the term: T-App needs the argument type $`\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}` to be _identical_ to the domain $`\{x{:}\mathsf{Nat}\}`. The type system is stricter than the run requires.

The repair rests on one principle, the *principle of safe substitution*: $`S` is a _subtype_ of $`T`, written $`S<:T`, when a value of type $`S` may be used in every place that expects a value of type $`T` without a run getting stuck. We implement the principle with two ingredients: a relation $`S<:T` between types, defined by rules, and a single new typing rule, _subsumption_, that lets a term of type $`S` be used at type $`T`.

Engineers know both sides of this principle. A C struct whose prefix matches another struct, or an object implementing an interface, is used where the smaller description is expected. The dangerous side is just as familiar: Java treats arrays covariantly ($`\mathtt{String[]}` is accepted where $`\mathtt{Object[]}` is expected) and must therefore check every array store at run time. §24.6 explains exactly why that check is needed.

# Records, the subtype relation and subsumption
%%%
tag := "ch24-s2"
%%%

The language of this chapter extends Booleans, numbers, functions and Unit (cards [C.2](lambda-card/index.html#lambda-c2)–[C.3](lambda-card/index.html#lambda-c3)) with records and a greatest type $`\mathsf{Top}` ([C.5′](lambda-card/index.html#lambda-c5p)). Products and sums of [Chapter 20](chapter-20/index.html) are left out to keep the case analyses short; Exercise 24.6 adds them back.

*Definition 24.1 (Syntax of records and Top).*

$$`T ::= \cdots\mid\mathsf{Top}\mid\{\ell_i{:}T_i\}^{i\in 1..n}\qquad t ::= \cdots\mid\{\ell_i{=}t_i\}^{i\in 1..n}\mid t.\ell\qquad v ::= \cdots\mid\{\ell_i{=}v_i\}^{i\in 1..n}`

The _labels_ $`\ell,k` range over a countable set disjoint from variables; the labels of one record are pairwise distinct, and $`n=0` is allowed (the empty record $`\{\}` of type $`\{\}`). We write $`\ell` rather than $`l`, because $`l` ranges over locations from [Chapter 25](chapter-25/index.html). A record type is a syntax tree, so $`\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}\neq\{y{:}\mathsf{Bool},x{:}\mathsf{Nat}\}` as types; subtyping will relate them in both directions. Record braces with $`=` or $`:` are distinct from the pair $`\{t_1,t_2\}` of Chapter 20.

*Definition 24.2 (Evaluation of records).* Fields are evaluated from left to right:

$$`\frac{}{\{\ell_i{=}v_i\}^{i\in1..n}.\ell_j\to v_j}\;\textsf{E-ProjRcd}\qquad\frac{t_1\to t_1'}{t_1.\ell\to t_1'.\ell}\;\textsf{E-Proj}`

$$`\frac{t_j\to t_j'}{\{\ell_i{=}v_i\}^{i\in1..j-1},\ell_j{=}t_j,\{\ell_k{=}t_k\}^{k\in j+1..n}\ \to\ \{\ell_i{=}v_i\}^{i\in1..j-1},\ell_j{=}t_j',\{\ell_k{=}t_k\}^{k\in j+1..n}}\;\textsf{E-Rcd}`

(the outer braces of the record are part of both sides of E-Rcd). E-ProjRcd applies only when $`\ell_j` is one of the labels.

*Example 24.3.* $`\{x{=}\mathsf{pred}\ (\mathsf{succ}\ 0),\,y{=}\mathsf{true}\}.y\to\{x{=}0,\,y{=}\mathsf{true}\}.y\to\mathsf{true}` by E-Proj (premise E-Rcd with E-PredSucc) and then E-ProjRcd. The term $`\{x{=}0\}.y` is stuck: it is a normal form and not a value.

*Definition 24.4 (Typing of records).*

$$`\frac{\Gamma\vdash t_i:T_i\ \text{for each }i\in1..n}{\Gamma\vdash\{\ell_i{=}t_i\}^{i\in1..n}:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{T-Rcd}\qquad\frac{\Gamma\vdash t_1:\{\ell_i{:}T_i\}^{i\in1..n}}{\Gamma\vdash t_1.\ell_j:T_j}\;\textsf{T-Proj}`

_Convention on binders and fresh names._ The only binder in this chapter is the abstraction. As in C.3, $`\Gamma,x{:}T` is formed only when $`x\notin\mathrm{dom}(\Gamma)`, and a parameter is renamed when needed. No rule of this chapter introduces fresh type variables. Should subtyping be combined with the constraint generation of [Chapter 22](chapter-22/index.html), the convention adopted there applies verbatim: a _fresh_ type variable is one that has not been used anywhere in the whole generation run (not merely absent from the current premise), and the sets of variables generated by different premises of one rule must be pairwise disjoint.

*Definition 24.5 (Subtyping).* The judgment $`S<:T` (read "$`S` is a subtype of $`T`") is the inductively defined relation given by the rules below; it holds exactly when it has a finite derivation.

$$`\frac{}{S<:S}\;\textsf{S-Refl}\qquad\frac{S<:U\quad U<:T}{S<:T}\;\textsf{S-Trans}\qquad\frac{}{S<:\mathsf{Top}}\;\textsf{S-Top}\qquad\frac{T_1<:S_1\quad S_2<:T_2}{S_1\to S_2<:T_1\to T_2}\;\textsf{S-Arrow}`

$$`\frac{}{\{\ell_i{:}T_i\}^{i\in1..n+k}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdWidth}\qquad\frac{S_i<:T_i\ \text{for each }i}{\{\ell_i{:}S_i\}^{i\in1..n}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdDepth}`

$$`\frac{\{k_j{:}S_j\}^{j\in1..n}\ \text{is a permutation of}\ \{\ell_i{:}T_i\}^{i\in1..n}}{\{k_j{:}S_j\}^{j\in1..n}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdPerm}`

Width forgets fields at the end, depth refines field types, permutation reorders. With S-Trans, together they let a record type forget any fields and refine the rest.

*Definition 24.6 (Typing with subsumption).* The typing judgment $`\Gamma\vdash t:T` of this chapter is given by the rules of C.2–C.3, T-Rcd, T-Proj and

$$`\frac{\Gamma\vdash t:S\quad S<:T}{\Gamma\vdash t:T}\;\textsf{T-Sub}`

*Example 24.7.* Write $`R_2=\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}` and $`R_1=\{x{:}\mathsf{Nat}\}`. T-Rcd gives $`\vdash\{x{=}0,y{=}\mathsf{true}\}:R_2`, S-RcdWidth gives $`R_2<:R_1`, T-Sub gives $`\vdash\{x{=}0,y{=}\mathsf{true}\}:R_1`, and T-App with $`\vdash f:R_1\to\mathsf{Nat}` gives $`\vdash f\ \{x{=}0,y{=}\mathsf{true}\}:\mathsf{Nat}`. Alternatively, S-Arrow with $`R_2<:R_1` and $`\mathsf{Nat}<:\mathsf{Nat}` gives $`R_1\to\mathsf{Nat}<:R_2\to\mathsf{Nat}`, so T-Sub may be applied to $`f` instead of the argument. Both derivations end at the same judgment.

# Variance
%%%
tag := "ch24-s3"
%%%

*Definition 24.8 (Variance).* Let $`C[\,\cdot\,]` be a type with one marked position. The position is _covariant_ if $`S<:T` implies $`C[S]<:C[T]`, _contravariant_ if $`S<:T` implies $`C[T]<:C[S]`, and _invariant_ if a sound system may relate $`C[S]` and $`C[T]` only when $`S` and $`T` are mutual subtypes.

S-Arrow makes the codomain covariant and the domain contravariant. Read it as a contract: a function of type $`T_1\to T_2` is promised arguments of type $`T_1` and must deliver $`T_2`. A function that accepts _more_ ($`T_1<:S_1`) and delivers _less_ ($`S_2<:T_2`) honours that contract.

*Example 24.9 (A covariant domain is unsound).* Suppose we replaced the first premise of S-Arrow by $`S_1<:T_1`. Let $`g=\lambda r{:}\{x{:}\mathsf{Nat}\}.r.x`, so $`\vdash g:\{x{:}\mathsf{Nat}\}\to\mathsf{Nat}`. Since $`\{x{:}\mathsf{Nat}\}<:\{\}` by S-RcdWidth, the modified rule would give $`\{x{:}\mathsf{Nat}\}\to\mathsf{Nat}<:\{\}\to\mathsf{Nat}`, hence $`\vdash g\ \{\}:\mathsf{Nat}` by T-Sub and T-App. But $`g\ \{\}\to\{\}.x`, which is stuck. Progress would fail.

*Table 24.A (Variance of the type constructors).*

:::table +header
*
  * Constructor
  * Position
  * Variance
  * Rule
  * Reason
*
  * $`T_1\to T_2`
  * domain $`T_1`
  * contravariant
  * S-Arrow
  * the function is _given_ a $`T_1` (input)
*
  * $`T_1\to T_2`
  * codomain $`T_2`
  * covariant
  * S-Arrow
  * the function _gives_ a $`T_2` (output)
*
  * $`\{\ell_i{:}T_i\}`
  * field type
  * covariant
  * S-RcdDepth
  * fields are only read
*
  * $`\{\ell_i{:}T_i\}`
  * set of fields
  * more fields = smaller
  * S-RcdWidth
  * extra fields are never read
*
  * $`T_1\times T_2`, $`T_1+T_2`
  * both
  * covariant
  * Exercise 24.6
  * components are only read
*
  * $`\mathsf{Ref}\ T`
  * contents
  * *invariant*
  * §24.6
  * the cell is read _and_ written
*
  * $`\mathsf{Source}\ T` / $`\mathsf{Sink}\ T`
  * contents
  * covariant / contravariant
  * Definition 24.18
  * read-only / write-only capability
:::

The rule of thumb: positions that produce values are covariant, positions that consume values are contravariant, and positions that do both are invariant.

# Inversion, canonical forms and substitution
%%%
tag := "ch24-s4"
%%%

Type `{x = 0, y = true}` directly with T-Rcd to obtain `{x: Nat, y: Bool}`. A second layer, T-Sub with record width subtyping, gives the same term type `{x: Nat}`. To recover the field typings, follow the derivation through the subsumption layer to the rule that actually typed the record.

*Proof strategy.* In Chapters 17–20 each term form was the conclusion of exactly one typing rule, so inversion was a one-line case split. T-Sub breaks this: its conclusion has _any_ term form. Likewise S-Refl and S-Trans conclude any pair of types. Inversion must therefore be proved by induction on derivations, and the transitivity case is the heart of each proof. As in [Chapter 3](chapter-03/index.html), the induction property must quantify over the parts we do not know yet (here $`T_1,T_2`), because in the S-Trans case the hypothesis is applied to the _intermediate_ type $`U`, about which nothing is known in advance.

*Lemma 24.10 (Inversion of subtyping).*

* (a) If $`S<:T_1\to T_2`, then $`S=S_1\to S_2` with $`T_1<:S_1` and $`S_2<:T_2`.
* (b) If $`S<:\{\ell_i{:}T_i\}^{i\in1..n}`, then $`S=\{k_j{:}S_j\}^{j\in1..m}`, every $`\ell_i` equals some $`k_j`, and $`S_j<:T_i` whenever $`k_j=\ell_i`.
* (c) If $`S<:B` for $`B\in\{\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}\}`, then $`S=B`.

*Proof of (a).* By induction on a derivation $`D` of $`S<:T`, with $`P(D)\coloneqq\forall T_1,T_2,\ T=T_1\to T_2\Rightarrow\exists S_1,S_2,\ S=S_1\to S_2\wedge T_1<:S_1\wedge S_2<:T_2`.

1. _S-Refl._ $`S=T_1\to T_2`; take $`S_1=T_1`, $`S_2=T_2` and use S-Refl twice.
2. _S-Arrow._ The premises are exactly the claim.
3. _S-Top, S-RcdWidth, S-RcdDepth, S-RcdPerm._ The conclusion's right side is $`\mathsf{Top}` or a record type, never an arrow; $`P(D)` holds vacuously.
4. _S-Trans._ Premises $`D_1:S<:U` and $`D_2:U<:T_1\to T_2`. By $`P(D_2)`, $`U=U_1\to U_2` with $`T_1<:U_1` and $`U_2<:T_2`.
5. Now $`U` is an arrow, so $`P(D_1)` applies with $`U_1,U_2`: $`S=S_1\to S_2` with $`U_1<:S_1` and $`S_2<:U_2`.
6. S-Trans gives $`T_1<:S_1` (from $`T_1<:U_1<:S_1`) and $`S_2<:T_2` (from $`S_2<:U_2<:T_2`). $`\square`

*Proof of (b) and (c).* The same induction. In (b), S-Refl and S-RcdPerm preserve the set of labels with identical field types (using S-Refl), S-RcdWidth keeps the leading $`n` labels with identical types, and S-RcdDepth keeps the same labels and supplies $`S_i<:T_i` directly; in the S-Trans case the label inclusions compose and field subtypings are chained with S-Trans (since labels in one record are pairwise distinct, matching $`k_j=\ell_i` uniquely identifies the intermediate field). In (c), S-Refl gives $`S=B`, no other rule except S-Trans concludes with $`B` on the right, and in the S-Trans case the hypothesis for $`D_2` gives $`U=B`, then the hypothesis for $`D_1` gives $`S=B`. Note that (c) fails for $`\mathsf{Top}`: every type is a subtype of $`\mathsf{Top}`. $`\square`

*Lemma 24.11 (Inversion of typing).*

* (a) If $`\Gamma\vdash\lambda x{:}S_1.s_2:T_1\to T_2` and $`x\notin\mathrm{dom}(\Gamma)`, then $`T_1<:S_1` and $`\Gamma,x{:}S_1\vdash s_2:T_2`.
* (b) If $`\Gamma\vdash\{k_j{=}t_j\}^{j\in1..m}:\{\ell_i{:}T_i\}^{i\in1..n}`, then every $`\ell_i` equals some $`k_j`, and $`\Gamma\vdash t_j:T_i` whenever $`k_j=\ell_i`.

*Proof of (a).* Induction on the typing derivation $`D`, with the claim quantified over $`T_1,T_2`.

1. _T-Abs._ Then $`T_1=S_1` and the premise is $`\Gamma,x{:}S_1\vdash s_2:T_2`; use S-Refl.
2. _T-Sub._ Premises $`\Gamma\vdash\lambda x{:}S_1.s_2:U` and $`U<:T_1\to T_2`. Lemma 24.10(a) gives $`U=U_1\to U_2` with $`T_1<:U_1` and $`U_2<:T_2`.
3. The induction hypothesis for the first premise gives $`U_1<:S_1` and $`\Gamma,x{:}S_1\vdash s_2:U_2`.
4. S-Trans gives $`T_1<:S_1`; T-Sub gives $`\Gamma,x{:}S_1\vdash s_2:T_2`.
5. No other rule concludes with an abstraction. $`\square`

*Proof of (b).* The same pattern: in the T-Rcd case the labels coincide and each field already has the exact required type from the premises of T-Rcd, and in the T-Sub case Lemma 24.10(b), the induction hypothesis, and T-Sub on each field yield the claim. $`\square`

*Lemma 24.12 (Canonical forms).* Let $`v` be a closed value.

* (a) If $`\vdash v:T_1\to T_2`, then $`v=\lambda x{:}S_1.t_2` for some $`x,S_1,t_2`.
* (b) If $`\vdash v:\{\ell_i{:}T_i\}^{i\in1..n}`, then $`v=\{k_j{=}v_j\}^{j\in1..m}` and every $`\ell_i` is some $`k_j`.
* (c) If $`\vdash v:\mathsf{Bool}`, then $`v\in\{\mathsf{true},\mathsf{false}\}`; if $`\vdash v:\mathsf{Nat}`, then $`v` is a numeric value; if $`\vdash v:\mathsf{Unit}`, then $`v=\mathsf{unit}`.

*Proof.* Induction on the typing derivation. A derivation for a value ends with a rule for its form (T-True, T-False, T-Zero, T-Succ, T-Abs, T-Unit, T-Rcd) or with T-Sub. The rules for forms give Bool, Nat, an arrow, Unit or a record type; compare with the claimed type. In the T-Sub case the premise has some type $`U<:T`; Lemma 24.10 shows $`U` has the same outermost shape as $`T` (an arrow, a record type with at least the labels of $`T`, or $`T` itself), and the induction hypothesis applies. In (a) the parameter type $`S_1` need not equal $`T_1`; only $`T_1<:S_1` holds. No clause is stated for $`\mathsf{Top}`, because every value has type $`\mathsf{Top}`. $`\square`

*Lemma 24.13 (Weakening and substitution).*

* (a) If $`\Gamma\vdash t:T` and $`y\notin\mathrm{dom}(\Gamma)`, then $`\Gamma,y{:}S\vdash t:T`.
* (b) If $`\Gamma,x{:}S\vdash t:T` and $`\Gamma\vdash s:S`, then $`\Gamma\vdash[x\mapsto s]t:T`.

*Proof.* The inductions of [Chapter 18](chapter-18/index.html#ch18-s3) (weakening Lemma 18.9 and substitution Theorem 18.11), with three new cases. T-Rcd and T-Proj: apply the hypothesis to each premise and the same rule. T-Sub: apply the hypothesis to the typing premise and reuse the subtyping premise unchanged, since $`S<:T` does not mention the context. $`\square`

# Preservation and progress
%%%
tag := "ch24-s5"
%%%

*Theorem 24.14 (Preservation).* For all $`\Gamma,t,t',T`: if $`\Gamma\vdash t:T` and $`t\to t'`, then $`\Gamma\vdash t':T`.

*Theorem 24.15 (Progress).* For all $`t,T`: if $`\vdash t:T`, then $`t` is a value or $`t\to t'` for some $`t'`.

*Proof strategy.* [Chapter 19](chapter-19/index.html) could proceed by cases on the term, because each form had one typing rule. Here we induct on the _typing derivation_: T-Sub then becomes an ordinary case whose hypothesis is about the same term at the smaller type $`S`. The delicate cases are the computation rules E-AppAbs and E-ProjRcd, where the type of the redex was possibly obtained by subsumption; Lemma 24.11 recovers the information that subsumption hid.

*Proof of Theorem 24.14.* Induction on $`D:\Gamma\vdash t:T`, with $`P(D)\coloneqq\forall t',\ t\to t'\Rightarrow\Gamma\vdash t':T`.

1. _T-Var, T-Abs, T-True, T-False, T-Zero, T-Unit._ No evaluation rule applies to a variable or a value; $`P(D)` holds vacuously. The cases T-If, T-Succ, T-Pred, T-IsZero are as in [Chapter 17](chapter-17/index.html).
2. _T-Sub._ Premises $`D_1:\Gamma\vdash t:S` and $`S<:T`. If $`t\to t'`, then $`P(D_1)` gives $`\Gamma\vdash t':S`, and T-Sub gives $`\Gamma\vdash t':T`.
3. _T-App, congruence steps._ $`t=t_1\,t_2` with $`\Gamma\vdash t_1:T_{11}\to T_{12}`, $`\Gamma\vdash t_2:T_{11}`. For E-App1 or E-App2, apply the hypothesis to the stepping subterm and T-App again.
4. _T-App, E-AppAbs._ $`t_1=\lambda x{:}S_{11}.t_{12}`, $`t_2=v_2`, $`t'=[x\mapsto v_2]t_{12}`. By Lemma 24.11(a), $`T_{11}<:S_{11}` and $`\Gamma,x{:}S_{11}\vdash t_{12}:T_{12}`.
5. T-Sub on $`\Gamma\vdash v_2:T_{11}` and $`T_{11}<:S_{11}` gives $`\Gamma\vdash v_2:S_{11}`. Lemma 24.13(b) gives $`\Gamma\vdash[x\mapsto v_2]t_{12}:T_{12}`. _This is the step where contravariance pays off:_ the argument was typed at the domain $`T_{11}` of the _expected_ arrow, but the body expects $`S_{11}`, and $`T_{11}<:S_{11}` bridges the gap.
6. _T-Rcd, E-Rcd._ Apply the hypothesis to the stepping field and T-Rcd again.
7. _T-Proj, E-Proj._ Apply the hypothesis to $`t_1` and T-Proj again.
8. _T-Proj, E-ProjRcd._ $`t=\{k_j{=}v_j\}^{j\in1..m}.\ell_i` with $`\Gamma\vdash\{k_j{=}v_j\}:\{\ell_p{:}T_p\}^{p\in1..n}` and $`T=T_i`, and $`t'=v_j` where $`k_j=\ell_i`. Lemma 24.11(b) gives $`\Gamma\vdash v_j:T_i`. $`\square`

*Proof of Theorem 24.15.* Induction on $`D:\Gamma\vdash t:T`, with $`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow(t\text{ is a value}\vee\exists t',\ t\to t')`, exactly as in Chapter 19.

1. _T-Var._ The empty context binds nothing; vacuous. _Value rules._ $`t` is a value.
2. _T-Sub._ The premise has the same term and context; the hypothesis is the claim.
3. _T-App._ If $`t_1` steps, E-App1. If $`t_1` is a value and $`t_2` steps, E-App2. If both are values, Lemma 24.12(a) makes $`t_1` an abstraction, and E-AppAbs applies.
4. _T-Rcd._ If every field is a value, $`t` is a value. Otherwise let $`t_j` be the leftmost non-value field; its hypothesis gives a step, and E-Rcd applies.
5. _T-Proj._ $`t=t_1.\ell_i` with $`\vdash t_1:\{\ell_p{:}T_p\}`. If $`t_1` steps, E-Proj. Otherwise $`t_1` is a value, Lemma 24.12(b) gives $`t_1=\{k_j{=}v_j\}` with $`\ell_i` among the $`k_j`, and E-ProjRcd applies.
6. Boolean and numeric cases are as in Chapter 17, using Lemma 24.12(c). $`\square`

Theorems 24.14–24.15 and Lemma 24.12 form *Row 6 · Subtyping and records · Chapter 24* of the safety table ([C.8](lambda-card/index.html#lambda-c8)), a standalone extension adding `Top`, records, and subsumption (T-Sub).

# References: invariance and the read/write split
%%%
tag := "ch24-s6"
%%%

[Chapter 25](chapter-25/index.html) adds cells: $`\mathsf{ref}\ t`, $`{!}t`, $`t_1\mathrel{:=}t_2` and the type $`\mathsf{Ref}\ T` (card [C.6](lambda-card/index.html#lambda-c6)). Which subtyping rule should $`\mathsf{Ref}` get? Both directions fail.

*Example 24.16 (Covariant Ref is unsound).* Suppose $`S<:T` implied $`\mathsf{Ref}\ S<:\mathsf{Ref}\ T`. Let $`w=\lambda q{:}\mathsf{Ref}\ \{x{:}\mathsf{Nat}\}.\,q\mathrel{:=}\{x{=}0\}` and

$$`t=(\lambda r{:}\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}.\ (w\ r;\ ({!}r).y))\ (\mathsf{ref}\ \{x{=}0,y{=}0\}).`

Under the covariant rule $`\vdash t:\mathsf{Nat}`: the call $`w\ r` uses T-Sub with $`\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}<:\mathsf{Ref}\ \{x{:}\mathsf{Nat}\}`. The run allocates a cell $`l`, writes $`\{x{=}0\}` into it through $`w`, and reaches $`\{x{=}0\}.y`, which is stuck. The write went through the _wider_ view.

*Example 24.17 (Contravariant Ref is unsound).* Suppose instead $`S<:T` implied $`\mathsf{Ref}\ T<:\mathsf{Ref}\ S`. Then $`\mathsf{Ref}\ \{x{:}\mathsf{Nat}\}<:\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}`, and $`(\lambda q{:}\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}.({!}q).y)\ (\mathsf{ref}\ \{x{=}0\})` has type Nat but reaches $`\{x{=}0\}.y`. The _read_ went through the narrower cell.

So a cell, which is both read and written, must be invariant: Chapter 25 gives $`\mathsf{Ref}` only the rule $`\mathsf{Ref}\ S<:\mathsf{Ref}\ T` when $`S<:T` and $`T<:S` (TAPL's S-Ref). Java's covariant arrays are Example 24.16 with the stuck state replaced by a run-time exception.

*Definition 24.18 (Read and write capabilities, preview).* Split the cell's two capabilities into types $`\mathsf{Source}\ T` (may only be read) and $`\mathsf{Sink}\ T` (may only be written):

$$`\frac{S<:T}{\mathsf{Source}\ S<:\mathsf{Source}\ T}\;\textsf{S-Source}\qquad\frac{T<:S}{\mathsf{Sink}\ S<:\mathsf{Sink}\ T}\;\textsf{S-Sink}\qquad\frac{}{\mathsf{Ref}\ T<:\mathsf{Source}\ T}\qquad\frac{}{\mathsf{Ref}\ T<:\mathsf{Sink}\ T}`

with $`{!}` typed at $`\mathsf{Source}\ T` and $`\mathrel{:=}` at $`\mathsf{Sink}\ T`. Each capability alone obeys the rule of thumb of Table 24.A. The safety proof for this extension belongs to Chapter 25 and is not given here.

# Algorithmic subtyping
%%%
tag := "ch24-s7"
%%%

Definition 24.5 is _declarative_: it says which pairs are related but not how to check one. To decide $`S<:T` bottom-up we would have to guess the intermediate type $`U` of S-Trans, and S-Refl and T-Sub apply to any goal.

*Table 24.B (Declarative vs. algorithmic subtyping).*

:::table +header
*
  * Aspect
  * Declarative (Def. 24.5, 24.6)
  * Algorithmic (Def. 24.19, 24.21)
*
  * Purpose
  * specification; easy to extend and reason about
  * decision procedure; a recursive checker
*
  * Reflexivity, transitivity
  * rules S-Refl, S-Trans
  * admissible properties (proved)
*
  * Records
  * three rules (width, depth, permutation)
  * one rule SA-Rcd
*
  * Where subsumption happens
  * anywhere (T-Sub)
  * only at application (TA-App)
*
  * Syntax-directed
  * no
  * yes: one rule per pair of outermost shapes / term form
*
  * Result of typing
  * some type
  * the minimal type
:::

*Definition 24.19 (Algorithmic subtyping).* The judgment $`\vdash_{\mathrm a}S<:T` is given by

$$`\frac{}{\vdash_{\mathrm a}S<:\mathsf{Top}}\;\textsf{SA-Top}\qquad\frac{B\in\{\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}\}}{\vdash_{\mathrm a}B<:B}\;\textsf{SA-Base}\qquad\frac{\vdash_{\mathrm a}T_1<:S_1\quad\vdash_{\mathrm a}S_2<:T_2}{\vdash_{\mathrm a}S_1\to S_2<:T_1\to T_2}\;\textsf{SA-Arrow}`

$$`\frac{\{\ell_i\}^{i\in1..n}\subseteq\{k_j\}^{j\in1..m}\qquad k_j=\ell_i\ \Rightarrow\ \vdash_{\mathrm a}S_j<:T_i}{\vdash_{\mathrm a}\{k_j{:}S_j\}^{j\in1..m}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{SA-Rcd}`

Every premise compares strictly smaller types, so reading the rules as a recursive function $`\mathit{subtype}(S,T)` yields a terminating checker (measure: size of $`S` plus size of $`T`). When $`T=\mathsf{Top}` the checker answers yes before looking at $`S`.

*Theorem 24.20 (Soundness and completeness of algorithmic subtyping).* For types whose records have pairwise distinct labels, $`S<:T` if and only if $`\vdash_{\mathrm a}S<:T`.

For a first pass through the proof, follow transitivity through one matching record field. Its intermediate type is smaller than the middle record type, so the induction hypothesis composes the two field comparisons. The same reasoning recurs across fields and in the arrow case, where the argument comparisons run in reverse order. From declarative to algorithmic subtyping, algorithmic transitivity handles S-Trans, and in the reverse direction record permutation, width, and depth reconstruct SA-Rcd.

:::disclosure
Further reading · Cases for algorithmic subtyping equivalence

*Proof.*

1. ($`\Leftarrow`) Induction on the algorithmic derivation. SA-Top, SA-Base, SA-Arrow are instances of S-Top, S-Refl, S-Arrow. For SA-Rcd, since labels of $`\{k_j{:}S_j\}` and $`\{\ell_i{:}T_i\}` are pairwise distinct and every $`\ell_i` occurs among the $`k_j`, apply S-RcdPerm to pull the matching fields $`\ell_1,\ldots,\ell_n` to the front in order, S-RcdWidth to drop the trailing fields, and S-RcdDepth to refine each $`S_j` to $`T_i`, glued by S-Trans.
2. ($`\Rightarrow`) Induction on the declarative derivation. Each rule except S-Refl and S-Trans is an instance of SA-Rcd, SA-Arrow or SA-Top, given the hypotheses (for S-RcdWidth and S-RcdPerm, each field uses reflexivity from step 3).
3. _Reflexivity:_ $`\vdash_{\mathrm a}S<:S` for every $`S`, by structural induction on $`S` (Exercise 24.4).
4. _Transitivity (the hard step):_ if $`\vdash_{\mathrm a}S<:U` and $`\vdash_{\mathrm a}U<:T` then $`\vdash_{\mathrm a}S<:T`. Induct on the size of the middle type $`U` (strong induction) and split on $`T` and $`U`: if $`T=\mathsf{Top}`, conclude by SA-Top; otherwise $`U` and $`T` have the same outer shape and so do $`S` and $`U`. The arrow case uses the hypothesis at $`U_1` on $`T_1<:U_1<:S_1` (_in reversed order_) and at $`U_2` on $`S_2<:U_2<:T_2`; the record case composes label inclusions and applies the hypothesis to each intermediate field type (Exercise 24.5). $`\square`
:::

:::disclosure
Lean 4 · `Subtyping.lean`

Checked in Lean for the full type language of this chapter (base types, `Top`, arrows, and records; soundness of `SubA` requires distinct record labels, matching Definition 24.1):

```signature
theorem PLBook.Lambda.Subtyping.SubA.refl
    (S : PLBook.Lambda.Subtyping.Ty) :
    PLBook.Lambda.Subtyping.SubA S S
```

```signature
theorem PLBook.Lambda.Subtyping.SubA.trans
    {S U T : PLBook.Lambda.Subtyping.Ty}
    (hSU : PLBook.Lambda.Subtyping.SubA S U)
    (hUT : PLBook.Lambda.Subtyping.SubA U T) :
    PLBook.Lambda.Subtyping.SubA S T
```

```signature
theorem PLBook.Lambda.Subtyping.sub_to_subA
    {S T : PLBook.Lambda.Subtyping.Ty} :
    PLBook.Lambda.Subtyping.Sub S T →
    PLBook.Lambda.Subtyping.SubA S T
```

```signature
theorem PLBook.Lambda.Subtyping.subA_to_sub
    {S T : PLBook.Lambda.Subtyping.Ty}
    (h : PLBook.Lambda.Subtyping.SubA S T)
    (hS : S.DistinctLabels) (hT : T.DistinctLabels) :
    PLBook.Lambda.Subtyping.Sub S T
```

```signature
theorem PLBook.Lambda.Subtyping.sub_iff_subA
    {S T : PLBook.Lambda.Subtyping.Ty}
    (hS : S.DistinctLabels) (hT : T.DistinctLabels) :
    PLBook.Lambda.Subtyping.Sub S T ↔
    PLBook.Lambda.Subtyping.SubA S T
```

`SubA.trans` proceeds by strong induction on the size of the middle type `U`, matching step 4 above and Exercise 24.5. [View full proof in Subtyping.lean](lean/Subtyping.html#sub_iff_subA)
:::

*Definition 24.21 (Algorithmic typing, if-free fragment).* $`\Gamma\vdash_{\mathrm a}t:T` has the rules of the declarative system without T-Sub, with T-App replaced by

$$`\frac{\Gamma\vdash_{\mathrm a}t_1:T_{11}\to T_{12}\quad\Gamma\vdash_{\mathrm a}t_2:T_2\quad\vdash_{\mathrm a}T_2<:T_{11}}{\Gamma\vdash_{\mathrm a}t_1\,t_2:T_{12}}\;\textsf{TA-App}`

and with the argument premises of T-Succ, T-Pred, T-IsZero checked by $`\vdash_{\mathrm a}T_1<:\mathsf{Nat}` (which by Lemma 24.10(c) means $`T_1=\mathsf{Nat}`). The conditional needs the least common supertype (_join_) of its branch types; Exercise 24.7 defines it.

*Theorem 24.22 (Minimal typing; statement).* In the if-free fragment, (i) if $`\Gamma\vdash_{\mathrm a}t:T` then $`\Gamma\vdash t:T`; (ii) if $`\Gamma\vdash t:T` then $`\Gamma\vdash_{\mathrm a}t:S` for some $`S` with $`S<:T`. _Proof idea:_ (i) by induction, inserting T-Sub before T-App; (ii) by induction on the declarative derivation, where the T-App case uses Lemma 24.10(a) and Theorem 24.20. This chapter gives only this sketch.

# Scope, counterexamples and the bridge onward
%%%
tag := "ch24-s8"
%%%

_What we proved._ Subsumption keeps type safety for functions, records and Top, provided the domain is contravariant (Example 24.9) and cells are invariant (Examples 24.16–24.17). Evaluation never inspects types, so a value has one run whatever type it is viewed at; this is the _inclusion_ reading of subtyping.

*Table 24.C (Two readings of $`S<:T`).*

:::table +header
*
  * Aspect
  * Inclusion (this chapter)
  * Coercion
*
  * Meaning
  * every value of $`S` _is_ a value of $`T`
  * a conversion function $`S\to T` is inserted
*
  * Run-time cost
  * none
  * the conversion (e.g. Nat to Float)
*
  * New obligation
  * none
  * coherence: all derivations insert equal conversions
*
  * Example
  * record width
  * numeric widening
:::

_What we did not prove._ Decidability for the full language with if (needs the join of Exercise 24.7 and meets for arrow domains), subtyping with polymorphism ($`F_{<:}`, for which full subtyping is known to be undecidable; see further reading) and recursive types ([Chapter 21](chapter-21/index.html) types are not related here).

_Bridge._ [Chapter 25](chapter-25/index.html) types cells with store typings and uses exactly the invariance argued here. [Chapter 26](chapter-26/index.html) introduces $`\forall X.T`; bounded quantification $`\forall X{<:}U.T` is mentioned there only as a pointer. [Chapter 29](chapter-29/index.html) collects the safety table rows of Part 2 alongside T-Sub, T-Rcd and T-Proj.

# Exercises
%%%
tag := "ch24-ex"
number := false
%%%

*24.1.* (★) Derive $`\{x{:}\mathsf{Nat}\}\to\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}<:\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}\to\{x{:}\mathsf{Nat}\}`. _Hint:_ one S-Arrow, one S-RcdWidth in each premise.

*24.2.* (★) For $`\mathsf{Source}`, $`\mathsf{Sink}` and $`\mathsf{Ref}` of $`\{x{:}\mathsf{Nat}\}` and $`\{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}`, list all eight non-reflexive pairs related by Definition 24.18 and S-Trans. _Hint:_ check Table 24.A first.

*24.3.* (★★) Write out the full step sequence of Example 24.16 with stores, using the rules of card C.6, and identify the first stuck term. _Hint:_ the sequence $`t_1;t_2` abbreviates an application (C.3).

*24.4.* (★★) Prove reflexivity of $`\vdash_{\mathrm a}`. _Hint:_ structural induction on $`S`; $`\mathsf{Top}` uses SA-Top.

*24.5.* (★★★) Prove transitivity of $`\vdash_{\mathrm a}` (step 4 of Theorem 24.20). _Hint:_ induct on the size of $`U`; explain why SA-Rcd composes label inclusions.

*24.6.* (★★) Add products and sums with covariant rules S-Prod and S-Sum, extend Lemmas 24.10–24.12 and the cases of Theorems 24.14–24.15. _Hint:_ only the E-CaseInl/E-CaseInr cases need Lemma 24.13(b) together with T-Sub.

*24.7.* (★★★) Define the join $`S\vee T` and partial meet $`S\wedge T` by mutual recursion and prove $`S,T<:S\vee T` and that it is least. Then give TA-If. _Hint:_ $`\mathsf{Bool}\vee\mathsf{Nat}=\mathsf{Top}`; for arrows the join needs the meet of the domains, and if that meet does not exist the join is $`\mathsf{Top}`.

::::proofExercise
(a) Prove Lemma 24.10(a) in full, writing the induction property $`P(D)` explicitly and naming every use of S-Trans. (b) Prove the T-App / E-AppAbs case of Theorem 24.14 and point to the exact step where contravariance is used. (c) Complete step 4 of Theorem 24.20 (transitivity of $`\vdash_{\mathrm a}`) by strong induction on the size of $`U`.

:::disclosure
Proof outline

Lemma 24.10(a): quantify $`T_1,T_2` inside $`P(D)` so S-Trans can apply $`P(D_2)` to discover $`U=U_1\to U_2` and then apply $`P(D_1)`. Theorem 24.14 (E-AppAbs): Lemma 24.11(a) gives $`T_{11}<:S_{11}` and $`\Gamma,x{:}S_{11}\vdash t_{12}:T_{12}`; T-Sub lifts $`v_2` from $`T_{11}` to $`S_{11}`; Lemma 24.13(b) substitutes. Theorem 24.20 step 4: split on $`T` and $`U`; arrow reverses the domain order ($`T_1<:U_1<:S_1`); record composes label lookups.
:::
::::

# Reading for the Seminar
%%%
tag := "ch24-seminar"
number := false
%%%

*Definitions · 10 minutes.* Definitions 24.5 and 24.8: write S-Arrow and S-RcdWidth on the board and check Example 24.9 (covariant domain gets stuck) and Examples 24.16–24.17 (covariant and contravariant Ref both get stuck).

*Joint proof · 30 minutes.* Prove Lemma 24.10(a) and Lemma 24.11(a) on the board, then walk through steps 4–5 of Theorem 24.14 to see contravariance bridge $`T_{11}<:S_{11}`. Close with the arrow case of algorithmic transitivity (Theorem 24.20, step 4).

*Proof review · 20 minutes.* Check how S-RcdPerm, S-RcdWidth and S-RcdDepth combine in step 1 of Theorem 24.20, and compare Table 24.B with `Subtyping.lean`. Lemmas 24.12–24.13 and the remaining cases of Theorem 24.15 are self-study.

*Facilitator's hint.* Ask why plain structural induction on the typing derivation works for Theorem 24.14 here even though T-Sub changes the type: T-Sub leaves the term unchanged, so its premise is strictly smaller as a derivation.

# Solutions and Further Reading
%%%
tag := "ch24-sol"
number := false
%%%

*24.1.* Write $`R_2=\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}` and $`R_1=\{x{:}\mathsf{Nat}\}`. S-RcdWidth gives $`R_2<:R_1`; applying S-Arrow with $`R_2<:R_1` in both the contravariant domain and the covariant codomain gives $`R_1\to R_2<:R_2\to R_1`.

*24.2.* Write $`R_2=\{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}` and $`R_1=\{x{:}\mathsf{Nat}\}`, so $`R_2<:R_1`. The eight non-reflexive pairs are: the two variance pairs $`\mathsf{Source}\ R_2<:\mathsf{Source}\ R_1` and $`\mathsf{Sink}\ R_1<:\mathsf{Sink}\ R_2`; the four direct capability injections $`\mathsf{Ref}\ R_1<:\mathsf{Source}\ R_1`, $`\mathsf{Ref}\ R_2<:\mathsf{Source}\ R_2`, $`\mathsf{Ref}\ R_1<:\mathsf{Sink}\ R_1`, and $`\mathsf{Ref}\ R_2<:\mathsf{Sink}\ R_2`; and the two transitive pairs $`\mathsf{Ref}\ R_2<:\mathsf{Source}\ R_1` and $`\mathsf{Ref}\ R_1<:\mathsf{Sink}\ R_2`.

*24.3.* Starting from the empty store $`\varnothing`, `ref {x=0, y=0}` allocates a fresh location $`l` with $`\mu_1=(l\mapsto\{x{=}0,y{=}0\})`; β-reduction substitutes $`l` for $`r`; $`w\ l` updates $`l` to $`\mu_2=(l\mapsto\{x{=}0\})` and returns `unit`; sequencing drops `unit`; $`(!l).y` dereferences $`l` in $`\mu_2` to reach $`\{x{=}0\}.y`, which is stuck.

*24.4.* Structural induction on $`S`: Top uses SA-Top; base types use SA-Base; $`S_1\to S_2` uses SA-Arrow on the two hypotheses; $`\{\ell_i{:}S_i\}` uses SA-Rcd since every label is present and each $`\vdash_{\mathrm a}S_i<:S_i` holds by the hypothesis (see `SubA.refl` in `Subtyping.lean`).

*24.5.* Strong induction on $`\mathrm{size}(U)`: if $`T=\mathsf{Top}`, SA-Top applies directly. Otherwise $`T` determines the shape of $`U` and hence $`S`. Base types are equal; arrows reverse the domain direction ($`T_1<:U_1<:S_1` at $`U_1` with $`\mathrm{size}(U_1)<\mathrm{size}(U)`) and keep the codomain direction ($`S_2<:U_2<:T_2` at $`U_2`); records compose label lookups ($`\ell_i` occurs in $`U` with some type $`U_r` of strictly smaller size, hence occurs in $`S` with $`S_j<:U_r<:T_i`). See `SubA.trans` in `Subtyping.lean`.

*24.6.* S-Prod relates $`S_1\times S_2<:T_1\times T_2` when $`S_1<:T_1` and $`S_2<:T_2`; S-Sum relates $`S_1+S_2<:T_1+T_2` under the same premises. Inversion and canonical forms mirror the arrow/record cases; in preservation, E-Proj1/E-Proj2 use inversion on pairs, while E-CaseInl/E-CaseInr lift the payload with T-Sub before calling Lemma 24.13(b).

*24.7.* Base types join to themselves when equal and to $`\mathsf{Top}` otherwise; $`S\vee\mathsf{Top}=\mathsf{Top}\vee T=\mathsf{Top}`; records join on the intersection of their label sets by joining matching field types; arrows join as $`(S_1\wedge T_1)\to(S_2\vee T_2)` when the meet $`S_1\wedge T_1` exists, and $`\mathsf{Top}` otherwise. TA-If requires $`\vdash_{\mathrm a}T_1<:\mathsf{Bool}` and returns $`T_2\vee T_3`.

*Further reading.* Pierce, _Types and Programming Languages_, Ch. 15 (Subtyping) and Ch. 16 (Metatheory of Subtyping) follow the same route with more constructs, including the join/meet algorithm and the Source/Sink split. Cardelli, _A Semantics of Multiple Inheritance_ (1988), introduced record subtyping in this form. Pierce and Sangiorgi's work on typing and subtyping for mobile processes introduced read/write capability types for channels. Harper's _Practical Foundations for Programming Languages_ treats subtyping together with coercion semantics. Undecidability of full $`F_{<:}` is due to Pierce (1992/1994).

# Sources and Formalization
%%%
tag := "ch24-notes"
number := false
%%%

Pierce, _Types and Programming Languages_, Ch. 15 (subtyping, variance, preservation and progress, Source/Sink) and Ch. 16 (algorithmic subtyping, minimal typing, joins and meets). [Source sections](lambda-card/index.html#lambda-sources)

* *Lemma 24.10.* Corresponds to TAPL Lemma 15.3.1. Paper proof only ([§24.4](chapter-24/index.html#ch24-s4)).
* *Lemma 24.11.* Corresponds to TAPL Lemma 15.3.2. Paper proof only ([§24.4](chapter-24/index.html#ch24-s4)).
* *Lemma 24.12.* Corresponds to TAPL Lemma 15.3.5. Paper proof only ([§24.4](chapter-24/index.html#ch24-s4)).
* *Lemma 24.13.* Corresponds to TAPL Lemma 15.3.6. Paper proof only ([§24.4](chapter-24/index.html#ch24-s4)).
* *Theorem 24.14.* Corresponds to TAPL Theorem 15.3.3. Paper proof only ([§24.5](chapter-24/index.html#ch24-s5)).
* *Theorem 24.15.* Corresponds to TAPL Theorem 15.3.4. Paper proof only ([§24.5](chapter-24/index.html#ch24-s5)).
* *Theorem 24.20.* Corresponds to TAPL §16.1. Checked in Lean for the chapter's type language (base types, `Top`, arrows, and distinct-label records: [`SubA.refl`](lean/Subtyping.html#SubA.refl), [`SubA.trans`](lean/Subtyping.html#SubA.trans), [`sub_to_subA`](lean/Subtyping.html#sub_to_subA), [`subA_to_sub`](lean/Subtyping.html#subA_to_sub), [`sub_iff_subA`](lean/Subtyping.html#sub_iff_subA) · [§24.7](chapter-24/index.html#ch24-s7)).
* *Theorem 24.22.* Corresponds to TAPL §16.2 (statement and proof sketch only). Paper proof only ([§24.7](chapter-24/index.html#ch24-s7)).

Lean module: [PLBook/Lambda/Subtyping.lean](lean/Subtyping.html). Term-level typing and evaluation (Lemmas 24.11–24.13, Theorems 24.14–24.15, 24.22) remain paper proofs.
