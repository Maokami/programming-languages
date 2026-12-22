import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "let-Polymorphism" =>
%%%
tag := "ch23"
file := "chapter-23"
%%%

:::chapterGuide
*In this chapter.* Give a `let`-bound variable a _type scheme_ so that each use may take its own instance, prove that generalization is sound under the generalization condition, and run generalization algorithmically (`CT-LetGen`).

*Limit of Chapters 17–22.* Monomorphic `let` and constraint typing give each variable one type, so `let id = λx. x in {id 0, id true}` is untypable even though it evaluates to `{0, true}`.

*Next.* [Chapter 24](chapter-24/index.html) relates types by subtyping instead of instantiation. [Chapter 25](chapter-25/index.html) shows that with mutable references the generalization condition is not enough and introduces the value restriction.
:::

Section 23.1 adds monomorphic let to the explicitly typed language of Chapters 17–20, including sums, and proves safety (Theorem 23.3, Row 5). Sections 23.2–23.4 use the separate unannotated C.5 inference language with schemes, generalization, and fresh instantiation. That inference language excludes sums, recursive types, and mutable references. All five results listed below are on paper, with zero results verified in Lean 4.

*Lean 4* · Paper proof only (5 results: Theorem 23.3, Lemma 23.8, Theorem 23.9, Theorem 23.10, Example 23.12; see [Sources and Formalization](chapter-23/index.html#ch23-notes)).

# Motivation: one identity, two types
%%%
tag := "ch23-motivation"
number := false
%%%

The identity $`\lambda x.x` has type $`\mathsf{Nat}\to\mathsf{Nat}` and type $`\mathsf{Bool}\to\mathsf{Bool}` ([C.5](lambda-card/index.html#lambda-c5)). The program

$$`\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}`

evaluates to $`\{0,\mathsf{true}\}`. Yet if the context gives $`\mathit{id}` _one_ type, the first component forces its domain to be Nat and the second forces Bool, so the program has no type. The substituted program $`\{(\lambda x.x)\ 0,(\lambda x.x)\ \mathsf{true}\}` does have type $`\mathsf{Nat}\times\mathsf{Bool}`, because the two copies of $`\lambda x.x` are typed separately. A compiler engineer will recognise the trade-off: inlining makes the program typable but duplicates code; we want to type the shared definition once and still use it at two types.

This chapter gives $`\mathit{id}` the _type scheme_ $`\forall X.X\to X`, and lets each occurrence choose its own instance. The real question is _which_ type variables a let may quantify. The answer — never a variable that is free in the context — is the _generalization condition_. §23.3 shows a program that would be typed and then get stuck if we dropped it, and §23.4 shows the analogous danger inside the inference algorithm of [Chapter 22](chapter-22/index.html).

# Let in the typed language
%%%
tag := "ch23-s1"
%%%

We first add a monomorphic let to the typed language of Chapters 17–20 and check that safety survives.

_Example first._ Consider $`\mathsf{let}\ x=\mathsf{pred}\ (\mathsf{succ}\ 0)\ \mathsf{in}\ \{x,\mathsf{iszero}\ x\}`. It reaches a value in three steps.

1. E-Let, with E-PredSucc as premise, gives $`\mathsf{let}\ x=0\ \mathsf{in}\ \{x,\mathsf{iszero}\ x\}`.
2. E-LetV gives $`\{0,\mathsf{iszero}\ 0\}`.
3. E-Pair2, with E-IszeroZero as premise, gives the value $`\{0,\mathsf{true}\}`.

The right-hand side is evaluated once, before it is substituted.

*Definition 23.1 (let: syntax, evaluation, monomorphic typing).* The term $`\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2` binds $`x` in $`t_2` but not in $`t_1`. No let term is a value. Evaluation and typing are given by

$$`\frac{}{\mathsf{let}\ x=v_1\ \mathsf{in}\ t_2\to[x\mapsto v_1]t_2}\;\textsf{E-LetV}\qquad\frac{t_1\to t_1'}{\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2\to\mathsf{let}\ x=t_1'\ \mathsf{in}\ t_2}\;\textsf{E-Let}`

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-Let}`

*Example 23.2 (Typing a monomorphic let).* T-Zero, T-Succ and T-Pred give $`\vdash\mathsf{pred}\ (\mathsf{succ}\ 0):\mathsf{Nat}`. T-Var, T-IsZero and T-Pair give $`x{:}\mathsf{Nat}\vdash\{x,\mathsf{iszero}\ x\}:\mathsf{Nat}\times\mathsf{Bool}`. T-Let gives the whole let the type $`\mathsf{Nat}\times\mathsf{Bool}`.

T-Let is the only rule whose conclusion is a let. So _inversion_: from $`\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2` we obtain some $`T_1` with $`\Gamma\vdash t_1:T_1` and $`\Gamma,x{:}T_1\vdash t_2:T_2`. The weakening and substitution lemmas of [Chapter 18](chapter-18/index.html#ch18-s3) (Lemma 18.9 and Theorem 18.11) gain a T-Let case, handled exactly like their T-Abs case, since let binds $`x` in $`t_2` as an abstraction binds its parameter.

*Theorem 23.3 (Row 5 of the safety table).* In the typed language with let, the safety table of C.8 gains the row:

* _Canonical forms._ No new case: no value is a let term.
* _Progress._ For all $`t,T`: if $`\vdash t:T` by a derivation ending in T-Let, then $`t` steps by E-Let or E-LetV.
* _Preservation._ For all $`\Gamma,t,t',T`: if $`\Gamma\vdash t:T` and $`t\to t'` by E-LetV or E-Let, then $`\Gamma\vdash t':T`.

*Proof strategy.* Progress is by induction on the typing derivation, as in [Chapter 19, Theorem 19.8](chapter-19/index.html#ch19-s3); only the new T-Let case is shown. Preservation is by induction on the evaluation derivation, quantifying $`\Gamma` and $`T` inside the predicate so that the hypothesis for the premise of E-Let can be used at the type $`T_1` obtained by inversion. E-LetV needs the substitution lemma ([Chapter 18, Theorem 18.11](chapter-18/index.html#ch18-s3)).

*Proof.* Progress. Let $`D:\Gamma\vdash t:T` and

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\ \text{is a value}\ \lor\ \exists t',\ t\to t'\bigr).`

1. Suppose $`D` ends with T-Let and $`\Gamma=\varnothing`. Then $`t=\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2` with premise $`D_1:\ \vdash t_1:T_1`.
2. The context of $`D_1` is empty, so the IH $`P(D_1)` gives $`t_1` a value or $`\exists t_1',\ t_1\to t_1'`. (The IH for the premise on $`t_2` is not used; its context $`x{:}T_1` is not empty.)
3. If $`t_1\to t_1'`, E-Let gives $`t\to\mathsf{let}\ x=t_1'\ \mathsf{in}\ t_2`.
4. If $`t_1=v_1` is a value, E-LetV gives $`t\to[x\mapsto v_1]t_2`. No canonical-forms lemma is needed: E-LetV accepts every value.

Preservation. Let $`E:t\to t'` and

$$`Q(E)\coloneqq\forall\Gamma\ \forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T).`

5. Case E-LetV: $`t=\mathsf{let}\ x=v_1\ \mathsf{in}\ t_2`, $`t'=[x\mapsto v_1]t_2`. Inversion gives $`\Gamma\vdash v_1:T_1` and $`\Gamma,x{:}T_1\vdash t_2:T`; the substitution lemma (Theorem 18.11) gives $`\Gamma\vdash[x\mapsto v_1]t_2:T`.
6. Case E-Let with premise $`E_1:t_1\to t_1'`. Inversion gives $`\Gamma\vdash t_1:T_1` and $`\Gamma,x{:}T_1\vdash t_2:T`. The IH $`Q(E_1)` at $`\Gamma` and $`T_1` gives $`\Gamma\vdash t_1':T_1`; T-Let gives $`\Gamma\vdash\mathsf{let}\ x=t_1'\ \mathsf{in}\ t_2:T`. $`\square`

Row 5 adds no value, so the canonical-forms lemmas of Rows 1–4 gain no case.

# Type schemes and two instances
%%%
tag := "ch23-s2"
%%%

From here on we work in the _inference form_ of C.5: unannotated abstractions $`\lambda x.t`, and the typing rules of C.2–C.4 together with T-VarInst and T-LetGen below.

_Why T-Let fails._ Let $`\Gamma=\mathit{id}{:}T_1` and suppose $`\Gamma\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:S`. Inverting T-Pair and then T-App gives $`\Gamma\vdash\mathit{id}:U_1\to S_1` with $`\Gamma\vdash0:U_1`, and $`\Gamma\vdash\mathit{id}:U_2\to S_2` with $`\Gamma\vdash\mathsf{true}:U_2`. T-Zero and T-True force $`U_1=\mathsf{Nat}`, $`U_2=\mathsf{Bool}`. The only type of $`\mathit{id}` under $`\Gamma` is $`T_1`, so $`\mathsf{Nat}\to S_1=T_1=\mathsf{Bool}\to S_2`, which is impossible. The β-redex $`(\lambda\mathit{id}.\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\})\ (\lambda x.x)` fails the same way: T-Abs also gives its parameter one type.

*Definition 23.4 (Type scheme, instance, free variables).* A _type scheme_ is $`\forall X_1\ldots X_n.T` with $`n\ge 0`; $`X_1,\ldots,X_n` are its _quantified variables_. An _instance_ of the scheme is any type $`[X_1\mapsto S_1,\ldots,X_n\mapsto S_n]T`. Its free variables are $`\mathrm{FV}(\forall X_1\ldots X_n.T)=\mathrm{FV}(T)\setminus\{X_1,\ldots,X_n\}`. In the inference form a context binds each variable to a scheme, and $`\mathrm{FV}(\Gamma)` is the union of the free variables of its schemes. A scheme with $`n=0` is just a type; abstractions bind their parameters to such schemes. Schemes differing only in the names of quantified variables are identified (as α-equivalent terms are in [C.1](lambda-card/index.html#lambda-c1)).

For example, the instances of $`\forall X.X\to X` include $`\mathsf{Nat}\to\mathsf{Nat}`, $`\mathsf{Bool}\to\mathsf{Bool}` and $`(Y\to Y)\to(Y\to Y)`. The instances of $`\forall X.X\to X\times Y` include $`\mathsf{Nat}\to\mathsf{Nat}\times Y` and $`\mathsf{Bool}\to\mathsf{Bool}\times Y`: within one instance every occurrence of $`X` gets the same type, and $`Y` never changes. Here $`\mathrm{FV}=\{Y\}`.

*Definition 23.5 (T-VarInst and T-LetGen).* In the inference form these two rules replace T-Var and T-Let (for $`n=0` they coincide with them):

$$`\frac{x{:}\forall X_1\ldots X_n.T\in\Gamma}{\Gamma\vdash x:[X_1\mapsto T_1,\ldots,X_n\mapsto T_n]T}\;\textsf{T-VarInst}`

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma,x{:}\forall X_1\ldots X_n.T_1\vdash t_2:T_2\quad\{X_1,\ldots,X_n\}\cap\mathrm{FV}(\Gamma)=\varnothing}{\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-LetGen}`

T-LetGen performs _generalization_; its third premise is the _generalization condition_. _Let-polymorphism_ is the resulting ability to use a let-bound variable at several instances. T-VarInst is the only rule typing a variable and T-LetGen the only rule typing a let, so both invert.

*Example 23.6 (The polymorphic identity).* We show $`\vdash\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}`. Write $`\Gamma_1=\mathit{id}{:}\forall X.X\to X`.

1. Right-hand side: T-VarInst ($`n=0`) gives $`x{:}X\vdash x:X`; T-Abs gives $`\vdash\lambda x.x:X\to X`.
2. Condition: $`\{X\}\cap\mathrm{FV}(\varnothing)=\varnothing`, so $`X` may be quantified.
3. T-VarInst with $`X\mapsto\mathsf{Nat}`, T-Zero, T-App: $`\Gamma_1\vdash\mathit{id}\ 0:\mathsf{Nat}`.
4. T-VarInst with $`X\mapsto\mathsf{Bool}`, T-True, T-App: $`\Gamma_1\vdash\mathit{id}\ \mathsf{true}:\mathsf{Bool}`.
5. T-Pair: $`\Gamma_1\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}`.
6. T-LetGen with premises 1, 5, 2:

$$`\frac{\vdash\lambda x.x:X\to X\qquad\Gamma_1\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}\qquad\{X\}\cap\mathrm{FV}(\varnothing)=\varnothing}{\vdash\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-LetGen}`

Steps 3 and 4 choose instances independently. Both instances are also types of $`\lambda x.x` itself in the empty context; Theorem 23.9 proves that this holds whenever the generalization condition is met.

:::table +header
*
  * Rule for let
  * How $`x` is typed in $`t_2`
  * How often $`t_1` is typed
  * Accepts the identity example?
  * Side condition
*
  * T-Let (monomorphic, Def. 23.1)
  * one type $`T_1`
  * once
  * no
  * none
*
  * T-LetGen (Def. 23.5)
  * scheme $`\forall\vec X.T_1`; fresh instance per use
  * once
  * yes
  * $`\vec X\cap\mathrm{FV}(\Gamma)=\varnothing`
*
  * T-LetPoly (TAPL §22.7, type after substitution)
  * not at all; $`[x\mapsto t_1]t_2` is typed
  * once per occurrence of $`x` (plus once more)
  * yes
  * none
:::

# The generalization condition
%%%
tag := "ch23-s3"
%%%

Compare two derivations. In the empty context $`\vdash\lambda x.x:X\to X`, and replacing $`X` by Bool throughout gives $`\vdash\lambda x.x:\mathsf{Bool}\to\mathsf{Bool}`. In the context $`y{:}Y`, T-VarInst gives $`y{:}Y\vdash y:Y`. Replacing $`Y` by Bool in the type alone gives $`y{:}Y\vdash y:\mathsf{Bool}`, which is not derivable: T-VarInst is the only rule for a variable and the only instance of the scheme $`Y` is $`Y`. A type variable free in the context stands for _one_ type — the type of the value $`y` will hold.

Theorem 23.9 below says when replacing a variable in the type alone is always safe: when the variable is not free in the context. A variable free in the context comes with no such guarantee. Replacing it may give an underivable judgment, as for $`y`; it may also happen to work, e.g. $`y{:}Y\vdash\lambda x.x:Y\to Y` stays derivable as $`y{:}Y\vdash\lambda x.x:\mathsf{Bool}\to\mathsf{Bool}`. The theorem is a sufficient condition, not a characterization.

*Definition 23.7 (Type substitution on schemes and contexts).* A type substitution $`\sigma` _avoids_ $`Z` if $`Z\notin\mathrm{dom}(\sigma)` and $`Z` occurs in no $`\sigma W` with $`W\in\mathrm{dom}(\sigma)`. To apply $`\sigma` to a scheme, first rename its quantified variables to variables $`\sigma` avoids; then $`\sigma(\forall X_1\ldots X_n.T)=\forall X_1\ldots X_n.\sigma T`. E.g. $`[Y\mapsto X](\forall X.X\to Y)=\forall Z.Z\to X`; renaming prevents capture, as in [Chapter 14](chapter-14/index.html). $`\sigma\Gamma` applies $`\sigma` to each scheme.

_Fact._ If no variable of $`\mathrm{dom}(\sigma)` is free in $`\Gamma`, then $`\sigma\Gamma=\Gamma`. Indeed, after renaming, $`\sigma` acts on a scheme $`\forall Y_1\ldots Y_m.U` as on $`U`, and a variable of $`\mathrm{dom}(\sigma)` occurring in $`U` would be some $`Y_j` (which $`\sigma` avoids) or free in $`\Gamma`; so $`\sigma U=U`.

*Lemma 23.8 (Typing under a type substitution).* For every context $`\Gamma`, term $`t`, type $`T` and type substitution $`\sigma`: if $`\Gamma\vdash t:T`, then $`\sigma\Gamma\vdash t:\sigma T`.

*Proof strategy.* Induction on the typing derivation $`D`. The substitution must be quantified _inside_ the predicate, as the final state was in [Chapter 3](chapter-03/index.html): in the T-LetGen case the IH for the first premise is used at a renamed substitution $`\sigma\circ\rho`, not at $`\sigma`. The generalization condition is used exactly once, to show that the renaming $`\rho` leaves $`\Gamma` unchanged.

*Proof.* Let $`P(D)\coloneqq\forall\sigma,\ \sigma\Gamma\vdash t:\sigma T` for $`D:\Gamma\vdash t:T`.

1. _T-VarInst._ $`t=x`, $`x{:}\forall X_1\ldots X_n.U\in\Gamma`, $`T=[X_i\mapsto S_i]U`. Rename the $`X_i` so that $`\sigma` avoids them; then $`x{:}\forall X_1\ldots X_n.\sigma U\in\sigma\Gamma`. T-VarInst with $`\sigma S_1,\ldots,\sigma S_n` gives $`\sigma\Gamma\vdash x:[X_i\mapsto\sigma S_i](\sigma U)`. This equals $`\sigma T`: at an occurrence of $`X_i` both give $`\sigma S_i` (as $`\sigma X_i=X_i`); at another variable $`W` both give $`\sigma W` (which contains no $`X_i`).
2. _T-Abs._ $`t=\lambda x.t_2`, $`T=T_1\to T_2`, premise $`D_2:\Gamma,x{:}T_1\vdash t_2:T_2`. IH $`P(D_2)` at $`\sigma` gives $`\sigma\Gamma,x{:}\sigma T_1\vdash t_2:\sigma T_2`; T-Abs gives $`\sigma\Gamma\vdash t:\sigma T_1\to\sigma T_2=\sigma T`.
3. _T-LetGen._ Premises $`D_1:\Gamma\vdash t_1:T_1`, $`D_2:\Gamma,x{:}\forall X_1\ldots X_n.T_1\vdash t_2:T`, and $`\{X_i\}\cap\mathrm{FV}(\Gamma)=\varnothing`. Choose distinct $`Y_1,\ldots,Y_n` that $`\sigma` avoids and that occur neither in $`\Gamma` nor in $`T_1`; let $`\rho=[X_i\mapsto Y_i]`.
   1. By the condition, $`\rho\Gamma=\Gamma` (Fact). IH $`P(D_1)` at $`\sigma\circ\rho` gives $`\sigma\Gamma\vdash t_1:\sigma(\rho T_1)`.
   2. $`\forall X_1\ldots X_n.T_1=\forall Y_1\ldots Y_n.\rho T_1`, which $`\sigma` maps to $`\forall Y_1\ldots Y_n.\sigma(\rho T_1)`. IH $`P(D_2)` at $`\sigma` gives $`\sigma\Gamma,x{:}\forall Y_1\ldots Y_n.\sigma(\rho T_1)\vdash t_2:\sigma T`.
   3. No $`Y_i` is free in $`\sigma\Gamma`: $`Y_i` does not occur in $`\Gamma` and $`\sigma` introduces none.
   4. T-LetGen with 3.1–3.3 gives $`\sigma\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:\sigma T`.
4. _Other rules._ $`\sigma` fixes Bool, Nat, Unit and commutes with $`\to`, $`\times`, so the same rule applies to the IHs at $`\sigma`; e.g. for T-App, $`\sigma\Gamma\vdash t_1:\sigma T_{11}\to\sigma T_{12}` and $`\sigma\Gamma\vdash t_2:\sigma T_{11}` give $`\sigma\Gamma\vdash t_1\ t_2:\sigma T_{12}`. $`\square`

*Theorem 23.9 (Generalization).* For every $`\Gamma`, $`t`, $`T` and type variables $`X_1,\ldots,X_n`: if $`\Gamma\vdash t:T` and $`\{X_1,\ldots,X_n\}\cap\mathrm{FV}(\Gamma)=\varnothing`, then for all types $`S_1,\ldots,S_n`, $`\Gamma\vdash t:[X_1\mapsto S_1,\ldots,X_n\mapsto S_n]T`.

*Proof strategy.* A direct corollary-style use of Lemma 23.8; the condition makes the context invariant.

*Proof.*

1. Let $`\sigma=[X_i\mapsto S_i]`. No variable of $`\mathrm{dom}(\sigma)` is free in $`\Gamma`, so $`\sigma\Gamma=\Gamma` (Fact after Definition 23.7).
2. Lemma 23.8 gives $`\sigma\Gamma\vdash t:\sigma T`, i.e. $`\Gamma\vdash t:[X_i\mapsto S_i]T`. $`\square`

So every instance of a scheme formed by T-LetGen is a type of $`t_1` in the same context. This is what evaluation needs: E-LetV replaces each occurrence of $`x` by $`v_1`, and T-VarInst typed each occurrence at some instance $`S`; Theorem 23.9 gives $`\Gamma\vdash v_1:S`. The resulting _substitution lemma for schemes_ — if $`\Gamma,x{:}\forall\vec X.T_1\vdash t_2:T_2`, $`\Gamma\vdash v_1:T_1` and $`\vec X\cap\mathrm{FV}(\Gamma)=\varnothing`, then $`\Gamma\vdash[x\mapsto v_1]t_2:T_2` — is proved by induction on the derivation for $`t_2`, using Theorem 23.9 at each occurrence of $`x` and weakening for the inference form; its T-LetGen case renames quantified variables via Lemma 23.8. It supplies the E-LetV case of preservation for the inference form (Exercise 23.5).

*Theorem 23.10 (The condition is needed).* Let $`\textsf{T-LetGen}^{-}` be T-LetGen without its third premise, and

$$`u=\mathsf{let}\ f=\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k)\ \mathsf{in}\ \mathsf{if}\ f\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}.`

With $`\textsf{T-LetGen}^{-}`, $`\vdash u:\mathsf{Bool}`; yet $`u\to^*\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`, which is stuck. With T-LetGen, $`u` has no type.

The function $`\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k)` returns its argument unchanged, as $`\lambda x.x` does; evaluation never converts $`0` into a Boolean. What goes wrong is _typing_: the weakened rule lets the proof give the function the scheme $`\forall Y\,Z.Y\to Z`, whose instance $`\mathsf{Nat}\to\mathsf{Bool}` claims that applying it to $`0` yields a Boolean.

*Proof strategy.* Build the derivation explicitly, locating the single illegal generalization; then evaluate. For the last claim, use the correct condition to show every type of the inner function has the form $`S\to S`.

*Proof.* Write $`\Gamma_2=y{:}Y`, $`\Gamma_3=y{:}Y,k{:}\forall Y.Y`, $`\Gamma_4=f{:}\forall Y\,Z.Y\to Z`. In $`\Gamma_3` the quantifier $`\forall Y` scopes over the scheme of $`k` only; the $`Y` in $`y{:}Y` is still free, so $`\mathrm{FV}(\Gamma_3)=\{Y\}`.

1. T-VarInst ($`n=0`): $`\Gamma_2\vdash y:Y`.
2. Quantify $`Y` at the inner let, so $`k{:}\forall Y.Y`. T-LetGen would require $`\{Y\}\cap\mathrm{FV}(\Gamma_2)=\varnothing`, but $`\mathrm{FV}(\Gamma_2)=\{Y\}`. The premise fails; $`\textsf{T-LetGen}^{-}` does not check it. The error: step 2 quantified a variable that the right-hand side $`y` shares with the context.
3. T-VarInst with $`Y\mapsto Z`: $`\Gamma_3\vdash k:Z`.
4. $`\textsf{T-LetGen}^{-}` on 1 and 3: $`\Gamma_2\vdash\mathsf{let}\ k=y\ \mathsf{in}\ k:Z`; T-Abs: $`\vdash\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k):Y\to Z`.
5. The outer context is empty, so quantifying $`Y,Z` is legal: $`f{:}\forall Y\,Z.Y\to Z`. T-VarInst with $`Y\mapsto\mathsf{Nat},Z\mapsto\mathsf{Bool}`, then T-Zero, T-App, T-True, T-False, T-If: $`\Gamma_4\vdash\mathsf{if}\ f\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}:\mathsf{Bool}`. T-LetGen: $`\vdash u:\mathsf{Bool}`.
6. Evaluate: E-LetV gives $`\mathsf{if}\ (\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k))\ 0\ \mathsf{then}\ldots`; E-If with E-AppAbs gives $`\mathsf{if}\ (\mathsf{let}\ k=0\ \mathsf{in}\ k)\ \mathsf{then}\ldots`; E-If with E-LetV gives $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`.
7. This is stuck (C.2): not a value; its guard is a value, so E-If does not apply; $`0` is neither $`\mathsf{true}` nor $`\mathsf{false}`.
8. With the condition, the inner let may quantify only variables not occurring in the type $`S` of $`y`; every instance of $`k`'s scheme is then $`S`, so every type of the inner function has the form $`S\to S`. The instance of $`f` used at $`f\ 0` is then $`\mathsf{Nat}\to\mathsf{Nat}`, the guard has type Nat, and T-If fails. So $`u` has no type. $`\square`

Only step 2 breaks a rule; step 5 legally generalizes a type that should never have been derived. Two facts hold side by side under $`\textsf{T-LetGen}^{-}`: step 4 gives $`\vdash\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k):Y\to Z`, yet the function has no type $`\mathsf{Nat}\to\mathsf{Bool}`. For the second, invert T-Abs: such a derivation must end with T-Abs, with premise $`y{:}\mathsf{Nat}\vdash\mathsf{let}\ k=y\ \mathsf{in}\ k:\mathsf{Bool}`, which Exercise 23.4 shows is not derivable. Since $`\mathsf{Nat}\to\mathsf{Bool}` is an instance of $`Y\to Z` and the empty context has no free variables, Theorem 23.9 fails once step 2 is allowed.

# Generalization in inference
%%%
tag := "ch23-s4"
%%%

_Goal._ Run T-LetGen as an algorithm: compute by hand the type, fresh variables and constraints of a let in the judgment form $`\Gamma\vdash t:S\mid_{\mathcal X}C` of [Chapter 22](chapter-22/index.html).

In Chapter 22 a let was typed monomorphically, so constraint typing collected all equations and solved them once at the end; a single type for $`x` is the same type whether or not we know its solution yet. Generalization breaks this postponement. T-LetGen must decide _at the let_ which variables to quantify, and the condition asks which variables are free in the context. Before unification the context may mention a variable $`F` whose solution is $`X\to Z`: a variable that seems absent from the context may be tied to it by an unsolved equation. Hence CT-LetGen solves first, generalizes against the solved context, and then moves on.

What would an enclosing application forget if the let reported only its body’s constraints? An equation in $`C_1` may still constrain an outer parameter. Solve $`C_1` locally to see which variables remain free in the solved context $`\sigma\Gamma`, generalize only variables outside it, and return $`C_1` along with the body’s constraints so the enclosing application must honor the same equations.

*Definition 23.11 (CT-VarInst and CT-LetGen).* CT-VarInst types an occurrence of $`x{:}\forall Y_1\ldots Y_n.S` at $`[Y_i\mapsto Y_i']S\mid_{\{Y_1',\ldots,Y_n'\}}\varnothing` with fresh $`Y_i'`. CT-LetGen types $`\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2` under $`\Gamma` in four steps and one conclusion:

1. Compute $`\Gamma\vdash t_1:S_1\mid_{\mathcal X_1}C_1`.
2. Compute $`\sigma=\mathrm{unify}(C_1)`. If unification fails, the let has no constraint typing. By [Chapter 22, Theorem 22.8](chapter-22/index.html#ch22-s3), it fails exactly when $`C_1` has no unifier, and otherwise $`\sigma` is a principal unifier.
3. Quantify $`\{Y_1,\ldots,Y_n\}=\mathrm{FV}(\sigma S_1)\setminus\mathrm{FV}(\sigma\Gamma)`.
4. Compute $`\sigma\Gamma,\ x{:}\forall Y_1\ldots Y_n.\sigma S_1\vdash t_2:S_2\mid_{\mathcal X_2}C_2`.
5. Conclude $`\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:S_2\mid_{\mathcal X_1\cup\mathcal X_2}C_1\cup C_2`.

The freshness conditions are those of Chapter 22: $`\mathcal X_1\cap\mathcal X_2=\varnothing`, and each $`\mathcal X_i` is disjoint from the variables of $`\Gamma` (and $`\mathcal X_2` from those of $`\sigma`). Step 3 is the generalization condition checked against the solved context.

_Identity example, in this form._ Step 1: $`\vdash\lambda x.x:X\to X\mid_{\{X\}}\varnothing`. Step 2: $`\sigma=[\,]`. Step 3 quantifies $`\{X\}`. Step 4: CT-VarInst gives the occurrences $`Y_1\to Y_1` and $`Y_2\to Y_2`, so

$$`\mathit{id}{:}\forall X.X\to X\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:Z_1\times Z_2\mid_{\{Y_1,Z_1,Y_2,Z_2\}}\{Y_1\to Y_1=\mathsf{Nat}\to Z_1,\ Y_2\to Y_2=\mathsf{Bool}\to Z_2\}.`

Step 5 keeps this type and constraint set (here $`C_1=\varnothing`). Unification sets $`Y_1=Z_1=\mathsf{Nat}`, $`Y_2=Z_2=\mathsf{Bool}`: principal type $`\mathsf{Nat}\times\mathsf{Bool}`.

_Why the solved context._ Consider $`\lambda f.\mathsf{let}\ h=\lambda x.f\ x\ \mathsf{in}\ \{h\ 0,h\ \mathsf{true}\}`. CT-AbsInf gives $`f` a fresh $`F`. Step 1: $`f{:}F\vdash\lambda x.f\ x:X\to Z\mid_{\{X,Z\}}\{F=X\to Z\}`. Step 2: $`\sigma=[F\mapsto X\to Z]`, so $`\sigma\Gamma=f{:}X\to Z`. Step 3 quantifies $`\{X,Z\}\setminus\{X,Z\}=\varnothing`. The body then requires $`X=\mathsf{Nat}` and $`X=\mathsf{Bool}`: no unifier, correctly, since $`h` passes both arguments to the one function $`f`. Had step 3 used $`\Gamma`, it would quantify $`\{X,Z\}\setminus\{F\}=\{X,Z\}`, the term would be typed, and so would its application to $`\lambda n.\mathsf{iszero}\ n`, which reaches the stuck pair $`\{\mathsf{true},\mathsf{iszero}\ \mathsf{true}\}`.

*Example 23.12 (Dropping $`C_1` accepts an ill-typed term).* Why must step 5 keep $`C_1` when step 3 has already used its solution? Let

$$`w=(\lambda f.\mathsf{let}\ h=\lambda x.f\ x\ \mathsf{in}\ h\ 0)\ \mathsf{true}.`

_With step 5 as stated._ Inside the abstraction, steps 1–3 are as above; $`h{:}X\to Z` (nothing quantified). Step 4: CT-App gives $`h\ 0:W\mid\{X\to Z=\mathsf{Nat}\to W\}`. The let gets $`W` with constraints $`C_1\cup C_2=\{F=X\to Z,\ X\to Z=\mathsf{Nat}\to W\}`, the abstraction $`F\to W`, and the outer application adds $`F\to W=\mathsf{Bool}\to R`. Unification derives $`F=X\to Z` and $`F=\mathsf{Bool}`: clash. $`w` is rejected.

_With $`C_1` dropped from step 5._ The constraints are $`\{X\to Z=\mathsf{Nat}\to W,\ F\to W=\mathsf{Bool}\to R\}`, solved by $`X=\mathsf{Nat}`, $`F=\mathsf{Bool}`, $`Z=W=R`. $`w` would be accepted at type $`R`. But under the declarative rules $`w` has no type: by inversion of T-App and T-Abs, $`f` would need type Bool, and under $`f{:}\mathsf{Bool}` the abstraction $`\lambda x.f\ x` has no type, so T-LetGen has no first premise. And it gets stuck: E-AppAbs gives $`\mathsf{let}\ h=\lambda x.\mathsf{true}\ x\ \mathsf{in}\ h\ 0`; E-LetV gives $`(\lambda x.\mathsf{true}\ x)\ 0`; E-AppAbs gives $`\mathsf{true}\ 0`, which is stuck. Step 3 used $`\sigma` only to decide quantification; the equation $`F=X\to Z` still constrains $`f`, bound _outside_ the let, and the whole term must respect it.

:::table +header
*
  * Aspect
  * Declarative (T-VarInst / T-LetGen)
  * Algorithmic (CT-VarInst / CT-LetGen)
*
  * Instance choice
  * guessed in the derivation
  * fresh variables, fixed later by unification
*
  * Generalization condition
  * $`\vec X\cap\mathrm{FV}(\Gamma)=\varnothing`
  * $`\mathrm{FV}(\sigma S_1)\setminus\mathrm{FV}(\sigma\Gamma)`, after solving $`C_1`
*
  * Failure if condition misread
  * Theorem 23.10 (stuck term typed)
  * Example 23.12 / $`\Gamma` vs $`\sigma\Gamma`
:::

# Scope, counterexamples and bridge
%%%
tag := "ch23-scope"
%%%

What the chapter does _not_ say. (1) Theorem 23.9 is sufficient, not necessary: some substitutions of context-free variables still yield derivable judgments (§23.3). (2) We have not proved completeness of CT-LetGen against T-LetGen or the principal-scheme theorem of Damas and Milner; these are stated only as sources. (3) Lambda-bound variables remain monomorphic: $`\lambda x.x\ x` has no type (Exercise 23.3); typing it requires the explicit polymorphism of [Chapter 26](chapter-26/index.html). (4) The safety argument relies on the generalization condition being _enough_. That holds for the pure language here, but not with effects.

_Bridge._ Two directions extend one-binding-many-types. [Chapter 24](chapter-24/index.html) lets a single value inhabit many types through _subtyping_ $`S<:T` and subsumption, where variance replaces instantiation as the key question. [Chapter 25](chapter-25/index.html) adds mutable references: with $`\mathsf{let}\ r=\mathsf{ref}\ (\lambda x.x)\ \mathsf{in}\ldots`, generalizing the type of $`r` lets one use store a Nat function and another read it as a Bool function, even though the generalization condition holds. The fix — generalize only when the right-hand side is a syntactic value — is the _value restriction_, and its proof reuses Lemma 23.8 and the scheme substitution lemma of §23.3.

# Exercises
%%%
tag := "ch23-s5"
number := false
%%%

*23.1.* In CT-VarInst, give both occurrences of $`\mathit{id}` in Example 23.6 the same variable $`Y`. Write the body's constraint set and run $`\mathrm{unify}`. Which equations conflict?

*23.2.* Let $`\Gamma=y{:}Y`. (a) Which variables may T-LetGen quantify in $`\mathsf{let}\ k=\lambda x.y\ \mathsf{in}\ \{k\ 0,k\ \mathsf{true}\}`? Derive its type. (b) Same for $`\mathsf{let}\ k=\lambda x.\{x,y\}\ \mathsf{in}\ \{k\ 0,k\ \mathsf{true}\}`. Which components can differ?

*23.3.* Derive $`\vdash\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ (\mathsf{let}\ h=\mathit{id}\ \mathit{id}\ \mathsf{in}\ \{h\ 0,h\ \mathsf{true}\}):\mathsf{Nat}\times\mathsf{Bool}`, naming each instance of $`\mathit{id}`. Then show $`\lambda x.x\ x` has no type.

*23.4.* Show $`y{:}\mathsf{Nat}\vdash\mathsf{let}\ k=y\ \mathsf{in}\ k:\mathsf{Bool}` is not derivable, even with $`\textsf{T-LetGen}^{-}`. Which result of §23.3 fails for $`\textsf{T-LetGen}^{-}`, and at which step of which case does its proof break?

*23.5.* State and prove the scheme substitution lemma of §23.3, and use it for the E-LetV case of preservation in the inference form.

*23.6.* Let $`v=\mathsf{let}\ f=\lambda y.(\mathsf{let}\ k=\lambda z.y\ \mathsf{in}\ k\ 0)\ \mathsf{in}\ \mathsf{if}\ f\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`. (a) Under $`y{:}Y`, type $`\lambda z.y` and list the quantifiable variables. (b) With $`\textsf{T-LetGen}^{-}`, which extra variable gives $`f` an instance $`\mathsf{Nat}\to\mathsf{Bool}`? (c) With the condition, is $`v` typed?

*23.7.* Run CT-LetGen in the five-line form on $`\lambda g.\mathsf{let}\ p=\lambda x.\{g\ x,x\}\ \mathsf{in}\ p`, giving $`\mathcal X_1,C_1,\sigma`, the quantified set and $`S_2\mid_{\mathcal X_2}C_2`. Give the principal type; repeat with $`C_1` omitted and exhibit an instance that is not a type of the term.

::::proofExercise
(a) Derive Example 23.6 with each occurrence of $`\mathit{id}` at its own instance. (b) Derive $`\vdash u:\mathsf{Bool}` with $`\textsf{T-LetGen}^{-}`, mark the illegal generalization, and evaluate $`u` to the stuck term. (c) Reproduce Example 23.12 in both variants.

:::disclosure
Proof outline

Lemma 23.8: induction on $`D`, $`P(D)\coloneqq\forall\sigma,\ \sigma\Gamma\vdash t:\sigma T`; the T-LetGen case renames by $`\rho` and uses the condition to get $`\rho\Gamma=\Gamma`. Theorem 23.9: Lemma 23.8 at $`\sigma=[X_i\mapsto S_i]`. Theorem 23.10: steps 1–8. Example 23.12: compare the constraint sets with and without $`F=X\to Z`.
:::
::::

:::disclosure
Hint for 23.7

Give $`g` the variable $`G`, $`x` the variable $`X`, and $`g\ x` the result $`W`: $`C_1=\{G=X\to W\}`. After $`\sigma`, check whether $`X` and $`W` are free in $`\sigma\Gamma`.
:::

# Reading for the Seminar
%%%
tag := "ch23-s6"
number := false
%%%

*Definitions · 10 minutes.* Definitions 23.4–23.5: write $`\forall X.X\to X\times Y`, two instances, and $`\mathrm{FV}(y{:}Y,k{:}\forall X.X\to X\times Y)`.

*Joint proof · 30 minutes.* On the board: Example 23.6 (instances in two colours), then Theorem 23.10, stopping at step 2 to compute $`\mathrm{FV}(\Gamma_2)`, and finishing with the evaluation. If time allows, the T-LetGen case of Lemma 23.8.

*Proof review · 20 minutes.* Locate the single use of the condition in Lemma 23.8; do Exercise 23.4; compare $`\Gamma` vs $`\sigma\Gamma` and Example 23.12 in §23.4. The remaining cases of Lemma 23.8 and Theorem 23.3 are self-study.

*Facilitator's hint.* Before quantifying, list the free variables of every scheme in the context, skipping each scheme's own quantified variables. Each listed variable stands for one type shared with an enclosing binder.

# Solutions and Further Reading
%%%
tag := "ch23-s7"
number := false
%%%

*23.1.* Constraints $`\{Y\to Y=\mathsf{Nat}\to Z_1,\ Y\to Y=\mathsf{Bool}\to Z_2\}` decompose to $`Y=\mathsf{Nat},Y=Z_1,Y=\mathsf{Bool},Y=Z_2`; after solving one of $`Y=\mathsf{Nat}`, $`Y=\mathsf{Bool}`, the other becomes $`\mathsf{Nat}=\mathsf{Bool}` and unify fails.

*23.2.* (a) $`\lambda x.y:X\to Y`; only $`X` is quantifiable; type $`Y\times Y`. (b) $`k{:}\forall X.X\to X\times Y`; type $`(\mathsf{Nat}\times Y)\times(\mathsf{Bool}\times Y)`; first components follow the argument, second are both $`Y`.

*23.3.* Instances $`(Y\to Y)\to(Y\to Y)` and $`Y\to Y`; $`\Gamma_1\vdash\mathit{id}\ \mathit{id}:Y\to Y`; $`\mathrm{FV}(\Gamma_1)=\varnothing`, so $`h{:}\forall Y.Y\to Y`. For $`\lambda x.x\ x`, T-App requires $`T_1=T_1\to S`, impossible since a type is never a proper part of itself.

*23.4.* Under $`y{:}\mathsf{Nat}`, $`y` has only type Nat, so any scheme for $`k` has only instance Nat. Lemma 23.8 with $`[Y\mapsto\mathsf{Nat},Z\mapsto\mathsf{Bool}]` would map step 4's judgment to this one, so Lemma 23.8 (and Theorem 23.9) fails; the proof breaks in case T-LetGen, step 3.1, where $`\rho\Gamma=\Gamma` needs $`Y\notin\mathrm{FV}(y{:}Y)`.

*23.5.* Induction on the derivation of $`t_2`; at $`x`, T-VarInst used an instance $`S`, Theorem 23.9 gives $`\Gamma\vdash v_1:S`, weakening extends it to the occurrence's context.

*23.6.* (a) $`Z\to Y`; only $`Z`. (b) $`Y`, at the inner let. (c) Every type of the inner function is $`S\to S`; $`f\ 0:\mathsf{Nat}`; T-If fails; $`v` is untyped.

*23.7.* $`C_1=\{G=X\to W\}`, $`\sigma=[G\mapsto X\to W]`, nothing quantified, $`S_2=X\to W\times X`, $`C_2=\varnothing`. Principal type $`(X\to W)\to(X\to W\times X)`. Without $`C_1`: $`G\to(X\to W\times X)`, whose instance $`\mathsf{Bool}\to(\mathsf{Nat}\to\mathsf{Nat}\times\mathsf{Nat})` is not a type of the term.

*Further reading · T-LetPoly.* TAPL §22.7 first obtains let-polymorphism by typing $`[x\mapsto t_1]t_2` (see the table in §23.2); it needs no schemes but retypes $`t_1` per occurrence. _Damas–Milner._ T-VarInst/T-LetGen are a syntax-directed form of the system of Damas and Milner, "Principal type-schemes for functional programs", POPL 1982, preceded by Milner, "A theory of type polymorphism in programming", JCSS 17 (1978); there the inference algorithm is proved to find a most general scheme.

# Sources and Formalization
%%%
tag := "ch23-notes"
number := false
%%%

Pierce, _Types and Programming Languages_, §22.7 (let-polymorphism), §11.5 (let and T-Let), §22.1 (type substitution). Rules T-VarInst, T-LetGen, CT-VarInst, CT-LetGen are this book's formulation (C.5). [Source sections](lambda-card/index.html#lambda-sources)

* *Theorem 23.3.* Book formulation. Paper proof only ([§23.1](chapter-23/index.html#ch23-s1)).
* *Lemma 23.8.* Corresponds to TAPL §22.1. Paper proof only ([§23.3](chapter-23/index.html#ch23-s3)).
* *Theorem 23.9.* Book formulation. Paper proof only ([§23.3](chapter-23/index.html#ch23-s3)).
* *Theorem 23.10.* Book formulation. Paper proof only ([§23.3](chapter-23/index.html#ch23-s3)).
* *Example 23.12.* Book formulation. Paper proof only ([§23.4](chapter-23/index.html#ch23-s4)).

Lean: no module yet; Lemma 23.8 and Theorem 23.9 are stepwise targets for the Part 2 `Lambda/` module.
