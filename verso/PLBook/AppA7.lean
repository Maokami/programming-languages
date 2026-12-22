import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Correctness of Dead-Assignment Elimination" =>
%%%
tag := "app-a7"
file := "appendix-a7"
number := false
%%%

:::chapterGuide
*In this appendix.* Appendix A · preservation track on static analysis for IMP (A.4–A.7), summarized in [Chapter 13, §13.5](chapter-13/index.html#ch13-s5).

*Prerequisites.* [Appendix A.6](appendix-a6/index.html) and [Chapter 6](chapter-06/index.html).

*Next.* [Chapter 13](chapter-13/index.html) compares the premises and observations of every Part 1 and Appendix A theorem, and `lean4-compiler-verification` continues the machine-checked compiler and optimization track.
:::

Run `y := x + 1; z := y + 2; x := w` and afterwards read only $`z`. The last assignment cannot change $`z`, so a compiler may replace it by skip. The two programs then end in different states. After the original, $`x` holds the initial value of $`w`. After the transformed program, $`x` keeps its initial value. A correctness theorem must say which names are compared at the end. Its proof must also say on which names the two runs agree at the start, and that set changes from one program point to the next.

# A.7.1 Observations and the transformation
%%%
tag := "app-a7-s1"
number := false
%%%

Let $`x,y,z,w` be distinct names and let

$$`c_0=y:=x+1;\ (z:=y+2;\ x:=w).`

The observed set $`L` is the finite set of names whose final values we compare. Take $`L=\{z\}`. [Appendix A.6, Definition A.6.2](appendix-a6/index.html#app-a6-s1) defines the liveness transfer $`\mathrm{live}(c,L)`, the set of names live before $`c` when the names in $`L` are observed after $`c`. We recall its clauses for every command form except the loop. Here $`\mathrm{FV}(b)` is the set of names that occur in the guard $`b` (Definition A.6.1).

$$`\begin{aligned}
\mathrm{live}(\mathsf{skip},L)&=L\\
\mathrm{live}(x:=e,L)&=(L\smallsetminus\{x\})\cup\mathrm{FV}(e)\quad\text{if}\ x\in L\\
\mathrm{live}(x:=e,L)&=L\quad\text{if}\ x\notin L\\
\mathrm{live}(c_1;c_2,L)&=\mathrm{live}(c_1,\mathrm{live}(c_2,L))\\
\mathrm{live}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,L)&=\mathrm{FV}(b)\cup\mathrm{live}(c_1,L)\cup\mathrm{live}(c_2,L)
\end{aligned}`

For $`W=\mathsf{while}\ b\ \mathsf{do}\ c`, Definition A.6.3 computes the loop-head set $`H=\mathrm{live}(W,L)` by bounded iteration, and [Appendix A.6, Theorem A.6.6](appendix-a6/index.html#app-a6-s3) proves three inclusions:

$$`\text{(1)}\ \ \mathrm{FV}(b)\subseteq H,\qquad\text{(2)}\ \ L\subseteq H,\qquad\text{(3)}\ \ \mathrm{live}(c,H)\subseteq H.`

The proof in §A.7.2 uses only these inclusions. It never uses the iteration that produced $`H`.

Compute $`\mathrm{live}(c_0,\{z\})` from the end. In $`x:=w` we have $`x\notin\{z\}`, so the set before it is $`\{z\}`. In $`z:=y+2` we have $`z\in\{z\}`, so the set before it is $`(\{z\}\smallsetminus\{z\})\cup\{y\}=\{y\}`. In $`y:=x+1` we have $`y\in\{y\}`, so $`\mathrm{live}(c_0,\{z\})=\{x\}`. Read from right to left as in Appendix A.6:

$$`\{x\}\xleftarrow{\ y:=x+1\ }\{y\}\xleftarrow{\ z:=y+2\ }\{z\}\xleftarrow{\ x:=w\ }\{z\}.`

*Definition A.7.1 (Dead-assignment elimination).* For a command $`c` and a finite set of names $`L`, the command $`\mathrm{elim}(c,L)` is defined by structural recursion on $`c`:

$$`\begin{aligned}
\mathrm{elim}(\mathsf{skip},L)&=\mathsf{skip}\\
\mathrm{elim}(x:=e,L)&=(x:=e)\quad\text{if}\ x\in L\\
\mathrm{elim}(x:=e,L)&=\mathsf{skip}\quad\text{if}\ x\notin L\\
\mathrm{elim}(c_1;c_2,L)&=\mathrm{elim}(c_1,\mathrm{live}(c_2,L));\ \mathrm{elim}(c_2,L)\\
\mathrm{elim}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,L)&=\mathsf{if}\ b\ \mathsf{then}\ \mathrm{elim}(c_1,L)\ \mathsf{else}\ \mathrm{elim}(c_2,L)\\
\mathrm{elim}(\mathsf{while}\ b\ \mathsf{do}\ c,L)&=\mathsf{while}\ b\ \mathsf{do}\ \mathrm{elim}(c,\mathrm{live}(\mathsf{while}\ b\ \mathsf{do}\ c,L)).
\end{aligned}`

The assignment in $`\mathrm{elim}(x:=e,L)` is *dead* if $`x\notin L`. In a sequence, the first command is transformed with the set live before the second. A loop body is transformed with the loop-head set, because after the body the execution returns to the loop head. Guards are never changed. For the example, $`\mathrm{elim}(c_0,\{z\})=y:=x+1;\ (z:=y+2;\ \mathsf{skip})`.

As in [Chapter 1, §1.5](chapter-01/index.html#ch01-s3), states $`\sigma` and $`\sigma''` agree on a set $`X` of names, written $`\sigma|_X=\sigma''|_X`, if $`\sigma(y)=\sigma''(y)` for every $`y\in X`. Agreement passes to subsets: if $`X\subseteq Y` and $`\sigma|_Y=\sigma''|_Y`, then $`\sigma|_X=\sigma''|_X`.

Run $`c_0` from a state $`\sigma` with $`\sigma(x)=4`, $`\sigma(w)=9` and $`0` at every other name. Run $`\mathrm{elim}(c_0,\{z\})` from a state $`\sigma''` with $`\sigma''(x)=4`, $`\sigma''(y)=100`, $`\sigma''(z)=-3`, $`\sigma''(w)=20` and $`0` at every other name. The two states agree on $`\{x\}`. After the first assignment both hold $`5` at $`y`, so they agree on $`\{y\}`. After the second both hold $`7` at $`z`. The original then writes $`9` to $`x`, and the transformed command skips. The final states agree on $`\{z\}`. They differ at $`x` and at $`w`. At each program point the states agree on the set computed for that point.

# A.7.2 Two executions, one induction
%%%
tag := "app-a7-s2"
number := false
%%%

The guard $`x\le y\land\neg(z=0)` has $`\mathrm{FV}=\{x,y,z\}`. Two states that agree on $`x`, $`y` and $`z` give it the same value, whatever they hold at $`w`.

*Lemma A.7.1 (Guard coincidence).* For every guard $`b`, every finite set of names $`X` with $`\mathrm{FV}(b)\subseteq X`, and all states $`\sigma,\sigma''`: if $`\sigma|_X=\sigma''|_X`, then $`B(b,\sigma)=B(b,\sigma'')`.

*Proof.* Agreement passes to the subset $`\mathrm{FV}(b)`. So it suffices to prove $`Q(b)` for every guard $`b` by structural induction on $`b`, where

$$`Q(b)\coloneqq\forall\sigma,\sigma'',\quad\sigma|_{\mathrm{FV}(b)}=\sigma''|_{\mathrm{FV}(b)}\Rightarrow B(b,\sigma)=B(b,\sigma'').`

The constants $`\mathsf{true}` and $`\mathsf{false}` read no state. For $`e_1=e_2` and $`e_1\le e_2`, each $`\mathrm{FV}(e_i)` is a subset of $`\mathrm{FV}(b)`, so Lemma 1.10 gives $`\mathrm{eval}(e_i,\sigma)=\mathrm{eval}(e_i,\sigma'')` for $`i=1,2`, and the comparison receives equal operands. For $`\neg b_1`, the set $`\mathrm{FV}(\neg b_1)` equals $`\mathrm{FV}(b_1)`, and $`Q(b_1)` gives equal values before the negation. For $`b_1\land b_2`, each $`\mathrm{FV}(b_i)` is a subset of $`\mathrm{FV}(b)`, and $`Q(b_1)`, $`Q(b_2)` give equal values of both operands. $`\square`

Compare the two runs at the names the analysis requires. At an assignment that is removed, the left-hand variable is outside the set needed afterward, so skipping the write preserves that agreement. At a loop, the three inclusions from A.6 let the proof make the same comparison again after one iteration.

*Theorem A.7.2 (Correctness of dead-assignment elimination).* For every command $`c`, finite set of names $`L` and states $`\sigma,\sigma',\sigma''`: if $`\sigma\vdash c\Downarrow\sigma'` and $`\sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}`, then some state $`\sigma'''` satisfies $`\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''` and $`\sigma'|_L=\sigma'''|_L`.

Taking $`\sigma''=\sigma` gives the familiar form: from the same initial state, the transformed command terminates, and its final state agrees with the original one on $`L`. The theorem allows two initial states because the proof needs them. In §A.7.1 the states after the first assignment differ at $`z` and at $`w`. The sequence case applies an induction hypothesis to such a pair, using only their agreement on $`\{y\}`.

*What the external check assumes.* The Lean development represents a finite set of names by a hash set. It states one fact about these sets as an axiom, without proof: a name belongs to the union of two sets if and only if it belongs to one of them. For the mathematical sets of this book this is the definition of union, and the paper proof below does not need it. The external checks of this appendix hold relative to this one axiom.

*Proof.* We prove $`P(D)` for every derivation $`D:\sigma\vdash c\Downarrow\sigma'` by induction on $`D` ([Chapter 3, §3.3](chapter-03/index.html#ch03-s1)). Here $`L` and $`X` range over finite sets of names, and $`\sigma,c,\sigma'` are read from the conclusion of $`D`. If $`L` is finite, so is $`\mathrm{live}(c,L)`, since it is a subset of $`\mathrm{RV}(c)\cup L` ([Appendix A.6, Lemma A.6.5](appendix-a6/index.html#app-a6-s3)). So the hypotheses and Lemma A.7.1 may be applied at the sets $`\mathrm{live}(c_2,L)`, $`\mathrm{live}(c,L)` and $`H` used below.

$$`P(D)\coloneqq\forall L,\ \forall\sigma'',\quad\sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}\ \Rightarrow\ \exists\sigma''',\ \bigl(\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''\bigr)\land\sigma'|_L=\sigma'''|_L.`

*Assignment.* Suppose $`D` ends with the assignment rule. Then $`c=(x:=e)` and $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. The rule has no execution premises, so there is no induction hypothesis. Fix $`L` and $`\sigma''`, and assume

$$`(\mathrm{A})\qquad\sigma|_{\mathrm{live}(x:=e,L)}=\sigma''|_{\mathrm{live}(x:=e,L)}.`

We must show that some $`\sigma'''` satisfies $`\sigma''\vdash\mathrm{elim}(x:=e,L)\Downarrow\sigma'''` and $`\sigma'|_L=\sigma'''|_L`. Split on whether $`x\in L`.

*Kept subcase.* Suppose $`x\in L`. Then $`\mathrm{elim}(x:=e,L)=(x:=e)` and $`\mathrm{live}(x:=e,L)=(L\smallsetminus\{x\})\cup\mathrm{FV}(e)`.

1. Agreement (A) passes to both parts of the union: $`\sigma|_{\mathrm{FV}(e)}=\sigma''|_{\mathrm{FV}(e)}` and $`\sigma|_{L\smallsetminus\{x\}}=\sigma''|_{L\smallsetminus\{x\}}`.
2. Apply Lemma 1.10 to the first agreement. This gives $`\mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma'')`.
3. Let $`\sigma'''=\sigma''[x\mapsto\mathrm{eval}(e,\sigma'')]`. The assignment rule gives $`\sigma''\vdash x:=e\Downarrow\sigma'''`.
4. Fix $`y\in L`. We must show $`\sigma'(y)=\sigma'''(y)`. If $`y=x`, then A.2 and step 2 give $`\sigma'(x)=\mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma'')=\sigma'''(x)`. If $`y\neq x`, then $`y\in L\smallsetminus\{x\}`, and A.2 with the second agreement of step 1 gives $`\sigma'(y)=\sigma(y)=\sigma''(y)=\sigma'''(y)`.
5. Hence $`\sigma'|_L=\sigma'''|_L`.

*Dead subcase.* Suppose $`x\notin L`. Then $`\mathrm{elim}(x:=e,L)=\mathsf{skip}` and $`\mathrm{live}(x:=e,L)=L`.

1. Agreement (A) reads $`\sigma|_L=\sigma''|_L`.
2. Let $`\sigma'''=\sigma''`. The skip rule gives $`\sigma''\vdash\mathsf{skip}\Downarrow\sigma''`.
3. Fix $`y\in L`. We must show $`\sigma'(y)=\sigma''(y)`. Since $`y\in L` and $`x\notin L`, we have $`y\neq x`.
4. By A.2 and $`y\neq x`, $`\sigma'(y)=\sigma[x\mapsto\mathrm{eval}(e,\sigma)](y)=\sigma(y)`. By step 1, $`\sigma(y)=\sigma''(y)`.
5. Hence $`\sigma'|_L=\sigma'''|_L`.

Neither subcase compares the initial values of $`x`. In the kept subcase, $`x` belongs to the set in (A) only if $`x\in\mathrm{FV}(e)`, as in $`x:=x+1`. In the dead subcase, $`e` is never evaluated on the transformed side, so $`\mathrm{FV}(e)` is not needed. Apart from the equations for $`\mathrm{elim}` and $`\mathrm{live}`, step 3 of the dead subcase is the only place where $`x\notin L` is used.

*Skip.* Then $`\sigma'=\sigma`, $`\mathrm{elim}(\mathsf{skip},L)=\mathsf{skip}` and $`\mathrm{live}(\mathsf{skip},L)=L`. Take $`\sigma'''=\sigma''`. The hypothesis is $`\sigma|_L=\sigma''|_L`, which is $`\sigma'|_L=\sigma'''|_L`.

*Sequence.* Suppose $`D` ends with the sequence rule. Then $`c=c_1;c_2` and the premises are $`D_1:\sigma\vdash c_1\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`. We write $`X,\sigma_3,\sigma_4` for the bound variables of the hypotheses to keep them apart from $`L,\sigma'',\sigma'''`.

$$`\begin{aligned}
P(D_1)&:\ \forall X,\ \forall\sigma_3,\ \sigma|_{\mathrm{live}(c_1,X)}=\sigma_3|_{\mathrm{live}(c_1,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(c_1,X)\Downarrow\sigma_4\bigr)\land\sigma_1|_X=\sigma_4|_X,\\
P(D_2)&:\ \forall X,\ \forall\sigma_3,\ \sigma_1|_{\mathrm{live}(c_2,X)}=\sigma_3|_{\mathrm{live}(c_2,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(c_2,X)\Downarrow\sigma_4\bigr)\land\sigma'|_X=\sigma_4|_X.
\end{aligned}`

Fix $`L` and $`\sigma''`, and let $`M=\mathrm{live}(c_2,L)`. Then $`\mathrm{live}(c,L)=\mathrm{live}(c_1,M)` and $`\mathrm{elim}(c,L)=\mathrm{elim}(c_1,M);\mathrm{elim}(c_2,L)`. Assume $`\sigma|_{\mathrm{live}(c_1,M)}=\sigma''|_{\mathrm{live}(c_1,M)}`. Apply $`P(D_1)` at $`X=M`, $`\sigma_3=\sigma''`. This gives a state $`\sigma_2` with $`\sigma''\vdash\mathrm{elim}(c_1,M)\Downarrow\sigma_2` and $`\sigma_1|_M=\sigma_2|_M`. Since $`M=\mathrm{live}(c_2,L)`, apply $`P(D_2)` at $`X=L`, $`\sigma_3=\sigma_2`. This gives $`\sigma'''` with $`\sigma_2\vdash\mathrm{elim}(c_2,L)\Downarrow\sigma'''` and $`\sigma'|_L=\sigma'''|_L`. The sequence rule gives $`\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''`. The first hypothesis was used at $`M`, not at $`L`. This is why $`L` is quantified inside $`P(D)`.

*Conditional.* Suppose $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`, let $`k` be the branch selected by $`B(b,\sigma)`, and let $`D_1:\sigma\vdash k\Downarrow\sigma'` be the premise, with

$$`P(D_1):\ \forall X,\ \forall\sigma_3,\ \sigma|_{\mathrm{live}(k,X)}=\sigma_3|_{\mathrm{live}(k,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(k,X)\Downarrow\sigma_4\bigr)\land\sigma'|_X=\sigma_4|_X.`

Fix $`L` and $`\sigma''`, and assume that $`\sigma` and $`\sigma''` agree on $`\mathrm{live}(c,L)=\mathrm{FV}(b)\cup\mathrm{live}(c_1,L)\cup\mathrm{live}(c_2,L)`. Lemma A.7.1 gives $`B(b,\sigma'')=B(b,\sigma)`, so the transformed conditional selects $`\mathrm{elim}(k,L)` at $`\sigma''`. Agreement passes to $`\mathrm{live}(k,L)`. Apply $`P(D_1)` at $`X=L`, $`\sigma_3=\sigma''` to get $`\sigma'''` with $`\sigma''\vdash\mathrm{elim}(k,L)\Downarrow\sigma'''` and $`\sigma'|_L=\sigma'''|_L`. The conditional rule finishes the case.

*Loop exit.* Suppose $`D` ends with the loop exit rule. Then $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1` (we write $`c_1` for the body because $`c` names the whole command), $`B(b,\sigma)=\mathsf{false}` and $`\sigma'=\sigma`. Fix $`L` and $`\sigma''`, let $`H=\mathrm{live}(W,L)`, and assume $`\sigma|_H=\sigma''|_H`. Then $`\mathrm{elim}(W,L)=\mathsf{while}\ b\ \mathsf{do}\ \mathrm{elim}(c_1,H)`. By inclusion (1), $`\mathrm{FV}(b)\subseteq H`, so Lemma A.7.1 gives $`B(b,\sigma'')=\mathsf{false}`. The loop exit rule gives $`\sigma''\vdash\mathrm{elim}(W,L)\Downarrow\sigma''`. Take $`\sigma'''=\sigma''`. By inclusion (2), $`L\subseteq H`, so $`\sigma'|_L=\sigma|_L=\sigma''|_L`.

*Loop iteration.* Suppose $`D` ends with the loop iteration rule. Then $`c=W` as above, $`B(b,\sigma)=\mathsf{true}`, and the premises are $`D_1:\sigma\vdash c_1\Downarrow\sigma_1` and $`D_2:\sigma_1\vdash W\Downarrow\sigma'`. The hypotheses are

$$`\begin{aligned}
P(D_1)&:\ \forall X,\ \forall\sigma_3,\ \sigma|_{\mathrm{live}(c_1,X)}=\sigma_3|_{\mathrm{live}(c_1,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(c_1,X)\Downarrow\sigma_4\bigr)\land\sigma_1|_X=\sigma_4|_X,\\
P(D_2)&:\ \forall X,\ \forall\sigma_3,\ \sigma_1|_{\mathrm{live}(W,X)}=\sigma_3|_{\mathrm{live}(W,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(W,X)\Downarrow\sigma_4\bigr)\land\sigma'|_X=\sigma_4|_X.
\end{aligned}`

Fix $`L` and $`\sigma''`, let $`H=\mathrm{live}(W,L)`, and assume $`\sigma|_H=\sigma''|_H`. We must show that some $`\sigma'''` satisfies $`\sigma''\vdash\mathrm{elim}(W,L)\Downarrow\sigma'''` and $`\sigma'|_L=\sigma'''|_L`.

1. By inclusion (1), $`\mathrm{FV}(b)\subseteq H`, so Lemma A.7.1 gives $`B(b,\sigma'')=\mathsf{true}`.
2. By inclusion (3), $`\mathrm{live}(c_1,H)\subseteq H`, so agreement passes to $`\mathrm{live}(c_1,H)`. Apply $`P(D_1)` at $`X=H`, $`\sigma_3=\sigma''`. This gives $`\sigma_2` with $`\sigma''\vdash\mathrm{elim}(c_1,H)\Downarrow\sigma_2` and $`\sigma_1|_H=\sigma_2|_H`.
3. Since $`H=\mathrm{live}(W,L)`, apply $`P(D_2)` at $`X=L`, $`\sigma_3=\sigma_2`. This gives $`\sigma'''` with $`\sigma_2\vdash\mathrm{elim}(W,L)\Downarrow\sigma'''` and $`\sigma'|_L=\sigma'''|_L`.
4. The loop iteration rule for $`\mathsf{while}\ b\ \mathsf{do}\ \mathrm{elim}(c_1,H)`, with steps 1–3, gives $`\sigma''\vdash\mathrm{elim}(W,L)\Downarrow\sigma'''`.

The hypothesis $`P(D_2)` concerns the same loop $`W`. Induction on command syntax would not supply it.

This proves $`P(D)` for every derivation $`D`. Given the premises of Theorem A.7.2, apply $`P(D)` to $`L` and $`\sigma''`. $`\square`

# A.7.3 What the theorem does not say
%%%
tag := "app-a7-s3"
number := false
%%%

Theorem A.7.2 starts from a terminating run of the original command. If $`c` has no terminating run from $`\sigma`, the theorem says nothing about $`\mathrm{elim}(c,L)` from $`\sigma''`. It also goes in one direction only, from a run of $`c` to a run of $`\mathrm{elim}(c,L)`. Nipkow and Klein prove the converse direction for their optimizer as Lemma 10.20. [Chapter 13](chapter-13/index.html) collects the premises and observations of this theorem and of the earlier correctness theorems.

The final states agree on $`L`, and in general nowhere else. In §A.7.1 they differ at $`x` and at $`w`. [Chapter 6, Definition 6.2](chapter-06/index.html#ch06-s1) calls two commands equivalent only when their final states are equal. Theorem A.7.2 compares the names in $`L` only.

Expressions and guards always terminate and change no state. So deleting a dead assignment can change only the final value of a name outside $`L`. If evaluating an expression could also print or fail, the deletion could remove that effect (Exercise A.7.4).

Compare [Definition 6.2](chapter-06/index.html#ch06-s1): it asks for the same terminating pairs in both directions and observes all names. Theorem A.7.2 starts with an original execution, requires initial agreement on the names selected by liveness, and constructs a transformed execution with final agreement on $`L`. An inclusion of complete target behaviors in source behaviors would quantify in the other direction and would need a definition of what counts as a behavior.

# Exercises
%%%
tag := "app-a7-s4"
number := false
%%%

*A.7.1.* Observe $`L=\{x,z\}` after $`c_0`. Compute the set at each program point from the end. Which assignments does $`\mathrm{elim}(c_0,L)` keep? On which names must the initial states agree?

*A.7.2.* Exchange the first two assignments: $`z:=y+2;\ (y:=x+1;\ x:=w)`, with $`L=\{z\}`. Compute the sets and the transformed command. Which initial value determines the final value of $`z`?

*A.7.3.* A proposed analysis returns $`H'=\mathrm{FV}(b)\cup L` for every loop. It satisfies inclusions (1) and (2) of Theorem A.6.6. Take $`L=\{z\}` and $`W=\mathsf{while}\ g\le 0\ \mathsf{do}\ (z:=y;\ g:=g+1)`, with $`g,y,z` distinct, and transform the body with $`H'`. Find states $`\sigma,\sigma''` that agree on $`H'` for which the conclusion of Theorem A.7.2 fails. Which step of the loop iteration case breaks?

*A.7.4.* Suppose evaluating an expression could also print a value. Give a dead assignment whose deletion changes what is printed. What must a correctness theorem for that language compare besides the names in $`L`?

*Further problem.* Let $`c` contain no loop. Prove $`\mathrm{live}(\mathrm{elim}(c,L),L)=\mathrm{live}(c,L)` and $`\mathrm{elim}(\mathrm{elim}(c,L),L)=\mathrm{elim}(c,L)` for every $`L`. Explain why the first claim is needed in the sequence case of the second.

::::proofExercise
Prove Theorem A.7.2 for $`x:=e`. Compare the final states on $`L` both when $`x\in L` and when $`x\notin L`.

:::disclosure
Proof outline

Induct on $`D:\sigma\vdash c\Downarrow\sigma'` with $`P(D)\coloneqq\forall L,\ \forall\sigma'',\ \sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}\Rightarrow\exists\sigma''',\ (\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma''')\land\sigma'|_L=\sigma'''|_L`. Keep $`L` and $`\sigma''` inside $`P(D)`: the sequence case applies the first hypothesis at the set $`\mathrm{live}(c_2,L)`, and the loop iteration case applies the body hypothesis at the loop-head set. Lemma A.7.1 compares guards. The loop cases use only the three inclusions of Theorem A.6.6.
:::
::::

# Reading for the Seminar
%%%
tag := "app-a7-s5"
number := false
%%%

*Definitions · 10 minutes.* Compute the sets of $`c_0` from the end towards the start. Mark the dead assignment and write $`\mathrm{elim}(c_0,\{z\})`.

*Joint proof · 30 minutes.* Prove the assignment case, both subcases, with two different initial states $`\sigma` and $`\sigma''`. Then do the sequence case and point to the hypothesis that is applied at a set other than $`L`.

*Proof review · 20 minutes.* Rerun the example of §A.7.1 with other values of $`\sigma''` at $`y`, $`z` and $`w`. In the loop iteration case, name the inclusion of Theorem A.6.6 used by each step. Exercise A.7.3 shows what happens without inclusion (3).

*Facilitator’s hint.* In the dead subcase, fix an observed name $`y`. The fact $`y\neq x` is exactly what lets the two final lookups be compared.

# Solutions and Further Reading
%%%
tag := "app-a7-s6"
number := false
%%%

*A.7.1.* Before $`x:=w`: $`x\in L`, so the set is $`\{z\}\cup\{w\}=\{z,w\}`. Before $`z:=y+2`: $`\{w\}\cup\{y\}=\{y,w\}`. Before $`y:=x+1`: $`\{w\}\cup\{x\}=\{x,w\}`. All three assignments are kept, so $`\mathrm{elim}(c_0,L)=c_0`. The initial states must agree on $`x` and $`w`.

*A.7.2.* Before $`x:=w` the set is $`\{z\}`, since $`x\notin\{z\}`. Before $`y:=x+1` it is again $`\{z\}`, since $`y\notin\{z\}`. Before $`z:=y+2` it is $`\{y\}`. The transformed command is $`z:=y+2;\ (\mathsf{skip};\ \mathsf{skip})`. The final $`z` is the initial $`y` plus 2. The initial $`x` does not matter.

*A.7.3.* Here $`H'=\{g,z\}`. The body has $`\mathrm{live}(g:=g+1,H')=\{g,z\}` and $`\mathrm{live}(z:=y,\{g,z\})=\{g,y\}`. Both assignments are kept, so the transformed loop is $`W` itself. Let $`\sigma` and $`\sigma''` hold $`0` at $`g` and at $`z`, with $`\sigma(y)=1` and $`\sigma''(y)=2`. They agree on $`H'`. Each run performs one iteration and stops with $`g=1`. The final values of $`z` are $`1` and $`2`. By Chapter 3, Theorem 3.7, the run from $`\sigma''` is unique, so no state $`\sigma'''` satisfies the conclusion. Step 2 of the loop iteration case breaks: it needs agreement on $`\mathrm{live}(c_1,H')=\{g,y\}`, and agreement on $`H'` says nothing about $`y`. Inclusion (3) of Theorem A.6.6 is what step 2 uses.

*A.7.4.* Take $`L=\varnothing` and an assignment $`x:=e`, where evaluating $`e` prints a value. Then $`\mathrm{elim}(x:=e,\varnothing)=\mathsf{skip}`. The original prints and the transformed command does not, yet the final states agree on $`\varnothing`. A correctness theorem must also compare the printed output. If expressions could fail, Theorem A.7.2 would still speak only of runs in which the original terminates. The transformed command could then succeed from a state where the original fails.

*Further problem.* Use structural induction on $`c`, with both claims quantified over all $`L`. Skip is fixed by both functions. A dead assignment becomes skip, and $`\mathrm{live}(\mathsf{skip},L)=L=\mathrm{live}(x:=e,L)`. A kept assignment is unchanged. For a conditional, the guard is kept, and the two branch hypotheses give equal sets and fixed branches. For $`c_1;c_2`, write $`M=\mathrm{live}(c_2,L)`. On the second pass the first command is transformed with $`\mathrm{live}(\mathrm{elim}(c_2,L),L)`, which equals $`M` by the first claim for $`c_2`. Then the hypotheses for $`c_1` at $`M` and for $`c_2` at $`L` give both claims. For loops the computed loop-head set needs a separate argument. _Concrete Semantics_, Exercise 10.13, treats loops for a liveness defined by a least fixed point.

*Further reading.* Nipkow and Klein, _Concrete Semantics_, §§10.3–10.4, pp. 164–177. Theorem 10.18 (p. 168) is Theorem A.7.2 for the identity transformation: it proves the liveness analysis itself correct. Lemma 10.20 (p. 170) is the converse direction. Corollary 10.21 (p. 171) observes every name and combines both directions into equivalence in the sense of [Chapter 6, Definition 6.2](chapter-06/index.html#ch06-s1). With a finite $`L`, Theorem A.7.2 gives one of the two inclusions of that equivalence when $`\sigma''=\sigma` and $`L` contains every name assigned in $`c`. The proof also needs the fact that a command does not change a name it never assigns. [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf#page=174)

Xavier Leroy’s _Compiler Verification_ course, Lean 4 port by Wojciech Różowski, part 10, liveness analysis and dead code elimination. Compare its proof of the loop iteration case with the four steps above. [Lean course](https://github.com/leanprover/LeroyCompilerVerificationCourse/tree/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01)

# Sources and Formalization
%%%
tag := "app-a7-notes"
number := false
%%%

Definition A.7.1 is the dead-code elimination of Xavier Leroy’s compiler verification course (Lean port), on the IMP of the language card. Lemma A.7.1 and Theorem A.7.2 are its lemma on guards and its correctness theorem for terminating runs. The Lean proof assumes one fact about finite sets as an axiom, stated in §A.7.2. Nipkow and Klein prove the same statement for their optimizer in _Concrete Semantics_, §10.3.3, and note in §10.4.1 that the statement and its proof carry over to the liveness used here. [Source and proof references](imp-card/index.html#imp-sources) · [Concrete Semantics, §10.3.3, p. 170](https://concrete-semantics.org/concrete-semantics.pdf#page=180)

* *Lemma A.7.1.* Externally checked: the statement matches a declaration of Leroy’s course ([`beval_agree`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L171) · [IMP card references](imp-card/index.html#imp-sources)).
* *Theorem A.7.2.* Corresponds to CS Lemma 10.19. Externally checked: the statement matches a declaration of Leroy’s course ([`dce_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L208) · [IMP card references](imp-card/index.html#imp-sources)).
