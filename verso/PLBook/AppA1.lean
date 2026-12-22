import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Compiling Expressions to a Stack Machine" =>
%%%
tag := "app-a1"
file := "appendix-a1"
number := false
%%%

:::chapterGuide
*In this appendix.* Appendix A · preservation track on the IMP stack-machine compiler (A.1–A.3), summarized in [Chapter 13, §13.5](chapter-13/index.html#ch13-s5).

*Prerequisites.* [Chapters 1–5](chapter-01/index.html), the fold uniqueness theorem ([Chapter 32, Theorem 32.4](chapter-32/index.html#ch32-s2)), and the [stack machine card](machine-card/index.html).

*Next.* [Appendix A.2](appendix-a2/index.html) compiles Boolean guards and [Appendix A.3](appendix-a3/index.html) compiles commands; for deeper machine-checked compiler passes and optimizations, continue in the companion textbook `lean4-compiler-verification`.
:::

Compile $`x+1` to the three instructions $`\mathsf{load}(x)`, $`\mathsf{push}(1)`, $`\mathsf{plus}`. Run them with $`\sigma(x)=8`, starting from the stack $`[11]`. The stacks are $`[8,11]`, $`[1,8,11]` and $`[9,11]`. The value $`9` lands on top, and the $`11` below it is never touched. In the code for $`(x+1)+y`, the code for $`y` then starts from $`[9,11]`, a stack that already holds a partial result. A theorem about the empty initial stack alone could not justify that second run. The statement must hold for every initial stack, even though every complete program starts with an empty one.

# A.1.1 Code as a function on stacks
%%%
tag := "app-a1-s1"
number := false
%%%

The [stack machine card](machine-card/index.html#machine-b1) fixes the machine. Code is a list of instructions. A machine configuration $`\langle\mathit{pc},S,\sigma\rangle` records the position of the next instruction (the program counter), the stack of temporary values with its top on the left, and the current variable state. The compiler for expressions ([B.6](machine-card/index.html#machine-b6)) is

$$`\begin{aligned}
\mathrm{cexp}(n)&=[\mathsf{push}(n)] \qquad \mathrm{cexp}(x)=[\mathsf{load}(x)]\\
\mathrm{cexp}(e_1+e_2)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]\\
\mathrm{cexp}(e_1-e_2)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{opp},\mathsf{plus}].
\end{aligned}`

It emits only four of the nine instructions. None of the four changes the state, and each advances the program counter by one. The rule for $`\mathsf{plus}` in [B.4](machine-card/index.html#machine-b4) takes $`n_2::n_1::S` to $`(n_1+n_2)::S`. The integer pushed first is the left operand.

An integer plays three roles here. The program counter indexes instructions. An integer on the stack is a value being computed. The state gives the values of source variables, which $`\mathsf{load}` copies onto the stack. Pushing a negative literal does not move execution backwards. The contract of the expression compiler speaks about all three: the code advances the counter by its length, puts one value on the stack, and preserves the state.

Since these four instructions never jump, the program counter carries no information while they run. We can describe what a list of them does to a stack without mentioning positions. The opening run is an example: in a state with $`\sigma(x)=8`, the list $`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus}]` takes the stack $`[11]` to $`[9,11]`, one instruction at a time.

*Definition A.1.1 (Branch-free code and list execution).* Code is *branch-free* if each of its instructions is $`\mathsf{push}(n)`, $`\mathsf{load}(x)`, $`\mathsf{plus}` or $`\mathsf{opp}`. For a state $`\sigma` and branch-free code $`K`, the *list execution* $`\mathrm{run}_\sigma(K)` is the partial function from stacks to stacks defined by recursion on $`K`:

$$`\begin{aligned}
\mathrm{run}_\sigma([\,])(S)&=S\\
\mathrm{run}_\sigma(\mathsf{push}(n)::K)(S)&=\mathrm{run}_\sigma(K)(n::S)\\
\mathrm{run}_\sigma(\mathsf{load}(x)::K)(S)&=\mathrm{run}_\sigma(K)(\sigma(x)::S)\\
\mathrm{run}_\sigma(\mathsf{plus}::K)(n_2::n_1::S)&=\mathrm{run}_\sigma(K)((n_1+n_2)::S)\\
\mathrm{run}_\sigma(\mathsf{opp}::K)(n::S)&=\mathrm{run}_\sigma(K)((-n)::S).
\end{aligned}`

On a stack with fewer than two integers, $`\mathrm{run}_\sigma(\mathsf{plus}::K)` is undefined. On the empty stack, $`\mathrm{run}_\sigma(\mathsf{opp}::K)` is undefined. When the right-hand side of an equation is undefined, so is its left-hand side.

Each equation copies the effect of one rule of B.4 on the stack. In all four cases $`\mathrm{run}_\sigma(i::K)(S)=\mathrm{run}_\sigma(K)\bigl(\mathrm{run}_\sigma([i])(S)\bigr)`. A partial function is defined in [Chapter 3, §3.1](chapter-03/index.html#ch03-bridge) (Definition 3.1). Write $`f:\mathrm{Stack}\rightharpoonup\mathrm{Stack}` for a partial function from stacks to stacks. Two such functions are equal when, at every stack, both are undefined or both are defined with the same value. The composite $`f_2\circ f_1` applies $`f_1` first and then $`f_2`. It is defined at $`S` exactly when $`f_1(S)` is defined and $`f_2` is defined at $`f_1(S)`. Composition is written from right to left, while code is read from left to right.

Split $`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus}]` after its first instruction. With $`\sigma(x)=8`, the first part takes $`[11]` to $`[8,11]`, and the second part takes $`[8,11]` to $`[9,11]`. This is the result of the whole list.

*Lemma A.1.1 (Concatenation).* For every state $`\sigma` and all branch-free $`K_1,K_2`, $`\mathrm{run}_\sigma(K_1\mathbin{+\!\!+}K_2)=\mathrm{run}_\sigma(K_2)\circ\mathrm{run}_\sigma(K_1)`.

*Proof.* Fix $`\sigma` and $`K_2`. Use structural induction on the list $`K_1`, with the property

$$`Q(K_1)\ \coloneqq\ \forall S,\quad\mathrm{run}_\sigma(K_1\mathbin{+\!\!+}K_2)(S)=\mathrm{run}_\sigma(K_2)\bigl(\mathrm{run}_\sigma(K_1)(S)\bigr),`

where the two sides are undefined together. For $`K_1=[\,]` both sides are $`\mathrm{run}_\sigma(K_2)(S)`. For $`K_1=i::K'` assume $`Q(K')`. Fix $`S` and let $`S_1=\mathrm{run}_\sigma([i])(S)`. If $`S_1` is undefined, both sides are undefined. Otherwise, since $`(i::K')\mathbin{+\!\!+}K_2=i::(K'\mathbin{+\!\!+}K_2)`, the left side is $`\mathrm{run}_\sigma(i::(K'\mathbin{+\!\!+}K_2))(S)=\mathrm{run}_\sigma(K'\mathbin{+\!\!+}K_2)(S_1)`. Apply $`Q(K')` at the stack $`S_1` to rewrite this as $`\mathrm{run}_\sigma(K_2)(\mathrm{run}_\sigma(K')(S_1))`. Finally $`\mathrm{run}_\sigma(K')(S_1)=\mathrm{run}_\sigma(i::K')(S)`. $`\square`

The induction hypothesis is used at $`S_1`, not at $`S`. This is why $`Q` quantifies the stack. Nipkow and Klein use the same lemma for their execution function (CS §3.3). Concatenations of branch-free lists are branch-free, and each equation of B.6 emits only the four instructions above. By structural induction on $`e`, every $`\mathrm{cexp}(e)` is branch-free.

# A.1.2 Two functions with the same equations
%%%
tag := "app-a1-s2"
number := false
%%%

Fix a state with $`\sigma(x)=8` and take $`e=x+1`. Running the compiled code takes $`[11]` to $`[9,11]`, as in the opening example. Pushing the value $`\mathrm{eval}(x+1,\sigma)=9` also takes $`[11]` to $`[9,11]`. We want this agreement for every expression and every stack.

Fix a state $`\sigma`. Let $`A` be the set of partial functions $`\mathrm{Stack}\rightharpoonup\mathrm{Stack}`. Read four operations off the compiler:

$$`\begin{aligned}
L(n)&=(S\mapsto n::S) & V_A(x)&=(S\mapsto\sigma(x)::S)\\
P(f_1,f_2)&=\mathrm{run}_\sigma([\mathsf{plus}])\circ f_2\circ f_1 & M(f_1,f_2)&=\mathrm{run}_\sigma([\mathsf{opp},\mathsf{plus}])\circ f_2\circ f_1.
\end{aligned}`

These are operations $`L:\mathbb Z\to A`, $`V_A:V\to A` and $`P,M:A\times A\to A` as in [Chapter 32, §32.2](chapter-32/index.html#ch32-s1), where $`V` is the set of variable names and $`E` the set of expressions. In $`P(f_1,f_2)` the function $`f_1` of the left operand acts first, then $`f_2`, and then the instruction $`\mathsf{plus}`. Define two functions from expressions to $`A`:

$$`g(e)=\mathrm{run}_\sigma(\mathrm{cexp}(e)),\qquad h(e)=\bigl(S\mapsto\mathrm{eval}(e,\sigma)::S\bigr).`

The function $`g` runs the compiled code. The function $`h` pushes the value.

Read [§32.3, Theorem 32.4](chapter-32/index.html#ch32-s2) as a test for two translations of an expression tree into stack functions. One compiles and runs the tree. The other evaluates it in the source language and pushes the answer. Check that both use the same operation for each constructor. The uniqueness of the homomorphism from the initial algebra then identifies the two translations on every expression tree.

*Theorem A.1.2 (Compiled code pushes the value).* For every expression $`e`, state $`\sigma` and stack $`S`, $`\mathrm{run}_\sigma(\mathrm{cexp}(e))(S)` is defined and

$$`\mathrm{run}_\sigma(\mathrm{cexp}(e))(S)=\mathrm{eval}(e,\sigma)::S.`

*Proof.* Fix $`\sigma`. By Theorem 32.4, exactly one function $`k:E\to A` satisfies the four constructor equations

$$`k(n)=L(n),\quad k(x)=V_A(x),\quad k(e_1+e_2)=P(k(e_1),k(e_2)),\quad k(e_1-e_2)=M(k(e_1),k(e_2)).`

We show that both $`g` and $`h` satisfy them. Uniqueness then gives $`g=h`.

*Literal and variable.* By B.6 and Definition A.1.1, $`g(n)(S)=\mathrm{run}_\sigma([\mathsf{push}(n)])(S)=n::S=L(n)(S)`. By A.3, $`h(n)(S)=\mathrm{eval}(n,\sigma)::S=n::S`. In the same way $`g(x)(S)=\sigma(x)::S=h(x)(S)=V_A(x)(S)`.

*Sum.* We must show, for all expressions $`e_1,e_2`,

$$`g(e_1+e_2)=P\bigl(g(e_1),g(e_2)\bigr)\qquad\text{and}\qquad h(e_1+e_2)=P\bigl(h(e_1),h(e_2)\bigr).`

Both sides of each equation are partial functions on stacks. Fix $`e_1` and $`e_2`.

1. By B.6, $`\mathrm{cexp}(e_1+e_2)=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]`.
2. Apply Lemma A.1.1 with $`K_1=\mathrm{cexp}(e_1)` and $`K_2=\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]`. Apply it again with $`K_1=\mathrm{cexp}(e_2)` and $`K_2=[\mathsf{plus}]`. This gives $`\mathrm{run}_\sigma(\mathrm{cexp}(e_1+e_2))=\mathrm{run}_\sigma([\mathsf{plus}])\circ\mathrm{run}_\sigma(\mathrm{cexp}(e_2))\circ\mathrm{run}_\sigma(\mathrm{cexp}(e_1))`.
3. The left side is $`g(e_1+e_2)`. The right side is $`\mathrm{run}_\sigma([\mathsf{plus}])\circ g(e_2)\circ g(e_1)`, which is $`P(g(e_1),g(e_2))` by the definition of $`P`. This proves the equation for $`g`.
4. For $`h`, fix a stack $`S` and write $`n_1=\mathrm{eval}(e_1,\sigma)` and $`n_2=\mathrm{eval}(e_2,\sigma)`. By the definition of $`h`, $`h(e_1)(S)=n_1::S`.
5. Apply $`h(e_2)` to that stack: $`h(e_2)(n_1::S)=n_2::n_1::S`.
6. By Definition A.1.1, $`\mathrm{run}_\sigma([\mathsf{plus}])(n_2::n_1::S)=(n_1+n_2)::S`. Steps 4–6 compute $`P(h(e_1),h(e_2))(S)=(n_1+n_2)::S`.
7. By A.3, $`n_1+n_2=\mathrm{eval}(e_1+e_2,\sigma)`. So the stack of step 6 is $`h(e_1+e_2)(S)`. Since $`S` was arbitrary, $`h(e_1+e_2)=P(h(e_1),h(e_2))`.

No induction hypothesis appears in these steps. The induction was done once, in the proof of Theorem 32.4. Step 5 applies $`h(e_2)` to the stack $`n_1::S`, which is never empty. This is where the arbitrary stack is needed. Knowing what the code of $`e_2` does to the empty stack alone would not determine what it does to $`n_1::S`.

*Difference.* Steps 1–3 with $`[\mathsf{opp},\mathsf{plus}]` in place of $`[\mathsf{plus}]` give $`g(e_1-e_2)=M(g(e_1),g(e_2))`. For $`h`, steps 4 and 5 give $`n_2::n_1::S`. Then $`\mathrm{run}_\sigma([\mathsf{opp},\mathsf{plus}])` takes this stack to $`(-n_2)::n_1::S` and then to $`(n_1+(-n_2))::S=(n_1-n_2)::S`, which is $`h(e_1-e_2)(S)` by A.3.

Both $`g` and $`h` satisfy the four equations, so $`g=h`. Apply both sides to $`S`. Since $`h(e)(S)` is defined, so is $`g(e)(S)`, and the two stacks are equal. $`\square`

The theorem also shows that compiled code never runs out of operands, whatever stack it starts from. It constrains more than the top of the final stack. Suppose we tested compiled code only by reading the top value after a run from the empty stack. A faulty compiler whose code for a sum first discards the whole stack and then pushes the correct answer would pass every such test. A caller computing “the current result plus an older result” would then fail at its next $`\mathsf{plus}`. Theorem A.1.2 rules this out because it identifies $`g(e)` with $`h(e)` at every stack: the stack $`S` must remain below the value. Reversing the order of the two operand blocks would also pass many tests that use only addition, since integer addition is commutative. Subtraction and a nonempty stack below the operands expose these two kinds of error.

# A.1.3 From lists to positions
%%%
tag := "app-a1-s3"
number := false
%%%

Appendices A.2 and A.3 place expression code inside larger programs that contain branches. There the machine of B.4 runs with a program counter, and the code sits at a position of a larger list ([B.2](machine-card/index.html#machine-b2)). Lemma A.1.3 connects the two descriptions.

Let $`C` contain $`\mathrm{cexp}(x-(2+1))=[\mathsf{load}(x),\mathsf{push}(2),\mathsf{push}(1),\mathsf{plus},\mathsf{opp},\mathsf{plus}]` at position $`4`, and let $`\sigma(x)=8`. From $`\langle4,[11],\sigma\rangle` the machine passes through the counters $`5` to $`10` with the stacks $`[8,11]`, $`[2,8,11]`, $`[1,2,8,11]`, $`[3,8,11]`, $`[-3,8,11]` and $`[5,11]`. These are the stacks of list execution, and the final counter is $`4` plus the length six of the code. The caller’s $`11` never becomes an operand. Before the inner $`\mathsf{plus}` the stack holds three values above $`11`: the top two form the inner sum, while $`8` waits for the outer subtraction.

An occurrence of a block carries more information than its first instruction. The same push instruction may appear at several positions of $`C`. A premise saying only “the instruction at $`\mathit{pc}` is the first push” cannot justify the second push or the final $`\mathsf{plus}`. The relation $`\mathrm{at}(C,\mathit{pc},K)` splits $`C` into a prefix of length $`\mathit{pc}`, the block $`K` and a suffix. Stepping over one instruction extends the prefix by one and leaves the rest of the block intact (B.2, fact 1). No assumption about what follows the block is needed.

*Lemma A.1.3 (Bridge).* Let $`K` be branch-free. For every code $`C`, state $`\sigma`, position $`\mathit{pc}` and stacks $`S,S'`, if $`\mathrm{at}(C,\mathit{pc},K)` and $`\mathrm{run}_\sigma(K)(S)=S'`, then

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|,S',\sigma\rangle.`

*Proof.* Fix $`C` and $`\sigma`. Use structural induction on the list $`K`, with the property

$$`R(K)\ \coloneqq\ \forall\mathit{pc},S,S',\quad\mathrm{at}(C,\mathit{pc},K)\land\mathrm{run}_\sigma(K)(S)=S'\ \Longrightarrow\ C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|,S',\sigma\rangle.`

For $`K=[\,]` we have $`S'=S`, and the path with zero transitions ends at $`\mathit{pc}+0`. For $`K=i::K'` assume $`R(K')`. Let $`S_1=\mathrm{run}_\sigma([i])(S)`. It is defined, and $`\mathrm{run}_\sigma(K')(S_1)=S'`. By B.2, fact 1, $`C(\mathit{pc})=i` and $`\mathrm{at}(C,\mathit{pc}+1,K')`. Each of the four instructions has a rule in B.4 with the same effect on the stack, so $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to\langle\mathit{pc}+1,S_1,\sigma\rangle`. For example, if $`i=\mathsf{plus}` then $`S=n_2::n_1::S_0` and $`S_1=(n_1+n_2)::S_0` for some $`n_1,n_2,S_0`. Apply $`R(K')` at the counter $`\mathit{pc}+1` and the stack $`S_1` to obtain $`C\vdash\langle\mathit{pc}+1,S_1,\sigma\rangle\to^*\langle\mathit{pc}+1+|K'|,S',\sigma\rangle`. Put the transition in front of this path (B.5), and note $`|K|=1+|K'|`. $`\square`

The induction hypothesis is used at the counter $`\mathit{pc}+1` and the stack $`S_1`. If $`R` fixed the counter and the stack outside the quantifier, the hypothesis would speak about the wrong position and the wrong stack. Lemma A.1.3 needs branch-free code. A branch moves the counter to a position that list execution does not record. The instruction $`\mathsf{setvar}` changes the state, so it does not fit a function on stacks for one state. Appendix A.3 handles it with one transition after the expression code.

Now compile $`(1+2)+(4-3)` and place the code at position $`10` with the stack $`[99]`. The left operand occupies three instructions. Its code runs from counter $`10` and finishes at $`13` with $`[3,99]`. The right operand occupies four instructions: two pushes, $`\mathsf{opp}` and $`\mathsf{plus}`. Its code starts at $`13` with the new stack and finishes at $`17` with $`[1,3,99]`. The final $`\mathsf{plus}` at $`17` leaves $`[4,99]` at $`18`. The counter advanced by eight, the length of the code, and $`4=\mathrm{eval}((1+2)+(4-3),\sigma)`.

*Corollary A.1.4 (Compiled expressions on the machine).* For every code $`C`, state $`\sigma`, expression $`e`, position $`\mathit{pc}` and stack $`S`, if $`\mathrm{at}(C,\mathit{pc},\mathrm{cexp}(e))` then

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{cexp}(e)|,\ \mathrm{eval}(e,\sigma)::S,\ \sigma\rangle.`

*Proof.* The code $`\mathrm{cexp}(e)` is branch-free (§A.1.1). By Theorem A.1.2, $`\mathrm{run}_\sigma(\mathrm{cexp}(e))(S)=\mathrm{eval}(e,\sigma)::S`. Apply Lemma A.1.3 with $`K=\mathrm{cexp}(e)` and $`S'=\mathrm{eval}(e,\sigma)::S`. $`\square`

This is the correctness theorem for expressions in Leroy’s course, and it is the form that Appendices A.2 and A.3 use. It stops at the end of the block even when another instruction follows.

# Exercises
%%%
tag := "app-a1-s4"
number := false
%%%

*A.1.1.* Compile $`(x-2)+1` and run the code with $`\sigma(x)=8` from the stack $`[11]`. Which intermediate stack distinguishes it from the run of $`x-(2+1)` in §A.1.3?

*A.1.2.* Suppose we knew only that $`\mathrm{run}_\sigma(\mathrm{cexp}(e))([\,])=[\mathrm{eval}(e,\sigma)]` for every $`e`. Inside a run of $`\mathrm{cexp}(e_1+e_2)` from $`[\,]`, from which stack does the code of $`e_2` start? Explain why the known fact does not determine the result for $`e_1+e_2`. In the proof of Lemma A.1.3, at which counter and stack is the induction hypothesis used?

*A.1.3.* Suppose the compiler emitted $`\mathrm{cexp}(e_1)\mathbin{+\!\!+}[\mathsf{opp}]\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]` for a difference. Find values for which the code computes a wrong result. Which step in the proof of Theorem A.1.2 fails?

*Further problem.* Let a complete target program run the compiled block for $`e` followed by a fixed instruction sequence $`J`. Suppose that $`J`, started with the value of $`e` on top of a stack $`S` and with state $`\sigma`, reaches a machine configuration $`q`. Prove that the combined program reaches $`q`. State exactly which assumptions about the code and the counter are needed.

::::proofExercise
Prove the addition case of Theorem A.1.2. For $`e_1+e_2`, show that running the compiled code and pushing the value onto the stack satisfy the same equation.

:::disclosure
Proof outline

Fix the state. Let $`A` be the set of partial functions from stacks to stacks, with four operations read off the compiler. Check the four constructor equations for both functions, using Lemma A.1.1 for the compiled code. Theorem 32.4 identifies the two functions. Lemma A.1.3, proved by induction on the instruction list with the program counter and the stack quantified, carries the result over to the machine with positions.
:::
::::

# Reading for the Seminar
%%%
tag := "app-a1-s5"
number := false
%%%

*Definitions · 10 minutes.* Write the rules for $`\mathsf{push}`, $`\mathsf{load}`, $`\mathsf{plus}` and $`\mathsf{opp}`, each with a nonempty part of the stack below the operands. Run $`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus}]` from $`[11]`.

*Joint proof · 30 minutes.* Write the four operations on $`A`. Verify the sum equation for $`g` with Lemma A.1.1 and for $`h` by three stack updates. Conclude with Theorem 32.4.

*Proof review · 20 minutes.* Use the difference example at position $`4` to check Lemma A.1.3 and Corollary A.1.4. Use Exercise A.1.3 to find the equation that fails.

*Facilitator’s hint.* Write composition from right to left and code from left to right. In step 5 of the addition case, ask which stack $`h(e_2)` receives.

# Solutions and Further Reading
%%%
tag := "app-a1-s6"
number := false
%%%

*A.1.1.* The code is $`[\mathsf{load}(x),\mathsf{push}(2),\mathsf{opp},\mathsf{plus},\mathsf{push}(1),\mathsf{plus}]`. The stacks are $`[8,11]`, $`[2,8,11]`, $`[-2,8,11]`, $`[6,11]`, $`[1,6,11]` and $`[7,11]`. After the third instruction the stack is $`[-2,8,11]`, whereas the run of $`x-(2+1)` has $`[1,2,8,11]` there. The final values above $`11` are $`7` and $`5`.

*A.1.2.* The code of $`e_2` starts from $`[\mathrm{eval}(e_1,\sigma)]`, not from $`[\,]`. The known fact speaks only about the empty stack, so it says nothing about this run. The operation $`P` applies the function of $`e_2` to whatever stack the function of $`e_1` produced, which is why an element of $`A` must be defined at every stack. In Lemma A.1.3 the hypothesis is used at the counter $`\mathit{pc}+1` and at the stack after the first instruction. An induction property with the counter fixed at $`0` and the stack fixed at $`[\,]` would give a hypothesis about the wrong position and the wrong stack.

*A.1.3.* Take the literals $`8` and $`3`. The faulty code negates $`8`, then pushes $`3`, then adds, giving $`[-5]` instead of $`[5]`. The faulty code satisfies the difference equation for the operation $`M'(f_1,f_2)=\mathrm{run}_\sigma([\mathsf{plus}])\circ f_2\circ\mathrm{run}_\sigma([\mathsf{opp}])\circ f_1`. But $`M'(h(e_1),h(e_2))(S)=(n_2-n_1)::S`, so $`h` does not satisfy it. The difference case for $`h` fails, and Theorem 32.4 can no longer identify the two functions.

*Further problem.* Fix the same code $`C` for both paths. Let $`K=\mathrm{cexp}(e)` and assume $`\mathrm{at}(C,\mathit{pc},K)`. Assume that $`J` is placed at $`\mathit{pc}+|K|` in $`C`, and state the hypothesis about $`J` as a finite path of $`C` itself: $`C\vdash\langle\mathit{pc}+|K|,\mathrm{eval}(e,\sigma)::S,\sigma\rangle\to^*q`. Corollary A.1.4 gives the first path, ending in exactly this configuration. Joining the two paths (B.5) reaches $`q`. A path of $`J` run as a separate list from counter $`0` cannot be pasted in. Its instructions and any branch destinations must refer to positions in the common code $`C`. This small consumer of the compiler theorem explains each of its quantified parameters.

*Further reading · A direct proof.* Leroy’s course proves Corollary A.1.4 directly, by structural induction on $`e` with the counter and the stack quantified inside the induction property. In the sum case write $`\ell_1=|\mathrm{cexp}(e_1)|` and $`\ell_2=|\mathrm{cexp}(e_2)|`. By B.2, the code of $`e_1` is at $`\mathit{pc}`, the code of $`e_2` at $`\mathit{pc}+\ell_1`, and $`\mathsf{plus}` at $`\mathit{pc}+\ell_1+\ell_2`. The first induction hypothesis reaches the counter $`\mathit{pc}+\ell_1` with the stack $`n_1::S`. The second is applied at this new counter and stack, and reaches $`\mathit{pc}+\ell_1+\ell_2` with $`n_2::n_1::S`. One more transition reaches $`\mathit{pc}+\ell_1+\ell_2+1` with $`(n_1+n_2)::S`. Joining the three paths proves the sum case. The proof in this appendix separates the two concerns: Theorem 32.4 handles the stack, and Lemma A.1.3 handles the positions once for all branch-free code.

*Further reading · Sources.* Nipkow and Klein, _Concrete Semantics_, §3.3, define list execution as a total function and leave the result of an addition on a short stack unspecified. Their Exercise 3.10 asks for the partial version used here. Their Lemma 8.6 in §8.3 states the program-counter form for an extended machine. Leroy’s _Compiler Verification_ course compiles the same expressions to the machine of the stack machine card. [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf) · [Source and Lean names](machine-card/index.html#machine-sources)

# Sources and Formalization
%%%
tag := "app-a1-notes"
number := false
%%%

The instructions, transitions and compiler are those of Leroy’s course, as recorded in the stack machine card. List execution, Theorem A.1.2 and Lemma A.1.3 are formulated here. Nipkow and Klein prove the same equation for list execution of their compiler, whose expressions have no subtraction. Corollary A.1.4 is the correctness theorem for compiled expressions in Leroy’s course. [Source and Lean names](machine-card/index.html#machine-sources) · [Concrete Semantics, §3.3, p. 35](https://concrete-semantics.org/concrete-semantics.pdf)

* *Definition A.1.1.* Formulated in this book.
* *Lemma A.1.1.* Formulated in this book. Paper proof only ([§A.1.1](appendix-a1/index.html#app-a1-s1)).
* *Theorem A.1.2.* Formulated in this book. Corresponds to CS §3.3. Paper proof only ([§A.1.2](appendix-a1/index.html#app-a1-s2)).
* *Lemma A.1.3.* Formulated in this book. Paper proof only ([§A.1.3](appendix-a1/index.html#app-a1-s3)).
* *Corollary A.1.4.* Externally checked: the statement matches a declaration of Leroy’s course ([`compile_aexp_correct`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L351) · [machine-card references](machine-card/index.html#machine-sources)).
