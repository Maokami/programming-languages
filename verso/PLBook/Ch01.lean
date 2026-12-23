import PLBook.Disclosure
import PLBook.IMP.Arithmetic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Arithmetic Expressions" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

:::chapterGuide
*In this chapter.* Part 1 · arithmetic expressions, introducing both operational semantics and denotational semantics in miniature.

*Prerequisites.* Only programming experience is assumed; structural induction and inference rules are introduced here from scratch.

*Next.* [Chapter 2](chapter-02/index.html) builds Boolean guards, commands, and big-step execution rules on top of these expressions and states.
:::

*Lean 4* · [Arithmetic.lean](lean/Arithmetic.html) (4 theorems)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [abstract syntax](glossary/index.html#term-abstract-syntax)
  * —
  * A tree with a constructor at each node.
  * [Chapter 1](chapter-01/index.html#ch01-s1)
*
  * [arithmetic expression](glossary/index.html#term-arithmetic-expression)
  * $`e`
  * The input syntax for arithmetic evaluation.
  * [IMP card](imp-card/index.html#imp-a1)
*
  * [IMP state](glossary/index.html#term-imp-state)
  * $`\sigma`
  * Supplies an integer for every variable name.
  * [Chapter 1](chapter-01/index.html#ch01-s1)
*
  * [evaluation function](glossary/index.html#term-evaluation-function)
  * $`\mathrm{eval}(e,\sigma)`
  * Computes the integer value of an expression.
  * [Chapter 1](chapter-01/index.html#ch01-s2)
*
  * [evaluation judgment](glossary/index.html#term-evaluation-judgment)
  * $`\sigma\vdash e\Downarrow n`
  * A claim established by a finite tree of rules.
  * [Chapter 1](chapter-01/index.html#ch01-s4)
*
  * [structural induction](glossary/index.html#term-structural-induction)
  * $`P(e)`
  * Assume the property for immediate children and prove it for their parent.
  * [Chapter 1](chapter-01/index.html#ch01-s1)
:::

Let us design a language for a calculator. It has integers, variables, addition, and subtraction. We can already write $`x+4`, then use that whole expression in another one, such as $`(x+4)-(y+1)`. We can keep doing this for as long as we like. How could we write a calculator that handles every expression we can build this way?

Take the second expression with $`x=3` and $`y=1`. The sum on the left is $`7` and the sum on the right is $`2`, so the difference is $`5`. Suppose we replace $`x+4` with a longer expression. Finding its value may take more work, but the last step is still the same. Once we have the two values, we subtract the one on the right from the one on the left.

# Abstract syntax and states
%%%
tag := "ch01-s1"
%%%

*Reading the notation.* Before we begin, the short table below explains the standard mathematical symbols used throughout this chapter; the [IMP language card](imp-card/index.html#imp-a1) collects the full grammar and rule summary for reference.

:::table +header
*
  * Symbol
  * Read as
  * First example in this chapter
*
  * $`\forall`, $`\in`
  * “for every”, “is in” (set membership)
  * $`\forall e\in E,\ P(e)`: for every expression $`e` in the set $`E`, $`P(e)` holds
*
  * $`\to`, $`\times`
  * function arrow, pair of inputs
  * $`\mathrm{eval}:E\times\Sigma\to\mathbb Z`: takes an expression and a state, returns an integer
*
  * $`\mapsto`
  * “maps to” (function value or state update)
  * $`\sigma[x\mapsto n]`: state agreeing with $`\sigma` everywhere except $`x`, where its value is $`n`
*
  * $`\vdash`, $`\Downarrow`
  * “under state …”, “evaluates to”
  * $`\sigma\vdash e\Downarrow n`: in state $`\sigma`, expression $`e` evaluates to integer $`n`
:::

*Definition 1.1 (Arithmetic expressions).* Let $`x` range over variable names (strings) and $`n` over mathematical integers. An arithmetic expression is a finite tree. Every expression in this chapter is arithmetic, so from here on we write “expression” for “arithmetic expression”. An integer or a variable name stands on its own. In the tree it is a *leaf*, a node with no children. To make a larger tree, join two expression trees under a plus or minus sign:

$$`e ::= n \mid x \mid (e_1+e_2) \mid (e_1-e_2).`

The line above tells us which expressions we can write for this calculator. Both $`4` and $`x` are expressions. Adding or subtracting two expressions gives us another expression. We can therefore use all of $`x+4` inside a larger expression, such as $`(x+4)-1`. The letters $`e_1` and $`e_2` mark places where expressions we have already built can go.

Read $`::=` as “has one of the following forms”. Each vertical bar separates two alternatives. Listing the forms this way is *BNF-style notation* (Backus–Naur Form). Letters that stand for objects in the grammar are called *metavariables*. Here $`e` stands for an expression, $`n` for an integer, and $`x` for a variable name. In the example $`x+4`, the letter names one particular variable. An integer written directly in an expression is a *literal*. A negative literal is a single leaf, whereas subtraction joins two trees.

Each of the four alternatives gives a way to build an expression. Such a building operation is called a *constructor*. An integer gives the leaf $`\operatorname{lit}(n)`; a name gives the leaf $`\operatorname{var}(x)`. With two expression trees we can build either $`\operatorname{add}(e_1,e_2)` or $`\operatorname{sub}(e_1,e_2)`. For instance, writing $`x + 4` builds the tree $`\operatorname{add}\left( {\operatorname{var}(x),\operatorname{lit}(4)} \right)`. We can draw it before we know the value of the variable:

$$`\begin{matrix} & \operatorname{add} & \\ \swarrow & & \searrow \\ \operatorname{var}(x) & & \operatorname{lit}(4) \end{matrix}`

The characters we write, including parentheses, are *concrete syntax*. The tree they specify is *abstract syntax*. The three different concrete spellings `x+4`, `x + 4` and `(x+4)` vary in spacing or parentheses and all specify the tree drawn above.

:::ch01SyntaxFigure
*Figure 1.1 (Concrete syntax and abstract syntax trees).* Top: `x+4`, `x + 4` and `(x+4)` differ in spacing or outer parentheses yet parse to the same tree $`\operatorname{add}(\operatorname{var}(x),\operatorname{lit}(4))`. Bottom: grouping parentheses in `(x - 4) + 1` and `x - (4 + 1)` determine the tree hierarchy (roots $`\operatorname{add}` versus $`\operatorname{sub}`), then disappear once the tree is built.
:::

Every expression has exactly one outermost constructor, and the children of a binary node are uniquely determined and ordered. So in a definition or proof by cases on the root, each expression falls under exactly one case. Write $`V=\mathrm{Name}` for the set of strings, $`\mathbb Z` for the set of integers and $`E` for the set of expression trees.

This is an *inductive definition*: expressions are exactly the trees obtained by finitely many applications of the four constructors. Equivalently, they form the smallest set of trees closed under these constructors. The induction principle follows this construction.

Unpacking those two phrases makes the definition concrete. Saying a set of trees is _closed_ under the four constructors means it contains every leaf $`\operatorname{lit}(n)` and $`\operatorname{var}(x)`, and whenever two trees lie in the set, joining them with $`\operatorname{add}` or $`\operatorname{sub}` keeps the result inside the set. Why _smallest_? The set $`T` of _all_ finite and infinite trees—including endless chains such as $`\operatorname{add}(\operatorname{lit}(1),\operatorname{add}(\operatorname{lit}(1),\ldots))`—is still closed under every constructor, yet it is not the smallest; taking the smallest closed set discards infinite trees and leaves exactly the finite trees built from leaves in finitely many steps.

How can we show that something holds for every expression we can build? In the tree for $`x+4`, there are two leaves, $`x` and $`4`, and one addition. Try $`(x+4)-1`: now there are three leaves and two operations. Does every expression have one more leaf than it has operations?

An integer or a variable on its own has one leaf and no operations. Now take two expressions, each with one more leaf than it has operations. Joining them keeps all their leaves. Together the two trees had two more leaves than operations, but we have just added one operation at the root, so the leaves now outnumber the operations by one. The same count works for a sum and for a difference. This covers every way to build an expression.

This way of proving a claim by following the construction of the input is *structural induction*. We can use it for other claims too. Write $`P(e)` for the claim we want to prove about expression $`e`. In our example it says that $`e` has one more leaf than it has operations. The property $`P` is the *induction property*. When we join two expressions, the claims $`P(e_1)` and $`P(e_2)` about the two parts are our *induction hypotheses*. To prove $`\forall e\in E,\ P(e)`, it suffices to establish the following four cases.

$$`\begin{aligned}
&P(n)\ \text{for every integer}\ n,\qquad P(x)\ \text{for every name}\ x,\\
&P(e_1)\land P(e_2)\Rightarrow P(e_1+e_2)\ \text{ and }\ P(e_1)\land P(e_2)\Rightarrow P(e_1-e_2)\ \text{ for all}\ e_1,e_2.
\end{aligned}`

Here $`\land` reads “and” and $`\Rightarrow` (also written $`\Longrightarrow`) reads “implies”. Why may the binary cases assume $`P(e_1)` and $`P(e_2)`? Take $`x+4`. The leaf cases give $`P(\operatorname{var}(x))` and $`P(\operatorname{lit}(4))`, and the addition case turns these into $`P(x+4)`. Every expression is built from its leaves in finitely many such steps, so the four cases reach every node. The induction hypotheses are the claims already obtained for the children.

*Definition 1.2 (States).* An IMP program starts in an initial state supplied as input. In our model this state assigns an integer to every variable name. Reading a variable before the program first assigns to it gives the value supplied by the initial state. Each state is a function defined on every name, that is, a *total function* $`\sigma:\mathrm{Name}\to\mathbb Z`. Write $`\Sigma` for the set of states. The update $`\sigma[x\mapsto n]` is the function whose value at $`x` is $`n` and whose value at each other name $`y` is $`\sigma(y)`. Equality of states means equality at every name.

For example, let $`\sigma` return $`3` at $`x` and $`0` everywhere else, including at names such as $`y` that do not occur in $`x+4`. The zeros are a choice for this example. Another initial state can assign different integers to those names. The symbol $`x` is an element of $`V`, the tree $`\operatorname{var}(x)` is an element of $`E`, and the value $`\sigma(x) = 3` is an element of $`\mathbb{Z}`. Only the last of these depends on the chosen state.

An update builds a new state and leaves $`\sigma` unchanged: $`\sigma[x\mapsto 8]` has value $`8` at $`x` and $`\sigma(y)` at every other name $`y`, while $`\sigma(x)` is still $`3`.

# Evaluation
%%%
tag := "ch01-s2"
%%%

*Definition 1.3 (Evaluation).* The evaluation function $`\mathrm{eval}` takes an expression and a state and returns an integer. The four equations below define it, one for each constructor. An integer literal has the value it represents. A variable has the value assigned to its name by the state. For a sum or a difference, evaluate both operands in the same state. For a sum, add their values. For a difference, subtract the right value from the left.

$$`\begin{aligned}
\mathrm{eval}(n,\sigma)&=n\\
\mathrm{eval}(x,\sigma)&=\sigma(x)\\
\mathrm{eval}(e_1+e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)\\
\mathrm{eval}(e_1-e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma).
\end{aligned}`

Here $`\mathrm{eval}:E\times\Sigma\to\mathbb Z`. The first argument is a tree written in the concrete syntax of the *object language*, the language we are studying. The equations themselves are in the *metalanguage*, the mathematics we use to describe that language. In the first argument on the left, $`n`, $`x` and $`e_1+e_2` are the trees $`\operatorname{lit}(n)`, $`\operatorname{var}(x)` and $`\operatorname{add}(e_1,e_2)` from §1.1, with the same constructors used in the Lean formalization. On the right, $`n` is an integer, $`x` in $`\sigma(x)` is a name, and $`+` adds two integers.

The previous section defined which expressions we can build. Evaluation now gives each expression a meaning. For a fixed expression $`e`, the function $`\sigma\mapsto\mathrm{eval}(e,\sigma)` takes a state and returns an integer, and we regard this function as the meaning of $`e`. The meaning of a sum is computed only from the meanings of its two operands, and the same holds for a difference. For example, the value of $`x+4` in a state $`\sigma` uses only the value $`\sigma(x)` of $`x` and the value $`4` of the literal $`4`, and then adds them. This property is called *compositionality*. Giving syntax mathematical meanings in a compositional way is called *denotational semantics*; here the meanings are functions from states to integers. The evaluation function is one such assignment of meanings; it is not another name for the whole approach. Table 1.1 in §1.3 compares this function directly with the evaluation rules, and the further reading “Syntax and meaning” discusses the notation $`\llbracket e\rrbracket` in more detail.

Each equation follows the way the expression was built. At a sum or a difference, $`\mathrm{eval}` calls itself on the *immediate children* of the expression, the two subtrees directly below its root. At a leaf it returns a value without a recursive call. Defining a function in this way is called *structural recursion*. Each call is on a smaller tree, so on any finite expression the computation reaches leaves whose values are already determined. The four equations therefore determine a unique total function.

Structural recursion defines a value at a parent from the values at its children. Structural induction proves a property at a parent using the induction hypotheses for its children. Both follow the same constructors in the inductive definition. [Chapter 32 (initial algebras and folds)](chapter-32/index.html#ch32-s1) studies this pattern of recursion and its uniqueness more generally.

*Example 1.4.* If $`\sigma(x) = 3`, then

$$`\begin{aligned}
\mathrm{eval}(x+4,\sigma)
&=\mathrm{eval}(x,\sigma)+\mathrm{eval}(4,\sigma)&&\text{by the addition equation}\\
&=3+4=7&&\text{by the variable and literal equations.}
\end{aligned}`

In $`\sigma[x\mapsto8]` only the lookup at $`x` changes, and the result is $`8+4=12`.

# Evaluation judgments
%%%
tag := "ch01-s4"
%%%

The previous section defined a function that takes an expression and a state and returns an integer. Now we define the meaning of an expression in a different way.

Suppose the value of $`x` in the state is $`3`. If we know that $`x` has value $`3` and that $`4` has value $`4`, we obtain a new fact: $`x+4` has value $`7`. A rule that says which new claims we may obtain from claims already established is an *inference rule*. With such rules we can define which expression evaluates to which value without calling the evaluation function. Some claims are obtained at once, with no other claims needed. Others are obtained by combining claims obtained earlier. In this section we define an evaluation relation in this way. Whether it agrees with the evaluation function of the previous section is proved in the next section. As the set of expressions was defined by applying constructors finitely many times, the evaluation relation is defined by applying rules finitely many times.

The claim that expression $`e` has value $`n` in state $`\sigma` is an *evaluation judgment*, written $`\sigma \vdash e \Downarrow n`. We can write down both $`\sigma\vdash x+4\Downarrow7` and $`\sigma\vdash x+4\Downarrow8`. The rules below specify which of these judgments have proofs.

We write an inference rule with its premises above the line and its conclusion below. Once every premise is justified, so is the conclusion. A rule with no premises is an *axiom*. Four rules govern evaluation. Like $`n`, the letters $`n_1` and $`n_2` stand for integers.

:::annotatedFormula
*Reading an evaluation judgment*

$$`\sigma\vdash e\Downarrow n`

* $`\sigma` supplies the variable values. Both children of a sum read this same state.
* $`e` is a piece of syntax, for example the tree $`x+4`.
* $`n` is a proposed mathematical integer result. From $`\sigma(x)=3`, the rules justify $`7`.
:::

*Definition 1.5 (Evaluation judgment).* The judgment $`\sigma\vdash e\Downarrow n` holds exactly when it can be obtained by finitely many applications of the rules below, starting with rules that have no premises. Here $`\sigma` supplies the variable values, $`e` is the expression being evaluated, and $`n` is its proposed integer result. For example, when $`\sigma(x)=3`, the rules below yield $`\sigma\vdash x+4\Downarrow 7`.

$$`\frac{}{\sigma\vdash n\Downarrow n}\qquad\frac{}{\sigma\vdash x\Downarrow\sigma(x)}`

$$`\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1+e_2\Downarrow n_1+n_2}
\qquad\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1-e_2\Downarrow n_1-n_2}`

We refer to the four rules as the literal axiom, the variable axiom, the addition rule and the subtraction rule. The letters in a rule are metavariables, just as in the grammar. Replacing each letter by one particular object at all its occurrences gives an instance of the rule. The instance of the variable axiom for our state $`\sigma` and the particular name $`x` is $`\sigma\vdash x\Downarrow \sigma(x)`, that is, $`\sigma\vdash x\Downarrow3`.

*Example 1.6.* Take $`\sigma(x) = 3`. We justify $`\sigma\vdash x+4\Downarrow7` in three steps.

1. The variable axiom gives $`\sigma \vdash x \Downarrow 3`.
2. The literal axiom with $`n:=4` gives $`\sigma \vdash 4 \Downarrow 4`.
3. The addition rule with $`e_1:=x`, $`e_2:=4`, $`n_1:=3` and $`n_2:=4` has these two judgments as its premises. Its conclusion is $`\sigma\vdash x+4\Downarrow 3+4`, that is, $`\sigma\vdash x+4\Downarrow7`.

Writing each conclusion under the judgments that justify its premises gives a tree. The integer $`7` enters only at the root, as the sum $`n_1+n_2`.

$$`\dfrac{\dfrac{\vphantom{\sigma}}{\sigma \vdash x \Downarrow 3}\qquad\dfrac{\vphantom{\sigma}}{\sigma \vdash 4 \Downarrow 4}}{\sigma \vdash x+4 \Downarrow 7}`

*Operational semantics* describes how execution proceeds. Here we use four inference rules to define the evaluation relation. Each judgment gives the result of a whole expression, as the root does for $`x+4`, so this form is called *big-step operational semantics*. [Chapter 4](chapter-04/index.html#ch04-s1) gives rules for a single step of a command. Both operational and denotational semantics can use functions or relations, as the further reading “Syntax and meaning” illustrates.

Could $`8` be justified? Read the construction backwards. Suppose any tree built in this way ends with $`\sigma\vdash x+4\Downarrow n`.

1. The axioms conclude judgments about leaves and the subtraction rule about a subtraction. So the root is the addition rule, with premises $`\sigma\vdash x\Downarrow n_1` and $`\sigma\vdash 4\Downarrow n_2` for some integers $`n_1,n_2`, and $`n=n_1+n_2`.
2. Only the variable axiom concludes a judgment about a variable, and its result is $`\sigma(x)`. So $`n_1=3`.
3. Only the literal axiom concludes a judgment about the literal $`4`. So $`n_2=4`.
4. Hence $`n=7`. No such tree ends with $`\sigma\vdash x+4\Downarrow 8`.

Both activities have names. A *derivation* is a finite tree of rule applications whose root is the judgment proved and whose children derive the premise judgments. The tree of Example 1.6 is a derivation. If $`D` is a derivation whose root is the judgment $`J`, we write $`D:J` and say that $`D` derives $`J`. The *last rule* of a derivation is the rule applied at its root. *Inversion* recovers the possible last rules of a derivation, together with the premises and equalities forced by their conclusions. The backward reading in steps 1–4 was inversion.

From here on, a statement $`\sigma\vdash e\Downarrow n`, as in Theorem 1.7, asserts that the judgment has a derivation. A phrase such as “the judgment $`\sigma\vdash x+4\Downarrow8`” only names the claim.

Each constructor appears in the conclusion of exactly one rule. So the outermost constructor in a judgment fixes the last rule of each of its derivations, as at the root for $`x+4`.

:::disclosure
Why take the least closed set?

Identify the judgment $`\sigma\vdash e\Downarrow n` with a triple $`(\sigma,e,n)\in\Sigma\times E\times\mathbb Z`. A set of triples is *closed under the rules* if it contains the conclusion of each rule instance whose premises it contains. The set of all triples is closed, yet it contains $`\sigma \vdash 4 \Downarrow 9`. Inversion rules this judgment out: only the literal axiom could be its last rule, and that axiom gives $`4`.

The triples with derivations are closed under the rules, since a rule placed under derivations of its premises gives a derivation of its conclusion. Every closed subset contains them: it contains the conclusion of each axiom at the leaves of a derivation, and then each conclusion below, down to the root. So they form the least closed subset.
:::

Thus evaluation is an *inductively defined relation*: it contains exactly the judgments derivable by the rules. Sections 1.2 and 1.3 have now given the same arithmetic expressions two independent semantics: a compositional function and an inductive big-step relation. Table 1.1 sets them side by side before §1.4 proves that they agree.

*Table 1.1 (Denotational evaluation function versus big-step operational rules).*

:::table +header
*
  * Aspect
  * Denotational: $`\mathrm{eval}(e,\sigma)` (§1.2)
  * Operational big-step: $`\sigma\vdash e\Downarrow n` (§1.3)
*
  * Kind of object
  * function $`E\times\Sigma\to\mathbb Z`
  * inductively defined relation $`\subseteq\Sigma\times E\times\mathbb Z`
*
  * How it is defined
  * structural recursion: one equation per constructor (Definition 1.3)
  * inference rules: one rule per constructor (Definition 1.5)
*
  * How meaning is built
  * compositionally from the meanings of immediate children ($`\llbracket e_1+e_2\rrbracket(\sigma)=\llbracket e_1\rrbracket(\sigma)+\llbracket e_2\rrbracket(\sigma)`)
  * by finite derivation trees built from premise derivations
*
  * Existence and uniqueness
  * automatic: structural recursion defines a unique total function
  * must be proved from the rules (Theorem 1.7, Corollary 1.8)
*
  * Main proof tool
  * structural induction on $`e`
  * inversion and induction on derivations
*
  * Try $`x+4` with $`\sigma(x)=3`
  * Use the two child values in the addition equation to compute $`7`.
  * Use the two child judgments as premises to derive $`\sigma\vdash x+4\Downarrow7`.
:::

Fix an expression and a state. Can we always derive at least one result? Could we ever derive two different results?

# Correspondence and determinacy
%%%
tag := "ch01-s5"
%%%

For $`x+4` we established two facts: the rules justify the calculator’s answer, $`7`, and they justify no other answer. Imagine leaving out the variable axiom (the rule $`\frac{}{\sigma\vdash x\Downarrow\sigma(x)}`). With $`\sigma(x)=3`, the literal axiom still gives $`\sigma\vdash 4\Downarrow 4`, but we can no longer derive the left premise $`\sigma\vdash x\Downarrow 3` of the addition rule. The evaluation function still looks up $`x` and evaluates $`x+4` to $`7`. With all four rules in place, do the two accounts agree for every expression?

The previous two sections defined two independent semantics for the same expressions. The next theorem shows that they give the same result for every expression and every state.

*Theorem 1.7 (Correspondence).* For every $`e \in E`, $`\sigma \in \Sigma`, and $`n \in {\mathbb{Z}}`,

$$`\sigma \vdash e \Downarrow n\quad\Longleftrightarrow\quad\operatorname{eval}\left( {e,\sigma} \right) = n.`

We name both directions relative to the evaluator: *soundness* says that every result justified by the rules is the computed result; *completeness* says that every computed result can be justified by the rules. The two directions start from different material.

* *Soundness (left to right).* We are _given_ a derivation $`D:\sigma\vdash e\Downarrow n`. We take it apart: its last rule and its premise derivations, which are smaller trees, are in hand. So we use induction on $`D`.
* *Completeness (right to left).* We are given only the _expression_ $`e` and must _build_ a derivation. There is none yet to take apart, but $`e` can be taken apart: its outermost constructor says which rule goes at the root, and its children say what the premises are about. So we use structural induction on $`e`.

*Induction on derivations* is structural induction for derivation trees, whose immediate subtrees are the premise derivations of the last rule. To prove $`\forall D,\ P(D)`, prove $`P(D)` when $`D` is a single axiom, and $`P(D_1)\land P(D_2)\Rightarrow P(D)` when $`D` ends with the addition or subtraction rule applied to $`D_1` and $`D_2`. Here $`P(D_1)` and $`P(D_2)` are the induction hypotheses.

Quick check. For $`(x+4)-1`, which two expressions does the subtraction rule ask you to handle? They are $`x+4` and $`1`, the immediate children. The occurrence of $`x` is a child of the sum, handled when proving the sum case. The root is the current goal. Assuming it would assume what the induction step must prove.

*Proof (from a derivation to a value).* By Definition 1.5, if $`\sigma\vdash e\Downarrow n` holds, there is a derivation $`D:\sigma\vdash e\Downarrow n`. It therefore suffices to prove the following property of every derivation. Here $`\coloneqq` means “is defined as” and $`\square` marks the end of a proof. For a derivation $`D:\sigma\vdash e\Downarrow n`, read $`\sigma`, $`e` and $`n` from its conclusion and define the property of $`D` by

$$`P(D)\coloneqq\mathrm{eval}(e,\sigma)=n.`

We prove $`P(D)` for every $`D` by induction on $`D`. In the literal and variable cases the conclusion agrees with the corresponding equation of Definition 1.3. For instance, the variable axiom concludes $`\sigma\vdash x\Downarrow\sigma(x)`, and $`\mathrm{eval}(x,\sigma)=\sigma(x)`. For addition:

1. Goal: express $`e` and $`n` through the premises. The last rule is the addition rule. Its premise derivations are $`D_1:\sigma\vdash e_1\Downarrow n_1` and $`D_2:\sigma\vdash e_2\Downarrow n_2`. Its conclusion is $`\sigma\vdash e_1+e_2\Downarrow n_1+n_2`, so $`e=e_1+e_2` and $`n=n_1+n_2`.
2. Goal: facts about the children. The two induction hypotheses are $`P(D_1):\mathrm{eval}(e_1,\sigma)=n_1` and $`P(D_2):\mathrm{eval}(e_2,\sigma)=n_2`.
3. Goal: $`\mathrm{eval}(e,\sigma)=n`. By the addition equation of Definition 1.3, then step 2, then step 1, $`\mathrm{eval}(e_1+e_2,\sigma)=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)=n_1+n_2=n`.

For subtraction, the last rule fixes $`n=n_1-n_2`. Applying the two induction hypotheses in the subtraction equation gives $`\mathrm{eval}(e_1-e_2,\sigma)=n_1-n_2=n`.

*Proof (from a value to a derivation).* Fix a state $`\sigma`. Every rule uses the state of its conclusion in its premises, so $`\sigma` stays the same throughout. By structural induction on $`e` we prove

$$`Q(e)\coloneqq \sigma\vdash e\Downarrow\mathrm{eval}(e,\sigma).`

For a literal use the literal axiom. For a variable use the variable axiom, whose result $`\sigma(x)` is $`\mathrm{eval}(x,\sigma)`. For addition:

1. Goal: derivations for the children. The induction hypotheses $`Q(e_1):\sigma\vdash e_1\Downarrow\mathrm{eval}(e_1,\sigma)` and $`Q(e_2):\sigma\vdash e_2\Downarrow\mathrm{eval}(e_2,\sigma)` supply them.
2. Goal: a derivation whose root concerns $`e_1+e_2`. Place the addition rule with $`n_1:=\mathrm{eval}(e_1,\sigma)` and $`n_2:=\mathrm{eval}(e_2,\sigma)` below these two derivations, so that their roots are its premises. Its result is $`\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)`.
3. Goal: the result that $`Q(e_1+e_2)` requires. By Definition 1.3 this integer is $`\mathrm{eval}(e_1+e_2,\sigma)`.

For subtraction, use the subtraction rule on the same two child derivations. Its result is $`\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma)=\mathrm{eval}(e_1-e_2,\sigma)`. Finally, if $`\mathrm{eval}(e,\sigma)=n`, the derivation just constructed has the required result $`n`. $`\square`

:::disclosure
Lean 4 formalization · correspondence

```signature
theorem PLBook.IMP.correspondence
    (s : PLBook.IMP.store) (e : PLBook.IMP.aexp) (n : Int) :
    PLBook.IMP.Evaluates s e n ↔ PLBook.IMP.aeval s e = n
```

The forward direction runs induction on the derivation `Evaluates s e n` and rewrites with `aeval`. The reverse direction substitutes `n = aeval s e` and runs structural induction on `e` to build the matching `Evaluates` tree. [View full proof in Arithmetic.lean](lean/Arithmetic.html#correspondence)

Note the argument order: the prose writes $`\mathrm{eval}(e,\sigma)` (expression first, state second), whereas Lean defines `aeval s e` with the state `s` first and the expression `e` second.
:::

The induction on syntax builds a derivation of the computed integer, but the theorem speaks of any candidate integer $`n`. The final sentence of the reverse proof uses the assumption $`\mathrm{eval}(e,\sigma)=n` to identify the two. For $`x+4` the construction rebuilds the tree of Example 1.6.

*Corollary 1.8 (Existence and uniqueness of results).* For every $`e\in E` and $`\sigma\in\Sigma` there is an integer $`n` with $`\sigma\vdash e\Downarrow n`, and if also $`\sigma\vdash e\Downarrow m` then $`n=m`. In words, the evaluation judgment is *total* (every expression has a result in every state) and *deterministic* (it has at most one result). These are different properties. For the semantics of commands later, determinacy can hold while totality fails.

*Proof.* Take $`n=\mathrm{eval}(e,\sigma)`. The reverse direction of Theorem 1.7 gives $`\sigma\vdash e\Downarrow n`. If $`\sigma\vdash e\Downarrow m`, the forward direction gives $`\mathrm{eval}(e,\sigma)=m`, so $`n=m`. $`\square`

:::disclosure
Lean 4 formalization · uniqueValue

```signature
theorem PLBook.IMP.uniqueValue
    (s : PLBook.IMP.store) (e : PLBook.IMP.aexp) :
    ∃ n, PLBook.IMP.Evaluates s e n ∧ ∀ m, PLBook.IMP.Evaluates s e m → n = m
```

The proof exhibits `aeval s e` as the witness, using the reverse direction of `correspondence` for existence and the forward direction for uniqueness. [View full proof in Arithmetic.lean](lean/Arithmetic.html#uniqueValue)
:::

The total function $`\mathrm{eval}` gives exactly one integer for every expression and state. For the rules, we had to prove that a result exists and is unique. Proving their agreement here prepares us to ask which properties still hold for commands. In [Chapter 2](chapter-02/index.html#ch02-s4), `while true do skip` has no final state. In the loop iteration rule, the premise about the next iteration uses the whole loop in the state reached by its body. The command tree in that premise is the same size, so the structural recursion used in Definition 1.3 cannot give an evaluator that returns a final state for every command and state. In [Exercise 3.2](chapter-03/index.html#ch03-s4), adding `choose` can give two different final states from one initial state.

# Free variables and the coincidence lemma
%%%
tag := "ch01-s3"
%%%

Do we need every value in the state to evaluate an expression? To evaluate $`x+4` we looked up $`x` in the state. Which names do we look up for $`x+(y-x)`? We look up $`x` twice and $`y` once. Nothing inside either expression gives these names a local value. Each occurrence gets its value from the surrounding state. We call these occurrences *free*, and the names at those occurrences the *free variables* of the expression. The second expression has the set of free variables $`\{x,y\}`.

*Definition 1.9 (Free variables).* The function $`\operatorname{FV}:E\rightarrow\mathcal{P}(V)` assigns a set of variable names to each expression. Here $`\mathcal{P}(V)` is the set of all subsets of $`V`, $`\varnothing` is the empty set, and $`\cup` denotes set union. Define

$$`\begin{aligned}
\mathrm{FV}(n)&=\varnothing & \mathrm{FV}(x)&=\{x\}\\
\mathrm{FV}(e_1+e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2)\\
\mathrm{FV}(e_1-e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2).
\end{aligned}`

An occurrence is one leaf labelled with a variable name. A *binder* introduces a local name within a specified part of a term, its scope. An occurrence is *free* if no enclosing binder binds it. A function parameter is a binder: in a function with parameter $`x` and body $`x+y`, the occurrence of $`y` is free and that of $`x` is not. Our four constructors introduce no binders, so every variable occurrence is free. Two occurrences of the same name contribute one element to the set. For our example, $`\mathrm{FV}(x+4)=\{x\}\cup\varnothing=\{x\}`.

For $`S \subseteq V`, let $`\sigma \rvert_{S}:S\rightarrow{\mathbb{Z}}` denote the restriction of $`\sigma` to $`S`. Thus $`\sigma \rvert_{S} = \sigma'\rvert_{S}`, read “$`\sigma` and $`\sigma'` agree on $`S`”, holds exactly when $`\sigma(x) = \sigma'(x)` for every $`x \in S`.

If a state $`\sigma'` agrees with $`\sigma` on $`\mathrm{FV}(x+4)`, that is, $`\sigma'(x)=\sigma(x)`, then

$$`\mathrm{eval}(x+4,\sigma)=\sigma(x)+4=\sigma'(x)+4=\mathrm{eval}(x+4,\sigma').`

This calculation used one fact per node: the agreement $`\sigma'(x)=\sigma(x)` at the leaf $`\operatorname{var}(x)`, no fact about the states at the leaf $`\operatorname{lit}(4)`, since a literal does not read the state, and the addition equation at the root. No single calculation covers every shape of tree. Structural induction supplies such a calculation node by node.

*Lemma 1.10 (Coincidence).* For every $`e \in E` and $`\sigma,\sigma' \in \Sigma`,

$$`\sigma \rvert_{\operatorname{FV}{(e)}} = \sigma' \rvert_{\operatorname{FV}{(e)}}\quad\Longrightarrow\quad\operatorname{eval}\left( {e,\sigma} \right) = \operatorname{eval}\left( {e,\sigma'} \right).`

:::disclosure
Proof of Lemma 1.10

*Proof.* By structural induction on $`e` we prove the property below.

$$`P(e)\ \coloneqq\ \forall \sigma,\sigma'\in\Sigma,\quad \sigma|_{\mathrm{FV}(e)}=\sigma'|_{\mathrm{FV}(e)}
\ \Longrightarrow\ \mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma').`

In each case fix $`\sigma` and $`\sigma'` that agree on $`\mathrm{FV}(e)`. The goal is $`\mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma')`.

If $`e=n`, both evaluations give $`n`. If $`e=x`, then $`\mathrm{FV}(e)=\{x\}`, so $`\sigma(x)=\sigma'(x)`, and $`\mathrm{eval}(x,\sigma)=\sigma(x)=\sigma'(x)=\mathrm{eval}(x,\sigma')`.

If $`e=e_1+e_2`, the induction hypotheses are the same statement for the two children:

$$`P(e_i):\ \forall \sigma,\sigma'\in\Sigma,\quad \sigma|_{\mathrm{FV}(e_i)}=\sigma'|_{\mathrm{FV}(e_i)}\ \Longrightarrow\ \mathrm{eval}(e_i,\sigma)=\mathrm{eval}(e_i,\sigma')\qquad(i=1,2).`

1. Goal: $`\sigma` and $`\sigma'` satisfy the left-hand sides of the implications in $`P(e_1)` and $`P(e_2)`, that is, they agree on $`\mathrm{FV}(e_1)` and on $`\mathrm{FV}(e_2)`. Each name in $`\mathrm{FV}(e_1)` lies in $`\mathrm{FV}(e)=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2)`, where $`\sigma` and $`\sigma'` agree. The same holds for $`\mathrm{FV}(e_2)`. This step uses the agreement assumed in the lemma.
2. Goal: equal values at the root. Apply the addition equation, then $`P(e_1)` and $`P(e_2)` at $`\sigma,\sigma'`, then the addition equation again.

$$`\begin{aligned}\mathrm{eval}(e_1+e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)\\ &=\mathrm{eval}(e_1,\sigma')+\mathrm{eval}(e_2,\sigma')\\ &=\mathrm{eval}(e_1+e_2,\sigma').\end{aligned}`

If $`e=e_1-e_2`, $`\mathrm{FV}(e)` is the same union, so step 1 is unchanged. Subtract the operand values in their original order to obtain

$$`\mathrm{eval}(e,\sigma)=\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma)
=\mathrm{eval}(e_1,\sigma')-\mathrm{eval}(e_2,\sigma')=\mathrm{eval}(e,\sigma').\quad\square`
:::

:::disclosure
Lean 4 formalization · coincidence

```signature
theorem PLBook.IMP.coincidence
    (e : PLBook.IMP.aexp) (s t : PLBook.IMP.store)
    (agree : ∀ x, PLBook.IMP.occurs x e → s x = t x) :
    PLBook.IMP.aeval s e = PLBook.IMP.aeval t e
```

The proof runs structural induction on `e`. For `PLUS` and `MINUS`, it restricts the `agree` assumption to each operand via `Or.inl` and `Or.inr` and rewrites with `aeval`. [View full proof in Arithmetic.lean](lean/Arithmetic.html#coincidence)
:::

Agreement on free variables is sufficient for equal results, but a free variable need not affect the result. For example,

$$`\mathrm{FV}(x-x)=\{x\},\qquad \mathrm{eval}(x-x,\sigma)=0\quad\text{for every state }\sigma.`

The evaluator reads $`x` twice, but the values cancel. Free variables describe the syntax; actual dependence concerns whether changing a name's value can change the result. The further problem gives an exact test for that dependence.

*Corollary 1.11 (State update).* For every $`e\in E`, $`\sigma\in\Sigma`, $`x\in V` and $`n\in\mathbb Z` with $`x\notin\mathrm{FV}(e)`,

$$`\operatorname{eval}\left( {e,\sigma\left\lbrack {x\mapsto n} \right\rbrack} \right) = \operatorname{eval}\left( {e,\sigma} \right).`

*Proof.* Let $`y\in\mathrm{FV}(e)`. Since $`x\notin\mathrm{FV}(e)`, $`y\neq x`, so $`\sigma[x\mapsto n](y)=\sigma(y)` by the definition of update. Thus $`\sigma[x\mapsto n]` and $`\sigma` agree on $`\mathrm{FV}(e)`. Apply Lemma 1.10. $`\square`

:::disclosure
Lean 4 formalization · updateIrrelevant

```signature
theorem PLBook.IMP.updateIrrelevant
    (s : PLBook.IMP.store) (e : PLBook.IMP.aexp) (x : PLBook.IMP.ident) (n : Int)
    (h : ¬ PLBook.IMP.occurs x e) :
    PLBook.IMP.aeval (PLBook.IMP.update x n s) e = PLBook.IMP.aeval s e
```

The proof applies `coincidence` and discharges agreement by showing that any name `y` occurring in `e` must differ from `x`, so `update x n s y = s y`. [View full proof in Arithmetic.lean](lean/Arithmetic.html#updateIrrelevant)
:::

For instance, take $`\sigma(x)=3`. Since $`y\notin\mathrm{FV}(x+4)`, Corollary 1.11 applied to the name $`y` gives $`\mathrm{eval}(x+4,\sigma[y\mapsto5])=\mathrm{eval}(x+4,\sigma)=7`. Without the hypothesis that the updated name is not free, the corollary does not hold in general: $`x\in\mathrm{FV}(x+4)`, and the update $`\sigma[x\mapsto8]` changes the value to $`12`. Even when the updated name is free, the result can stay the same, as for $`x-x` above.

# Exercises
%%%
tag := "ch01-s7"
number := false
%%%

*1.1.* Let $`e = \operatorname{add}\left( {\operatorname{var}(x),\operatorname{add}\left( {\operatorname{lit}(4),\operatorname{var}(z)} \right)} \right)`, with $`x,y,z` distinct. Suppose $`\sigma(x) = 2`, $`\sigma(y) = 9`, and $`\sigma(z) = 5`. Compute $`\operatorname{eval}\left( {e,\sigma} \right)` and $`\operatorname{FV}(e)` using their defining equations. Use Corollary 1.11 to determine $`\operatorname{eval}\left( {e,\sigma\left\lbrack {y\mapsto - 1} \right\rbrack} \right)`.

*1.2.* Let $`e = \operatorname{add}\left( {\operatorname{var}(x),\operatorname{var}(y)} \right)`, with $`x \neq y`.

1. Give two states that agree at $`x` and yield different values for $`e`.
2. Give two states that disagree at both $`x` and $`y` and yield the same value for $`e`. State the converse of Lemma 1.10 and explain why this example refutes it.

*1.3.* Write $`{\mathbb{N}} = \left\{ {0,1,2,\ldots} \right\}` for the natural numbers. Let $`E_+` be the expressions built from literals, variables and addition. For each $`x \in V`, define $`m_{x}:E_+\rightarrow{\mathbb{N}}` by structural recursion so that $`m_{x}(e)` counts the occurrences of $`x` in $`e`. Prove by structural induction that for every $`e \in E_+`, every $`\sigma \in \Sigma`, and every $`k \in {\mathbb{Z}}`,

$$`\operatorname{eval}\left( {e,\sigma\left\lbrack {x\mapsto \sigma(x) + k} \right\rbrack} \right) = \operatorname{eval}\left( {e,\sigma} \right) + k \cdot m_{x}(e).`

Call $`S \subseteq V` sufficient for $`e` if agreement on $`S` implies equal evaluations of $`e`. Use Lemma 1.10 and the equation with $`k = 1` to show that $`\operatorname{FV}(e)` is the least sufficient set under inclusion.

*1.4.* Extend the grammar with $`\operatorname{neg}(e)` for integer negation. Add one equation to Definition 1.3 and one rule to Definition 1.5. Prove the new case in each direction of Theorem 1.7. Write down exactly what your induction hypothesis supplies in each proof.

*Further problem.* Now include binary subtraction, as in Definition 1.1. Say that a name is essential to an expression if two states differing only at that name can give different values. The example $`x-x` in §1.5 shows that a free name need not be essential. Give an exact decision procedure for the full language and justify both directions.

::::proofExercise
In state $`\sigma`, let $`\sigma(x)=3`. Compute $`x+4` using the evaluation function, then draw the derivation that gives the same result.

:::disclosure
Hint

Use the addition rule. What evidence does each operand need?
:::

:::disclosure
Premises

Lookup gives $`\sigma\vdash x\Downarrow3`. The literal rule gives $`\sigma\vdash 4\Downarrow4`.
:::

:::disclosure
Conclusion

The addition rule yields $`\sigma\vdash x+4\Downarrow7`.
:::

:::disclosure
Proof outline

From a derivation with result $`n`, prove that the evaluator returns $`n` by induction on that derivation. For the converse, construct a derivation of the computed result by structural induction on the expression.
:::
::::

# Reading for the Seminar
%%%
tag := "ch01-s8"
number := false
%%%

*Definitions · 10 minutes.* Copy the addition rule from §1.3, the addition equation from §1.2 and Theorem 1.7 onto the board. Fix $`\sigma(x) = 3`. Ask one participant to compute $`x + 4` and another to justify the result by drawing the two axioms and the rule that uses them. Where does the number $`7` enter the derivation? Then ask whether $`8` could be justified, and read the tree from its root. Example 1.6 gives the board solution. The presenter covers the printed proof and rehearses the two constructions below.

*Joint proof · 30 minutes.* Divide the board into two columns. Use $`e = \operatorname{add}\left( {e_{1},e_{2}} \right)` in both. Write the given information at the top and the goal at the bottom. Leave room for participants to supply the intermediate steps.

1. *Given a derivation of* $`\sigma \vdash e \Downarrow n`. Recover its last rule. Label the two premise results $`n_1` and $`n_2`. Which fact about $`n` comes from the rule itself? What further equality comes from applying the induction hypothesis to each premise? Combine the three equalities to compute $`\operatorname{eval}\left( {e,\sigma} \right)`.
2. *Given the tree* $`e`. The goal is a derivation of $`\sigma \vdash e \Downarrow \operatorname{eval}\left( {e,\sigma} \right)`. Write the two child judgments that structural induction supplies, including their results. Use the addition rule to assemble them and check the result at the root against the goal.

*Proof review · 20 minutes.* Test the two implications. Consider two independent changes to Definition 1.5. In each case keep the evaluator and the other rules fixed, and take the least relation generated by the modified rules.

1. Delete the variable axiom. Can a derivable result disagree with the evaluator? Does every expression still have a derivation? Test $`\operatorname{var}(x)`.
2. Restore the variable axiom and add an axiom allowing $`\operatorname{lit}(0)` to evaluate to $`1` in any state. Does every computed result still have a derivation? Does every derivation give the computed result? Test $`\operatorname{lit}(0)`.

*Facilitator’s hint.* Point to the left column if someone assumes all evaluations exist. That proof starts with a derivation already in hand. In the right column, ask which rule the speaker can actually place at the root. The instructor can give this hint without taking over the induction.

# Solutions and Further Reading
%%%
tag := "ch01-s9"
number := false
%%%

*Reading for the Seminar.* Deleting the variable axiom leaves a subset of the original derivations. Every remaining derivation therefore gives the evaluator’s result, by the forward implication of Theorem 1.7 for the original rules. But no remaining rule concludes a judgment about $`\operatorname{var}(x)`, although $`\operatorname{eval}\left( {\operatorname{var}(x),\sigma} \right) = \sigma(x)`. Thus completeness fails, while soundness is preserved.

Adding the extra axiom preserves every original derivation. The reverse implication still holds. The new axiom derives $`\sigma \vdash \operatorname{lit}(0) \Downarrow 1`, while $`\operatorname{eval}\left( {\operatorname{lit}(0),\sigma} \right) = 0`. Thus soundness fails, while completeness is preserved, and the original literal axiom gives a second result for this same tree and state.

*1.1.* The evaluation equations give $`\operatorname{eval}\left( {e,\sigma} \right) = 2 + \left( {4 + 5} \right) = 11`. The free-variable equations give $`\operatorname{FV}(e) = \left\{ x \right\} \cup \left( {\varnothing \cup \left\{ z \right\}} \right) = \left\{ {x,z} \right\}`. Since $`y \notin \operatorname{FV}(e)`, Corollary 1.11 gives $`\operatorname{eval}\left( {e,\sigma\left\lbrack {y\mapsto - 1} \right\rbrack} \right) = 11`.

*1.2.* Write the coordinates in the order $`\left( {x,y} \right)` and give every other name value zero. The states $`\left( {1,2} \right)` and $`\left( {1,3} \right)` agree at $`x` but yield $`3` and $`4`. The states $`\left( {1,2} \right)` and $`\left( {2,1} \right)` both yield $`3`, although they disagree at both free names. Thus equal results at two states do not imply agreement on the free variables.

*1.3.* A literal has occurrence count zero. A variable leaf has count one if it carries $`x` and zero otherwise. At an addition, add the two counts. For a literal, the value changes by zero. For a variable, updating the state changes its value by $`k` exactly when the leaf carries $`x`. For an addition, the two induction hypotheses say the changes in its children are $`k \cdot m_{x}\left( e_{1} \right)` and $`k \cdot m_{x}\left( e_{2} \right)`. Adding these changes gives $`k \cdot m_{x}\left( {\operatorname{add}\left( {e_{1},e_{2}} \right)} \right)`.

Lemma 1.10 proves sufficiency of $`\operatorname{FV}(e)`. If a sufficient set $`S` omits some $`x \in \operatorname{FV}(e)`, then the occurrence count at $`x` is positive. Take any state and increase only its value at $`x` by one. The states agree on $`S` but the equation just proved gives different evaluation results. This contradicts sufficiency. Therefore $`\operatorname{FV}(e) \subseteq S` for every sufficient $`S`.

*1.4.* The equation is $`\operatorname{eval}\left( {\operatorname{neg}(e),\sigma} \right) = - \operatorname{eval}\left( {e,\sigma} \right)`. The new rule is

$$`\frac{\sigma \vdash e \Downarrow n_1}{\sigma \vdash \operatorname{neg}(e) \Downarrow - n_1}.`

Given a derivation ending with that rule, the induction hypothesis for its premise gives $`\operatorname{eval}\left( {e,\sigma} \right) = n_1`. The new equation yields the conclusion. Conversely, structural induction supplies a derivation with result $`\operatorname{eval}\left( {e,\sigma} \right)` for the child. Apply the new rule once to construct the goal derivation.

*Further problem.* The variable `x` occurs twice in `x − x`, yet its value is zero in every state. To decide whether a name matters, assign each name a signed integer coefficient. Its coefficient in a literal is zero. In a variable leaf it is one when the names agree and zero otherwise. Add the coefficients at an addition node and subtract the right coefficient from the left at a subtraction node.

Fix a name and two states that agree elsewhere, and let `d` be the second state's value at that name minus the first state's value there. Structural induction gives a stronger statement: the second evaluation minus the first is the coefficient times `d`. For a same-name leaf the difference is exactly `d`; at a subtraction node the two induction hypotheses give `a*d − b*d = (a−b)*d`. The literal, other-name, and addition cases follow directly from their evaluation equations. If the coefficient vanishes, the difference always vanishes. If it is nonzero, choose a state and increase that coordinate by one. The values then differ by the nonzero coefficient. This calculation also explains why the coincidence lemma (Lemma 1.10) holds in the full language although free variables need not be essential.

*Further reading · Syntax and meaning.*

*Comparison with TAPL.* In §§3.2–3.3 Pierce builds Boolean and natural-number terms inductively. A proof about a conditional has a hypothesis for each of its three immediate subterms. Our grammar has two binary constructors, so each binary induction step has two hypotheses. To recover the induction principle for a new grammar, inspect the recursive arguments of each constructor.

*The evaluator in Concrete Semantics.* In [_Concrete Semantics_, §§3.1.1–3.1.2, pp. 27–29](https://concrete-semantics.org/), Nipkow and Klein write N, V and Plus for the literal, variable and addition constructors. Their function aval first takes a tree, then a state. For example, aval (Plus (V x) (N 4)) s evaluates the tree from Example 1.4 in state s. It computes $`s(x)+4`. Section 1.2 defines the same style of evaluator for our four constructors. [Companion theory, AExp, definition of aval.](https://isabelle.in.tum.de/library/HOL/HOL-IMP/AExp.html)

*Compositional interpretation.* Table 1.1 in §1.3 summarized the contrast between the evaluation function and the big-step rules; here we look closer at the denotation notation $`\llbracket e\rrbracket` from Reynolds (§§1.1–1.2). For any expression $`e`, its *denotation* is the function $`\llbracket e\rrbracket:\Sigma\to\mathbb Z` with $`\llbracket e\rrbracket(\sigma) = \operatorname{eval}\left( {e,\sigma} \right)`: a literal denotes a constant function, a variable denotes state lookup, and addition takes two functions $`f,g:\Sigma\rightarrow{\mathbb{Z}}` to their pointwise sum $`\sigma\mapsto f(\sigma)+g(\sigma)`. As a consequence, $`x` and $`x+0` are distinct syntax trees with the same meaning, because $`\sigma(x)+0=\sigma(x)` for every state $`\sigma` (agreement in a single state would not suffice). Likewise $`x+y` and $`y+x` have the same meaning by commutativity of integer addition, while remaining distinct trees. [Chapter 7](chapter-07/index.html#ch07-s1) extends this approach to commands.

*Functions and relations in semantics.* Operational accounts include reduction semantics, definitional interpreters and abstract machines such as the [stack machine](machine-card/index.html#machine-b4). For example, a function that computes the next configuration of a deterministic machine, when there is one, gives an operational description. Inference rules are convenient here because their derivation trees support inversion and induction. A relation can also serve as a denotation. For example, a nondeterministic command can denote a set $`\llbracket c\rrbracket\subseteq\Sigma\times\Sigma` of pairs of initial and possible final states. A compositional clause for choice takes the union of the two branches’ relations.

*Further reading · Free variables.*

An expression is *closed* if its set of free variables is empty. Any two states agree on the empty set, which has no name at which they could differ. So by Lemma 1.10 a closed expression has the same value in every state.

Only the restriction of a state to the finite set of free names matters. Any two extensions of this restricted assignment to all names give the same value: take the two extensions as the states in the coincidence lemma. Thus an evaluator supplied with a full state also defines a value from just the restricted assignment, and choosing zero or any other default for the missing names gives the same result. This is why a later data-flow analysis can reason about sets of names even though the execution rules operate on complete states.

*Further reading · Judgments.*

*Notation in the source.* Winskel writes $`\langle a,\sigma\rangle \rightarrow n` (§2.2, p. 13) and $`\langle c,\sigma\rangle \rightarrow \sigma'` (§2.4, p. 19) for complete expression and command evaluations. Here the double downward arrow serves that role in both judgments. His addition rule makes the sum of the two premise results a side condition on the conclusion. Definition 1.5 writes that sum directly in the conclusion. [Winskel, §§2.2, 2.4](https://doi.org/10.7551/mitpress/3054.001.0001)

The BigStep chapter of _PLFA_ uses $`\gamma \vdash M \Downarrow V` for evaluation of a lambda term. Its $`\gamma` is an environment that binds variables to closures (terms paired with environments for their free variables). In our imperative language the object supplied to the left of the turnstile is the current state of integer variables. [PLFA, BigStep](https://plfa.github.io/BigStep/#big-step-evaluation)

*A direct proof of determinacy.* In §3.2, Proposition 3.3, Winskel proves uniqueness directly from the rules by structural induction on the expression. Here is the addition case for our grammar. Fix $`e = \operatorname{add}\left( {e_{1},e_{2}} \right)` and suppose two derivations have results $`n` and $`n'` in the same state. Inverting their last rules produces child results $`n_1,n_2` and $`n_1',n_2'`, with $`n = n_1 + n_2` and $`n' = n_1' + n_2'`. The induction hypothesis for $`e_{1}` applies to its two evaluations in this state, so $`n_1 = n_1'`. The hypothesis for $`e_{2}` gives $`n_2 = n_2'`. Hence $`n = n'`. The axiom cases force the results to be the literal or the value stored at the given name. This proof establishes uniqueness even before an evaluator has been defined. Existence is a separate assertion, supplied here by the reverse direction of Theorem 1.7.

Induction on the expression works here because each premise of a rule concerns a child of the expression in the conclusion. The forward direction of Theorem 1.7 could be proved the same way. In Chapter 2 a premise of the loop iteration rule concerns the same loop in a new state: a smaller derivation, but not a smaller command. Induction on derivations still gives a hypothesis for that premise, and induction on command syntax does not.

*Further reading · Sources.*

Glynn Winskel, [_The Formal Semantics of Programming Languages: An Introduction_](https://doi.org/10.7551/mitpress/3054.001.0001) (MIT Press, 1993). In chapter 2, [§§2.1–2.2, pp. 11–16](https://doi.org/10.7551/mitpress/3054.001.0001), read the formation rules, the definition of a state and the evaluations of a number, a location and a sum. Our grammar includes subtraction and takes strings as variable names. In chapter 3, [§3.2, Proposition 3.3, p. 30](https://doi.org/10.7551/mitpress/3054.001.0001), trace the two derivations for a sum. Proposition 3.3 proves determinacy, and Exercise 3.4 on the same page asks for existence. Theorem 1.7 of this chapter supplies both facts by relating the rules to a function. The corresponding graph equality is Winskel’s §5.3, Lemma 5.3.

Tobias Nipkow and Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), chapter 3, §§3.1.1–3.1.2, pp. 27–29. For §1.2, read from the datatype for arithmetic expressions to the equations for aval. [Isabelle theory and worked evaluations.](https://isabelle.in.tum.de/library/HOL/HOL-IMP/AExp.html)

John C. Reynolds, [_Theories of Programming Languages_](https://www.cs.cmu.edu/~jcr/tpl-toc.html) (Cambridge University Press, 1998), chapter 1, §§1.1–1.2, pp. 1–11, and §1.4, starting p. 15. For §1.2 and [Chapter 10, §10.2](chapter-10/index.html#ch10-s2). Follow how an interpretation is specified on constructors. For binding, track which variable occurrences remain free after substitution.

Benjamin C. Pierce, [_Types and Programming Languages_](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) (MIT Press, 2002), chapter 3, §§3.2–3.3, pp. 26–31. Optional for §1.1. Derive the induction cases from Pierce’s grammar, then do the same for Definition 1.1.

Xavier Leroy’s _Compiler Verification_ course, Lean 4 port by Wojciech Różowski. [Arithmetic expressions and free variables](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L14-L64). Optional for §1.5. Compare the coincidence proof there with the agreement hypothesis of Lemma 1.10.

# Sources and Formalization
%%%
tag := "ch01-notes"
number := false
%%%

The syntax, states and evaluation function follow the arithmetic fragment of Leroy’s IMP. The four evaluation rules are formulated here on that syntax. Winskel identifies the graph of an expression’s meaning, the set of pairs of a state and the value in that state, with the pairs of states and integers justified by his rules. [Source and proof references](imp-card/index.html#imp-sources) · [Winskel, §5.3, pp. 61–62](https://doi.org/10.7551/mitpress/3054.001.0001)

* *Definition 1.5.* Formulated in this book.
* *Theorem 1.7.* Formulated in this book. Corresponds to Winskel Lemma 5.3. Lean: [`correspondence`](lean/Arithmetic.html#correspondence) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 1.8.* Formulated in this book. Lean: [`uniqueValue`](lean/Arithmetic.html#uniqueValue) · [IMP card references](imp-card/index.html#imp-sources).
* *Lemma 1.10.* Formulated in this book. Lean: [`coincidence`](lean/Arithmetic.html#coincidence) · [IMP card references](imp-card/index.html#imp-sources).
* *Corollary 1.11.* Formulated in this book. Lean: [`updateIrrelevant`](lean/Arithmetic.html#updateIrrelevant) · [IMP card references](imp-card/index.html#imp-sources).
