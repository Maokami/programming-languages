import VersoManual

open Verso.Genre Manual

#doc (Manual) "Glossary" =>
%%%
tag := "glossary"
file := "glossary"
number := false
%%%

Look up a term in the part where you encountered it. Each row gives the English term, its Korean equivalent, its meaning in this book and a link to its first use.

* [Part 1 · IMP](glossary/index.html#glossary-part-1) includes program execution, proofs about commands and compilation.
* [Part 2 · Functions and Types](glossary/index.html#glossary-part-2) includes evaluation of lambda terms, type inference and references.
* [Part 3 · Logical Relations and PCF](glossary/index.html#glossary-part-3) includes representation independence and computational adequacy.

*Reading the chapter notes.* Each chapter ends with *Sources and Formalization*. Look up a result by its number. The source describes where the statement comes from. The proof note describes what has been verified. Select a Lean declaration in the note to read its proof, or browse the book’s [Lean source index](lean/index.html).

* *Formulated in this book* (자체 진술). The book formulates the statement for its own definitions.
* *Corresponds to* (대응 정리). The cited result has the same form on the source’s definitions. CS abbreviates Nipkow and Klein’s _Concrete Semantics_.
* *Source* (원전). The cited work supplies the statement.
* *Checked in Lean* (Lean으로 검사됨). The book build checks a proof of the stated result on the stated definitions.
* *Selected cases checked in Lean* (일부 경우만 Lean으로 검사됨). The build checks the cases identified in the note.
* *Externally checked* (외부에서 검사됨). The statement matches a checked declaration in the cited development. The linked card gives the repository, revision and declaration.
* *Paper proof only* (종이 증명만). The note points to the section of this book that gives the proof and identifies any sketch. When the book omits the proof, the note names the source and says “no proof in this book.”

*Numbering.* Appendices A.1, A.5 and A.7 use separate counters for definitions and results. For example, Definition A.1.1 and Lemma A.1.1 both exist. Appendices A.2, A.3, A.4 and A.6 use a single counter within each appendix, as does each of Chapters 1–37.

*Order conventions.* In [§7.4](chapter-07/index.html#ch07-s4) and [§33.2](chapter-33/index.html#ch33-s1), moving upward in the information order can make an undefined result defined. In [§A.4.1](appendix-a4/index.html#app-a4-s1), moving upward in the precision order can replace a known integer by the unknown abstract value. For type substitutions in [C.5](lambda-card/index.html#lambda-c5), the more general substitution is on the left: the right substitution factors through it.

# Part 1 · IMP
%%%
tag := "glossary-part-1"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * abstract syntax / concrete syntax
  * 추상 구문 / 구체 구문
  * The tree of program constructs / the notation used to write a program.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * BNF-style notation
  * BNF식 표기
  * A grammar notation using alternatives; here it describes the forms of abstract syntax trees.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * metavariable
  * 메타변수
  * A letter standing for an arbitrary expression, name, integer or other object in a grammar or rule.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * syntactic category
  * 구문 범주
  * A kind of phrase recognized by a grammar. For example, an if-command takes a Boolean expression as its guard and a command in each branch.
  * Chapter 2 · [A.4](imp-card/index.html#imp-a4)
*
  * inductive definition
  * 귀납적 정의
  * A definition by finite applications of constructors or rules, taking the least set closed under them.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * inductively defined relation
  * 귀납적으로 정의된 관계
  * The least relation closed under given rules; its judgments have finite derivation trees.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * completeness (evaluation rules)
  * 완전성 (평가 규칙)
  * Relative to an evaluator, every result it computes can be justified by the evaluation rules.
  * Chapter 1 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * object language / metalanguage
  * 대상 언어 / 메타언어
  * The language being described / the language used to state its syntax, rules and mathematical interpretation.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * denotation / denotational semantics
  * 표시 / 표시적 의미론
  * A program’s mathematical meaning / its definition by interpreting constructs in terms of the meanings of their parts. An IMP expression denotes a function from states to integers. For commands see [§7.1](chapter-07/index.html#ch07-s1).
  * Chapter 1 · [further reading](chapter-01/index.html#ch01-s9)
*
  * compositionality
  * 합성성
  * The meaning of a compound expression is determined by its constructor and the meanings of its immediate parts.
  * Chapter 1 · [further reading](chapter-01/index.html#ch01-s9)
*
  * operational semantics
  * 운영적 의미론
  * Rules describing the execution of programs. Big-step rules relate a computation to its result. Small-step rules relate successive configurations.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * totality
  * 전체성
  * Every input has a result in the relation. Determinacy additionally says there is at most one.
  * Chapter 1 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * arithmetic expression
  * 산술식
  * A literal, a variable, or a sum or difference of two expressions.
  * Chapter 1 · [A.1](imp-card/index.html#imp-a1)
*
  * binder
  * 바인더
  * A syntactic construct that binds occurrences of a name within its scope.
  * Chapter 1 · [§1.5](chapter-01/index.html#ch01-s3)
*
  * constructor
  * 생성자
  * An operation that builds one expression from its inputs: a literal takes an integer, a variable takes a name, and addition and subtraction each take two expression trees.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * derivation
  * 유도
  * A finite tree recording the rules and premises that establish a judgment.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * evaluation function
  * 평가 함수
  * The function computing the integer value of an arithmetic expression in a state.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * evaluation judgment
  * 평가 판단
  * The assertion that an expression evaluates to a given integer in a given state.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * free variable
  * 자유 변수
  * A variable with an occurrence outside the scope of any binder for that name.
  * Chapter 1 · [§1.5](chapter-01/index.html#ch01-s3)
*
  * IMP state
  * 상태
  * A total function from variable names to integers.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * IMP state update
  * 상태 갱신
  * The state obtained by assigning one name its specified value and preserving all other lookups.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * induction hypothesis
  * 귀납가정
  * The claim assumed for an immediate subexpression or subderivation in an induction step.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * induction on derivations
  * 유도에 대한 귀납법
  * A proof by the last rule, assuming the property for each immediate premise derivation.
  * Chapter 1 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * induction property
  * 귀납 성질
  * The statement to be proved for each object of the induction.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * inference rule
  * 추론 규칙
  * A rule licensing a conclusion once the premise judgments have been derived and any additional tests have been satisfied.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * inversion
  * 역전
  * Recovering possible last rules and their premises from the conclusion of a derivation.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * judgment
  * 판단
  * An assertion whose derivability is specified by inference rules.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * structural induction
  * 구조적 귀납법
  * A proof by constructors in which the claim may be assumed for the immediate parts.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * structural recursion
  * 구조적 재귀
  * A way to define a function by cases on how its input was built. For these finite trees, the function calls itself on immediate children (the subtrees directly below the root), and the leaf cases require no recursive call.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * variable name
  * 변수 이름
  * A string identifying a variable.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * agreement on a set
  * 집합 위의 일치 (X 위에서 일치한다)
  * $`\sigma(y)=\sigma''(y)` for every $`y\in X`; written $`\sigma|_X=\sigma''|_X`
  * Chapter 1 · [§1.5](chapter-01/index.html#ch01-s3)
*
  * big-step semantics
  * 큰걸음 의미론
  * Rules relating a complete computation to its result.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-s4). Commands in [§2.2](chapter-02/index.html#ch02-s2).
*
  * Boolean expression
  * 조건식
  * An expression whose value in a state is true or false.
  * Chapter 2 · [§2.1](chapter-02/index.html#ch02-s1)
*
  * command
  * 명령
  * An IMP program built from skip, assignment, sequencing, a conditional, or a loop.
  * Chapter 2 · [§2.1](chapter-02/index.html#ch02-s1)
*
  * derived rule
  * 파생 규칙
  * A rule whose instances follow from the defining rules.
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * execution judgment
  * 실행 판단
  * The assertion that a command started in a given state terminates in a specified state.
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * execution relation
  * 실행 관계
  * The relation $`\sigma\vdash c\Downarrow\sigma'` of Definition 2.3, as a set of triples. For one command c its pairs form Exec(c) (Chapter 6, Definition 6.2).
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * guard
  * 가드
  * The Boolean expression that controls a branch or loop.
  * Chapter 2 · [§2.1](chapter-02/index.html#ch02-s1)
*
  * height of a derivation
  * 유도의 높이
  * Zero at a rule without execution premises, and one plus the maximum height of the immediate execution subderivations otherwise.
  * Chapter 2 · [§2.4](chapter-02/index.html#ch02-s4)
*
  * sequencing
  * 순차 합성
  * Composition that uses the first command’s final state as the second command’s initial state. For state transformers, extend the second transformer strictly and compose it with the first (§7.2).
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * side condition
  * 측면 조건
  * A test that must hold for a rule to apply. In a loop rule the test computes the value of the guard.
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * command determinacy
  * 결정성
  * Uniqueness of the final state for a given command and initial state, whenever a terminating execution exists.
  * Chapter 3 · [§3.4](chapter-03/index.html#ch03-s2)
*
  * partial function and its graph
  * 부분 함수와 그 그래프
  * A function defined on a subset of its inputs, with one output at each input where it is defined. Its graph is the set of its input–output pairs.
  * Chapter 3 · [§3.5](chapter-03/index.html#ch03-s3)
*
  * configuration
  * 구성
  * A pair consisting of a residual command and the current state. In Part 2, a pair `t | μ` of a term and a store (§25.1).
  * Chapter 4 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * finite path
  * 유한 경로
  * Zero or more consecutive transitions from one configuration to another.
  * Chapter 4 · [§4.2](chapter-04/index.html#ch04-s2)
*
  * infinite path
  * 무한 경로
  * A sequence of configurations indexed by the natural numbers, with a transition at each successive pair.
  * Chapter 4 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * progress
  * 진행
  * Every configuration whose command is different from skip has a successor.
  * Chapter 4 · [§4.3](chapter-04/index.html#ch04-progress)
*
  * residual command
  * 잔여 명령
  * The command describing the work still to do.
  * Chapter 4 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * small-step semantics
  * 작은걸음 의미론
  * An operational semantics that specifies individual transitions. Paths of transitions describe runs.
  * Chapter 4 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * step-closed set
  * 걸음에 닫힌 집합
  * A set of configurations in which every member has a successor inside the same set (possibly itself).
  * Chapter 4 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * coinduction
  * 공귀납법
  * To establish an infinite IMP path, exhibit a set containing its start in which each configuration has a successor in the set.
  * Chapter 4 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * transition
  * 전이
  * A single step between configurations allowed by the small-step rules.
  * Chapter 4 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * diverge / divergence
  * 발산하다 / 발산
  * An infinite path starts at the configuration (IMP, §4.4; the machine, B.9). For a term: no normal form is reachable under the given strategy (Definition 15.10).
  * Chapter 4 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * evaluation context
  * 평가 문맥
  * A command ($`E::=\square\mid E;k`) or lambda term ($`E::=\square\mid E\,t\mid v\,E`, [§16.4](chapter-16/index.html#ch16-s4)) with a single active hole where the next small step takes place.
  * Chapter 5 · [§5.2](chapter-05/index.html#ch05-s2)
*
  * path lifting
  * 경로 올리기
  * Placing every command on a path in the same sequence context while retaining its state and each edge.
  * Chapter 5 · [§5.2](chapter-05/index.html#ch05-s2)
*
  * sequence context
  * 순차 합성 문맥
  * The operation of placing a command to the left of a fixed suffix in a sequence.
  * Chapter 5 · [§5.2](chapter-05/index.html#ch05-s2)
*
  * command context
  * 명령 문맥
  * A command with a single hole $`\square` at any subcommand position; $`C[c]` plugs $`c` into the hole.
  * Chapter 6 · [§6.4](chapter-06/index.html#ch06-s4)
*
  * congruence
  * 합동
  * An equivalence relation on commands preserved by every command constructor, and hence by every command context $`C`.
  * Chapter 6 · [§6.4](chapter-06/index.html#ch06-s4)
*
  * loop unfolding
  * 루프 펼침
  * Replacing `while b do c` by `if b then (c; while b do c) else skip`.
  * Chapter 6 · [§6.2](chapter-06/index.html#ch06-s2)
*
  * observation
  * 관찰
  * What an equivalence compares about a run. In Definition 6.2 it is the entire final state of each terminating execution.
  * Chapter 6 · [§6.1](chapter-06/index.html#ch06-s1)
*
  * refinement
  * 정제
  * With behaviors ordered by inclusion, every behavior of the implementation is permitted by the specification. The chosen observation determines which behaviors are compared.
  * Chapter 6 · [§6.1](chapter-06/index.html#ch06-s1)
*
  * program equivalence
  * 프로그램 동치
  * Two commands have the same set of initial–final state pairs.
  * Chapter 6 · [§6.1](chapter-06/index.html#ch06-s1)
*
  * bottom
  * 바닥
  * The element ⊥, which is not a state. As the result of a command it records that there is no final state (nontermination).
  * Chapter 7 · [§7.1](chapter-07/index.html#ch07-s1)
*
  * increasing sequence
  * 증가하는 열
  * r\_n ⊑ r\_\{n+1\} for every n.
  * Chapter 7 · [§7.5](chapter-07/index.html#ch07-s5)
*
  * information order
  * 정보 순서
  * An outcome is below another if it is bottom or the two are equal. Moving upward adds information. State transformers are ordered pointwise.
  * Chapter 7 · [§7.4](chapter-07/index.html#ch07-s4)
*
  * least upper bound
  * 최소 상계
  * An upper bound below every upper bound; written ⨆\_n r\_n.
  * Chapter 7 · [§7.5](chapter-07/index.html#ch07-s5)
*
  * meaning of a command
  * 명령의 의미
  * The state transformer f\_c given by Definition 7.6 (loops added in Chapter 8, Definition 8.9).
  * Chapter 7 · [§7.2](chapter-07/index.html#ch07-s2)
*
  * outcome
  * 결과
  * An element of Σ⊥ = Σ ∪ \{⊥\}: a state or bottom.
  * Chapter 7 · [§7.1](chapter-07/index.html#ch07-s1)
*
  * state transformer
  * 상태 변환기
  * A total function from states to outcomes.
  * Chapter 7 · [§7.1](chapter-07/index.html#ch07-s1)
*
  * strict extension
  * 엄격 확장
  * For a state transformer g, the function g† on outcomes with g†(⊥) = ⊥ and $`g^\dagger(\sigma')=g(\sigma')` for states $`\sigma'`.
  * Chapter 7 · [§7.2](chapter-07/index.html#ch07-s2)
*
  * upper bound
  * 상계
  * An element above every member of the sequence.
  * Chapter 7 · [§7.5](chapter-07/index.html#ch07-s5)
*
  * approximation (of a loop)
  * 근사
  * The transformer `w_n`, obtained by applying `F` n times to the transformer that is ⊥ everywhere. `n` is its stage.
  * Chapter 8 · [§8.2](chapter-08/index.html#ch08-s2)
*
  * continuous operator
  * 연속 연산자
  * A monotone operator on transformers that preserves least upper bounds of increasing sequences.
  * Chapter 8 · [§8.6](chapter-08/index.html#ch08-s6)
*
  * fixed point
  * 고정점
  * A transformer `g` with `F(g) = g`.
  * Chapter 8 · [§8.5](chapter-08/index.html#ch08-s5)
*
  * least fixed point
  * 최소 고정점
  * A fixed point that lies below every fixed point in the pointwise order.
  * Chapter 8 · [§8.5](chapter-08/index.html#ch08-s5)
*
  * stage
  * 단계
  * The index of a loop approximation in the unfolding sequence.
  * Chapter 8 · [§8.2](chapter-08/index.html#ch08-s2)
*
  * unfolding operator
  * 펼침 연산자
  * The operator `F` on transformers. It tests the guard, runs the body, and passes the body's result to a proposed loop meaning.
  * Chapter 8 · [§8.2](chapter-08/index.html#ch08-s2)
*
  * nested induction
  * 중첩 귀납법
  * An induction carried out inside one case of another induction, with the outer induction hypotheses still available.
  * Chapter 9 · [§9.3](chapter-09/index.html#ch09-s3)
*
  * relational composition
  * 관계 합성
  * The set of pairs $`(\sigma,\sigma')` such that some intermediate state $`\sigma_1` has $`(\sigma,\sigma_1)` in the first relation and $`(\sigma_1,\sigma')` in the second.
  * Chapter 9 · [§9.2](chapter-09/index.html#ch09-s2)
*
  * axiomatic semantics
  * 공리적 의미론
  * A semantics given by axioms and inference rules for assertions about programs. Hoare logic derives precondition–command–postcondition triples.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * assertion
  * 단언
  * A statement about a state that is true or false at each state.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * assertion written with expressions
  * 식으로 쓴 단언
  * An assertion φ(a\_1,…,a\_j) that reads the state only through the values of expressions.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * substitution lemma (IMP expressions)
  * 식 치환 보조정리
  * $`\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`
  * Chapter 10 · [§10.2](chapter-10/index.html#ch10-s2)
*
  * Hoare triple
  * Hoare 삼중항
  * \{P\} c \{Q\}: precondition, command, postcondition.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * partial correctness
  * 부분 정확성
  * The validity notion of Definition 10.5; it constrains only terminating executions.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * postcondition
  * 사후 조건
  * The assertion promised of every final state in a triple.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * precondition
  * 사전 조건
  * The assertion required of the initial state in a triple.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * substituted assertion
  * 치환한 단언
  * Q\[e/x\]: holds at $`\sigma` when Q holds at $`\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`.
  * Chapter 10 · [§10.4](chapter-10/index.html#ch10-s4)
*
  * substitution
  * 치환
  * a\[e/x\]: the expression a with each occurrence of x replaced once by e.
  * Chapter 10 · [§10.2](chapter-10/index.html#ch10-s2)
*
  * valid triple
  * 타당한 삼중항
  * Every terminating execution from a state satisfying P ends in a state satisfying Q.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * weakest liberal precondition
  * 최약 자유 사전 조건
  * $`\mathrm{wlp}(c,Q)`: holds at $`\sigma` when every terminating execution of c from $`\sigma` ends in Q.
  * Chapter 10 · [§10.6](chapter-10/index.html#ch10-s6)
*
  * weakest precondition
  * 최약 사전 조건
  * The weakest valid precondition for a command and postcondition: $`\mathrm{wlp}(c,Q)` for partial correctness ([§10.6](chapter-10/index.html#ch10-s6)) and $`\mathrm{wp}(c,Q)` for total correctness ([§12.6](chapter-12/index.html#ch12-s6)).
  * Chapter 10 · [§10.6](chapter-10/index.html#ch10-s6)
*
  * annotated command
  * 주석 달린 명령
  * A command whose while loops carry invariant annotations; its erasure |C| deletes the annotations.
  * Chapter 11 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * consequence rule
  * 귀결 규칙
  * The rule strengthening a precondition and weakening a postcondition.
  * Chapter 11 · [§11.3](chapter-11/index.html#ch11-s3)
*
  * derivable triple
  * 유도 가능한 삼중항
  * A triple with a finite derivation in the Hoare proof system, written ⊢\_H \{P\} c \{Q\}.
  * Chapter 11 · [§11.3](chapter-11/index.html#ch11-s3)
*
  * erasure
  * 지우기
  * |C|: the ordinary IMP command obtained by deleting invariant annotations from an annotated command C.
  * Chapter 11 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * greatest fixed point
  * 최대 고정점
  * A fixed point above every post-fixed point; $`\mathrm{wlp}(\mathsf{while}\ b\ \mathsf{do}\ c,Q)` is the greatest fixed point of the predicate unfolding operator.
  * Chapter 11 · [§11.5](chapter-11/index.html#ch11-s5)
*
  * guard assertion
  * 가드 단언
  * The assertion T\_b (resp. F\_b) holding at a state exactly when the guard's value there is true (resp. false).
  * Chapter 11 · [§11.1](chapter-11/index.html#ch11-s1)
*
  * Hoare proof system
  * Hoare 증명 체계
  * The six rules (skip, assignment, sequence, conditional, while, consequence) that derive triples without mentioning executions.
  * Chapter 11 · [§11.3](chapter-11/index.html#ch11-s3)
*
  * loop invariant
  * 루프 불변식
  * An assertion P with ⊨ \{P ∧ T\_b\} c \{P\} for the loop `while b do c`.
  * Chapter 11 · [§11.2](chapter-11/index.html#ch11-s2)
*
  * post-fixed point
  * 후고정점
  * An assertion `J` with `J ⇒ Φ(J)` (in general, `X ⊆ F(X)`); a loop invariant that also implies the postcondition `Q` on loop exit is a post-fixed point of the predicate unfolding operator `Φ` (Corollary 11.8).
  * Chapter 11 · [§11.5](chapter-11/index.html#ch11-s5)
*
  * relative completeness (Hoare logic)
  * 상대적 완전성
  * Every valid expressible triple can be derived, given sufficient expressive power for intermediate assertions and access to true implications of the assertion theory.
  * Chapter 11 · [§11.4](chapter-11/index.html#ch11-s4). Details in [§12.7](chapter-12/index.html#ch12-s7).
*
  * soundness
  * 건전성
  * Relative to a specified semantics, every derivable judgment agrees with it. In Chapter 1, every result derived by the evaluation rules equals the evaluator’s result. For Hoare logic, every derivable triple is valid; see [§11.4](chapter-11/index.html#ch11-s4).
  * Chapter 1 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * verification condition
  * 검증 조건
  * A statewise implication generated mechanically from an annotated command; if all verification conditions hold, the Hoare triple is derivable.
  * Chapter 11 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * verification-condition generator
  * 검증 조건 생성기
  * A structural-recursion procedure (`pre` and `vc`) that turns an annotated command and postcondition into verification conditions.
  * Chapter 11 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * strong induction
  * 강한 귀납법
  * Prove L(j) for every natural number j by proving L(j) from L(j′) for all j′ < j.
  * Chapter 12 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * total correctness (valid for total correctness)
  * 전체 정확성
  * ⊨\_tot \{P\} c \{Q\}: from every state satisfying P some execution of c terminates in a state satisfying Q.
  * Chapter 12 · [§12.2](chapter-12/index.html#ch12-s2)
*
  * total while rule
  * 전체 정확성 반복문 규칙
  * From ⊢\_tot \{P ∧ T\_b ∧ (μ=j)\} c \{P ∧ (μ<j)\} for every j ∈ ℕ, conclude ⊢\_tot \{P\} while b do c \{P ∧ F\_b\}.
  * Chapter 12 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * total-correctness proof system
  * 전체 정확성 증명 체계
  * The rules of Definition 11.4 with the while rule replaced by the total while rule; derivability is written ⊢\_tot.
  * Chapter 12 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * variant
  * 변량
  * A function μ from states to natural numbers that every execution of a loop body, from a state where the guard is true, must strictly lower.
  * Chapter 12 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * well-founded relation
  * 정초 관계
  * A relation with no infinite descending chain; it supports induction from all smaller elements.
  * Chapter 12 · [§12.8](chapter-12/index.html#ch12-s8)
:::

*Expression folds, compiler, and static analysis (Chapter 32, Appendices A.1–A.7).*

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * algebra / homomorphism (for expressions)
  * 대수 / 준동형
  * A set with one operation for each expression constructor / a map that preserves all four operations.
  * Chapter 32 · [§32.4](chapter-32/index.html#ch32-s3)
*
  * initial algebra / catamorphism
  * 초기 대수 / 카타모피즘
  * An algebra with exactly one operation-preserving map to each algebra of the same signature / that unique map. For the expression trees, the map is the fold.
  * Chapter 32 · [§32.4](chapter-32/index.html#ch32-s3)
*
  * constructor equation
  * 생성자 등식
  * An equation giving the result at one constructor in terms of its fields and the results at its children.
  * Chapter 32 · [§32.2](chapter-32/index.html#ch32-s1)
*
  * fold
  * 접기
  * A function on expressions computed by replacing each constructor with its specified operation.
  * Chapter 32 · [§32.2](chapter-32/index.html#ch32-s1)
*
  * branch-free code
  * 분기 없는 코드
  * Code using only push, load, plus and opp.
  * Appendix A.1 · [§A.1.1](appendix-a1/index.html#app-a1-s1)
*
  * bridge lemma
  * 다리 보조정리
  * Lemma A.1.3: list execution of branch-free code is realized by machine transitions.
  * Appendix A.1 · [§A.1.3](appendix-a1/index.html#app-a1-s3)
*
  * code
  * 코드
  * A finite list of instructions.
  * Appendix A.1 · [B.2](machine-card/index.html#machine-b2)
*
  * code at a position
  * 위치에 놓인 코드
  * `at(C,pc,K)`: C splits as C1 ++ K ++ C2 with |C1| = pc.
  * Appendix A.1 · [B.2](machine-card/index.html#machine-b2)
*
  * instruction
  * 기계 명령어
  * One of the nine machine operations of B.1.
  * Appendix A.1 · [B.1](machine-card/index.html#machine-b1)
*
  * joining paths
  * 경로 잇기
  * Composing two finite paths that meet at a configuration.
  * Appendix A.1 · [B.5](machine-card/index.html#machine-b5)
*
  * list execution
  * 목록 실행
  * $`\mathrm{run}_\sigma(K)`: the partial function on stacks computed by branch-free code in state $`\sigma`.
  * Appendix A.1 · [§A.1.1](appendix-a1/index.html#app-a1-s1)
*
  * machine configuration
  * 기계 구성
  * A program counter, a stack and a state.
  * Appendix A.1 · [B.3](machine-card/index.html#machine-b3)
*
  * program counter
  * 프로그램 카운터
  * The position of the next instruction.
  * Appendix A.1 · [B.3](machine-card/index.html#machine-b3)
*
  * stack
  * 스택
  * A finite list of integers with its top on the left.
  * Appendix A.1 · [B.3](machine-card/index.html#machine-b3)
*
  * branch distance
  * 상대 거리
  * The signed offset measured from the instruction after the branch.
  * Appendix A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * conditional branch instruction
  * 조건 분기 명령어
  * beq or ble.
  * Appendix A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * branch instruction
  * 분기 명령어
  * `branch(d)`: moves the program counter from pc to pc+1+d, nothing else.
  * Appendix A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * compilation with two distances
  * 거리를 인자로 받는 조건식 컴파일
  * `cbexp(b,d1,d0)`: code for b that ends d1 or d0 past its end.
  * Appendix A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * contract of compiled Boolean expressions
  * 조건식 코드의 계약
  * From any position where K sits, reach $`\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0)` with stack and state unchanged (Definition A.2.1).
  * Appendix A.2 · [§A.2.2](appendix-a2/index.html#app-a2-s2)
*
  * true exit / false exit
  * 참 출구 / 거짓 출구
  * pc+|K|+d1 and pc+|K|+d0 for a block K at pc.
  * Appendix A.2 · [§A.2.2](appendix-a2/index.html#app-a2-s2)
*
  * backward branch
  * 뒤로 가는 분기
  * A branch instruction with a negative distance; ends every compiled loop.
  * Appendix A.3 · [§A.3.1](appendix-a3/index.html#app-a3-s1)
*
  * contract of compiled commands
  * 명령 코드의 계약
  * For every $`\sigma\vdash c\Downarrow\sigma'` and every C, pc, S with at(C,pc,K): $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|,S,\sigma'\rangle` (Definition A.3.1).
  * Appendix A.3 · [§A.3.2](appendix-a3/index.html#app-a3-s2)
*
  * layout of a compiled command
  * 명령 컴파일의 배치
  * Where each part of a command's code starts, relative to the position of the block; for a loop: test at pc, body at pc+|Kb|, backward branch at pc+|Kb|+|K1|, end at pc+|Kb|+|K1|+1.
  * Appendix A.3 · [§A.3.1](appendix-a3/index.html#app-a3-s1)
*
  * terminates / diverges / goes wrong (machine)
  * 정상 종료 / 발산 / 오류로 멈춤
  * The three behaviours of a compiled program (B.9).
  * Appendix A.3 · [B.9](machine-card/index.html#machine-b9)
*
  * test (of a conditional or loop)
  * 검사 코드
  * The code cbexp(b,0,|K1|+1) of the guard at the head of a compiled conditional or loop.
  * Appendix A.3 · [§A.3.1](appendix-a3/index.html#app-a3-s1)
*
  * abstract evaluation
  * 추상 평가
  * eval♯(e, A) and B♯(b, A): the value when every operand is known, ⊤ otherwise.
  * Appendix A.4 · [§A.4.2](appendix-a4/index.html#app-a4-s2)
*
  * abstract state
  * 추상 상태
  * A function from names to abstract values, ⊤ at all but finitely many names. Written by listing its entries, e.g. \{x ↦ 7\}; \{\} has no entries.
  * Appendix A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * abstract transfer
  * 추상 전이
  * f♯\_c : Σ♯ → Σ♯, defined by recursion on c (Definition A.4.6).
  * Appendix A.4 · [§A.4.2](appendix-a4/index.html#app-a4-s2)
*
  * abstract value
  * 추상 값
  * An integer or ⊤, read "unknown".
  * Appendix A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * analysis soundness
  * 분석 건전성
  * Theorem A.4.8: the transfer result describes every final state of a run from a described state.
  * Appendix A.4 · [§A.4.3](appendix-a4/index.html#app-a4-s3)
*
  * concretization
  * 구체화
  * γ(A), the set of states $`\sigma` with $`\sigma(x)=n` for every entry x ↦ n of A.
  * Appendix A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * describes (an abstract state describes a state)
  * 기술하다
  * $`A` describes $`\sigma` when $`\sigma\in\gamma(A)`.
  * Appendix A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * entry (of an abstract state)
  * 항목
  * A pair x ↦ n with A(x) = n an integer.
  * Appendix A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * join
  * 이음
  * Name by name: a ⊔ a' = a if a = a', else ⊤. The join of abstract states keeps their common entries. It is their least upper bound.
  * Appendix A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * precision order
  * 정밀도 순서
  * An abstract state is below another when it contains every entry of the other. Moving upward forgets information: a known integer lies below unknown, and the empty abstract state is greatest.
  * Appendix A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * constant folding
  * 상수 접기
  * Computing an operation on literal operands at compile time.
  * Appendix A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * constant propagation
  * 상수 전파
  * Replacing a variable read by the literal that the abstract state records for that variable.
  * Appendix A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * program transformation
  * 프로그램 변환
  * A function that maps each program to another program.
  * Appendix A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * simplifying constructor
  * 단순화 생성자
  * A function that builds an expression, guard or command from its parts and simplifies constant parts, keeping the value at every state.
  * Appendix A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * loop-head state
  * 루프 머리 추상 상태
  * The abstract state `f♯_W(A)`, which describes the state at every test of the loop's guard.
  * Appendix A.5 · [§A.5.2](appendix-a5/index.html#app-a5-s2)
*
  * bounded iteration
  * 제한 반복
  * `iter(F,D,n,X)`: apply `F` until `F(X) ⊆ X`, or return the fallback set when the fuel is exhausted.
  * Appendix A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * dead variable
  * 죽은 변수
  * A name not in `live(c,L)`.
  * Appendix A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * fallback set
  * 대체 집합
  * The set `D` returned when the fuel runs out.
  * Appendix A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * fuel
  * 연료
  * The natural-number bound `n` of a bounded iteration.
  * Appendix A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * live variable
  * 생존 변수
  * A name in `live(c,L)`. Its value before `c` may influence a name of `L` after `c`.
  * Appendix A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * liveness transfer
  * 생존 전달 함수
  * `live(c,L)`: the names needed before `c` when `L` is observed after `c`.
  * Appendix A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * loop head
  * 루프 머리
  * The point just before each test of a loop's guard.
  * Appendix A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * observed set
  * 관찰 집합
  * The set `L` of names read after a command.
  * Appendix A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * pre-fixed point
  * 전고정점
  * A set `H` with `F(H) ⊆ H` (CS also writes “pre-fixpoint”; Leroy’s course uses “post-fixed point” for the same inequality).
  * Appendix A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * read names
  * 읽는 변수
  * `RV(c)`: the names in the expressions and guards of a command. Assignment targets are excluded.
  * Appendix A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * dead assignment
  * 죽은 대입
  * In `elim(x := e, L)`, the assignment when `x ∉ L`
  * Appendix A.7 · [§A.7.1](appendix-a7/index.html#app-a7-s1)
*
  * dead-assignment elimination
  * 죽은 대입 제거
  * The transformation `elim(c, L)` that replaces dead assignments by skip (Definition A.7.1)
  * Appendix A.7 · [§A.7.1](appendix-a7/index.html#app-a7-s1)
*
  * total function
  * 전체 함수
  * A function defined at every element of its domain.
  * Chapter 1 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * witness
  * 증인
  * An object that establishes an existence claim, for example the states exhibiting an invalid Hoare triple.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * node
  * 노드
  * A position in a tree or graph, such as an application of a rule in a derivation tree.
  * Chapter 4 · [Exercises](chapter-04/index.html#ch04-s4)
*
  * oracle
  * 오라클
  * An assumed procedure that answers queries, such as validity of implications between assertions.
  * Chapter 12 · [§12.7](chapter-12/index.html#ch12-s7)
:::

# Part 2 · Functions and Types
%%%
tag := "glossary-part-2"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * environment
  * 환경
  * An association of variable names with values. In the CEK machine, an evaluator uses the saved bindings when calling a closure. In [§31.2](chapter-31/index.html#ch31-s2), a semantic environment assigns each variable an element of the meaning of its type.
  * Chapter 16 · [§16.3](chapter-16/index.html#ch16-s3)
*
  * closure (of a function)
  * 클로저
  * A function abstraction paired with the environment it retains for later calls.
  * Chapter 16 · [§16.3](chapter-16/index.html#ch16-s3)
*
  * abstraction
  * 람다 추상
  * `λx.t`, a function with parameter `x` and body `t`
  * Chapter 14 · [C.1](lambda-card/index.html#lambda-c1)
*
  * alpha-equivalence
  * 알파 동치
  * Relation between terms obtained by renaming parameters together with the occurrences they bind
  * Chapter 14 · [§14.1](chapter-14/index.html#ch14-s1)
*
  * application
  * 적용
  * `t1 t2`, a function term applied to an argument
  * Chapter 14 · [C.1](lambda-card/index.html#lambda-c1)
*
  * body
  * 본체
  * The term within the scope of an abstraction’s parameter, or the command run on each iteration of a loop.
  * Chapter 14 · [C.1](lambda-card/index.html#lambda-c1)
*
  * bound occurrence
  * 묶인 출현
  * An occurrence inside the body of an abstraction with the same parameter
  * Chapter 14 · [C.1](lambda-card/index.html#lambda-c1)
*
  * capture
  * 포획
  * A free occurrence in the inserted term becomes bound by an abstraction of the target term
  * Chapter 14 · [§14.2](chapter-14/index.html#ch14-s2)
*
  * capture-avoiding substitution
  * 포획 회피 치환
  * `[x ↦ s]t`: replace the free occurrences of `x` by `s`, renaming any parameter that would capture a free variable of the inserted term.
  * Chapter 14 · [§14.2](chapter-14/index.html#ch14-s2)
*
  * closed term
  * 닫힌 항
  * A term with no free variables
  * Chapter 14 · [C.1](lambda-card/index.html#lambda-c1)
*
  * fresh variable
  * 새 변수
  * A variable that occurs nowhere in the given terms and differs from the given variables
  * Chapter 14 · [§14.1](chapter-14/index.html#ch14-s1)
*
  * parameter
  * 매개변수
  * The variable bound by an abstraction.
  * Chapter 14 · [C.1](lambda-card/index.html#lambda-c1)
*
  * size of a term
  * 항의 크기
  * The number of nodes of the syntax tree
  * Chapter 14 · [§14.1](chapter-14/index.html#ch14-s1)
*
  * term
  * 항
  * A variable, an abstraction or an application in the untyped lambda calculus.
  * Chapter 14 · [C.1](lambda-card/index.html#lambda-c1)
*
  * call by name
  * 이름 호출
  * The strategy that substitutes the operand unevaluated
  * Chapter 15 · [C.1](lambda-card/index.html#lambda-c1)
*
  * call by value
  * 값 호출
  * The strategy that contracts a redex only when its operand is a value
  * Chapter 15 · [C.1](lambda-card/index.html#lambda-c1)
*
  * computation rule / congruence rule
  * 계산 규칙 / 합동 규칙
  * An evaluation rule without / with an evaluation premise
  * Chapter 15 · [C.1](lambda-card/index.html#lambda-c1)
*
  * contract (a redex)
  * (레덱스를) 축약하다
  * Replace `(λx.t₁₂) t₂` by `[x ↦ t₂]t₁₂`
  * Chapter 15 · [§15.2](chapter-15/index.html#ch15-s2)
*
  * determinacy of one-step evaluation
  * 한 걸음 평가의 결정성
  * Each term has at most one next term under the given strategy
  * Chapter 15 · [§15.3](chapter-15/index.html#ch15-s3)
*
  * evaluation strategy
  * 평가 전략
  * A set of one-step rules that decides which redex is contracted next
  * Chapter 15 · [§15.2](chapter-15/index.html#ch15-s2)
*
  * confluence
  * 합류성
  * For a fixed reduction relation, any two finite paths from the same term have endpoints that can reduce to a common term.
  * Chapter 15 · [§15.5](chapter-15/index.html#ch15-s5)
*
  * weak / strong normalization
  * 약정규화 / 강정규화
  * For the chosen relation, some reduction reaches a normal form / every reduction path is finite.
  * Chapter 15 · [§15.7](chapter-15/index.html#ch15-s7)
*
  * normal form
  * 정규형
  * A term with no step
  * Chapter 15 · [C.1](lambda-card/index.html#lambda-c1)
*
  * operator / operand
  * 연산자 / 피연산자
  * In an application `t₁ t₂`, the term `t₁` / the term `t₂`
  * Chapter 15 · [§15.2](chapter-15/index.html#ch15-s2)
*
  * redex
  * 레덱스
  * A term `(λx.t12) t2`
  * Chapter 15 · [C.1](lambda-card/index.html#lambda-c1)
*
  * value
  * 값
  * A term in one of the value forms of the card
  * Chapter 15 · [C.1](lambda-card/index.html#lambda-c1)
*
  * diamond property
  * 다이아몬드 성질
  * Whenever `t` reduces in one step to `t₁` and `t₂`, both reduce in one step to a common term `u`.
  * Chapter 15 · [§15.5](chapter-15/index.html#ch15-s5)
*
  * parallel reduction
  * 병렬 축약
  * One-step relation `t ⇉ t'` contracting any subset of redexes already present in `t` simultaneously.
  * Chapter 15 · [§15.6](chapter-15/index.html#ch15-s6)
*
  * complete development
  * 완전 전개
  * The term `t*` obtained by contracting every redex already present in `t` at once.
  * Chapter 15 · [§15.6](chapter-15/index.html#ch15-s6)
*
  * continuation
  * 연속
  * Inside-out stack of pending evaluation-context frames (`halt`, `arg`, `fn`) kept by the CEK machine.
  * Chapter 16 · [§16.5](chapter-16/index.html#ch16-s5)
*
  * frame
  * 프레임
  * One elementary pending layer of an evaluation context or continuation stack.
  * Chapter 16 · [§16.5](chapter-16/index.html#ch16-s5)
*
  * unloading
  * 펼쳐 읽기
  * Reading a closure, continuation, or CEK state back as a term or evaluation context by performing all delayed substitutions.
  * Chapter 16 · [§16.6](chapter-16/index.html#ch16-s6)
*
  * static / dynamic scoping
  * 정적 / 동적 유효 범위
  * Resolving a function’s free variables in its defining environment (closures) versus the caller’s environment at the call site.
  * Chapter 16 · [§16.7](chapter-16/index.html#ch16-s7)
*
  * static semantics / dynamic semantics
  * 정적 의미론 / 동적 의미론
  * Rules that classify terms before execution, such as typing rules / rules describing their run-time behavior.
  * Chapter 17 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * canonical form
  * 정준형
  * A shape that a value of a given type can have.
  * Chapter 17 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * evaluation derivation
  * 평가 유도
  * A derivation of one step `t → t'` by the evaluation rules.
  * Chapter 17 · [§17.2](chapter-17/index.html#ch17-s1)
*
  * inversion of typing
  * 타입 판단의 역전
  * Recovering the premises that could have produced a typing judgment. For example, a typing derivation for an if-expression in Chapter 17 requires a Boolean guard and two branches of the result type.
  * Chapter 17 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * numeric value
  * 수 값
  * `0` or `succ nv` for a numeric value `nv`.
  * Chapter 17 · [§17.2](chapter-17/index.html#ch17-s1)
*
  * preservation
  * 보존
  * A step from a term of type `T` gives a term of type `T`.
  * Chapter 17 · [§17.4](chapter-17/index.html#ch17-s3)
*
  * progress (of a typed term)
  * 진행
  * A well-typed closed term is a value or takes a step.
  * Chapter 17 · [§17.4](chapter-17/index.html#ch17-s3)
*
  * safety table
  * 안전성 표
  * The table in C.8 with one row per construct group: canonical forms, progress cases, preservation cases.
  * Chapter 17 · [§17.5](chapter-17/index.html#ch17-s4)
*
  * stuck term
  * 막힌 항
  * A closed normal form that is not a value.
  * Chapter 17 · [§17.2](chapter-17/index.html#ch17-s1)
*
  * type safety
  * 타입 안전성
  * At every stage of a run from a closed, well-typed program, the term is a value or can take a step. With references the run starts with an empty store and each step uses the current store. See [C.8](lambda-card/index.html#lambda-c8).
  * Chapter 17 · [§17.5](chapter-17/index.html#ch17-s4)
*
  * typing judgment
  * 타입 판단
  * `Γ | Σ ⊢ t : T`, defined by the typing rules
  * Chapter 17 · [C.2](lambda-card/index.html#lambda-c2)
*
  * well-typed term
  * 타입이 있는 항
  * A term `t` with `⊢ t : T` for some type `T`.
  * Chapter 17 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * permutation (of a context)
  * 순열 (문맥의)
  * A context with the same bindings in another order
  * Chapter 18 · [§18.2](chapter-18/index.html#ch18-s2)
*
  * substitution lemma (typing)
  * 타입 보존 항 치환 보조정리
  * Theorem 18.11: `Γ,x:S ⊢ t:T` and `Γ ⊢ s:S` give `Γ ⊢ [x↦s]t:T`
  * Chapter 18 · [§18.3](chapter-18/index.html#ch18-s3)
*
  * typing context
  * 타입 문맥
  * A finite sequence of bindings `x:T` with distinct variables
  * Chapter 18 · [§18.1](chapter-18/index.html#ch18-s1)
*
  * weakening
  * 약화
  * Adding a binding for a new variable keeps a typing judgment
  * Chapter 18 · [§18.2](chapter-18/index.html#ch18-s2)
*
  * codomain (of a function type)
  * 공역
  * `T_2` in `T_1 → T_2`
  * Chapter 19 · [§19.1](chapter-19/index.html#ch19-s1)
*
  * domain (of a function type)
  * 정의역
  * `T_1` in `T_1 → T_2`
  * Chapter 19 · [§19.1](chapter-19/index.html#ch19-s1)
*
  * case term / branch
  * case 항 / 가지
  * `case t0 of inl x1 ⇒ t1 | inr x2 ⇒ t2`; `t1`, `t2` are its branches
  * Chapter 20 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * Curry–Howard correspondence
  * 커리–하워드 대응
  * Types read as propositions, derivations as proofs, terms as records of proofs
  * Chapter 20 · [§20.5](chapter-20/index.html#ch20-s4)
*
  * empty type
  * 빈 타입
  * `Empty`, a type with no closed values; eliminated by `abort_T t` (logical falsity under Curry–Howard)
  * Chapter 20 · [§20.5](chapter-20/index.html#ch20-s4)
*
  * injection
  * 주입
  * `inl t as T`, `inr t as T`
  * Chapter 20 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * left / right summand
  * 왼쪽 / 오른쪽 합항
  * `T1` / `T2` in `T1 + T2`
  * Chapter 20 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * pair / component
  * 쌍 / 성분
  * `{t1,t2}`; `t1` and `t2` are its first and second components
  * Chapter 20 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * product type
  * 곱 타입
  * `T1 × T2`, the type of pairs
  * Chapter 20 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * projection
  * 사영
  * `t.1`, `t.2`
  * Chapter 20 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * sum type
  * 합 타입
  * `T1 + T2`, the type of tagged terms of type `T1` or `T2`
  * Chapter 20 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * algebraic data type
  * 대수적 데이터 타입
  * A recursive data type built from products, sums and `μ` (constructors = injection + `fold`, `match` = `unfold` + `case`)
  * Chapter 21 · [§21.7](chapter-21/index.html#ch21-s7)
*
  * iso-recursive / equi-recursive
  * 동형 재귀 / 동치 재귀
  * Whether `μX.T` and its unfolding `[X↦μX.T]T` are isomorphic via explicit `fold`/`unfold` or equal as regular trees
  * Chapter 21 · [§21.5](chapter-21/index.html#ch21-s5)
*
  * recursive type
  * 재귀 타입
  * `μX.T`, a type that binds `X` to refer to itself
  * Chapter 21 · [§21.5](chapter-21/index.html#ch21-s5)
*
  * checker
  * 타입 검사기
  * The function `check` of Definition 22.1 on annotated terms
  * Chapter 22 · [§22.2](chapter-22/index.html#ch22-s1)
*
  * constraint set
  * 제약 집합
  * A finite set of equations between types
  * Chapter 22 · [C.5](lambda-card/index.html#lambda-c5)
*
  * degree (of a constraint set)
  * 차수
  * The pair (number of type variables, total size), compared lexicographically
  * Chapter 22 · [§22.4](chapter-22/index.html#ch22-s3)
*
  * more general
  * 더 일반적인
  * `σ ⊑ σ'`: `σ' = γ ∘ σ` for some `γ`
  * Chapter 22 · [C.5](lambda-card/index.html#lambda-c5)
*
  * occurs check
  * 출현 검사
  * The test `X ∉ FV(T)` before binding `X` to `T` in `unify`
  * Chapter 22 · [C.5](lambda-card/index.html#lambda-c5)
*
  * principal type
  * 주 타입
  * The type of a principal solution; every type of the term is obtained from it by a substitution
  * Chapter 22 · [§22.5](chapter-22/index.html#ch22-s4)
*
  * principal unifier
  * 주 단일화자
  * A unifier more general (`⊑`) than every unifier of the same set
  * Chapter 22 · [C.5](lambda-card/index.html#lambda-c5)
*
  * size (of a type)
  * 크기
  * Number of nodes of a type
  * Chapter 22 · [§22.4](chapter-22/index.html#ch22-s3)
*
  * type substitution
  * 타입 치환
  * A finite map from type variables to types, applied to all variables at once
  * Chapter 22 · [C.5](lambda-card/index.html#lambda-c5)
*
  * type variable
  * 타입 변수
  * `X, Y, Z`: in C.4′ (Chapter 21) bound by `μ`; in C.5 an unknown type to be determined by inference; in C.7 (Chapter 26) bound by ∀, ∃, type abstraction or unpacking.
  * Chapter 21 · [C.4′](lambda-card/index.html#lambda-c4p)
*
  * unification
  * 단일화
  * Computing a principal unifier of a constraint set, or failing when there is none
  * Chapter 22 · [§22.3](chapter-22/index.html#ch22-s2)
*
  * unifier
  * 단일화자
  * A substitution that makes both sides of every equation of a constraint set identical
  * Chapter 22 · [C.5](lambda-card/index.html#lambda-c5)
*
  * generalization
  * 일반화
  * Quantifying type variables of the right-hand side's type at a let
  * Chapter 23 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * generalization condition
  * 일반화 조건
  * No quantified variable is free in Γ
  * Chapter 23 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * instance (of a scheme)
  * 인스턴스
  * `[X1↦S1,…,Xn↦Sn]T` for a scheme `∀X1…Xn.T`
  * Chapter 23 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * let-polymorphism
  * let 다형성
  * Using a let-bound variable at several instances of its type scheme
  * Chapter 23 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * quantified variable
  * 양화 변수
  * One of the `Xi` of a scheme `∀X1…Xn.T`
  * Chapter 23 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * type scheme
  * 타입 스킴
  * `∀X1…Xn.T`, occurring only in contexts
  * Chapter 23 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * algorithmic subtyping
  * 알고리즘적 서브타이핑
  * Syntax-directed subtyping `⊢_a S <: T` without explicit S-Refl or S-Trans rules
  * Chapter 24 · [§24.7](chapter-24/index.html#ch24-s7)
*
  * contravariant
  * 반변
  * A type position that reverses the subtype order (`S <: T ⇒ C[T] <: C[S]`), such as the domain of `→`
  * Chapter 24 · [§24.3](chapter-24/index.html#ch24-s3)
*
  * covariant
  * 공변
  * A type position that preserves the subtype order (`S <: T ⇒ C[S] <: C[T]`), such as the codomain of `→` and record fields
  * Chapter 24 · [§24.3](chapter-24/index.html#ch24-s3)
*
  * invariance (of Ref)
  * 불변성
  * A type position that relates `C[S]` and `C[T]` only when `S <: T` and `T <: S`, required for mutable `Ref T`
  * Chapter 24 · [§24.3](chapter-24/index.html#ch24-s3), [§24.6](chapter-24/index.html#ch24-s6)
*
  * record type
  * 레코드 타입
  * `{ℓ_i : T_i}`, a finite collection of labelled fields with pairwise distinct labels
  * Chapter 24 · [§24.2](chapter-24/index.html#ch24-s2)
*
  * subsumption
  * 포섭
  * Typing rule `T-Sub`: if `Γ ⊢ t : S` and `S <: T`, then `Γ ⊢ t : T`
  * Chapter 24 · [§24.2](chapter-24/index.html#ch24-s2)
*
  * subtype
  * 하위 타입
  * `S` in `S <: T`: a value of type `S` may safely be used wherever a `T` is expected
  * Chapter 24 · [§24.1](chapter-24/index.html#ch24-s1)
*
  * subtyping
  * 서브타이핑
  * The relation `S <: T` ordering types by safe substitutability
  * Chapter 24 · [§24.2](chapter-24/index.html#ch24-s2)
*
  * supertype
  * 상위 타입
  * `T` in `S <: T`
  * Chapter 24 · [§24.1](chapter-24/index.html#ch24-s1)
*
  * variance
  * 변성
  * How a type constructor’s position behaves under subtyping: covariant, contravariant or invariant
  * Chapter 24 · [§24.3](chapter-24/index.html#ch24-s3)
*
  * allocation
  * 할당
  * Creating a new cell at a fresh location (E-RefV)
  * Chapter 25 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * cell
  * 셀
  * The entry of a store at one location
  * Chapter 25 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * location
  * 위치
  * A run-time name of a cell; a value that no program contains
  * Chapter 25 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * store (of a running term)
  * 저장소
  * A finite map μ from locations to values.
  * Chapter 25 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * store update lemma
  * 저장소 갱신 보조정리
  * Lemma 25.7: writing a value of the cell's type keeps the store well typed
  * Chapter 25 · [§25.2](chapter-25/index.html#ch25-s2)
*
  * store typing
  * 저장소 타입
  * A finite map Σ from locations to the types of their contents
  * Chapter 25 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * store weakening
  * 저장소 약화
  * Lemma 25.6: a typing survives extension of the store typing
  * Chapter 25 · [§25.2](chapter-25/index.html#ch25-s2)
*
  * value restriction
  * 값 제한
  * Generalize at let only when the right-hand side is a value
  * Chapter 25 · [§25.4](chapter-25/index.html#ch25-s4)
*
  * well-typed store
  * 타입이 맞는 저장소
  * `Γ | Σ ⊢ μ`: equal domains, and each stored value has its recorded type
  * Chapter 25 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * abstract type
  * 추상 타입
  * The type variable `X` inside the body of an unpacking
  * Chapter 26 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * client (of a package)
  * 클라이언트
  * A term that unpacks the package
  * Chapter 26 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * escape condition
  * 탈출 조건
  * The side condition `X ∉ FV(T2)` of T-Unpack
  * Chapter 26 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * existential type
  * 존재 타입
  * `{∃X,T}`, the type of a package
  * Chapter 26 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * package
  * 패키지
  * `{*U,t} as {∃X,T}`, a representation type with an implementation
  * Chapter 26 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * representation type
  * 표현 타입
  * The type `U` hidden in a package
  * Chapter 26 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * type abstraction
  * 타입 추상화
  * `λX.t`, binds a type variable in the types written in `t`
  * Chapter 26 · [§26.1](chapter-26/index.html#ch26-s1)
*
  * type application
  * 타입 적용
  * `t [T]`, supplies a type argument
  * Chapter 26 · [§26.1](chapter-26/index.html#ch26-s1)
*
  * type substitution lemma
  * 타입 치환 보조정리
  * Substituting a well-formed type for a type variable throughout a typing derivation preserves the judgment under the substituted context.
  * Chapter 26 · [§26.3](chapter-26/index.html#ch26-s3)
*
  * universal type
  * 전칭 타입
  * `∀X.T`, the type of a type abstraction
  * Chapter 26 · [§26.1](chapter-26/index.html#ch26-s1)
*
  * unpacking
  * 패키지 열기
  * `let {X,x} = t1 in t2`
  * Chapter 26 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * well-formed type
  * 정형 타입
  * A type whose free type variables are bound in Γ
  * Chapter 26 · [C.7](lambda-card/index.html#lambda-c7)
*
  * exception
  * 예외
  * A non-local control transfer raised by `raise v` that unwinds enclosing handler-free frames until caught by `try … with`
  * Chapter 27 · [§27.1](chapter-27/index.html#ch27-s1)
*
  * handler
  * 처리기
  * The function `t2 : T_exn → T` in `try t1 with t2` invoked when `t1` raises a value `v`
  * Chapter 27 · [§27.2](chapter-27/index.html#ch27-s2)
*
  * uncaught exception
  * 잡히지 않은 예외
  * A terminal configuration `raise v` that is neither a value nor stuck
  * Chapter 27 · [§27.3](chapter-27/index.html#ch27-s3)
*
  * handler-free frame
  * 처리기 없는 프레임
  * A single-layer evaluation context `E_nf` other than `try □ with t2`, discarded when an exception propagates
  * Chapter 27 · [§27.2](chapter-27/index.html#ch27-s2)
*
  * continuation-passing style (CPS)
  * 연속 전달 양식 (CPS)
  * A program form where every function takes its remaining computation explicitly as a continuation parameter `k`
  * Chapter 27 · [§27.5](chapter-27/index.html#ch27-s5)
*
  * answer type
  * 답 타입
  * The fixed final result type `R` of continuations `¬T = T → R` in a CPS translation
  * Chapter 27 · [§27.5](chapter-27/index.html#ch27-s5)
*
  * administrative step
  * 관리 걸음
  * A beta-reduction of a continuation lambda inserted by the CPS translation rather than a source computation
  * Chapter 27 · [§27.6](chapter-27/index.html#ch27-s6)
*
  * first-class continuation
  * 일급 연속
  * A continuation reified as a value via `callcc` and invoked via `throw`
  * Chapter 27 · [§27.7](chapter-27/index.html#ch27-s7)
*
  * structural rule
  * 구조 규칙
  * A context-manipulation rule—exchange, weakening or contraction—governing how hypotheses may be reordered, dropped or duplicated
  * Chapter 28 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * contraction
  * 축약 (구조 규칙)
  * Using one context assumption more than once; forbidden in both linear and affine type systems
  * Chapter 28 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * substructural type system
  * 부분구조 타입 체계
  * A type system that restricts one or more structural rules (weakening, contraction or exchange)
  * Chapter 28 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * linear type
  * 선형 타입
  * A type whose values must be used exactly once (neither weakening nor contraction allowed)
  * Chapter 28 · [§28.3](chapter-28/index.html#ch28-s3)
*
  * affine type
  * 아핀 타입
  * A type whose values may be used at most once (weakening allowed, contraction forbidden)
  * Chapter 28 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * context split
  * 문맥 분할
  * Disjoint partition `Γ = Γ1 ⊎ Γ2` distributing linear resources across subterms
  * Chapter 28 · [§28.3](chapter-28/index.html#ch28-s3)
*
  * tensor product
  * 텐서 곱
  * Multiplicative pair type `T1 ⊗ T2` whose components consume disjoint context splits and are eliminated together by `let ⟨x, y⟩ = t1 in t2`
  * Chapter 28 · [§28.3](chapter-28/index.html#ch28-s3)
*
  * resource safety
  * 자원 안전성
  * Static guarantee that no linear resource is duplicated (use-after-free) or silently leaked
  * Chapter 28 · [§28.6](chapter-28/index.html#ch28-s6)
*
  * ownership / borrowing
  * 소유권 / 빌림
  * Single-owner move semantics (affine typing) paired with temporary scoped shared or exclusive references (`&T`, `&mut T`)
  * Chapter 28 · [§28.8](chapter-28/index.html#ch28-s8)
*
  * freshness
  * 새 변수 조건
  * A requirement that a newly introduced variable avoid specified names. For fresh store locations the corresponding requirement concerns allocated locations instead.
  * Chapter 14 · [§14.2](chapter-14/index.html#ch14-s2)
*
  * Further problem
  * 심화 문제
  * An additional exercise that extends the chapter’s main results or techniques.
  * Chapter 14 · [Exercises](chapter-14/index.html#ch14-s5)
*
  * Next.
  * 이어지는 내용.
  * The guide near a chapter’s opening that previews how later chapters use its results.
  * Chapter 14 · [Chapter 14](chapter-14/index.html#ch14)
*
  * Source sections
  * 원전 절
  * The link to the card listing sections of the cited source.
  * Chapter 14 · [Sources and Formalization](chapter-14/index.html#ch14-notes)
*
  * well-typed
  * 타입이 있는
  * Having a type according to the typing rules.
  * Chapter 17 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * Peirce’s law
  * Peirce 법칙
  * The classical principle `((A → B) → A) → A`.
  * Chapter 20 · [§20.6](chapter-20/index.html#ch20-s5)
*
  * reflexive–transitive closure
  * 반사적·추이적 닫힘
  * The relation obtained by taking zero or more steps of a given relation.
  * Chapter 15 · [§15.5](chapter-15/index.html#ch15-s5)
*
  * inhabits
  * 원소
  * A term inhabits a type when it has that type.
  * Chapter 21 · [§21.7](chapter-21/index.html#ch21-s7)
:::

# Part 3 · Logical Relations and PCF
%%%
tag := "glossary-part-3"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * full beta-reduction
  * 완전 베타 축약
  * One-step reduction `t →_β t'` that may contract any redex anywhere in a term, including inside an abstraction body.
  * Chapter 15 · [§15.5](chapter-15/index.html#ch15-s5); Chapter 30 · [§30.2](chapter-30/index.html#ch30-s2)
*
  * neutral term
  * 중립 항
  * A term that is not a lambda abstraction (in pure STLC, a variable or an application), so placing it in the operator position of an application creates no new top-level redex.
  * Chapter 30 · [§30.2](chapter-30/index.html#ch30-s2)
*
  * reducibility candidate
  * 환원 가능성 후보
  * A set of terms satisfying Girard’s three closure conditions CR1 (strong normalization), CR2 (preservation under reduction), and CR3 (weak head expansion for neutral terms).
  * Chapter 30 · [§30.3](chapter-30/index.html#ch30-s3)
*
  * weak head expansion
  * 약한 머리 확장
  * For a neutral term `t`, if every one-step reduct `t'` of `t` lies in `Red_T`, then `t` itself lies in `Red_T` (condition CR3).
  * Chapter 30 · [§30.4](chapter-30/index.html#ch30-s4)
*
  * reducible substitution
  * 환원 가능한 치환
  * A closing substitution `γ` mapping each variable `x : S ∈ Γ` to a term `γ(x) ∈ Red_S`.
  * Chapter 30 · [§30.5](chapter-30/index.html#ch30-s5)
*
  * client body / counter context
  * 클라이언트 본문 / 카운터 문맥
  * A term typed in `Γ_ctr = start:X, tick:X→X, get:X→Nat`.
  * Chapter 31 · [§31.2](chapter-31/index.html#ch31-s2)
*
  * client fragment
  * 클라이언트 조각
  * Types `X | Nat | T→T`, terms variable/abstraction/application.
  * Chapter 31 · [§31.2](chapter-31/index.html#ch31-s2)
*
  * client tree
  * 클라이언트 트리
  * A first-order client built from done, adv and test.
  * Chapter 31 · [§31.1](chapter-31/index.html#ch31-s1)
*
  * counter observation
  * 관찰값
  * `obs(k,d)`, the number a client tree returns from an element.
  * Chapter 31 · [§31.1](chapter-31/index.html#ch31-s1)
*
  * fundamental theorem (of a logical relation)
  * 기본 정리
  * Every well-typed term is related to itself in related environments (Chapter 31), or satisfies `Red_T` under every reducible substitution (Chapter 30). Chapter 36, Theorem 36.6 is the fundamental theorem for the formal approximation relation (the Cambridge notes call it the fundamental property).
  * Chapter 30 · [§30.5](chapter-30/index.html#ch30-s5); Chapter 31 · [§31.3](chapter-31/index.html#ch31-s3)
*
  * logical relation
  * 논리 관계
  * A type-indexed family of predicates (unary, Chapter 30) or binary relations `R_T` (Chapter 31) defined by recursion on types so that functions map related arguments to related results.
  * Chapter 30 · [§30.3](chapter-30/index.html#ch30-s3); Chapter 31 · [§31.3](chapter-31/index.html#ch31-s3)
*
  * meaning (of a type, of a term)
  * 의미
  * `⟦T⟧_A`, the set of a type; `⟦t⟧_A ρ`, the element a typed term describes in an environment. From Chapter 34, ⟦T⟧ is a domain and ⟦t⟧ρ an element of it (Definitions 34.7–34.8).
  * Chapter 31 · [§31.2](chapter-31/index.html#ch31-s2)
*
  * related environments
  * 관계된 환경
  * `ρ(x) R_T ρ'(x)` for every binding `x:T` of the context.
  * Chapter 31 · [§31.3](chapter-31/index.html#ch31-s3)
*
  * representation independence
  * 표현 독립성
  * Every client gives the same observable result with either of two implementations of an abstract type.
  * Chapter 31 · [§31.4](chapter-31/index.html#ch31-s4)
*
  * endofunctor
  * 자기함자
  * A functor `F` from a category (here types and functions) to itself, mapping types `A ↦ F A` and functions `h : A → B ↦ F h : F A → F B` while preserving identities and composition.
  * Chapter 32 · [§32.5](chapter-32/index.html#ch32-s4)
*
  * F-algebra
  * F-대수
  * A carrier `A` equipped with a structure map `α : F A → A` packaging the operations of signature `F`.
  * Chapter 32 · [§32.5](chapter-32/index.html#ch32-s4)
*
  * fold fusion
  * 접기 융합
  * If `h` is a homomorphism from algebra `O` to `O'`, then `h ∘ fold_O = fold_{O'}`, collapsing a post-processing pass into a single fold.
  * Chapter 32 · [§32.4](chapter-32/index.html#ch32-s3)
*
  * Lambek’s lemma
  * Lambek 보조정리
  * The structure map `in : F μF → μF` of an initial `F`-algebra is an isomorphism, with inverse `fold (F in)`.
  * Chapter 32 · [§32.5](chapter-32/index.html#ch32-s4)
*
  * admissible property
  * 허용 성질
  * A chain-closed property that holds at ⊥.
  * Chapter 33 · [§33.4](chapter-33/index.html#ch33-s3)
*
  * chain-closed property
  * 사슬 닫힌 성질
  * A property that holds at the least upper bound of every increasing sequence at whose elements it holds.
  * Chapter 33 · [§33.4](chapter-33/index.html#ch33-s3)
*
  * continuous function
  * 연속 함수
  * A monotone function that preserves least upper bounds of increasing sequences.
  * Chapter 33 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * domain
  * 영역
  * A partial order with a least element in which every increasing sequence has a least upper bound.
  * Chapter 33 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * flat domain
  * 평탄 영역
  * A set with ⊥ added below every element and no other strict comparisons. Σ\_⊥ (Chapter 7) and ℕ\_⊥ are instances.
  * Chapter 33 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * function domain
  * 함수 영역
  * The continuous functions between two domains, ordered pointwise.
  * Chapter 33 · [§33.3](chapter-33/index.html#ch33-s2)
*
  * monotone function
  * 단조 함수
  * A function with d ⊑ d′ ⇒ f(d) ⊑ f(d′).
  * Chapter 33 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * Scott induction (fixed-point induction)
  * Scott 귀납 (고정점 귀납)
  * An admissible property preserved by a continuous f holds at lfp(f).
  * Chapter 33 · [§33.4](chapter-33/index.html#ch33-s3)
*
  * strict function
  * 엄격 함수
  * A function sending ⊥ to ⊥. The word comes from Chapter 7’s strict extension.
  * Chapter 33 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * numeral
  * 수 항
  * The numeric value n̄: `succ` applied n times to `0`.
  * Chapter 34 · [§34.1](chapter-34/index.html#ch34-s1)
*
  * PCF
  * PCF
  * The typed language of Booleans, natural numbers and functions with call-by-name evaluation and the recursion operator `fix`.
  * Chapter 34 · [§34.1](chapter-34/index.html#ch34-s1)
*
  * recursion operator
  * 재귀 연산자
  * The term former `fix` (call-by-value small-step in [§21.3](chapter-21/index.html#ch21-s3); call-by-name big-step and least fixed point in [§34.1](chapter-34/index.html#ch34-s1)).
  * Chapter 21 · [§21.3](chapter-21/index.html#ch21-s3)
*
  * soundness of evaluation
  * 평가의 건전성
  * If `t ⇓ v` then `⟦t⟧ = ⟦v⟧` (Theorem 34.11).
  * Chapter 34 · [§34.4](chapter-34/index.html#ch34-s4)
*
  * unfolding equation
  * 펼침 등식
  * The meaning of a recursive term equals the meaning of its unfolding.
  * Chapter 34 · [§34.4](chapter-34/index.html#ch34-s4)
*
  * closure under evaluation
  * 평가에 대한 닫힘
  * If every value of `t` is a value of `t'`, every element that formally approximates `t` also formally approximates `t'`.
  * Chapter 35 · [§35.3](chapter-35/index.html#ch35-s3)
*
  * computational adequacy
  * 계산적 적절성
  * If a closed term of ground type means a number or truth value, it evaluates to the corresponding value.
  * Chapter 35 · [§35.1](chapter-35/index.html#ch35-s1)
*
  * formal approximation relation
  * 형식 근사 관계
  * Read `d ◁_T t` as “`d` formally approximates `t`.” It is a relation between elements of ⟦T⟧ and closed terms of type `T`, defined by recursion on `T`.
  * Chapter 35 · [§35.2](chapter-35/index.html#ch35-s2)
*
  * ground type
  * 기저 타입
  * The type Nat or Bool.
  * Chapter 35 · [§35.1](chapter-35/index.html#ch35-s1)
*
  * related pair
  * 관계된 쌍
  * A pair `(d, u)` with `d ◁_T u`.
  * Chapter 35 · [§35.2](chapter-35/index.html#ch35-s2)
*
  * closing substitution
  * 닫는 치환
  * One closed term of the declared type for each variable of a context.
  * Chapter 30 · [§30.5](chapter-30/index.html#ch30-s5); Chapter 36 · [§36.2](chapter-36/index.html#ch36-s1)
*
  * related environment and substitution
  * 관계된 환경과 치환
  * `ρ(x_i) ◁_{T_i} u_i` for every variable `x_i` of the context.
  * Chapter 36 · [§36.2](chapter-36/index.html#ch36-s1)
*
  * contextual equivalence
  * 문맥 동치
  * Two closed terms of the same PCF type give the same ground observations in every well-typed closing context of ground result type.
  * Chapter 37 · [§37.4](chapter-37/index.html#ch37-s4)
*
  * full abstraction
  * 완전 추상화
  * Equality of denotations holds exactly when terms are contextually equivalent for the chosen observations. The PCF model of Chapter 34 validates the direction from equality of denotations to contextual equivalence.
  * Chapter 37 · [§37.5](chapter-37/index.html#ch37-s5)
*
  * parallel or
  * 병렬 논리합
  * A Boolean function that returns true when either argument is true, even if the other is undefined.
  * Chapter 37 · [§37.5](chapter-37/index.html#ch37-s5)
*
  * simulation
  * 모의
  * A relation or proof that matches the behavior of one system in another.
  * Chapter 31 · [§31.1](chapter-31/index.html#ch31-s1)
:::
