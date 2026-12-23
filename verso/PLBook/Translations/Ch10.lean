-- English SHA-256: 91d5045db0367db15ef8db3e5aada681be1793b243044b68ebb40c74e7968f35
-- Terminology SHA-256: 8736f8c810c2b74dd8886153b94c3a068fe75741777bb3dc839eaca6dd53ff05
import PLBook.Disclosure
import PLBook.IMP.Hoare

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Hoare 삼중항, 대입, 최약 사전 조건" =>
%%%
tag := "ch10"
file := "chapter-10"
%%%

:::chapterGuide
*이 장에서.* 1부 · 공리적 의미론의 첫 번째 장([10–12장](chapter-10/index.html))으로, 운영적 의미론(큰걸음 [2장](chapter-02/index.html), 작은걸음 [4–5장](chapter-04/index.html))과 표시적 의미론([7–9장](chapter-07/index.html))의 뒤를 잇는다.

*9장의 한계.* [9장](chapter-09/index.html)에서 명령의 표시적 의미와 운영적 의미가 일치함을 증명했지만, 두 의미론 모두 초기 상태가 _주어졌을 때_ 결과가 무엇인가라는 앞으로 향하는 질문에만 답한다.

*이어지는 내용.* 이 장은 치환과 최약 자유 사전 조건으로 루프 없는 명령에 대해 거꾸로 향하는 질문을 다룬다. [11장](chapter-11/index.html)은 루프(불변식, Hoare 증명 체계, 검증 조건 생성)를 더하고, [12장](chapter-12/index.html)은 종료를 더한다.
:::

*Lean 4* · [Hoare.lean](lean/Hoare.html) (14개 선언)

:::keyTerms
*
  * 용어
  * 기호
  * 뜻
  * 처음 나오는 곳
*
  * [단언](glossary/index.html#term-assertion)
  * $`P,Q`
  * 한 상태에서 참인지 거짓인지 판정하는 문장이다.
  * [10장](chapter-10/index.html#ch10-s3)
*
  * [Hoare 삼중항](glossary/index.html#term-hoare-triple)
  * $`\{P\}\,c\,\{Q\}`
  * \{P\} c \{Q\}: 전조건, 명령, 후조건.
  * [10장](chapter-10/index.html#ch10-s3)
*
  * [치환한 단언](glossary/index.html#term-substituted-assertion)
  * $`Q[e/x]`
  * 대입으로 상태를 갱신하면 사후 조건이 참인지 검사한다.
  * [10장](chapter-10/index.html#ch10-s4)
*
  * [부분 정확성](glossary/index.html#term-partial-correctness)
  * —
  * 사전 조건을 만족하는 상태에서 시작해 끝난 실행은 모두 사후 조건을 만족한다.
  * [10장](chapter-10/index.html#ch10-s3)
*
  * [최약 자유 사전 조건](glossary/index.html#term-weakest-liberal-precondition)
  * $`\mathrm{wlp}(c,Q)`
  * 끝나는 실행이 모두 사후 조건을 만족하는 초기 상태 전체를 모은다.
  * [10장](chapter-10/index.html#ch10-s6)
:::

# 동기: 결과에서 요구 조건으로
%%%
tag := "ch10-s1"
%%%

어떤 명령이 $`x`를 3만큼 늘리고, 실행이 끝난 뒤 $`x`는 8이어야 한다고 하자. 허용되는 초기 상태는 무엇인가? 정확히 $`x=5`인 상태들이다. 이 답은 요구 조건 안의 $`x`를 $`x+3`으로 바꾸어 $`x+3=8`을 얻으면 나온다.

앞 장들에서는 초기 상태가 주어졌고 우리는 명령의 결과를 계산했다. 이제는 _결과에 대한 요구 조건_이 주어지고 그 조건을 보장하는 초기 상태를 찾는다. 컴파일러 엔지니어도 이 질문을 자주 만난다. 코드 조각 _뒤에서_ 어떤 성질이 성립하려면 그 조각 _앞에서_ 어떤 사실이 성립해야 하는지 알아야 하는 최적화가 많기 때문이다.

이 장에서 하는 일은 네 가지다.

1. §10.2에서 식에 대한 치환을 정의하고, 치환이 상태 갱신과 일치함을 증명한다(보조정리 10.3).
2. §10.3에서 공리적 의미론의 기본 대상인 단언과 Hoare 삼중항을 정의한다.
3. §§10.4–10.5에서 대입의 사전 조건이 치환으로 얻어짐을 증명하고, 이런 삼중항을 순차 합성을 따라 잇는 방법을 보인다.
4. §10.6에서 *최약 자유 사전 조건* $`\mathrm{wlp}(c,Q)`를 도입한다. skip, 대입, 순차 합성, 조건문에 대한 계산 규칙을 제시하고, 삼중항 $`\{P\}\,c\,\{Q\}`가 타당할 필요충분조건이 $`P`가 $`\mathrm{wlp}(c,Q)`를 함의하는 것임을 증명한다.

# 치환
%%%
tag := "ch10-s2"
%%%

대입 $`x:=e`는 $`x`의 값만 바꾸고 다른 것은 건드리지 않는다. 그 뒤에 $`x`를 읽는 식은 _이전_ 상태에서 계산한 $`e`의 값을 보게 된다. 치환은 이 사실을 구문으로 표현한다.

*정의 10.1 (치환).* 산술식 $`a,e`와 변수 이름 $`x`에 대해, 식 $`a[e/x]`(“$`a`에서 $`x` 자리에 $`e`”)를 $`a`에 대한 구조적 재귀로 다음과 같이 정의한다.

$$`\begin{aligned}
n[e/x]&=n, & y[e/x]&=\begin{cases}e & y=x\\ y & y\neq x\end{cases}\\
(a_1+a_2)[e/x]&=a_1[e/x]+a_2[e/x], & (a_1-a_2)[e/x]&=a_1[e/x]-a_2[e/x].
\end{aligned}`

바꾸기는 한 번만 일어난다. 끼워 넣은 $`e` 안에 있는 $`x`는 다시 바꾸지 않는다. 예컨대 $`x[(x+1)/x]`는 $`(x+1)+1`이 아니라 $`x+1`이다. 치환은 순수하게 구문적인 연산이며 상태는 전혀 관여하지 않는다.

*예 10.2.* $`x+x`에서 $`x` 자리에 $`x+1`을 치환하면 식 $`(x+1)+(x+1)`을 얻는다. $`\sigma(x)=2`이면 그 값은 6이다. 이번에는 다른 경로를 택해, 먼저 상태를 갱신한 다음 _원래_ 식을 평가해 보자. 갱신된 상태 $`\sigma[x\mapsto3]`에는 $`3=\mathrm{eval}(x+1,\sigma)`가 저장되고, 거기서 $`x+x`의 값 역시 6이다. 두 경로의 값이 같다.

*보조정리 10.3 (식 치환 보조정리).* 모든 식 $`a,e`, 모든 이름 $`x`, 모든 상태 $`\sigma`에 대해

$$`\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}\bigl(a,\,\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\bigr).`

*증명 전략.* 양변 모두 $`a`에 대한 구조적 재귀로 정의되므로 $`a`에 대한 구조적 귀납법을 쓴다. $`\mathrm{eval}`의 재귀 호출은 모두 같은 상태를 사용하므로 $`e`, $`x`, $`\sigma`는 고정해 두어도 된다. 상태 갱신을 들여다보는 것은 변수 경우뿐이다.

*증명.* $`e,x,\sigma`를 고정하고 $`\sigma''=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`로 둔다. 귀납 성질은 $`L(a)\coloneqq\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a,\sigma'')`이다.

1. *상수.* $`n[e/x]=n`이고 양변 모두 $`n`이다.
2. *변수 $`x`.* 정의 10.1에 따라 $`x[e/x]=e`이므로 좌변은 $`\mathrm{eval}(e,\sigma)`이다. 우변은 $`\sigma''(x)`이고, 갱신으로 $`x`에 저장된 값이 바로 $`\mathrm{eval}(e,\sigma)`이다([A.2](imp-card/index.html#imp-a2)).
3. *변수 $`y\neq x`.* $`y[e/x]=y`이므로 좌변은 $`\sigma(y)`이다. 갱신은 $`x`만 바꾸므로 우변은 $`\sigma''(y)=\sigma(y)`이다.
4. *덧셈 $`a_1+a_2`.* 귀납가정 $`L(a_1)`과 $`L(a_2)`에 의해 $`\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a_1[e/x],\sigma)+\mathrm{eval}(a_2[e/x],\sigma)=\mathrm{eval}(a_1,\sigma'')+\mathrm{eval}(a_2,\sigma'')=\mathrm{eval}(a,\sigma'')`이다. 예 10.2에서는 두 자식이 모두 $`x`이므로 2단계가 두 번 쓰인다. 각 피가산항에서, 원래 상태에서 계산한 $`x+1`의 값 3이 갱신된 상태에서의 $`x`의 값 3을 대신한다.
5. *뺄셈.* $`+`를 $`-`로 바꾼 같은 등식 사슬이다. $`\square`

:::disclosure
Lean 4 형식화 · evalSubst

```signature
theorem PLBook.IMP.evalSubst
    (a e : PLBook.IMP.aexp) (x : PLBook.IMP.ident) (s : PLBook.IMP.store) :
    PLBook.IMP.aeval s (PLBook.IMP.substExpr x e a) =
      PLBook.IMP.aeval (PLBook.IMP.update x (PLBook.IMP.aeval s e) s) a
```

`a`에 대한 구조적 귀납법으로 증명하며, 변수 경우에서 `x == y`로 분기하고 이항 노드에서 두 귀납가정으로 치환한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#evalSubst)
:::

# 단언과 Hoare 삼중항
%%%
tag := "ch10-s3"
%%%

$`x,y`를 서로 다른 이름이라 하자. `x := x + 1`은 $`x\le y`를 만족하는 모든 상태를 $`x\le y`를 만족하는 상태로 보내는가? 그렇지 않다. $`x=y=0`에서 출발하면 최종 상태는 $`x=1`, $`y=0`이다. 대신 처음에 $`x<y`를 요구하면, [3장 보조정리 3.4](chapter-03/index.html#ch03-inversion)(대입의 결과)에 따라 최종 상태 $`\sigma'`에서 $`\sigma'(x)=\sigma(x)+1\le\sigma(y)=\sigma'(y)`가 성립한다. 이런 추론을 하려면 정확한 어휘가 필요하다.

*정의 10.4 (단언; 식으로 쓴 단언).* *단언*이란 각 $`\sigma\in\Sigma`에서 참 또는 거짓이 정해지는, 상태에 관한 명제 $`P(\sigma)`이다. 두 단언은 성립하는 상태가 같을 때 같다고 본다. 단언은 프로그램 구문이 아니라 수학이므로 곱셈, 정수에 대한 양화사, 고정된 정수를 자유롭게 쓸 수 있다. $`a_1,\dots,a_j`를 식이라 하고, $`\varphi`를 이름을 언급하지 않는 정수 $`j`개에 관한 명제라 하자. $`\varphi(a_1,\dots,a_j)`로 *쓴* 단언은 $`\varphi(\mathrm{eval}(a_1,\sigma),\dots,\mathrm{eval}(a_j,\sigma))`가 참일 때 $`\sigma`에서 성립한다. 예를 들어 $`x\le y`는 $`\varphi(n_1,n_2)\coloneqq n_1\le n_2`로 둔 $`\varphi(x,y)`이다.

*정의 10.5 (Hoare 삼중항; 타당성; 부분 정확성).* 단언 $`P,Q`와 명령 $`c`에 대해, *Hoare 삼중항* $`\{P\}\,c\,\{Q\}`의 *사전 조건*은 $`P`, *사후 조건*은 $`Q`이다. 이 삼중항이 다음을 만족하면 *타당한 삼중항*이라 하고 $`\models\{P\}\,c\,\{Q\}`로 쓴다.

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

이 타당성 개념은 종료하는 실행만 제약하므로 *부분 정확성*이라 부른다.

*공리적 의미론*에서는 명령을, 그 명령에 대해 성립하는 삼중항들로 기술한다. 표 10.1은 같은 명령을 세 갈래의 의미론이 각각 어떻게 읽는지 보여 준다.

*예 10.6 (한 명령의 네 가지 읽기).* $`c=(x:=x+1)`, $`\sigma(x)=3`, $`\sigma'=\sigma[x\mapsto4]`라 하자.

*표 10.1 (한 명령, 세 갈래의 의미론).*

:::table +header
*
  * 갈래
  * 판단
  * 기록하는 것
*
  * 운영적, 큰걸음 ([2장](chapter-02/index.html))
  * $`\sigma\vdash c\Downarrow\sigma'`
  * 최종 상태 전체
*
  * 운영적, 작은걸음 ([4장](chapter-04/index.html))
  * $`\langle c,\sigma\rangle\to\langle\mathsf{skip},\sigma'\rangle`
  * 전이 하나
*
  * 표시적 ([7장](chapter-07/index.html))
  * 모든 $`\rho`에 대해 $`f_c(\rho)=\rho[x\mapsto\rho(x)+1]`
  * $`\Sigma_\bot`로 가는 상태 변환기
*
  * 공리적 (이 장)
  * $`\models\{x=3\}\,c\,\{x=4\}`
  * 사후 조건이 언급하는 것만
:::

표에서 각 갈래가 답하는 물음을 비교하자. 운영적 의미론의 두 행은 $`\sigma`에서 시작하는 한 실행의 근거를 준다. 표시적 의미론의 행은 모든 입력 $`\rho`에 대한 출력을 정의한다. 공리적 의미론의 행은 $`x=3`을 만족하는 모든 초기 상태에서 실행이 끝났을 때 무엇을 보장하는지 말한다. 사후 조건을 바꾸면 묻는 보장이 달라진다. 대입 명령은 그대로다.

마지막 행은 $`y\neq x`에 대해 아무것도 말하지 않는다. 대입은 실제로 $`y`를 보존하지만, 사후 조건 $`x=4`는 그 사실을 기록하지 않는다. 명세는 스스로 진술하기로 한 것만 기록한다.

타당하지 않은 삼중항에는 _증인_이 있다. 곧 $`P(\sigma)`, $`\sigma\vdash c\Downarrow\sigma'`, $`\neg Q(\sigma')`를 만족하는 상태 $`\sigma,\sigma'`이다. 앞에서 본 상태 $`x=y=0`과 $`x=1,y=0`은 $`\{x\le y\}\,x:=x+1\,\{x\le y\}`가 타당하지 않다는 증거이다.

*예 10.7 (발산하면 모든 삼중항이 타당하다).* $`W=\mathsf{while\ true\ do\ skip}`이라 하자. [2장 §2.4](chapter-02/index.html#ch02-s4)에 따라 어떤 상태에서도 $`W`의 종료하는 실행은 없다. 따라서 정의 10.5의 전제는 결코 충족되지 않고, 모든 $`P,Q`에 대해 $`\models\{P\}\,W\,\{Q\}`가 성립한다. $`Q`가 어떤 상태에서도 성립하지 않는 경우에도 그렇다. [12장](chapter-12/index.html)에서는 종료를 요구하도록 정의를 바꾼다.

# 대입 공리를 거꾸로 읽기
%%%
tag := "ch10-s4"
%%%

처음 질문으로 돌아가자. $`\sigma`에서 `x := x + 3`을 실행한 최종 상태는 $`\sigma[x\mapsto\sigma(x)+3]`이다. 사후 조건 $`x=8`은 $`\sigma(x)+3=8`일 때, 그리고 그때에만 그 상태에서 성립한다. 다시 말해 허용되는 초기 상태란 _갱신한 뒤의 상태에서_ $`Q`가 성립하는 상태이다.

*정의 10.8 (치환한 단언).* 단언 $`Q`, 이름 $`x`, 식 $`e`에 대해

$$`Q[e/x](\sigma)\quad\Longleftrightarrow\quad Q\bigl(\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\bigr)\qquad(\sigma\in\Sigma).`

정의 10.8은 글자가 아니라 상태 갱신을 사용한다. 식으로 쓴 단언이라면 글자만으로 충분하다.

*보조정리 10.9 (단언 안의 치환).* $`Q=\varphi(a_1,\dots,a_j)`이면 $`Q[e/x]=\varphi(a_1[e/x],\dots,a_j[e/x])`이다.

*증명.* $`\sigma`를 고정하고 $`\sigma''=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`로 둔다.

1. 정의 10.8과 정의 10.4에 따라, $`Q[e/x](\sigma)`는 $`\varphi(\mathrm{eval}(a_1,\sigma''),\dots,\mathrm{eval}(a_j,\sigma''))`가 참일 때, 그리고 그때에만 성립한다.
2. 각 $`i`에 대해 보조정리 10.3에 의해 $`\mathrm{eval}(a_i,\sigma'')=\mathrm{eval}(a_i[e/x],\sigma)`이다.
3. 각 인자를 바꾸어 넣으면 $`\varphi(\mathrm{eval}(a_1[e/x],\sigma),\dots,\mathrm{eval}(a_j[e/x],\sigma))`를 얻는데, 이것이 $`\sigma`에서의 우변이다. $`\square`

:::disclosure
Lean 4 형식화 · writtenSubst

```signature
theorem PLBook.IMP.writtenSubst {j : Nat}
    (φ : (Fin j → Int) → Prop) (args : Fin j → PLBook.IMP.aexp)
    (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.substAssertion (PLBook.IMP.written φ args) x e =
      PLBook.IMP.written φ (fun i ↦ PLBook.IMP.substExpr x e (args i))
```

상태 `s`에 대해 함수 외연성을 적용하고 모든 인자에 `evalSubst`를 써서 단순화한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#writtenSubst)
:::

정의 10.8은 $`Q`를 어떻게 썼는지에 의존하지 않으므로, $`Q`를 어떤 방식으로 쓰든 같은 $`Q[e/x]`를 얻는다. 예를 들어 $`(x\le y)[(x+1)/x]`는 $`x+1\le y`이고, 정수 위에서 이는 §10.3에서처럼 $`x<y`를 뜻한다.

:::annotatedFormula
*대입 공리를 뒤에서부터 읽기*

$$`\models\{Q[e/x]\}\,x:=e\,\{Q\}`

* $`Q`는 최종 상태에서 검사할 목표다. 사전 조건을 구할 때 여기서 출발한다.
* $`x:=e`는 초기 상태에서 $`e`를 평가하고 그 값을 $`x`에 쓴다.
* $`Q[e/x]`는 초기 상태만으로 갱신 뒤의 목표를 검사한다. 식으로 쓴 단언에서는 목표에 나온 $`x`를 각각 한 번 $`e`로 바꾼다.
:::

*정리 10.10 (대입 삼중항의 타당성).* 모든 단언 $`Q`, 이름 $`x`, 식 $`e`에 대해

$$`\models\{Q[e/x]\}\,x:=e\,\{Q\}.`

$`Q=\varphi(a_1,\dots,a_j)`이면 $`\models\{\varphi(a_1[e/x],\dots,a_j[e/x])\}\,x:=e\,\{\varphi(a_1,\dots,a_j)\}`이다.

*증명 전략.* 귀납법은 필요 없다. 실행을 역전하면 최종 상태가 정해지고, 그러면 $`\sigma`에서의 사전 조건이 _곧_ 그 최종 상태에서의 사후 조건이다.

*증명.*

1. $`\sigma,\sigma'`를 고정하고, $`Q[e/x](\sigma)`와 $`\sigma\vdash x:=e\Downarrow\sigma'`의 유도를 가정한다.
2. 결론이 대입인 규칙은 대입 규칙뿐이다([A.5](imp-card/index.html#imp-a5)). [3장 보조정리 3.4](chapter-03/index.html#ch03-inversion)에 따라 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다.
3. 정의 10.8에 따라 가정은 $`Q(\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`를 뜻하고, 2단계에 의해 이는 $`Q(\sigma')`이다.
4. 둘째 진술은, 보조정리 10.9가 주어진 사전 조건을 $`Q[e/x]`와 같게 만들어 주므로 첫째 진술에서 바로 나온다. $`\square`

:::disclosure
Lean 4 형식화 · assignmentValid & writtenAssignmentValid

```signature
theorem PLBook.IMP.assignmentValid
    (Q : PLBook.IMP.Assertion) (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.Valid (PLBook.IMP.substAssertion Q x e) (.ASSIGN x e) Q
```

```signature
theorem PLBook.IMP.writtenAssignmentValid {j : Nat}
    (φ : (Fin j → Int) → Prop) (args : Fin j → PLBook.IMP.aexp)
    (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.Valid
      (PLBook.IMP.written φ (fun i ↦ PLBook.IMP.substExpr x e (args i)))
      (.ASSIGN x e)
      (PLBook.IMP.written φ args)
```

`assignmentValid`는 `assignmentResult`로 최종 상태를 바꾸어 넣고, `writtenAssignmentValid`는 `writtenSubst`로 고친 뒤 `assignmentValid`를 호출한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#assignmentValid)
:::

치환은 실행 방향과 _반대로_ 진행한다. 사후 조건이 $`x=y+1`이고 명령이 `y := x`이면, 보조정리 10.9는 $`x=x+1`을 준다. 이 단언은 어떤 상태에서도 성립하지 않는다. 그래도 옳은 결과다. `y := x`를 실행한 뒤에는 두 이름의 값이 같기 때문이다.

`x := x + 1`의 사후 조건을 $`x=2`로 두자. 뒤에서부터 읽으면 $`x+1=2`를 얻으므로 초기 값은 $`1`이어야 한다. 실행으로 확인하면 $`x=1`에서 시작해 $`x=2`에서 끝난다. 반대로 $`x=2`를 사전 조건으로 두고 치환식을 사후 조건에 놓으면 실행은 $`x=3`에서 끝난다. 그 상태에서는 제안한 사후 조건 $`x+1=2`가 거짓이다.

*보조정리 10.11 (대입의 사전 조건).* 모든 단언 $`P,Q`, 모든 이름 $`x`, 식 $`e`에 대해

$$`\models\{P\}\,x:=e\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow Q[e/x](\sigma).`

*증명.*

1. ($`\Leftarrow`) $`P(\sigma)`와 $`\sigma\vdash x:=e\Downarrow\sigma'`를 만족하는 $`\sigma,\sigma'`를 고정한다. 가정에서 $`Q[e/x](\sigma)`를 얻고, 정리 10.10에서 $`Q(\sigma')`를 얻는다.
2. ($`\Rightarrow`) $`P(\sigma)`를 만족하는 $`\sigma`를 고정한다. 대입 규칙으로 $`\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`를 유도할 수 있다. 타당성에 의해 그 상태에서 $`Q`가 성립하며, 이것이 곧 $`Q[e/x](\sigma)`이다. $`\square`

:::disclosure
Lean 4 형식화 · assignmentPrecondition

```signature
theorem PLBook.IMP.assignmentPrecondition
    (P Q : PLBook.IMP.Assertion) (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.Valid P (.ASSIGN x e) Q ↔
      ∀ s, P s → PLBook.IMP.substAssertion Q x e s
```

정방향은 타당성을 실행 `.cexec_assign`에 적용하고, 역방향은 `h s pre`를 `assignmentValid`에 넘긴다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#assignmentPrecondition)
:::

($`\Rightarrow`) 방향에는 실행이 _존재_해야 하는데, 모든 대입은 종료한다. 그러므로 $`Q[e/x]`는 단지 타당한 사전 조건 _하나_가 아니다. 타당한 사전 조건은 모두 이것을 함의한다. §10.6에서는 이 관찰을 모든 명령에 적용되는 정의로 바꾼다.

# 순차 합성과 귀결
%%%
tag := "ch10-s5"
%%%

*보조정리 10.12 (순차 합성과 귀결).* 모든 단언과 명령에 대해 다음이 성립한다.

* (a) $`\models\{P\}\,c\,\{R\}`이고 $`\models\{R\}\,d\,\{Q\}`이면 $`\models\{P\}\,c;d\,\{Q\}`이다.
* (b) 모든 $`\sigma`에서 $`P'(\sigma)\Rightarrow P(\sigma)`이고, $`\models\{P\}\,c\,\{Q\}`이며, 모든 $`\sigma`에서 $`Q(\sigma)\Rightarrow Q'(\sigma)`이면 $`\models\{P'\}\,c\,\{Q'\}`이다.

*증명.*

1. (a) $`P(\sigma)`와 $`\sigma\vdash c;d\Downarrow\sigma'`를 만족하는 $`\sigma,\sigma'`를 고정한다. [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)에 따라 $`\sigma\vdash c\Downarrow\sigma_1`이고 $`\sigma_1\vdash d\Downarrow\sigma'`인 $`\sigma_1`이 있다.
2. 첫째 삼중항에서 $`R(\sigma_1)`을 얻는다. 둘째 삼중항을 $`\sigma_1,\sigma'`에 적용하면 $`Q(\sigma')`를 얻는다.
3. (b) $`P'(\sigma)`에서 $`P(\sigma)`를, 삼중항에서 $`Q(\sigma')`를, 이어서 $`Q'(\sigma')`를 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · validSequence & validConsequence

```signature
theorem PLBook.IMP.validSequence
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com}
    {R : PLBook.IMP.Assertion} {d : PLBook.IMP.com}
    {Q : PLBook.IMP.Assertion}
    (left : PLBook.IMP.Valid P c R) (right : PLBook.IMP.Valid R d Q) :
    PLBook.IMP.Valid P (.SEQ c d) Q
```

```signature
theorem PLBook.IMP.validConsequence
    {P' P : PLBook.IMP.Assertion} {c : PLBook.IMP.com}
    {Q Q' : PLBook.IMP.Assertion}
    (before : ∀ s, P' s → P s) (triple : PLBook.IMP.Valid P c Q)
    (after : ∀ t, Q t → Q' t) :
    PLBook.IMP.Valid P' c Q'
```

`validSequence`는 `sequenceExecution.mp`로 실행을 갈라 두 가정을 잇고, `validConsequence`는 `triple` 앞뒤에 두 상태별 함의를 합성한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#validSequence)
:::

*예 10.13.* $`x,y`가 서로 다르고, 사후 조건이 $`x+y=5`, 명령이 `x := y; y := 1`이라 하자. 끝에서부터 거슬러 올라간다. $`(x+y)[1/y]=x+1`이므로 정리 10.10에서 $`\models\{x+1=5\}\,y:=1\,\{x+y=5\}`를 얻는다. 중간 단언 $`x+1=5`를 사후 조건으로 두면 같은 정리에서 $`\models\{y+1=5\}\,x:=y\,\{x+1=5\}`를 얻는다. 보조정리 10.12(a)가 두 삼중항을 잇는다. 확인해 보면, $`x=9,y=4`에서 출발한 프로그램은 $`x=4,y=1`로 끝난다.

상태를 갱신할 때는 프로그램 순서를 따른다. 사후 조건을 전달할 때는 그 순서를 거슬러 올라간다. 프로그램 순서대로 치환하면 먼저 $`y+y=5`, 이어서 $`1+1=5`를 얻는데, 후자는 어떤 상태에서도 성립하지 않는다. 이 순서로는 첫 대입이 읽는 $`y`의 옛 값을 잃어버린다. 중간 단언은 앞부분이 보장하는 것과 뒷부분이 요구하는 것 사이에 놓여야 한다. 거꾸로 치환하면 뒷부분의 요구를 정확히 계산할 수 있고, 보조정리 10.12(b)는 이를 그보다 강한 주어진 사전 조건과 연결해 준다.

# 최약 자유 사전 조건
%%%
tag := "ch10-s6"
%%%

보조정리 10.11에서 대입에는 _가장 좋은_ 사전 조건, 곧 타당한 사전 조건이면 모두 함의하는 사전 조건이 있음을 보았다. 이제 모든 명령에 대해 이 가장 좋은 사전 조건을 실행으로부터 직접 정의한다.

*정의 10.14 (최약 자유 사전 조건).* 명령 $`c`와 단언 $`Q`에 대해 *최약 자유 사전 조건* $`\mathrm{wlp}(c,Q)`를 다음과 같이 정의한다.

$$`\mathrm{wlp}(c,Q)(\sigma)\quad\Longleftrightarrow\quad\forall\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma').`

$`\sigma`에서 출발해 끝나는 $`c`의 실행들을 보자. 그 실행이 모두 $`Q`를 만족하는 상태에서 끝나면 이 단언은 $`\sigma`에서 성립한다. $`\sigma`에서 출발한 실행이 하나도 종료하지 않으면 공허하게 성립한다. 이는 부분 정확성 기준의 *최약 사전 조건*으로, Dijkstra가 최약 _자유_ 사전 조건이라 부른 개념이다. 이 책은 10–12장 전체에서 $`\mathrm{wlp}`로 표기하고, $`\mathrm{wp}`는 [12장](chapter-12/index.html#ch12-s6)의 전체 정확성 판본을 위해 남겨 둔다(_Concrete Semantics_ §12.3.1처럼 부분 정확성 판본을 `wp`로 쓰는 문헌도 있다).

*정리 10.15 (삼중항은 wlp로의 함의이다).* 모든 단언 $`P,Q`와 모든 명령 $`c`에 대해

$$`\models\{P\}\,c\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow\mathrm{wlp}(c,Q)(\sigma).`

*증명 전략.* 양변은 같은 대상, 곧 $`\sigma`, $`\sigma'`, 실행 하나를 양화한다. 다른 점은 $`\forall\sigma'`의 위치뿐이다. 증명은 이 양화사를 함의 $`P(\sigma)\Rightarrow\cdots`의 반대편으로 옮기는 일이다.

*증명.*

1. ($`\Rightarrow`) 타당성을 가정한다. $`P(\sigma)`를 만족하는 $`\sigma`를 고정한다. $`\mathrm{wlp}(c,Q)(\sigma)`를 보이기 위해 $`\sigma\vdash c\Downarrow\sigma'`인 $`\sigma'`를 고정한다. 타당성에서 $`Q(\sigma')`를 얻는다.
2. ($`\Leftarrow`) 함의를 가정한다. $`P(\sigma)`와 $`\sigma\vdash c\Downarrow\sigma'`를 만족하는 $`\sigma,\sigma'`를 고정한다. 함의에서 $`\mathrm{wlp}(c,Q)(\sigma)`를 얻고, 이를 $`\sigma'`와 그 실행에 적용하면 $`Q(\sigma')`를 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · validIffWlp

```signature
theorem PLBook.IMP.validIffWlp
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.com) :
    PLBook.IMP.Valid P c Q ↔ ∀ s, P s → PLBook.IMP.wlp c Q s
```

`Valid`와 `wlp` 사이의 바인더 순서를 한 줄로 바꾼다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#validIffWlp)
:::

*따름정리 10.16 (wlp는 타당한 사전 조건 가운데 가장 약하다).* (a) $`\models\{\mathrm{wlp}(c,Q)\}\,c\,\{Q\}`. (b) $`\models\{P\}\,c\,\{Q\}`이면 모든 상태에서 $`P\Rightarrow\mathrm{wlp}(c,Q)`이다.

*증명.* (a)는 $`P=\mathrm{wlp}(c,Q)`로 둔 정리 10.15 ($`\Leftarrow`)이다. (b)는 정리 10.15 ($`\Rightarrow`)이다. $`\square`

:::disclosure
Lean 4 형식화 · wlpValid

```signature
theorem PLBook.IMP.wlpValid
    (c : PLBook.IMP.com) (Q : PLBook.IMP.Assertion) :
    PLBook.IMP.Valid (PLBook.IMP.wlp c Q) c Q
```

`Valid`를 바로 펼치고 `wlp` 가정을 주어진 실행에 적용한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#wlpValid)
:::

*보조정리 10.17 (단조성).* 모든 상태에서 $`Q\Rightarrow Q'`이면, 모든 상태에서 $`\mathrm{wlp}(c,Q)\Rightarrow\mathrm{wlp}(c,Q')`이다.

*증명.* $`\mathrm{wlp}(c,Q)(\sigma)`를 만족하는 $`\sigma`와 실행 $`\sigma\vdash c\Downarrow\sigma'`를 고정한다. 그러면 $`Q(\sigma')`가 성립하고, 따라서 $`Q'(\sigma')`도 성립한다. $`\square`

:::disclosure
Lean 4 형식화 · wlpMono

```signature
theorem PLBook.IMP.wlpMono {Q Q' : PLBook.IMP.Assertion} (c : PLBook.IMP.com)
    (h : ∀ s, Q s → Q' s) :
    ∀ s, PLBook.IMP.wlp c Q s → PLBook.IMP.wlp c Q' s
```

`hw t run` 뒤에 점별 함의 `h`를 합성한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#wlpMono)
:::

정의 10.14는 실행을 양화하므로, 아직 $`\mathrm{wlp}`를 _계산_하는 방법을 알려 주지 않는다. 다음 정리는 루프가 없는 구문마다 등식 하나씩을 준다.

*정리 10.18 (wlp 계산 규칙).* 모든 단언 $`Q`, 명령 $`c,d`, 이름 $`x`, 식 $`e`, 가드 $`b`에 대해 다음이 성립한다.

* (a) $`\mathrm{wlp}(\mathsf{skip},Q)=Q`;
* (b) $`\mathrm{wlp}(x:=e,Q)=Q[e/x]`;
* (c) $`\mathrm{wlp}(c;d,Q)=\mathrm{wlp}(c,\mathrm{wlp}(d,Q))`;
* (d) $`\mathrm{wlp}(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d,\ Q)(\sigma)\iff\begin{cases}\mathrm{wlp}(c,Q)(\sigma)&B(b,\sigma)=\mathsf{true},\\\mathrm{wlp}(d,Q)(\sigma)&B(b,\sigma)=\mathsf{false}.\end{cases}`

*증명 전략.* 각 항은 단언 사이의 등식, 곧 모든 상태 $`\sigma`에서의 두 함의이다. “오른쪽 $`\Rightarrow` 왼쪽” 방향에서는 합성 명령의 _임의의_ 실행을 다루어야 하므로 역전을 쓴다. 유도를 끝낼 수 있는 규칙은 하나뿐이고, 그 전제는 부분들의 실행이다. “왼쪽 $`\Rightarrow` 오른쪽” 방향에서는 _부분들_의 실행을 다루어야 하므로, 규칙 자체로 합성 명령의 실행을 만든다. 각 규칙은 바로 아래 부분만 언급하므로 귀납법은 필요 없다. 목록에 루프가 빠진 이유도 정확히 여기에 있다. 루프 규칙의 전제는 그 루프를 다시 언급한다(§10.7 참고).

*증명.* 전체에 걸쳐 $`\sigma`를 고정한다.

1. *(a), $`\Leftarrow`.* $`Q(\sigma)`와 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`를 가정한다. 결론이 skip인 규칙은 skip 규칙뿐이므로 $`\sigma'=\sigma`이고 $`Q(\sigma')`가 성립한다.
2. *(a), $`\Rightarrow`.* skip 규칙으로 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`를 유도할 수 있으므로, $`\mathrm{wlp}(\mathsf{skip},Q)(\sigma)`에서 $`Q(\sigma)`를 얻는다.
3. *(b).* $`P=\mathrm{wlp}(x:=e,Q)`로 둔 정리 10.15와 따름정리 10.16(a), 그리고 보조정리 10.11을 함께 쓰면 $`\mathrm{wlp}(x:=e,Q)\Rightarrow Q[e/x]`를 얻는다. 반대 방향으로는, 정리 10.10이 $`\{Q[e/x]\}\,x:=e\,\{Q\}`를 타당하게 만들고 따름정리 10.16(b)가 $`Q[e/x]\Rightarrow\mathrm{wlp}(x:=e,Q)`를 준다. 직접 보이자면, ($`\Leftarrow`)는 정리 10.10의 1–3단계이고, ($`\Rightarrow`)는 대입 규칙으로 만든 실행에 $`\mathrm{wlp}` 가정을 적용하면 된다.
4. *(c), $`\Leftarrow`.* $`\mathrm{wlp}(c,\mathrm{wlp}(d,Q))(\sigma)`와 $`\sigma\vdash c;d\Downarrow\sigma'`를 가정한다. [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)에 따라 $`\sigma\vdash c\Downarrow\sigma_1`이고 $`\sigma_1\vdash d\Downarrow\sigma'`인 $`\sigma_1`이 있다. 가정을 $`\sigma_1`에 적용하면 $`\mathrm{wlp}(d,Q)(\sigma_1)`을 얻고, 이를 둘째 실행에 적용하면 $`Q(\sigma')`를 얻는다.
5. *(c), $`\Rightarrow`.* $`\mathrm{wlp}(c;d,Q)(\sigma)`를 가정한다. $`\sigma\vdash c\Downarrow\sigma_1`과 $`\sigma_1\vdash d\Downarrow\sigma'`를 고정한다. 순차 합성 규칙으로 $`\sigma\vdash c;d\Downarrow\sigma'`를 유도할 수 있으므로 $`Q(\sigma')`가 성립한다. 이로써 그러한 모든 $`\sigma_1`에 대해 $`\mathrm{wlp}(d,Q)(\sigma_1)`이 성립하고, 이는 곧 $`\mathrm{wlp}(c,\mathrm{wlp}(d,Q))(\sigma)`이다.
6. *(d).* $`B(b,\sigma)=\mathsf{true}`이면 $`c`를, 그렇지 않으면 $`d`를 $`c_\sigma`로 쓴다. 조건문 규칙의 전제는 정확히 하나, $`\sigma\vdash c_\sigma\Downarrow\sigma'`이다. 역전과 규칙 자체에 의해, $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d\Downarrow\sigma'`는 $`\sigma\vdash c_\sigma\Downarrow\sigma'`일 때, 그리고 그때에만 성립한다. 따라서 정의 10.14가 양화하는 두 최종 상태 집합이 같고, $`\mathrm{wlp}(\mathsf{if}\ldots,Q)(\sigma)\iff\mathrm{wlp}(c_\sigma,Q)(\sigma)`이다. $`\square`

:::disclosure
Lean 4 형식화 · wlpSkip, wlpAssign, wlpSeq & wlpIf

```signature
theorem PLBook.IMP.wlpSkip (Q : PLBook.IMP.Assertion) :
    PLBook.IMP.wlp .SKIP Q = Q
```

```signature
theorem PLBook.IMP.wlpAssign
    (Q : PLBook.IMP.Assertion) (x : PLBook.IMP.ident) (e : PLBook.IMP.aexp) :
    PLBook.IMP.wlp (.ASSIGN x e) Q = PLBook.IMP.substAssertion Q x e
```

```signature
theorem PLBook.IMP.wlpSeq
    (c d : PLBook.IMP.com) (Q : PLBook.IMP.Assertion) :
    PLBook.IMP.wlp (.SEQ c d) Q = PLBook.IMP.wlp c (PLBook.IMP.wlp d Q)
```

```signature
theorem PLBook.IMP.wlpIf
    (b : PLBook.IMP.bexp) (c d : PLBook.IMP.com)
    (Q : PLBook.IMP.Assertion) (s : PLBook.IMP.store) :
    PLBook.IMP.wlp (.IFTHENELSE b c d) Q s ↔
      PLBook.IMP.wlp (if PLBook.IMP.beval s b then c else d) Q s
```

각 등식은 `funext`와 `propext`(또는 직접 `↔`)를 써서 한 방향에는 큰걸음 생성자를, 다른 방향에는 역전(`cases`, `assignmentValid`, `sequenceExecution.mp`)을 짝짓는다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#wlpSkip)
:::

가드 단언 $`\mathrm{T}_b(\sigma)\Leftrightarrow B(b,\sigma)=\mathsf{true}`와 $`\mathrm{F}_b(\sigma)\Leftrightarrow B(b,\sigma)=\mathsf{false}`([11장 정의 11.1](chapter-11/index.html#ch11-s1))를 쓰면, (d)는 $`\mathrm{wlp}(\mathsf{if}\ldots,Q)=(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,Q))\wedge(\mathrm{F}_b\Rightarrow\mathrm{wlp}(d,Q))`로 읽힌다.

*예 10.19 (절댓값).* $`A=\mathsf{if}\ x\le0\ \mathsf{then}\ y:=0-x\ \mathsf{else}\ y:=x`, $`Q=(y\ge0)`이라 하자.

1. 정리 10.18(b)와 보조정리 10.9에 의해 $`\mathrm{wlp}(y:=0-x,Q)=(0-x\ge0)`, 곧 $`x\le0`이다.
2. 마찬가지로 $`\mathrm{wlp}(y:=x,Q)=(x\ge0)`이다.
3. (d)에 의해, $`\sigma(x)\le0`인 상태에서 최약 자유 사전 조건은 $`\sigma(x)\le0`이므로 참이다. $`\sigma(x)>0`인 상태에서는 $`\sigma(x)\ge0`이므로 역시 참이다.

따라서 $`\mathrm{wlp}(A,y\ge0)`는 모든 상태에서 성립하고, 정리 10.15에 의해 $`\models\{\mathsf{true}\}\,A\,\{y\ge0\}`이다. 같은 방식으로 보면 예 10.13은 정리 10.18(c)를 쓴 뒤 (b)를 두 번 쓴 것이다. 곧 $`\mathrm{wlp}(x:=y;\,y:=1,\ x+y=5)=(y+1=5)`이다.

표 10.2는 겉보기에 비슷한 대입에 관한 세 진술을 비교한다.

*표 10.2 (거꾸로 읽은 대입 공리와 최약 자유 사전 조건).*

:::table +header
*
  * 관점
  * 정리 10.10 (거꾸로 읽은 공리)
  * 보조정리 10.11
  * 정리 10.18(b) ($`\mathrm{wlp}`)
*
  * 진술의 형태
  * 타당한 삼중항 하나
  * 타당성 $`\iff` 함의 하나
  * 단언 사이의 등식
*
  * $`Q[e/x]`에 대해 말하는 것
  * 충분한 사전 조건 _가운데 하나_
  * 타당한 사전 조건은 모두 이것을 함의한다
  * 종료하는 실행이 $`Q`를 만족하는 상태들의 집합과 _정확히_ 같다
*
  * 실행의 존재가 필요한가?
  * 아니다 (역전만 사용)
  * ($`\Rightarrow`)에 필요하다
  * ($`\Rightarrow`)에 필요하다
*
  * 일반화되는 범위
  * 대입뿐
  * 대입뿐
  * skip, $`;`, if (정리 10.18); while ([11장](chapter-11/index.html))
*
  * 구문적 형태
  * 쓴 $`Q`에 대해 보조정리 10.9로
  * 같음
  * 루프 없는 명령과 쓴 $`Q`에 대해 보조정리 10.9로
:::

공리는 증명 체계의 _규칙_이다([11장](chapter-11/index.html)). 최약 자유 사전 조건은 사후 조건을 사전 조건으로 보내는 _함수_이고, 정리 10.15는 삼중항을 검사하는 일이 함의 하나를 검사하는 일로 환원됨을 말해 준다. 검증 조건 생성기([11장 §11.6](chapter-11/index.html#ch11-s6))는 이 환원 위에 세워진다.

# 범위, 반례, 그리고 다리
%%%
tag := "ch10-s7"
%%%

*앞으로 추론하면 실패한다.* 앞으로 향하는 규칙 $`\{Q\}\,x:=e\,\{Q[e/x]\}`를 제안해 볼 수 있지만, 이 규칙은 타당하지 않다. $`Q=(x=0)`, $`e=x+1`이면 이 규칙은 대입 뒤에 $`x+1=0`을 약속하지만, $`x=0`에서 출발한 실행은 $`x=1`로 끝난다(연습문제 10.3).

*루프.* 루프 규칙을 역전하면 같은 루프의 실행이 다시 나온다. $`W=\mathsf{while}\ b\ \mathsf{do}\ c`에 대해 얻을 수 있는 최선은 $`\mathrm{wlp}(W,Q)`가 만족하는 _등식_이다.

$$`\mathrm{wlp}(W,Q)=(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,\mathrm{wlp}(W,Q)))\wedge(\mathrm{F}_b\Rightarrow Q).`

이 등식은 $`\mathrm{wlp}(W,Q)`를 계산해 주지 않는다. [6장 정리 6.7](chapter-06/index.html#ch06-s2)의 루프 펼침 등식과 같은 순환 구조를 띠는데, 그 등식은 [8장 정리 8.13](chapter-08/index.html#ch08-s5)에서 최소 고정점으로 풀었다. [11장](chapter-11/index.html)에서는 루프 불변식으로 이 문제를 다룬다.

*부분 정확성과 전체 정확성.* 표 10.3은 이 장이 의도적으로 빼놓은 것을 정리한다.

*표 10.3 (부분 정확성과 전체 정확성).*

:::table +header
*
  * 관점
  * 부분 정확성 (정의 10.5, 이 장)
  * 전체 정확성 ([12장](chapter-12/index.html))
*
  * 최종 상태의 양화
  * $`\Rightarrow`의 왼쪽에서 $`\forall\sigma'`
  * $`\exists\sigma'`, 실제로 만들어져야 함
*
  * $`\{P\}\,\mathsf{while\ true\ do\ skip}\,\{Q\}`
  * 항상 타당
  * $`P`가 어디서도 성립하지 않을 때만 타당
*
  * 발산하는 출발 상태에서의 최약 사전 조건
  * $`\mathrm{wlp}`는 참 (공허하게)
  * $`\mathrm{wp}`는 거짓
:::

*결정성은 쓰지 않는다.* 이 장의 어떤 증명도 [3장 정리 3.7](chapter-03/index.html#ch03-s2)(결정성)을 쓰지 않는다. 연습문제 10.8에서 결정성이 어디에 필요해지는지 볼 수 있다.

*표시적 읽기.* [9장 정리 9.6](chapter-09/index.html#ch09-s3)의 대응($`\sigma\vdash c\Downarrow\sigma'`일 필요충분조건은 $`f_c(\sigma)=\sigma'`)에 의해, $`\mathrm{wlp}(c,Q)(\sigma)`는 $`f_c(\sigma)=\bot`이거나 $`Q(f_c(\sigma))`일 때, 그리고 그때에만 성립한다. 따라서 $`\mathrm{wlp}(c,\cdot)`는 $`\bot`도 받아들이는 것으로 셈한, $`f_c`에 의한 $`Q`의 역상이다.

*단언 안의 묶인 이름.* 정의 10.4에서 $`\varphi` 안의 양화사는 정수 위를 움직이고 어떤 프로그램 이름도 묶지 않으므로, 치환은 바인더를 만나지 않는다. 식이 프로그램 이름을 묶는 언어에서는 *포획 회피 치환*이 필요하다([14장](chapter-14/index.html)).

# 연습문제
%%%
tag := "ch10-s8"
number := false
%%%

*10.1.* 서로 다른 $`x,y`에 대해 $`a=x+y`, $`e=y+1`로 두자. $`a[e/x]`와 $`a[x/y]` 각각에 대해 (i) 치환한 식을 쓰고, (ii) $`\sigma(x)=4`, $`\sigma(y)=2`에서 그 값을 계산하고, (iii) _원래_ $`a`가 같은 값을 갖게 되는 상태 갱신 하나를 제시하라.

*10.2.* 서로 다른 $`x,y`와 명령 `x := y + 2; y := x + 1`, 사후 조건 $`y=10`에 대해, 정리 10.10과 보조정리 10.12를 써서 두 대입 사이의 중간 단언과 사전 조건을 계산하라. 그다음 _계산한 사전 조건을 만족하는_ 초기 상태를 하나 골라 앞으로 실행하면서, 첫 대입 직후에 중간 단언이, 마지막에 사후 조건이 성립하는지 확인하라.

*10.3.* 삼중항 $`\{Q\}\,x:=e\,\{Q[e/x]\}`가 일반적으로 타당하지 않음을 보이는 $`Q`, $`e`, 상태를 제시하라.

*10.4.* 모든 $`i`에 대해 $`x\notin\mathrm{FV}(a_i)`라 하자([1장 정의 1.9](chapter-01/index.html#ch01-s3)). 첫 주장은 _구문적_ 등식이므로 보조정리 10.3만으로는 증명되지 않는다. 합성 식에 대한 가정이 그 부분들에 대해 무엇을 말하는지 먼저 확인한 다음, 구조적 귀납법으로 $`a_i[e/x]=a_i`를 증명하라. 이로부터 $`Q=\varphi(a_1,\dots,a_j)`에 대해 $`\models\{Q\}\,x:=e\,\{Q\}`를 결론지어라. 치환 없이 같은 결론을 주는 1장의 결과는 무엇인가?

*10.5.* $`W=\mathsf{while\ true\ do\ skip}`이라 하자. 모든 $`\{P\}\,W\,\{Q\}`가 타당한 이유를 설명하고, 모든 $`c`에 대해 $`\{P\}\,(W;c)\,\{Q\}`가 타당함을 보여라.

*10.6.* 가드([A.4](imp-card/index.html#imp-a4))에 대한 $`b[e/x]`를 구조적 재귀로 정의하고 $`B(b[e/x],\sigma)=B(b,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`를 증명하라. 어느 경우에 보조정리 10.3을 쓰는가?

*10.7.* 서로 다른 $`x,y`에 대해 정리 10.18을 써서 $`\mathrm{wlp}(x:=x+1;\ \mathsf{if}\ x\le5\ \mathsf{then}\ y:=x\ \mathsf{else}\ y:=0,\ \ y\ge1)`을 계산하라. 각 단계에서 쓴 규칙을 밝혀라.

*10.8.* $`\mathrm{wlp}(c,Q_1\wedge Q_2)=\mathrm{wlp}(c,Q_1)\wedge\mathrm{wlp}(c,Q_2)`와 $`\mathrm{wlp}(c,\mathsf{true})=\mathsf{true}`를 증명하라. 이어서 $`\mathrm{wlp}(c,Q_1\vee Q_2)=\mathrm{wlp}(c,Q_1)\vee\mathrm{wlp}(c,Q_2)`를 증명하고, 어느 방향에 결정성([3장 정리 3.7](chapter-03/index.html#ch03-s2))이 필요한지 밝혀라.

*10.9.* 연습문제 10.5의 $`W`에 대해 $`\mathrm{wlp}(W,\mathsf{false})`는 모든 상태에서 성립하고, $`\mathrm{wlp}(x:=e,\mathsf{false})`는 어떤 상태에서도 성립하지 않음을 보여라. 그렇다면 사후 조건이 $`\mathsf{false}`인 삼중항에 대해 정리 10.15는 무엇을 말하는가?

*심화 문제.* _동시_ 대입 $`(x,y):=(e_1,e_2)`에서는 두 우변을 같은 초기 상태에서 평가한 뒤, 두 이름을 함께 갱신한다. 거꾸로 보면 두 치환은 _원래_ 출현들에 동시에 작용하며, 어느 쪽도 다른 쪽의 결과에 적용되지 않는다. 서로 다른 이름에 대해, $`x=y\land y\ge4`에 대한 `x := y; y := x`의 사전 조건을 계산하고 맞바꿈 $`(x,y):=(y,x)`의 사전 조건과 비교하라. 두 사전 조건을 구별하는 상태를 찾아라.

::::proofExercise
보조정리 10.3의 변수 경우를 증명하라. 그다음 이 보조정리를 써서 식으로 쓴 사후 조건에 대한 정리 10.10을 보이고, 보조정리 10.11로부터 정리 10.18(b)를 이끌어 내라.

:::disclosure
증명 개요

보조정리 10.3은 $`e,x,\sigma`를 고정한 채 $`L(a)\coloneqq\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`에 대해 $`a`에 대한 구조적 귀납법으로 증명한다. 정리 10.10에는 귀납법이 필요 없다. 역전(보조정리 3.4)이 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`를 주므로 $`\sigma`에서의 사전 조건이 곧 $`\sigma'`에서의 사후 조건이다. 정리 10.18(b)는 정리 10.15·따름정리 10.16과 보조정리 10.11을 짝지어 얻는다.
:::
::::

# 세미나 읽기
%%%
tag := "ch10-s9"
number := false
%%%

*정의 · 10분.* 예 10.2를 두 순서로 계산한다. 치환한 뒤 평가하는 순서와, 갱신한 뒤 평가하는 순서다. 사후 조건 $`x=8`을 상태들의 집합으로 그리고 $`\sigma`에서 $`\sigma[x\mapsto\sigma(x)+3]`으로 가는 화살표를 그린 뒤 표 10.1을 살펴본다.

*공동 증명 · 30분.* 한 사람이 보조정리 10.3의 변수 경우 두 갈래와 정리 10.10을 증명한다. 둘째 사람이 보조정리 10.11을 증명하면서 ($`\Rightarrow`) 방향의 실행을 누가 대 주는지 묻는다. 끝으로 정리 10.15와 정리 10.18의 순차 합성·조건문 경우를 증명한다.

*증명 검토 · 20분.* 연습문제 10.2와 연습문제 10.7을 거꾸로 계산한 뒤, 한 상태에서 앞으로 실행해 검산한다. 연습문제 10.3으로 대입 규칙의 방향을 점검하고 표 10.2로 정리 10.10, 보조정리 10.11, 정리 10.18(b)를 가른다.

*진행자 힌트.* 글자 치환을 하기 전에 갱신된 상태에 $`Q`를 적용한 식부터 적게 하라. 같은 이름의 초기 값과 최종 값을 따로 추적하고, $`\mathrm{wlp}`(발산 시 공허하게 참)와 $`\mathrm{wp}`(12장)의 차이를 분명히 짚는다.

# 해답과 더 읽을거리
%%%
tag := "ch10-s10"
number := false
%%%

*10.1.* $`a[e/x]=(y+1)+y`, 값은 5, 갱신은 $`\sigma[x\mapsto3]`. $`a[x/y]=x+x`, 값은 8, 갱신은 $`\sigma[y\mapsto4]`. 저장되는 값은 모두 원래 상태에서 계산한다.

*10.2.* 중간 단언은 $`x+1=10`, 사전 조건은 $`(y+2)+1=10`, 곧 $`y=7`이다. $`y=7`에서 첫 대입으로 $`x=9`가 되어 $`x+1=10`이 성립하고, 이어서 $`y=10`이 된다.

*10.3.* $`Q=(x=0)`, $`e=x+1`, 출발 상태 $`x=0`. 후보 사후 조건 $`x+1=0`은 최종 상태 $`x=1`에서 깨진다.

*10.4.* 이항 노드에서 $`x\notin\mathrm{FV}(a_1)\cup\mathrm{FV}(a_2)`는 $`x`가 두 집합 어디에도 없다는 뜻이므로, 두 귀납가정에서 $`a_i[e/x]=a_i`를 얻는다. 그러면 보조정리 10.9에서 $`Q[e/x]=Q`이고, 정리 10.10이 삼중항을 준다. 치환 없이 하려면 [1장 따름정리 1.11](chapter-01/index.html#ch01-s3)(상태 갱신)을 쓴다.

*10.5.* $`W`에는 종료하는 실행이 없으므로 정의 10.5의 전제가 결코 성립하지 않는다. $`W;c`에 대해서는 [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)이 $`W`의 종료 실행을 만들어 내게 되는데 이는 불가능하다. [11장 연습문제 11.4](chapter-11/index.html#ch11-s9)는 Hoare 증명 체계에서 $`\{P\}\,W\,\{Q\}`를 유도한다.

*10.6.* 상수는 바뀌지 않고, 비교는 양쪽 피연산자에 치환하며, 부정과 논리곱은 피연산자에 치환한다. 비교 경우에서 각 피연산자에 보조정리 10.3을 쓰면 $`\mathrm{eval}(a_i[e/x],\sigma)`가 $`\mathrm{eval}(a_i,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`로 바뀐다. 부정과 논리곱은 귀납가정을 쓴다. 이는 A.4의 가드에 대한 CS 보조정리 12.1이다.

*10.7.* 안쪽부터: 정리 10.18(b)에 의해 $`\mathrm{wlp}(y:=x,\,y\ge1)=(x\ge1)`, $`\mathrm{wlp}(y:=0,\,y\ge1)=\mathsf{false}`이다. 정리 10.18(d)에 의해 조건문에서 $`1\le x\le5`를 얻고, 정리 10.18(c)와 (b)로 $`x:=x+1`을 거치면 $`0\le x\le4`가 된다.

*10.8.* 논리곱과 $`\mathsf{true}`는 정의 10.14를 풀어 쓰면 나온다. 논리합에서 ($`\Leftarrow`)는 보조정리 10.17이다. ($`\Rightarrow`)에서는 [3장 정리 3.7](chapter-03/index.html#ch03-s2)에 의해 $`\sigma'`가 많아야 하나이다. 없으면 양변이 모두 공허하게 성립하고, 있으면 $`Q_1(\sigma')\lor Q_2(\sigma')`로 경우를 나눈다.

*10.9.* $`W`의 실행은 없으므로 $`\mathrm{wlp}(W,\mathsf{false})`는 모든 곳에서 성립한다. 대입에는 항상 실행이 있으므로 $`\mathrm{wlp}(x:=e,\mathsf{false})`는 어디서도 성립하지 않는다. 정리 10.15에 따라 $`\models\{P\}\,c\,\{\mathsf{false}\}`는 $`P`-상태에서 출발한 $`c`의 실행이 하나도 종료하지 않을 때, 그리고 그때에만 성립한다.

*심화 문제.* 순차 합성은 $`y\ge4`를 주고 동시 맞바꿈은 $`y=x\land x\ge4`를 준다. 상태 $`x=1,y=5`가 둘을 구별한다. 순차 합성은 둘 다 5로 끝나고 맞바꿈은 5와 1로 끝난다.

*더 읽을거리 · 기원과 참고 문헌.* C. A. R. Hoare, “An axiomatic basis for computer programming,” _CACM_ 12(10), 1969는 삼중항과 대입 공리의 원전이다. E. W. Dijkstra, “Guarded commands, nondeterminacy and formal derivation of programs,” _CACM_ 18(8), 1975는 최약 사전 조건을 술어 변환기로 도입했다(전체 정확성 판본). Nipkow와 Klein의 _Concrete Semantics_ §12.2는 구문적 단언과 의미적 단언을 대조하고, §12.3.1은 최약 자유 사전 조건(거기서는 `wp`로 표기)으로 Hoare 논리의 완전성을 증명한다. Winskel의 _The Formal Semantics of Programming Languages_는 Hoare 규칙과 완전성을 전개하며, _Software Foundations_ 2권(PLF)은 Coq로 기계화한 서술을 제공한다. [Concrete Semantics, §§12.2–12.3](https://concrete-semantics.org/concrete-semantics.pdf)

*더 읽을거리 · 단언 안의 묶인 이름.* 정의 10.4에서 $`\varphi` 안의 양화사는 정수 위를 움직이고 프로그램 이름을 묶지 않으므로 치환은 바인더를 만나지 않는다. 프로그램 이름을 묶을 수 있는 단언 언어에서 사후 조건 $`\exists y,\ x<y`와 명령 `x := y`를 생각해 보자. 그대로 치환하면 $`\exists y,\ y<y`(어디서나 거짓)가 되지만, 묶인 변수를 먼저 바꾸어 치환하면 $`\exists z,\ y<z`(어디서나 참)를 얻는다. 정의 10.4에서는 이 사후 조건이 $`\varphi(n_1)\coloneqq\exists k\in\mathbb Z,\ n_1<k`로 둔 $`\varphi(x)`이므로 보조정리 10.9가 곧바로 $`\varphi(y)`를 준다. [14장](chapter-14/index.html)에서 포획 회피 치환을 자세히 다룬다.

# 출처와 형식화
%%%
tag := "ch10-notes"
number := false
%%%

삼중항과 타당성은 Nipkow와 Klein, _Concrete Semantics_, §12.2.2(상태에 대한 술어로서의 단언)를 따르되, [A.5](imp-card/index.html#imp-a5)의 실행 관계에 적용했다. 정의 10.14와 정리 10.15는 CS §12.3.1과 그 Fact 12.3에 대응한다. [Concrete Semantics, §§12.2–12.3, 192–205쪽](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 10.3.* 자체 진술; CS 연습문제 3.3에 대응한다. Lean: [`evalSubst`](lean/Hoare.html#evalSubst) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 10.9.* 자체 진술; CS 보조정리 12.1에 대응한다. Lean: [`writtenSubst`](lean/Hoare.html#writtenSubst) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 10.10.* 자체 진술; CS 보조정리 12.2의 대입 경우에 대응한다. Lean: [`assignmentValid`](lean/Hoare.html#assignmentValid), [`writtenAssignmentValid`](lean/Hoare.html#writtenAssignmentValid) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 10.11.* 자체 진술. Lean: [`assignmentPrecondition`](lean/Hoare.html#assignmentPrecondition) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 10.12.* 자체 진술. Lean: [`validSequence`](lean/Hoare.html#validSequence), [`validConsequence`](lean/Hoare.html#validConsequence) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 10.15.* 자체 진술; CS Fact 12.3에 대응한다. Lean: [`validIffWlp`](lean/Hoare.html#validIffWlp) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 10.16.* 자체 진술. Lean: [`wlpValid`](lean/Hoare.html#wlpValid) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 10.17.* 자체 진술. Lean: [`wlpMono`](lean/Hoare.html#wlpMono) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 10.18.* 자체 진술. Lean: [`wlpSkip`](lean/Hoare.html#wlpSkip), [`wlpAssign`](lean/Hoare.html#wlpAssign), [`wlpSeq`](lean/Hoare.html#wlpSeq), [`wlpIf`](lean/Hoare.html#wlpIf) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
