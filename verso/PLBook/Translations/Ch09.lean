-- English SHA-256: 53167905c7c48b1537edb49abdc959c941ed5d0ef319efcb6f2bb7e1b80faac2
-- Terminology SHA-256: 4e182620d47e99bdb534eec3b1da213bdc9083138078e76cd796528c863c17f9
import PLBook.Disclosure
import PLBook.IMP.Correspondence

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "명령 의미론의 대응" =>
%%%
tag := "ch09"
file := "chapter-09"
%%%

:::chapterGuide
*이 장에서.* 1부 · 표시적 의미론 갈래([7–9장](chapter-07/index.html))의 마지막 장으로, 표시적 의미 $`f_c`를 [2장](chapter-02/index.html)의 큰걸음 실행 규칙과 다시 잇는 다리다.

*7–8장의 한계.* [7–8장](chapter-07/index.html)은 루프를 최소 고정점으로 삼아 $`f_c:\Sigma\to\Sigma_\bot`를 만들었지만, $`f_c`가 실행 관계와 일치한다는 보장은 아직 없다. [5장](chapter-05/index.html)이 이어 준 것은 큰걸음과 작은걸음 실행뿐이다.

*이어지는 내용.* [10장](chapter-10/index.html)(Hoare 논리)은 삼중항의 타당성을 실행으로 정의한다. 정리 9.6 덕분에 같은 정의를 $`f_c`로도 읽을 수 있고, 최약 사전 조건은 바로 이 관점에서 출발한다.
:::

*Lean 4* · [Correspondence.lean](lean/Correspondence.html), [Denotation.lean](lean/Denotation.html) (5개 선언)

:::keyTerms
*
  * 용어
  * 기호
  * 뜻
  * 처음 나오는 곳
*
  * [관계 합성](glossary/index.html#term-relational-composition)
  * $`R\mathbin{;}S`
  * 공통 중간 상태에서 두 관계를 잇는다.
  * [9장](chapter-09/index.html#ch09-s2)
*
  * [중첩 귀납법](glossary/index.html#term-nested-induction)
  * $`Q_W(n)`
  * 루프 경우 안에서 근사 단계를 따라 귀납한다.
  * [9장](chapter-09/index.html#ch09-s3)
*
  * [부분 함수와 그 그래프](glossary/index.html#term-partial-function-and-its-graph)
  * $`\mathrm{graph}(g)`
  * 출력이 상태인 입력·출력 쌍을 모은다.
  * [3장](chapter-03/index.html#ch03-s3)
*
  * [표시](glossary/index.html#term-denotation)
  * $`f_c`
  * 명령의 수학적 의미를 상태 변환기로 나타낸다.
  * [1장](chapter-01/index.html#ch01-s9)
:::

# 동기: 한 루프에 대한 두 가지 설명
%%%
tag := "ch09-s1"
%%%

지금까지 명령이 하는 일을 서로 독립적으로 두 번 정의했다. [2장](chapter-02/index.html)은 추론 규칙으로 정의한다. 유한한 유도 트리가 있을 때 판단 $`\sigma\vdash c\Downarrow\sigma'`가 성립한다. [7–8장](chapter-07/index.html)은 함수로 정의한다. $`f_c(\sigma)`는 $`c`에 대한 구조적 재귀로 계산되고, 루프의 의미는 펼침 연산자의 최소 고정점이다. 두 정의가 같은 언어를 기술한다는 보장은 처음부터 주어지지 않는다. 컴파일러 개발자에게 익숙한 상황이다. 참조 인터프리터와 따로 쓴 명세가 있으면, 어느 한쪽을 다른 쪽의 기준으로 믿기 전에 둘이 일치함을 먼저 증명해야 한다. 이 장에서 그 일치를 증명한다.

*예 9.1 (한 루프, 두 설명).* $`W=\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1`이라 하자. $`\sigma(x)=0`, $`\sigma_1=\sigma[x\mapsto1]`, $`\sigma'=\sigma_1[x\mapsto2]`로 둔다. [A.4](imp-card/index.html#imp-a4)에 따라 가드 $`x<2`는 $`\neg(2\le x)`의 약기이며, $`\sigma`와 $`\sigma_1`에서는 참이고 $`\sigma'`에서는 거짓이다.

*운영적 설명.* $`\sigma\vdash W\Downarrow\sigma'`의 유도 $`D`를 뿌리부터 위로 읽으면 루프 판단이 세 개 나온다.

1. 루프 반복 규칙으로 $`\sigma\vdash W\Downarrow\sigma'`. 본체 전제는 $`\sigma\vdash x:=x+1\Downarrow\sigma_1`이다.
2. 루프 반복 규칙으로 $`\sigma_1\vdash W\Downarrow\sigma'`. 본체 전제는 $`\sigma_1\vdash x:=x+1\Downarrow\sigma'`이다.
3. 루프 탈출 규칙으로 $`\sigma'\vdash W\Downarrow\sigma'`.

*표시적 설명.* [8장 정의 8.1과 정의 8.3](chapter-08/index.html#ch08-s2)의 펼침 연산자와 근사 $`w_0=\lambda\sigma.\bot`, $`w_{n+1}=F(w_n)`으로 계산하면

$$`w_1(\sigma')=\sigma',\qquad w_2(\sigma_1)=w_1(\sigma')=\sigma',\qquad w_3(\sigma)=w_2(\sigma_1)=\sigma'.`

따라서 $`f_W(\sigma)=\sigma'`이다. $`\sigma'`에서의 탈출은 $`\sigma'`가 처음 결과로 나오는 단계에 대응하고, 반복 규칙 하나는 단계 하나에 대응한다.

이 장 내내 품고 갈 질문이 하나 있다. [8장](chapter-08/index.html#ch08-s5)은 $`f_W`가 $`F`의 _최소_ 고정점이어야 한다고 고집했다. 아무 고정점이나 쓰면 안 될까? 고정점 방정식만 만족하는 의미라면, 실행 규칙으로는 끝나지 않는 루프에도 결과를 붙여 버릴 수 있지 않을까? 답은 9.6절에 있다. 대응의 한 방향은 방정식만으로 충분하지만, 다른 방향에는 최소성이 꼭 필요하다.

# 정의: 그래프와 중간 상태
%%%
tag := "ch09-s2"
%%%

두 설명이 만들어 내는 대상의 종류가 다르다. 한쪽은 유도 가능한 판단의 집합이고, 다른 쪽은 $`\Sigma_\bot`로 가는 함수다. 비교하려면 함수를 순서쌍의 집합으로 바꾸어야 한다.

*정의 9.2 (상태 변환기의 그래프).* 상태 변환기 $`g:\Sigma\to\Sigma_\bot`에 대해

$$`\mathrm{graph}(g)=\{(\sigma,\sigma')\in\Sigma\times\Sigma\mid g(\sigma)=\sigma'\}.`

둘째 성분에는 상태만 오고 $`\bot`은 오지 않는다. [6장 정의 6.2](chapter-06/index.html#ch06-s1)에서 $`\mathrm{Exec}(c)=\{(\sigma,\sigma')\mid\sigma\vdash c\Downarrow\sigma'\}`로 정의했음을 떠올리자. 예 9.1에서 $`(\sigma,\sigma')`, $`(\sigma_1,\sigma')`, $`(\sigma',\sigma')`는 $`\mathrm{graph}(f_W)`와 $`\mathrm{Exec}(W)`에 모두 속한다.

두 설명이 만나는 자리는 순차 합성이다. $`c_1;c_2`의 순차 합성 규칙은 중간 상태를 요구하지만, 의미 $`f_{c_1;c_2}=f_{c_2}^\dagger\circ f_{c_1}`([7장 정의 7.6](chapter-07/index.html#ch07-s2))에서는 중간 상태가 엄격 확장 안에 숨어 있다.

*예 9.3 (엄격 확장을 거치는 순차 합성).* $`x\ne y`이고 $`c_1=(x:=1)`, $`c_2=(y:=x+1)`이라 하자. $`f_{c_1}(\sigma)=\sigma[x\mapsto1]=:\sigma_1`은 상태이므로 $`f_{c_2}^\dagger(\sigma_1)=f_{c_2}(\sigma_1)=\sigma_1[y\mapsto2]`이다. 앞 명령이 $`\mathsf{while\ true\ do\ skip}`이었다면 그 의미는 모든 상태에서 $`\bot`이고(§9.6), 엄격 확장도 $`\bot`을 돌려주므로 중간 상태라는 것이 아예 없다.

:::annotatedFormula
*합성에서 두 실행을 잇는 상태*

$$`h^\dagger(g(\sigma))=\sigma'\ \Longleftrightarrow\ \exists\sigma_1\in\Sigma,\ g(\sigma)=\sigma_1\ \land\ h(\sigma_1)=\sigma'`

* $`g`는 $`\sigma`에서 첫 부분을 실행한다. 결과가 상태이면 그 상태가 증인 $`\sigma_1`이다.
* $`h^\dagger`는 상태를 받으면 $`h`에 넘기고 $`\bot`을 받으면 그대로 돌려준다. 첫 부분이 발산하면 증인이 없다.
* 유도가 주어지면 연결 지점에서 증인을 가져온다. 합성 결과 $`\sigma'`이 주어지면 증인을 찾아 두 전제의 유도를 만든다.
:::

*보조정리 9.4 (중간 상태).* 상태 변환기 $`g,h`와 상태 $`\sigma,\sigma'`에 대해

$$`h^\dagger(g(\sigma))=\sigma'\iff\exists\sigma_1\in\Sigma,\ g(\sigma)=\sigma_1\land h(\sigma_1)=\sigma'.`

*증명 전략.* $`g(\sigma)`에 대해 아는 것은 $`\bot`이거나 상태라는 사실뿐이므로, 그 결과로 경우를 나누면 충분하다([7장 보조정리 7.13](chapter-07/index.html#ch07-s4)과 비교).

*증명.*

1. $`g(\sigma)=\bot`인 경우. 왼쪽은 $`\bot=\sigma'`가 되는데, $`\bot`은 상태가 아니므로 거짓이다. 오른쪽도 $`g(\sigma)`가 상태가 아니므로 거짓이다.
2. $`g(\sigma)=\sigma''\in\Sigma`인 경우. 왼쪽은 $`h(\sigma'')=\sigma'`가 된다.
3. ($`\Rightarrow`) $`\sigma_1=\sigma''`로 잡는다.
4. ($`\Leftarrow`) 어떤 증인이든 $`\sigma_1=g(\sigma)=\sigma''`를 만족하므로 $`h(\sigma'')=\sigma'`이다. $`\square`

:::disclosure
Lean 4 형식화 · intermediateStore

```signature
theorem PLBook.IMP.intermediateStore
    (g h : PLBook.IMP.Meaning) (s t : PLBook.IMP.store) :
    PLBook.IMP.extend h (g s) = some t ↔ ∃ m, g s = some m ∧ h m = some t
```

`g s`를 `none`과 `some m`으로 나누고 한 줄로 `extend`를 단순화한다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#intermediateStore)
:::

*정의 9.5 (관계 합성).* 관계 $`R,S\subseteq\Sigma\times\Sigma`의 *관계 합성*은 $`R\mathbin{;}S=\{(\sigma,\sigma')\mid\exists\sigma_1,\ (\sigma,\sigma_1)\in R\land(\sigma_1,\sigma')\in S\}`로 정의한다.

보조정리 9.4는 정확히 $`\mathrm{graph}(h^\dagger\circ g)=\mathrm{graph}(g)\mathbin{;}\mathrm{graph}(h)`를 말한다. 일반적인 관계라면 중간 상태 후보가 여럿일 수 있지만, 여기서는 첫 계산이 함수이므로 후보가 결과 $`g(\sigma)` 하나뿐이다.

# 대응 정리와 증명 전략
%%%
tag := "ch09-s3"
%%%

*정리 9.6 (대응).* 모든 명령 $`c`와 모든 상태 $`\sigma,\sigma'\in\Sigma`에 대해

$$`\sigma\vdash c\Downarrow\sigma'\iff f_c(\sigma)=\sigma'.`

같은 말로 $`\mathrm{graph}(f_c)=\mathrm{Exec}(c)`이다. $`\sigma'`는 상태만 가리키며 $`\bot`이 될 수 없다.

:::disclosure
Lean 4 형식화 · executionIffDenotation

```signature
theorem PLBook.IMP.executionIffDenotation
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.denote c s = some t
```

정방향 `executionDenotes`는 고정점 등식 `(loopLeastFixed _ _).1`을 쓰고 `cexec` 유도를 따라 귀납한다. 역방향 `denotesExecution`은 `s`와 `t`를 일반화하고 `c`에 대해 구조적 귀납법을 쓴다. `WHILE`의 경우에는 `chainSup_some`으로 얻은 단계 `n`에 대해 중첩 귀납법을 쓴다. [Correspondence.lean에서 전체 증명 보기](lean/Correspondence.html#executionIffDenotation)
:::

*왜 귀납법이 두 가지인가?* ($`\Rightarrow`) 방향에서는 유도가 주어지므로 유도에 대한 귀납법을 쓸 수 있다. 이것이 루프 경우에 결정적이다. 둘째 전제가 _같은_ 명령 $`W`에 관한 것이어서 구문으로는 귀납가정을 얻을 수 없기 때문이다. ($`\Leftarrow`) 방향에서는 아직 유도가 없고 오히려 만들어야 하므로, 손에 쥔 유일한 유한 대상인 명령 $`c`에 대한 구조적 귀납법을 쓴다. 루프에서는 구조적 귀납가정이 본체에 대해서만 주어지고 루프 자체에 대해서는 주어지지 않으므로, 그 경우 안에서 근사 단계 $`n`에 대한 귀납을 한 번 더 한다. 바깥 귀납가정을 그대로 쓸 수 있는 채로 한 귀납법의 어느 경우 안에서 수행하는 귀납을 *중첩 귀납법*이라 한다.

*표 9.A (정리 9.6의 두 방향 비교).*

:::table +header
*
  * 관점
  * 유도 → 의미 (§9.4)
  * 의미 → 유도 (§9.5)
*
  * 주어진 것
  * 유도 $`D:\sigma\vdash c\Downarrow\sigma'`
  * 등식 $`f_c(\sigma)=\sigma'`
*
  * 귀납 대상
  * 유도 $`D`
  * 명령 $`c`, 루프에서는 단계 $`n`에 대한 중첩 귀납
*
  * 귀납 성질
  * $`P(D)\coloneqq(f_c(\sigma)=\sigma')` ($`D`가 상태를 고정)
  * $`Q(c)\coloneqq\forall\sigma,\sigma'.\ f_c(\sigma)=\sigma'\Rightarrow\sigma\vdash c\Downarrow\sigma'`
*
  * 보조정리 9.4의 방향
  * 오른쪽 → 왼쪽 (전제에서 증인을 얻음)
  * 왼쪽 → 오른쪽 (증인을 꺼냄)
*
  * 루프 도구
  * 고정점 방정식 $`f_W=F(f_W)`만
  * 근사 $`w_n`과 그 최소 상계
*
  * 최소성 필요?
  * 아니오
  * 예 (예 9.9)
*
  * 만들어 내는 증인
  * 결과 등식
  * 유도 트리
*
  * 루프 경우에 작아지는 대상
  * $`W`의 남은 실행을 나타내는 전제 유도의 높이가 낮다.
  * 본체는 더 작은 명령이다. $`n+1` 단계에서 $`W`의 남은 실행에는 $`n` 단계를 쓴다.
:::

양화의 위치는 일부러 그렇게 정한 것이다. $`P(D)` 안에는 양화가 없다. 각 전제가 자기 상태를 고정하기 때문이다. $`Q(c)`에서는 상태를 안쪽에서 양화한다. 순차 합성 경우에 $`c_2`의 귀납가정을 $`\sigma`가 아니라 중간 상태에서 써야 하기 때문이며, [3장 결정성 증명](chapter-03/index.html#ch03-s2)에서 얻은 교훈과 같다.

# 증명, 방향 1: 유도에서 의미로
%%%
tag := "ch09-s4"
%%%

모든 유도 $`D:\sigma\vdash c\Downarrow\sigma'`에 대해 $`P(D)`를 유도에 대한 귀납법으로 보인다. $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`의 펼침 연산자([8장 정의 8.1](chapter-08/index.html#ch08-s2))는

$$`F(h)(\sigma)=\begin{cases}h^\dagger(f_{c_1}(\sigma))&\text{if }B(b,\sigma)=\mathsf{true},\\ \sigma&\text{if }B(b,\sigma)=\mathsf{false},\end{cases}`

이고, [정리 8.13(a)](chapter-08/index.html#ch08-s5)에 따라 $`f_W=F(f_W)`이다. 이 방향에서는 이 방정식만 쓴다.

*skip·대입.* $`D`는 공리이고 결론은 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma` 또는 $`\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다. [정의 7.6](chapter-07/index.html#ch07-s2)이 $`\sigma`에서의 의미로 같은 상태를 준다.

*순차 합성.* $`c=c_1;c_2`이고 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`이다.

1. 귀납가정: $`f_{c_1}(\sigma)=\sigma_1`, $`f_{c_2}(\sigma_1)=\sigma'`.
2. 증인 $`\sigma_1`로 보조정리 9.4를 오른쪽에서 왼쪽으로 쓰면 $`f_{c_2}^\dagger(f_{c_1}(\sigma))=\sigma'`.
3. [정의 7.6](chapter-07/index.html#ch07-s2)에 따라 좌변은 $`f_{c_1;c_2}(\sigma)`이다.

*조건문.* $`I=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`에서 $`B(b,\sigma)`가 고르는 가지를 $`k`라 하자. 전제 $`D_1:\sigma\vdash k\Downarrow\sigma'`에서 $`f_k(\sigma)=\sigma'`를 얻고, [정의 7.6](chapter-07/index.html#ch07-s2)에 따라 $`f_I(\sigma)=f_k(\sigma)`이다.

*루프 탈출.* $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이다. 그러면 $`f_W(\sigma)=F(f_W)(\sigma)=\sigma`.

*루프 반복.* 측면 조건은 $`B(b,\sigma)=\mathsf{true}`, 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`, 귀납가정은 $`P(D_1):f_{c_1}(\sigma)=\sigma_1`과 $`P(D_2):f_W(\sigma_1)=\sigma'`이다.

1. 고정점 방정식([정리 8.13(a)](chapter-08/index.html#ch08-s5)): $`f_W(\sigma)=F(f_W)(\sigma)`.
2. 가드가 참이므로 $`F(f_W)(\sigma)=f_W^\dagger(f_{c_1}(\sigma))`.
3. $`P(D_1)`로 $`f_W^\dagger(f_{c_1}(\sigma))=f_W^\dagger(\sigma_1)`.
4. $`\sigma_1`은 상태이므로 $`f_W^\dagger(\sigma_1)=f_W(\sigma_1)`.
5. $`P(D_2)`로 $`f_W(\sigma_1)=\sigma'`.
6. 1–5단계를 이으면 $`f_W(\sigma)=\sigma'`.

3–5단계는 증인 $`\sigma_1`로 보조정리 9.4를 오른쪽에서 왼쪽으로 쓴 것이다. 핵심은 5단계다. $`D_2`는 같은 명령 $`W`에 관한 유도이고, $`P(D_2)`는 $`D_2`가 $`D`의 진부분 유도이기 때문에 유도에 대한 귀납법에서만 얻을 수 있다. 이로써 방향 1이 증명된다.

# 증명, 방향 2: 의미에서 유도로
%%%
tag := "ch09-s5"
%%%

모든 명령 $`c`에 대해 $`Q(c)`를 $`c`에 대한 구조적 귀납법으로 보인다.

*skip·대입.* $`f_{\mathsf{skip}}(\sigma)=\sigma`이므로 $`\sigma'=\sigma`이고 skip 규칙을 적용한다. $`x:=e`이면 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이고 대입 규칙을 적용한다.

*순차 합성.* $`c=c_1;c_2`, 귀납가정 $`Q(c_1)`, $`Q(c_2)`, 가정 $`f_c(\sigma)=\sigma'`.

1. [정의 7.6](chapter-07/index.html#ch07-s2)에 따라 $`f_{c_2}^\dagger(f_{c_1}(\sigma))=\sigma'`.
2. 보조정리 9.4를 왼쪽에서 오른쪽으로 쓰면 $`f_{c_1}(\sigma)=\sigma_1`, $`f_{c_2}(\sigma_1)=\sigma'`인 상태 $`\sigma_1`이 있다.
3. $`(\sigma,\sigma_1)`에 $`Q(c_1)`을 적용하면 $`\sigma\vdash c_1\Downarrow\sigma_1`.
4. $`(\sigma_1,\sigma')`에 $`Q(c_2)`를 적용하면 $`\sigma_1\vdash c_2\Downarrow\sigma'`(여기서 $`Q` 안쪽의 양화를 쓴다).
5. 순차 합성 규칙으로 $`\sigma\vdash c_1;c_2\Downarrow\sigma'`.

*조건문.* 고른 가지 $`k\in\{c_1,c_2\}`는 직접 부분이다. $`f_k(\sigma)=f_I(\sigma)=\sigma'`에서 $`Q(k)`로 $`\sigma\vdash k\Downarrow\sigma'`를 얻고 조건문 규칙을 적용한다.

*루프.* $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`, 귀납가정 $`Q(c_1)`, 가정 $`f_W(\sigma)=\sigma'`.

1. *유한 단계로 환원.* 결과 $`w_0(\sigma)\sqsubseteq w_1(\sigma)\sqsubseteq\cdots`는 증가한다([8장 보조정리 8.8](chapter-08/index.html#ch08-s4)). $`f_W(\sigma)`는 그 최소 상계다([정의 8.9](chapter-08/index.html#ch08-s4)). [7장 보조정리 7.17](chapter-07/index.html#ch07-s5)에 따라 이런 열은 계속 $`\bot`이거나, 어느 상태에 도달한 뒤 그대로 머문다. $`f_W(\sigma)=\sigma'`이므로 $`w_n(\sigma)=\sigma'`인 단계 $`n`이 있다.
2. *중첩 귀납.* 모든 자연수 $`n`에 대해 $`Q_W(n)`을 보인다. 여기서

$$`Q_W(n)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ w_n(\sigma)=\sigma'\Rightarrow\sigma\vdash W\Downarrow\sigma'.`

* *단계 $`0`.* $`w_0(\sigma)=\bot`은 상태가 아니므로 보일 것이 없다.
* *단계 $`n+1`.* 귀납가정 $`Q_W(n)`과 $`w_{n+1}(\sigma)=F(w_n)(\sigma)=\sigma'`를 가정한다. $`B(b,\sigma)=\mathsf{false}`이면 $`\sigma'=\sigma`이고 루프 탈출 규칙을 적용한다. $`B(b,\sigma)=\mathsf{true}`이면 $`w_n^\dagger(f_{c_1}(\sigma))=\sigma'`이고, 보조정리 9.4로 $`f_{c_1}(\sigma)=\sigma_1`, $`w_n(\sigma_1)=\sigma'`인 $`\sigma_1`을 얻는다. $`(\sigma,\sigma_1)`에 $`Q(c_1)`을 적용해 $`\sigma\vdash c_1\Downarrow\sigma_1`을, $`(\sigma_1,\sigma')`에 $`Q_W(n)`을 적용해 $`\sigma_1\vdash W\Downarrow\sigma'`를 얻고, 루프 반복 규칙으로 $`\sigma\vdash W\Downarrow\sigma'`를 얻는다.

3. *결론.* 1단계에서 찾은 $`n`에 대해 $`Q_W(n)`을 $`(\sigma,\sigma')`에 적용한다.

본체에 대한 가정은 더 작은 명령에서, 루프에 대한 가정은 더 작은 단계에서 온다. 이로써 정리 9.6의 증명이 끝난다. $`\square`

예 9.1에서 단계 번호를 확인하자. $`x=0`에서 시작하면 본체를 두 번 실행한다. $`2` 단계에서 시작하면 두 번째 실행 뒤에 $`0` 단계가 남는다. 이 단계는 가드를 검사하지 않고 언제나 $`\bot`을 돌려준다. $`3` 단계에서 시작하면 두 번째 실행 뒤에 $`1` 단계가 남는다. 이 단계에서는 가드를 검사하고, 거짓이므로 최종 상태를 돌려준다. 본체 실행 횟수만 세면 결과가 나오는 단계를 하나 일찍 잡게 된다.

# 적용 범위: 발산, 최소성, 동치
%%%
tag := "ch09-s6"
%%%

$`\Omega=\mathsf{while\ true\ do\ skip}`을 보자. [2장 §2.4](chapter-02/index.html#ch02-s4)에서 이 명령에는 종료하는 유도가 없음을 보였다. 그 의미는 모든 상태에서 $`\bot`이다. 단계에 대한 귀납으로 $`w_{n+1}(\sigma)=w_n^\dagger(\sigma)=w_n(\sigma)=\bot`이기 때문이다. 정리 9.6은 상태에 대해서만 말하며, “최종 상태가 $`\bot`이다”라는 결론을 내는 규칙은 없다. $`\bot`에는 간접적으로, 즉 모든 상태를 배제함으로써 도달한다. $`\Sigma_\bot`에 상태 말고는 원소가 하나뿐이어서 이 방법이 통한다.

*따름정리 9.7 (그래프와 발산).* 모든 명령 $`c`에 대해 $`\mathrm{graph}(f_c)=\mathrm{Exec}(c)`이다. 또한 모든 상태 $`\sigma`에 대해, $`f_c(\sigma)=\bot`일 필요충분조건은 $`\sigma\vdash c\Downarrow\sigma'`를 만족하는 상태 $`\sigma'`가 없는 것이다.

*증명.*

1. 첫 주장은 각 순서쌍에 정리 9.6을 적용한 것이다.
2. $`f_c(\sigma)=\sigma'`가 상태이면 정리 9.6이 유도를 준다. 따라서 유도가 없으면 $`f_c(\sigma)=\bot`일 수밖에 없다.
3. 거꾸로 $`\sigma\vdash c\Downarrow\sigma'`이면 정리 9.6에 따라 $`f_c(\sigma)=\sigma'\ne\bot`이다. $`\square`

:::disclosure
Lean 4 형식화 · graphAndDivergence

```signature
theorem PLBook.IMP.graphAndDivergence (c : PLBook.IMP.com) :
    (fun p : PLBook.IMP.store × PLBook.IMP.store ↦ PLBook.IMP.denote c p.1 = some p.2) =
        (fun p ↦ PLBook.IMP.cexec p.1 c p.2) ∧
    ∀ s, PLBook.IMP.denote c s = none ↔ ¬ ∃ t, PLBook.IMP.cexec s c t
```

그래프 상등에는 `executionIffDenotation`과 `funext`, `propext`를 쓰고, 발산 동치에는 `cases denote c s`로 경우를 나눈다. [Correspondence.lean에서 전체 증명 보기](lean/Correspondence.html#graphAndDivergence)
:::

[3장](chapter-03/index.html#ch03-s3)에서는 결정성을 써서 $`\mathrm{Exec}(c)`를 부분 함수의 그래프로 읽었다. 따름정리 9.7은 그 부분 함수가 바로 $`f_c`가 나타내는 함수임을 밝힌다. 정리 9.6 자체는 결정성을 쓰지 않으며, 오히려 결정성을 다시 증명해 준다(연습문제 9.3).

*따름정리 9.8 (동치의 이전).* 명령 $`c,d`에 대해, [6장 정의 6.2](chapter-06/index.html#ch06-s1)의 의미로 $`c\equiv d`일 필요충분조건은 $`f_c=f_d`이다.

*증명.*

1. ($`\Leftarrow`) $`f_c=f_d`이면 따름정리 9.7에 따라 $`\mathrm{Exec}(c)=\mathrm{graph}(f_c)=\mathrm{graph}(f_d)=\mathrm{Exec}(d)`.
2. ($`\Rightarrow`) $`\sigma`를 고정한다. $`f_c(\sigma)=\sigma'`가 상태이면 $`(\sigma,\sigma')\in\mathrm{Exec}(c)=\mathrm{Exec}(d)`이므로 $`f_d(\sigma)=\sigma'`.
3. $`f_c(\sigma)=\bot`이면 $`(\sigma,\cdot)` 꼴의 순서쌍이 $`\mathrm{Exec}(c)=\mathrm{Exec}(d)`에 없으므로, 따름정리 9.7에 따라 $`f_d(\sigma)=\bot`. $`\square`

:::disclosure
Lean 4 형식화 · equivalentIffDenoteEq

```signature
theorem PLBook.IMP.equivalentIffDenoteEq (c d : PLBook.IMP.com) :
    PLBook.IMP.Equivalent c d ↔ PLBook.IMP.denote c = PLBook.IMP.denote d
```

정방향은 `funext s`로 상태를 고정하고 `denote c s`와 `denote d s`로 경우를 나누어 `executionIffDenotation`으로 실행을 옮기며, 역방향은 양변을 `executionIffDenotation`으로 고쳐 쓴다. [Correspondence.lean에서 전체 증명 보기](lean/Correspondence.html#equivalentIffDenoteEq)
:::

예를 들어 [6장 정리 6.7](chapter-06/index.html#ch06-s2)의 루프 펼침 법칙 $`\mathrm{Exec}(W)=\mathrm{Exec}(\mathsf{if}\ b\ \mathsf{then}\ (c_1;W)\ \mathsf{else\ skip})`은 의미의 등식으로 옮겨진다. 거꾸로 표시적으로 증명한 등식([7장 정리 7.8](chapter-07/index.html#ch07-s3)의 순차 합성 결합법칙 등)도 프로그램 동치로 옮겨진다(연습문제 9.4).

*예 9.9 (어느 방향에 최소성이 필요한가).* $`W=\mathsf{while}\ 0<x\ \mathsf{do\ skip}`이라 하자. [8장 예 8.12](chapter-08/index.html#ch08-s5)에서 상태 위의 항등 함수 $`\mathrm{id}`(상태 변환기로 본 것)는 펼침 연산자의 고정점이지만, 최소 고정점 $`f_W`는 $`0<x`인 곳에서 $`\bot`임을 보였다. $`\mathrm{id}`를 $`W`의 의미로 택했다고 해 보자.

1. 방향 1(§9.4)은 고정점 방정식만 썼으므로 여전히 성립한다.
2. 방향 2는 깨진다. $`\sigma(x)=1`인 $`\sigma`에서 $`\mathrm{id}(\sigma)=\sigma`이지만 $`\sigma\vdash W\Downarrow\sigma`의 유도는 없다. 본체 $`\mathsf{skip}`이 가드를 참으로 남겨 두므로 [2장 §2.4](chapter-02/index.html#ch02-s4)의 최소 높이 논증이 그대로 적용된다.
3. 최소성이 쓰이는 곳은 정확히 §9.5 루프 경우의 1단계다. $`f_W`가 내놓는 상태는 모두 어떤 유한 단계에서 이미 나오고, 유한 단계는 유한한 유도에 대응한다.

이것이 §9.1의 질문에 대한 답이다. 고정점 방정식은 의미가 실행에 대해 _건전_하게 해 주고, 최소성은 의미가 실행이 말하는 것 _이상을 말하지 않게_ 해 준다.

# 세 의미론 대응 지도와 Hoare 논리로의 다리
%%%
tag := "ch09-s7"
%%%

이제 1부에는 명령에 대한 세 가지 기술과, 그 사이에 증명된 다리 두 개가 있다.

*표 9.B (1부 의미론의 지도).*

:::table +header
*
  * 관점
  * 큰걸음 ↔ 작은걸음 ([5장](chapter-05/index.html))
  * 큰걸음 ↔ 표시적 (이 장)
  * 공리적 ([10–12장](chapter-10/index.html))
*
  * 비교 대상
  * 유도 트리 대 구성의 유한 경로
  * 유도 트리 대 $`f_c:\Sigma\to\Sigma_\bot`
  * 유도 가능한 삼중항 대 타당한 삼중항
*
  * 진술
  * $`\sigma\vdash c\Downarrow\sigma'`과 $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`의 동치
  * $`\sigma\vdash c\Downarrow\sigma'`과 $`f_c(\sigma)=\sigma'`의 동치
  * 건전성: 유도 가능 $`\Rightarrow` 타당
*
  * 핵심 보조 도구
  * 순차 합성 문맥을 통한 경로 올리기
  * 중간 상태 (보조정리 9.4)
  * 대입 치환, 루프 불변식
*
  * 귀납법
  * 유도에 대한 귀납법, 경로 길이에 대한 귀납
  * 유도에 대한 귀납법, 명령에 대한 구조적 귀납법 + 단계에 대한 중첩 귀납
  * Hoare 유도에 대한 귀납
*
  * 비종료
  * 무한 경로 ([4장](chapter-04/index.html))
  * $`f_c(\sigma)=\bot` (따름정리 9.7)
  * 부분 정확성에서는 보이지 않음, 전체 정확성은 [12장](chapter-12/index.html)
*
  * 잃는 정보
  * —
  * 중간 구성
  * 단언으로 표현할 수 없는 모든 것
:::

*따름정리 9.10 (종료하는 실행의 세 가지 기술).* 모든 명령 $`c`와 모든 상태 $`\sigma,\sigma'\in\Sigma`에 대해

$$`f_c(\sigma)=\sigma'\iff\sigma\vdash c\Downarrow\sigma'\iff\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

*증명.* 정리 9.6과 [5장 정리 5.8](chapter-05/index.html#ch05-s3)을 합성한다. $`\square`

:::disclosure
Lean 4 형식화 · threeSemanticsAgreement

```signature
theorem PLBook.IMP.threeSemanticsAgreement
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    (PLBook.IMP.denote c s = some t ↔ PLBook.IMP.cexec s c t) ∧
    (PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t))
```

`executionIffDenotation`의 대칭형과 `PLBook.IMP.Paths`의 `terminatingEquivalence`를 하나로 묶는다. [Correspondence.lean에서 전체 증명 보기](lean/Correspondence.html#threeSemanticsAgreement)
:::

*10장으로의 다리.* [10장](chapter-10/index.html)에서는 상태가 $`P`를 만족하면 거기서 시작한 종료 실행이 모두 $`Q`를 만족하는 상태에서 끝날 때 삼중항 $`\{P\}\,c\,\{Q\}`가 타당하다고 한다. 정리 9.6에 따라 이 정의는 이렇게도 읽힌다. $`P(\sigma)`인 모든 $`\sigma`에 대해 $`f_c(\sigma)`가 상태이면 그 상태에서 $`Q`가 성립한다. 이 두 번째 형태에서는 $`c`가 $`Q`를 어길 수 없는 상태들의 집합이 $`f_c`로 계산되는 $`Q`의 함수 하나로 정해진다. 최약 사전 조건([10장](chapter-10/index.html#ch10-s6)에서 예고하고 [12장](chapter-12/index.html)에서 전개한다)의 착상이 여기에 있다. 다만 Hoare 논리는 $`f_c`를 계산하지도, 유도를 만들지도 않고 $`c`에 대해 추론한다. 그것이 지도의 세 번째 갈래다.

# 연습문제
%%%
tag := "ch09-s8"
number := false
%%%

*9.1.* §9.4의 루프 반복 경우를 고정점 방정식을 _쓰지 않고_ 근사만으로 다시 증명하라. $`P(D_2)`에서 $`w_n(\sigma_1)=\sigma'`인 단계 $`n`을 찾고(§9.5 루프 경우의 1단계 참고), $`P(D_1)`을 써서 $`w_{n+1}(\sigma)=\sigma'`를 보여라. 그다음 정보 순서의 어떤 성질이 $`f_W(\sigma)=\sigma'`를 주는가?

*9.2.* 예 9.1에서 $`w_3(\sigma)=\sigma'`로부터 §9.5의 증명을 실행하라. 각 단계에서 $`Q_W`를 어느 상태 쌍에 적용하며 어떤 유도를 얻는지 적어라.

*9.3.* 정리 9.6에서 [3장 정리 3.7](chapter-03/index.html#ch03-s2)(결정성)을 유도하라. 이어서 [3장 예 3.11](chapter-03/index.html#ch03-s3)의 명령 `choose c or d`를 추가하고, `choose (x := 0) or (x := 1)`의 의미로 삼은 어떤 상태 변환기도 정리 9.6을 만족할 수 없음을 보여라.

*9.4.* 따름정리 9.8과 [7장 정리 7.8](chapter-07/index.html#ch07-s3)을 써서, 루프가 있는 명령까지 포함한 모든 명령에 대해 $`(c_1;c_2);c_3\equiv c_1;(c_2;c_3)`임을 증명하라.

*9.5.* 따름정리 9.7과 따름정리 9.10, 그리고 진행([4장 보조정리 4.12](chapter-04/index.html#ch04-progress))과 한 걸음 결정성([4장 보조정리 4.13](chapter-04/index.html#ch04-progress))을 써서, $`f_c(\sigma)=\bot`일 필요충분조건이 $`\langle c,\sigma\rangle`에서 시작하는 무한 경로의 존재임을 보여라.

*심화 문제.* $`\mathrm{Exec}(c)`가 대각선 $`\{(\sigma,\sigma)\mid\sigma\in\Sigma\}`에 포함되는 명령을 _상태 변환기 $`f_c`의 성질로_ 특성화하라. 임의의 $`d`에 대해 $`f_{c;d}`를 기술하라(보조정리 9.4와 예 9.3 참고). “종료한 결과는 모두 입력과 같다”와 “모든 입력에서 종료한다”를 구별하고, 포함 관계만으로는 $`c`를 지워도 된다는 근거가 되지 못함을 보이는 예를 들어라.

::::proofExercise
루프 반복 규칙으로 끝나는 큰걸음 유도에서 출발하라. 두 전제 유도와 고정점 방정식을 써서 초기 상태에서의 루프 의미를 구하라.

:::disclosure
증명 개요

유도에서 의미로(§9.4): $`P(D)\coloneqq(f_c(\sigma)=\sigma')`로 두고 유도 $`D:\sigma\vdash c\Downarrow\sigma'`에 대한 귀납법을 쓴다. 의미에서 유도로(§9.5): $`Q(c)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ f_c(\sigma)=\sigma'\Rightarrow\sigma\vdash c\Downarrow\sigma'`로 두고 $`c`에 대한 구조적 귀납법을 쓴다. 루프 경우에서는 단계 $`n`에 대한 중첩 귀납법으로 $`Q_W(n)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ w_n(\sigma)=\sigma'\Rightarrow\sigma\vdash W\Downarrow\sigma'`를 증명한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch09-s9"
number := false
%%%

*정의 · 10분.* 예 9.1을 칠판에 적는다. 세 루프 판단과 결과 $`w_1(\sigma')`, $`w_2(\sigma_1)`, $`w_3(\sigma)`를 함께 놓는다. 표 9.A를 보며 $`P(D)`, $`Q(c)`, $`Q_W(n)`을 나란히 적고, 각 귀납이 무엇 위에서 돌아가는지 표시한다.

*공동 증명 · 30분.* 발표자가 §9.4의 루프 반복 경우를 증명한다. 이어서 둘째 참가자가 보조정리 9.4로 §9.5의 순차 합성 경우를 증명하며 중간 상태에서 $`Q(c_2)`를 적용하고, 루프 경우의 $`n`에 대한 중첩 귀납을 확인한다.

*증명 검토 · 20분.* 예 9.1 위에서 §9.5의 중첩 귀납을 따라간다(연습문제 9.2). 예 9.9를 논의하며 $`\mathsf{while}\ 0<x\ \mathsf{do\ skip}`의 의미로 항등 함수를 택했을 때 어느 방향이 깨지는지 짚고, 따름정리 9.8과 표 9.B를 검토한다.

*진행자 힌트.* 루프의 결과를 이름 붙이기 전에 본체의 결과를 먼저 이름 붙여라. 본체의 결과는 더 작은 명령에서 오고, 루프의 결과는 §9.4에서는 더 작은 유도에서, §9.5에서는 더 작은 단계에서 온다.

# 해답과 더 읽을거리
%%%
tag := "ch09-s10"
number := false
%%%

*9.1.* $`P(D_2)`에서 $`f_W(\sigma_1)=\sigma'`를 얻고, [보조정리 8.8](chapter-08/index.html#ch08-s4), [정의 8.9](chapter-08/index.html#ch08-s4), [보조정리 7.17](chapter-07/index.html#ch07-s5)에 따라 $`w_n(\sigma_1)=\sigma'`인 단계 $`n`이 있다. 그러면 $`w_{n+1}(\sigma)=F(w_n)(\sigma)=w_n^\dagger(\sigma_1)=w_n(\sigma_1)=\sigma'`이다. $`w_{n+1}\sqsubseteq f_W`이고 평탄 정보 순서에서 상태 아래에는 자기 자신밖에 없으므로 $`f_W(\sigma)=\sigma'`.

*9.2.* $`(\sigma,\sigma')`에서 $`Q_W(3)`으로 시작한다. 가드가 참이고 본체 결과가 $`\sigma_1`이며 $`w_2(\sigma_1)=\sigma'`이고, 본체 가정으로 $`\sigma\vdash x:=x+1\Downarrow\sigma_1`을 얻는다. 다음으로 $`(\sigma_1,\sigma')`에서 $`Q_W(2)`: 마찬가지로 $`w_1(\sigma')=\sigma'`이고 $`\sigma_1\vdash x:=x+1\Downarrow\sigma'`이다. 다음으로 $`(\sigma',\sigma')`에서 $`Q_W(1)`: 가드가 거짓이므로 루프 탈출 규칙으로 $`\sigma'\vdash W\Downarrow\sigma'`를 얻는다. 루프 반복 규칙 두 번으로 예 9.1의 유도가 다시 만들어지고, 단계 $`0`에는 닿지 않는다. 각 단계는 해당 루프 판단의 높이보다 1 크다. 본체 안에 루프가 있으면 본체 유도가 높이만 늘리고 단계는 늘리지 않으므로 이 대응이 깨진다.

*9.3.* 두 유도 $`\sigma\vdash c\Downarrow\sigma'`와 $`\sigma\vdash c\Downarrow\sigma''`가 있으면 방향 1이 $`f_c(\sigma)=\sigma'`와 $`f_c(\sigma)=\sigma''`를 주므로 $`\sigma'=\sigma''`이다. `choose (x := 0) or (x := 1)`에서는 모든 $`\sigma`에서 $`\sigma[x\mapsto0]`과 $`\sigma[x\mapsto1]`이 모두 결과이므로 정리 9.6을 만족하는 상태 변환기는 둘을 다 내놓아야 하지만 두 상태는 $`x`에서 다르다. 이 명령의 의미에는 결과의 집합이 필요하다.

*9.4.* [7장 정리 7.8](chapter-07/index.html#ch07-s3)과 [정의 7.6](chapter-07/index.html#ch07-s2)의 순차 합성 절(루프를 포함한 모든 명령에 성립한다)에 의해 $`f_{(c_1;c_2);c_3}=f_{c_3}^\dagger\circ(f_{c_2}^\dagger\circ f_{c_1})=(f_{c_3}^\dagger\circ f_{c_2})^\dagger\circ f_{c_1}=f_{c_1;(c_2;c_3)}`이다. 따름정리 9.8을 적용한다.

*9.5.* ($`\Leftarrow`) $`\langle c,\sigma\rangle`에서 시작하는 무한 경로가 있다고 하자. 한 걸음 결정성([보조정리 4.13](chapter-04/index.html#ch04-progress))에 의해 $`\langle c,\sigma\rangle`에서 출발하는 모든 유한 경로는 그 무한 경로의 접두사이므로, 나가는 걸음이 없는 $`\langle\mathsf{skip},\sigma'\rangle`에 닿는 경로는 없다. 따름정리 9.10에 의해 $`\sigma\vdash c\Downarrow\sigma'`인 상태 $`\sigma'`가 없으므로 따름정리 9.7에 따라 $`f_c(\sigma)=\bot`이다. ($`\Rightarrow`) $`f_c(\sigma)=\bot`이면 따름정리 9.7과 9.10에 의해 $`\langle c,\sigma\rangle`에서 도달 가능한 구성 가운데 명령이 $`\mathsf{skip}`인 것은 없다. 진행([보조정리 4.12](chapter-04/index.html#ch04-progress))에 의해 도달 가능한 모든 구성은 다시 도달 가능한 후속 구성을 가지므로, $`\langle c,\sigma\rangle`에서 출발해 후속을 거듭 고르면 무한 경로를 얻는다.

*심화 문제.* $`\mathrm{Exec}(c)\subseteq\{(\sigma,\sigma)\mid\sigma\in\Sigma\}`일 필요충분조건은 모든 $`\sigma`에서 $`f_c(\sigma)\in\{\bot,\sigma\}`인 것이다. $`A=\{\sigma\mid f_c(\sigma)=\sigma\}`라 하면 보조정리 9.4에 의해 $`\sigma\in A`에서는 $`f_{c;d}(\sigma)=f_d(\sigma)`, 그 밖에서는 $`\bot`이다. 예: $`c=\mathsf{while}\ 0<x\ \mathsf{do\ skip}`, $`d=\mathsf{skip}`. $`c`를 지우면($`\sigma(x)>0`에서) 발산이 종료로 바뀐다. 모든 뒷부분 $`d`에 대해 지워도 되는 것은 $`f_c=\mathrm{id}`일 때, 그리고 그때뿐이다($`d=\mathsf{skip}`으로 확인).

*더 읽을거리 · 관계로서의 의미와 연료를 쓰는 실행.* Winskel(§§5.2–5.3)과 Nipkow·Klein(_Concrete Semantics_, §11.1)은 명령의 의미를 처음부터 관계로 정의한다. 순차 합성은 관계 합성(정의 9.5)이고, 루프는 관계 위의 최소 고정점이며, 대응 증명에서 루프 경우는 근사 대신 닫힘 논증으로 처리한다. Leroy의 IMP 강의는 연료 상한을 받는 실행 함수를 정의하고 실행 관계에 대한 건전성과 완전성을 증명하는데, 이는 다른 함수에 대한 정리 9.6의 두 방향이다. _The Hitchhiker’s Guide to Logical Verification_, §§11.2–11.7은 관계적 표시 의미론을 Lean으로 전개한다. [Concrete Semantics, §11.1](https://concrete-semantics.org/concrete-semantics.pdf#page=190) · [Leroy, 연료를 쓰는 IMP 실행](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L206-L287) · [Hitchhiker’s Guide](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709)

# 출처와 형식화
%%%
tag := "ch09-notes"
number := false
%%%

실행 규칙은 Leroy의 IMP([A.5](imp-card/index.html#imp-a5))를 따른다. 의미 $`f_c`는 [7–8장](chapter-07/index.html)에서 제시한 Reynolds, _Theories of Programming Languages_, §§2.2–2.4를 따른다. 증명 구조는 Winskel, _The Formal Semantics of Programming Languages_, §5.3을 따른다. Winskel과 _Concrete Semantics_의 Nipkow·Klein은 상태 사이의 관계로 직접 정의한 의미에 대해 대응하는 정리를 증명한다. [Winskel, §5.3](https://doi.org/10.7551/mitpress/3054.001.0001) · [Concrete Semantics, §11.1.1, 183쪽](https://concrete-semantics.org/concrete-semantics.pdf#page=193)

* *보조정리 9.4.* 자체 진술. Lean: [`intermediateStore`](lean/Denotation.html#intermediateStore) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 9.6.* 자체 진술; Winskel 정리 5.7, CS 정리 11.6에 대응한다. Lean: [`executionIffDenotation`](lean/Correspondence.html#executionIffDenotation) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 9.7.* 자체 진술. Lean: [`graphAndDivergence`](lean/Correspondence.html#graphAndDivergence) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 9.8.* 자체 진술; CS 따름정리 11.7에 대응한다. Lean: [`equivalentIffDenoteEq`](lean/Correspondence.html#equivalentIffDenoteEq) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 9.10.* 자체 진술. Lean: [`threeSemanticsAgreement`](lean/Correspondence.html#threeSemanticsAgreement) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
