-- English SHA-256: 5379c6fb35f9f8557436d3052c2cc881bd568bba430cfda121daa523526829fe
-- Terminology SHA-256: f1fea56f039d3cd2bd2f95fa15b61b50e094bc0bd99804b89dc37ae2133736b9
import VersoManual

open Verso.Genre Manual

#doc (Manual) "IMP 언어 카드" =>
%%%
tag := "imp-card"
file := "imp-card"
number := false
%%%

IMP에서 $`x+1`은 식이고 $`x:=x+1`은 명령이다. $`\sigma(x)=3`이면 두 판단은 다음과 같이 읽는다.

* $`\sigma\vdash x+1\Downarrow 4`는 원래 상태에서 계산한 정수를 준다. [산술식 구문](imp-card/index.html#imp-a1), [상태](imp-card/index.html#imp-a2), [평가 규칙](imp-card/index.html#imp-a3)을 보라.
* $`\sigma\vdash x:=x+1\Downarrow\sigma[x\mapsto4]`는 최종 상태 전체를 준다. [가드와 명령](imp-card/index.html#imp-a4)과 [실행 규칙](imp-card/index.html#imp-a5)을 보라.

개별 전이를 따라가려면 [A.6](imp-card/index.html#imp-a6)을 보라.

*메타변수.* $`x,y,z`는 변수 이름, $`n`은 정수, $`e`는 산술식, $`b`는 조건식, $`c,d`는 명령을 나타낸다. $`\sigma,\sigma',\sigma''`은 상태를 나타내고 $`\sigma_1,\sigma_2`는 명령 유도 안의 중간 상태를 가리킨다. 식의 평가 판단에서 $`m,n,n_1,n_2`는 정수를 뜻한다. $`p,q,r`은 구성을 나타낸다.

# A.1 산술식 · 1장
%%%
tag := "imp-a1"
number := false
%%%

$`x`는 변수 이름(문자열), $`n`은 수학적 정수를 나타낸다고 하자. 산술식은 네 생성자로 만든 유한한 트리다.

$$`e ::= n \mid x \mid (e_1+e_2) \mid (e_1-e_2).`

이 문법은 바로 이 네 생성자로 만든 유한한 트리를 정확히 기술한다. 내부 노드의 빼기 기호는 이항 뺄셈을 뜻한다. 잎의 음의 정수는 리터럴이다.

*구조적 귀납법*은 각 생성자를 나누어 성질 $`P(e)`를 증명한다. 이항 노드에서 두 직속 자식에 대한 주장 $`P(e_1)`과 $`P(e_2)`가 *귀납가정*이다.

문자열의 집합을 $`V=\mathrm{Name}`, 정수의 집합을 $`\mathbb Z`, 식 트리의 집합을 $`E`로 쓴다.

*자유 변수.* 함수 $`\operatorname{FV}:E\rightarrow\mathcal{P}(V)`는 각 식에 변수 이름의 집합을 대응시킨다. 여기서 $`\mathcal{P}(V)`는 $`V`의 모든 부분집합의 집합이고, $`\varnothing`은 공집합이며, $`\cup`은 합집합을 뜻한다. 다음과 같이 정의한다.

$$`\begin{aligned}
\mathrm{FV}(n)&=\varnothing & \mathrm{FV}(x)&=\{x\}\\
\mathrm{FV}(e_1+e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2)\\
\mathrm{FV}(e_1-e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2).
\end{aligned}`

# A.2 상태와 갱신 · 1장
%%%
tag := "imp-a2"
number := false
%%%

IMP 프로그램은 입력으로 주어진 초기 상태에서 시작한다. 이 모델에서 상태는 모든 변수 이름에 정수를 하나씩 배정한다. 프로그램이 어떤 변수에 처음 대입하기 전에 그 변수를 읽으면 초기 상태가 제공한 값을 얻는다. 각 상태는 모든 이름에서 정의된 함수, 곧 *전체 함수* $`\sigma:\mathrm{Name}\to\mathbb Z`다. 상태의 집합을 $`\Sigma`로 쓴다. 상태 갱신 $`\sigma[x\mapsto n]`은 $`x`에서의 값이 $`n`이고 다른 모든 이름 $`y`에서의 값이 $`\sigma(y)`인 함수다. 두 상태가 같다는 것은 모든 이름에서 값이 같음을 뜻한다.

# A.3 식 평가 · 1장
%%%
tag := "imp-a3"
number := false
%%%

평가 함수는 *구조적 재귀*로 정의한다. 생성자마다 등식이 하나씩 있으며, 재귀 호출은 직속 자식에 대해서만 이루어진다. 각 이항 노드에서는 같은 상태에서 두 피연산자의 값을 구한다.

$$`\begin{aligned}
\mathrm{eval}(n,\sigma)&=n & \mathrm{eval}(x,\sigma)&=\sigma(x)\\
\mathrm{eval}(e_1+e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)\\
\mathrm{eval}(e_1-e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma).
\end{aligned}`

*평가 판단.* 판단 $`\sigma\vdash e\Downarrow n`이 아래 규칙들에 의한 유한한 유도를 가질 때 그렇게 쓴다. *추론 규칙*은 가로줄 위에 전제를, 아래에 결론을 둔다. 전제가 없는 규칙은 *공리*다. *유도*는 규칙 적용으로 이루어진 유한한 트리로서, 뿌리가 증명된 판단이고 자식들이 전제 판단을 유도한다. $`D`가 뿌리 판단이 $`J`인 유도이면 $`D:J`로 쓰고 $`D`가 $`J`를 유도한다고 말한다.

$$`\frac{}{\sigma\vdash n\Downarrow n}\qquad\frac{}{\sigma\vdash x\Downarrow\sigma(x)}`

$$`\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1+e_2\Downarrow n_1+n_2}
\qquad\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1-e_2\Downarrow n_1-n_2}`

이 네 규칙을 각각 리터럴 공리, 변수 공리, 덧셈 규칙, 뺄셈 규칙이라 부른다. 평가 함수를 기준으로, 건전성은 유도 가능한 모든 결과가 계산된 결과와 같음을 말하고, 완전성은 계산된 결과에 유도가 존재함을 말한다. [정리 1.7](chapter-01/index.html#ch01-s5)이 양방향을 모두 증명한다.

예를 들어 $`\sigma(x)=2`이면 변수 공리와 리터럴 공리가 $`\sigma\vdash x-3\Downarrow -1`의 전제를 제공한다. *역전*은 유도의 가능한 마지막 규칙들과 함께 그 결론이 강제하는 전제와 등식을 되찾는다.

# A.4 가드와 명령 · 2장
%%%
tag := "imp-a4"
number := false
%%%

조건식은 여섯 가지 형태 중 하나를 갖는다.

$$`b ::= \mathsf{true}\mid\mathsf{false}\mid(e_1=e_2)\mid(e_1\le e_2)\mid\neg b\mid(b_1\land b_2).`

그 값 $`B(b,\sigma)`는 불 값이다. 가드 안에서 $`\mathsf{true}`와 $`\mathsf{false}`는 상수 식이고, $`=, \le, \neg, \land`는 언어의 기호다. 상수를 평가하면 $`B(\mathsf{true},\sigma)=\mathsf{true}`와 $`B(\mathsf{false},\sigma)=\mathsf{false}`를 얻는다. 이 등식들의 우변과 아래의 모든 측면 조건 $`B(b,\sigma)=\ldots`에서 이름 $`\mathsf{true}`와 $`\mathsf{false}`는 두 메타 수준의 불 값을 뜻한다. 비교식은 $`\sigma`에서 두 피연산자의 정수 값을 비교한다. 부정은 참과 거짓을 바꾼다. 논리곱은 두 피연산자가 모두 참을 돌려줄 때, 그리고 오직 그때에만 참을 돌려준다. 프로그램에서 $`e_1<e_2`는 $`\neg(e_2\le e_1)`, $`e_1\ne e_2`는 $`\neg(e_1=e_2)`, $`b_1\lor b_2`는 $`\neg(\neg b_1\land\neg b_2)`의 약자다.

$$`c ::= \mathsf{skip}\mid x:=e\mid(c_1;c_2)\mid
\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\mid
\mathsf{while}\ b\ \mathsf{do}\ c.`

조건문이나 반복문을 제어하는 조건식을 그 *가드*라 한다. if 명령에서는 if 뒤 자리에 조건식이 오고 then과 else 뒤 자리에 명령이 온다. 문법이 허용하는 출현 위치로 구분되는 이런 구의 종류를 *구문 범주*라 부른다.

# A.5 큰걸음 실행 · 2장
%%%
tag := "imp-a5"
number := false
%%%

*큰걸음 의미론*에서 판단은 계산 전체를 그 결과와 관련짓는다. 다음 여섯 규칙이 $`\sigma\vdash c\Downarrow\sigma'`을 정의한다. 이 판단은 유한한 유도를 가질 때, 그리고 오직 그때에만 성립한다. skip은 상태를 바꾸지 않고 그대로 둔다. 대입은 초기 상태에서 우변을 평가한다. *순차 합성*은 첫 번째 명령의 최종 상태에서 두 번째 명령을 실행한다. 순차 합성 규칙은 중간 상태 $`\sigma_1`을 통해 두 전제를 연결한다.

$$`\frac{}{\sigma\vdash\mathsf{skip}\Downarrow\sigma}\qquad
\frac{}{\sigma\vdash x:=e\Downarrow\sigma[x\mapsto\mathrm{eval}(e,\sigma)]}`

$$`\frac{\sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash d\Downarrow\sigma'}{\sigma\vdash(c;d)\Downarrow\sigma'}`

$`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`에 대해, $`B(b,\sigma)`가 참이면 $`c`를, 그렇지 않으면 $`d`를 $`k`라 하자. 조건문 규칙은 하나다.

$$`\frac{\sigma\vdash k\Downarrow\sigma'}{\sigma\vdash I\Downarrow\sigma'}`

$`B(b,\sigma)`의 값을 참 또는 거짓으로 고정하면 *파생 규칙*을 얻는다. 그 각 인스턴스는 정의 규칙을 한 번 적용하여 따라 나온다. 가드 $`b` 자체가 치환되는 것은 아니다.

$`W=\mathsf{while}\ b\ \mathsf{do}\ c`라 쓰자. 아래 가로줄 위의 가드 검사는 *측면 조건*이다. 각 등식을 확인하려면 불 함수를 평가한다. 가로줄 위의 실행 판단들, 곧 규칙의 실행 전제에만 부분유도가 필요하다. 가드가 거짓이면 반복문이 종료한다. 가드가 참이면 본체의 실행과 함께 본체의 최종 상태에서 시작하는 반복문의 추가 실행이 모두 필요하다.

$$`\frac{B(b,\sigma)=\mathsf{false}}{\sigma\vdash W\Downarrow\sigma}\qquad
\frac{B(b,\sigma)=\mathsf{true}\quad \sigma\vdash c\Downarrow\sigma_1\quad \sigma_1\vdash W\Downarrow\sigma'}{\sigma\vdash W\Downarrow\sigma'}`

이 여섯 규칙을 각각 skip, 대입, 순차 합성, 조건문, 반복 탈출, 반복 수행 규칙이라 부른다.

*실행 유도의 높이*는 마지막 규칙에 실행 전제가 없을 때 0이다. 그렇지 않으면 직속 실행 부분유도들의 최대 높이에 1을 더한 값이다.

# A.6 전이와 경로 · 4장
%%%
tag := "imp-a6"
number := false
%%%

*구성* $`\langle c,\sigma\rangle`은 잔여 명령 $`c`(아직 남아 있는 작업)와 현재 상태 $`\sigma`로 이루어진다. 구성 $`p`에서 구성 $`q`로 가는 한 *걸음*(또는 전이)을 $`p\to q`로 쓴다. 이때 $`q`를 $`p`의 *후속 구성*이라 부른다. 대입은 현재 상태에서 우변을 평가하고 갱신된 상태와 함께 skip으로 전이한다.

$$`\frac{}{\langle x:=e,\sigma\rangle\to\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle}`

왼쪽에 skip이 있는 순차 합성은 오른쪽 명령으로 전이한다. 왼쪽 명령의 한 걸음은 순차 합성 전체로 끌어올려지며, 그 결과 상태도 함께 옮겨 간다.

$$`\frac{}{\langle \mathsf{skip};d,\sigma\rangle\to\langle d,\sigma\rangle}
\qquad\frac{\langle c,\sigma\rangle\to\langle c',\sigma'\rangle}{\langle c;d,\sigma\rangle\to\langle c';d,\sigma'\rangle}`

$`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`에 대해, 2장 정의 2.3에서와 같이 $`B(b,\sigma)`가 선택한 가지를 $`k`라 하자. $`W=\mathsf{while}\ b\ \mathsf{do}\ c`에 대해, 가드가 거짓이면 반복문을 빠져나가고 참이면 본체를 드러낸다.

$$`\frac{}{\langle I,\sigma\rangle\to\langle k,\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{false}}{\langle W,\sigma\rangle\to\langle\mathsf{skip},\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{true}}{\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle}`

skip 자체에는 나가는 전이가 없다. 이 여섯 규칙을 각각 작은걸음 대입 규칙, skip 제거 규칙, 올림 규칙, 작은걸음 조건문·반복 탈출·반복 수행 규칙이라 부른다.

다음 규칙들이 $`p\to^*q`를 정의한다. $`p`에 머무르거나, 첫 걸음을 내디딘 뒤 그 후속 구성에서 유한 경로를 따라간다.

$$`\frac{}{p\to^*p}\qquad\frac{p\to r\quad r\to^*q}{p\to^*q}`

$`p_0=p`, $`p_n=q`이고 모든 $`0\le i<n`에 대해 $`p_i\to p_{i+1}`인 구성들 $`p_0,\ldots,p_n`이 존재할 때 $`p\to^n q`로 쓴다. 따라서 $`n`은 간선 수를 세며 목록에는 구성이 $`n+1`개 들어 있다.

$`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`일 때 명령 $`c`는 $`\sigma`에서 결과 $`\sigma'`으로 정상 종료한다.

$`p`에서 출발하는 *무한 경로*는 $`f(0)=p`이고 모든 $`i`에 대해 $`f(i)\to f(i+1)`인 자연수에서 구성으로 가는 함수 $`f`가 증인이 된다. 공귀납적 표현은 구성 $`r`에 대해 $`X(r)\iff\exists q,\ r\to q\land X(q)`를 만족하는 포함 관계 아래의 가장 큰 술어 $`X`를 사용한다.

# 출처와 증명 참조
%%%
tag := "imp-sources"
number := false
%%%

이 참고 자료는 형식화를 문서화한 것으로, 세미나 준비에 필수는 아니다. [Lean 소스 목록](lean/index.html)

*출처.* 공유 정의는 Xavier Leroy의 _Compiler Verification_ 강좌의 Lean 포트 리비전 `a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01`을 따른다. [A.3](imp-card/index.html#imp-a3)의 평가 판단은 같은 구문 위에서 이 책이 정식화한 것이다. [IMP 정의](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean) · [경로](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Sequences.lean)

* 상태 $`\sigma`는 Lean에서 [`store`](lean/Language.html#store) 타입을 갖는다. $`\mathrm{eval}(e,\sigma)`, $`B(b,\sigma)`, $`\sigma[x\mapsto n]`은 각각 [`aeval s e`](lean/Language.html#aeval), [`beval s b`](lean/Language.html#beval), [`update x n s`](lean/Language.html#update)에 대응한다.
* $`\sigma\vdash c\Downarrow\sigma'`은 [`cexec s c t`](lean/Language.html#cexec)에 대응한다. 조건문 규칙은 [`cexec_ifthenelse`](lean/Language.html#cexec_ifthenelse)다.
* 한 걸음은 [`red`](lean/Language.html#red)다. 유한 폐포는 [`star`](lean/Language.html#star)다. 무한 경로의 두 표현은 [`infseq_with_function`](lean/Language.html#infseq_with_function)과 [`infseq`](lean/Language.html#infseq)다.
* 정의 1.5는 [`PLBook.IMP.Evaluates`](lean/Arithmetic.html#Evaluates)다. [`PLBook.IMP.Arithmetic`](lean/Arithmetic.html)에서 자유 변수 집합 소속(정의 1.9)은 [`occurs`](lean/Arithmetic.html#occurs)다. 보조정리 1.10은 [`coincidence`](lean/Arithmetic.html#coincidence), 따름정리 1.11은 [`updateIrrelevant`](lean/Arithmetic.html#updateIrrelevant), 정리 1.7은 [`correspondence`](lean/Arithmetic.html#correspondence), 따름정리 1.8은 [`uniqueValue`](lean/Arithmetic.html#uniqueValue)이며, 모두 이름공간 [`PLBook.IMP`](lean/index.html)에 있다. 식 치환과 그 평가 보조정리는 [정의 10.1과 보조정리 10.3](chapter-10/index.html#ch10-s2)이다.
* 보조정리 2.6은 공유 실행 관계 위의 [`PLBook.IMP.sequenceExecution`](lean/Determinacy.html#sequenceExecution)이다.
* 증명 모듈 [`PLBook.IMP.Determinacy`](lean/Determinacy.html)는 공유 실행 관계 위에서 보조정리 3.3을 [`skipInversion`](lean/Determinacy.html#skipInversion), [`sequenceExecution`](lean/Determinacy.html#sequenceExecution), [`ifInversion`](lean/Determinacy.html#ifInversion), [`whileInversion`](lean/Determinacy.html#whileInversion)으로, 보조정리 3.4를 [`PLBook.IMP.assignmentResult`](lean/Determinacy.html#assignmentResult)로, 정리 3.7을 [`PLBook.IMP.deterministic`](lean/Determinacy.html#deterministic)으로, 따름정리 3.9를 [`PLBook.IMP.execPartialFunction`](lean/Determinacy.html#execPartialFunction)으로, 예 3.10을 [`PLBook.IMP.omegaNoRun`](lean/Determinacy.html#omegaNoRun)으로, 연습문제 3.4를 [`PLBook.IMP.whileExitGuard`](lean/Determinacy.html#whileExitGuard)로 검사한다. 보조정리 2.4의 두 파생 조건문 규칙은 [`PLBook.IMP.ifTrue`](lean/Determinacy.html#ifTrue)와 [`PLBook.IMP.ifFalse`](lean/Determinacy.html#ifFalse)다.
* [`PLBook.IMP.Paths`](lean/Paths.html)에서 보조정리 4.7은 [`PathOfLength`](lean/Paths.html#PathOfLength) 위의 [`finiteIffLength`](lean/Paths.html#finiteIffLength), 보조정리 4.12는 [`progress`](lean/Paths.html#progress)(Leroy의 [`red_progress`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L317)에 대응), 보조정리 4.13은 [`stepDeterminacy`](lean/Paths.html#stepDeterminacy), 예 4.16은 [`infseq_with_function`](lean/Language.html#infseq_with_function) 위의 [`skipLoopInfinite`](lean/Paths.html#skipLoopInfinite), 따름정리 4.17은 [`omegaNoTerminate`](lean/Paths.html#omegaNoTerminate)다. [IMP 명령의 진행](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L315-L335)
* [`PLBook.IMP.Paths`](lean/Paths.html)의 5장 관련 내용으로, 정의 5.2와 보조정리 5.3은 [`ectx`](lean/Paths.html#ectx), [`ectx.plug`](lean/Paths.html#ectx.plug), [`stepInContext`](lean/Paths.html#stepInContext)다. 보조정리 5.6은 [`liftLength`](lean/Paths.html#liftLength)(정확한 길이를 보존하며 Leroy의 [`red_seq_steps`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L342)와 비교하라), 보조정리 5.7은 [`sequencePath`](lean/Paths.html#sequencePath), 정리 5.8은 [`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence)(Leroy의 [`cexec_to_reds`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L363) 및 [`reds_to_cexec`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L399)과 비교하라), 보조정리 5.10은 [`executionBeforeStep`](lean/Paths.html#executionBeforeStep)([`red_append_cexec`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L390)과 비교하라), 보조정리 5.11은 [`executionBeforePath`](lean/Paths.html#executionBeforePath), 따름정리 5.13은 [`terminalUnique`](lean/Paths.html#terminalUnique)다. [IMP의 순차 합성 문맥](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L340-L356) · [정방향 함의](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L361-L385) · [역걸음과 역방향 함의](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L388-L405)
* [`PLBook.IMP.Equivalence`](lean/Equivalence.html)에서 정의 6.2는 [`Equivalent`](lean/Equivalence.html#Equivalent), 정리 6.7은 [`loopUnfolding`](lean/Equivalence.html#loopUnfolding), 보조정리 6.9는 [`equivalentBeforeSuffix`](lean/Equivalence.html#equivalentBeforeSuffix), 정의 6.10은 [`ccontext`](lean/Equivalence.html#ccontext)와 [`ccontext.plug`](lean/Equivalence.html#ccontext.plug), 보조정리 6.13은 [`equivalentAfterPrefix`](lean/Equivalence.html#equivalentAfterPrefix), 보조정리 6.14는 [`equivalentInThen`](lean/Equivalence.html#equivalentInThen)과 [`equivalentInElse`](lean/Equivalence.html#equivalentInElse), 정리 6.15는 [`whileBodySubset`](lean/Equivalence.html#whileBodySubset)과 [`equivalentWhileBody`](lean/Equivalence.html#equivalentWhileBody), 정리 6.16은 [`equivalentCongruence`](lean/Equivalence.html#equivalentCongruence)다.
* [`PLBook.IMP.Denotation`](lean/Denotation.html)에서 결과는 선택적 IMP 상태다. 엄격 확장, 평탄 순서, 점별 순서, 유한 근사는 세미나의 `Lecture/S02Order.lean` 정의를 임의의 IMP 가드와 본체 의미에 맞게 옮긴 것이다. 정리 7.8은 [`sequencingAssoc`](lean/Denotation.html#sequencingAssoc), 따름정리 7.9는 [`commandSequencingAssoc`](lean/Denotation.html#commandSequencingAssoc), 보조정리 7.11은 [`flatLe_refl`](lean/Denotation.html#flatLe_refl), [`flatLe_antisymm`](lean/Denotation.html#flatLe_antisymm), [`flatLe_trans`](lean/Denotation.html#flatLe_trans), [`meaningLe_refl`](lean/Denotation.html#meaningLe_refl), [`meaningLe_antisymm`](lean/Denotation.html#meaningLe_antisymm), [`meaningLe_trans`](lean/Denotation.html#meaningLe_trans), 보조정리 7.12는 [`meaningLe_iff_graph`](lean/Denotation.html#meaningLe_iff_graph), 보조정리 7.13은 [`intermediateStore`](lean/Denotation.html#intermediateStore), 보조정리 7.14는 [`sequencingMono`](lean/Denotation.html#sequencingMono), 보조정리 7.17은 [`outcomeChainCases`](lean/Denotation.html#outcomeChainCases), 정리 7.19는 [`chainSup_isLub`](lean/Denotation.html#chainSup_isLub), 예 7.20은 [`trueSkip_every_fixed`](lean/Denotation.html#trueSkip_every_fixed)다.
* 같은 모듈에서 보조정리 8.2는 [`unfoldLoop_case1`](lean/Denotation.html#unfoldLoop_case1), [`unfoldLoop_case2`](lean/Denotation.html#unfoldLoop_case2), [`unfoldLoop_case3`](lean/Denotation.html#unfoldLoop_case3)이다. 정의 8.5와 보조정리 8.6은 [`CompletedRun`](lean/Denotation.html#CompletedRun), [`stageCount_run`](lean/Denotation.html#stageCount_run), [`stageCount_inv`](lean/Denotation.html#stageCount_inv)다. 보조정리 8.7과 8.8은 [`unfoldMono`](lean/Denotation.html#unfoldMono)와 [`approxIncreasing`](lean/Denotation.html#approxIncreasing)이다. 정리 8.13은 [`loopLeastFixed`](lean/Denotation.html#loopLeastFixed)와 [`whileDenotationLeastFixed`](lean/Denotation.html#whileDenotationLeastFixed)이며, 정리 8.15는 [`unfoldContinuous`](lean/Denotation.html#unfoldContinuous)다. 여기서 반복문의 표시는 유한 근사들의 점별 상한이다.
* 보조정리 9.4는 [`PLBook.IMP.Denotation`](lean/Denotation.html)의 [`intermediateStore`](lean/Denotation.html#intermediateStore)다. [`PLBook.IMP.Correspondence`](lean/Correspondence.html)에서 정리 9.6은 [`executionIffDenotation`](lean/Correspondence.html#executionIffDenotation), 따름정리 9.7은 [`graphAndDivergence`](lean/Correspondence.html#graphAndDivergence), 따름정리 9.8은 [`equivalentIffDenoteEq`](lean/Correspondence.html#equivalentIffDenoteEq), 따름정리 9.10은 [`threeSemanticsAgreement`](lean/Correspondence.html#threeSemanticsAgreement)다.
* [`PLBook.IMP.Hoare`](lean/Hoare.html)에서 보조정리 10.3과 10.9는 [`evalSubst`](lean/Hoare.html#evalSubst)와 [`writtenSubst`](lean/Hoare.html#writtenSubst)다. 정리 10.10의 두 조항은 [`assignmentValid`](lean/Hoare.html#assignmentValid)와 [`writtenAssignmentValid`](lean/Hoare.html#writtenAssignmentValid)다. 보조정리 10.11은 [`assignmentPrecondition`](lean/Hoare.html#assignmentPrecondition)이고, 보조정리 10.12는 [`validSequence`](lean/Hoare.html#validSequence)와 [`validConsequence`](lean/Hoare.html#validConsequence)다. 정의 10.14는 [`wlp`](lean/Hoare.html#wlp), 정리 10.15는 [`validIffWlp`](lean/Hoare.html#validIffWlp), 따름정리 10.16은 [`wlpValid`](lean/Hoare.html#wlpValid), 보조정리 10.17은 [`wlpMono`](lean/Hoare.html#wlpMono), 정리 10.18은 [`wlpSkip`](lean/Hoare.html#wlpSkip), [`wlpAssign`](lean/Hoare.html#wlpAssign), [`wlpSeq`](lean/Hoare.html#wlpSeq), [`wlpIf`](lean/Hoare.html#wlpIf)다.
* 같은 모듈에서 정리 11.6은 [`Hoare`](lean/Hoare.html#Hoare)의 여섯 규칙에 대한 [`hoareSound`](lean/Hoare.html#hoareSound)다. 보조정리 11.7은 [`wlpWhile`](lean/Hoare.html#wlpWhile), 따름정리 11.8은 [`invariantPostFixed`](lean/Hoare.html#invariantPostFixed), 정의 11.9–11.10은 [`acom`](lean/Hoare.html#acom), [`acom.erase`](lean/Hoare.html#acom.erase), [`pre`](lean/Hoare.html#pre), [`vc`](lean/Hoare.html#vc), 정리 11.11은 [`vcSound`](lean/Hoare.html#vcSound)와 [`vcSoundValid`](lean/Hoare.html#vcSoundValid)다. 12장에 대해서는 정리 12.7이 [`TotalHoare`](lean/Hoare.html#TotalHoare)에 대한 [`totalHoareSound`](lean/Hoare.html#totalHoareSound), 정의 12.9가 [`wlp`](lean/Hoare.html#wlp)와 나란히 놓인 [`wp`](lean/Hoare.html#wp), 보조정리 12.10이 [`validIffWlp`](lean/Hoare.html#validIffWlp)와 [`totalValidIffWp`](lean/Hoare.html#totalValidIffWp), 보조정리 12.11이 [`wpIffWlpAndTerm`](lean/Hoare.html#wpIffWlpAndTerm)과 [`totalValid_valid`](lean/Hoare.html#totalValid_valid)다.
* 정리 32.4는 [`PLBook.IMP.Fold`](lean/Fold.html)의 [`PLBook.IMP.uniqueFold`](lean/Fold.html#uniqueFold)이고, 보조정리 32.8은 [`PLBook.IMP.foldFusion`](lean/Fold.html#foldFusion)이다. 이 모듈은 [`aexp`](lean/Language.html#aexp)의 네 생성자 모두에 대해 존재성, 유일성, 융합을 포함한다. 연산들은 임의의 타입에서 값을 취한다.
* 부록 A.4–A.5는 강좌의 상수 전파 장을 따른다. 추상 상태는 [`Store`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L220)다. 관계 $`\sigma\in\gamma(A)`는 [`matches' s A`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L221)다. 순서, 이음, $`\{\}`은 각각 [`Le`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L228), [`Join`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L233), [`Top`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L231)이다. $`\mathrm{eval}^{\sharp}`과 $`B^{\sharp}`은 [`Aeval`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L293)과 [`Beval`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L300)이고, 갱신 $`A[x\mapsto a]`는 [`Update`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L355)이며, $`f^{\sharp}_{c}(A)`는 [`Cexec A c`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L431)로서 반복문 조항은 최대 [`num_iter = 20`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L403)회 반복한다. 보조정리 A.4.3은 [`matches_Le`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L245), [`Le_Join_l`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L266), [`Le_Join_r`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L268), [`Le_Top`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L249)이다. 보조정리 A.4.5는 [`Aeval_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L312)와 [`Beval_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L327)다. 보조정리 A.4.7은 [`fixpoint_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L411)이고, 정리 A.4.8은 [`Cexec_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L447)다. [상수 전파](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean)
* 정의 A.5.1의 단순화 생성자는 [`mk_PLUS`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L43), [`mk_MINUS`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L58), [`mk_EQUAL`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L117), [`mk_LESSEQUAL`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L123), [`mk_NOT`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L129), [`mk_AND`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L136)와 보조 함수 [`mk_PLUS_CONST`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L30)다. 정의 A.5.2–A.5.3은 [`cp_aexp`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L532), [`cp_bexp`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L541), [`mk_IFTHENELSE`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L168), [`mk_WHILE`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L174), [`cp_com`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L582)이다. 보조정리 A.5.1은 [`mk_PLUS_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L95), [`mk_MINUS_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L103), [`mk_EQUAL_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L144), [`mk_LESSEQUAL_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L149), [`mk_NOT_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L154), [`mk_AND_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L159)다. 보조정리 A.5.2는 [`cp_aexp_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L555)와 [`cp_bexp_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L563)다. 보조정리 A.5.3은 [`cexec_mk_IFTHENELSE`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L179), [`cexec_mk_WHILE_done`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L185), [`cexec_mk_WHILE_loop`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L191)이다. 정리 A.5.4는 [`cp_com_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L602)이다.
* 부록 A.6–A.7은 활성 변수와 죽은 코드 장을 따른다. 이름의 집합은 해시 집합인 [`IdentSet`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L13)이다. 이 전개는 하나의 공리 [`union_characterisation`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L25)을 가정한다. 어떤 이름이 합집합에 속할 필요충분조건은 두 집합 중 하나에 속하는 것이다. $`\mathrm{FV}(b)`와 $`\mathrm{RV}(c)`는 [`fv_bexp b`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L48)와 [`fv_com c`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L57)다. $`\mathrm{iter}(F,D,n,X)`는 [`deadcode_fixpoint_rec F D n X`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L70)이고, $`\mathrm{iter}(F,D,20,\varnothing)`은 [`deadcode_fixpoint F D`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L77)다. $`\mathrm{live}(c,L)`은 [`live c L`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L100)이다. 보조정리 A.6.4는 [`fixpoint_charact'`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L80)과 [`fixpoint_upper_bound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L88)다. 보조정리 A.6.5는 [`live_upper_bound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L117)이고, 정리 A.6.6은 [`live_while_charact`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L123)이다. [활성 변수와 죽은 코드](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean)
* $`\mathrm{elim}(c,L)`은 [`dce c L`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L133)이고, $`\sigma|_X=\sigma''|_X`는 [`agree X s u`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L147)다. 보조정리 A.7.1은 [`beval_agree`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L171)이고, 정리 A.7.2는 [`dce_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L208)이다.
