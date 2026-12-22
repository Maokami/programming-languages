-- English SHA-256: 3791cecf02864dc7379bde356784c3e8b7bc04b9b9b0c716fbba9f81d7bcfcc6
-- Terminology SHA-256: 000cd564d616d9ec5672fad4095f3eabcec338fb1ed3f186bc0ed87cf6071e32
import PLBook.Disclosure
import PLBook.Lambda.CEK

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "환경, 클로저, 평가 문맥 (CEK)" =>
%%%
tag := "ch16"
file := "chapter-16"
%%%

:::chapterGuide
*이 장에서.* 2부 · 함수의 운영적 의미론. 치환 기반 계산([14–15장](chapter-14/index.html))에서 환경 기반 추상 기계로 넘어가는 다리이며, 타입 없이 진행하는 2부의 마지막 장이다.

*14–15장의 한계.* E-AppAbs 규칙은 $`[x\mapsto v_2]t_{12}`를 한 걸음으로 수행하며 항 전체를 복사하고 이름을 바꾼다. 또한 합동 규칙은 걸음마다 다음 레덱스의 위치를 뿌리부터 다시 유도한다. 실제 구현은 이렇게 동작하지 않는다.

*이어지는 내용.* [17–20장](chapter-17/index.html)에서는 치환 의미론에 타입을 더한다. 정리 16.17에 따르면 CEK 기계는 치환 의미론과 같은 답을 계산하므로, 그 장들에서 증명하는 안전성 결과가 기계에도 그대로 옮겨진다. 뒤이어 [27장](chapter-27/index.html)(예외와 CPS)에서는 연속을 일급 데이터로 다시 사용한다.
:::

*Lean 4* · [CEK.lean](lean/CEK.html) (5개 정리: 결정성, 정형성 보존, 관리 걸음 측도, 진행, 예 16.13 추적; 펼쳐 읽기와 모의 증명은 종이 증명)

:::keyTerms
*
  * 용어
  * 기호
  * 뜻
  * 위치
*
  * [환경](glossary/index.html#term-environment)
  * $`\rho[x\mapsto w]`
  * 변수마다 값을 기록하는 유한 사상이다.
  * [§16.3](chapter-16/index.html#ch16-s3)
*
  * [클로저](glossary/index.html#term-closure)
  * $`\langle\lambda x.t,\rho\rangle`
  * 함수 코드와 정의 시점의 환경을 묶은 값이다.
  * [§16.3](chapter-16/index.html#ch16-s3)
*
  * [평가 문맥](glossary/index.html#term-evaluation-context)
  * $`E[\square]`
  * 지금 평가하는 항의 자리를 비워 둔 나머지 식이다.
  * [§16.4](chapter-16/index.html#ch16-s4)
*
  * [연속](glossary/index.html#term-continuation)
  * $`\kappa`
  * 안쪽부터 처리할 일을 쌓아 둔 스택이다.
  * [§16.5](chapter-16/index.html#ch16-s5)
*
  * [프레임](glossary/index.html#term-frame)
  * $`\mathsf{arg},\mathsf{fn}`
  * 스택 한 칸에 담긴 할 일이다.
  * [§16.5](chapter-16/index.html#ch16-s5)
*
  * [펼쳐 읽기](glossary/index.html#term-unloading)
  * $`\lVert S\rVert`
  * 미룬 치환을 수행하고 구멍을 채워 항을 복원한다.
  * [§16.6](chapter-16/index.html#ch16-s6)
:::

# 동기: 치환이 감추는 것
%%%
tag := "ch16-s1"
%%%

[15장](chapter-15/index.html#ch15-s2)에서는 E-App1, E-App2, E-AppAbs 세 규칙([람다 카드 C.1](lambda-card/index.html#lambda-c1))으로 항을 값 호출(CBV) 방식으로 평가했다. 규칙 하나하나는 단순하지만, 알고리즘으로 읽으면 드러나지 않는 비용이 두 가지 있다.

1. *치환은 성급한 복사다.* $`(\lambda x.\,x\,x)\,v`에서 값 $`v`는 두 곳에 복사된다. $`v`가 큰 람다 추상이라면 복사본마다 묶인 변수의 이름을 바꿔야 할 수도 있다([14장](chapter-14/index.html#ch14-s2)).
2. *레덱스 찾기는 반복되는 탐색이다.* $`t_1\,t_2` 깊숙한 곳에서 일어나는 한 걸음은 합동 규칙을 탑처럼 쌓아 유도된다. 다음 걸음에서는 이 탑을 뿌리부터 다시 쌓는다.

컴파일러와 인터프리터는 두 비용을 모두 피한다.

* (1)에 대해서는 치환을 _미룬다_. 각 변수가 어떤 값을 나타내는지 기록한 표, 곧 *환경*을 유지하다가, 변수에 실제로 도달했을 때에만 그 값을 찾아본다.
* (2)에 대해서는 남은 일을 쌓아 둔 스택, 곧 *연속*을 명시적으로 유지하여 다음 레덱스를 언제나 바로 꺼낼 수 있게 한다.

이렇게 하면 함수 값은 _호출_될 때의 표가 아니라 _만들어질_ 때의 표를 함께 들고 다녀야 한다. 이런 값을 *클로저*라 한다.

이 생각의 절반은 이미 [5장](chapter-05/index.html#ch05-s2)에서 만났다. 거기서는 $`c`의 경로를 $`c;k`의 경로로 올리기 위해 뒷부분 $`k`를 고정한 채 $`\square;k`의 구멍 안에서 실행했다. 이 장은 그 순차 합성 문맥을 두 단계로 일반화한다. 먼저 람다 항에 대한 평가 문맥 $`E[\,]`로, 다음으로 기계가 직접 다룰 수 있는 일차 자료 구조 $`\kappa`로 넓힌다.

# 직관과 첫 예
%%%
tag := "ch16-s2"
%%%

$`\mathsf{K}=\lambda x.\lambda y.x`로 두고 다음 닫힌 항을 생각하자.

$$`t_0 \;=\; (\mathsf{K}\;\mathsf{id})\;\mathsf{d}, \qquad \mathsf{id}=\lambda z.z,\quad \mathsf{d}=\lambda u.u\,u.`

*치환 의미론.* E-App1과 E-AppAbs로 $`\mathsf{K}\,\mathsf{id}\to\lambda y.\mathsf{id}`를 얻으므로 $`t_0\to(\lambda y.\mathsf{id})\,\mathsf{d}\to\mathsf{id}`이다.

*환경 의미론.* $`\mathsf{K}\,\mathsf{id}`를 평가해도 항 $`\lambda y.\mathsf{id}`는 만들어지지 않는다. 대신 다음 쌍이 만들어진다.

$$`\langle \lambda y.x,\ \{x\mapsto \langle\lambda z.z,\varnothing\rangle\}\rangle,`

이 쌍은 코드 $`\lambda y.x`와, $`x`가 무엇을 뜻하는지 알려 주는 환경으로 이루어진다. 이 클로저를 $`\mathsf{d}`에 적용하면 환경에 $`y`가 추가된다. 그다음 본체 $`x`를 찾아보면 $`\mathsf{id}`의 클로저가 나온다.

*예 16.1 (클로저가 환경을 붙잡아야 하는 이유).* 다음 항을 보자.

$$`t_1=(\lambda x.\,(\lambda f.\,(\lambda x.\,f\,\mathsf{0'})\,\mathsf{1'})\,(\lambda y.x))\,\mathsf{2'},`

여기서 $`\mathsf{0'},\mathsf{1'},\mathsf{2'}`는 서로 다른 세 닫힌 값으로, 꼬리표 구실을 한다(예를 들어 $`\mathsf{n'}=\lambda a_1.\cdots\lambda a_{n+1}.a_1`은 각각 묶는 매개변수의 개수가 달라 알파 동치를 기준으로 서로 다르다). 치환 의미론에서는 $`f`가 호출되기 전에 이미 $`\lambda y.x`가 $`\lambda y.\mathsf{2'}`로 바뀌므로 결과는 $`\mathsf{2'}`이다.

반면 _코드_ $`\lambda y.x`_만_ 저장해 두었다가 호출 시점에 _호출자_의 표에서 $`x`를 찾는 단순한 인터프리터는 안쪽 바인딩 $`x=\mathsf{1'}`를 찾아 $`\mathsf{1'}`을 돌려준다. 이것이 *동적 유효 범위*(정의 16.19)이다. 두 방식의 답이 다르므로 동적 유효 범위는 치환 의미론을 올바르게 구현하지 못한다. 클로저를 쓰면 두 답이 다시 일치한다.

# 구문, 환경, 클로저
%%%
tag := "ch16-s3"
%%%

[람다 카드 C.1](lambda-card/index.html#lambda-c1)의 타입 없는 항을 다루되, _닫힌_ 프로그램으로 한정한다.

*정의 16.2 (항과 값, 복습).*

$$`t ::= x \mid \lambda x.t \mid t\,t \qquad v ::= \lambda x.t`

항은 알파 동치를 기준으로 같은 것으로 본다. $`\mathrm{FV}`와 $`[x\mapsto s]t`는 [14장](chapter-14/index.html#ch14-s1)의 정의를 따른다.

*정의 16.3 (환경과 클로저).* 기계 값(클로저) $`w`와 환경 $`\rho`를 귀납적으로 _동시에_ 정의한다.

$$`w ::= \langle \lambda x.t,\ \rho\rangle \qquad \rho ::= \varnothing \mid \rho[x\mapsto w].`

환경은 변수에서 클로저로 가는 유한 사상이다. $`\rho[x\mapsto w]`의 새 바인딩은 $`x`의 이전 바인딩을 모두 _가린다_. 환경이 묶는 변수의 집합을 $`\mathrm{dom}(\rho)`로, $`x`의 마지막 바인딩을 $`\rho(x)`로 쓴다.

정의가 귀납적이므로 모든 클로저는 _유한한_ 트리이다. 정의 16.14의 구조적 재귀가 정초되는 것도 이 때문이다.

예 16.1에서 $`\lambda y.x`의 코드만 보면 $`x`가 가리키는 값을 알 수 없다. 함수가 만들어질 때 환경을 함께 저장하면 호출할 때도 그 환경에서 $`x`를 찾을 수 있다. 그사이에 호출자가 같은 이름에 새 값을 묶어도 결과는 그대로다.

*정의 16.4 (정형성).* 클로저와 환경의 정형성을 정의 16.3에 대한 귀납으로 동시에 정의한다.

* 클로저 $`\langle\lambda x.t,\rho\rangle`는 $`\mathrm{FV}(\lambda x.t)\subseteq\mathrm{dom}(\rho)`이고 $`\rho`가 정형이면 _정형_이다.
* 환경은 그 치역에 있는 모든 클로저가 정형이면 _정형_이다.
* 쌍 $`(t,\rho)`는 $`\mathrm{FV}(t)\subseteq\mathrm{dom}(\rho)`이고 $`\rho`가 정형이면 정형이다.

*참고 (환경은 타입 문맥이 아니다).* [18장](chapter-18/index.html#ch18-s1)의 타입 문맥 $`\Gamma`는 알파 이름 바꾸기를 통해 같은 이름이 두 번 나타나는 것을 막는다. 반면 환경은 기계가 이름을 바꾸는 일이 없으므로 같은 이름의 중복을 허용하고 가리기로 처리한다. 그래서 $`\rho`를 확장하는 규칙에는 새 변수 조건이 필요 없다. 이것이 환경을 쓸 때 얻는 실용적 이점 가운데 하나이다.

# 평가 문맥: 순차 합성 문맥의 일반화
%%%
tag := "ch16-s4"
%%%

*정의 16.5 (CBV 평가 문맥).*

$$`E ::= \square \mid E\,t \mid v\,E`

$`E[t]`는 $`E`의 유일한 구멍을 $`t`로 채운 항이다. 구멍 채우기는 글자 그대로의 대체이다. 이름을 바꾸지 않으므로 변수를 포획할 수 있다. 그래서 구멍 주변에서 묶이는 자유 변수가 없는 항으로만 구멍을 채운다. 이 장에서는 $`E`가 구멍을 $`\lambda` 아래에 두는 일이 없으므로 이 조건은 언제나 성립한다.

*정의 16.6 (문맥 기반 축약).* 어떤 $`E`, $`x`, $`t_{12}`, $`v_2`에 대해 $`t=E[(\lambda x.t_{12})\,v_2]`이고 $`t'=E[[x\mapsto v_2]t_{12}]`일 때, 그리고 그때에만 $`t\to_{\mathrm{ctx}}t'`이다.

*보조정리 16.7 (문맥은 합동 규칙을 표현한다).* 모든 $`t,t'`에 대해 $`t\to t'`(C.1의 규칙)일 필요충분조건은 $`t\to_{\mathrm{ctx}}t'`이다.

*증명 전략.* ($`\Rightarrow`)는 $`t\to t'`의 유도에 대한 귀납법으로 보인다. 합동 규칙 하나가 문맥에 프레임 하나를 덧붙인다. ($`\Leftarrow`)는 $`E`의 구조에 대한 귀납법으로 보인다. 프레임 하나를 합동 규칙 하나로 걷어 낸다.

*증명.*

1. ($`\Rightarrow`) _E-AppAbs인 경우._ $`E=\square`로 둔다.
2. _E-App1인 경우_, 전제는 $`t_1\to t_1'`이다. 귀납가정에서 $`t_1=E_1[r]`, $`t_1'=E_1[r']`를 얻는다. $`E=E_1\,t_2`로 둔다.
3. _E-App2인 경우_, 전제는 $`t_2\to t_2'`이다. 대칭적으로 $`E=v_1\,E_2`로 둔다.
4. ($`\Leftarrow`) _$`E=\square`인 경우._ 이 걸음은 E-AppAbs이다.
5. _$`E=E_1\,t`인 경우._ 귀납가정에서 $`E_1[r]\to E_1[r']`를 얻고, E-App1로 이 걸음을 올린다.
6. _$`E=v\,E_1`인 경우._ 같은 방식으로 E-App2로 걸음을 올린다. $`\square`

*보조정리 16.8 (유일 분해).* 모든 닫힌 항 $`t`는 값이거나, 단 하나의 문맥 $`E`와 단 하나의 레덱스에 대해 $`E[(\lambda x.t_{12})\,v_2]`와 같다.

*증명 개요.* $`t`에 대한 구조적 귀납법을 쓴다. 닫힌 항은 변수가 아니고, 람다 추상은 값이다. $`t_1\,t_2`는 세 경우로 나뉜다.

* $`t_1`이 값이 아니면 $`t_1`을 분해하고 $`E\,t_2`를 쓴다.
* $`t_1`은 값이고 $`t_2`는 값이 아니면 $`v\,E`를 쓴다.
* 둘 다 값이면 항 자체가 레덱스이고 $`E=\square`이다. 값 $`t_1`은 닫혀 있으므로 람다 추상이다.

세 경우는 서로 배타적이고, $`E`가 $`\lambda` 안으로 들어가지 않으므로 값은 분해되지 않는다. 따라서 분해는 유일하다. 이는 [15장](chapter-15/index.html#ch15-s3)의 결정성 결과를 다른 말로 쓴 것이다.

*표 16.A (5장과의 비교).*

:::table +header
*
  * 항목
  * 5장 (IMP)
  * 이 장 (λ, CBV)
*
  * 문맥
  * $`\square;k` (프레임 모양 하나)
  * $`E::=\square\mid E\,t\mid v\,E`
*
  * 구멍을 채우는 것
  * 잔여 명령
  * 평가 중인 항
*
  * 올리기 보조정리
  * [보조정리 5.6](chapter-05/index.html#ch05-s2) (경로 올리기)
  * 보조정리 16.7 / 연습문제 16.4
*
  * 안에서 밖으로 쓴 스택
  * 뒷부분 $`k`
  * 연속 $`\kappa` (정의 16.9)
:::

# CEK 기계
%%%
tag := "ch16-s5"
%%%

$`E`를 구멍에서 바깥쪽으로 읽으면 프레임의 스택이 된다. 이 스택이 *K*ontinuation, 곧 연속이다. Felleisen과 Friedman을 따라 CEK 기계는 *C*ontrol(현재 항), *E*nvironment(환경), 연속 세 가지를 유지한다.

*정의 16.9 (연속).*

$$`\kappa ::= \mathsf{halt} \mid \mathsf{arg}(t,\rho,\kappa) \mid \mathsf{fn}(w,\kappa)`

* $`\mathsf{arg}(t,\rho,\kappa)`의 뜻: “지금 연산자를 평가하는 중이며, 다음에는 피연산자 $`t`를 $`\rho`에서 평가한다.”
* $`\mathsf{fn}(w,\kappa)`의 뜻: “연산자는 $`w`로 평가되었고, 지금 그 피연산자를 평가하는 중이다.”

*정의 16.10 (상태).* 상태는 _평가_ 상태 $`\langle t,\rho,\kappa\rangle`이거나 _반환_ 상태 $`\langle\!\langle w,\kappa\rangle\!\rangle`이다. 닫힌 항 $`t`의 초기 상태는 $`\langle t,\varnothing,\mathsf{halt}\rangle`이다. 상태 $`\langle\!\langle w,\mathsf{halt}\rangle\!\rangle`을 _최종_ 상태라 한다.

*정의 16.11 (CEK 전이 $`\Rightarrow`).*

$$`\begin{array}{lll}
\langle x,\rho,\kappa\rangle & \Rightarrow \langle\!\langle \rho(x),\kappa\rangle\!\rangle & \textsf{M-Var}\quad (x\in\mathrm{dom}(\rho))\\
\langle \lambda x.t,\rho,\kappa\rangle & \Rightarrow \langle\!\langle \langle\lambda x.t,\rho\rangle,\kappa\rangle\!\rangle & \textsf{M-Abs}\\
\langle t_1\,t_2,\rho,\kappa\rangle & \Rightarrow \langle t_1,\rho,\mathsf{arg}(t_2,\rho,\kappa)\rangle & \textsf{M-App}\\
\langle\!\langle w,\mathsf{arg}(t_2,\rho,\kappa)\rangle\!\rangle & \Rightarrow \langle t_2,\rho,\mathsf{fn}(w,\kappa)\rangle & \textsf{M-Arg}\\
\langle\!\langle w_2,\mathsf{fn}(\langle\lambda x.t_{12},\rho'\rangle,\kappa)\rangle\!\rangle & \Rightarrow \langle t_{12},\rho'[x\mapsto w_2],\kappa\rangle & \textsf{M-Call}
\end{array}`

:::figureDiagram "ch16-cek-machine"
반환 상태에서 맨 위 프레임을 따라가 보자. 아래의 `let`과 정수 덧셈은 유효 범위를 설명하기 위한 의사 코드다. 순수 람다 항으로 같은 차이를 보인 예가 16.1이다.
:::

:::annotatedFormula
*`M-Call`에서 함수 본체로 들어가기*

$$`\langle\!\langle w_2,\mathsf{fn}(\langle\lambda x.t_{12},\rho'\rangle,\kappa)\rangle\!\rangle \Rightarrow \langle t_{12},\rho'[x\mapsto w_2],\kappa\rangle`

* $`w_2`는 방금 계산한 인자 값이다. 이 기계에서는 인자 값도 클로저다.
* 프레임에서 꺼낸 함수 클로저 $`\langle\lambda x.t_{12},\rho'\rangle`는 정의 시점의 환경을 품고 있다.
* $`\rho'[x\mapsto w_2]`에서 매개변수의 새 바인딩이 같은 이름의 이전 바인딩을 가린다.
* $`\kappa`는 맨 위 프레임을 꺼내고 남은 연속이다. 본체의 결과를 여기로 돌려준다.
:::

이 규칙들에 대해 세 가지를 짚어 둔다.

* *정적 유효 범위.* M-Call은 호출자의 환경이 아니라 클로저 _자신의_ 환경 $`\rho'`를 쓴다.
* *새 변수 조건이 없다.* 기계는 치환도 이름 바꾸기도 하지 않는다. 따라서 새 변수를 요구하는 측면 조건도 없다. ([22장](chapter-22/index.html)의 제약 생성 규칙과 대조된다. 거기서 “새”는 _생성 과정 전체 어디에서도 쓰인 적 없음_을 뜻한다. 서로 다른 전제가 만드는 변수 집합은 쌍마다 서로소여야 한다. 이 규약은 제약 규칙 앞에 둘 내용이며 이 장에서는 필요하지 않다.)
* *구성상 결정적이다.* 각 상태에 적용되는 규칙은 많아야 하나이다. 왼쪽 변들이 겹치지 않기 때문이다.

*보조정리 16.12 (CEK 결정성).* 모든 상태 $`S,S_1,S_2`에 대해 $`S\Rightarrow S_1`이고 $`S\Rightarrow S_2`이면 $`S_1=S_2`이다. 따라서 $`S\Rightarrow^*\langle\!\langle w_1,\mathsf{halt}\rangle\!\rangle`이고 $`S\Rightarrow^*\langle\!\langle w_2,\mathsf{halt}\rangle\!\rangle`이면 $`w_1=w_2`이다.

*증명.* $`S\Rightarrow S_1`과 $`S\Rightarrow S_2`의 두 유도에 대한 경우 분석이다. $`S`의 각 구문 모양에 맞는 규칙은 많아야 하나이고, `M-Var`에서 조회 $`\rho(x)`는 함수이다. 여러 걸음의 유일성은 최종 상태 $`\langle\!\langle w,\mathsf{halt}\rangle\!\rangle`에서 나가는 전이가 없다는 사실을 써서 첫째 실행에 대한 귀납법으로 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · `step_det` 및 `star_det_final`

```signature
theorem PLBook.CEK.step_det
    {s s₁ s₂ : PLBook.CEK.State}
    (h₁ : PLBook.CEK.Step s s₁)
    (h₂ : PLBook.CEK.Step s s₂) : s₁ = s₂
```

```signature
theorem PLBook.CEK.star_det_final :
    ∀ {s : PLBook.CEK.State} {w₁ w₂ : PLBook.CEK.Clo},
      PLBook.CEK.Star s (PLBook.CEK.State.ret w₁ PLBook.CEK.Kont.halt) →
      PLBook.CEK.Star s (PLBook.CEK.State.ret w₂ PLBook.CEK.Kont.halt) →
      w₁ = w₂
```

한 걸음 결정성은 두 `Step` 유도를 경우 분할하여 곧바로 얻고, 여러 걸음 결정성은 끝 상태를 일반화한 채 `Star`에 대한 귀납법을 쓰고 기저 경우에서 `final_no_step`을 적용한다. [CEK.lean에서 전체 증명 보기](lean/CEK.html#step_det)
:::

*예 16.13 ($`t_0=(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`의 추적).* 다음과 같이 줄여 쓴다.

* $`c_K=\langle\lambda x.\lambda y.x,\varnothing\rangle`, $`c_{id}=\langle\lambda z.z,\varnothing\rangle`, $`c_d=\langle\lambda u.u\,u,\varnothing\rangle`;
* $`\rho_1=\varnothing[x\mapsto c_{id}]`;
* $`c_1=\langle\lambda y.x,\rho_1\rangle`, $`\kappa_1=\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})`.

*표 16.B ($`(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`의 CEK 추적).*

:::table +header
*
  * 걸음
  * 상태
  * 규칙
*
  * 0
  * $`\langle(\mathsf{K}\,\mathsf{id})\,\mathsf{d},\varnothing,\mathsf{halt}\rangle`
  * `M-App`
*
  * 1
  * $`\langle\mathsf{K}\,\mathsf{id},\varnothing,\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})\rangle`
  * `M-App`
*
  * 2
  * $`\langle\mathsf{K},\varnothing,\mathsf{arg}(\mathsf{id},\varnothing,\kappa_1)\rangle`
  * `M-Abs`
*
  * 3
  * $`\langle\!\langle c_K,\mathsf{arg}(\mathsf{id},\varnothing,\kappa_1)\rangle\!\rangle`
  * `M-Arg`
*
  * 4
  * $`\langle\mathsf{id},\varnothing,\mathsf{fn}(c_K,\kappa_1)\rangle`
  * `M-Abs`
*
  * 5
  * $`\langle\!\langle c_{id},\mathsf{fn}(c_K,\kappa_1)\rangle\!\rangle`
  * `M-Call`
*
  * 6
  * $`\langle\lambda y.x,\rho_1,\kappa_1\rangle`
  * `M-Abs`
*
  * 7
  * $`\langle\!\langle c_1,\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})\rangle\!\rangle`
  * `M-Arg`
*
  * 8
  * $`\langle\mathsf{d},\varnothing,\mathsf{fn}(c_1,\mathsf{halt})\rangle`
  * `M-Abs`
*
  * 9
  * $`\langle\!\langle c_d,\mathsf{fn}(c_1,\mathsf{halt})\rangle\!\rangle`
  * `M-Call`
*
  * 10
  * $`\langle x,\rho_1[y\mapsto c_d],\mathsf{halt}\rangle`
  * `M-Var`
*
  * 11
  * $`\langle\!\langle c_{id},\mathsf{halt}\rangle\!\rangle`
  * 최종
:::

치환 의미론은 2걸음, 기계는 11걸음이 걸렸다. 표의 5행과 9행에서 `M-Call`을 적용한다. 두 전이는 각각 E-AppAbs 한 걸음에 대응한다. 나머지 걸음은 레덱스를 찾고 변수를 찾아보는 “관리” 걸음이다. 정리 16.17이 이 대응을 엄밀하게 만든다.

:::disclosure
Lean 4 형식화 · `example_t0_trace`

```signature
theorem PLBook.CEK.example_t0_trace :
    PLBook.CEK.Star
      (PLBook.CEK.State.ev PLBook.CEK.tmT0 PLBook.CEK.Env.nil PLBook.CEK.Kont.halt)
      (PLBook.CEK.State.ret
        (PLBook.CEK.Clo.mk "z" (PLBook.CEK.Tm.var "z") PLBook.CEK.Env.nil)
        PLBook.CEK.Kont.halt)
```

이 증명은 표 16.B의 11개 생성자를 `tmT0`에서 `id`의 최종 클로저까지 그대로 따라간다. [CEK.lean에서 전체 증명 보기](lean/CEK.html#example_t0_trace)
:::

:::disclosure
*직관 점검.* `M-Call`은 호출자의 환경과 클로저의 $`\rho'` 중 어느 쪽을 확장할까?

클로저의 $`\rho'`를 확장한다. 표 16.B의 9행에서 10행으로 갈 때 $`\rho_1`에 $`y`를 바인딩하므로 본체에서 $`x`를 찾으면 여전히 $`c_{id}`가 나온다.
:::

# 정확성: 클로저의 해석
%%%
tag := "ch16-s6"
%%%

기계 상태를 항과 비교하려면, 미뤄 둔 치환을 모두 수행하여 클로저를 다시 항으로 읽어 내야 한다.

표 16.B의 10행과 11행은 모양이 다르지만 펼쳐 읽으면 둘 다 $`\lambda z.z`다. 변수 조회는 환경에 이미 기록된 값을 드러낼 뿐이다. 이런 관리 걸음은 치환 의미론의 0걸음에 해당한다. 반면 9행에서 10행으로 가는 `M-Call`은 인자를 매개변수에 묶는다. 펼쳐 읽으면 함수 적용을 한 번 축약한 셈이다.

*정의 16.14 (펼쳐 읽기).* 정의 16.3에 대한 동시 구조적 재귀로 정의한다.

$$`\begin{aligned}
\|\langle\lambda x.t,\rho\rangle\| &= \rho^*(\lambda x.t)\\
\rho^*(t) &= [x_1\mapsto\|w_1\|]\cdots[x_n\mapsto\|w_n\|]\,t \quad\text{for }\rho=\varnothing[x_1\mapsto w_1]\cdots[x_n\mapsto w_n]
\end{aligned}`

가장 안쪽 치환은 _가장 나중_ 바인딩 $`x_n`의 것이다. 이것이 먼저 적용되므로 같은 이름의 이전 바인딩보다 우선한다. 모든 $`\|w_i\|`가 닫혀 있으므로(보조정리 16.15) 치환들은 가리기를 제외하면 서로 교환되며, $`(t,\rho)`가 정형이면 $`\rho^*(t)`는 닫힌 항이다.

연속은 평가 문맥으로 펼쳐 읽는다.

$$`\|\mathsf{halt}\|=\square,\qquad \|\mathsf{arg}(t,\rho,\kappa)\|=\|\kappa\|[\square\,\rho^*(t)],\qquad \|\mathsf{fn}(w,\kappa)\|=\|\kappa\|[\|w\|\,\square].`

상태는 항으로 펼쳐 읽는다: $`\|\langle t,\rho,\kappa\rangle\|=\|\kappa\|[\rho^*(t)]`, $`\|\langle\!\langle w,\kappa\rangle\!\rangle\|=\|\kappa\|[\|w\|]`.

*보조정리 16.15 (닫혀 있음).* $`w`가 정형이면 $`\|w\|`는 닫힌 값이다. $`(t,\rho)`가 정형이면 $`\rho^*(t)`는 닫힌 항이다.

*증명 개요.* 정의 16.3에 대한 동시 귀납법이다. 귀납가정과 [14장 정리 14.10](chapter-14/index.html#ch14-s3)에 의해 $`\|w_i\|`가 닫혀 있으므로, 각 $`[x_i\mapsto\|w_i\|]`는 자유 변수에서 $`x_i`를 없애기만 하고 새로 더하지 않는다.

*보조정리 16.16 (환경 확장).* $`\langle\lambda x.t_{12},\rho'\rangle`와 $`w_2`가 정형이라고 하자. 알파 동치로 $`\rho'`와 $`t_{12}`에 대해 새 변수 $`z`를 골라 $`\rho'^*(\lambda x.t_{12})=\lambda z.s`라 쓰면 다음이 성립한다.

$$`(\rho'[x\mapsto w_2])^*(t_{12}) = [z\mapsto\|w_2\|]s.`

특히 묶인 이름 $`x` 자체가 $`\rho'`에 대해 새 변수이도록 고르면 $`\rho'^*(\lambda x.t_{12})=\lambda x.\rho'^*(t_{12})`이고 $`(\rho'[x\mapsto w_2])^*(t_{12})=[x\mapsto\|w_2\|](\rho'^*(t_{12}))`이다.

*증명 개요.* $`\lambda x.t_{12}`의 알파 동치로, 묶인 매개변수를 $`\mathrm{dom}(\rho')`에 없고 $`t_{12}`에 자유롭지 않은 변수 $`z`로 바꾼다(곧 $`\lambda x.t_{12}=\lambda z.[x\mapsto z]t_{12}`). 보조정리 16.15에 의해 $`\rho'` 안의 모든 클로저는 닫힌 값으로 펼쳐 읽히므로, $`\rho'^*`가 대입하는 어떤 항에도 $`z`가 자유롭게 나타나지 않는다. 따라서 $`\rho'^*`를 $`\lambda z` 안으로 밀어 넣을 때 추가 이름 바꾸기가 필요 없어 $`\rho'^*(\lambda z.t')=\lambda z.\rho'^*(t')`가 된다. 이제 대입되는 항이 모두 닫혀 있고 $`z\notin\mathrm{dom}(\rho')`이므로, [15장 보조정리 15.21](chapter-15/index.html#ch15-s6)(치환의 합성)을 $`\rho'`의 바인딩마다 반복 적용해 $`[z\mapsto\|w_2\|]`를 $`\rho'^*`의 모든 바인딩 너머로 교환한다.

*정리 16.17 (CEK의 정확성).* $`t`가 닫힌 항이고 $`v`가 값이면 다음이 성립한다.

$$`t\to^* v \quad\iff\quad \exists w.\ \langle t,\varnothing,\mathsf{halt}\rangle\Rightarrow^*\langle\!\langle w,\mathsf{halt}\rangle\!\rangle \ \text{ and }\ \|w\|=v.`

*증명 전략.* 기계의 한 걸음을 치환 의미론의 _0걸음 또는 1걸음_에 대응시킨다. 한 방향은 _모의_(simulation)로 충분하고, 다른 방향에는 측도가 필요하다.

* *모의.* 기계의 모든 걸음은 정형성을 보존하며, 펼쳐 읽은 항을 그대로 두거나(관리 걸음) 정확히 한 번의 $`\to` 걸음을 수행한다(`M-Call`).
* *측도.* 관리 걸음은 `M-Call` 없이 끝없이 이어질 수 없다. 이것이 없으면, $`\to`로는 값에 이르는 항에서 기계가 영원히 제자리걸음할 수도 있다.

($`\Rightarrow`)의 귀납은 $`t\to^* v`의 길이에 대해 하되, 성질을 현재 항으로 펼쳐 읽히는 _모든_ 상태에 대해 양화한다. [3장의 결정성 증명](chapter-03/index.html#ch03-s2)에서 배운 “안쪽에서 양화하라”는 교훈과 같다. 상태를 하나로 고정하면 다음 귀납가정과 맞지 않는다.

*증명.*

1. *(불변식)* $`\langle t,\varnothing,\mathsf{halt}\rangle`에서 도달 가능한 모든 상태는 정형이다. _다섯 규칙에 대한 경우 분석._ `M-Var`는 $`x\in\mathrm{dom}(\rho)`를 쓰는데, 이는 불변식으로 성립한다. `M-Call`은 클로저의 정형성을 쓰며, 이것이 $`\mathrm{FV}(t_{12})\subseteq\mathrm{dom}(\rho')\cup\{x\}`를 보장한다.
2. *(관리 걸음)* `M-Var`, `M-Abs`, `M-App`, `M-Arg`에 대해 $`S\Rightarrow S'`이면 $`\|S\|=\|S'\|`이다. `M-Var`는 정의 16.14에 의해 $`\rho^*(x)=\|\rho(x)\|`를 쓰고, `M-Abs`는 $`\rho^*(\lambda x.t)=\|\langle\lambda x.t,\rho\rangle\|`를 쓰며, `M-App`는 $`\rho^*(t_1t_2)=\rho^*(t_1)\,\rho^*(t_2)`와 $`\mathsf{arg}`의 구멍 채우기 등식을 쓰고, `M-Arg`는 양변 모두 $`\|\kappa\|[\|w\|\,\rho^*(t_2)]`로 펼쳐 읽는다.
3. *(호출 걸음)* `M-Call`에 대해 $`\|S\|\to\|S'\|`이다. $`\|S\|=\|\kappa\|[(\lambda z.s)\,\|w_2\|]`이고 보조정리 16.15에 의해 $`\|w_2\|`는 값이다. 보조정리 16.16에 의해 $`\|S'\|=\|\kappa\|[[z\mapsto\|w_2\|]s]`이다. $`E=\|\kappa\|`로 두고 보조정리 16.7을 적용하면 E-AppAbs 한 걸음을 얻는다.
4. *(측도)* $`m(\langle t,\rho,\kappa\rangle)=2|t|+|\kappa|`와 $`m(\langle\!\langle w,\kappa\rangle\!\rangle)=|\kappa|`로 정의한다. 여기서 $`|t|`는 $`t`의 크기([14장 정의 14.4](chapter-14/index.html#ch14-s1))이고, 연속의 무게는 $`|\mathsf{halt}|=0`, $`|\mathsf{arg}(t,\rho,\kappa)|=2|t|+1+|\kappa|`, $`|\mathsf{fn}(w,\kappa)|=|\kappa|`이다. 관리 걸음은 모두 $`m`을 엄격히 줄인다(`M-Var`에서 2, `M-Abs`에서 $`2|\lambda x.t|=2+2|t|\ge 4`, `M-App`에서 1, `M-Arg`에서 1만큼 감소; 연습문제 16.8 참조). 따라서 관리 걸음만으로 이루어진 극대 실행은 모두 유한하다.
5. *(기계의 진행)* 최종 상태가 아닌 정형 상태에는 전이가 있다. 상태에 대한 경우 분석: 변수는 정형성에 의해 정의역 안에 있고, 람다 추상과 적용은 언제나 한 걸음 나아가며, 꼭대기에 $`\mathsf{arg}`나 $`\mathsf{fn}`이 있는 반환 상태는 모든 클로저가 람다 추상을 감싸고 있으므로 한 걸음 나아간다.
6. *($`\Leftarrow`)* $`\langle\!\langle w,\mathsf{halt}\rangle\!\rangle`까지의 실행이 주어지면, 2–3단계에서 $`t=\|\langle t,\varnothing,\mathsf{halt}\rangle\|\to^*\|\langle\!\langle w,\mathsf{halt}\rangle\!\rangle\|=\|w\|`를 얻는다.
7. *($`\Rightarrow`)* $`n`에 대한 귀납법으로 $`Q(n)`을 증명한다. 여기서 $`Q(n)`은 모든 정형 상태 $`S`에 대해 $`\|S\|\to^n v`이면 $`\|w\|=v`를 만족하는 $`S\Rightarrow^*\langle\!\langle w,\mathsf{halt}\rangle\!\rangle`가 존재한다는 진술이다. $`S`가 주어지면 관리 걸음을 실행하고, 4단계에 의해 이는 $`\|S_1\|=\|S\|`인 어떤 $`S_1`에서 멈춘다. 5단계에 의해 $`S_1`은 최종 상태이거나 곧 `M-Call`을 수행할 상태이다. $`S_1`이 최종이면 $`\|S_1\|`은 값이고 값은 정규형이므로 $`n=0`이며 $`v=\|S_1\|=\|w\|`이다. 그렇지 않으면 `M-Call`로 $`S_1\Rightarrow S_2`이고 $`\|S_1\|\to\|S_2\|`이며, $`\|S_1\|`은 문맥 안의 레덱스이므로 값이 아니어서 $`n\ge 1`이다. 결정성([15장 정리 15.8](chapter-15/index.html#ch15-s3))에 의해 $`\|S_2\|\to^{n-1}v`이고, $`S_2`에 $`Q(n-1)`을 적용해 귀납을 마친다.
8. 7단계를 초기 상태 $`\langle t,\varnothing,\mathsf{halt}\rangle`에 적용한다. 초기 상태를 펼쳐 읽으면 $`\varnothing^*(t)=t`이다. $`\square`

:::disclosure
Lean 4 형식화 · `wf_preservation`, `admin_measure_decreases`, `progress`

```signature
theorem PLBook.CEK.wf_preservation
    {s s' : PLBook.CEK.State}
    (hwf : PLBook.CEK.WFState s)
    (hstep : PLBook.CEK.Step s s') : PLBook.CEK.WFState s'
```

```signature
theorem PLBook.CEK.admin_measure_decreases
    {s s' : PLBook.CEK.State}
    (h : PLBook.CEK.AdminStep s s') : s'.measure < s.measure
```

```signature
theorem PLBook.CEK.progress
    {s : PLBook.CEK.State}
    (hwf : PLBook.CEK.WFState s) :
    s.isFinal ∨ ∃ s', PLBook.CEK.Step s s'
```

이 세 정리는 이름 있는 변수 치환 없이 CEK 전이 관계 위에서 정리 16.17의 1, 4, 5단계를 직접 형식화한다. 펼쳐 읽기 등식과 모의 단계(2–3단계와 6–8단계)는 종이 증명으로 남는다. [CEK.lean에서 전체 증명 보기](lean/CEK.html#wf_preservation)
:::

*따름정리 16.18 (발산의 일치).* 닫힌 항 $`t`가 CBV에서 발산할 필요충분조건은 기계가 $`\langle t,\varnothing,\mathsf{halt}\rangle`에서 끝없이 실행되는 것이다.

*증명.* 기계가 발산하면 정리 16.17의 4단계에 의해 `M-Call` 걸음이 무한히 많고, 3단계에 의해 무한한 $`\to` 경로가 생긴다. 거꾸로 기계가 멈춘다면, 정리 16.17의 6단계와 결정성([15장 정리 15.8](chapter-15/index.html#ch15-s3))에 의해 그 결과는 발산과 모순된다. $`\square`

# 동적 유효 범위: 반례의 형식화
%%%
tag := "ch16-s7"
%%%

*정의 16.19 (동적 유효 범위 기계).* 클로저 대신 맨 람다 추상을 쓴다. 현재 환경을 하나만 유지하고, 호출 규칙을 다음과 같이 바꾼다.

$$`\langle\!\langle w_2,\mathsf{fn}(\lambda x.t_{12},\kappa)\rangle\!\rangle_\rho \Rightarrow_{\mathrm{dyn}} \langle t_{12},\rho[x\mapsto w_2],\kappa\rangle,`

여기서 $`\rho`는 _호출 지점_의 환경이다.

*정리 16.20 (동적 유효 범위의 실패).* $`\Rightarrow_{\mathrm{dyn}}`에 대해서는 정리 16.17이 성립하지 않는다.

*증명.* 예 16.1의 항 $`t_1`을 실행한다. $`f`가 호출될 때 호출자의 환경은 $`x\mapsto\mathsf{1'}`이므로 $`\lambda y.x`의 본체 $`x`는 $`\mathsf{1'}`을 낸다. 그러나 $`t_1\to^*\mathsf{2'}\ne\mathsf{1'}`이다. $`\square`

*표 16.C (치환 대 CEK 클로저 대 동적 유효 범위).*

:::table +header
*
  * 항목
  * 치환 (14–15장)
  * CEK 클로저 (이 장)
  * 동적 유효 범위
*
  * 함수 값
  * $`\lambda x.t` (닫힘)
  * $`\langle\lambda x.t,\rho\rangle`
  * $`\lambda x.t` (열림)
*
  * 자유 변수가 결정되는 때
  * 치환 시점
  * 정의 지점 ($`\rho`를 통해)
  * 호출 지점
*
  * 이름 바꾸기 / 새 변수
  * 필요 (포획 회피)
  * 불필요
  * 불필요
*
  * β 걸음의 비용
  * 본체 복사
  * $`O(1)`, $`\rho` 확장
  * $`O(1)`
*
  * 다음 레덱스 찾기
  * 합동 탑을 다시 유도
  * $`\kappa`의 꼭대기
  * $`\kappa`의 꼭대기
*
  * C.1과 일치?
  * 정의 그 자체
  * 예 (정리 16.17)
  * 아니오 (정리 16.20)
:::

*표 16.D (평가 문맥 대 연속).*

:::table +header
*
  * 항목
  * $`E` (정의 16.5)
  * $`\kappa` (정의 16.9)
*
  * 방향
  * 바깥에서 안으로 (뿌리에서 구멍)
  * 안에서 바깥으로 (구멍에서 뿌리)
*
  * 담는 것
  * 항
  * 항과 환경, 클로저
*
  * 역할
  * 명세 (증명)
  * 구현 (기계)
*
  * 연결
  * $`\|\kappa\|=E` (정의 16.14)
  * 같은 프레임의 역방향 보기
:::

# 범위, 한계, 다리
%%%
tag := "ch16-s8"
%%%

* *범위.* CBV에서 타입 없는 C.1의 닫힌 프로그램만 다룬다. [C.2](lambda-card/index.html#lambda-c2)의 상수를 더하려면 $`\mathsf{if}(t_2,t_3,\rho,\kappa)` 같은 프레임을 추가하면 되고, 이는 기계적인 작업이다(연습문제 16.6).
* *공간.* 클로저는 환경 전체를 살려 둘 수 있으므로, 실제 구현은 환경을 자유 변수만으로 줄인다(_평탄 클로저_). 이 기계는 꼬리 재귀적이다. `M-Call`은 프레임을 쌓지 않는다.
* *이름 호출*에서는 _피연산자_에도 클로저(_썽크_)가 필요하다. 그 결과가 Krivine 기계이며, 이 장의 범위를 벗어난다.
* *다리.* [17–20장](chapter-17/index.html)은 치환 의미론에 대한 안전성을 증명한다. 순수 비타입 C.1에서는 정리 16.17의 5단계만으로도 닫힌 CEK 실행이 결코 막히지 않음이 보장되며, 상수와 조건식을 더한 확장 기계(연습문제 16.6)에서는 정리 16.17과 타입 안전성을 결합해 타입이 있는 프로그램이 막힌 CEK 상태에 이르지 않음을 보인다(연습문제 16.7). [27장](chapter-27/index.html)(예외와 CPS)에서는 $`\kappa`가 일급 값이 된다. $`\kappa`를 붙잡으면 `call/cc`가 되고, 처리기까지의 프레임을 버리면 예외가 된다.

# 연습문제
%%%
tag := "ch16-s9"
number := false
%%%

*16.1 (★).* $`(\lambda x.x\,x)(\lambda y.y)`를 CEK 기계로 추적하라. `M-Call` 걸음의 수를 세고 $`\to`와 비교하라. _힌트:_ 호출은 두 번일 것이다.

*16.2 (★).* 예 16.13의 3, 7, 10행 상태 각각에 대해 $`\|S\|`를 구하고, 정리 16.17 증명의 2단계를 확인하라.

*16.3 (★★).* 보조정리 16.8을 완전히 증명하라. _힌트:_ 구조적 귀납법. 닫혀 있다는 사실이 머리 위치의 변수를 배제한다.

*16.4 (★★).* 올리기 보조정리 “$`t\to^n t'`이면 $`E[t]\to^n E[t']`”를 증명하라. [5장](chapter-05/index.html#ch05-s2)의 경로 올리기와 비교하라.

*16.5 (★★).* 빈 환경에서 시작한 정적 CEK 기계와 정의 16.19의 동적 유효 범위 기계가 서로 다른 결과를 내는 가장 작은 닫힌 항(정의 14.4의 크기 기준)을 다음 세 관찰 기준별로 각각 찾아라. (a) 동적 유효 범위는 자유 변수가 남은 열린 맨 추상을, 정적 유효 범위는 닫힌 값을 돌려주는 경우, (b) 동적 유효 범위가 묶이지 않은 변수 조회에서 막히는 경우, (c) 두 기계가 모두 알파 동치가 아닌 서로 다른 닫힌 값에서 멈추는 경우. _힌트:_ (a)와 (b)는 붙잡힌 변수가 유효 범위를 벗어나는 클로저만으로 충분하고, (c)는 정의와 호출 사이에서 자유 변수 하나가 가려져야 한다.

*16.6 (★★).* CEK 기계에 $`\mathsf{true},\mathsf{false},\mathsf{if}`를 추가하고(값에 $`\mathsf{true},\mathsf{false}`, 평가 문맥에 $`\mathsf{if}\ E\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`를 추가), 정리 16.17을 다시 진술하라. _힌트:_ 프레임 하나와 그 정형성 절, 펼쳐 읽기 등식 하나를 추가하고 항의 크기를 $`|\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3|=1+|t_1|+|t_2|+|t_3|`으로 확장하라.

*16.7 (★★★).* 먼저 순수 비타입 C.1에서는 CEK 진행에 타입이 전혀 필요하지 않은 이유를 확인하라(정리 16.17의 1단계와 5단계, [`progress`](lean/CEK.html#progress)). 이제 [19장](chapter-19/index.html)의 불리언+함수 부분언어(람다 타입 주석 $`\lambda x{:}T.t`를 클로저와 펼쳐 읽기까지 그대로 유지하거나, 동치로 연습문제 16.6의 기계에서 주석을 지워 대응시킨 기계)를 생각하자. 여기서는 타입 없는 실행이 막힐 수 있다(예: $`\mathsf{if}\ (\lambda x{:}\mathsf{Bool}.x)\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` 또는 $`\mathsf{true}\ \mathsf{false}`). 확장된 정리 16.17과 타입 안전성([19장 정리 19.8](chapter-19/index.html#ch19-s3))을 이용하여, 타입이 있는 모든 닫힌 항 $`t`에서 도달 가능한 확장 CEK 상태는 최종 상태이거나 전이를 가짐을 보여라. _힌트:_ 도달 가능한 모든 상태 $`S`를 펼쳐 읽은 항 $`\|S\|`은 $`t`의 축약 결과이므로 보존(정리 19.8(b))에 의해 타입이 있다. 이를 정준형 및 5단계와 결합하라.

::::proofExercise
*16.8 (★★★ · 관리 걸음의 측도).* 정리 16.17 증명의 4단계를 완성하라. $`|\mathsf{halt}|=0`, $`|\mathsf{arg}(t,\rho,\kappa)|=2|t|+1+|\kappa|`, $`|\mathsf{fn}(w,\kappa)|=|\kappa|`일 때 측도 $`m(\langle t,\rho,\kappa\rangle)=2|t|+|\kappa|`, $`m(\langle\!\langle w,\kappa\rangle\!\rangle)=|\kappa|`가 네 관리 규칙(`M-Var`, `M-Abs`, `M-App`, `M-Arg`) 모두에서 엄격히 줄어듦을 검증하고, $`\mathsf{fn}` 프레임에 무게 $`1`을 주면 왜 `M-Arg`가 깨지는지 설명하라.

:::disclosure
힌트와 점검

$`|t_1\,t_2|=1+|t_1|+|t_2|`와 $`|x|=1`을 써서 각 규칙의 $`m(S)-m(S')`를 계산한다:
`M-Var`는 $`2|x|=2`를 줄이고,
`M-Abs`는 $`2|\lambda x.t|=2+2|t|\ge 4`를 줄이며,
`M-App`는 $`2(1+|t_1|+|t_2|)+|\kappa|`를 $`2|t_1|+(2|t_2|+1+|\kappa|)`로 바꾸어 $`1`을 줄이고,
`M-Arg`는 $`|\mathsf{fn}(w,\kappa)|=|\kappa|`이므로 $`2|t_2|+1+|\kappa|`를 $`2|t_2|+|\kappa|`로 바꾸어 $`1`을 줄인다.
$`\mathsf{fn}`의 무게가 $`1`이었다면 ($`\mathsf{arg}`에 $`+2`를 주지 않는 한) `M-Arg`에서 $`m`이 줄어들지 않고 유지되었을 것이다. 자신의 계산을 [`admin_measure_decreases`](lean/CEK.html#admin_measure_decreases)와 비교해 보라.
:::
::::

# 세미나 읽기
%%%
tag := "ch16-s10"
number := false
%%%

*정의 · 10분.* 표 16.B를 보지 않고 칠판에서 예 16.13의 $`(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`를 추적하며, 각 클로저가 어디서 환경을 붙잡고 `M-Call`이 어디서 이를 복원하는지 짚는다.

*공동 증명 · 30분.* 보조정리 16.7과 정리 16.17의 1–5단계를 함께 증명하면서, 7단계의 귀납이 왜 현재 항으로 펼쳐 읽히는 _모든_ 상태에 대해 양화해야 하는지 확인한다.

*증명 검토 · 20분.* 예 16.1의 $`t_1`을 정적 유효 범위와 동적 유효 범위(정리 16.20) 모두로 실행해 보고, 클로저가 실행 중 알파 이름 바꾸기 없이 어떻게 불일치를 바로잡는지 설명한다.

# 해답과 더 읽을거리
%%%
tag := "ch16-s11"
number := false
%%%

*16.1.* $`\omega_{\mathrm{id}}=\lambda x.x\,x`, $`\mathsf{id}=\lambda y.y`로 두면, 기계는 $`\omega_{\mathrm{id}}`를 클로저로, $`\mathsf{id}`를 클로저 $`c_{\mathrm{id}}`로 평가한 뒤 첫째 `M-Call`로 $`[x\mapsto c_{\mathrm{id}}]` 아래에서 $`x\,x`로 들어가고, $`x`를 두 번 조회한 다음 둘째 `M-Call`로 $`[y\mapsto c_{\mathrm{id}}]` 아래에서 $`y`로 들어가 $`c_{\mathrm{id}}`를 돌려준다. 두 번의 `M-Call` 걸음이 두 번의 E-AppAbs 걸음 $`(\lambda x.x\,x)\,\mathsf{id}\to\mathsf{id}\,\mathsf{id}\to\mathsf{id}`에 대응한다.

*16.2.* 3행: $`\|\langle\!\langle c_K,\mathsf{arg}(\mathsf{id},\varnothing,\kappa_1)\rangle\!\rangle\|=(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`. 7행: $`\|\langle\!\langle c_1,\mathsf{arg}(\mathsf{d},\varnothing,\mathsf{halt})\rangle\!\rangle\|=(\lambda y.\mathsf{id})\,\mathsf{d}`. 10행: $`\|\langle x,\rho_1[y\mapsto c_d],\mathsf{halt}\rangle\|=\mathsf{id}`. 이웃한 관리 걸음은 펼쳐 읽은 항을 바꾸지 않으며, `M-Call`(5번과 9번 걸음)만이 항을 바꾼다.

*16.3.* $`t`에 대한 구조적 귀납법을 쓴다. $`t`는 닫혀 있으므로 $`t\neq x`이다. $`t=\lambda x.t_1`이면 $`t`는 값이며, $`E=\square`는 적용을 요구하고 $`E\,s`와 $`v\,E`도 모두 적용이므로 $`E[r]` 꼴의 분해를 가지지 않는다. $`t=t_1\,t_2`이면 $`t`는 값이 아니고 $`t_1,t_2` 모두 닫혀 있다. $`t_1`과 $`t_2`에 대한 귀납가정에 의해 서로 배타적인 세 경우 중 정확히 하나가 성립한다. (1) $`t_1`이 값이 아니면 $`t_1=E_1[r]`로 유일하게 분해되므로 $`t=(E_1\,t_2)[r]`이다. $`E=\square`와 $`v\,E_2`는 모두 $`t_1`이 값이어야 하므로 다른 문맥은 맞지 않는다. (2) $`t_1`은 값이고 $`t_2`는 값이 아니면 $`t_2=E_2[r]`로 유일하게 분해되므로 $`t=(t_1\,E_2)[r]`이다. $`E=\square`는 $`t_2`가 값이어야 하고, $`E_1\,t_2`는 값인 $`t_1`을 분해해야 하므로 불가능하다. (3) $`t_1`과 $`t_2`가 모두 값이면 $`t_1`은 닫힌 값이므로 $`t_1=\lambda x.t_{12}`이고, $`t_1`과 $`t_2` 어느 쪽도 분해되지 않으므로 $`t=\square[(\lambda x.t_{12})\,t_2]`가 유일하다.

*16.4.* $`n`에 대한 귀납법을 쓴다. $`n=0`이면 $`E[t]=E[t]`이다. $`n=j+1`이면 $`t\to t_1`을 떼어 내어 보조정리 16.7로 $`E[t]\to E[t_1]`을 얻고, 귀납가정으로 $`t_1\to^j t'`를 $`E[t_1]\to^j E[t']`로 올린다.

*16.5.* 변수, 람다 추상, 적용의 크기를 각각 $`1`로 세면(정의 14.4), 빈 환경에서 출발하는 닫힌 항을 비교했을 때 관찰 기준별 최소 사례는 다음과 같다. (a) *열린 동적 결과(크기 $`6`):* $`(\lambda x.\lambda y.x)\,(\lambda z.z)`는 두 기계 모두 $`6`걸음 만에 멈추되, 정적으로는 $`\lambda y.\lambda z.z`를, 동적으로는 자유 변수 $`x`가 남은 열린 맨 추상 $`\lambda y.x`를 돌려준다. 크기 $`\le 5`인 닫힌 항에는 자유 변수를 남기는 β-레덱스가 축약되지 않는다. (b) *동적 변수 조회 막힘(크기 $`9`):* $`((\lambda x.\lambda y.x)\,(\lambda z.z))\,(\lambda z.z)`는 정적으로는 $`\lambda z.z`를 돌려주지만, 동적으로는 빈 호출자 환경에서 $`\lambda y.x`를 적용하다가 $`x` 조회에서 막힌다. 더 작은 닫힌 항은 값으로 끝나거나 조회를 강제할 바깥 적용이 부족하다. (c) *가리기를 거친 서로 다른 닫힌 값(크기 $`11`):* $`(\lambda x.\,(x\,(\lambda y.y))\,x)\,(\lambda x.\lambda y.x)`. 정적 유효 범위(및 CBV)에서는 $`x`가 $`\mathsf{K}=\lambda x.\lambda y.x`에 묶이고, $`x\,(\lambda y.y)`가 클로저 $`\langle\lambda y.x,\{x\mapsto\lambda y.y\}\rangle`를 내며, 이를 $`x`에 적용하면 $`\lambda y.y`가 돌아온다. 반면 동적 유효 범위에서는 안쪽 호출이 맨 람다 추상 $`\lambda y.x`를 돌려주고, 이를 호출자의 환경 $`\{x\mapsto\mathsf{K}\}`에서 호출하면 호출자의 $`x`를 찾아 $`\mathsf{K}\neq\lambda y.y`를 돌려준다. 크기 $`\le 10`인 닫힌 항 가운데 두 기계가 모두 알파 동치가 아닌 닫힌 값에서 멈추는 사례는 없다.

*16.6.* 값을 $`v ::= \lambda x.t\mid\mathsf{true}\mid\mathsf{false}`, 평가 문맥을 $`E ::= \square\mid E\,t\mid v\,E\mid\mathsf{if}\ E\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, 기계 값을 $`w ::= \langle\lambda x.t,\rho\rangle\mid\mathsf{true}\mid\mathsf{false}`, 연속을 $`\mathsf{if}(t_2,t_3,\rho,\kappa)`로 확장한다. 정형성은 $`\mathsf{true},\mathsf{false}`를 정형으로 두고, $`\rho,\kappa`가 정형이며 $`\mathrm{FV}(t_2)\cup\mathrm{FV}(t_3)\subseteq\mathrm{dom}(\rho)`일 때 $`\mathsf{if}(t_2,t_3,\rho,\kappa)`가 정형인 것으로 확장한다. 전이 다섯 개를 추가한다: `M-True`($`\langle\mathsf{true},\rho,\kappa\rangle\Rightarrow\langle\!\langle\mathsf{true},\kappa\rangle\!\rangle`), `M-False`(대칭), `M-If`($`\langle\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3,\rho,\kappa\rangle\Rightarrow\langle t_1,\rho,\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle`), `M-IfTrue`($`\langle\!\langle\mathsf{true},\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle\!\rangle\Rightarrow\langle t_2,\rho,\kappa\rangle`), `M-IfFalse`($`\langle\!\langle\mathsf{false},\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle\!\rangle\Rightarrow\langle t_3,\rho,\kappa\rangle`). 펼쳐 읽기는 $`\|\mathsf{true}\|=\mathsf{true}`, $`\|\mathsf{false}\|=\mathsf{false}`, $`\|\mathsf{if}(t_2,t_3,\rho,\kappa)\|=\|\kappa\|[\mathsf{if}\ \square\ \mathsf{then}\ \rho^*(t_2)\ \mathsf{else}\ \rho^*(t_3)]`로 확장한다. 그러면 정리 16.17은 닫힌 항 $`t`와 값 $`v`(람다 추상 또는 불리언)에 대해 똑같은 진술로 유지된다. 항의 크기를 $`|\mathsf{true}|=|\mathsf{false}|=1`, $`|\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3|=1+|t_1|+|t_2|+|t_3|`으로 확장하고 $`|\mathsf{if}(t_2,t_3,\rho,\kappa)|=|\kappa|`으로 두면, 관리 걸음 `M-True`, `M-False`, `M-If`는 $`m`을 엄격히 줄이며(`M-True`/`M-False`에서 $`2`, `M-If`에서 $`2(1+|t_2|+|t_3|)\ge 6`만큼 감소), `M-IfTrue`와 `M-IfFalse`는 각각 E-IfTrue와 E-IfFalse를 모의한다. 7단계($`\Rightarrow`)에서는 비타입 상태가 타입 불일치로 막힐 수 있으므로, 가정 $`\|S\|\to^n v`가 관리 걸음의 끝에서 막힌 상태를 배제한다.

*16.7.* 순수 비타입 C.1에서는 정리 16.17의 1단계와 5단계([`wf_initial`](lean/CEK.html#wf_initial), [`wf_preservation`](lean/CEK.html#wf_preservation), [`progress`](lean/CEK.html#progress)로 형식화)만으로도 닫힌 항에서 도달 가능한 모든 상태가 정형이고 따라서 최종 상태이거나 한 걸음 진행함이 타입 없이 이미 증명된다. 반면 연습문제 16.6의 불리언 확장 기계에서는 $`w_1`이 불리언인 $`\langle\!\langle w_2,\mathsf{fn}(w_1,\kappa)\rangle\!\rangle`이나 $`w`가 클로저인 $`\langle\!\langle w,\mathsf{if}(t_2,t_3,\rho,\kappa)\rangle\!\rangle`에서 정형 상태가 막힐 수 있다. [19장](chapter-19/index.html)의 불리언+함수 부분언어로 한정하고 클로저와 펼쳐 읽기에서도 매개변수 타입 주석 $`\lambda x{:}T_1.t`를 그대로 유지하자(전이가 주석을 보지 않으므로 확장된 정리 16.17이 그대로 성립하며, 동치로 주석 있는 기계의 모든 실행은 주석을 지우면 연습문제 16.6의 실행과 한 걸음씩 대응한다). 이제 $`\vdash t:T`라 가정하고 $`S`가 $`\langle t,\varnothing,\mathsf{halt}\rangle`에서 도달 가능하다고 하자. 확장된 정리 16.17의 모의 단계 1–3에 의해 $`S`는 정형이고 $`t=\|\langle t,\varnothing,\mathsf{halt}\rangle\|\to^*\|S\|`이다. 보존([19장 정리 19.8(b)](chapter-19/index.html#ch19-s3))을 반복 적용하면 $`\vdash\|S\|:T`를 얻는다. $`S`가 평가 상태이거나 꼭대기에 $`\mathsf{arg}`가 있으면 정형성에 의해 한 걸음 진행하고, $`S=\langle\!\langle w,\mathsf{halt}\rangle\!\rangle`이면 최종 상태이다. 남은 두 경우에서 $`\|S\|=\|\kappa\|[\|w_1\|\,\|w_2\|]` 또는 $`\|S\|=\|\kappa\|[\mathsf{if}\ \|w\|\ \mathsf{then}\ \rho^*(t_2)\ \mathsf{else}\ \rho^*(t_3)]`이다. 평가 문맥 $`\|\kappa\|`을 따라 $`\vdash\|S\|:T`를 역전하면 $`\|w_1\|`은 화살표 타입을 가지고(따라서 정준형 [보조정리 19.7(a)](chapter-19/index.html#ch19-s2)에 의해 $`w_1`이 클로저여야 하므로 `M-Call`이 적용된다), $`\|w\|`는 Bool 타입을 가진다(따라서 정준형 보조정리 19.7(c)에 의해 $`w\in\{\mathsf{true},\mathsf{false}\}`이므로 `M-IfTrue` 또는 `M-IfFalse`가 적용된다). 따라서 $`S`는 결코 막히지 않는다.

*16.8.* 증명 연습문제의 펼침 상자와 [`admin_measure_decreases`](lean/CEK.html#admin_measure_decreases)를 참고하라.

*더 읽을거리 · 평탄 클로저와 Krivine 기계.* 실제 컴파일러는 클로저가 쓸모없는 바인딩까지 붙들지 않도록 $`\mathrm{FV}(\lambda x.t)`의 값만 담은 벡터(*평탄 클로저*)를 할당한다. 이름 호출에서는 피연산자의 평가를 미루기 위해 평가되지 않은 피연산자를 환경과 짝지은 *썽크*를 쓰며, 이로부터 Krivine 추상 기계가 나온다.

# 출처와 형식화
%%%
tag := "ch16-notes"
number := false
%%%

* Matthias Felleisen과 Daniel P. Friedman, _Control Operators, the SECD-Machine, and the λ-Calculus_, in _Formal Description of Programming Concepts III_ (1986)에서 CEK 기계를 도입했다.
* Matthias Felleisen과 Robert Hieb, _The Revised Report on the Syntactic Theories of Sequential Control and State_, Theoretical Computer Science 103(2) (1992)에서 평가 문맥 계산을 발전시켰다.
* Matthias Felleisen, Robert Bruce Findler, Matthew Flatt, _Semantics Engineering with PLT Redex_ (MIT Press, 2009)는 이 장의 전개와 가까운 교과서 서술을 제공한다.
* Peter J. Landin, _The Mechanical Evaluation of Expressions_, The Computer Journal 6(4) (1964)은 CEK의 역사적 조상인 SECD 기계를 도입했다.
* Daniel P. Friedman과 Mitchell Wand, _Essentials of Programming Languages_ (3rd ed., MIT Press, 2008)와 Shriram Krishnamurthi, _Programming Languages: Application and Interpretation_ (PLAI)은 환경·클로저 기반 인터프리터를 표준적으로 다룬다.

*이 장의 결과 현황.*

* *보조정리 16.7 (문맥은 합동 규칙을 표현한다).* 종이 증명만 있음([§16.4](chapter-16/index.html#ch16-s4)).
* *보조정리 16.8 (유일 분해).* 종이 증명만 있음([§16.4](chapter-16/index.html#ch16-s4)).
* *보조정리 16.12 (CEK 결정성).* Lean으로 검사됨: [`step_det`](lean/CEK.html#step_det), [`final_no_step`](lean/CEK.html#final_no_step), [`star_det_final`](lean/CEK.html#star_det_final) ([§16.5](chapter-16/index.html#ch16-s5)).
* *예 16.13 ($`(\mathsf{K}\,\mathsf{id})\,\mathsf{d}`의 추적).* Lean으로 검사됨: [`example_t0_trace`](lean/CEK.html#example_t0_trace) ([§16.5](chapter-16/index.html#ch16-s5)).
* *보조정리 16.15 (닫혀 있음).* 종이 증명만 있음([§16.6](chapter-16/index.html#ch16-s6)).
* *보조정리 16.16 (환경 확장).* 종이 증명만 있음([§16.6](chapter-16/index.html#ch16-s6)).
* *정리 16.17 (CEK의 정확성).* 일부 경우만 Lean으로 검사됨: 1, 4, 5단계는 [`wf_preservation`](lean/CEK.html#wf_preservation), [`admin_measure_decreases`](lean/CEK.html#admin_measure_decreases), [`progress`](lean/CEK.html#progress), [`wf_initial`](lean/CEK.html#wf_initial)로 형식화되었고, 펼쳐 읽기와 모의 단계(2–3단계와 6–8단계)는 종이 증명만 있음([§16.6](chapter-16/index.html#ch16-s6)).
* *따름정리 16.18 (발산의 일치).* 종이 증명만 있음([§16.6](chapter-16/index.html#ch16-s6)).
* *정리 16.20 (동적 유효 범위의 실패).* 종이 증명만 있음([§16.7](chapter-16/index.html#ch16-s7)).
