-- English SHA-256: 1a92713dfac5423af09392f42b43be4a41ba3a0575fe3079aed324459430afd8
-- Terminology SHA-256: 15dfa67cb605ac2b1df28052a9640c53c580f5c62888d100beee7fe7e1c5ddaa
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "예외와 연속(CPS)" =>
%%%
tag := "ch27"
file := "chapter-27"
%%%

:::chapterGuide
*이 장에서.* 2부 · 제어와 효과. [17–20장](chapter-17/index.html)의 값 호출 타입 언어를 예외(`raise`/`try`)로 확장하고, 평가 문맥으로 예외 전파를 하나로 묶으며, 연속 전달 스타일(CPS) 변환과 그 타입 보존을 소개한다.

*17–26장의 한계.* 지금까지 타입이 있는 실행은 값을 돌려주거나 발산할 뿐이고, 효과라고는 [25장](chapter-25/index.html)의 가변 저장소뿐이었다. 프로그램은 남은 계산을 포기할 수 없으며, 그 남은 계산 곧 _연속_은 합동 규칙 속에 암묵적으로만 존재한다.

*이어지는 내용.* [28장](chapter-28/index.html)은 CPS 연속의 1회 사용 규율을 선형·소유권 타입으로 바꾼다. [29장](chapter-29/index.html)은 잡히지 않은 예외도 허용된 결과가 될 때 2부 전체의 안전성 결과를 통합한다.
:::

*Lean 4* · 종이 증명만 (번호 붙은 보조정리·정리·따름정리 9개: 보조정리 27.7–27.9, 정리 27.10–27.11, 따름정리 27.12, 보조정리 27.17, 정리 27.18, 그리고 증명 없이 진술한 정리 27.20; [출처와 형식화](chapter-27/index.html#ch27-notes) 참고).

# 동기
%%%
tag := "ch27-s1"
%%%

컴파일러 프런트엔드가 함수 호출 깊숙한 곳에서 타입 오류를 발견했다고 하자. 이때 위쪽의 모든 호출자에게 가짜 값을 하나씩 돌려주며 올라가지 않는다. 예외를 던지고, 맨 위의 처리기가 오류를 보고한다. 하드웨어의 트랩도 같은 방식이다. 문제를 일으킨 명령어는 버려지고, 제어는 트랩 벡터가 고른 처리기로 넘어간다. 두 메커니즘 모두 _가장 가까운 처리기까지의 남은 계산_을 버린다.

지금까지의 작은걸음 규칙으로는 이 남은 계산에 이름조차 붙일 수 없다. 다음 단계를 보자.

$$`\mathsf{succ}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\to\mathsf{succ}\ 0`

레덱스는 $`\mathsf{pred}\ (\mathsf{succ}\ 0)`이고, 이를 둘러싼 $`\mathsf{succ}\ \square`는 레덱스를 처리한 뒤에 할 일이다. [15장](chapter-15/index.html)에서는 이것을 E-Succ의 전제로 적었고, [16장](chapter-16/index.html)의 CEK 기계는 이것을 연속 스택 $`\kappa`에 저장했다. 이 장에서는 세 단계를 거쳐 이 대상을 일급 개념으로 다룬다.

1. *예외* (§27.2–§27.4). $`\mathsf{raise}`와 $`\mathsf{try}`를 추가하고, [17–19장](chapter-17/index.html)의 타입 규칙과 안전성 정리를 확장한다.
2. *평가 문맥* (§27.3). 예외가 모든 구문을 통과해 전파되는 방식을 규칙 하나로 기술한다. 평가 문맥이 없으면 구문마다 규칙이 하나씩 필요하다.
3. *연속과 CPS* (§27.5–§27.6). 남은 계산을 명시적인 함수 인자 $`k`로 넘기는 프로그램 변환을 정의하고, 이 변환이 타입을 보존함을 증명한다.

읽으면서 각 구간의 입력 언어를 확인하자. §27.2–§27.4에서는 불리언, 자연수, 함수, Unit을 갖춘 단순 타입 값 호출 언어에 `raise`와 `try`를 더한다. 타입이 맞는 닫힌 항은 한 걸음 진행할 수 있거나 이미 값 또는 잡히지 않은 예외 $`\mathsf{raise}\ v`다(따름정리 27.12). 값과 잡히지 않은 예외는 모두 최종 결과다.

§27.5에서 CPS 증명을 시작할 때는 변수, 상수, 람다 추상, 적용, 조건문만 남긴다. 예외는 제외하고, 예 27.14의 `succ`는 뒤에서 다룰 확장을 미리 보여 준다. 타입 보존(27.18)은 증명하고 모의(27.20)는 진술만 한다. §27.6에서는 `call/cc`의 CPS 변환 식을 추가하고 타입을 살핀다. 원본 언어에서 이 연산자를 축약하는 규칙은 다루지 않는다.

# 예외: 구문, 예, 규칙
%%%
tag := "ch27-s2"
%%%

언어의 한 타입 $`T_{\mathsf{exn}}`을 고정하고, 이를 *예외 값의 타입*이라 한다. 예에서는 $`T_{\mathsf{exn}}=\mathsf{Nat}`으로 두므로 예외는 오류 코드를 실어 나른다. 대상 언어는 [C.2](lambda-card/index.html#lambda-c2)–[C.3](lambda-card/index.html#lambda-c3)의 언어(불리언, 자연수, 함수, Unit)에 [C.7′](lambda-card/index.html#lambda-c7p)의 규칙을 더한 것이다. 참조([25장](chapter-25/index.html))와 다형성([26장](chapter-26/index.html))은 제외하며, 이들을 추가하면 무엇이 달라지는지는 연습문제 27.4에서 다룬다.

*정의 27.1 (예외의 구문).*

$$`t ::= \cdots\mid\mathsf{raise}\ t\mid\mathsf{try}\ t\ \mathsf{with}\ t\qquad\qquad v ::= \cdots\ \text{(unchanged)}`

$`\mathsf{try}\ t_1\ \mathsf{with}\ t_2`에서 $`t_1`을 *본체*, $`t_2`를 *처리기*라 한다. 처리기는 예외 값을 받는 함수이다. 두 형태 모두 변수를 묶지 않으므로 $`\mathrm{FV}`와 치환은 직속 부분항에 그대로 작용한다([C.3](lambda-card/index.html#lambda-c3) 규약). $`\mathsf{raise}\ t`와 $`\mathsf{try}\ t_1\ \mathsf{with}\ t_2`는 값이 아니다.

*예 27.2 (발생, 전파, 포착).* $`h=\lambda e{:}\mathsf{Nat}.\mathsf{succ}\ e`, $`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`라 하자. 그러면

$$`\begin{aligned}
&\mathsf{try}\ \mathit{inc}\ (\mathsf{pred}\ (\mathsf{raise}\ 0))\ \mathsf{with}\ h\\
\to\ &\mathsf{try}\ \mathit{inc}\ (\mathsf{raise}\ 0)\ \mathsf{with}\ h &&\text{E-PredRaise under E-App2, E-Try}\\
\to\ &\mathsf{try}\ \mathsf{raise}\ 0\ \mathsf{with}\ h &&\text{E-AppRaise2 under E-Try}\\
\to\ &h\ 0 &&\text{E-TryRaise}\\
\to\ &\mathsf{succ}\ 0 &&\text{E-AppAbs}
\end{aligned}`

예외는 두 프레임 $`\mathsf{pred}\ \square`와 $`\mathit{inc}\ \square`를 통과하는데, 어느 프레임도 제 일을 하지 않는다. $`\mathit{inc}`의 본체 $`\mathsf{succ}\ x`는 끝내 실행되지 않는다. 예외를 잡는 것은 raise 위에 있는 첫 번째 $`\mathsf{try}`이다.

*정의 27.3 (예외의 평가 규칙).* C.1–C.3의 규칙에 다음 규칙을 추가한다. 여기서 $`v,v_1,v_{11},v_{21}`은 값을 나타낸다.

_전파 규칙_ (평가 전제가 없으므로 계산 규칙이다):

$$`\frac{}{(\mathsf{raise}\ v_{11})\,t_2\to\mathsf{raise}\ v_{11}}\;\textsf{E-AppRaise1}\qquad\frac{}{v_1\,(\mathsf{raise}\ v_{21})\to\mathsf{raise}\ v_{21}}\;\textsf{E-AppRaise2}`

$$`\frac{}{\mathsf{if}\ \mathsf{raise}\ v\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to\mathsf{raise}\ v}\;\textsf{E-IfRaise}\qquad\frac{}{\mathsf{succ}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-SuccRaise}`

$$`\frac{}{\mathsf{pred}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-PredRaise}\qquad\frac{}{\mathsf{iszero}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-IsZeroRaise}\qquad\frac{}{\mathsf{raise}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-RaiseRaise}`

_발생과 처리:_

$$`\frac{t_1\to t_1'}{\mathsf{raise}\ t_1\to\mathsf{raise}\ t_1'}\;\textsf{E-Raise}\qquad\frac{t_1\to t_1'}{\mathsf{try}\ t_1\ \mathsf{with}\ t_2\to\mathsf{try}\ t_1'\ \mathsf{with}\ t_2}\;\textsf{E-Try}`

$$`\frac{}{\mathsf{try}\ v_1\ \mathsf{with}\ t_2\to v_1}\;\textsf{E-TryV}\qquad\frac{}{\mathsf{try}\ (\mathsf{raise}\ v_{11})\ \mathsf{with}\ t_2\to t_2\,v_{11}}\;\textsf{E-TryRaise}`

닫힌 항 $`\mathsf{raise}\ v`를 *잡히지 않은 예외*라 한다. 이 항은 정규형이다. E-Raise를 쓰려면 $`v`가 한 걸음 나아가야 하고, E-RaiseRaise를 쓰려면 $`v`가 raise여야 하는데, 값은 둘 다 해당하지 않는다. 이제부터 닫힌 항이 *막혔다*는 것은 그 항이 값도 아니고 잡히지 않은 예외도 아닌 정규형이라는 뜻이다. 이는 [17장](chapter-17/index.html#ch17-s1)의 정의를 세분한 것이다.

*정의 27.4 (예외의 타입 규칙).*

$$`\frac{\Gamma\vdash t_1:T_{\mathsf{exn}}}{\Gamma\vdash\mathsf{raise}\ t_1:T}\;\textsf{T-Raise}\qquad\frac{\Gamma\vdash t_1:T\quad\Gamma\vdash t_2:T_{\mathsf{exn}}\to T}{\Gamma\vdash\mathsf{try}\ t_1\ \mathsf{with}\ t_2:T}\;\textsf{T-Try}`

T-Raise의 결과 타입 $`T`는 아무것이나 될 수 있다. raise는 자신의 문맥으로 결코 돌아오지 않기 때문이다. 따라서 예 27.2에서는 $`\mathsf{pred}\ \square`가 요구하는 $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}`도 성립하고 $`\vdash\mathsf{raise}\ 0:\mathsf{Bool}`도 성립한다. 즉 항의 타입이 더는 유일하지 않다. 이 대가는 §27.7에서 다룬다.

# 평가 문맥
%%%
tag := "ch27-s3"
%%%

정의 27.3에는 평가 위치가 있는 구문마다 전파 규칙이 하나씩 있다. 쌍, 합, $`\mathsf{fix}`, 참조가 있는 언어라면 규칙이 열두 개쯤 더 필요하다. 그런데 이 규칙들이 말하는 사실은 하나뿐이다. _예외는 처리기가 아닌 가장 가까운 프레임을 버린다._ 평가 문맥을 쓰면 이 사실을 한 번만 진술할 수 있다.

*정의 27.5 (평가 문맥과 프레임).* *평가 문맥*은 값 호출이 다음에 평가할 위치에 구멍 $`\square`를 정확히 하나 가진 항이다.

$$`E ::= \square\mid E\,t\mid v\,E\mid\mathsf{if}\ E\ \mathsf{then}\ t\ \mathsf{else}\ t\mid\mathsf{succ}\ E\mid\mathsf{pred}\ E\mid\mathsf{iszero}\ E\mid\mathsf{raise}\ E\mid\mathsf{try}\ E\ \mathsf{with}\ t`

$`E[t]`는 구멍을 $`t`로 바꾸어 얻는 항이다. 구멍은 바인더 아래에 놓이지 않으므로 끼워 넣을 때 변수 포획이 일어나지 않는다. *처리기 없는 프레임* $`f`는 try가 아닌 한 겹이다.

$$`f ::= \square\,t\mid v\,\square\mid\mathsf{if}\ \square\ \mathsf{then}\ t\ \mathsf{else}\ t\mid\mathsf{succ}\ \square\mid\mathsf{pred}\ \square\mid\mathsf{iszero}\ \square\mid\mathsf{raise}\ \square`

*정의 27.6 (문맥 한 걸음 관계).* *머리 축약* $`r\to_{\mathrm h}r'`은 계산 규칙 E-AppAbs, C.2의 계산 규칙들, E-TryV, E-TryRaise, 그리고 다음의 유일한 전파 규칙으로 이루어진다.

$$`\frac{}{f[\mathsf{raise}\ v]\to_{\mathrm h}\mathsf{raise}\ v}\;\textsf{E-Prop}\qquad(f\text{ a handler-free frame}).`

*문맥 한 걸음* $`\to_{\mathrm c}`은 규칙 하나로 정의한다.

$$`\frac{r\to_{\mathrm h}r'}{E[r]\to_{\mathrm c}E[r']}\;\textsf{E-Ctx}`

예 27.2의 첫 단계는 $`E=\mathsf{try}\ \mathit{inc}\ \square\ \mathsf{with}\ h`인 E-Ctx와, $`f=\mathsf{pred}\ \square`인 E-Prop 사례 $`\mathsf{pred}\ (\mathsf{raise}\ 0)\to_{\mathrm h}\mathsf{raise}\ 0`으로 이루어진다. 셋째 단계는 $`E=\square`인 E-Ctx와 E-TryRaise이다. $`\mathsf{try}\ \square\ \mathsf{with}\ t`는 프레임 $`f`가 아니므로 E-Prop은 처리기를 결코 제거하지 않는다. try에서 raise를 소비하는 규칙은 E-TryRaise뿐이다.

*보조정리 27.7 (두 표현의 일치).* 모든 닫힌 항 $`t,t'`에 대해, 정의 27.3과 C.1–C.3에 따라 $`t\to t'`이면 $`t\to_{\mathrm c}t'`이고, 그 역도 성립한다.

*증명 전략.* 정방향에서는 $`t\to t'`의 유도에 대한 귀납법을 쓴다. 합동 규칙을 따라가면 끝에 계산 규칙이 하나 나온다. 그때까지 거친 합동 규칙들이 바로 문맥 $`E`를 이룬다. 역방향에서는 $`E`에 대해 구조적 귀납법을 쓴다. 문맥을 한 겹씩 쌓을 때마다 합동 규칙을 하나씩 덧붙인다.

*증명.*

1. ($`\Rightarrow`) $`t\to t'`의 유도에 대한 귀납법을 쓴다. 귀납 성질은 $`P(D)\coloneqq\exists E,r,r'.\ t=E[r]\wedge t'=E[r']\wedge r\to_{\mathrm h}r'`이다.
2. 마지막 규칙이 계산 규칙인 경우. 정의 27.3의 각 전파 규칙은 어떤 프레임 하나에 대한 E-Prop이다. 예컨대 E-AppRaise1은 $`f=\square\,t_2`, E-RaiseRaise는 $`f=\mathsf{raise}\ \square`를 쓴다. 나머지 계산 규칙은 모두 머리 규칙이다. $`E=\square`로 잡는다.
3. 마지막 규칙이 합동 규칙인 경우. 예컨대 전제가 $`t_1\to t_1'`인 E-App1이라 하자. 귀납가정에서 $`r\to_{\mathrm h}r'`과 함께 $`t_1=E_1[r]`, $`t_1'=E_1[r']`을 얻는다. 그러면 $`t=(E_1\,t_2)[r]`, $`t'=(E_1\,t_2)[r']`이고 $`E_1\,t_2`는 평가 문맥이다. E-App2, E-If, E-Succ, E-Pred, E-IsZero, E-Raise, E-Try도 같은 방식으로 처리한다. E-App2는 연산자가 값이므로 $`v_1\,E_1`을 쓴다.
4. ($`\Leftarrow`) $`E`에 대한 구조적 귀납법을 쓴다. $`E=\square`이면 $`r\to_{\mathrm h}r'`은 정의 27.3 또는 C.1–C.3의 계산 규칙의 사례이다. E-Prop이면 $`f`에 맞는 전파 규칙을 고른다.
5. $`E=E_1\,t_2`이면 귀납가정에서 $`E_1[r]\to E_1[r']`을 얻고, E-App1로 마무리한다. $`E`의 나머지 형태는 바깥 겹에 해당하는 합동 규칙을 쓴다. $`\square`

*표 27.1 (구조 규칙과 평가 문맥의 대조).*

:::table +header
*
  * 측면
  * 구조 규칙 (정의 27.3)
  * 평가 문맥 (정의 27.6)
*
  * 다음 레덱스의 위치
  * 합동 전제들의 사슬로 찾는다
  * 분해 $`t=E[r]`이 직접 준다
*
  * 예외 전파
  * 프레임마다 규칙 하나 (여기서는 7개)
  * 프레임 메타변수를 쓴 규칙 E-Prop 하나
*
  * 구문 추가
  * 합동 규칙과 raise 규칙을 새로 추가
  * $`E`와 $`f`에 생성 규칙을 하나씩 추가
*
  * 전형적인 증명
  * 한 걸음 유도에 대한 귀납법
  * $`E`에 대한 구조적 귀납법과 머리 축약 경우
*
  * 기계적 해석 ([16장](chapter-16/index.html))
  * 암묵적
  * $`E`를 안쪽부터 읽으면 CEK 연속 스택 $`\kappa`
*
  * 제어 연산자 (§27.6)
  * 진술하기 어색하다
  * 자연스럽다: 규칙이 $`E` 자체를 포착할 수 있다
:::

# 예외가 있을 때의 안전성
%%%
tag := "ch27-s4"
%%%

진행 정리([17장](chapter-17/index.html#ch17-s3), [19장](chapter-19/index.html#ch19-s3))는 타입이 있는 닫힌 항이 값이거나 한 걸음 나아간다고 말했다. 예외가 들어오면 이 진술은 거짓이다. $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}`이지만 $`\mathsf{raise}\ 0`은 값도 아니고 나아가지도 않는다. 고친 정리에는 세 번째 결과가 추가된다.

*보조정리 27.8 (raise와 try의 역전).* 임의의 문맥 $`\Gamma`와 타입 $`T`에 대해 다음이 성립한다.

* (a) $`\Gamma\vdash\mathsf{raise}\ t_1:T`이면 $`\Gamma\vdash t_1:T_{\mathsf{exn}}`이다.
* (b) $`\Gamma\vdash\mathsf{try}\ t_1\ \mathsf{with}\ t_2:T`이면 $`\Gamma\vdash t_1:T`이고 $`\Gamma\vdash t_2:T_{\mathsf{exn}}\to T`이다.

*증명.* 결론이 이런 형태인 규칙은 T-Raise와 T-Try뿐이다. 전제를 읽어 내면 된다. $`\square`

새 규칙 가운데 결론이 $`\mathsf{if}`, $`\mathsf{succ}`, 적용 등인 것은 없으므로 [17장](chapter-17/index.html#ch17-s2)과 [19장](chapter-19/index.html#ch19-s2)의 역전 보조정리는 그대로 성립한다.

*보조정리 27.9 (정준형은 변하지 않는다).* [19장, 보조정리 19.7](chapter-19/index.html#ch19-s2)의 정준형 보조정리는 확장된 언어에서도 성립한다.

*증명.* 값은 바뀌지 않았다. T-Raise와 T-Try는 값이 아닌 항만 결론으로 가지므로, 값의 타입 유도는 이전과 같은 규칙으로 끝난다. $`\square`

*정리 27.10 (예외가 있을 때의 진행).* $`\vdash t:T`이면 다음 중 정확히 하나가 성립한다. (i) $`t`는 값이다. (ii) 어떤 값 $`v`에 대해 $`t=\mathsf{raise}\ v`이다. (iii) 어떤 $`t'`에 대해 $`t\to t'`이다.

*정리 27.11 (예외가 있을 때의 보존).* $`\Gamma\vdash t:T`이고 $`t\to t'`이면 $`\Gamma\vdash t':T`이다.

*따름정리 27.12 (안전성).* $`\vdash t:T`이고 $`t\to^*t'`이면 $`t'`은 막히지 않았다. 타입이 있는 닫힌 프로그램이 도달하는 정규형은 모두 타입 $`T`의 값이거나, $`\vdash v:T_{\mathsf{exn}}`인 잡히지 않은 예외 $`\mathsf{raise}\ v`이다.

*증명 전략.* 진행은 [19장](chapter-19/index.html#ch19-s3)과 마찬가지로 $`\vdash t:T`의 유도에 대한 귀납법으로 증명한다. 새로운 점은 모든 귀납가정이 이제 세 가지 결과를 가진다는 것이다. 부분항의 결과가 (ii)이면 언제나 전파 규칙이나 E-TryRaise로 해결된다. 보존은 평가 유도 $`E:t\to t'`에 대한 귀납법으로 증명하며, 귀납 성질은 $`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T)`이다. 각 합동 규칙에서 부분항의 타입에 귀납가정을 적용할 수 있도록 [19장](chapter-19/index.html#ch19-s4)에서와 마찬가지로 양화사 $`\forall\Gamma\,\forall T`를 $`Q(E)` 안에 둔다. 타입의 유일성은 한 번도 쓰지 않으므로 유일성이 깨져도 상관없다.

*정리 27.10의 증명.* 값과 raise는 서로 다른 형태이고 둘 다 나아가지 않으므로([C.8](lambda-card/index.html#lambda-c8)과 정의 27.3) “정확히 하나”가 성립한다. 존재는 $`D:\ \vdash t:T`에 대한 귀납법과 마지막 규칙에 대한 경우 나누기로 보인다.

1. *T-Var.* 문맥이 비어 있으므로 불가능하다.
2. *T-Abs, T-Unit, T-True, T-False, T-Zero.* $`t`는 값이다.
3. *T-If.* $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`이고 $`\vdash t_1:\mathsf{Bool}`이다. $`t_1`에 대한 귀납가정으로 세 경우가 생긴다. $`t_1\to t_1'`이면 E-If를 적용한다. $`t_1=\mathsf{raise}\ v`이면 E-IfRaise를 적용한다. $`t_1`이 값이면 보조정리 27.9에 의해 $`\mathsf{true}` 또는 $`\mathsf{false}`이므로 E-IfTrue 또는 E-IfFalse를 적용한다.
4. *T-Succ, T-Pred, T-IsZero.* 3단계와 같다. raise이면 E-SuccRaise, E-PredRaise, E-IsZeroRaise를 쓰고, 값이면 보조정리 27.9의 수 값 절을 쓴다.
5. *T-App.* $`t=t_1\,t_2`이고 $`\vdash t_1:U\to T`, $`\vdash t_2:U`이다. $`t_1`이 나아가면 E-App1을 적용한다. $`t_1=\mathsf{raise}\ v`이면 E-AppRaise1을 적용한다. $`t_1`이 값이면 $`t_2`를 본다. $`t_2`가 나아가면 E-App2, $`t_2=\mathsf{raise}\ v`이면 E-AppRaise2를 적용한다. $`t_2`가 값이면 보조정리 27.9에 의해 $`t_1=\lambda x{:}U.t_{12}`이므로 E-AppAbs를 적용한다.
6. *T-Raise.* $`t=\mathsf{raise}\ t_1`이고 $`\vdash t_1:T_{\mathsf{exn}}`이다. $`t_1`이 나아가면 E-Raise를 적용한다. $`t_1`이 값이면 $`t`는 (ii)의 형태이다. $`t_1=\mathsf{raise}\ v`이면 E-RaiseRaise를 적용한다.
7. *T-Try.* $`t=\mathsf{try}\ t_1\ \mathsf{with}\ t_2`이다. $`t_1`이 나아가면 E-Try, $`t_1`이 값이면 E-TryV, $`t_1=\mathsf{raise}\ v`이면 E-TryRaise를 적용한다. $`\square`

*정리 27.11의 증명.* 기존 경우는 [19장](chapter-19/index.html#ch19-s4)의 경우와 같다. 여기에는 [18장](chapter-18/index.html)의 약화 보조정리와 치환 보조정리(보조정리 18.9와 정리 18.11)를 두 새 형태로 확장한 것이 필요하다(연습문제 27.4). raise와 try는 아무것도 묶지 않으므로 이 확장은 곧바로 된다. 새 경우를 한 걸음에 쓰인 규칙별로 정리하면 다음과 같다.

1. *E-AppRaise1.* $`\Gamma\vdash(\mathsf{raise}\ v_{11})\,t_2:T`이다. 적용의 역전([19장, 보조정리 19.6](chapter-19/index.html#ch19-s2))에 의해 어떤 $`U`에 대해 $`\Gamma\vdash\mathsf{raise}\ v_{11}:U\to T`이다. 보조정리 27.8(a)에 의해 $`\Gamma\vdash v_{11}:T_{\mathsf{exn}}`이다. 그러면 $`U\to T` 대신 목표 타입 $`T`를 골라 T-Raise를 적용하여 $`\Gamma\vdash\mathsf{raise}\ v_{11}:T`를 얻는다.
2. *E-AppRaise2, E-IfRaise, E-SuccRaise, E-PredRaise, E-IsZeroRaise, E-RaiseRaise.* 같은 방식이다. 바깥 규칙을 역전해 안쪽 $`\mathsf{raise}\ v`의 타입을 찾고, 보조정리 27.8(a)로 $`\Gamma\vdash v:T_{\mathsf{exn}}`을 얻은 뒤, 목표 타입 $`T`에서 T-Raise를 적용한다.
3. *E-Raise, E-Try.* 보조정리 27.8에 의해 부분항 $`t_1`의 타입은 $`T_{\mathsf{exn}}`(E-Try이면 $`T`)이다. 귀납가정에 의해 $`t_1'`도 같은 타입을 가진다. 다시 T-Raise(E-Try이면 T-Try)를 적용한다.
4. *E-TryV.* 보조정리 27.8(b)에 의해 $`\Gamma\vdash v_1:T`이다.
5. *E-TryRaise.* $`\Gamma\vdash\mathsf{try}\ (\mathsf{raise}\ v_{11})\ \mathsf{with}\ t_2:T`이다. 보조정리 27.8(b)에 의해 $`\Gamma\vdash\mathsf{raise}\ v_{11}:T`이고 $`\Gamma\vdash t_2:T_{\mathsf{exn}}\to T`이다. 보조정리 27.8(a)에 의해 $`\Gamma\vdash v_{11}:T_{\mathsf{exn}}`이다. 그러면 T-App으로 $`\Gamma\vdash t_2\,v_{11}:T`를 얻는다. $`\square`

*따름정리 27.12의 증명.* 걸음 수에 대한 귀납법을 쓴다. 정리 27.11이 경로를 따라 타입 $`T`를 유지하고, 정리 27.10이 마지막 항을 분류한다. (ii)의 경우 보조정리 27.8(a)가 $`v`의 타입 $`T_{\mathsf{exn}}`을 준다. $`\square`

보조정리 27.9, 정리 27.10–27.11, 따름정리 27.12를 합친 것이 안전성 표([C.8](lambda-card/index.html#lambda-c8))의 *9행 · 예외 · 27장*이며, 여기서 진행은 잡히지 않은 예외 $`\mathsf{raise}\ v`라는 세 번째 결과를 얻는다.

# 연속과 CPS 변환
%%%
tag := "ch27-s5"
%%%

*정의 27.13 (연속).* $`t=E[r]`을 평가 문맥 $`E` 안에 레덱스 $`r`을 가진 닫힌 항이라 하자. $`t` 안에서 $`r`의 *연속*은 문맥 $`E`를, $`r`의 값을 받아 계산을 마무리하는 함수 $`v\mapsto E[v]`로 본 것이다. [16장](chapter-16/index.html#ch16-s5)에서 같은 대상은 CEK 상태의 연속 스택 $`\kappa`였다. $`\kappa`는 $`E`의 프레임들을 가장 안쪽부터 바깥쪽 순서로 나열한다.

예외는 자신의 연속 _일부를 버린다_. E-Prop은 가장 가까운 처리기까지의 프레임을 제거한다. CPS 변환은 반대 방향으로 간다. 연속을 _평범한 인자_로 만들어, 모든 함수가 자신의 연속 $`k`를 받고 결과를 반환하는 대신 그 결과로 $`k`를 호출하게 한다.

*예 27.14 (손으로 해 보기).* 직접 스타일에서 $`\mathsf{succ}\ (f\,0)`은 $`f\,0`의 결과를 프레임 $`\mathsf{succ}\ \square`에 돌려준다. CPS에서는 $`f`가 인자를 하나 더 받으며 $`f'\,0\,(\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n))`으로 호출된다. 여기서 $`k`는 식 전체의 연속이다. 프레임 $`\mathsf{succ}\ \square`가 람다 추상 $`\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n)`이 된 것이다.

변환은 예외가 없는 단편으로 제한한다. 이 단편의 기본 타입은 $`\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}`이고, 상수 $`c\in\{\mathsf{true},\mathsf{false},0,\mathsf{unit}\}`, 변수, 람다 추상, 적용, $`\mathsf{if}`로 이루어진다. $`\mathsf{succ}`와 예외는 연습문제 27.5–27.6에서 추가한다. *답 타입* $`\mathsf{Ans}`를 하나 고정하며, 어떤 타입이어도 좋다. 예에서는 $`\mathsf{Ans}=\mathsf{Nat}`으로 둔다.

*정의 27.15 (타입과 문맥의 CPS 변환).*

$$`\overline{B}=B\ \ (B\in\{\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}\})\qquad\overline{T_1\to T_2}=\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}`

$`\overline{\Gamma}`는 $`\Gamma`의 모든 바인딩에 막대를 씌운 것이다. 이제 함수는 인자와 결과를 받을 연속을 함께 받고, 답을 돌려준다.

_새 변수 규약._ 변환은 새 변수 $`k,f,a,b`를 도입한다. 이 장에서 *새* 변수라 함은 다음 두 가지를 뜻한다. (1) 그 변수는 원본 항 어디에도 나타나지 않으며, 모든 부분항의 변환을 포함한 변환 생성 전체에서 다른 곳에 쓰인 적이 없다. (2) 각 절에서, 서로 다른 직속 부분항의 변환이 생성한 변수 집합들은 쌍마다 서로소이고, 그 절 자체에서 생성한 변수들과도 서로소이다. 이 조건은 알파 동치에 필요한 것보다 강하며, 덕분에 아래 증명의 모든 문맥 확장 $`\overline{\Gamma},k{:}\cdots`은 이름을 바꾸지 않고도 올바르게 형성된다.

*정의 27.16 (Plotkin식 값 호출 CPS 변환).* 변환은 타입 유도 $`\Gamma\vdash t:T`에 대한 재귀로 정의하며, 타입 표기는 유도에서 읽어 낸다. 값 변환 $`\Psi`는 변수, 상수, 람다 추상에 대해 정의한다.

$$`\Psi(x)=x\qquad\Psi(c)=c\qquad\Psi(\lambda x{:}T_1.t)=\lambda x{:}\overline{T_1}.\,\mathcal C[t]`

항 변환 $`\mathcal C`는 다음과 같다($`k,f,a,b`는 새 변수).

$$`\begin{aligned}
\mathcal C[w]&=\lambda k{:}\overline{T}\to\mathsf{Ans}.\ k\,\Psi(w)&&(w\text{ a variable, constant or abstraction of type }T)\\
\mathcal C[t_1\,t_2]&=\lambda k{:}\overline{T}\to\mathsf{Ans}.\ \mathcal C[t_1]\,(\lambda f{:}\overline{T_{11}\to T}.\ \mathcal C[t_2]\,(\lambda a{:}\overline{T_{11}}.\ f\,a\,k))\\
\mathcal C[\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3]&=\lambda k{:}\overline{T}\to\mathsf{Ans}.\ \mathcal C[t_1]\,(\lambda b{:}\mathsf{Bool}.\ \mathsf{if}\ b\ \mathsf{then}\ \mathcal C[t_2]\,k\ \mathsf{else}\ \mathcal C[t_3]\,k)
\end{aligned}`

적용 절의 $`T_{11}`은 T-App 사례의 인자 타입이다. 이 단편에서는 타입이 유일하므로(TAPL §9.3) $`\mathcal C[t]`는 $`t`와 $`\Gamma`에만 의존한다.

*보조정리 27.17 (자유 변수).* $`\mathrm{FV}(\mathcal C[t])=\mathrm{FV}(t)`이고 $`\mathrm{FV}(\Psi(w))=\mathrm{FV}(w)`이다.

*증명.* 동시 구조적 귀납법을 쓴다. 생성된 변수는 모두 도입되는 자리에서 묶이며, 새 변수 규약에 의해 원본 변수와 겹치지 않는다. $`\square`

*정리 27.18 (CPS는 타입을 보존한다).* 이 단편의 모든 유도 $`\Gamma\vdash t:T`에 대해 다음이 성립한다.

* (a) $`t`가 변수, 상수, 람다 추상이면 $`\overline{\Gamma}\vdash\Psi(t):\overline{T}`이다.
* (b) $`\overline{\Gamma}\vdash\mathcal C[t]:(\overline{T}\to\mathsf{Ans})\to\mathsf{Ans}`이다.

*증명 전략.* $`\Gamma\vdash t:T`의 유도에 대한 귀납법으로 (a)와 (b)를 함께 증명한다. 람다 추상에서 (a)를 보이려면 본체에 대한 (b)가 필요하다. 반대로 값에서 (b)를 보이려면 (a)가 필요하다. 각 경우에 T-Abs와 T-App으로 목표 유도를 쌓고 타입이 맞는지 확인한다. 이때 필요한 구조적 성질은 새 변수에 대한 약화([18장, 보조정리 18.9](chapter-18/index.html#ch18-s2))와 보조정리 27.17뿐이다.

*증명.*

1. *(a) T-Var.* $`x{:}T\in\Gamma`이면 $`x{:}\overline{T}\in\overline{\Gamma}`이므로 T-Var를 적용한다.
2. *(a) 상수.* $`\overline{B}=B`이므로 같은 공리를 적용한다.
3. *(a) T-Abs.* $`\Gamma,x{:}T_1\vdash t:T_2`에서 귀납가정 (b)로 $`\overline{\Gamma},x{:}\overline{T_1}\vdash\mathcal C[t]:(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}`를 얻는다. T-Abs로 타입 $`\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}=\overline{T_1\to T_2}`를 얻는다.
4. *값 형태 $`w`에 대한 (b).* $`\Delta=\overline{\Gamma},k{:}\overline{T}\to\mathsf{Ans}`라 하자. $`k`가 새 변수이므로 이 문맥은 올바르게 형성된다. (a)와 약화(보조정리 18.9)로 $`\Delta\vdash\Psi(w):\overline{T}`이다. T-App으로 $`\Delta\vdash k\,\Psi(w):\mathsf{Ans}`를 얻고, T-Abs로 마무리한다.
5. *(b) T-App.* $`\Gamma\vdash t_1:T_{11}\to T`이고 $`\Gamma\vdash t_2:T_{11}`이다. $`\Delta_1=\overline{\Gamma},k{:}\overline{T}\to\mathsf{Ans}`, $`\Delta_2=\Delta_1,f{:}\overline{T_{11}\to T}`, $`\Delta_3=\Delta_2,a{:}\overline{T_{11}}`이라 두자. $`k,f,a`가 새 변수이고 서로 다르므로 세 문맥은 모두 올바르게 형성된다. $`\overline{T_{11}\to T}=\overline{T_{11}}\to(\overline{T}\to\mathsf{Ans})\to\mathsf{Ans}`이므로 T-App을 두 번 써서 $`\Delta_3\vdash f\,a\,k:\mathsf{Ans}`를 얻는다.
6. $`a`를 추상화해 $`\Delta_2\vdash\lambda a{:}\overline{T_{11}}.\,f\,a\,k:\overline{T_{11}}\to\mathsf{Ans}`를 얻는다. $`t_2`에 대한 귀납가정으로 $`\overline{\Gamma}\vdash\mathcal C[t_2]:(\overline{T_{11}}\to\mathsf{Ans})\to\mathsf{Ans}`이고, 먼저 $`k`에 대해 다음으로 $`f`에 대해 약화(보조정리 18.9)를 적용하면 $`\Delta_2\vdash\mathcal C[t_2]:(\overline{T_{11}}\to\mathsf{Ans})\to\mathsf{Ans}`를 얻는다. 그러면 T-App으로 $`\Delta_2\vdash\mathcal C[t_2]\,(\lambda a{:}\overline{T_{11}}.\,f\,a\,k):\mathsf{Ans}`이다.
7. $`f`를 추상화해 $`\Delta_1\vdash\lambda f{:}\overline{T_{11}\to T}.\,\mathcal C[t_2]\,(\lambda a{:}\overline{T_{11}}.\,f\,a\,k):\overline{T_{11}\to T}\to\mathsf{Ans}`를 얻는다. $`t_1`에 대한 귀납가정과 $`k`에 대한 약화로 $`\Delta_1\vdash\mathcal C[t_1]:(\overline{T_{11}\to T}\to\mathsf{Ans})\to\mathsf{Ans}`이다. T-App으로 타입 $`\mathsf{Ans}`를 얻고, $`k`를 추상화해 마무리한다.
8. *(b) T-If.* $`\Delta_1,b{:}\mathsf{Bool}` 아래에서 $`t_2`와 $`t_3`에 대한 귀납가정을 $`k`와 $`b`로 약화하고 T-App을 적용하면 각 $`i\in\{2,3\}`에 대해 $`\Delta_1,b{:}\mathsf{Bool}\vdash\mathcal C[t_i]\,k:\mathsf{Ans}`를 얻는다. T-If로 $`\mathsf{Ans}`를 얻고, $`b`를 추상화한 뒤 ($`\overline{\mathsf{Bool}}=\mathsf{Bool}`을 써서 $`k`로 약화한) $`\mathcal C[t_1]`을 적용하고 $`k`를 추상화하면 7단계와 같이 마무리된다. $`\square`

*예 27.19 (관리 단계).* $`V=\Psi(\lambda x{:}\mathsf{Nat}.x)=\lambda x{:}\mathsf{Nat}.\lambda k_2{:}\mathsf{Nat}\to\mathsf{Nat}.\,k_2\,x`, $`\mathit{id}=\lambda y{:}\mathsf{Nat}.y`라 하자. 직접 스타일에서 $`(\lambda x{:}\mathsf{Nat}.x)\,0\to 0`은 한 걸음이다. CPS에서는 새 연속 변수를 $`k_0,k_1,k_3`으로 적으면(읽기 편하도록 타입 표기는 생략), $`\mathcal C[(\lambda x{:}\mathsf{Nat}.x)\,0]\,\mathit{id}`가 여덟 걸음 만에 $`0`에 도달한다.

$$`\begin{aligned}
&\bigl(\lambda k_0.\,(\lambda k_1.\,k_1\,V)\,(\lambda f.\,(\lambda k_3.\,k_3\,0)\,(\lambda a.\,f\,a\,k_0))\bigr)\,\mathit{id}\\
\to\ &(\lambda k_1.\,k_1\,V)\,(\lambda f.\,(\lambda k_3.\,k_3\,0)\,(\lambda a.\,f\,a\,\mathit{id}))\\
\to\ &(\lambda f.\,(\lambda k_3.\,k_3\,0)\,(\lambda a.\,f\,a\,\mathit{id}))\,V\\
\to\ &(\lambda k_3.\,k_3\,0)\,(\lambda a.\,V\,a\,\mathit{id})\\
\to\ &(\lambda a.\,V\,a\,\mathit{id})\,0\\
\to\ &V\,0\,\mathit{id}\\
\to\ &(\lambda k_2.\,k_2\,0)\,\mathit{id}\\
\to\ &\mathit{id}\,0\\
\to\ &0.
\end{aligned}`

원본 레덱스에 대응하는 것은 (E-App1 아래의) 여섯째 걸음 $`V\,0\to\lambda k_2.k_2\,0`뿐이다. 나머지 일곱 걸음은 값을 연속으로 옮기기만 하는 *관리* 단계이다. $`k_0,k_1,k_2,k_3`에 붙은 첨자는 새 변수 규약이 실제로 작동하는 모습을 보여 준다.

*정리 27.20 (모의; Plotkin 1975; 진술만).* $`\vdash t:\mathsf{Nat}`인 단편의 닫힌 항 $`t`와 $`\mathsf{Ans}=\mathsf{Nat}`, 그리고 모든 수 값 $`nv`에 대해, $`t\to^*nv`일 때 그리고 오직 그 때에만 $`\mathcal C[t]\,(\lambda y{:}\mathsf{Nat}.y)\to^*nv`이다. 더 나아가 CPS 프로그램은 이름 호출에서도 같은 답을 낸다. 평가 순서가 전략이 아니라 프로그램 텍스트로 정해지기 때문이다.

이 장에서는 정리 27.20을 증명하지 않는다. 표준 증명은 관리 레덱스를 무시하고 원본의 각 단계를 목표의 비어 있지 않은 단계열에 대응시킨다. 해답과 더 읽을거리를 참고하라.

*표 27.2 (직접 스타일과 CPS의 대조).*

:::table +header
*
  * 측면
  * 직접 스타일
  * CPS (연속 전달 스타일)
*
  * 남은 계산이 있는 곳
  * 암묵적: 평가 문맥 $`E` / CEK 스택 $`\kappa`
  * 명시적 인자 $`k:\overline{T}\to\mathsf{Ans}`
*
  * 함수 타입
  * $`T_1\to T_2`
  * $`\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to\mathsf{Ans}`
*
  * 반환
  * 값이 레덱스를 대체한다
  * $`k\,v`를 호출한다
*
  * 호출
  * 중첩되며 스택이 필요하다
  * 모든 호출이 꼬리 호출이다
*
  * 평가 순서
  * 전략이 정한다 (여기서는 값 호출)
  * 텍스트가 정한다. 값 호출과 이름 호출이 일치한다 (정리 27.20)
*
  * 중간 결과
  * 이름이 없다
  * 묶인 변수($`f,a,b`)로 이름이 붙는다
*
  * 비용
  * 레덱스마다 한 걸음
  * 관리 단계가 추가된다 (예 27.19)
*
  * 제어 연산자
  * $`E` 위에 새 규칙이 필요하다
  * $`k`를 이용해 정의할 수 있다 (§27.6)
:::

*표 27.3 (예외와 일급 연속의 대조).*

:::table +header
*
  * 측면
  * 예외 (§27.2)
  * `call/cc` (§27.6)
*
  * 문맥에 미치는 효과
  * 가장 가까운 처리기까지 프레임을 버린다
  * 문맥 전체를 값으로 복사한다
*
  * 방향
  * 바깥으로 탈출만 가능하다
  * 이미 떠난 문맥으로 다시 들어갈 수 있다
*
  * 타입
  * T-Raise: 결과 타입이 임의이다
  * Peirce 법칙 $`((A\to B)\to A)\to A`
*
  * CPS 상
  * 두 번째(처리기) 연속
  * 연속이 여러 번 쓰인다
:::

# call/cc 맛보기
%%%
tag := "ch27-s6"
%%%

CPS에서 $`k`는 평범한 변수이므로 프로그램이 이를 저장할 수 있다. 연산자 $`\mathsf{callcc}`는 현재 연속을 자신의 인자에 넘겨준다. 여기서는 CPS 변환을 통해서만 정의한다.

$$`\mathcal C[\mathsf{callcc}\ t]=\lambda k{:}\overline{A}\to\mathsf{Ans}.\ \mathcal C[t]\,(\lambda f{:}\overline{(A\to B)\to A}.\ f\,(\lambda a{:}\overline{A}.\lambda k'{:}\overline{B}\to\mathsf{Ans}.\,k\,a)\,k)`

구체화된 연속 $`\lambda a{:}\overline{A}.\lambda k'{:}\overline{B}\to\mathsf{Ans}.\,k\,a`는 자기 연속 $`k'`을 무시하고 $`k`로 되돌아간다. $`\overline{\Gamma},k{:}\overline{A}\to\mathsf{Ans},a{:}\overline{A},k'{:}\overline{B}\to\mathsf{Ans}` 아래에서 T-App이 $`k\,a:\mathsf{Ans}`를 주므로, T-Abs를 두 번 적용하면 이 구체화된 연속은 _모든_ $`B`에 대해 타입 $`\overline{A}\to(\overline{B}\to\mathsf{Ans})\to\mathsf{Ans}=\overline{A\to B}`를 가진다. 정리 27.18의 5단계를 따라가면, $`\Gamma\vdash t:(A\to B)\to A`일 때 변환된 항 $`\mathcal C[\mathsf{callcc}\ t]`는 $`(\overline{A}\to\mathsf{Ans})\to\mathsf{Ans}` 타입을 가지며, 이는 $`\Gamma\vdash\mathsf{callcc}\ t:A`에 대응한다. 커리–하워드 대응([20장](chapter-20/index.html#ch20-s4))으로 읽으면 이 타입 $`((A\to B)\to A)\to A`는 Peirce 법칙이며, 이는 직관주의적으로 증명할 수 없다. 즉 제어 연산자는 고전 논리에 대응한다(Griffin 1990). 여기서 멈춘다. 평가 문맥 위의 `callcc` 축약 규칙과, 그것이 타입 및 상태와 상호작용하는 방식은 이 책의 범위를 넘는다.

# 범위, 반례, 다음으로 가는 다리
%%%
tag := "ch27-s7"
%%%

* *타입의 유일성이 깨진다.* $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}`이고 $`\vdash\mathsf{raise}\ 0:\mathsf{Bool}`이다. [22장](chapter-22/index.html)의 타입 검사기는 기대 타입을 입력으로 받거나, raise의 결과에 새 타입 변수를 배정해야 한다(연습문제 27.2). §27.4의 증명은 유일성을 한 번도 쓰지 않았다.
* *예전 형태의 진행 정리는 거짓이다.* 닫힌 항 $`\mathsf{raise}\ 0`은 타입이 있는 정규형이지만 값이 아니다. 정리 27.10에는 결과 (ii)가 필요하다.
* *타입이 잘못된 처리기.* $`\mathsf{try}\ \mathsf{true}\ \mathsf{with}\ \lambda e{:}\mathsf{Nat}.0`은 처리기의 결과 타입 Nat이 Bool과 다르므로 T-Try가 거부한다. 이를 받아들인다면 본체는 Bool을 돌려주고 raise는 Nat을 돌려주게 되어, E-TryRaise에서 보존이 깨진다.
* *예외 타입은 전역적이다.* 모든 raise가 $`T_{\mathsf{exn}}`을 공유한다. ML의 확장 가능한 타입 `exn`이나 Java의 검사 예외를 다루려면 더 많은 장치가 필요하다(해답과 더 읽을거리 참고).
* *CPS는 여기서 예외 없는 값 호출 단편에 대해서만 정의했다.* 이름 호출 CPS는 다른 절을 쓴다.
* *28장으로의 다리.* $`\mathcal C[t]`에서 각 연속 변수 $`k`는 모든 가지에서 정확히 한 번 쓰인다(if 절에서는 각 가지에서 한 번씩). `callcc`는 $`k`를 복제한다. [28장](chapter-28/index.html)은 “정확히 한 번 쓰인다”를 타입 규율로 바꾸며, 연속의 선형성은 그 동기가 되는 예 가운데 하나이다.
* *29장으로의 다리.* 따름정리 27.12는 “타입이 있는 프로그램은 잘못되지 않는다”라는 표어를 바꾼다. 이제 프로그램은 잡히지 않은 예외로 끝날 수도 있다. [29장](chapter-29/index.html)은 2부의 각 확장이 어떤 결과와 전제를 추가하는지 모아 정리한다.

## 상태와 예외의 효과 합성
%%%
tag := "ch27-s7-effects"
%%%

참조 셀 `r`에 처음에는 `0`이 들어 있다. [25장](chapter-25/index.html)의 참조와 이 장의 예외를 함께 쓴다고 가정하자. 다음 의사 코드에서 처리기는 어떤 값을 읽을까?

```
try   r := 1
      raise 7
with  λe. !r
```

[7장](chapter-07/index.html#ch07-s2)의 순차 실행을 떠올려 보자. 첫 계산이 발산하면 $`\bot`이 그대로 전파되고 다음 계산은 시작하지 않는다. 예외가 있을 때도 정상적으로 돌아와야 다음 계산에 값과 상태를 넘긴다. 예외가 나면 곧장 처리기로 건너뛴다. 이때 어떤 상태를 넘길까?

$`S`는 상태의 집합, $`A`는 반환값의 집합, $`E`는 예외의 집합으로 두자. 종료하는 계산에 대해 두 상태 변환기를 비교하자. 발산까지 나타내려면 각각의 출력 타입 전체에 $`\bot`을 추가하면 된다.

* $`S\to (A+E)\times S`. 어느 쪽 결과든 상태가 따라온다. 셀 하나가 상태의 전부라면 본체의 결과는 $`(\mathsf{inr}\ 7,1)`이다. 일반적인 가변 참조를 쓸 때처럼 처리기는 `1`을 읽는다.
* $`S\to (A\times S)+E`. 성공한 결과에만 상태가 따라온다. 본체의 결과는 $`\mathsf{inr}\ 7`이다. 트랜잭션 방식의 처리기는 진입할 때 상태를 저장해 두었다가 실패하면 그 상태로 되돌아간다. 따라서 `0`을 읽는다. 예외만으로는 셀을 복원할 수 없다.

상태를 합 타입 바깥에 두는지 안에 두는지에 따라 처리기가 관찰할 수 있는 결과가 달라진다. [37장](chapter-37/index.html#ch37-s7)에서 처리기가 효과를 일으키는 연산에 의미를 부여하는 방식을 살펴볼 때 이 질문을 다시 떠올려 보자.

# 연습문제
%%%
tag := "ch27-ex"
number := false
%%%

*27.1.* (★) $`\mathsf{try}\ (\mathsf{if}\ \mathsf{iszero}\ (\mathsf{raise}\ 0)\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\ \mathsf{with}\ \lambda e{:}\mathsf{Nat}.\mathsf{succ}\ (\mathsf{succ}\ e)`를 평가하라. 쓰인 규칙을 모두 밝히고, 각 단계의 문맥 $`E`와 프레임 $`f`도 정의 27.6의 형태로 제시하라. _힌트:_ E-IsZeroRaise, E-IfRaise, E-TryRaise 순서이며, 답은 $`\mathsf{succ}\ (\mathsf{succ}\ 0)`이다.

*27.2.* (★) $`\vdash\mathsf{raise}\ 0:\mathsf{Nat}`과 $`\vdash\mathsf{raise}\ 0:\mathsf{Bool}`의 유도를 제시하라. 그런 다음 [22장](chapter-22/index.html#ch22-s2)의 제약 생성을 raise에 맞게 고쳐라. _힌트:_ raise에는 §27.5의 의미에서 새로운 타입 변수를 부여한다.

*27.3.* (★★) E-Raise와 E-Try를 포함하여 보조정리 27.7의 모든 경우를 빠짐없이 써라. _힌트:_ 먼저 $`E[t]`를 $`E`에 대한 구조적 재귀로 정의하라.

*27.4.* (★★) [18장](chapter-18/index.html)의 약화 보조정리와 치환 보조정리를 raise와 try로 확장하라. 그런 다음 $`T_{\mathsf{exn}}`이 [26장](chapter-26/index.html)의 $`\lambda X`가 묶는 타입 변수를 언급할 수 있다면 보존에서 무엇이 잘못되는지 설명하라. _힌트:_ 예외 값은 자기 타입 변수의 유효 범위를 벗어날 수 있다.

*27.5.* (★★) $`\mathcal C[\mathsf{succ}\ t]`를 정의하고, 정리 27.18의 해당 경우를 증명하라. _힌트:_ $`\lambda k.\,\mathcal C[t]\,(\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n))`.

*27.6.* (★★★) 기저 예외 타입 $`T_{\mathsf{exn}}`(예컨대 $`\mathsf{Nat}`이나 $`\mathsf{Bool}`—그러면 $`\overline{T_{\mathsf{exn}}}=T_{\mathsf{exn}}`이 되어 아래 화살표 절이 재귀 타입 없이 잘 정의된다)에 대해 _이중 연속(double-barrelled)_ CPS를 설계하라. 타입 $`T`의 각 항은 정상 연속 $`k:\overline{T}\to\mathsf{Ans}`와 처리기 연속 $`h:T_{\mathsf{exn}}\to\mathsf{Ans}`를 받으며, $`\overline{T_1\to T_2}=\overline{T_1}\to(\overline{T_2}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`이다. raise와 try의 절을 제시하고 타입 보존을 증명하라. _힌트:_ raise는 $`h`를 호출한다. try는 이전 $`k`와 $`h`로 변환된 처리기를 호출하는 새 $`h`를 설치한다.

*27.7.* (★★) [15장](chapter-15/index.html#ch15-s3)의 결정성 정리를 확장하여, 정의 27.3의 한 걸음 관계가 결정적임을 증명하라. _힌트:_ 까다로운 경우는 값이나 raise가 raise와 나란히 있는 경우이다. 예컨대 E-AppRaise1과 E-App1을 비교하라.

*27.8.* (★★) 정의 27.16이 도입하는 모든 $`k`가 $`\mathcal C[t]`의 각 가지에서 정확히 한 번 나타남을 $`t`에 대한 구조적 귀납법으로 증명하라. §27.6의 `callcc` 절이 이 성질을 어긴다는 것도 보여라. _힌트:_ $`\lambda a.\lambda k'.k\,a`와 $`f\,(\cdots)\,k`에서 $`k`의 출현 횟수를 세어라.

::::proofExercise
(a) 각 부분항에서 귀납가정의 세 결과를 모두 확인하면서 정리 27.10(예외가 있을 때의 진행)의 T-App, T-Raise, T-Try 경우를 증명하라. (b) 정리 27.11의 1, 4, 5단계(E-AppRaise1, E-TryV, E-TryRaise)를 증명하고 E-AppRaise1이 왜 T-Raise로 결과 타입을 새로 골라야 하는지 설명하라. (c) 약화 단계마다 문맥을 명시하면서 정리 27.18의 T-App 경우(5–7단계)를 증명하라.

:::disclosure
증명 개요

정리 27.10: T-App에서는 $`t_1`을 나누고(걸음 → E-App1, raise → E-AppRaise1, 값 → $`t_2`를 E-App2, E-AppRaise2, 또는 정준형 + E-AppAbs로 나눈다). 정리 27.11: E-AppRaise1은 T-App을 역전해 $`\mathsf{raise}\ v_{11}:U\to T`를 얻고, 보조정리 27.8(a)로 $`v_{11}:T_{\mathsf{exn}}`을 뽑은 뒤 T-Raise로 $`\mathsf{raise}\ v_{11}`의 타입을 $`T`로 다시 매긴다. 정리 27.18: 새 변수 규약으로 모든 확장이 잘 정의됨을 확인한 뒤, 보조정리 18.9를 두 번 써서 $`\mathcal C[t_2]`를 $`\overline{\Gamma}`에서 $`\overline{\Gamma},k,f`로 약화하고 보조정리 18.9를 한 번 써서 $`\mathcal C[t_1]`을 $`\overline{\Gamma},k`로 약화한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch27-seminar"
number := false
%%%

*정의 · 10분.* 칠판에 정의 27.1, 27.4, 27.5를 적고, 예 27.2를 구조 규칙(정의 27.3)과 평가 문맥(정의 27.6) 두 방식으로 모두 따라간다.

*공동 증명 · 30분.* 정리 27.10의 T-App, T-Raise, T-Try 경우와 정리 27.11의 E-AppRaise1, E-TryRaise 경우를 증명한다. 이어서 정의 27.16과 정리 27.18의 5–7단계(CPS 타입 보존의 T-App 경우)를 밟는다.

*증명 검토 · 20분.* 예 27.19를 따라가며 원본 레덱스와 관리 단계를 구분하고, 표 27.2와 표 27.3을 비교한 뒤 연습문제 27.8을 28장으로 가는 다리로 논의한다. 보조정리 27.7과 정리 27.10–27.11의 나머지 경우는 독학으로 읽는다.

*진행자 힌트.* 타입의 유일성이 깨지는데도 정리 27.11이 왜 여전히 성립하는지 물어보라. 사실 E-AppRaise1은 T-Raise가 결론 타입 $`T`에 대해 다형적인 덕분에 오히려 쉽게 성립한다.

# 해답과 더 읽을거리
%%%
tag := "ch27-sol"
number := false
%%%

*27.1.* $`h=\lambda e{:}\mathsf{Nat}.\mathsf{succ}\ (\mathsf{succ}\ e)`라 하자. 1단계: E-If와 E-Try 아래의 E-IsZeroRaise($`E=\mathsf{try}\ (\mathsf{if}\ \square\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\ \mathsf{with}\ h`, $`f=\mathsf{iszero}\ \square`)가 $`\mathsf{try}\ (\mathsf{if}\ \mathsf{raise}\ 0\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\ \mathsf{with}\ h`를 준다. 2단계: E-Try 아래의 E-IfRaise($`E=\mathsf{try}\ \square\ \mathsf{with}\ h`, $`f=\mathsf{if}\ \square\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`)가 $`\mathsf{try}\ (\mathsf{raise}\ 0)\ \mathsf{with}\ h`를 준다. 3단계: E-TryRaise($`E=\square`)가 $`h\,0`을 준다. 4단계: E-AppAbs($`E=\square`)가 $`\mathsf{succ}\ (\mathsf{succ}\ 0)`을 준다.

*27.2.* 두 유도 모두 T-Zero로 $`\vdash 0:\mathsf{Nat}`($`T_{\mathsf{exn}}=\mathsf{Nat}`)을 유도한 뒤, 각각 $`T=\mathsf{Nat}`과 $`T=\mathsf{Bool}`로 T-Raise를 적용한다. 제약 타입 판단에서는 $`\textsf{CT-Raise}`를 추가한다: $`\Gamma\vdash t_1:T_1\mid_{\mathcal X}C`와 새 타입 변수 $`X`로부터 $`\Gamma\vdash\mathsf{raise}\ t_1:X\mid_{\mathcal X\cup\{X\}}C\cup\{T_1=T_{\mathsf{exn}}\}`을 결론짓는다.

*27.3.* $`E[t]`를 $`E`에 대한 구조적 재귀로 정의한다: $`\square[t]=t`, $`(E_1\,t_2)[t]=(E_1[t])\,t_2`, $`(v_1\,E_2)[t]=v_1\,(E_2[t])`, $`(\mathsf{raise}\ E_1)[t]=\mathsf{raise}\ (E_1[t])`, $`(\mathsf{try}\ E_1\ \mathsf{with}\ t_2)[t]=\mathsf{try}\ (E_1[t])\ \mathsf{with}\ t_2`이고 $`\mathsf{if}`, $`\mathsf{succ}`, $`\mathsf{pred}`, $`\mathsf{iszero}`도 마찬가지이다. ($`\Rightarrow`)에서 E-Raise는 $`E_1`을 $`\mathsf{raise}\ E_1`로, E-Try는 $`E_1`을 $`\mathsf{try}\ E_1\ \mathsf{with}\ t_2`로 감싼다. ($`\Leftarrow`)에서는 $`E`에 대한 구조적 귀납법으로 $`\mathsf{raise}\ E_1`에는 E-Raise를, $`\mathsf{try}\ E_1\ \mathsf{with}\ t_2`에는 E-Try를 적용한다.

*27.4.* 약화(보조정리 18.9)와 치환(정리 18.11) 모두에서 `raise`와 `try`는 변수를 묶지 않으므로, T-Raise와 T-Try 경우는 직속 부분항에 귀납가정을 바로 적용하고 규칙을 다시 적용하면 된다. $`T_{\mathsf{exn}}`이 $`\lambda X`(또는 존재 패키지)가 묶는 타입 변수 $`X`를 언급할 수 있다면, 타입 $`X`의 값을 $`X`의 유효 범위 밖으로 던졌을 때 바깥 문맥에서 더는 올바르게 형성되지 않는 타입의 값이 생겨 보존이 깨진다([26장, 정리 26.9](chapter-26/index.html#ch26-s3)의 유출 클라이언트와 같다).

*27.5.* 새 변수 $`k,n`으로 $`\mathcal C[\mathsf{succ}\ t]=\lambda k{:}\mathsf{Nat}\to\mathsf{Ans}.\,\mathcal C[t]\,(\lambda n{:}\mathsf{Nat}.\,k\,(\mathsf{succ}\ n))`이라 정의한다. $`\overline{\Gamma},k{:}\mathsf{Nat}\to\mathsf{Ans},n{:}\mathsf{Nat}` 아래에서 T-Succ로 $`\mathsf{succ}\ n:\mathsf{Nat}`, T-App으로 $`k\,(\mathsf{succ}\ n):\mathsf{Ans}`, T-Abs로 $`\lambda n.\,k\,(\mathsf{succ}\ n):\mathsf{Nat}\to\mathsf{Ans}`를 얻는다. 귀납가정 $`\overline{\Gamma}\vdash\mathcal C[t]:(\mathsf{Nat}\to\mathsf{Ans})\to\mathsf{Ans}`를 $`k`로 약화해 T-App을 적용하고 $`k`를 추상화하면 $`\overline{\Gamma}\vdash\mathcal C[\mathsf{succ}\ t]:(\mathsf{Nat}\to\mathsf{Ans})\to\mathsf{Ans}`를 얻는다.

*27.6.* 기저 예외 타입 $`T_{\mathsf{exn}}`을 고정한다(그러면 $`\overline{T_{\mathsf{exn}}}=T_{\mathsf{exn}}`이다. 고차 $`T_{\mathsf{exn}}`을 허용하면 $`\overline{T_{\mathsf{exn}}}`이 $`\overline{T_1\to T_2}` 안에 재귀적으로 나타나 [21장](chapter-21/index.html#ch21-s6)의 재귀 타입이 필요해진다). $`\mathcal C[t]:(\overline{T}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`로 두고, $`\mathcal C[\mathsf{raise}\ t_1]=\lambda k{:}\overline{T}\to\mathsf{Ans}.\,\lambda h{:}T_{\mathsf{exn}}\to\mathsf{Ans}.\,\mathcal C[t_1]\,h\,h`($`t_1`의 $`\overline{T_{\mathsf{exn}}}=T_{\mathsf{exn}}` 타입 페이로드에 대한 정상 연속과 $`t_1` 자체가 예외를 던질 때의 처리기 모두에 $`h`를 넘긴다)와 $`\mathcal C[\mathsf{try}\ t_1\ \mathsf{with}\ t_2]=\lambda k{:}\overline{T}\to\mathsf{Ans}.\,\lambda h{:}T_{\mathsf{exn}}\to\mathsf{Ans}.\,\mathcal C[t_1]\,k\,(\lambda e{:}T_{\mathsf{exn}}.\,\mathcal C[t_2]\,(\lambda f{:}\overline{T_{\mathsf{exn}}\to T}.\,f\,e\,k\,h)\,h)`로 정의한다. $`\Delta=\overline{\Gamma},k{:}\overline{T}\to\mathsf{Ans},h{:}T_{\mathsf{exn}}\to\mathsf{Ans}` 아래에서 귀납가정을 약화하고(raise의 $`\mathcal C[t_1]`은 타입 $`(T_{\mathsf{exn}}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`를 가지며, try에서 $`f\,e\,k\,h:\mathsf{Ans}`는 $`\overline{T_{\mathsf{exn}}\to T}=T_{\mathsf{exn}}\to(\overline{T}\to\mathsf{Ans})\to(T_{\mathsf{exn}}\to\mathsf{Ans})\to\mathsf{Ans}`를 쓴다) T-App과 T-Abs를 적용하면 두 절 모두 타입이 맞는다.

*27.7.* $`t\to t'`의 유도에 대한 귀납법으로 $`\forall t''.\ t\to t''\Rightarrow t'=t''`를 증명한다. 값과 잡히지 않은 예외 $`\mathsf{raise}\ v`는 정규형이어서 어느 것도 나아갈 수 없으므로, E-AppRaise1은 E-App1($`\mathsf{raise}\ v_{11}`이 나아갈 수 없음)이나 E-App2·E-AppAbs($`\mathsf{raise}\ v_{11}`이 값이 아님)와 겹칠 수 없다. 마찬가지로 E-AppRaise2도 E-App1($`v_1`이 나아갈 수 없음), E-App2($`\mathsf{raise}\ v_{21}`이 나아갈 수 없음), E-AppAbs($`\mathsf{raise}\ v_{21}`이 값이 아님)와 겹치지 않는다. E-TryV, E-TryRaise, E-Try도 같은 이유로 서로 배타적이다.

*27.8.* $`t`에 대한 구조적 귀납법을 쓴다. $`\mathcal C[w]=\lambda k.\,k\,\Psi(w)`에서는 새 변수 규약으로 $`k`가 $`\Psi(w)`에 없고 $`k\,\Psi(w)`에 한 번 나타난다. $`\mathcal C[t_1\,t_2]`에서는 $`k`가 $`f\,a\,k`에 한 번 나타나고 $`\mathcal C[t_1]`이나 $`\mathcal C[t_2]`에는 없다. $`\mathcal C[\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3]`에서는 $`k`가 then 가지 $`\mathcal C[t_2]\,k`에 한 번, else 가지 $`\mathcal C[t_3]\,k`에 한 번 나타난다. 반면 $`\mathcal C[\mathsf{callcc}\ t]`에서는 $`k`가 같은 가지 안에서 $`\lambda a.\lambda k'.\,k\,a` 안과 $`f\,(\cdots)\,k`의 마지막 인자로 두 번 나타난다.

*더 읽을거리.* Pierce의 _Types and Programming Languages_ 14장은 오류와 예외를 구조 규칙으로 제시한다(TAPL은 T-Raise를 T-Exn이라 부른다). Felleisen과 Hieb의 “The revised report on the syntactic theories of sequential control and state”(1992)와 Wright와 Felleisen의 “A syntactic approach to type soundness”(1994)는 평가 문맥을 전개한다. Plotkin의 “Call-by-name, call-by-value and the λ-calculus”(1975)는 값 호출 CPS를 도입하고 모의 정리와 전략 무관성을 증명한다. Danvy와 Filinski의 “Representing control”(1992)은 관리 레덱스를 제거한다. Griffin의 “A formulae-as-types notion of control”(1990)은 `call/cc`에 타입을 부여한다. Appel의 _Compiling with Continuations_(1992)는 CPS를 컴파일러 중간 언어로 쓴다. Harper의 _Practical Foundations for Programming Languages_에는 예외와 연속을 다루는 장들이 있다.

# 출처와 형식화
%%%
tag := "ch27-notes"
number := false
%%%

Pierce, _Types and Programming Languages_, 14장(예외; TAPL은 T-Raise를 T-Exn이라 부른다), Felleisen과 Hieb(1992) 및 Wright와 Felleisen(1994)(평가 문맥), Plotkin(1975)(값 호출 CPS), Griffin(1990)(`call/cc`). [원전 절](lambda-card/index.html#lambda-sources)

* *보조정리 27.7.* Felleisen–Hieb(1992) / Wright–Felleisen(1994)에 대응. 종이 증명만 ([§27.3](chapter-27/index.html#ch27-s3); 모든 경우는 연습문제 27.3).
* *보조정리 27.8.* TAPL §14.3에 대응. 종이 증명만 ([§27.4](chapter-27/index.html#ch27-s4)).
* *보조정리 27.9.* [19장, 보조정리 19.7](chapter-19/index.html#ch19-s2)의 확장. 종이 증명만 ([§27.4](chapter-27/index.html#ch27-s4)).
* *정리 27.10.* TAPL §14.3에 대응. 종이 증명만 ([§27.4](chapter-27/index.html#ch27-s4)).
* *정리 27.11.* TAPL §14.3에 대응. 종이 증명만 ([§27.4](chapter-27/index.html#ch27-s4)).
* *따름정리 27.12.* 정리 27.10–27.11로부터 이 책에서 정식화. 종이 증명만 ([§27.4](chapter-27/index.html#ch27-s4)).
* *보조정리 27.17.* 값 호출 CPS 단편에 대해 이 책에서 정식화. 종이 증명만 ([§27.5](chapter-27/index.html#ch27-s5)).
* *정리 27.18.* Plotkin(1975)을 타입 있는 단편에 맞게 정식화. 종이 증명만 ([§27.5](chapter-27/index.html#ch27-s5)).
* *정리 27.20.* 원전: Plotkin(1975). 증명 없이 진술만 ([§27.5](chapter-27/index.html#ch27-s5)).

이 장을 다루는 Lean 모듈은 아직 없으며, 이 장의 모든 증명은 종이 증명이다.
