-- English SHA-256: 3a376c9f31a498c5ba5d0218fc3b68c23a8f71f0747521af04fb5b0172472709
-- Terminology SHA-256: 033e19d765b345cf04fcf03ecc3da3f78c755aa85a98a32bc7f3a840bc2d1443
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "단항 논리 관계와 STLC의 강정규화" =>
%%%
tag := "ch30"
file := "chapter-30"
%%%

:::chapterGuide
*이 장에서.* 3부(논리 관계, 영역 이론, PCF)가 여기서 시작된다. _논리 관계_—타입에 대한 구조적 재귀로 정의한 술어(이 장에서는 단항 술어)의 족을 세우고, 타입이 있는 모든 항이 이를 만족함을 증명하는 기법—를 다루는 첫 장이다.

*29장의 한계.* [29장](chapter-29/index.html)은 진행과 보존을 타입 안전성으로 모았다. 타입이 있는 닫힌 항은 결코 막히지 않는다. 그러나 타입 안전성은 평가가 언젠가 멈춘다고 말하지 _않는다_.

*이어지는 내용.* [31장](chapter-31/index.html)은 단항 술어 $`R_T`를 항의 두 해석 사이의 이항 관계로 바꾸고, 같은 두 층 구조로 표현 독립성을 증명한다.
:::

*Lean 4* · 종이 증명만 (번호 붙은 결과 6개: 보조정리 30.9, 따름정리 30.10, 보조정리 30.11, 보조정리 30.13, 정리 30.14, 따름정리 30.15; [출처와 형식화](chapter-30/index.html#ch30-notes) 참조).

# 동기: 안전성은 종료가 아니다
%%%
tag := "ch30-s1"
%%%

[19장, 정리 19.8](chapter-19/index.html#ch19-s3)은 [C.2–C.3](lambda-card/index.html#lambda-c2)의 단순 타입 언어에 대해 두 사실을 증명했다. 첫째, 타입이 있는 닫힌 항은 값이거나 한 걸음 나아갈 수 있다. 둘째, 한 걸음은 타입을 보존한다. 이 두 사실을 거듭 적용하면 [29장](chapter-29/index.html#ch29-s2)의 안전성 명제를 얻는다. 즉 $`\vdash t:T`에서 도달할 수 있는 모든 항은 값이거나 다시 한 걸음 나아간다.

여기에는 두 가능성이 모두 남아 있다. 실행이 값에서 끝날 수도 있고, 영원히 계속될 수도 있다. 안전성만으로는 둘을 가를 수 없다. 타입이 있는 항들의 무한한 실행은 진행도 보존도 어기지 않기 때문이다. [C.1](lambda-card/index.html#lambda-c1)의 타입 없는 계산에서는 $`\Omega=(\lambda x.x\,x)(\lambda x.x\,x)\to\Omega`이다. [21장](chapter-21/index.html)은 $`\mathsf{fix}`를 더하고, 그와 함께 _타입이 있는데도_ 발산하는 항이 생긴다. 따라서 종료는 특정 타입 체계의 성질이며, 이를 증명하려면 타입 체계를 실제로 활용해야 한다.

이 장은 순수 단순 타입 람다 계산(STLC)에서 _타입이 있는 항에서 출발하는 모든 축약 열이 유한함_을 증명한다. 이 결과는 어떤 축약 전략에서도, 심지어 람다 추상 본체 안쪽을 축약하더라도 성립한다. 이 성질을 *강정규화*라 한다.

*단순한 귀납법이 실패하는 이유.* 첫 시도는 “$`\Gamma\vdash t:T`이면 $`t\in\mathrm{SN}`”이라는 주장을 타입 유도에 대한 귀납법으로 증명하는 것이다. T-App 경우를 보자. 귀납가정에서 $`t_1\in\mathrm{SN}`과 $`t_2\in\mathrm{SN}`을 얻고, 보여야 할 것은 $`t_1\,t_2\in\mathrm{SN}`이다. $`t_1`이 $`\lambda x{:}S.\,s`로, $`t_2`가 $`u`로 축약된다고 하자. 그러면 $`t_1\,t_2`는 $`[x\mapsto u]s`에 도달한다. 이 항은 $`t_1\,t_2`의 부분항이 아니며, 치환은 $`u`를 여러 번 복사할 수도 있다. $`t_1`에 대해 알고 있는 사실만으로는, 정규화되는 인자에 적용한 결과가 정규화됨을 보장할 수 없다.

*예 30.1 (SN은 적용에 대해 닫혀 있지 않다).* $`\delta=\lambda x.x\,x`라 하자. $`\delta`는 정규형이므로 $`\delta\in\mathrm{SN}`이다. 그러나 $`\delta\,\delta=\Omega`는 정규화되지 않는다. 여기에는 타입이 없으므로 이 예가 타입 있는 정리를 반박하지는 않는다. 다만 “SN”이라는 술어가 적용 경우를 통과하기에는 너무 약함을 보여 준다. 가정 “$`t_1\in\mathrm{SN}`”은 $`t_1`이 _함수로서_ 어떻게 행동하는지 아무것도 말해 주지 않는다.

*Tait의 착상.* 귀납가정을 강화해, 화살표 타입에서 항이 _적용되었을 때_ 어떻게 행동하는지까지 담도록 한다. 타입 $`T_1\to T_2`에서 항이 “환원 가능하다”는 것은, 타입 $`T_1`의 임의의 환원 가능한 인자에 적용했을 때 타입 $`T_2`의 환원 가능한 결과를 낸다는 뜻이다. 이런 술어는 _타입_에 대한 구조적 재귀로 정의하고, 주 보조정리는 _타입 유도_에 대한 귀납법으로 증명한다. 3부의 모든 논리 관계가 이 두 층 구조를 따른다.

# 언어와 전체 축약
%%%
tag := "ch30-s2"
%%%

증명에 집중하기 위해 기저 타입이 하나뿐인 순수 STLC에서 작업한다. 불리언, 자연수, 곱 타입을 추가하는 방법은 [§30.7](chapter-30/index.html#ch30-s7)에서 설명한다.

*정의 30.2 ($`\lambda_\to`의 구문).* 순수 STLC의 타입과 항은 다음과 같다.

$$`T ::= \mathsf{B}\mid T\to T\qquad\qquad t ::= x\mid \lambda x{:}T.t\mid t\ t`

여기서 $`\mathsf{B}`는 상수가 없고 원소도 없는 기저 타입이다. 문맥, 자유 변수, 알파 동치, 포획 회피 치환은 [C.1](lambda-card/index.html#lambda-c1)과 [C.3](lambda-card/index.html#lambda-c3)의 정의를 따른다. 타입 판단은 [C.3](lambda-card/index.html#lambda-c3)의 T-Var, T-Abs, T-App을 변경 없이 사용한다.

[C.1](lambda-card/index.html#lambda-c1)의 값 호출 평가는 $`\lambda` 안쪽으로 나아가지 않는다. 강정규화는 _모든_ 축약 전략에 관한 주장이므로, 가능한 한 가장 관대한 한 걸음 관계를 쓴다.

*정의 30.3 (전체 β-축약).* 관계 $`t\leadsto t'`을 다음 네 규칙으로 귀납적으로 정의한다.

$$`\frac{}{(\lambda x{:}T.t_{12})\,t_2\leadsto[x\mapsto t_2]t_{12}}\;\textsf{R-Beta}\qquad\frac{t_1\leadsto t_1'}{t_1\,t_2\leadsto t_1'\,t_2}\;\textsf{R-App1}`

$$`\frac{t_2\leadsto t_2'}{t_1\,t_2\leadsto t_1\,t_2'}\;\textsf{R-App2}\qquad\frac{t\leadsto t'}{\lambda x{:}T.t\leadsto\lambda x{:}T.t'}\;\textsf{R-Abs}`

R-Beta의 피연산자는 임의의 항이어도 되고, R-App2는 $`t_1`이 값일 것을 요구하지 않는다. 값 호출의 모든 걸음(E-App1, E-App2, E-AppAbs)과 이름 호출의 모든 걸음(N-App1, N-AppAbs)은 $`\leadsto`-걸음이다. $`\leadsto`의 반사적·추이적 닫힘을 $`t\leadsto^*t'`로 쓴다. 규칙 이름 R-\*은 [C.1](lambda-card/index.html#lambda-c1)에 모아 두었다.

*정의 30.4 (강정규화).* 강정규화 항의 집합 $`\mathrm{SN}`을 다음 단 하나의 규칙으로 귀납적으로 정의한다.

$$`\frac{\forall t'.\ (t\leadsto t' \Rightarrow t'\in\mathrm{SN})}{t\in\mathrm{SN}}\;\textsf{SN-Intro}`

동치로 $`t\in\mathrm{SN}`은 무한한 축약 열 $`t\leadsto t_1\leadsto t_2\leadsto\cdots`이 존재하지 않는다는 조건과 같다. $`t\in\mathrm{SN}`에 대해 $`\nu(t)\in\mathbb N`을 $`t`에서 출발하는 가장 긴 축약 열의 길이로 정한다. 모든 유한 항은 부분항이 유한개뿐이어서 한 걸음 축약 결과도 유한개뿐이므로, König 보조정리에 의해 $`\nu(t)`는 유한하고 $`t\leadsto t'`이면 $`\nu(t')<\nu(t)`이다. 동치로, 아래에서 $`\nu(t)`에 대해 귀납하는 모든 증명은 SN-Intro를 통한 $`t\in\mathrm{SN}`의 접근 가능성 유도에 대한 귀납법으로 직접 쓸 수도 있다.

*예 30.5 (강정규화는 값 호출 종료보다 강하다).* $`I=\lambda y{:}\mathsf{B}.y`라 하고 $`(\lambda f{:}\mathsf{B}\to\mathsf{B}.\,\lambda z{:}\mathsf{B}.\,f\,(f\,z))\,I`를 보자. $`I`와 본체가 이미 정규형이므로 첫 걸음은 뿌리의 R-Beta뿐이고, 결과는 $`\lambda z{:}\mathsf{B}.\,I\,(I\,z)`이다. R-Abs 아래에서는 안쪽 레덱스 $`I\,z`나 바깥 레덱스 $`I\,(I\,z)` 가운데 어느 쪽이든 축약할 수 있으며, 둘 다 $`\lambda z{:}\mathsf{B}.\,I\,z`를 거쳐 정규형 $`\lambda z{:}\mathsf{B}.z`에 이른다. 따라서 $`\nu=3`이다. 반면 [C.3](lambda-card/index.html#lambda-c3)의 값 호출 평가는 $`\lambda z{:}\mathsf{B}.\,I\,(I\,z)`가 이미 값이므로 한 걸음 만에 멈춘다.

*정의 30.6 (중립 항).* 람다 추상이 아닌 항, 곧 변수 $`x`나 적용 $`t_1\,t_2`를 *중립 항*(neutral term)이라 한다. 핵심 성질은 즉시 따른다. $`n`이 중립이면 $`n\,u`는 결코 뿌리에서 레덱스가 되지 않으므로, $`n\,u`의 모든 한 걸음 축약 결과는 $`n` 안쪽의 R-App1이나 $`u` 안쪽의 R-App2에서 온다.

# 환원 가능성 술어
%%%
tag := "ch30-s3"
%%%

*정의 30.7 (환원 가능성 후보 $`R_T`; Tait).* 타입 $`T`에 대한 구조적 재귀로 항의 집합 $`R_T`를 다음과 같이 정의한다.

$$`R_{\mathsf{B}} = \mathrm{SN}\qquad\qquad R_{T_1\to T_2}=\{\,t \mid \forall u\in R_{T_1}.\ t\,u\in R_{T_2}\,\}.`

$`R_T`에 속하는 항을 *$`T`에서 환원 가능하다*(reducible)고 한다.

우변의 각 절이 엄격히 더 작은 타입 $`T_1`과 $`T_2`만 언급하므로 이 정의는 정초되어 있다. 두 가지 특징에 주목하라. 첫째, $`R_T`는 _타입을 요구하지 않는_ 술어이다. 즉 $`t\in R_T`는 $`\Gamma\vdash t:T`를 요구하지 않는다(예를 들어 닫힌 정규형 $`\lambda z{:}\mathsf{B}.z`는 타입이 $`\mathsf{B}\to\mathsf{B}`이지만 $`R_{\mathsf{B}}=\mathrm{SN}`에 속한다). 둘째, 화살표 절은 열린 항까지 포함한 집합 $`R_{T_1}` _전체_를 양화한다. 예 30.1이 드러낸 빈틈을 메우는 것이 바로 이 양화이다(연습문제 30.3에서 이를 타입이 있는 닫힌 항 변형과 비교한다).

*예 30.8 (항등 함수는 환원 가능하다).* $`I=\lambda y{:}\mathsf{B}.y\in R_{\mathsf{B}\to\mathsf{B}}`임을 확인하자. 임의의 $`u\in R_{\mathsf{B}}=\mathrm{SN}`을 잡는다. $`I\,u`의 한 걸음 축약 결과는 뿌리를 축약한 $`u`(R-Beta)이거나, $`u\leadsto u'`인 $`I\,u'`(R-App2)뿐이다. $`u`에 대해 $`\nu(u)`에 대한 귀납법으로 이런 축약 결과가 모두 $`\mathrm{SN}`에 속하므로, SN-Intro에 의해 $`I\,u\in\mathrm{SN}`이다. 아래의 보조정리 30.11은 이 계산을 모든 람다 추상으로 일반화한다.

*표 30.1 ($`\mathrm{SN}`과 $`R_T`가 각각 담는 정보).*

:::table +header
*
  * 관점
  * 단순 술어 $`\mathrm{SN}`
  * 환원 가능성 $`R_T`
*
  * 정의 방식
  * 축약에 대한 귀납 (정의 30.4)
  * 타입 $`T`에 대한 구조적 재귀 (정의 30.7)
*
  * $`T`에 의존하는가?
  * 아니다
  * 그렇다
*
  * 화살표 타입의 정보
  * 없음
  * 환원 가능한 임의의 인자에 적용하면 환원 가능한 결과를 낸다
*
  * 적용에 대해 닫혀 있는가?
  * 아니다 (예 30.1)
  * 화살표 타입에서는 정의에 의해 그렇다
*
  * 주 보조정리의 증명 방법
  * — (T-App에서 실패)
  * 타입 유도에 대한 귀납법 (보조정리 30.13)
:::

# 닫힘 성질 (CR1–CR3)
%%%
tag := "ch30-s4"
%%%

$`t\in R_{S\to T}`라 하자. $`t`가 무한히 축약될 가능성을 어떻게 배제할까(CR1)? 같은 축약을 $`t\,x`에서도 한 걸음씩 따라갈 수 있다. 그러면 더 작은 타입 $`T`에서 강정규화를 쓰면 된다. 그런데 화살표 절로 $`t\,x\in R_T`를 얻으려면 먼저 $`x\in R_S`여야 한다.

이런 인자를 어디서 구할까? 한 걸음 축약 결과가 모두 환원 가능한 중립 항을 받아들이자(CR3). 변수 $`x`는 중립이고 확인할 축약 결과가 하나도 없으므로 이 조건을 만족한다.

이제 중립 항 $`n`의 한 걸음 축약 결과가 모두 $`R_{S\to T}`에 속한다고 하자. 이 화살표 타입에서 CR3을 보이려면 $`n\,u`를 시험해야 한다. $`u\in R_S`인데 인자가 먼저 움직이면 어떻게 될까? 인자가 $`u\leadsto u'`로 한 걸음 축약되면 $`n\,u'`가 남는다. 같은 논증을 되풀이하려면 $`u'\in R_S`여야 한다. 바로 이 조건을 CR2가 보장한다.

타입 유도에 대한 귀납법에서 $`R_T`를 쓰려면 각 집합 $`R_T`에 세 가지 성질이 필요하다. 환원 가능한 항은 모두 강정규화된다. 환원 가능한 항을 한 걸음 축약하면 새 항도 환원 가능하다. 중립 항을 한 걸음 축약한 결과가 모두 환원 가능하면 그 중립 항도 환원 가능하다.

*보조정리 30.9 (환원 가능성의 성질, CR1–CR3).* 모든 타입 $`T`에 대해 다음이 성립한다.

* *(CR1)* $`R_T\subseteq\mathrm{SN}`이다.
* *(CR2)* $`t\in R_T`이고 $`t\leadsto t'`이면 $`t'\in R_T`이다.
* *(CR3)* $`n`이 중립이고 $`n`의 모든 한 걸음 축약 결과 $`n'`이 $`R_T`에 속하면 $`n\in R_T`이다.

*따름정리 30.10 (변수는 환원 가능하다).* 모든 변수 $`x`는 모든 타입 $`T`에 대해 $`R_T`에 속한다.

*증명.* 변수는 중립이고 한 걸음 축약 결과가 없으므로, CR3의 전제가 공허하게 성립한다. $`\square`

*보조정리 30.9의 증명 전략.* 귀납 성질을 $`P(T)\coloneqq\text{CR1}(T)\wedge\text{CR2}(T)\wedge\text{CR3}(T)`로 잡는다. $`T`에 대한 구조적 귀납법으로 세 성질을 _함께_ 증명하자. 왜 동시 귀납이 필요할까? 화살표 타입에서 CR1을 보이려면 $`R_{T_1}`의 원소가 하나 필요하다. $`T_1`에서 CR3을 쓰면 변수를 그 원소로 고를 수 있다(따름정리 30.10). 화살표 타입에서 CR3을 보일 때는 $`T_1`에서 CR1과 CR2를 모두 쓴다. 따라서 화살표 타입의 CR1과 CR3에는 다른 성질의 귀납가정도 함께 필요하다. CR3의 화살표 경우에서는 다시 $`\nu(u)`에 대해 귀납한다.

각 귀납에서 무엇이 작아지는지 보자. 바깥쪽 동시 귀납에서는 화살표 타입에서 그 구성 타입으로 내려간다. CR3의 안쪽 귀납에서는 타입이 그대로여도 $`\nu(u')<\nu(u)`이므로 인자의 축약을 처리할 수 있다. 뒤의 기본 보조정리(보조정리 30.13)에서는 타입 유도에 대해 새로 귀납한다. 이때는 규칙의 결론에서 전제로 내려간다.

*보조정리 30.9의 증명.*

*경우 $`T=\mathsf{B}`.* 여기서 $`R_{\mathsf B}=\mathrm{SN}`이다.

1. *CR1.* $`R_{\mathsf B}=\mathrm{SN}`이므로 즉시 성립한다.
2. *CR2.* $`t\in\mathrm{SN}`이고 $`t\leadsto t'`이면 SN-Intro의 역전으로 $`t'\in\mathrm{SN}`을 얻는다.
3. *CR3.* 가정은 $`n\leadsto n'`인 모든 $`n'`이 $`\mathrm{SN}`에 속한다는 것이고, 이는 SN-Intro의 전제 그 자체이므로 $`n\in\mathrm{SN}`이다.

*경우 $`T=T_1\to T_2`.* 귀납가정은 $`P(T_1)`($`T_1`에 대한 CR1–CR3)과 $`P(T_2)`($`T_2`에 대한 CR1–CR3)이다.

4. *CR1.* $`t\in R_{T_1\to T_2}`라 하고 임의의 변수 $`x`를 고른다. $`T_1`의 CR3에 의해($`x`는 축약 결과가 없는 중립 항이므로 공허하게) $`x\in R_{T_1}`이다. 정의 30.7에 의해 $`t\,x\in R_{T_2}`이고, $`T_2`의 CR1에 의해 $`t\,x\in\mathrm{SN}`이다. 만약 무한한 축약 $`t\leadsto t_1\leadsto\cdots`이 있다면 R-App1로 올려 무한한 축약 $`t\,x\leadsto t_1\,x\leadsto\cdots`을 얻게 되어 $`t\,x\in\mathrm{SN}`에 모순이다. 따라서 $`t\in\mathrm{SN}`이다.
5. *CR2.* $`t\in R_{T_1\to T_2}`이고 $`t\leadsto t'`이라 하자. $`u\in R_{T_1}`을 고정한다. 그러면 $`t\,u\in R_{T_2}`이고, R-App1에 의해 $`t\,u\leadsto t'\,u`이다. $`T_2`의 CR2에 의해 $`t'\,u\in R_{T_2}`이다. $`u`가 임의였으므로 $`t'\in R_{T_1\to T_2}`이다.
6. *CR3.* $`n`이 중립이고 $`n`의 모든 한 걸음 축약 결과 $`n'`이 $`R_{T_1\to T_2}`에 속한다고 하자. 모든 $`u\in R_{T_1}`에 대해 $`n\,u\in R_{T_2}`임을 보여야 한다. $`T_1`의 CR1에 의해 모든 $`u\in R_{T_1}`은 $`\mathrm{SN}`에 속하므로 $`\nu(u)`가 정의된다. $`Q(m)\coloneqq\forall u\in R_{T_1},\ \nu(u)=m\Rightarrow n\,u\in R_{T_2}`를 $`m\in\mathbb N`에 대한 강한 귀납법으로 증명한다.
7. $`\nu(u)=m`인 $`u\in R_{T_1}`을 고정한다. 적용 $`n\,u`는 중립이므로, $`T_2`의 CR3에 의해 $`n\,u`의 모든 한 걸음 축약 결과가 $`R_{T_2}`에 속함을 보이면 충분하다. $`n`은 람다 추상이 아니므로 뿌리에서 R-Beta는 적용되지 않고(정의 30.6), 두 경우만 남는다.
   * (a) $`n\leadsto n'`이고 R-App1에 의해 $`n\,u\leadsto n'\,u`인 경우. 가정에 의해 $`n'\in R_{T_1\to T_2}`이므로 정의 30.7에 따라 $`n'\,u\in R_{T_2}`이다.
   * (b) $`u\leadsto u'`이고 R-App2에 의해 $`n\,u\leadsto n\,u'`인 경우. $`T_1`의 CR2에 의해 $`u'\in R_{T_1}`이고 $`\nu(u')<\nu(u)=m`이다. 안쪽 귀납가정 $`Q(\nu(u'))`에서 $`n\,u'\in R_{T_2}`를 얻는다.
8. 따라서 $`n\,u`의 모든 축약 결과가 $`R_{T_2}`에 속하므로 $`T_2`의 CR3에 의해 $`n\,u\in R_{T_2}`이다. $`u\in R_{T_1}`이 임의였으므로 $`n\in R_{T_1\to T_2}`이다. $`\square`

4단계를 되짚어 보자. 화살표 타입에서 CR1을 증명하려면 $`R_{T_1}`이 공집합이 아님을 알아야 한다. CR3에서 나온 따름정리 30.10은 모든 타입 $`T_1`에 대해 일률적으로 변수 증인을 공급하며, 뒤에서 $`\mathsf B`에 닫힌 원소가 없을 때에도 항등 치환으로 열린 항에 보조정리 30.13을 적용할 수 있게 해 준다(연습문제 30.3). CR1–CR3를 함께 증명하는 이유가 바로 여기에 있다.

*역방향 닫힘 (머리 확장).* 기본 보조정리에는 닫힘 성질이 하나 더 필요하다. β-레덱스의 _축약 결과_가 환원 가능하면 레덱스 자신도 환원 가능하다는 것이다. 이는 [5장](chapter-05/index.html)에서 작은걸음에서 큰걸음으로 가는 대응을 증명할 때 쓴 머리 확장 보조정리의 논리 관계 판이다.

*보조정리 30.11 (약한 머리 확장).* $`[x\mapsto u]s\in R_{T_2}`이고 $`u\in\mathrm{SN}`이면 $`(\lambda x{:}T_1.s)\,u\in R_{T_2}`이다.

*증명 전략.* 레덱스 $`r=(\lambda x{:}T_1.s)\,u`는 중립이므로, $`T_2`의 CR3에 의해 $`r`의 모든 한 걸음 축약 결과가 $`R_{T_2}`에 속함을 보이면 충분하다. 축약 결과는 $`s` 안쪽이나 $`u` 안쪽에서 일어날 수 있다. 치환은 $`s` 안의 한 걸음 축약을 보존하고($`s\leadsto s'\Rightarrow[x\mapsto u]s\leadsto[x\mapsto u]s'`), $`u` 안의 축약에 대해 여러 걸음 축약을 보존한다($`u\leadsto u'\Rightarrow[x\mapsto u]s\leadsto^*[x\mapsto u']s`, 연습문제 30.4에서 $`s`에 대한 구조적 귀납법으로 증명). 첫째 사실과 $`[x\mapsto u]s\in\mathrm{SN}`(CR1)으로부터 $`s`의 무한 축약은 $`[x\mapsto u]s`의 무한 축약으로 이어지므로 $`s\in\mathrm{SN}`이기도 하다. 따라서 $`\nu(s)`와 $`\nu(u)`가 모두 유한한 자연수이며, 쌍 $`(\nu(s),\nu(u))\in\mathbb N\times\mathbb N`에 사전식 순서를 주어 귀납한다. 즉 $`\nu(s)`가 엄격히 줄어들거나, $`\nu(s)`가 그대로이면서 $`\nu(u)`가 엄격히 줄어든다.

*증명.* $`(\nu(s),\nu(u))`에 대한 사전식 귀납으로, $`[x\mapsto u]s\in R_{T_2}`인 모든 $`s,u\in\mathrm{SN}`에 대해 $`(\lambda x{:}T_1.s)\,u\in R_{T_2}`임을 증명한다.

1. $`r=(\lambda x{:}T_1.s)\,u`라 하자. $`r`는 적용이므로 중립이다. $`T_2`의 CR3에 의해, $`r\leadsto r'`인 모든 $`r'`에 대해 $`r'\in R_{T_2}`임을 보이면 충분하다.
2. $`\leadsto`의 역전(정의 30.3)에 의해 세 경우가 있다.
   * (a) *R-Beta.* $`r'=[x\mapsto u]s`이다. 가정에 의해 $`R_{T_2}`에 속한다.
   * (b) *R-Abs 위의 R-App1.* $`s\leadsto s'`이고 $`r'=(\lambda x{:}T_1.s')\,u`이다. 연습문제 30.4에 의해 $`[x\mapsto u]s\leadsto[x\mapsto u]s'`이므로 CR2에 의해 $`[x\mapsto u]s'\in R_{T_2}`이다. 또한 $`s'\in\mathrm{SN}`이고 $`\nu(s')<\nu(s)`이므로 쌍 $`(\nu(s'),\nu(u))`가 $`(\nu(s),\nu(u))`보다 사전식으로 작고, 귀납가정에서 $`r'\in R_{T_2}`를 얻는다.
   * (c) *R-App2.* $`u\leadsto u'`이고 $`r'=(\lambda x{:}T_1.s)\,u'`이다. 연습문제 30.4에 의해 $`[x\mapsto u]s\leadsto^*[x\mapsto u']s`이다($`s` 안의 $`x`의 자유 출현마다 한 걸음이며 0걸음일 수도 있다). 걸음마다 CR2를 적용하면 $`[x\mapsto u']s\in R_{T_2}`를 얻는다. $`u'\in\mathrm{SN}`이고 $`\nu(s)`는 그대로이면서 $`\nu(u')<\nu(u)`이므로 쌍 $`(\nu(s),\nu(u'))`가 $`(\nu(s),\nu(u))`보다 사전식으로 작고, 귀납가정에서 $`r'\in R_{T_2}`를 얻는다.
3. 그러므로 $`r`의 모든 한 걸음 축약 결과가 $`R_{T_2}`에 속하며, CR3에 의해 $`r\in R_{T_2}`이다. $`\square`

*$`u\in\mathrm{SN}`이 필수인 이유.* 가정 $`u\in\mathrm{SN}`이 쓰이는 정확한 자리는 경우 (c)이다. $`x\notin\mathrm{FV}(s)`이면 $`[x\mapsto u]s=s`에서 $`u`가 사라진다. 그러면 축약 결과의 환원 가능성은 $`u`에 대해 아무것도 말해 주지 않으며, 타입 없는 발산 항 $`u`는 $`(\lambda x{:}T_1.s)\,u`가 정규화되지 못하게 만든다(연습문제 30.5). 아래의 기본 보조정리에서는 언제나 $`u\in R_{T_1}\subseteq\mathrm{SN}`이므로 이 가정이 항상 만족된다.

# 기본 보조정리
%%%
tag := "ch30-s5"
%%%

[36장, 정의 36.2](chapter-36/index.html#ch36-s1)의 계산적 적절성 증명에서와 마찬가지로, 타입 유도에 대한 귀납법은 자유 변수가 있는 람다 추상의 본체를 통과해야 한다. 그래서 열린 항에 대해 적절한 모든 치환 아래에서 성립하는 명제를 증명한다.

*정의 30.12 (환원 가능한 치환).* $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`라 하자. 각 $`i`에 대해 $`u_i\in R_{T_i}`인 (반드시 닫혀 있을 필요는 없는) 항의 목록 $`\gamma=u_1,\ldots,u_k`를 $`\Gamma`에 대한 *환원 가능한 치환*(reducible substitution)이라 하고 $`\gamma\models\Gamma`로 쓴다. $`\gamma`에 의한 동시 포획 회피 치환 $`[\vec x\mapsto\vec u]t`를 $`\gamma(t)`로, $`\Gamma,x{:}T_1`로의 확장을 $`\gamma,x{\mapsto}u`로 쓴다.

$`u_i`에 자유 변수가 들어 있을 수 있으므로, 람다 추상 경우에서는 묶인 변수를 새 이름으로 바꿔야 한다. [C.1](lambda-card/index.html#lambda-c1)의 알파 동치 관례에 따라 $`x\notin\mathrm{dom}(\Gamma)\cup\bigcup_i\mathrm{FV}(u_i)`가 되도록 고르면 $`\gamma(\lambda x{:}T_1.s)=\lambda x{:}T_1.\gamma(s)`이고 $`[x\mapsto u](\gamma(s))=(\gamma,x{\mapsto}u)(s)`이다. (반면 [36장](chapter-36/index.html#ch36-s1)은 닫힌 항 $`u_i`만 쓰므로 변수 포획이 일어날 수 없다.)

*보조정리 30.13 (기본 보조정리).* $`\Gamma\vdash t:T`이면 모든 환원 가능한 치환 $`\gamma\models\Gamma`에 대해 $`\gamma(t)\in R_T`이다.

*증명 전략.* 타입 유도 $`\mathcal D`에 대해 다음 귀납 성질로 귀납한다.

$$`P(\Gamma\vdash t:T)\;\coloneqq\;\forall\gamma.\ \gamma\models\Gamma\Rightarrow\gamma(t)\in R_T.`

치환 $`\gamma`는 $`P`의 _안쪽_에서 양화된다. T-Abs 경우에서는 본체에 대한 귀납가정을 경우의 시작에 고정한 $`\gamma`가 아니라 임의의 $`u\in R_{T_1}`로 _확장한_ 치환 $`\gamma,x{\mapsto}u`에 적용하기 때문이다. 이는 [3장, 정리 3.7](chapter-03/index.html#ch03-s2)에서 최종 상태에 대해 쓴 것과 같은 양화사 배치다.

*증명.* 각 경우마다 $`\gamma\models\Gamma`를 고정한다.

1. *T-Var 경우.* 이때 $`t=x_i`, $`T=T_i`이다. $`\gamma\models\Gamma`의 정의에 의해 $`\gamma(x_i)=u_i\in R_{T_i}`이다.
2. *T-App 경우.* 이때 $`t=t_1\,t_2`이고 전제는 $`\Gamma\vdash t_1:T_{11}\to T`와 $`\Gamma\vdash t_2:T_{11}`이다. 귀납가정에서 $`\gamma(t_1)\in R_{T_{11}\to T}`와 $`\gamma(t_2)\in R_{T_{11}}`을 얻는다. 정의 30.7의 화살표 절에 의해 $`\gamma(t_1)\,\gamma(t_2)=\gamma(t_1\,t_2)\in R_T`이다. (§30.1에서 실패했던 바로 그 경우이며, $`R_T`의 정의 덕분에 즉시 끝난다.)
3. *T-Abs 경우.* 이때 $`t=\lambda x{:}T_1.s`, $`T=T_1\to T_2`이고 전제는 $`\Gamma,x{:}T_1\vdash s:T_2`이다. 위와 같이 $`x`를 새 변수로 고르면 $`\gamma(\lambda x{:}T_1.s)=\lambda x{:}T_1.\gamma(s)`이다. 정의 30.7에 의해, 모든 $`u\in R_{T_1}`에 대해 $`(\lambda x{:}T_1.\gamma(s))\,u\in R_{T_2}`임을 보여야 한다.
4. $`u\in R_{T_1}`을 고정한다. 그러면 $`(\gamma,x{\mapsto}u)\models\Gamma,x{:}T_1`이다. 전제에 대한 귀납가정을 이 확장된 치환에 적용하면 $`(\gamma,x{\mapsto}u)(s)=[x\mapsto u](\gamma(s))\in R_{T_2}`를 얻는다.
5. CR1(보조정리 30.9)에 의해 $`u\in\mathrm{SN}`이다. 따라서 보조정리 30.11에서 $`(\lambda x{:}T_1.\gamma(s))\,u\in R_{T_2}`를 얻는다.
6. $`u\in R_{T_1}`이 임의였으므로 $`\gamma(\lambda x{:}T_1.s)\in R_{T_1\to T_2}`이다. $`\square`

*정리 30.14 (STLC의 강정규화).* $`\lambda_\to`에서 $`\Gamma\vdash t:T`이면 $`t\in\mathrm{SN}`이다.

*증명.*

1. $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`라 하고, 각 $`x_i`를 자기 자신으로 보내는 항등 치환을 $`\mathrm{id}`라 하자.
2. 따름정리 30.10에 의해 모든 $`i`에 대해 $`x_i\in R_{T_i}`이므로 $`\mathrm{id}\models\Gamma`이다.
3. 보조정리 30.13에서 $`\mathrm{id}(t)=t\in R_T`를 얻는다.
4. CR1(보조정리 30.9)에서 $`t\in\mathrm{SN}`을 얻는다. $`\square`

*따름정리 30.15 (값 호출 평가의 종료).* $`\lambda_\to`에서 $`\vdash t:T`인 닫힌 타입 있는 항의 모든 값 호출 평가 열 $`t\to t_1\to\cdots`은 유한하며 값에서 끝난다.

*증명.* 모든 값 호출 걸음 $`\to`는 전체 β-걸음 $`\leadsto`이므로(정의 30.3), 무한한 값 호출 열이 있다면 정리 30.14에 모순이다. 보존과 진행([19장, 정리 19.8](chapter-19/index.html#ch19-s3))에 의해 도달하는 모든 항은 닫혀 있고 타입이 유지되므로, 마지막 정규형은 값이다. (순수 $`\lambda_\to`에서는 $`\mathsf{B}`의 원소가 없어 타입 $`\mathsf{B}`의 닫힌 항이 존재하지 않으므로, 모든 닫힌 타입 있는 항은 화살표 타입을 가지며 람다 추상으로 평가된다. §30.7처럼 불리언이나 자연수를 추가하면 같은 논증으로 불리언 값이나 수 값도 얻는다.) $`\square`

# 조각들의 맞물림
%%%
tag := "ch30-s6"
%%%

표 30.2는 강정규화 증명의 의존 사슬을 요약하고, 표 30.3은 구문적 타입 안전성과 강정규화를 대조한다.

*표 30.2 (강정규화 증명의 구조).*

:::table +header
*
  * 단계
  * 명제
  * 쓰인 귀납
  * 사용하는 것
*
  * (1)
  * CR1 성질: $`R_T\subseteq\mathrm{SN}`
  * $`T`에 대한 동시 귀납
  * $`T_1`의 CR3 (변수 증인)
*
  * (2a)
  * CR2: 순방향 닫힘
  * $`T`에 대한 귀납
  * —
*
  * (2b)
  * CR3: 중립 닫힘
  * $`T`에 대한 귀납, 안쪽은 $`\nu(u)`
  * $`T_1`의 CR1, CR2
*
  * (2c)
  * 약한 머리 확장 (보조정리 30.11)
  * $`(\nu(s),\nu(u))`에 대한 사전식 귀납
  * CR2, CR3, 연습문제 30.4
*
  * (3)
  * 기본 보조정리 (보조정리 30.13)
  * 타입 유도에 대한 귀납법
  * 정의 30.7, 보조정리 30.11
*
  * (4)
  * 강정규화 (정리 30.14)
  * —
  * 항등 치환, CR1
:::

*표 30.3 (타입 안전성과 강정규화의 대조).*

:::table +header
*
  * 관점
  * 진행 + 보존 ([19장](chapter-19/index.html), [29장](chapter-29/index.html))
  * 강정규화 (정리 30.14)
*
  * 주장
  * 결코 막히지 않는다
  * 결코 무한히 축약되지 않는다
*
  * 대상 항
  * 닫혀 있고 타입이 있는 항
  * 열려 있거나 닫혀 있고 타입이 있는 항
*
  * 축약 관계
  * 값 호출 $`\to`
  * 모든 전략, 전체 $`\leadsto`
*
  * 증명 기법
  * 유도에 대한 귀납법 + 역전 + 치환 보조정리
  * 단항 논리 관계 + 기본 보조정리
*
  * $`\mathsf{fix}` ([21장](chapter-21/index.html)) 아래에서도 성립하는가?
  * 그렇다
  * 아니다
*
  * 참조 ([25장](chapter-25/index.html)) 아래에서도 성립하는가?
  * 그렇다 ($`\Sigma`와 함께)
  * 아니다 (Landin의 매듭)
:::

# 범위, 반례, 31장으로 가는 다리
%%%
tag := "ch30-s7"
%%%

네 가지 경계가 정리 30.14의 범위를 긋고 확장 방향을 가리킨다.

* *일반 재귀는 SN을 깨뜨린다.* [21장](chapter-21/index.html)의 연산자 $`\mathsf{fix}`는 모든 $`T\to T`에서 타입이 있고, $`\mathsf{fix}\,(\lambda x{:}T.x)`는 영원히 자기 자신으로 축약된다. 기본 보조정리는 T-Fix 경우에서 실패한다. $`f\in R_{T\to T}`로부터 $`\mathsf{fix}\,f\in R_T`를 얻어야 하는데, 이는 순환 논증이다(연습문제 30.8). [33–36장](chapter-33/index.html)은 종료 술어 대신 영역 원소로 색인한 _형식 근사_ 관계를 써서 이 문제에 답한다.
* *재귀 타입은 SN을 깨뜨린다.* 음의 재귀 타입 $`\mu X.X\to\mathsf{B}`([21장](chapter-21/index.html))가 있으면 예 30.1의 자기 적용 항 $`\delta`가 타입을 얻고, 정의 30.7은 더 이상 타입의 구조 위에서 정초되지 않는다.
* *기저 타입과 곱 타입.* Bool과 Nat([C.2](lambda-card/index.html#lambda-c2))를 추가하려면 $`R_{\mathsf{Bool}}=R_{\mathsf{Nat}}=\mathrm{SN}`으로 둔다. 상수는 정규형이며, $`\mathsf{if}`, $`\mathsf{succ}`, $`\mathsf{pred}`, $`\mathsf{iszero}`에는 각각의 머리 확장 보조정리가 필요하다(연습문제 30.6). 이때 CR3가 유지되려면 중립성의 정의에서 _모든_ 도입 형식(람다 추상, 불리언, 수 항, 쌍)을 제외해야 한다. 곱 타입([C.4](lambda-card/index.html#lambda-c4))에는 $`R_{T_1\times T_2}=\{t\mid t.1\in R_{T_1}\text{ and }t.2\in R_{T_2}\}`로 둔다(연습문제 30.7).
* *System F.* System F([26장](chapter-26/index.html))에서는 $`R_{\forall X.T}`를 _CR1–CR3를 만족하는 모든 항의 집합_(Girard의 환원 가능성 후보) 위에서 양화하면 System F의 강정규화를 얻는다. CR1–CR3를 한 묶음으로 이름 붙이는 이유가 바로 여기에 있다.

*표 30.4 (단항 논리 관계와 이항 논리 관계).*

:::table +header
*
  * 관점
  * 단항 (이 장)
  * 이항 ([31장](chapter-31/index.html))
*
  * 타입 $`T`에서의 대상
  * 항의 집합 $`R_T`
  * 의미 쌍 위의 관계 $`\mathcal R_T`
*
  * 화살표 절
  * $`u\in R_{T_1}\Rightarrow t\,u\in R_{T_2}`
  * $`d\mathrel{\mathcal R_{T_1}}d'\Rightarrow \varphi(d)\mathrel{\mathcal R_{T_2}}\varphi'(d')`
*
  * 기저 절
  * $`\mathrm{SN}` (모든 축약 경로가 유한)
  * $`X`에서는 고른 관계 $`R`; $`\mathsf{Nat}`에서는 같음
*
  * 기본 정리
  * 타입이 있는 모든 항은 임의의 $`\gamma\models\Gamma` 아래에서 $`R_T`에 속한다
  * 타입이 있는 모든 항은 관계된 환경에서 자기 자신과 관계된다
*
  * 대표적 성과
  * 강정규화, 종료
  * 표현 독립성, 매개변수성, 프로그램 동치
*
  * 문맥 일반화
  * 환원 가능한 치환 하나 $`\gamma\models\Gamma`
  * 관계된 환경의 쌍 $`\rho\mathrel{\mathcal R_\Gamma}\rho'`
:::

*31장으로 가는 다리.* [31장](chapter-31/index.html)은 논리 관계의 항수를 두 배로 늘린다. 항 하나의 강정규화를 시험하는 대신, 추상 카운터의 두 해석을 서로 관계 짓는다. 1차 준비 단계([31장, 보조정리 31.3](chapter-31/index.html#ch31-s1))만 보아도 같은 양화사 전략이 나타난다. $`Q(k)` 안에서 관계된 _모든_ 쌍을 양화하는 일은, 보조정리 30.13에서 $`P` 안에서 $`\gamma`를 양화한 것과 정확히 같은 역할을 한다.

# 연습문제
%%%
tag := "ch30-s8"
number := false
%%%

*30.1 (★).* $`\mathrm{SN}`이 $`\leadsto`에 대해, 그리고 부분항을 취하는 것에 대해 닫혀 있음을 보여라.

*30.2 (★).* $`t_0=(\lambda f{:}\mathsf B\to\mathsf B.\,f\,(f\,y))\,(\lambda z{:}\mathsf B.z)`에 대해 $`\nu(t_0)`을 계산하고, $`t_0`에서 출발하는 극대 $`\leadsto`-축약 경로를 모두 나열하라.

*30.3 (★★).* 정의 30.7을 _타입이 있는 닫힌 항_ 변형 $`R_{\mathsf B}^{\mathrm{typed}}=\{t\mid \varnothing\vdash t:\mathsf B\text{ and }t\in\mathrm{SN}\}`, $`R_{T_1\to T_2}^{\mathrm{typed}}=\{t\mid \varnothing\vdash t:T_1\to T_2\text{ and }\forall u\in R_{T_1}^{\mathrm{typed}}.\ t\,u\in R_{T_2}^{\mathrm{typed}}\}`(화살표 타입에 명시적 $`t\in\mathrm{SN}` 조건이 없는 형태)과 비교하라. (a) 정의 30.7 자체를 닫힌 항으로만 제한해도 $`R_{\mathsf B}`가 공집합이 되지 _않는_ 이유와, (b) $`R_T^{\mathrm{typed}}` 아래에서는 보조정리 30.9의 CR1 4단계와 $`x{:}\mathsf B\vdash x:\mathsf B` 같은 열린 판단에 대한 정리 30.14의 도출이 어디서 실패하는지 설명하라.

*30.4 (★★).* 포획 회피 치환이 전체 β-축약을 보존함을 증명하라. (a) $`s\leadsto s'`이면 $`[x\mapsto u]s\leadsto[x\mapsto u]s'`이다. (b) $`u\leadsto u'`이면 $`[x\mapsto u]s\leadsto^*[x\mapsto u']s`이다.

*30.5 (★★).* 가정 $`u\in\mathrm{SN}`을 빼면 보조정리 30.11이 실패함을 보이는 구체적인 항을 제시하라.

*30.6 (★★).* $`\lambda_\to`에 $`\mathsf{Bool}`과 $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`을 추가하고, 보조정리 30.13의 T-If 경우에 추가로 필요한 머리 확장 보조정리를 진술하라.

*30.7 (★★★).* 쌍과 사영을 갖춘 곱 타입 $`T_1\times T_2`([C.4](lambda-card/index.html#lambda-c4))를 추가하고, $`R_{T_1\times T_2}=\{t\mid t.1\in R_{T_1}\text{ and }t.2\in R_{T_2}\}`로 정의한 뒤 $`R_{T_1\times T_2}`에 대해 CR1–CR3를 증명하라.

*30.8 (★★★).* T-Fix를 추가할 때 보조정리 30.13의 어느 경우가 깨지는지 정확히 설명하고, CR1을 만족하는 어떤 족 $`R_T`를 골라도 이를 고칠 수 없음을 증명하라.

::::proofExercise
보조정리 30.9에서 CR1과 CR3의 화살표 경우(4단계와 6–8단계)를 증명하고, 이어서 기본 보조정리 30.13의 T-Abs 경우(3–6단계)를 증명하라. 따름정리 30.10, CR1, 보조정리 30.11이 각각 어느 자리에 쓰이는지 명시하라.

:::disclosure
증명 개요

보조정리 30.9의 $`T_1\to T_2` 경우: CR1에서는 $`t\in R_{T_1\to T_2}`를 변수 $`x\in R_{T_1}`($`T_1`의 CR3를 통한 따름정리 30.10)에 적용하고, $`T_2`의 CR1로 $`t\,x\in\mathrm{SN}`을 얻은 뒤, $`t`의 무한 축약을 R-App1로 올려 모순을 이끈다. CR3에서는 $`u\in R_{T_1}`을 고정하고($`T_1`의 CR1에 의해 $`u\in\mathrm{SN}`), $`\nu(u)`에 대한 안쪽 귀납으로 중립 항 $`n\,u`의 모든 축약 결과가 $`R_{T_2}`에 속함을 보이며, $`u\leadsto u'`일 때 $`T_1`의 CR2를 쓴다. 보조정리 30.13의 T-Abs 경우: $`x`를 새 변수로 바꾸고 $`u\in R_{T_1}`을 고정한 뒤, 본체의 귀납가정을 확장된 치환 $`\gamma,x{\mapsto}u`에 적용해 $`[x\mapsto u](\gamma(s))\in R_{T_2}`를 얻고, CR1으로 $`u\in\mathrm{SN}`임을 확인한 뒤 약한 머리 확장(보조정리 30.11)으로 마무리한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch30-s9"
number := false
%%%

*정의 · 10분.* 전체 β-축약의 네 규칙(정의 30.3), SN-Intro(정의 30.4), 중립 항(정의 30.6), 환원 가능성 술어 $`R_T`(정의 30.7)를 적는다. 칠판에 예 30.1을 보여 주어 단순한 SN이 왜 T-App에서 실패하는지 모두가 확인하게 한다.

*공동 증명 · 30분.* 칠판에서 CR1과 CR3의 화살표 경우(보조정리 30.9의 4단계와 6–8단계)를 증명하며 동시 귀납과 $`\nu(u)`에 대한 안쪽 귀납을 짚는다. 이어서 보조정리 30.13(T-App과 T-Abs)을 증명하고 항등 치환으로 정리 30.14를 이끌어 낸다. 독학 범위: 보조정리 30.11(약한 머리 확장)과 연습문제 30.4.

*증명 검토 · 20분.* 연습문제 30.5(보조정리 30.11에서 $`u\in\mathrm{SN}`이 왜 필요한지)와 연습문제 30.3(비타입 환원 가능성과 타입이 있는 닫힌 항 환원 가능성의 구별, 그리고 열린 변수가 왜 필요한지)을 함께 푼다. 표 30.3과 표 30.4로 마무리하며 [31장](chapter-31/index.html)으로 다리를 놓는다.

*진행자 힌트.* 두 귀납을 칠판에서 시각적으로 분리해 두어라. _타입에 대한 재귀_가 $`R_T`를 정의하고 CR1–CR3를 증명하며, _타입 유도에 대한 귀납법_이 기본 보조정리를 증명한다.

# 해답과 더 읽을거리
%%%
tag := "ch30-s10"
number := false
%%%

*30.1.* $`\leadsto`에 대한 닫힘은 SN-Intro의 역전이다. 부분항에 대해서는 $`t`의 구문에 대해 귀납한다. $`t`의 부분항 $`s`에 무한 축약이 있으면 R-App1, R-App2, R-Abs를 통해 한 걸음씩 올려 $`t`의 무한 축약을 얻게 되어 $`t\in\mathrm{SN}`에 모순이다.

*30.2.* $`I=\lambda z{:}\mathsf B.z`라 쓰자. $`I`와 $`f\,(f\,y)`가 모두 정규형이므로 첫 걸음은 뿌리의 R-Beta뿐이며 $`t_0\leadsto I\,(I\,y)`이다. $`I\,(I\,y)`에는 레덱스가 둘 있다. (1) 바깥 R-Beta는 $`I\,(I\,y)\leadsto I\,y\leadsto y`를 준다. (2) 안쪽 R-App2/R-Beta는 $`I\,(I\,y)\leadsto I\,y\leadsto y`를 준다. 따라서 (2단계에서 바깥 먼저 대 안쪽 먼저에 대응하는) 서로 다른 극대 축약 경로가 두 개이고, 둘 다 길이가 3이므로 $`\nu(t_0)=3`이다.

*30.3.* (a) 정의 30.7은 $`R_{\mathsf B}=\mathrm{SN}`의 원소에 어떤 타입 판단도 요구하지 않는다. 닫힌 항으로만 제한하더라도 닫힌 정규형 $`\lambda z{:}\mathsf B.z`(타입은 $`\mathsf B`가 아니라 $`\mathsf B\to\mathsf B`)는 여전히 $`\mathrm{SN}`에 속하므로, 비타입 닫힌 $`R_{\mathsf B}`는 공집합이 아니다. (b) 반면 원소가 없는 $`\mathsf B`를 쓰는 순수 $`\lambda_\to`에서는 $`\varnothing\vdash t:\mathsf B`를 만족하는 닫힌 항이 없으므로, 타입이 있는 닫힌 항 집합 $`R_{\mathsf B}^{\mathrm{typed}}`는 공집합이다. 화살표 타입에 명시적 $`t\in\mathrm{SN}` 조건이 없다면 $`T=\mathsf B\to\mathsf B`에서의 보조정리 30.9 4단계는 $`t\,u`를 만들 증인 $`u\in R_{\mathsf B}^{\mathrm{typed}}`가 없어 무너진다(타입 $`\mathsf B\to\mathsf B`의 모든 닫힌 항이 화살표 절을 공허하게 만족하게 된다). 나아가 $`x{:}\mathsf B\vdash x:\mathsf B` 같은 열린 판단에 대해서는 $`R_{\mathsf B}^{\mathrm{typed}}`로 가는 닫는 치환 자체가 존재하지 않으므로, 닫힌 항 기본 보조정리만으로는 열린 항에 대한 정리 30.14를 이끌어 낼 수 없다. CR3와 따름정리 30.10이 일률적으로 공급하는 변수 증인을 포함해 열린 항을 허용하면, 모든 $`R_T`가 비어 있지 않게 유지될 뿐 아니라 열린 항에 필요한 항등 치환 $`\mathrm{id}\models\Gamma`까지 확보된다(기저 상수를 추가해 $`\mathsf B`의 원소를 만들더라도 닫힌 $`R_{\mathsf B}^{\mathrm{typed}}`만 채울 뿐 열린 항을 위한 $`\mathrm{id}`를 공급하지는 못한다).

*30.4.* (a) $`s\leadsto s'`의 유도에 대해 귀납한다. R-Beta 경우에서는 $`y`를 새 변수($`y\neq x`, $`y\notin\mathrm{FV}(u)`)로 바꾼 뒤 치환 합성 보조정리([15장, 보조정리 15.21](chapter-15/index.html#ch15-s6))를 쓰면 $`[x\mapsto u]((\lambda y{:}T.s_1)\,s_2)=(\lambda y{:}T.[x\mapsto u]s_1)\,([x\mapsto u]s_2)\leadsto [y\mapsto[x\mapsto u]s_2][x\mapsto u]s_1=[x\mapsto u]([y\mapsto s_2]s_1)`이다. 합동 경우인 R-App1, R-App2, R-Abs는 귀납가정에서 바로 따른다. (b) 알파 동치를 법으로 $`s`의 구조에 대해 귀납한다. $`s=x`이면 한 걸음으로 $`u\leadsto u'`, $`s=y\neq x`이면 0걸음, $`s=s_1\,s_2`이면 R-App1과 R-App2로 두 여러 걸음 열을 이어 붙이고, $`s=\lambda y{:}T.s_1`($`y`를 새 변수로 바꿈)이면 R-Abs로 여러 걸음 열을 올린다.

*30.5.* $`s=y`($`y\neq x`인 변수), $`T_2=\mathsf B`, $`u=\Omega=(\lambda z.z\,z)\,(\lambda z.z\,z)`를 잡는다. 그러면 $`[x\mapsto\Omega]y=y\in R_{\mathsf B}=\mathrm{SN}`(따름정리 30.10)이지만, $`(\lambda x{:}T_1.y)\,\Omega`는 R-App2로 무한 축약 열($`\Omega\leadsto\Omega\leadsto\cdots`)을 가지므로 $`\mathrm{SN}`에 속하지 않고 따라서 $`R_{\mathsf B}`에도 속하지 않는다.

*30.6.* $`\mathsf{if}`에 대해 R-IfTrue, R-IfFalse와 합동 규칙 R-If1, R-If2, R-If3를 추가한다. 상수 $`\mathsf{true}`와 $`\mathsf{false}`는 중립이 아니고, $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`은 중립이다. 필요한 머리 확장 보조정리는 다음과 같다. $`t_1\in\mathrm{SN}`, $`t_2\in R_T`, $`t_3\in R_T`이면 $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\in R_T`이다(CR3와 $`(\nu(t_1),\nu(t_2),\nu(t_3))`에 대한 사전식 귀납으로 증명).

*30.7.* 쌍 $`\{t_1,t_2\}`는 중립 항에서 제외하고, 사영 $`t.1`, $`t.2`는 중립 항으로 둔다. CR1: $`t\in R_{T_1\times T_2}`이면 $`t.1\in R_{T_1}\subseteq\mathrm{SN}`이고, $`t`의 무한 축약은 R-Proj1로 $`t.1`로 올라가므로 $`t\in\mathrm{SN}`이다. CR2: $`t\leadsto t'`이면 $`t.i\leadsto t'.i`이므로 $`T_i`의 CR2에 의해 $`t'\in R_{T_1\times T_2}`이다. CR3: $`n`이 중립이고 모든 축약 결과가 $`R_{T_1\times T_2}`에 속하면, $`n.1`은 중립이며 뿌리에서 R-PairBeta1이 일어날 수 없으므로 모든 축약 결과가 $`n\leadsto n'`인 $`n'.1` 꼴이고 $`R_{T_1}`에 속한다. 따라서 $`T_1`의 CR3에 의해 $`n.1\in R_{T_1}`이다(대칭으로 $`n.2\in R_{T_2}`).

*30.8.* 보조정리 30.13에서 T-Fix는 $`\gamma(t_1)\in R_{T\to T}`로부터 $`\mathsf{fix}\,\gamma(t_1)\in R_T`를 보여야 하는데, T-Fix 아래에서 $`\mathsf{fix}\,(\lambda x{:}\mathsf B.x)`가 타입 $`\mathsf B`를 가지며 자기 자신으로 무한히 축약되므로($`\mathsf{fix}\,(\lambda x{:}\mathsf B.x)\leadsto(\lambda x{:}\mathsf B.x)\,(\mathsf{fix}\,(\lambda x{:}\mathsf B.x))\leadsto\mathsf{fix}\,(\lambda x{:}\mathsf B.x)`) CR1–CR3로는 이를 유도할 수 없다. CR1을 만족하는 어떤 족도 $`R_{\mathsf B}\subseteq\mathrm{SN}`이므로 $`\mathsf{fix}\,(\lambda x{:}\mathsf B.x)`를 담을 수 없고, 따라서 보조정리 30.13은 성립할 수 없다.

*더 읽을거리.* 환원 가능성 방법은 W. W. Tait, “Intensional interpretations of functionals of finite type I”, _Journal of Symbolic Logic_ 32(2), 1967에서 비롯했다. CR1–CR3 후보 공리화와 중립 항은 Jean-Yves Girard, Yves Lafont, Paul Taylor, _Proofs and Types_, 6장(1989)을 따른다. Benjamin C. Pierce, _Types and Programming Languages_, §12.1(2002)은 값 호출에 대한 닫힌 항 약정규화 판을 제시하고, Robert Harper, _Practical Foundations for Programming Languages_, 46장(2판, 2016)은 유전적 종료(hereditary termination)를 전개한다.

# 출처와 형식화
%%%
tag := "ch30-notes"
number := false
%%%

이 장의 전개는 Tait(1967)와 Girard, Lafont, Taylor의 _Proofs and Types_ 6장을 따르며, 표기는 [람다 언어 카드](lambda-card/index.html)([C.1](lambda-card/index.html#lambda-c1), [C.3](lambda-card/index.html#lambda-c3))에 맞추었다. 전체 β-축약 규칙 이름 R-Beta, R-App1, R-App2, R-Abs와 SN-Intro는 이 책에서 붙인 것이다.

* *보조정리 30.9 (환원 가능성의 성질, CR1–CR3).* 출처: Girard–Lafont–Taylor, _Proofs and Types_, §6.2. 종이 증명만 ([§30.4](chapter-30/index.html#ch30-s4)).
* *따름정리 30.10 (변수는 환원 가능하다).* 출처: Girard–Lafont–Taylor, _Proofs and Types_, §6.2. 종이 증명만 ([§30.4](chapter-30/index.html#ch30-s4)).
* *보조정리 30.11 (약한 머리 확장).* 출처: Girard–Lafont–Taylor, _Proofs and Types_, §6.3. 종이 증명만 ([§30.4](chapter-30/index.html#ch30-s4)).
* *보조정리 30.13 (기본 보조정리).* 출처: Tait(1967); Girard–Lafont–Taylor, _Proofs and Types_, §6.3. 종이 증명만 ([§30.5](chapter-30/index.html#ch30-s5)).
* *정리 30.14 (STLC의 강정규화).* 출처: Tait(1967); Girard–Lafont–Taylor, _Proofs and Types_, Theorem 6.3. 종이 증명만 ([§30.5](chapter-30/index.html#ch30-s5)).
* *따름정리 30.15 (값 호출 평가의 종료).* 정리 30.14와 [19장, 정리 19.8](chapter-19/index.html#ch19-s3)에서 이 책이 정식화했다. 종이 증명만 ([§30.5](chapter-30/index.html#ch30-s5)).

이 장을 다루는 Lean 모듈은 아직 없으며, 번호 붙은 결과 여섯 개는 모두 종이로 증명한다.
