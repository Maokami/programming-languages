-- English SHA-256: 0ac03f08de75313e4c440d45df04d6b817374617335500a2d4dae4fb434da77d
-- Terminology SHA-256: 7fc51bd87db3bf5bebdfe15088065ccc28260885202ec15710730c77edfc32c2
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "평가 전략과 합류성" =>
%%%
tag := "ch15"
file := "chapter-15"
%%%

:::chapterGuide
*이 장에서.* 2부 · 비타입 람다 계산의 운영적 의미론. [14장](chapter-14/index.html)(바인딩과 치환) 다음, [16장](chapter-16/index.html)(환경·클로저·CEK) 앞에 놓인다.

*14장의 한계.* [14장](chapter-14/index.html)은 포획 없이 _어떻게_ 치환하는지를 알려 준다. 그러나 레덱스를 _언제_ 축약해도 되는지, 그 선택이 결과에 영향을 주는지는 다루지 않는다.

*이어지는 내용.* [16장](chapter-16/index.html)은 텍스트 치환을 환경과 클로저로 바꾸고, §15.8의 평가 문맥을 추상 기계로 구현한다. [17장](chapter-17/index.html)에서는 타입을 더한다.
:::

*Lean 4* · 종이 증명만 (15개 결과: 정리 15.8, 15.9, 15.11, 15.16; 보조정리 15.14, 15.19–15.22, 15.25, 15.27, 15.29; 따름정리 15.26, 15.28, 15.30)

# 동기: 언제 치환해도 되는가?
%%%
tag := "ch15-s1"
%%%

[14장](chapter-14/index.html#ch14-s2)의 포획 회피 치환이 있으면 호출된 함수의 본체를 계산할 수 있다. $`(\lambda x.t_{12})\,t_2`는 $`[x\mapsto t_2]t_{12}`가 된다. 그러나 치환만으로는 답할 수 없는 질문이 하나 더 있다. _함수가 인자를 쓰지 않더라도, 인자를 치환하기 전에 먼저 평가해야 하는가?_ 자기 자신으로 끝없이 한 걸음씩 가는 항 $`\Omega=(\lambda x.x\,x)\,(\lambda x.x\,x)`와, 인자를 무시하는 함수 $`\lambda y.\lambda z.z`를 생각하자. 값 호출은 $`(\lambda y.\lambda z.z)\,\Omega`의 피연산자부터 평가하므로 끝내 돌아오지 않는다. 이름 호출은 $`\Omega`를 평가하지 않은 채 치환하고, 한 걸음 만에 버린다.

이 장에서는 세 가지 질문에 답한다. (1) 두 표준 전략은 규칙으로 보았을 때, 그리고 구체적인 항 위에서 어떻게 다른가(§15.2–§15.4)? (2) 전략을 아예 없애고 _아무_ 레덱스나 축약하도록 허용하면, 선택에 따라 서로 다른 답이 나올 수 있는가? Church–Rosser 정리에 따르면 그렇지 않다(§15.5–§15.6). (3) 이 정리는 값 호출과 이름 호출에 관해 무엇을 말해 주고, 무엇을 말해 주지 않는가(§15.7)?

*표 15.A (평가 전략 한눈에 보기).*

:::table +header
*
  * 관점
  * 값 호출 $`\to`
  * 이름 호출 $`\to_{\mathrm n}`
  * 완전 $`\beta` ($`\to_\beta`)
  * 정규 순서
  * 필요 호출
*
  * 축약하는 레덱스
  * 피연산자가 값이어야 함
  * 피연산자 무관
  * 어디에 있든 모든 레덱스
  * 가장 왼쪽·가장 바깥
  * 이름 호출과 같되 피연산자를 공유
*
  * 호출 전에 피연산자를 평가하는가?
  * 그렇다
  * 결코 아니다
  * 정해져 있지 않다
  * 결코 아니다
  * 필요할 때 많아야 한 번
*
  * $`\lambda` 안으로 들어가 한 걸음 가는가?
  * 아니다
  * 아니다
  * 그렇다
  * 그렇다
  * 아니다
*
  * 다음 항이 많아야 하나인가?
  * 그렇다 (정리 15.8)
  * 그렇다 (정리 15.9)
  * 아니다 (예 15.3)
  * 그렇다 (가장 왼쪽·가장 바깥 레덱스 유일)
  * —
*
  * $`u=(\lambda y.\lambda z.z)\,\Omega\,\mathsf{id}`에서
  * 다음 항이 다시 $`u`; 발산 (정리 15.11)
  * 2걸음 만에 $`\mathsf{id}` 도달
  * $`\mathsf{id}`에 도달할 수도, 반복할 수도 있음
  * $`\mathsf{id}` 도달
  * $`\mathsf{id}` 도달
*
  * 이 책에서 다루는 정도
  * 전부
  * 전부
  * §15.5–§15.7
  * 이름만
  * 이름만
:::

# 항, 레덱스, 두 전략
%%%
tag := "ch15-s2"
%%%

*정의 15.1 (타입 없는 항과 값).* [C.1](lambda-card/index.html#lambda-c1)을 따라 항과 값은 다음과 같이 주어진다.

$$`t ::= x\mid\lambda x.t\mid t\,t\qquad\qquad v ::= \lambda x.t.`

이 장에서 값은 정확히 람다 추상이며, 메타변수 $`v,v_1,v_2`는 값만을 나타낸다. 적용은 왼쪽으로 결합한다. 항은 알파 동치를 기준으로 같은 것으로 보며([14장 정의 14.2](chapter-14/index.html#ch14-s1)), $`[x\mapsto s]t`는 포획 회피 치환이다([정의 14.6](chapter-14/index.html#ch14-s2)).

*정의 15.2 (레덱스, 축약, 평가 전략).* 적용 $`t_1\,t_2`에서 $`t_1`을 *연산자*, $`t_2`를 *피연산자*라 한다. $`(\lambda x.t_{12})\,t_2` 꼴의 항을 *레덱스*라 하고, 이를 $`[x\mapsto t_2]t_{12}`로 바꾸는 것을 레덱스를 *축약한다*고 한다. *평가 전략*은 다음에 어느 레덱스를 축약할지 정하는 한 걸음 규칙들의 집합이다.

*예 15.3 (레덱스 세 개).* $`\mathsf{id}=\lambda x.x`라 하자. 항 $`\mathsf{id}\,(\mathsf{id}\,(\lambda z.\mathsf{id}\,z))`에는 레덱스가 세 개 있다. 항 전체, 피연산자 $`\mathsf{id}\,(\lambda z.\mathsf{id}\,z)`, 그리고 람다 추상 안의 $`\mathsf{id}\,z`이다. 항 전체를 축약하면 $`[x\mapsto\mathsf{id}\,(\lambda z.\mathsf{id}\,z)]x=\mathsf{id}\,(\lambda z.\mathsf{id}\,z)`이고, 피연산자를 축약해도 같은 항이 나온다. $`\mathsf{id}\,z`를 축약하면 $`\mathsf{id}\,(\mathsf{id}\,(\lambda z.z))`가 된다. 따라서 모든 레덱스를 허용하면 이 항의 다음 항은 두 가지가 된다.

*정의 15.4 (값 호출).* 관계 $`t\to t'`은 다음 규칙들에 대해 닫힌 가장 작은 관계이다.

$$`\frac{t_1\to t_1'}{t_1\,t_2\to t_1'\,t_2}\;\textsf{E-App1}\qquad\frac{t_2\to t_2'}{v_1\,t_2\to v_1\,t_2'}\;\textsf{E-App2}\qquad\frac{}{(\lambda x.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}`

연산자를 먼저 평가하고, 연산자가 값이 되면 피연산자를 평가하며, 레덱스는 피연산자가 값일 때에만 축약한다.

*정의 15.5 (이름 호출).* 관계 $`t\to_{\mathrm n}t'`은 다음 규칙들에 대해 닫힌 가장 작은 관계이다.

$$`\frac{t_1\to_{\mathrm n}t_1'}{t_1\,t_2\to_{\mathrm n}t_1'\,t_2}\;\textsf{N-App1}\qquad\frac{}{(\lambda x.t_{12})\,t_2\to_{\mathrm n}[x\mapsto t_2]t_{12}}\;\textsf{N-AppAbs}`

피연산자를 평가하는 규칙은 하나도 없다. E-AppAbs와 N-AppAbs는 *계산 규칙*이고, 나머지는 *합동 규칙*이다.

*정의 15.6 (정규형과 경로).* 한 걸음 관계 $`R`에 대해, $`t\mathrel{R}t'`인 $`t'`이 없으면 $`t`를 $`R`-*정규형*이라 한다. $`R^*`는 $`R`-걸음 0번 이상, $`R^k`는 정확히 $`k`번이다. 이에 따라 $`\to^*`, $`\to^k`, $`\to_{\mathrm n}^*`로 쓴다.

정의 15.4–15.5의 모든 규칙은 결론의 왼쪽이 적용이므로, 변수와 람다 추상은 한 걸음도 갈 수 없다. 즉 두 전략 모두에서 _모든 값은 정규형_이다. 역은 성립하지 않는다. 열린 항 $`x\,\mathsf{id}`는 적용이지만 한 걸음도 갈 수 없으므로(연산자 $`x`는 값도 아니고 한 걸음 가지도 않는다), 값이 아닌 정규형이다.

*예 15.7 (예 15.3에 두 전략 적용).* 값 호출에서는 항 전체에 E-AppAbs를 쓸 수 없다. 피연산자가 값이 아니라 적용이기 때문이다. E-App1을 쓰려면 연산자 $`\mathsf{id}`가 한 걸음 가야 하는데, 이는 값이다. 따라서 첫 걸음은 E-AppAbs를 전제로 E-App2를 적용한 것이다(결론을 만드는 바깥 규칙이 E-App2이고, 그 전제를 E-AppAbs로 유도한다).

$$`\mathsf{id}\,(\mathsf{id}\,(\lambda z.\mathsf{id}\,z))\to\mathsf{id}\,(\lambda z.\mathsf{id}\,z)\to\lambda z.\mathsf{id}\,z.`

이름 호출에서는 N-AppAbs가 항 전체를 한 번에 축약하고, 피연산자를 있는 그대로 치환한다.

$$`\mathsf{id}\,(\mathsf{id}\,(\lambda z.\mathsf{id}\,z))\to_{\mathrm n}\mathsf{id}\,(\lambda z.\mathsf{id}\,z)\to_{\mathrm n}\lambda z.\mathsf{id}\,z.`

두 경로는 같은 항들을 지나지만, 먼저 축약하는 레덱스가 다르다. 둘 다 본체에 레덱스 $`\mathsf{id}\,z`가 남아 있는 값에서 멈춘다.

# 결정성: 다음 항은 하나뿐이다
%%%
tag := "ch15-s3"
%%%

예 15.7에서 값 호출의 첫 걸음은 하나뿐이었다. 모든 항에 대해 같은 확인이 성공한다.

*정리 15.8 (값 호출의 결정성).* 모든 $`t,t',t''`에 대해 $`t\to t'`이고 $`t\to t''`이면 $`t'=t''`이다.

*증명 전략.* 첫 번째 걸음 $`D`에 대해 유도에 대한 귀납법을 쓴다. [3장 정리 3.7](chapter-03/index.html#ch03-s2)에서처럼 두 번째 결과를 귀납 성질 _안에서_ 양화해 두어야, 두 번째 유도가 어떤 전제를 갖든 귀납가정을 그 전제에 적용할 수 있다. 각 경우의 결정적 사실은 _값은 한 걸음도 가지 않는다_는 것이다.

*증명.* $`D:t\to t'`에 대해 $`P(D)\coloneqq\forall s,\ (t\to s)\Rightarrow t'=s`로 두고, $`D`에 대한 귀납법으로 $`P(D)`를 보인다. $`s`와 $`E:t\to s`를 고정한다.

1. *E-AppAbs.* $`t=(\lambda x.t_{12})\,v_2`, $`t'=[x\mapsto v_2]t_{12}`이다. $`E`는 E-App1로 끝날 수 없다(전제가 값 $`\lambda x.t_{12}`의 한 걸음이어야 한다). E-App2로도 끝날 수 없다(전제가 값 $`v_2`의 한 걸음이어야 한다). 따라서 $`E`는 E-AppAbs로 끝나고 $`s=t'`이다.
2. *E-App1.* $`t=t_1\,t_2`, $`t'=t_1'\,t_2`이고, 전제는 $`D_1:t_1\to t_1'`, 귀납가정은 $`P(D_1):\forall s_1,\ (t_1\to s_1)\Rightarrow t_1'=s_1`이다. E-App2와 E-AppAbs는 $`t_1`이 값이어야 하지만 $`t_1`은 한 걸음 간다. 따라서 $`E`는 E-App1로 끝나고, 역전하면 $`E_1:t_1\to t_1''`과 $`s=t_1''\,t_2`를 얻는다. $`P(D_1)`을 $`E_1`에 적용하면 $`t_1'=t_1''`이므로 $`t'=s`이다.
3. *E-App2.* $`t=v_1\,t_2`, $`t'=v_1\,t_2'`이고 전제는 $`D_2:t_2\to t_2'`이다. E-App1은 $`v_1`의 한 걸음이 필요하고, E-AppAbs는 $`t_2`가 값이어야 하지만 $`t_2`는 한 걸음 간다. 따라서 $`E`는 E-App2로 끝나며 $`E_2:t_2\to t_2''`, $`s=v_1\,t_2''`이다. $`P(D_2)`로부터 $`t_2'=t_2''`이므로 $`t'=s`이다.
4. $`t\to t'`의 유도에 대해 $`P(D)`를 $`s=t''`로 적용한다. $`\square`

*정리 15.9 (이름 호출의 결정성).* 모든 $`t,t',t''`에 대해 $`t\to_{\mathrm n}t'`이고 $`t\to_{\mathrm n}t''`이면 $`t'=t''`이다.

*증명.* $`P_{\mathrm n}(D)\coloneqq\forall s,\ (t\to_{\mathrm n}s)\Rightarrow t'=s`로 두고 같은 방식으로 진행한다.

1. *N-AppAbs.* $`t=(\lambda x.t_{12})\,t_2`이다. N-App1은 값 $`\lambda x.t_{12}`의 한 걸음이 필요하므로, $`E`는 N-AppAbs로 끝나고 $`s=[x\mapsto t_2]t_{12}=t'`이다.
2. *N-App1.* $`t=t_1\,t_2`이고 $`D_1:t_1\to_{\mathrm n}t_1'`이다. N-AppAbs는 $`t_1`이 람다 추상이어야 하는데, 람다 추상은 한 걸음도 가지 않는다. 따라서 $`E`는 N-App1로 끝나며 $`E_1:t_1\to_{\mathrm n}t_1''`이고, $`P_{\mathrm n}(D_1)`로부터 $`t_1'=t_1''`이다. $`\square`

그러므로 각 전략에서 한 항으로부터의 걸음들은 단 하나의 경로를 이룬다.

# 쓰이지 않는 피연산자: 발산
%%%
tag := "ch15-s4"
%%%

$`\Omega`의 피연산자는 값이므로 E-AppAbs를 적용할 수 있고,

$$`[x\mapsto\lambda x.x\,x](x\,x)=(\lambda x.x\,x)\,(\lambda x.x\,x)=\Omega.`

따라서 $`\Omega\to\Omega`이고, 마찬가지로 $`\Omega\to_{\mathrm n}\Omega`이다. 정리 15.8과 15.9에 의해 이것이 유일한 걸음이다.

*정의 15.10 (발산).* $`t\to^*s`인 정규형 $`s`가 없으면 항 $`t`는 값 호출에서 *발산한다*. $`t\to_{\mathrm n}^*s`인 정규형이 없으면 이름 호출에서 발산한다.

발산은 “어떤 값에도 도달하지 못한다”와 같은 뜻이 _아니다_. $`x\,\mathsf{id}`는 어떤 값에도 도달하지 못하지만, 그 자체가 정규형(0걸음)이므로 발산하지 않는다.

*정리 15.11 (값 호출이 발산하는 곳에서 이름 호출은 돌아온다).* $`u=(\lambda y.\lambda z.z)\,\Omega\,\mathsf{id}`라 하자. (a) $`u\to_{\mathrm n}(\lambda z.z)\,\mathsf{id}\to_{\mathrm n}\mathsf{id}`이고, 이는 값이다. (b) $`u\to u`이고, 모든 $`k`와 $`s`에 대해 $`u\to^k s`이면 $`s=u`이다. 따라서 $`u`는 값 호출에서 발산하며, $`u`에서 도달할 수 있는 값은 없다.

*증명 전략.* (a)는 직접 계산하면 된다. (b)에서 고리 $`u\to u`를 보이는 것만으로는 무한 경로가 _하나_ 있다는 사실밖에 알 수 없다. 값에 도달하는 다른 경로를 배제하려면 결정성이 필요하고, 그다음 경로 길이에 대한 귀납법을 쓴다.

$$`\frac{\dfrac{}{(\lambda y.\lambda z.z)\,\Omega\to_{\mathrm n}\lambda z.z}\;\textsf{N-AppAbs}}{u\to_{\mathrm n}(\lambda z.z)\,\mathsf{id}}\;\textsf{N-App1}\qquad\frac{\dfrac{\dfrac{}{\Omega\to\Omega}\;\textsf{E-AppAbs}}{(\lambda y.\lambda z.z)\,\Omega\to(\lambda y.\lambda z.z)\,\Omega}\;\textsf{E-App2}}{u\to u}\;\textsf{E-App1}`

*증명.* $`u`는 $`((\lambda y.\lambda z.z)\,\Omega)\,\mathsf{id}`로 읽힌다.

1. N-AppAbs로 $`(\lambda y.\lambda z.z)\,\Omega\to_{\mathrm n}[y\mapsto\Omega](\lambda z.z)=\lambda z.z`를 얻는다. 여기서 $`z\neq y`와 $`z\notin\mathrm{FV}(\Omega)=\varnothing`을 쓴다.
2. 1단계를 전제로 N-App1을 적용하면 $`u\to_{\mathrm n}(\lambda z.z)\,\mathsf{id}`이다. $`\Omega`는 한 걸음도 가지 않고 버려진다.
3. N-AppAbs로 $`(\lambda z.z)\,\mathsf{id}\to_{\mathrm n}\mathsf{id}`를 얻고, 이는 값이다. 이로써 (a)가 증명된다.
4. E-AppAbs로 $`\Omega\to\Omega`를 얻는다.
5. 연산자 $`\lambda y.\lambda z.z`는 값이므로, 4단계를 전제로 E-App2, 이어서 E-App1을 적용하면 $`u\to u`이다.
6. 정리 15.8에 의해 $`u\to s_1`인 모든 걸음은 $`s_1=u`이다.
7. $`Q(k)\coloneqq\forall s,\ (u\to^k s)\Rightarrow s=u`로 두자. $`Q(0)`은 자명하다. $`u\to^{k+1}s`이면 이는 $`u\to s_1\to^k s`로 나뉜다. 6단계에 의해 $`s_1=u`이므로 $`Q(k)`로부터 $`s=u`이다.
8. 따라서 $`u\to^*s`인 모든 $`s`는 $`u`이고, 5단계에 의해 정규형이 아니다. 그러므로 $`u`는 발산한다. 값은 정규형이므로 도달할 수 있는 값도 없다. $`\square`

차이는 규칙 하나에 있다. N-AppAbs는 피연산자를 들여다보지 않고, E-AppAbs는 값을 요구한다. $`u`를 한 걸음만 확인해 보면, 값 호출에서 다음 항은 $`u`이고(“다음 항 없음”이 아니다), 이름 호출에서는 $`(\lambda z.z)\,\mathsf{id}`이다. 이런 한 걸음 확인이 6–8단계를 대신하지는 못한다.

*범위.* 정리 15.11은 항 하나에 관한 것이다. 이름 호출도 발산할 수 있고($`\mathsf{id}\,\Omega`, 연습문제 15.3), 둘 다 값에 도달하더라도 그 값이 다를 수 있으며(연습문제 15.2), 걸음 수가 다를 수도 있다(연습문제 15.1). 이 차이들 가운데 무엇이 합류성의 통제를 받는지는 15.7절에서 설명한다.

# 완전 β-축약과 합류성
%%%
tag := "ch15-s5"
%%%

처음 읽을 때는 한 가지 질문을 따라가자. 정리 15.11에서 이름 호출(CBN)은 $`\Omega`를 버리고 값을 돌려주지만 값 호출(CBV)은 같은 계산을 반복한다. 모든 β-축약을 허용하면 같은 항에서 갈라진 두 유한 경로가 언제나 다시 만날 수 있을까? 정리 15.16을 읽고 예 15.17에서 왜 양쪽이 한 걸음씩만 가서는 만날 수 없는지 확인하자. 이어서 [§15.6](chapter-15/index.html#ch15-s6)의 증명 지도를 따라 예 15.24의 완전 전개 $`t^*`까지 읽으면 된다. 귀납 증명은 나중에 읽고 바로 [16장의 CEK 기계](chapter-16/index.html)로 넘어가도 좋다.

전략은 대부분의 레덱스를 금지한다. 이 제한을 없애고, $`\lambda` 안에 있는 것까지 포함해 모든 레덱스를 허용해 보자. 그러면 결정성이 사라지므로(예 15.3), 질문은 이렇게 바뀐다. _서로 다른 두 선택이 화해할 수 없는 결과로 이어질 수 있는가?_

*정의 15.12 (완전 β-축약).* $`t\to_\beta t'`은 다음 규칙들에 대해 닫힌 가장 작은 관계이다.

$$`\frac{}{(\lambda x.t_{12})\,t_2\to_\beta[x\mapsto t_2]t_{12}}\;\beta\quad\frac{t_1\to_\beta t_1'}{t_1\,t_2\to_\beta t_1'\,t_2}\;\beta\textsf{-App1}\quad\frac{t_2\to_\beta t_2'}{t_1\,t_2\to_\beta t_1\,t_2'}\;\beta\textsf{-App2}\quad\frac{t\to_\beta t'}{\lambda x.t\to_\beta\lambda x.t'}\;\beta\textsf{-Abs}`

*정의 15.13 (여러 걸음 β-축약).* $`\to_\beta^*`는 $`\to_\beta`의 반사적·추이적 닫힘이다. 즉 $`t\to_\beta^*t'`은 어떤 $`k\ge 0`에 대해 $`t\to_\beta^k t'`인 것과 동치이다.

*보조정리 15.14 ($`\to_\beta^*`의 호환성).* $`t\to_\beta^*t'`이면 $`\lambda x.t\to_\beta^*\lambda x.t'`, $`t\,s\to_\beta^*t'\,s`, $`s\,t\to_\beta^*s\,t'`이다.

*증명.* 걸음 수에 대한 귀납법을 쓴다. 각 걸음은 $`\beta\textsf{-Abs}`, $`\beta\textsf{-App1}`, $`\beta\textsf{-App2}`로 끌어올린다. $`\square`

*정의 15.15 (다이아몬드 성질; 합류성).* $`t\mathrel{R}t_1`이고 $`t\mathrel{R}t_2`일 때마다 $`t_1\mathrel{R}u`이고 $`t_2\mathrel{R}u`인 $`u`가 있으면, 관계 $`R`은 *다이아몬드 성질*을 갖는다. $`R^*`가 다이아몬드 성질을 가지면 $`R`은 *합류적*이다.

*정리 15.16 (Church–Rosser).* $`\to_\beta`는 합류적이다. 즉 $`t\to_\beta^*t_1`이고 $`t\to_\beta^*t_2`이면, $`t_1\to_\beta^*u`이고 $`t_2\to_\beta^*u`인 $`u`가 있다.

*표 15.B (결정성 대 합류성).*

:::table +header
*
  * 관점
  * 결정성 (정리 15.8–15.9)
  * 합류성 (정리 15.16)
*
  * 관계
  * 한 전략, $`\to` 또는 $`\to_{\mathrm n}`
  * 완전 $`\to_\beta`
*
  * 주장
  * 다음 항은 많아야 하나
  * 어떤 두 갈래도 다시 합칠 수 있다
*
  * 한 항으로부터의 경로
  * 단 하나의 경로
  * 유한한 가지들을 다시 합칠 수 있는 갈래 나무
*
  * 증명
  * 한 걸음에 대한 유도에 대한 귀납법
  * 병렬 축약 (§15.6)
*
  * 함의
  * —
  * 정규형의 유일성 (따름정리 15.28)
:::

결정성은 합류성을 함의하지만(갈래가 아예 생기지 않으므로), 역은 성립하지 않는다.

*예 15.17 (한 걸음 다이아몬드의 실패: 레덱스 복제).* $`t=(\lambda x.x\,x)\,(\mathsf{id}\,\mathsf{id})`라 하자. 그러면

$$`t\to_\beta(\mathsf{id}\,\mathsf{id})\,(\mathsf{id}\,\mathsf{id})\quad(\beta)\qquad t\to_\beta(\lambda x.x\,x)\,\mathsf{id}\quad(\beta\textsf{-App2}).`

오른쪽 항의 다음 항은 정확히 하나, $`\mathsf{id}\,\mathsf{id}`뿐이다($`\lambda x.x\,x`와 $`\mathsf{id}`에는 레덱스가 없다). 왼쪽 항은 그 자체로는 레덱스가 아니며(연산자가 적용이다), 다음 항은 $`\mathsf{id}\,(\mathsf{id}\,\mathsf{id})`와 $`(\mathsf{id}\,\mathsf{id})\,\mathsf{id}`이다. 어느 것도 $`\mathsf{id}\,\mathsf{id}`와 같지 않고, 0걸음을 허용하더라도 두 집합 $`\{(\lambda x.x\,x)\,\mathsf{id},\ \mathsf{id}\,\mathsf{id}\}`와 $`\{(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id}),\ \mathsf{id}(\mathsf{id}\,\mathsf{id}),\ (\mathsf{id}\,\mathsf{id})\mathsf{id}\}`는 서로소이다. 따라서 $`\to_\beta`도, 그 반사적 닫힘도 다이아몬드 성질을 갖지 않는다. 원인은 바깥 레덱스를 축약하면서 레덱스 $`\mathsf{id}\,\mathsf{id}`가 _복사_되었는데, 한 걸음으로는 그 복사본 중 하나만 축약할 수 있다는 데 있다. 이 갈래는 두 걸음이면 합쳐진다. $`(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id})\to_\beta\mathsf{id}\,(\mathsf{id}\,\mathsf{id})\to_\beta\mathsf{id}\,\mathsf{id}`. 그러므로 $`\to_\beta`로 “다이아몬드를 타일처럼 이어 붙이는” 단순한 논증은 통하지 않는다.

# 병렬 축약으로 Church–Rosser 증명하기
%%%
tag := "ch15-s6"
%%%

증명 지도(15.20 → 15.25 → 15.27 → 15.16). 예 15.17의 두 복사본을 따라가 보자. 병렬 축약은 두 복사본을 함께 축약하면서도 유한한 걸음으로 도달할 수 있는 항의 집합을 그대로 유지한다. 삼각형 보조정리에 따르면 병렬 축약 한 걸음으로 얻은 항들은 모두 같은 $`t^*`로 갈 수 있다. 띠 논증으로 한 걸음과 한 경로를 다시 잇는다. 이를 반복해 두 경로를 잇고 원래의 β-축약으로 돌아오면 처치–로서 정리를 얻는다.

*증명 전략.* _이미 있는_ 레덱스들의 임의의 집합을, 모든 복사본까지 포함해 동시에 축약할 수 있는 관계 $`\Rrightarrow`를 도입한다. 그다음은 다음과 같다.

1. $`\to_\beta\subseteq{\Rrightarrow}\subseteq\to_\beta^*`이므로 $`{\Rrightarrow}^*={\to_\beta^*}`이다(보조정리 15.20).
2. $`\Rrightarrow`는 다이아몬드 성질을 갖는다. 실제로 모든 $`t\Rrightarrow s`는 하나의 고정된 항 $`t^*`에 대해 $`s\Rrightarrow t^*`를 만족한다(보조정리 15.25, 따름정리 15.26).
3. 다이아몬드 성질은 $`R`에서 $`R^*`로 올라간다(보조정리 15.27).
4. 이를 결합한다. $`{\Rrightarrow}^*`는 다이아몬드 성질을 가지며, 이는 $`\to_\beta^*`와 같다.

람다 계산에 고유한 실질적 작업은 2단계뿐이며, 여기에 치환 보조정리(보조정리 15.22)가 필요하다.

*정의 15.18 (병렬 축약).* $`t\Rrightarrow t'`은 다음 규칙들에 대해 닫힌 가장 작은 관계이다.

$$`\frac{}{x\Rrightarrow x}\;\textsf{P-Var}\quad\frac{t\Rrightarrow t'}{\lambda x.t\Rrightarrow\lambda x.t'}\;\textsf{P-Abs}\quad\frac{t_1\Rrightarrow t_1'\quad t_2\Rrightarrow t_2'}{t_1\,t_2\Rrightarrow t_1'\,t_2'}\;\textsf{P-App}\quad\frac{t_{12}\Rrightarrow t_{12}'\quad t_2\Rrightarrow t_2'}{(\lambda x.t_{12})\,t_2\Rrightarrow[x\mapsto t_2']t_{12}'}\;\textsf{P-Beta}`

*역전.* 결론의 왼쪽이 람다 추상인 규칙은 P-Abs뿐이다. 따라서 $`\lambda x.t\Rrightarrow w`이면 (알파 동치로 같은 묶인 변수 $`x`를 고르면) $`t\Rrightarrow t'`이면서 $`w=\lambda x.t'`이다.

*보조정리 15.19 (반사성).* 모든 $`t`에 대해 $`t\Rrightarrow t`이다.

*증명.* P-Var, P-Abs, P-App를 써서 $`t`에 대한 구조적 귀납법으로 보인다. $`\square`

*보조정리 15.20 (샌드위치).* $`\to_\beta\subseteq{\Rrightarrow}\subseteq\to_\beta^*`이다. 따라서 $`t\Rrightarrow^*t'`은 $`t\to_\beta^*t'`과 동치이다.

*증명.*

1. $`\to_\beta\subseteq\Rrightarrow`: $`\to_\beta`에 대해 유도에 대한 귀납법을 쓴다. 규칙 $`\beta`는 보조정리 15.19에서 전제를 얻은 P-Beta이다. 각 합동 규칙은 P-Abs나 P-App이며, 바뀌지 않는 부분에는 보조정리 15.19를 쓴다.
2. $`{\Rrightarrow}\subseteq\to_\beta^*`: $`\Rrightarrow`에 대해 유도에 대한 귀납법을 쓴다. P-Var는 0걸음이다. P-Abs와 P-App는 보조정리 15.14와 추이성으로 처리한다. P-Beta는 귀납가정과 보조정리 15.14로 $`(\lambda x.t_{12})\,t_2\to_\beta^*(\lambda x.t_{12}')\,t_2'`을 얻은 다음, $`\beta`-걸음 한 번으로 $`[x\mapsto t_2']t_{12}'`에 이른다.
3. 1과 2의 반사적·추이적 닫힘을 취하면 $`\to_\beta^*\subseteq{\Rrightarrow}^*\subseteq(\to_\beta^*)^*=\to_\beta^*`이다. $`\square`

$`\Rrightarrow`는 추이적이지 않다(연습문제 15.6). 증명 전략의 3단계가 필요한 이유가 바로 이것이다.

*보조정리 15.21 (치환의 합성).* $`x\neq y`이고 $`y\notin\mathrm{FV}(s)`이면 $`[x\mapsto s][y\mapsto w]t=[y\mapsto[x\mapsto s]w][x\mapsto s]t`이다.

:::disclosure
2차 심화 읽기: 치환 합성의 세부 귀납 케이스

*증명 개요.* $`\mathrm{size}(t)`에 대한 귀납법을 쓴다. (1) $`t=x`: 양변 모두 $`s`이다. 오른쪽에서는 $`y\notin\mathrm{FV}(s)`이므로 [14장 보조정리 14.9](chapter-14/index.html#ch14-s3)에 의해 $`[y\mapsto[x\mapsto s]w]s=s`를 쓴다. (2) $`t=y`: 양변 모두 $`[x\mapsto s]w`이다. (3) $`z\notin\{x,y\}`인 $`t=z`: 양변 모두 $`z`이다. (4) 적용: 두 부분에 귀납가정을 쓴다. (5) $`t=\lambda z.t_1`: $`z`를 $`x,y,s,w`와 $`t_1`에 대해 새 이름으로 바꾸자. [14장 보조정리 14.5](chapter-14/index.html#ch14-s1)에 따르면 이름을 바꿔도 크기는 그대로다. 이제 두 치환을 $`\lambda z` 안으로 밀어 넣어도 이름을 더 바꿀 필요가 없다. 이름을 바꾼 본체에 귀납가정을 적용한다. $`\square`
:::

*보조정리 15.22 (병렬 치환).* $`t\Rrightarrow t'`이고 $`s\Rrightarrow s'`이면 $`[x\mapsto s]t\Rrightarrow[x\mapsto s']t'`이다.

*증명 전략.* $`s,s'`을 고정하고 $`t\Rrightarrow t'`의 유도에 대한 귀납법을 쓴다. 묶인 변수는 $`x`와 다르게 고르고 $`\mathrm{FV}(s)\cup\mathrm{FV}(s')`에 속한 이름도 피한다. 그러면 이름을 바꾸지 않고도 람다 추상 안으로 치환을 밀어 넣을 수 있다.

:::disclosure
2차 심화 읽기: 병렬 치환의 세부 귀납 케이스

*증명.*

1. *P-Var, $`t=t'=x`.* $`[x\mapsto s]x=s\Rrightarrow s'=[x\mapsto s']x`이다.
2. *P-Var, $`t=t'=z\neq x`.* 양변 모두 $`z`이므로 P-Var를 쓴다.
3. *P-Abs.* $`t=\lambda y.t_1`, $`t'=\lambda y.t_1'`이다. $`y`를 그렇게 골랐으므로 $`[x\mapsto s]t=\lambda y.[x\mapsto s]t_1`이고 $`t'`도 마찬가지이다. 귀납가정과 P-Abs로 마무리한다.
4. *P-App.* 두 부분에 귀납가정을 쓰고 P-App를 적용한다.
5. *P-Beta.* $`t=(\lambda y.t_{12})\,t_2`, $`t'=[y\mapsto t_2']t_{12}'`이다. 그러면 $`[x\mapsto s]t=(\lambda y.[x\mapsto s]t_{12})\,([x\mapsto s]t_2)`이다. 귀납가정으로 $`[x\mapsto s]t_{12}\Rrightarrow[x\mapsto s']t_{12}'`과 $`[x\mapsto s]t_2\Rrightarrow[x\mapsto s']t_2'`을 얻으므로, P-Beta에 의해 $`[x\mapsto s]t\Rrightarrow[y\mapsto[x\mapsto s']t_2'][x\mapsto s']t_{12}'`이다. 보조정리 15.21($`y\neq x`, $`y\notin\mathrm{FV}(s')`)에 의해 이는 $`[x\mapsto s'][y\mapsto t_2']t_{12}'=[x\mapsto s']t'`과 같다. $`\square`
:::

*정의 15.23 (완전 전개).* $`t`에 있는 모든 레덱스를 축약한 항 $`t^*`를 구조적 재귀로 정의한다.

$$`x^*=x\qquad(\lambda x.t)^*=\lambda x.t^*\qquad((\lambda x.t_{12})\,t_2)^*=[x\mapsto t_2^*]t_{12}^*\qquad(t_1\,t_2)^*=t_1^*\,t_2^*\ \text{ if }t_1\text{ is not an abstraction.}`

*예 15.24.* 예 15.17의 $`t`에 대해 $`(\mathsf{id}\,\mathsf{id})^*=[x\mapsto\mathsf{id}]x=\mathsf{id}`이므로 $`t^*=[x\mapsto\mathsf{id}](x\,x)=\mathsf{id}\,\mathsf{id}`이다. 실제로 두 한 걸음 축약 결과 모두 병렬 걸음 한 번으로 여기에 도달한다. $`(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id})\Rrightarrow\mathsf{id}\,\mathsf{id}`(P-Beta 두 개를 전제로 둔 P-App), $`(\lambda x.x\,x)\,\mathsf{id}\Rrightarrow\mathsf{id}\,\mathsf{id}`(P-Beta).

왜 $`\mathsf{id}\,\mathsf{id}`에서 멈출까? $`x\,x`의 두 자리에 $`\mathsf{id}`를 넣을 때 비로소 이 적용이 레덱스가 된다. 완전 전개는 원래 항에 있던 레덱스를 축약한다. 따라서 두 경로가 만나는 곳에 새 레덱스가 남을 수 있다.

*보조정리 15.25 (삼각형).* $`t\Rrightarrow s`이면 $`s\Rrightarrow t^*`이다.

*증명 전략.* $`t\Rrightarrow s`의 유도에 대한 귀납법을 쓴다. 적용의 연산자가 람다 추상인지에 따라 $`t^*`를 구하는 식이 달라진다. 따라서 P-App을 두 경우로 나눈다.

:::disclosure
2차 심화 읽기: 완전 전개와 삼각형 보조정리의 세부 귀납 케이스

*증명.*

1. *P-Var.* $`s=x=t^*`이므로 P-Var를 쓴다.
2. *P-Abs.* $`t=\lambda x.t_1`, $`s=\lambda x.s_1`이다. 귀납가정으로 $`s_1\Rrightarrow t_1^*`이고, P-Abs로 $`s\Rrightarrow\lambda x.t_1^*=t^*`이다.
3. *P-App, $`t_1`이 람다 추상이 아닐 때.* $`t^*=t_1^*\,t_2^*`이다. 귀납가정 $`s_1\Rrightarrow t_1^*`, $`s_2\Rrightarrow t_2^*`와 P-App를 쓴다.
4. *P-App, $`t_1=\lambda x.t_{12}`일 때.* 정의 15.18 뒤의 역전 설명에 의해(알파 동치로 묶인 변수를 $`x`로 맞추면), $`t_{12}\Rrightarrow s_{12}`이면서 $`s_1=\lambda x.s_{12}`이다. $`t_1\Rrightarrow s_1`에 대한 귀납가정으로 $`\lambda x.s_{12}\Rrightarrow(\lambda x.t_{12})^*=\lambda x.t_{12}^*`를 얻는다. 같은 역전 설명을 묶인 이름 $`x`로 다시 적용하면 $`s_{12}\Rrightarrow t_{12}^*`이다. 여기에 $`s_2\Rrightarrow t_2^*`를 더해 P-Beta를 쓰면 $`s=(\lambda x.s_{12})\,s_2\Rrightarrow[x\mapsto t_2^*]t_{12}^*=t^*`이다.
5. *P-Beta.* $`t=(\lambda x.t_{12})\,t_2`, $`s=[x\mapsto s_2]s_{12}`이다. 귀납가정 $`s_{12}\Rrightarrow t_{12}^*`, $`s_2\Rrightarrow t_2^*`에 보조정리 15.22를 쓰면 $`s\Rrightarrow[x\mapsto t_2^*]t_{12}^*=t^*`이다. $`\square`
:::

*따름정리 15.26 ($`\Rrightarrow`의 다이아몬드).* $`t\Rrightarrow t_1`이고 $`t\Rrightarrow t_2`이면 $`t_1\Rrightarrow t^*`이고 $`t_2\Rrightarrow t^*`이다. $`\square`

*보조정리 15.27 (다이아몬드는 $`R^*`로 올라간다).* $`R`이 다이아몬드 성질을 가지면 $`R^*`도 그렇다.

*증명 전략.* 먼저 $`R` 한 걸음과 $`n`걸음으로 갈라진 두 경로를 다시 잇는다(띠). 이 결과를 써서 한 걸음이던 쪽의 경로 길이에 대해 귀납한다. 정리 15.8에서처럼 귀납 성질 안에서 시작 항과 다른 경로를 모두 양화한다.

:::disclosure
2차 심화 읽기: 띠와 타일 깔기의 세부 귀납 케이스

*증명.*

1. *띠.* 모든 $`n`에 대해, $`t\mathrel{R}s_1`이고 $`t\mathrel{R^n}s_2`이면 $`s_1\mathrel{R^n}w`이고 $`s_2\mathrel{R}w`인 $`w`가 있다. $`n`에 대한 귀납법을 쓴다. $`0`이면 $`w=s_1`로 잡는다. $`n+1`이면 $`t\mathrel{R^n}s_2'\mathrel{R}s_2`로 쓴다. 귀납가정으로 $`s_1\mathrel{R^n}w'`, $`s_2'\mathrel{R}w'`인 $`w'`을 얻는다. 이제 $`s_2'`에서 다이아몬드 성질을 적용해 $`w'\mathrel{R}w`, $`s_2\mathrel{R}w`인 $`w`를 얻는다.
2. *타일 깔기.* $`T(m)\coloneqq\forall t,s_1,n,s_2,\ (t\mathrel{R^m}s_1\wedge t\mathrel{R^n}s_2)\Rightarrow\exists w,\ s_1\mathrel{R^n}w\wedge s_2\mathrel{R^m}w`로 두자. $`T(0)`: $`w=s_2`로 잡는다. $`m+1`이면 $`t\mathrel{R}s_1'\mathrel{R^m}s_1`로 쓴다. 1단계로 $`s_1'\mathrel{R^n}w'`, $`s_2\mathrel{R}w'`인 $`w'`을 얻는다. 시작 항을 $`s_1'`으로 하여 $`T(m)`을 쓰면 $`s_1\mathrel{R^n}w`, $`w'\mathrel{R^m}w`인 $`w`를 얻는다. 마지막 두 경로를 이으면 $`s_2\mathrel{R^{m+1}}w`이다. $`\square`
:::

*정리 15.16의 증명.* $`t\to_\beta^*t_1`이고 $`t\to_\beta^*t_2`라 하자. 보조정리 15.20에 의해 $`t\Rrightarrow^*t_1`, $`t\Rrightarrow^*t_2`이다. 따름정리 15.26과 보조정리 15.27에 의해 $`t_1\Rrightarrow^*u`, $`t_2\Rrightarrow^*u`인 $`u`가 있고, 보조정리 15.20으로 이를 다시 $`\to_\beta^*`로 바꾼다. $`\square`

# 귀결: 정규형과 전략
%%%
tag := "ch15-s7"
%%%

*따름정리 15.28 (정규형의 유일성).* $`t\to_\beta^*n_1`이고 $`t\to_\beta^*n_2`이며 $`n_1,n_2`가 모두 $`\to_\beta`-정규형이면 $`n_1=n_2`이다.

*증명.* 정리 15.16에 의해 $`n_i\to_\beta^*u`인 $`u`가 있다. 정규형에서 나가는 경로는 0걸음뿐이므로 $`n_1=u=n_2`이다. $`\square`

*보조정리 15.29 (전략은 완전 β의 부분 관계이다).* $`t\to t'`이면 $`t\to_\beta t'`이고, $`t\to_{\mathrm n}t'`이면 $`t\to_\beta t'`이다.

*증명.* 유도에 대한 귀납법을 쓴다. E-AppAbs와 N-AppAbs는 $`\beta`의 사례이고, E-App1과 N-App1은 $`\beta\textsf{-App1}`, E-App2는 $`\beta\textsf{-App2}`이다. $`\square`

*따름정리 15.30 (전략들은 합류를 기준으로 일치한다).* $`t\to^*v_1`이고 $`t\to_{\mathrm n}^*v_2`이면 $`v_1\to_\beta^*u`이고 $`v_2\to_\beta^*u`인 $`u`가 있다. 나아가 $`v_1,v_2`가 $`\to_\beta`-정규형이면 $`v_1=v_2`이다.

*증명.* 보조정리 15.29로 $`t\to_\beta^*v_i`를 얻고, 정리 15.16과 따름정리 15.28을 적용한다. $`\square`

*예 15.31.* $`(\lambda x.\lambda y.x)\,(\mathsf{id}\,\mathsf{id})`에 대해 값 호출은 $`\lambda y.\mathsf{id}`를, 이름 호출은 $`\lambda y.\mathsf{id}\,\mathsf{id}`를 돌려준다(연습문제 15.2). 두 전략 모두 $`\lambda` 안으로 들어가지 않으므로 이 둘은 서로 다른 값이다. 그러나 따름정리 15.30이 예측하듯 $`\beta\textsf{-Abs}`에 의해 $`\lambda y.\mathsf{id}\,\mathsf{id}\to_\beta\lambda y.\mathsf{id}`이다.

*표 15.C (합류성이 전략에 관해 말하는 것과 말하지 않는 것).*

:::table +header
*
  * 합류성이 함의하는 것
  * 합류성이 함의하지 않는 것
*
  * $`\beta`-정규형에 도달한다면, 어느 레덱스를 고르든 그 정규형은 같다 (따름정리 15.28)
  * 주어진 전략이 정규형을 찾는다는 것: $`u`의 $`\beta`-정규형은 $`\mathsf{id}`이지만 값 호출은 발산한다 (정리 15.11)
*
  * 값 호출과 이름 호출의 결과는 $`\beta`로 합칠 수 있다 (따름정리 15.30)
  * 값 호출과 이름 호출이 같은 값을 돌려준다는 것 (예 15.31)
*
  * 어떤 전략도 다른 전략과 다른 $`\beta`-정규형에 도달할 수 없다
  * 걸음 수에 관한 어떤 것도 (연습문제 15.1, 15.5)
:::

이 밖에 표준적이지만 이 책에서 증명하지 않는 사실이 두 가지 있다. (i) *정규화 정리:* $`t`가 $`\beta`-정규형을 가지면, 정규 순서(가장 왼쪽·가장 바깥) 축약은 그 정규형에 도달한다(Barendregt 1984). (ii) *Plotkin 정리:* 닫힌 항이 값 호출에서 값에 도달하면 이름 호출에서도 값에 도달한다(Plotkin 1975, 표준화를 이용). 따라서 전략을 맞바꾼 상태에서 $`u`처럼 행동하는 닫힌 항은 없다.

# 범위와 16장으로의 다리
%%%
tag := "ch15-s8"
%%%

두 전략 모두 합동 규칙을 따라 내려가며 다음 레덱스의 위치를 찾는다. 이것을 구멍 $`\square` 하나를 가진 항, 곧 *평가 문맥*으로 한 번에 쓸 수 있다.

$$`\text{CBN: }\mathcal E::=\square\mid\mathcal E\,t\qquad\text{CBV: }\mathcal E::=\square\mid\mathcal E\,t\mid v\,\mathcal E.`

한 걸음을 내디딜 때는 항을 $`\mathcal E[r]`로 분해한다. 여기서 $`r`은 전략이 정한 레덱스다. 그 자리에서 $`r`을 축약하면 다음 항이 하나로 정해진다. [16장](chapter-16/index.html)에서는 이 분해가 유일한 이유를 밝힌다. 또 예 15.17과 연습문제 15.5에서 본 치환의 복사 비용을 줄이기 위해 환경과 클로저를 쓰는 CEK 기계를 도입한다. 필요 호출은 이름 호출에 공유를 더한다. 여기에 필요한 저장소는 이 장에서 다루지 않는다.

여기서 분해의 유일성은 따로 증명해야 한다. 결정성만으로는 다음 항이 있다면 하나라는 사실만 알 수 있다. 서로 다른 위치의 레덱스를 축약해도 같은 항을 얻을 수 있기 때문이다. 값 호출에서 닫힌 적용을 분해할 때는 문맥 문법에 따라 먼저 연산자를 본다. 연산자가 값이면 피연산자를 보고, 둘 다 값이면 적용 자체를 축약한다. [정의 16.6과 보조정리 16.8](chapter-16/index.html#ch16-s4)에서 각각 문맥 규칙을 제시하고 유일 분해를 증명한다.

# 연습문제
%%%
tag := "ch15-s9"
number := false
%%%

규칙 이름을 적을 때에는 예 15.7처럼 각 걸음을 “전제 규칙을 바탕으로 결론을 만드는 바깥 규칙”의 관계가 드러나도록 쓴다.

*15.1.* $`(\lambda x.x\,x)\,(\mathsf{id}\,\mathsf{id})`를 두 전략으로 평가하라. 각 걸음의 규칙 이름을 쓰고 걸음 수를 세어라. 이름 호출은 몇 번째 걸음에서 피연산자를 복사하는가?

*15.2.* $`(\lambda x.\lambda y.x)\,(\mathsf{id}\,\mathsf{id})`를 두 전략으로 값에 도달할 때까지 평가하라. 두 값은 같은 항인가?

*15.3.* $`\mathsf{id}\,\Omega`는 두 전략 모두에서 발산하고, $`\lambda z.\Omega`는 어느 전략에서도 발산하지 않음을 보여라. 그다음 (a) 정의 15.4–15.5의 어떤 특징 때문에 본체 안의 $`\Omega`에 도달하지 못하는지 설명하고, (b) 그것을 허용하는 추론 규칙 하나를 정의 15.4의 형식으로 써라.

*15.4.* $`t=(\lambda y.\lambda z.y)\,\Omega`라 하자. $`t`와 $`t\,\mathsf{id}`를 두 전략으로 따라가 보라. 네 가지 평가 가운데 값에 도달하는 것은 어느 것인가?

*15.5 (복사의 비용).* $`A_0=\mathsf{id}`, $`A_{k+1}=\mathsf{id}\,A_k`라 하자. $`(\lambda x.x\,x)\,A_k`가 $`\mathsf{id}`에 도달하기까지의 걸음 수를 두 전략에서 각각 세어라.

*15.6.* $`\Rrightarrow`가 추이적이지 않음을 보여라. 즉 $`t\Rrightarrow t_1\Rrightarrow t_2`이지만 $`t\Rrightarrow t_2`는 아닌 예를 찾아라.

*15.7.* 보조정리 15.19를 증명하고, 보조정리 15.22의 3번 경우를 자세히 쓰면서 $`y\notin\mathrm{FV}(s)\cup\mathrm{FV}(s')`라는 선택이 정확히 어디에 쓰이는지 설명하라.

::::proofExercise
정리 15.11(양쪽 모두)과 보조정리 15.25의 4번 경우($`t_1=\lambda x.t_{12}`)를 증명하라. $`u=(\lambda y.\lambda z.z)\,\Omega\,\mathsf{id}`를 이름 호출과 값 호출로 추적하고, 결정성과 경로 길이에 대한 귀납법으로 값 호출이 결코 $`u`를 벗어나지 못함을 보인 뒤, 삼각형 보조정리가 P-App 레덱스 경우를 P-Beta로 어떻게 닫는지 확인하라.

:::disclosure
증명 개요

정리 15.11: N-App1 안의 N-AppAbs가 $`\Omega`를 평가하지 않고 버리며, 두 번째 N-AppAbs가 $`\mathsf{id}`를 준다. 값 호출에서는 E-AppAbs가 $`\Omega\to\Omega`를 주고 E-App2와 E-App1이 이를 $`u\to u`로 올린다. 정리 15.8에 의해 이것이 $`u`에서 나가는 유일한 걸음이며, $`k`에 대한 귀납법으로 $`Q(k)\coloneqq\forall s,\ (u\to^k s)\Rightarrow s=u`를 증명한다. 보조정리 15.25의 4번 경우: 알파 동치로 묶인 변수 $`x`를 맞추어 $`\lambda x.t_{12}\Rrightarrow s_1`의 역전과 귀납가정 $`\lambda x.s_{12}\Rrightarrow\lambda x.t_{12}^*`의 역전을 차례로 적용한 뒤, $`s_2\Rrightarrow t_2^*`와 함께 P-Beta를 적용한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch15-s10"
number := false
%%%

*정의 · 10분.* 표 15.A를 보며 정의 15.4, 15.5, 15.12를 비교한다. 칠판에서 예 15.7을 계산하고, 모든 값이 정규형인 반면 $`x\,\mathsf{id}`는 값이 아닌 정규형인 까닭을 확인한다.

*공동 증명 · 30분.* 정리 15.8(값 호출의 결정성)과 정리 15.11($`u`가 값 호출에서는 발산하고 이름 호출에서는 $`\mathsf{id}`를 돌려줌)을 증명한다. 이어서 예 15.17(한 걸음 $`\to_\beta`가 다이아몬드에 실패하는 이유)을 짚고 보조정리 15.25(병렬 축약의 삼각형 보조정리)를 증명하면서, 따름정리 15.26과 보조정리 15.27이 정리 15.16을 어떻게 조립하는지 확인한다. _칠판 핵심:_ 정리 15.11과 보조정리 15.25만 칠판에서 증명한다. 보조정리 15.19–15.22와 15.27은 독학 읽기로 지정한다.

*증명 검토 · 20분.* 연습문제 15.1, 15.2, 15.6을 표 15.C와 대조한다. “합류성은 값 호출과 이름 호출의 종료성이 일치함을 뜻한다”는 오해가 표 15.C의 어느 열에서 반박되는지 묻는다.

*진행자 힌트.* 칠판에서 두 구별을 선명하게 유지한다. _결정성 대 합류성_(표 15.B)과 _값 대 정규형_이다. 후자는 $`x\,\mathsf{id}`가 발산하지 않는 이유와 예 15.31이 서로 다른 두 값을 돌려주면서도 $`\to_\beta`로 합쳐지는 이유를 함께 설명한다.

# 해답과 더 읽을거리
%%%
tag := "ch15-s11"
number := false
%%%

*15.1.* 값 호출, 3걸음: E-AppAbs를 전제로 E-App2를 적용해 $`(\lambda x.x\,x)\,\mathsf{id}`; E-AppAbs로 $`\mathsf{id}\,\mathsf{id}`; E-AppAbs로 $`\mathsf{id}`. 이름 호출, 4걸음: 1번째 걸음에서 N-AppAbs가 피연산자를 복사해 $`(\mathsf{id}\,\mathsf{id})(\mathsf{id}\,\mathsf{id})`가 되고, 이어서 N-AppAbs를 전제로 N-App1을 적용; N-AppAbs; N-AppAbs. 둘 다 $`\mathsf{id}`에 도달한다.

*15.2.* 값 호출: $`\to(\lambda x.\lambda y.x)\,\mathsf{id}\to\lambda y.\mathsf{id}`. 이름 호출: 한 걸음 만에 $`\to_{\mathrm n}\lambda y.\mathsf{id}\,\mathsf{id}`. 서로 다른 항이다. 예 15.31을 보라.

*15.3.* 값 호출: $`\Omega\to\Omega`를 전제로 E-App2를 적용하면 $`\mathsf{id}\,\Omega\to\mathsf{id}\,\Omega`이고, 정리 15.11의 6–8단계가 그대로 적용된다. 이름 호출: $`\mathsf{id}\,\Omega\to_{\mathrm n}\Omega`이며, 정리 15.9에 의해 이것은 반복한다. $`\lambda z.\Omega`는 값이므로 0걸음에 정규형이다. (a) 모든 결론의 왼쪽이 적용이어서, $`\lambda` 안으로 들어가 한 걸음 가는 규칙이 없다. (b) 예를 들어 $`\dfrac{t\to t'}{\lambda x.t\to\lambda x.t'}`. 이 규칙이 있으면 $`\lambda z.\Omega`는 반복한다.

*15.4.* 이름 호출: $`t\to_{\mathrm n}\lambda z.\Omega`이고 이는 값이다. $`t\,\mathsf{id}\to_{\mathrm n}(\lambda z.\Omega)\,\mathsf{id}\to_{\mathrm n}\Omega`이고, 이후 발산한다. 값 호출: $`t\to t`이고 $`t\,\mathsf{id}\to t\,\mathsf{id}`이므로 둘 다 발산한다. 값에 도달하는 것은 $`t`에 대한 이름 호출뿐이다.

*15.5.* 귀납법으로 보면 $`A_k`는 어느 전략에서든 정확히 $`k`걸음 만에 $`\mathsf{id}`에 도달한다. 값 호출: $`k+2`걸음. 이름 호출: $`1+k+1+k=2k+2`걸음. 연습문제 15.1은 $`k=1`인 경우이다.

*15.6.* $`(\lambda x.x\,x)\,\mathsf{id}\Rrightarrow\mathsf{id}\,\mathsf{id}\Rrightarrow\mathsf{id}`이다. 그러나 $`(\lambda x.x\,x)\,\mathsf{id}`의 병렬 축약 결과는 자기 자신과 $`\mathsf{id}\,\mathsf{id}`뿐이다. 레덱스 $`\mathsf{id}\,\mathsf{id}`는 그 걸음에 의해 _생겨난_ 것이지, 원래 있던 것이 아니기 때문이다.

*15.7.* 힌트: $`y`를 그렇게 고르지 않으면 $`[x\mapsto s](\lambda y.t_1)`은 먼저 $`y`의 이름을 바꾸게 되고, 이름이 바뀐 본체에는 귀납가정을 곧바로 적용할 수 없다. 알파 동치 덕분에 대표 항을 골라 쓸 수 있다.

*더 읽을거리.*

* H. P. Barendregt, _The Lambda Calculus: Its Syntax and Semantics_ (North-Holland, 1984): 합류성, 표준화, 정규화를 완전한 일반성으로 다룬다.
* M. Takahashi, “Parallel reductions in $`\lambda`-calculus”, _Information and Computation_ 118 (1995): §15.6에서 따른 완전 전개(삼각형) 증명.
* G. D. Plotkin, “Call-by-name, call-by-value and the $`\lambda`-calculus”, _Theoretical Computer Science_ 1 (1975): §15.7의 Plotkin 정리.
* D. Kozen, Church–Rosser의 짧은 다른 증명 ([PDF](https://www.cs.cornell.edu/kozen/Papers/ChurchRosser.pdf)).
* B. C. Pierce, _Types and Programming Languages_ (TAPL), §§5.1–5.3. [원전 절](lambda-card/index.html#lambda-sources)

# 출처와 형식화
%%%
tag := "ch15-notes"
number := false
%%%

TAPL §5.1은 전략들을 비교하고, §5.3은 값 호출 규칙을 제시한다. $`\Omega`와 “발산”은 TAPL §5.2에서 가져왔다. Church–Rosser의 병렬 축약 증명은 Takahashi(1995)와 Barendregt(1984)를 따른다. 이 장에서는 Lean 선언을 인용하지 않는다. [원전 절](lambda-card/index.html#lambda-sources)

* *정리 15.8 (값 호출의 결정성).* 자체 진술 (TAPL §3.5와 대응). 종이 증명만 ([§15.3](chapter-15/index.html#ch15-s3)).
* *정리 15.9 (이름 호출의 결정성).* 자체 진술. 종이 증명만 ([§15.3](chapter-15/index.html#ch15-s3)).
* *정리 15.11 (값 호출이 발산하는 곳에서 이름 호출은 돌아온다).* 자체 진술. 종이 증명만 ([§15.4](chapter-15/index.html#ch15-s4)).
* *보조정리 15.14 ($`\to_\beta^*`의 호환성).* 자체 진술. 종이 증명만 ([§15.5](chapter-15/index.html#ch15-s5)).
* *정리 15.16 (Church–Rosser).* 원전: Barendregt (1984) / Takahashi (1995). 종이 증명만 ([§15.6](chapter-15/index.html#ch15-s6)).
* *보조정리 15.19 (반사성).* 원전: Takahashi (1995). 종이 증명만 ([§15.6](chapter-15/index.html#ch15-s6)).
* *보조정리 15.20 (샌드위치).* 원전: Takahashi (1995). 종이 증명만 ([§15.6](chapter-15/index.html#ch15-s6)).
* *보조정리 15.21 (치환의 합성).* 원전: Barendregt (1984). 종이 증명만 (개요, [§15.6](chapter-15/index.html#ch15-s6)).
* *보조정리 15.22 (병렬 치환).* 원전: Takahashi (1995). 종이 증명만 ([§15.6](chapter-15/index.html#ch15-s6)).
* *보조정리 15.25 (삼각형).* 원전: Takahashi (1995). 종이 증명만 ([§15.6](chapter-15/index.html#ch15-s6)).
* *따름정리 15.26 ($`\Rrightarrow`의 다이아몬드).* 원전: Takahashi (1995). 종이 증명만 ([§15.6](chapter-15/index.html#ch15-s6)).
* *보조정리 15.27 (다이아몬드는 $`R^*`로 올라간다).* 원전: Barendregt (1984). 종이 증명만 ([§15.6](chapter-15/index.html#ch15-s6)).
* *따름정리 15.28 (정규형의 유일성).* 자체 진술. 종이 증명만 ([§15.7](chapter-15/index.html#ch15-s7)).
* *보조정리 15.29 (전략은 완전 β의 부분 관계이다).* 자체 진술. 종이 증명만 ([§15.7](chapter-15/index.html#ch15-s7)).
* *따름정리 15.30 (전략들은 합류를 기준으로 일치한다).* 자체 진술. 종이 증명만 ([§15.7](chapter-15/index.html#ch15-s7)).
