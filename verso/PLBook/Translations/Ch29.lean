-- English SHA-256: 564efafb403f0b91857beb0502597a35433f5da282e57874e6741615aed46ce5
-- Terminology SHA-256: 0ed2ef9d31d99bbbe81e3c83b91b130d2d7144768d67ba1f81a255a13b6bd49a
import PLBook.Disclosure
import PLBook.Lambda.Safety

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "2부 결말: 타입 안전성이 말하는 것과 말하지 않는 것" =>
%%%
tag := "ch29"
file := "chapter-29"
%%%

:::chapterGuide
*이 장에서.* 2부(람다 계산, 타입 시스템, 제어와 효과)의 결말로 [14–28장](chapter-14/index.html)의 바인딩, 평가 전략, CEK 기계, Bool·Nat의 안전성, 함수, 곱과 합, `fix`와 재귀 타입, 추론, `let` 다형성, 서브타이핑, 참조, System F, 예외와 CPS, 선형·소유권 타입을 마무리한다.

*이 장의 목표.* 2부 안전성 정리에 숨어 있던 전제를 모두 되살리고, 진행과 보존에서 다단계 안전성을 한 번 완전하게 유도하며([`Safety.lean`](lean/Safety.html)으로 검증), 타입이 있는 프로그램 하나를 두 정리에 단계별로 통과시키고 안전성이 보장하지 않는 것을 정확히 나열한다.

*이어지는 내용.* 안전성이 보장하지 않는 각 성질은 3부의 질문이 된다. 종료([30장](chapter-30/index.html)), 구현의 동치([31장](chapter-31/index.html)), 초기 대수와 접기([32장](chapter-32/index.html)), 영역과 PCF([33–34장](chapter-33/index.html)), 계산적 적절성과 완전 추상화([35–37장](chapter-35/index.html))가 그것이다.
:::

작업 예는 곱과 합이 포함된 25장의 구문 주도 저장소 언어에서 계산한다. 경로 안전성의 공통 증명을 제시하고 전제를 표로 모은다. 포섭, 예외 결과, 자원 사용은 각기 다른 조건을 요구하므로 행마다 전제가 달라진다. 번호 붙은 정리 세 개 중 공통 경로 정리와 그 17·19–20장 사례를 Lean 4로 검증한다. 저장소 결과는 종이로 다룬다.

*Lean 4* · [Safety.lean](lean/Safety.html) (번호 붙은 정리 3개 중 1개 Lean으로 검사됨: 정리 29.4를 일반 `safety`와 `safety_nsteps`로 증명하고 17장과 19–20장에 인스턴스화; 저장소가 있는 재진술 정리 29.2–29.3은 종이 증명으로 남아 있음; [출처와 형식화](chapter-29/index.html#ch29-notes) 참고).

# 동기: 프로그램 하나, 숨은 전제 여럿
%%%
tag := "ch29-s0"
%%%

다음 프로그램을 보자.

$$`u=\mathsf{case}\ (\mathsf{inr}\ (\mathsf{ref}\ 0)\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat})\ \mathsf{of}\ \mathsf{inl}\ y\Rightarrow\{y,\mathsf{ref}\ y\}\mid\mathsf{inr}\ x\Rightarrow\{{!}x,x\}`

이 프로그램의 타입은 $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`이다. 빈 저장소에서 시작하면 셀 하나를 할당하고, 오른쪽 가지를 고르고, 셀을 읽은 뒤 쌍에서 멈춘다. 타입 안전성은 이런 실행이 막히지 않는다고 말한다.

빈 저장소에서 출발하자. 첫 걸음은 `ref 0`을 새 위치 $`\ell`로 바꾼다. 저장소에는 $`\ell\mapsto 0`을, 저장소 타입에는 $`\ell{:}\mathsf{Nat}`을 추가한다. 표를 읽으며 어느 행이 이 확장을 뒷받침하는지, 각 행이 어떤 최종 상태를 허용하는지 찾아보자. 이 실행의 최종 쌍은 수 0과 위치 자체를 담는다.

이 한 문장 뒤에는 많은 것이 숨어 있다. 그 근거인 안전성 표의 행들은 [17장](chapter-17/index.html), [19장](chapter-19/index.html), [20장](chapter-20/index.html), [23장](chapter-23/index.html), [25장](chapter-25/index.html)에서 증명했는데, 각 행은 저마다의 언어에 대한 것이고 저마다 표기 속에 전제를 숨기고 있다. 17장은 변수가 없는 언어에서 $`\vdash t:T`라고 썼다. 19장과 20장은 같은 표기로 “빈 문맥에서”를 뜻했다. 2부 전체에서 $`\vdash t:T`는 $`\varnothing\mid\varnothing\vdash t:T`의 줄임이다([람다 카드, 판단](lambda-card/index.html#lambda-judgments)). 25장부터는 저장소 타입이 비어 있지 않을 수 있고, 그때 진행에는 타입이 맞는 저장소라는 전제가 추가로 필요하다. [21장](chapter-21/index.html), [24장](chapter-24/index.html), [27장](chapter-27/index.html), [28장](chapter-28/index.html)은 정리의 꼴 자체를 바꾸었다. 새 값 형태, 포섭 규칙, 세 번째 결과 `raise v`, 자원 규율이 그것이다.

컴파일러를 출시해 본 엔지니어라면 이런 실패 양상을 안다. 어떤 패스가 “정확하다고 증명”되었는데, 버그는 아무도 적어 두지 않은 사전 조건에 숨어 있다. 힙에 대한 불변식, 닫혀 있다는 가정, 호출 규약 같은 것이다. 이 장은 모든 전제를 다시 적는다. 구체적으로 다음 네 가지를 한다.

1. 14–28장을 하나의 비교 행렬로 통합한다(§29.2).
2. 진행·보존·안전성을 모든 전제와 함께 다시 진술하고, 앞의 두 정리에서 안전성을 증명한다(§29.3).
3. $`u`를 두 정리에 단계별로 통과시키고, 전제 하나를 빼면 무엇이 깨지는지 보인다(§29.4).
4. 안전성이 말하지 않는 것을 나열하고, 각 빈틈을 3부에 대응시킨다(§29.5).

# 2부 지도를 행렬 하나로
%%%
tag := "ch29-s1"
%%%

무엇이든 다시 진술하기 전에, 2부의 모든 장을 한 쪽에 배치한다. _안전성에서의 역할_ 열은 그 장이 최종 안전성 논증에 무엇을 보태는지 말하고, _추가되는 전제_ 열은 독자가 이제 말없이 지고 다녀야 하는 것을 밝힌다. 6행([24장](chapter-24/index.html))은 레코드·`Top`·포섭(`T-Sub`)을 독립 확장으로 다루며, 7–8행([25–26장](chapter-25/index.html))은 `Top`과 `T-Sub`이 없는 구문 주도 체계로 돌아간다는 점에 유의하라(System F와 서브타이핑의 완전한 결합은 $`F_{<:}`로서 2부 범위 밖이다).

*표 29.1 (2부 안전성 행렬, 14–28장).*

:::table +header
*
  * 장
  * 주제
  * 안전성에서의 역할
  * 핵심 보조정리 또는 정리
  * 추가되는 전제
*
  * 14
  * 바인딩, $`\alpha`-동치, 포획 회피 치환
  * 모든 β-규칙이 쓰는 $`[x\mapsto s]t`를 정의한다
  * 정리 14.10; 치환은 $`\alpha`-동치를 존중한다
  * 항은 $`\alpha`-동치를 법으로 다룬다
*
  * 15
  * CBV vs CBN, 비타입 합류성
  * 모든 안전성 진술이 가리키는 전략(CBV)을 고정한다
  * 정리 15.8–15.9, 15.16(병렬 축약을 통한 Church–Rosser)
  * “걸음”은 CBV 걸음을 뜻한다
*
  * 16
  * 환경, 클로저, CEK 기계
  * 두 번째 운영 모형. 안전성은 치환 의미론에 대해 진술한다
  * 정리 16.17(CEK ↔ CBV 치환은 종이 증명; 기계 정형성·진행·관리 측도는 [`CEK.lean`](lean/CEK.html)에서 검증)
  * 안전성은 정리 16.17을 통해 CEK로 옮겨 간다
*
  * 17
  * Bool과 Nat
  * 안전성 표 1행
  * 정준형, 진행, 보존([`ArithSafety.lean`](lean/ArithSafety.html))
  * 변수 없음, 저장소 없음
*
  * 18
  * 약화, 순열, 치환 보조정리
  * β-걸음의 타입을 다시 매기는 도구를 제공한다
  * 정리 18.11(치환은 타입을 보존한다, [`STLC.lean`](lean/STLC.html))
  * 치환되는 항은 더 작은 문맥에서 타입이 있다
*
  * 19
  * STLC: 함수와 Unit
  * 2행
  * 정리 19.8(진행과 보존, [`STLC.lean`](lean/STLC.html))
  * 진행에서 빈 문맥
*
  * 20
  * 곱, 합, `Empty`, 커리–하워드
  * 3행
  * 보조정리 20.8–20.9, 정리 20.10([`STLC.lean`](lean/STLC.html))
  * 새 값 형태마다 배제 경우가 늘어난다
*
  * 21
  * 일반 재귀 `fix`, 재귀 타입, ADT
  * 4행: `fix`와 `fold`/`unfold`
  * 정리 21.6과 21.13(치환을 통한 보존)
  * 이제 타입이 있는 항에 대해 종료가 거짓이다
*
  * 22
  * 제약 타입 판단, 단일화
  * 추론된 타입은 유도 가능한 타입이다
  * 정리 22.8–22.9([`Unify.lean`](lean/Unify.html)); 새 타입 변수
  * 안전성은 알고리즘이 건전한 선언적 타입 판단에 적용된다
*
  * 23
  * `let` 다형성
  * 5행: `let`
  * 정리 23.3(치환을 통한 E-LetV); 정리 23.9(일반화)
  * 타입이 있는 언어와 추론 형태를 구분해 둔다
*
  * 24
  * 서브타이핑과 변성(독립 확장)
  * 6행: 레코드, `Top`, 포섭(`T-Sub`)
  * 보조정리 24.10–24.12; 정리 24.14–24.15, 24.20([`Subtyping.lean`](lean/Subtyping.html))
  * 보존은 더 작은 타입을 T-Sub로 흡수하며 26장과 결합하지 않는다
*
  * 25
  * 참조, 저장소 타입, 값 제한
  * 7행: 참조
  * 보조정리 25.6(저장소 약화); 정리 25.9–25.10, 25.12
  * 타입이 맞는 저장소, 커지는 $`\Sigma`, `Top`/`T-Sub` 없음
*
  * 26
  * System F, 존재 타입
  * 8행: 완전한 증명 없이 진술
  * 보조정리 26.11(타입 치환); 정리 26.12
  * 닫힌 셀 타입, 구문 주도(`Top`/`T-Sub` 배제)
*
  * 27
  * 예외, CPS
  * 9행: 세 번째 결과
  * 정리 27.10–27.11; 정리 27.18(CPS 타입 보존)
  * “막히지 않음”에 잡히지 않은 예외 `raise v`가 포함된다
*
  * 28
  * 선형·아핀·소유권 타입
  * 10행: 구조 규칙 제한
  * 보조정리 28.14; 정리 28.15(타입 + 자원 안전성)
  * 자원 안전성에는 추가 선형 문맥 불변식이 필요하다
:::

이 행렬을 정직하게 읽으려면 두 가지 규칙을 지켜야 한다.

* *뒤의 행은 앞 행의 따름정리가 아니다.* 각 행마다 (새 값 형태를 배제하는) 자기 정준형 보조정리, (새 경우가 붙은) 자기 치환 보조정리가 필요하고, 25장부터는 저장소 약화를 쓰는 합동 경우도 필요하다.
* *앞의 진술은 뒤 진술의 특수한 경우다.* 앞 장의 항에 대해 $`\Sigma=\varnothing`와 빈 저장소를 택하면, 25장의 진술은 앞의 진술과 정확히 같아진다([람다 카드 C.8](lambda-card/index.html#lambda-c8)).

모든 행을 관통하는 정리 쌍이 2부의 핵심 대조 대상이다.

*표 29.2 (진행과 보존의 대조).*

:::table +header
*
  * 축
  * 진행
  * 보존
*
  * 전제
  * 닫힌 타입 있는 항($`\varnothing\mid\Sigma\vdash t:T`)과 타입이 맞는 저장소
  * 임의 문맥(26장과 결합 시 $`\Gamma=\varnothing`)에서 타입이 있는 항, 타입이 맞는 저장소, 한 걸음
*
  * 결론
  * $`t`는 값이다(또는 `raise v`, 27장). 아니면 $`t\mid\mu`가 한 걸음 간다
  * 결과는 어떤 $`\Sigma'\supseteq\Sigma` 아래에서 같은 $`T`의 타입을 가진다
*
  * 귀납 대상
  * 타입 유도
  * 타입 유도(또는 걸음 유도)
*
  * 사용하는 핵심 보조정리
  * 정준형
  * 치환 보조정리, 저장소 약화
*
  * 막힌 상태 배제에서의 역할
  * _현재_ 구성이 막혀 있지 않음을 보인다
  * 타입을 _다음_ 구성으로 옮긴다
*
  * 없으면 실패하는 전제
  * 빈 문맥(열린 항은 막힌다)
  * 커지는 $`\Sigma`(새 위치에 타입이 없다)
:::

# 다시 진술한 정리와 안전성의 증명
%%%
tag := "ch29-s2"
%%%

[25장](chapter-25/index.html)의 구문 주도 타입 언어(1–5행과 7행 전체)에 대해 정리를 다시 진술한다. 6행과 8–10행이 진술을 어떻게 바꾸는지는 증명 뒤에 설명한다.

*정의 29.1 (타입 있는 구성).* [A.6](imp-card/index.html#imp-a6)의 IMP와 마찬가지로, 항과 저장소의 쌍 $`t\mid\mu`를 *구성*이라 한다. 저장소 타입 $`\Sigma`(위치에서 타입으로 가는 유한 사상)와 타입 $`T`가 주어졌을 때, 다음이 성립하면 구성 $`t\mid\mu`가 *$`\Sigma` 아래에서 $`T`로 타입이 있다*고 한다.

$$`\varnothing\mid\Sigma\vdash t:T\quad\text{and}\quad\varnothing\mid\Sigma\vdash\mu,`

여기서 $`\varnothing\mid\Sigma\vdash\mu`는 $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`이고 모든 $`l\in\mathrm{dom}(\mu)`에 대해 $`\varnothing\mid\Sigma\vdash\mu(l):\Sigma(l)`임을 뜻한다. $`\mathrm{dom}(\Sigma)\subseteq\mathrm{dom}(\Sigma')`이고 $`\Sigma'`이 $`\mathrm{dom}(\Sigma)` 위에서 $`\Sigma`와 일치하면 $`\Sigma\subseteq\Sigma'`이라 쓴다.

*정리 29.2 (진행, 25장 정리 25.9 재진술).* 모든 항 $`t`, 타입 $`T`, 저장소 타입 $`\Sigma`에 대해, $`\varnothing\mid\Sigma\vdash t:T`이면 $`t`는 값이거나, 또는 $`\varnothing\mid\Sigma\vdash\mu`인 모든 저장소 $`\mu`에 대해 $`t\mid\mu\to t'\mid\mu'`인 $`t'`과 $`\mu'`이 존재한다.

*정리 29.3 (보존, 25장 정리 25.10 재진술).* 모든 $`\Gamma`, $`\Sigma`, $`\mu`, $`t`, $`t'`, $`\mu'`, $`T`에 대해, $`\Gamma\mid\Sigma\vdash t:T`, $`\Gamma\mid\Sigma\vdash\mu`, $`t\mid\mu\to t'\mid\mu'`이면 $`\Sigma\subseteq\Sigma'`, $`\Gamma\mid\Sigma'\vdash t':T`, $`\Gamma\mid\Sigma'\vdash\mu'`을 만족하는 저장소 타입 $`\Sigma'`이 존재한다.

증명은 [25장](chapter-25/index.html#ch25-s3)의 증명이다(행별로는 17, 19, 20, 21, 23장). 이 장이 증명하는 것은 두 정리를 결합하는 방법이다.

*정리 29.4 (불변식을 동반한 타입 안전성).* 모든 $`\Sigma`, $`\mu`, $`t`, $`t'`, $`\mu'`, $`T`와 모든 $`n\ge 0`에 대해, $`t\mid\mu`가 $`\Sigma` 아래에서 $`T`로 타입이 있고 $`t\mid\mu\to^{n}t'\mid\mu'`이면 다음이 성립한다.

* (a) $`\Sigma\subseteq\Sigma'`이고 $`t'\mid\mu'`이 $`\Sigma'` 아래에서 $`T`로 타입이 있는 $`\Sigma'`이 존재한다.
* (b) $`t'`은 값이거나, $`t'\mid\mu'\to t''\mid\mu''`인 $`t''`, $`\mu''`이 존재한다.

프로그램은 $`\Sigma=\varnothing`, $`\mu=\varnothing`에서 시작하고, $`\vdash t:T`이면 이 시작 구성은 타입이 있다. 따라서 타입 있는 프로그램의 모든 유한 실행은 막힌 구성을 피한다.

*증명 전략.* 타입 유도가 아니라 경로의 길이 $`n`에 대해 귀납한다. 유도는 걸음마다 바뀌지만, 자라나는 대상은 경로이기 때문이다. $`\Sigma`를 고정하는 단순한 귀납은 실패한다. 예를 들어 앞에서 본 할당 걸음(E-RefV)은 새 위치를 포함하는 더 큰 저장소 타입을 요구한다. 그래서 결론에는 실행에 맞는 저장소 타입이 있음을 _존재_ 양화로 나타낸다. _마지막_ 걸음을 떼어 내고 시작을 고정하므로 $`P(n)` 안에서 $`t',\mu'`을 양화하는 것으로 충분하다. 그러면 (b)는 (a)와 진행에서 단번에 나온다.

*증명.* $`t\mid\mu`가 $`\Sigma` 아래에서 $`T`로 타입이 있는 $`T`, $`\Sigma`, $`t`, $`\mu`를 고정한다. $`n`에 대한 귀납 성질을 다음과 같이 정의한다.

$$`P(n)\;:\;\forall t',\mu'.\ \bigl(t\mid\mu\to^{n}t'\mid\mu'\bigr)\Rightarrow\exists\Sigma'.\ \Sigma\subseteq\Sigma'\ \wedge\ \varnothing\mid\Sigma'\vdash t':T\ \wedge\ \varnothing\mid\Sigma'\vdash\mu'.`

1. *기저 경우 $`P(0)`.* 길이 0인 경로이므로 $`t'=t`, $`\mu'=\mu`이다. $`\Sigma'=\Sigma`로 두면 $`\Sigma\subseteq\Sigma`이고, 타입 판단은 가정에서 성립한다.
2. *귀납 단계: $`P(n)`을 가정하고 $`P(n+1)`을 보인다.* 귀납가정은 $`\mathrm{IH}:\ \forall t_1,\mu_1.\ t\mid\mu\to^{n}t_1\mid\mu_1\Rightarrow\exists\Sigma_1\supseteq\Sigma.\ \varnothing\mid\Sigma_1\vdash t_1:T\wedge\varnothing\mid\Sigma_1\vdash\mu_1`이다. $`t\mid\mu\to^{n+1}t'\mid\mu'`이라 하자.
3. 마지막 걸음을 떼어 낸다. $`t\mid\mu\to^{n}t_1\mid\mu_1`이고 $`t_1\mid\mu_1\to t'\mid\mu'`인 $`t_1,\mu_1`이 있다.
4. 귀납가정에서 $`\varnothing\mid\Sigma_1\vdash t_1:T`이고 $`\varnothing\mid\Sigma_1\vdash\mu_1`인 $`\Sigma_1\supseteq\Sigma`을 얻는다.
5. $`\Gamma=\varnothing`, 저장소 타입 $`\Sigma_1`, 3단계의 걸음에 정리 29.3을 적용한다. $`\varnothing\mid\Sigma'\vdash t':T`이고 $`\varnothing\mid\Sigma'\vdash\mu'`인 $`\Sigma'\supseteq\Sigma_1`을 얻는다.
6. 저장소 타입 위의 관계 $`\subseteq`는 추이적이다(어떤 정의역 위의 일치는 더 큰 정의역으로 이어진다). 따라서 $`\Sigma\subseteq\Sigma_1\subseteq\Sigma'`에서 $`\Sigma\subseteq\Sigma'`을 얻는다. 이로써 $`P(n+1)`이 성립한다.
7. 귀납법에 의해 모든 $`n`에 대해 $`P(n)`이 성립하고, 이것이 (a)이다.
8. (b)를 보이기 위해 (a)에서 $`\Sigma'`을 취한다. $`\varnothing\mid\Sigma'\vdash t':T`이므로, 정리 29.2에 의해 $`t'`은 값이거나, $`\Sigma'`에 대해 타입이 맞는 모든 저장소에서 한 걸음이 존재한다. (a)에 의해 저장소 $`\mu'`은 $`\Sigma'`에 대해 타입이 맞으므로, 어떤 $`t''`, $`\mu''`에 대해 $`t'\mid\mu'\to t''\mid\mu''`이다. $`\square`

:::disclosure
Lean 4 형식화 · `PLBook.Lambda.Safety.safety`

```signature
theorem PLBook.Lambda.Safety.safety
    {Cfg Ty StTy : Type}
    {step : Cfg → Cfg → Prop}
    {typed : StTy → Cfg → Ty → Prop}
    {le : StTy → StTy → Prop}
    {isFinal : Cfg → Prop}
    (le_refl : ∀ a, le a a)
    (le_trans : ∀ a b c, le a b → le b c → le a c)
    (progress : ∀ st c T, typed st c T → isFinal c ∨ ∃ c', step c c')
    (preservation : ∀ st c c' T, typed st c T → step c c' →
        ∃ st', le st st' ∧ typed st' c' T)
    {st : StTy} {c c' : Cfg} {T : Ty}
    (h : typed st c T) (hs : PLBook.Lambda.Safety.Steps step c c') :
    (∃ st', le st st' ∧ typed st' c' T) ∧ (isFinal c' ∨ ∃ c'', step c' c'')
```

`Safety.lean`은 반사적·추이적 닫힘 판 `safety`와 위 1–8단계에 대응하는 경로 길이 판 `safety_nsteps`를 모두 증명하고, `safety`를 17장(`arith_safety_from_generic`)과 19–20장(`stlc_safety_from_generic`)에 직접 인스턴스화한다. [Safety.lean에서 전체 증명 보기](lean/Safety.html#safety)
:::

_각 전제가 숨어 있던 곳._ 위 증명은 네 전제를 쓴다. 각각은 앞의 어느 장 표기 속에서 보이지 않았다.

* *빈 문맥.* 17장에는 변수가 없었고, 19장과 20장은 $`\varnothing\vdash t:T`를 $`\vdash t:T`로 썼다. 빈 문맥에서 타입이 있는 항은 닫혀 있다([18장, 보조정리 18.4와 따름정리 18.5](chapter-18/index.html#ch18-s1)). 결론을 내리는 데 이 전제가 필요한 것은 진행의 T-Var 경우뿐이다. 나머지 경우는 이 전제를 같은 문맥의 전제들로 넘기고, 빈 문맥에 대해 진술된 정준형을 적용하는 데 쓴다. 이 전제가 없으면 진행은 $`u`의 오른쪽 가지에서 실패한다. $`x{:}\mathsf{Ref}\ \mathsf{Nat}\mid\varnothing\vdash\{{!}x,x\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`이지만, $`\{{!}x,x\}`는 값도 아니고 한 걸음 갈 수도 없다. 보존은 모든 문맥에서 성립하지만, 증명의 5단계는 $`\Gamma=\varnothing`만 쓴다.
* *타입이 맞는 저장소.* 25장 전에는 저장소가 없었다. $`\Sigma=\mu=\varnothing`로 읽으면 된다. 진행은 T-Deref와 T-Assign에서 $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`를 쓰고, 보존은 E-RefV, E-DerefLoc, E-Assign에서 이 전제를 쓴다. 이 전제가 없으면 타입이 있는 항도 막힌다(예 29.6).
* *커지는 저장소 타입.* $`\Sigma`를 키우는 규칙은 E-RefV 하나뿐이지만, 그 규칙 하나 때문에 $`P(n)`에 존재 양화가 필요하다. $`\Sigma'=\Sigma`를 요구하면 보존은 $`u`의 첫 걸음에서 실패한다. 새 항에 위치가 들어 있는데, 빈 저장소 타입은 그 위치에 타입을 주지 못하기 때문이다.
* *장의 언어.* 값 형태를 추가하는 행은 모든 정준형 보조정리에 배제 경우를 추가한다([19장, 보조정리 19.7(c)](chapter-19/index.html#ch19-s2); [20장, 보조정리 20.8(c)](chapter-20/index.html#ch20-s3); [25장, 보조정리 25.8(b)](chapter-25/index.html#ch25-s3)). 타입 규칙을 추가하는 행은 치환 보조정리에 경우를 추가한다([20장, 보조정리 20.9](chapter-20/index.html#ch20-s3); [23장, §23.1](chapter-23/index.html#ch23-s1); [25장, §25.3](chapter-25/index.html#ch25-s3)). 25장부터 치환 보조정리는 저장소 타입을 동반한다.

_다른 행이 진술을 바꾸는 방식._ 정리 29.4의 증명은 타입 규칙을 한 번도 들여다보지 않는다. 정리 29.2–29.3의 _꼴_만 쓴다([`Safety.lean`](lean/Safety.html)에서 형식화한 그대로다). 따라서 2부의 각 확장은 그 꼴을(필요하면 수정된 형태로) 다시 세울 때, 그리고 오직 그 때에만 안전하다.

* *4행(`fix`와 재귀 타입, [21장](chapter-21/index.html)).* 꼴이 같다. E-FixBeta, 즉 $`\mathsf{fix}\,(\lambda f{:}T.t)\to[f\mapsto\mathsf{fix}\,(\lambda f{:}T.t)]t`는 치환 보조정리로 타입을 다시 매긴다. 동형재귀 `fold`/`unfold`는 $`\mu X.T`에 대한 정준형(값의 `fold`)을 추가한다.
* *6행(서브타이핑, [24장](chapter-24/index.html)).* `Ref`나 System F 없이 독립 확장으로 다루며 꼴은 같지만, 역전이 T-Sub를 꿰뚫어 보아야 하고($`T_1\to T_2`의 하위 타입 값도 여전히 람다 추상이다), 보존은 더 작은 결과 타입 $`S<:T`를 T-Sub로 다시 $`T`로 끌어올린다.
* *8행(System F, [26장](chapter-26/index.html)).* `Top`과 T-Sub를 배제한 구문 주도 체계에서 꼴이 같으며, 보존에서는 $`\Gamma=\varnothing`과 타입 치환 보조정리([보조정리 26.11](chapter-26/index.html#ch26-s3))를 쓴다. 항 치환 보조정리의 새 경우는 이 책에서 증명하지 않으므로 이 행은 진술에만 기댄다([정리 26.12](chapter-26/index.html#ch26-s3)).
* *9행(예외, [27장](chapter-27/index.html)).* 진행에 세 번째 결과가 생긴다. $`t`는 값이거나, $`\mathsf{raise}\ v`이거나, 한 걸음 간다([정리 27.10](chapter-27/index.html#ch27-s4)). 정리 29.4의 (b)도 그에 맞게 바뀐다(`Safety.lean`의 `isFinal`이 값과 잡히지 않은 예외를 모두 포함). 잡히지 않은 예외는 막힌 상태가 아니라 _정의된_ 최종 상태다.
* *10행(선형·소유권 타입, [28장](chapter-28/index.html)).* 진행과 보존은 꼴을 유지하지만, 의미 있는 보장(선형 변수는 가지 선택마다 한 번 소비됨, [보조정리 28.14](chapter-28/index.html#ch28-s5)와 [정리 28.15](chapter-28/index.html#ch28-s5))은 $`P(n)`의 $`\Sigma'`과 같은 방식으로 경로를 따라 운반하는 _추가_ 불변식이다.

# 프로그램 하나, 두 걸음
%%%
tag := "ch29-s3"
%%%

이제 $`u`를 손으로 두 정리에 통과시킨다. $`\varnothing\mid\varnothing\vdash u:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`의 타입 유도 $`D_0`는 T-Case로 끝난다. 그 전제는 다음과 같다.

* (i) $`\varnothing\mid\varnothing\vdash\mathsf{inr}\ (\mathsf{ref}\ 0)\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}:\mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}`, T-Zero를 전제로 T-Ref, 이어서 T-Inr을 적용해 얻는다.
* (ii) $`y{:}\mathsf{Nat}\mid\varnothing\vdash\{y,\mathsf{ref}\ y\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`, T-Var와 T-Ref에서 T-Pair로 얻는다.
* (iii) $`x{:}\mathsf{Ref}\ \mathsf{Nat}\mid\varnothing\vdash\{{!}x,x\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`, T-Deref와 T-Var에서 T-Pair로 얻는다.

$`l`을 위치라 하고, $`\mu_1=(\varnothing,l\mapsto 0)`, $`\Sigma_1=(\varnothing,l{:}\mathsf{Nat})`로 두며, $`u'`을 $`u`에서 $`\mathsf{ref}\ 0`을 $`l`로 바꾼 항이라 하자. 이 실행은 25장의 언어 안에서 3행(곱과 합)을 쓴다. 고정된 $`\Sigma`에 대해 3행은 세 항목으로 이루어진다.

* *정준형.* 모든 값 $`v`에 대해, $`\varnothing\mid\Sigma\vdash v:T_1\times T_2`이면 어떤 값 $`v_1,v_2`에 대해 $`v=\{v_1,v_2\}`이다. $`\varnothing\mid\Sigma\vdash v:T_1+T_2`이면 $`v`는 어떤 값 $`v_1` 또는 $`v_2`에 대해 $`\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2` 또는 $`\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2`이다. 증명은 다른 모든 값 형태를 배제하며, 위치는 [25장, 보조정리 25.8(b)](chapter-25/index.html#ch25-s3)로 배제한다.
* *진행.* $`D`가 T-Pair, T-Proj1, T-Proj2, T-Inl, T-Inr, T-Case 중 하나로 끝나는 $`\varnothing\mid\Sigma\vdash t:T`의 유도이고, $`\varnothing\mid\Sigma\vdash\mu`이며, 문맥이 빈 $`D`의 전제들에 대해 진행이 성립하면, $`t`는 값이거나 $`t\mid\mu`가 한 걸음 간다.
* *보존.* E-PairBeta1/2와 E-CaseInl/Inr는 저장소를 유지하고 $`\Sigma'=\Sigma`를 택한다. 뒤의 둘은 $`\Sigma`를 동반한 치환 보조정리를 쓴다. 합동 규칙은 그 전제에 대한 귀납가정에서 $`\Sigma'`, $`\mu'`을 받고, 나머지 직속 부분항은 저장소 약화로 $`\Sigma'` 아래에서 다시 타입을 매긴다([25장, 보조정리 25.6](chapter-25/index.html#ch25-s2)).

*예 29.5 ($`u`의 처음 두 걸음).* $`u\mid\varnothing`가 두 걸음 가고, 각 걸음 뒤의 구성이 직전 저장소 타입을 확장한 저장소 타입 아래에서 $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`로 타입이 있음을 보인다. $`\Sigma_0=\varnothing`, $`\mu_0=\varnothing`에서 시작한다. 두 정의역이 모두 비어 있으므로 이 저장소는 타입이 맞다. 표 29.3이 항, 저장소, 저장소 타입을 추적한다.

*표 29.3 ($`u\mid\varnothing`의 처음 두 걸음).*

:::table +header
*
  * 걸음
  * 항
  * 저장소
  * 저장소 타입
*
  * 0
  * $`u`
  * $`\mu_0=\varnothing`
  * $`\Sigma_0=\varnothing`
*
  * 1
  * $`u'`
  * $`\mu_1=(l\mapsto 0)`
  * $`\Sigma_1=(l{:}\mathsf{Nat})`
*
  * 2
  * $`\{{!}l,l\}`
  * $`\mu_1`
  * $`\Sigma_1`
:::

1. *$`u`에서의 진행* (3행, T-Case). $`D_0`의 문맥은 비어 있고 $`\varnothing\mid\Sigma_0\vdash\mu_0`이다. $`\mathsf{ref}\ 0`이 값이 아니므로 $`u`의 검사 대상도 값이 아니다. 문맥이 빈 (i)에 진행을 적용한다. T-Inr는 이것을 $`\varnothing\mid\Sigma_0\vdash\mathsf{ref}\ 0:\mathsf{Ref}\ \mathsf{Nat}`로 넘긴다. 7행 T-Ref에 의해, $`0`은 값이고 $`l\notin\mathrm{dom}(\mu_0)`이므로 E-RefV가 $`\mathsf{ref}\ 0\mid\mu_0\to l\mid\mu_1`을 준다. E-Inr와 E-Case가 이것을 $`u\mid\mu_0\to u'\mid\mu_1`로 끌어올린다.
2. *걸음 1의 보존, 가장 안쪽 규칙* (7행, E-RefV). $`l\notin\mathrm{dom}(\mu_0)=\mathrm{dom}(\Sigma_0)`이므로 확장 $`\Sigma_1=(\Sigma_0,l{:}\mathsf{Nat})`이 정의되고 $`\Sigma_0\subseteq\Sigma_1`이다. T-Loc가 $`\varnothing\mid\Sigma_1\vdash l:\mathsf{Ref}\ \mathsf{Nat}`을 준다. 저장소 약화(보조정리 25.6)로 저장된 $`0`을 $`\Sigma_1` 아래에서 타입을 매기므로 $`\varnothing\mid\Sigma_1\vdash\mu_1`이다.
3. *걸음 1의 보존, 합동 규칙* (3행, E-Inr와 E-Case). 둘 다 2단계에서 $`\Sigma_1`을 받는다. T-Inr가 $`\Sigma_1` 아래에서 $`\mathsf{inr}\ l\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}`의 타입을 매기고, 저장소 약화가 (ii)와 (iii)을 $`\Sigma_1` 아래에서 다시 타입을 매기며, T-Case가 $`\varnothing\mid\Sigma_1\vdash u':\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`을 준다.
4. *$`u'`에서의 진행* (3행, T-Case). 이제 $`\Sigma=\Sigma_1`이고, 2단계에 의해 $`\varnothing\mid\Sigma_1\vdash\mu_1`이다. 검사 대상은 $`\mathsf{Nat}+\mathsf{Ref}\ \mathsf{Nat}` 타입의 값이므로, 정준형에 의해 값의 주입이다. E-CaseInr가 $`u'\mid\mu_1\to[x\mapsto l]\{{!}x,x\}\mid\mu_1`을 주고, $`[x\mapsto l]\{{!}x,x\}=\{{!}l,l\}`이다($`l`에는 자유 변수가 없으므로 포획이 일어날 수 없다; [14장](chapter-14/index.html)).
5. *걸음 2의 보존* (3행, E-CaseInr). T-Case와 T-Inr의 역전([20장, 보조정리 20.6(d), 이어서 20.6(c)](chapter-20/index.html#ch20-s2))을 $`\Sigma_1`과 함께 읽어 3단계에 적용하면 $`\varnothing\mid\Sigma_1\vdash l:\mathsf{Ref}\ \mathsf{Nat}`과 $`x{:}\mathsf{Ref}\ \mathsf{Nat}\mid\Sigma_1\vdash\{{!}x,x\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`을 얻는다. $`\Sigma_1`을 동반한 치환 보조정리([18장, 정리 18.11](chapter-18/index.html#ch18-s3))가 $`\varnothing\mid\Sigma_1\vdash\{{!}l,l\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`을 준다. 저장소가 바뀌지 않으므로 저장소 타입은 그대로 $`\Sigma_1`이다.
6. *사용한 전제.* 빈 문맥: 1단계와 4단계(진행은 (i)에만 적용하고 (ii)나 (iii)에는 적용하지 않는다). 타입이 맞는 저장소: 2단계. 여기서 $`\mathrm{dom}(\mu_0)=\mathrm{dom}(\Sigma_0)` 덕분에 $`\Sigma_1`이 정의된다. 증가 $`\Sigma_0\subseteq\Sigma_1`과 저장소 약화: 2–3단계. $`\Sigma_1\ne\varnothing` 아래의 정준형: 4단계. 저장소 타입을 동반한 치환: 5단계.

실행은 E-DerefLoc로 얻은 전제에 E-Pair1을 적용한 $`\{{!}l,l\}\mid\mu_1\to\{0,l\}\mid\mu_1`로 끝난다(연습문제 29.1). 그 지점의 진행에는 $`l`에 셀이 있어야 하는데, 타입이 맞는 저장소가 $`l\in\mathrm{dom}(\Sigma_1)=\mathrm{dom}(\mu_1)`을 보장한다.

*예 29.6 (타입이 맞는 저장소를 뺄 때).* $`u'`을 빈 저장소에서 시작하자. 여전히 $`\varnothing\mid\Sigma_1\vdash u':\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`이지만, $`\mathrm{dom}(\varnothing)\ne\{l\}`이므로 $`\varnothing`는 $`\Sigma_1` 아래에서 타입이 맞지 않는다. E-CaseInr가 $`\{{!}l,l\}\mid\varnothing`을 준다. 이 구성은 값이 아니고 한 걸음도 갈 수 없다. E-Pair1에는 $`{!}l`의 걸음이 필요한데, E-DerefLoc는 $`l`에 셀이 있을 때에만 그것을 주고, E-Pair2에는 $`{!}l`이 값이어야 한다. 따라서 정리 29.2에서 저장소 전제 하나만 빼도 결론이 무너진다. 엔지니어링 용어로 말하면, 타입 검사기는 코드를 보증했지만 힙이 코드를 검사할 때 쓴 타입 환경과 맞지 않았다.

# 범위: 타입 안전성이 말하지 않는 것
%%%
tag := "ch29-s4"
%%%

정리 29.4는 타입 있는 구성에서 출발하는 모든 _유한_ 경로에 대해 말한다. 경로 위의 각 구성은 어떤 저장소 타입 아래에서 $`T`로 타입이 있고, 마지막 구성은 값이거나 한 걸음 간다. 경로가 값 $`v`에서 끝나면 $`\varnothing\mid\Sigma'\vdash v:T`이고, 정준형이 $`v`의 모양을 알려 준다. $`u`의 실행은 $`\{0,l\}`에서 끝난다. 수 값(1행)과 $`\Sigma_1(l)=\mathsf{Nat}`인 위치(7행)의 쌍(3행)이다. 안전성은 그 이상을 말하지 않는다. 아래의 각 빈틈은 더 강한 해석에 대한 반례이고, 각각이 3부로 이어진다.

*예 29.7 (멈추지 않는 타입 있는 프로그램).* 다음과 같이 두자.

$$`p=\mathsf{let}\ r=\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y)\ \mathsf{in}\ (r\mathrel{:=}(\lambda y{:}\mathsf{Unit}.({!}r)\,y);\ ({!}r)\ \mathsf{unit}).`

그러면 $`\vdash p:\mathsf{Unit}`이고, $`p\mid\varnothing`에서 출발한 경로는 끝나지 않는다(Landin의 매듭: 저장소가 `fix` 없이 재귀 루프를 묶는다). 첫 걸음 뒤의 모든 구성은 $`\Sigma_p=(\varnothing,l{:}\mathsf{Unit}\to\mathsf{Unit})` 아래에서 타입이 있고 각각 한 걸음 가므로, 안전성과 모순되지 않는다. (계산은 심화 문제에 있다.)

* *종료.* 안전성은 모든 유한 접두에 대해 막힌 끝점을 배제한다. 무한 실행은 모든 접두에서 이 조건을 만족한다. 예 29.7은 참조로 그런 실행을 만들고, $`\mathsf{fix}\,(\lambda f{:}\mathsf{Unit}\to\mathsf{Unit}.f)\ \mathsf{unit}`은 [21장](chapter-21/index.html)으로 그런 실행을 만든다. `fix`도 참조도 없는 19–20장의 순수 STLC에서는 모든 닫힌 타입 있는 항이 실제로 값에 도달한다. 그러나 그것은 _다른 정리_, 곧 강정규화이고, 그 증명은 타입 유도에 대한 단순한 귀납일 수 없다. β-경우에서 본체에 치환하는데, 그 본체의 정규화는 귀납가정이 다루지 않기 때문이다. [30장](chapter-30/index.html)이 단항 논리 관계를 써서 타입에 대한 귀납으로 이를 증명한다.
* *어떤 값인가, 두 프로그램을 서로 바꿔 써도 되는가.* E-RefV는 아무 새 위치나 고를 수 있으므로, $`u`는 $`l'\ne l`인 $`\{0,l'\}`에서 끝날 수도 있다. 두 결과는 위치의 이름 바꾸기만큼 다르다([25장, 심화 문제](chapter-25/index.html#ch25-s6)). 안전성은 유일성에 대해서도, 두 프로그램이 모든 문맥에서 같게 행동하는 조건에 대해서도 아무 말도 하지 않는다. 이것은 _이항_ 질문이고, [31장](chapter-31/index.html)이 답한다. 존재 타입([26장](chapter-26/index.html)) 뒤에 숨은 두 카운터 구현은 이항 논리 관계로 관계되며, 어떤 클라이언트도 둘을 구별할 수 없다.
* *타입 없는 항.* 안전성은 타입 판단을 가정한다. 타입이 없으면 항은 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`처럼 막힐 수도 있고([17장, §17.2](chapter-17/index.html#ch17-s1)), 잘 실행될 수도 있다. $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{false}`는 타입이 없지만 $`0`으로 간다([17장, 연습문제 17.3](chapter-17/index.html#ch17-exercises)). 타입 시스템은 “막히지 않음”에 대해 건전하지만 완전하지 않다.
* *추론 형태.* 정리 29.2–29.3은 T-Let이 아무것도 일반화하지 않는, 명시적으로 타입이 붙은 언어에 대한 것이다. 값 제한이 없으면 추론 형태는 안전하지 않다([25장, 정리 25.12](chapter-25/index.html#ch25-s4)). 값 제한이 있어도 이 책은 추론 형태의 안전성을 증명하지 않는다. [22장](chapter-22/index.html)은 단일화가 선언적 제약 타입 판단에 대해 건전하고 완전하다는 것만 증명한다.
* *다른 기계.* 안전성은 치환 의미론에 대해 진술한다. 비타입 CBV 핵심에 대해서는 [16장, 정리 16.17](chapter-16/index.html#ch16-s6)(기계의 정형성·진행·관리 측도 단계는 [`CEK.lean`](lean/CEK.html)으로 검사하고, 펼쳐 읽기와 CBV 동치는 종이 증명으로 둔다)이 CEK 기계가 CBV 치환과 일치함을 증명하여 닫힌 프로그램의 안전성을 기계로 옮겨 준다. 저장소나 처리기를 더한 기계로 옮기려면 그 대응도 함께 확장해야 한다.
* *자원.* [28장](chapter-28/index.html)에서 “막히지 않음”만으로는 “해제 뒤 사용 없음”을 뜻하지 않는다. 선형 문맥 자원 불변식은 따로 운반해야 한다.
* *의미.* 안전성은 걸음에 대한 순수하게 구문적인 사실이다. $`\mathsf{Nat}\to\mathsf{Nat}` 타입의 항이 무엇을 _표시_하는지는 결코 말하지 않는다. 1부는 IMP에 대해 이 질문에 최소 고정점으로 답했다([7–9장](chapter-07/index.html)). 고차 재귀 프로그램에 대해서는 3부가 데이터를 위한 초기 대수([32장](chapter-32/index.html)), 재귀를 위한 Scott 영역과 고정점 귀납([33장](chapter-33/index.html)), 해석할 언어(PCF, [34장](chapter-34/index.html)), 그리고 관찰 가능한 결과에서 의미와 실행이 일치한다는 정리—계산적 적절성([35–36장](chapter-35/index.html))—과 그 한계인 완전 추상화([37장](chapter-37/index.html))를 제시한다.

*표 29.4 (타입 안전성의 빈틈과 3부의 답).*

:::table +header
*
  * 안전성의 빈틈
  * 이 장의 반례
  * 3부의 답
  * 기법
*
  * 종료
  * 예 29.7, `fix`([21장](chapter-21/index.html))
  * [30장](chapter-30/index.html): 강정규화
  * 단항 논리 관계
*
  * 프로그램의 동치
  * $`\{0,l\}` 대 $`\{0,l'\}`
  * [31장](chapter-31/index.html): 표현 독립성
  * 이항 논리 관계
*
  * 데이터의 의미
  * —
  * [32장](chapter-32/index.html): 초기 대수, fold
  * 준동형의 유일성
*
  * 재귀의 의미
  * `fix`, Landin의 매듭
  * [33–34장](chapter-33/index.html): 영역, PCF
  * Scott 귀납
*
  * 의미 vs 실행
  * —
  * [35–37장](chapter-35/index.html): 적절성, 완전 추상화
  * 형식 근사 관계
:::

표 29.5는 두 종류의 논리 관계를 미리 대조해, 독자가 항수가 어떻게 종료와 동치를 가르는지 알고 3부에 들어가게 한다.

*표 29.5 (단항 논리 관계와 이항 논리 관계의 대조).*

:::table +header
*
  * 축
  * 단항 논리 관계 ([30장](chapter-30/index.html))
  * 이항 논리 관계 ([31장](chapter-31/index.html))
*
  * 항수
  * 항 하나: $`t\in\mathcal{R}_T`
  * 항 둘: $`(t_1,t_2)\in\mathcal{R}_T`
*
  * 정의 방식
  * 타입 $`T`에 대한 구조적 재귀
  * 타입 $`T`에 대한 구조적 재귀
*
  * 목표 성질
  * 강정규화
  * 표현 독립성 / 동치
*
  * 채우는 안전성의 빈틈
  * 종료
  * “어떤 값인가”, 교환 가능성
:::

끝으로 표 29.6은 1–3부를 이 책의 의미론 삼분 구도 속에 배치한다.

*표 29.6 (1–3부에 걸친 의미론의 세 갈래).*

:::table +header
*
  * 축
  * 실행(운영)
  * 표시
  * 공리적
*
  * 핵심 질문
  * 어떻게 실행되는가?
  * 무엇을 뜻하는가?
  * 무엇을 만족하는가?
*
  * 1부 (IMP)
  * [2–6장](chapter-02/index.html)
  * [7–9장](chapter-07/index.html)
  * [10–12장](chapter-10/index.html)
*
  * 2부 ($`\lambda`)
  * [15–16장](chapter-15/index.html), 안전성(이 장)
  * — (뒤로 미룸)
  * 가벼운 명세로서의 타입
*
  * 3부
  * PCF 평가([34장](chapter-34/index.html))
  * 영역과 적절성([33–37장](chapter-33/index.html))
  * —
:::

2부는 거의 전부 실행 의미론이었다. 3부는 의미로 돌아간다.

# 연습문제
%%%
tag := "ch29-s5"
number := false
%%%

*29.1.* $`\{{!}l,l\}\mid\mu_1`에서 출발하는 $`u`의 세 번째 걸음을 진행하라. 진행과 보존이 쓰는 3행과 7행의 항목을 밝히고, 걸음 뒤의 저장소 타입을 제시하고, 최종 값을 그 타입의 정준형과 대조하라.

*29.2.* $`\mu=(\varnothing,l\mapsto\mathsf{true})`라 하자. $`\mu`는 $`\Sigma_1` 아래에서 타입이 맞는가? $`u'\mid\mu`를 값까지 실행하라. 실행이 막히는가? 최종 값은 어떤 저장소 타입 아래에서 $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}` 타입을 가지는가?

*29.3.* 정리 29.4의 증명에서 $`P(n)`을 $`\Sigma'=\Sigma`인 판으로 바꾸어라. 실패하는 증명 단계를 정확히 짚고, 그 실패를 보여 주는 예 29.5의 단계를 제시하라.

*29.4.* [27장](chapter-27/index.html)(예외)의 언어에 맞게 정리 29.4(b)를 다시 써라. 증명의 어느 단계가 바뀌며, 왜 다른 단계는 바뀌지 않는가?

*심화 문제.* 예 29.7의 $`p`에 대해 $`\vdash p:\mathsf{Unit}`을 보이고, $`p\mid\varnothing`에서 출발한 경로가 끝나지 않음을 보이고, 첫 걸음 뒤의 모든 구성이 타입을 가지는 저장소 타입 하나를 제시하고, 이것이 안전성과 모순되지 않는 이유를 설명하라.

::::proofExercise
(a) 예 29.5에서 $`u`의 처음 두 걸음에 안전성 표의 3행을 적용하라: 각 걸음마다 진행과 보존을 확립하고, 사용한 전제를 밝혀라. (b) 정리 29.4(a)를 길이 $`n` 대신 $`t\mid\mu\to^{*}t'\mid\mu'`의 유도(반사성과 “한 걸음 뒤 나머지”, [`Safety.lean`](lean/Safety.html#safety_invariant)의 `safety_invariant`에 대응)에 대한 귀납으로 직접 증명하라.

:::disclosure
증명 개요

(a): 귀납은 필요 없다. 표의 각 항목을 세 단계로 적용한다—전제를 확인하고, 걸음을 만드는 규칙 또는 타입을 다시 매기는 보조정리를 밝히고, 다음 항·저장소·저장소 타입을 읽어 낸다. (b): _첫_ 걸음을 떼어 내면 시작 구성이 바뀌므로 귀납 성질이 시작 $`\Sigma`에 대해서도 양화해야 한다(`safety_invariant`와 같다): $`Q(t\mid\mu\to^{*}t'\mid\mu')\coloneqq\forall\Sigma.\ t\mid\mu\text{ typed under }\Sigma\Rightarrow\exists\Sigma'\supseteq\Sigma.\ t'\mid\mu'\text{ typed under }\Sigma'`.
:::
::::

# 세미나 읽기
%%%
tag := "ch29-s6"
number := false
%%%

*정의 · 10분.* 정리 29.2–29.3과 정의 29.1을 적는다. 전제, 곧 타입 판단, 빈 문맥, 타입이 맞는 저장소, 커지는 저장소 타입에 밑줄을 긋는다. 각 전제를 표기 속에 숨긴 장을 밝힌다. 표 29.1을 가리키며 16, 21, 24, 27, 28장의 자리를 찾는다.

*공동 증명 · 30분.* 발표자는 칠판에서 정리 29.4를 증명하고($`P(n)`과 귀납가정을 모두 적은 1–8단계), 이어서 항·저장소·저장소 타입의 세 열로 예 29.5에 $`u`를 통과시킨다. 참여자는 각 단계에서 행과 항목을 말한다. 칠판 범위: 정리 29.4의 귀납 단계와 예 29.5의 1–3단계. 독학 범위: 4–6단계와 연습문제 29.1.

*증명 검토 · 20분.* 각 전제마다 그것이 없으면 실패하는 예를 든다(예 29.6, 연습문제 29.3). 예 29.7과 표 29.4로 마무리한다. 3부의 어느 장이 어느 빈틈에 답하는가?

*진행자 힌트.* 단계마다 세 가지를 물어라. 어느 행인가, 어느 항목인가, 어느 저장소 타입인가.

# 해답과 더 읽을거리
%%%
tag := "ch29-s7"
number := false
%%%

*29.1.* 진행, 3행, T-Pair: 첫 성분 $`{!}l`은 값이 아니다. 7행, T-Deref: $`l`은 $`\Sigma_1` 아래에서 $`\mathsf{Ref}\ \mathsf{Nat}` 타입의 값이므로 $`\Sigma_1(l)=\mathsf{Nat}`인 위치이고, $`\mu_1`이 타입이 맞으므로 $`l\in\mathrm{dom}(\mu_1)`이다. E-DerefLoc가 $`{!}l\mid\mu_1\to 0\mid\mu_1`을 주고, E-Pair1이 이를 $`\{0,l\}\mid\mu_1`로 끌어올린다. 보존: E-DerefLoc는 $`\Sigma'=\Sigma_1`을 택하고, $`\mu_1`이 타입이 맞으므로 $`\mu_1(l)=0`은 $`\Sigma_1(l)=\mathsf{Nat}` 타입을 가진다. E-Pair1은 전제에서 $`\Sigma_1`을 받고 저장소 약화로 $`l`의 타입을 (자명하게) 다시 매긴다. T-Pair가 $`\varnothing\mid\Sigma_1\vdash\{0,l\}:\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}`을 준다. 이 값은 수 값(1행)과 $`\Sigma_1(l)=\mathsf{Nat}`인 위치(7행)로 이루어진 값의 쌍(3행)이다.

*29.2.* 아니다. $`\mathsf{true}`는 $`\Sigma_1(l)=\mathsf{Nat}` 타입을 가지지 않는다. E-CaseInr가 $`\{{!}l,l\}\mid\mu`를 주고, E-DerefLoc로 얻은 전제에 E-Pair1을 적용하면 값인 $`\{\mathsf{true},l\}\mid\mu`를 얻는다. 실행은 막히지 않지만, T-Pair에 $`\mathsf{true}:\mathsf{Nat}`이 필요하므로 어떤 저장소 타입도 $`\{\mathsf{true},l\}`에 $`\mathsf{Nat}\times\mathsf{Ref}\ \mathsf{Nat}` 타입을 주지 못한다. 정리 29.4의 (a)가 끝에서 실패한다. 안전성에는 막힌 구성의 부재뿐 아니라 타입 결론을 위해서도 타입이 맞는 저장소가 필요하다.

*29.3.* 5단계가 실패한다. 정리 29.3은 $`\Sigma_1` 자체가 아니라 어떤 $`\Sigma'\supseteq\Sigma_1`만 제공한다. 예 29.5의 2단계가 그 실패를 보이는 증인이다. 거기서 $`u'`의 타입을 매기려면 $`l`을 추가해야 한다.

*29.4.* (b)는 다음과 같이 된다: $`t'`은 값이거나, 어떤 값 $`v`에 대해 $`t'=\mathsf{raise}\ v`이거나, $`t'\mid\mu'`이 한 걸음 간다. 진행의 결론을 쓰는 단계는 8단계뿐이므로 8단계만 바뀐다. 1–7단계는 꼴이 바뀌지 않은 보존을 쓴다([`Safety.lean`](lean/Safety.html#safety)에서는 `isFinal`을 값 또는 잡히지 않은 예외로 인스턴스화하는 것에 대응한다).

*심화 문제.* $`\Sigma_p=(\varnothing,l{:}\mathsf{Unit}\to\mathsf{Unit})`로 두자. T-Abs와 T-Ref가 $`\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y):\mathsf{Ref}\ (\mathsf{Unit}\to\mathsf{Unit})`를 준다. 문맥에 그 타입의 $`r`이 있을 때 T-Assign, T-Deref, T-App과 순차 합성이 본체 타입 Unit을 주고, T-Let이 $`\vdash p:\mathsf{Unit}`을 준다. 걸음: E-Let의 전제에서 E-RefV가 $`l`을 할당한다. E-LetV가 $`r`에 $`l`을 치환한다. ([C.3](lambda-card/index.html#lambda-c3)의 순차 합성 탈당에 따라) E-App2의 전제에서 E-Assign이 $`l`에 $`\lambda y{:}\mathsf{Unit}.({!}l)\,y`를 저장한다. E-AppAbs가 $`\mathsf{unit}`을 버리고 $`({!}l)\ \mathsf{unit}`을 남긴다. E-App1의 전제에서 E-DerefLoc가 $`(\lambda y{:}\mathsf{Unit}.({!}l)\,y)\ \mathsf{unit}`을 준다. E-AppAbs가 같은 저장소와 함께 다시 $`({!}l)\ \mathsf{unit}`을 준다. 마지막 두 걸음이 영원히 반복된다. 첫 걸음 뒤의 모든 구성은 $`\Sigma_p` 아래에서 타입이 있다([25장, §25.1](chapter-25/index.html#ch25-s1)이 저장된 람다 추상의 타입을 매긴다). 안전성은 유한 경로 위의 각 구성이 타입이 있고 값이거나 한 걸음 가기만을 요구하며, 각 구성은 실제로 한 걸음 간다.

*더 읽을거리.* Robin Milner는 “A Theory of Type Polymorphism in Programming”, _Journal of Computer and System Sciences_ 17(3), 1978에서 “타입이 맞는 프로그램은 잘못될 수 없다”는 표어를 제시했다. Andrew Wright와 Matthias Felleisen은 “A Syntactic Approach to Type Soundness”, _Information and Computation_ 115(1), 1994에서 한 걸음 축약에 대한 사실들로부터 타입 건전성을 구문적으로 증명했다. 진행과 보존은 그 방법의 한 형태다. TAPL §8.3은 안전성을 진행과 보존의 결합으로 제시하고, §13.5는 이를 참조로 확장하며, §12.1은 함수에 대한 정규화를 증명한다. [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

# 출처와 형식화
%%%
tag := "ch29-notes"
number := false
%%%

새 외부 출처는 없다. 재진술한 각 정리는 원래 장의 출처와 증명 상태를 유지한다. 17장은 TAPL §8.3, 19장과 20장은 §9.3, 25장은 §13.5이다. 정리 29.4는 [안전성 표 C.8](lambda-card/index.html#lambda-c8)을 바탕으로 이 책에서 정식화했다. [원전 절](lambda-card/index.html#lambda-sources) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정리 29.2 (진행).* [25장, 정리 25.9](chapter-25/index.html#ch25-notes)에서 재진술. 종이 증명만.
* *정리 29.3 (보존).* [25장, 정리 25.10](chapter-25/index.html#ch25-notes)에서 재진술. 종이 증명만.
* *정리 29.4 (불변식을 동반한 타입 안전성).* Lean: [`safety_invariant`](lean/Safety.html#safety_invariant), [`safety_invariant_nsteps`](lean/Safety.html#safety_invariant_nsteps), [`safety`](lean/Safety.html#safety), [`safety_nsteps`](lean/Safety.html#safety_nsteps), 그리고 인스턴스화 [`arith_safety_from_generic`](lean/Safety.html#arith_safety_from_generic)(17장)와 [`stlc_safety_from_generic`](lean/Safety.html#stlc_safety_from_generic)(19–20장) ([§29.3](chapter-29/index.html#ch29-s2); 앞선 저장소 전용 따름정리는 [25장, 따름정리 25.11](chapter-25/index.html#ch25-s3)).

Lean 모듈: [PLBook/Lambda/Safety.lean](lean/Safety.html). 2부는 [`CEK.lean`](lean/CEK.html)(16장), [`ArithSafety.lean`](lean/ArithSafety.html)(17장), [`STLC.lean`](lean/STLC.html)(18–20장), [`Unify.lean`](lean/Unify.html)(22장), [`Subtyping.lean`](lean/Subtyping.html)(24장)도 함께 검사한다. 저장소 타입을 갖춘 진행과 보존(정리 29.2–29.3)은 종이 증명으로 남아 있다.
