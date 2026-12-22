-- English SHA-256: a7ddb17647b8818bfa8c965e000005795e57c9b0db40b367368fe288c31540f9
-- Terminology SHA-256: 372caea95477a8dc8ecdf1dd06480d545c9c5e456cef74bcdeb79916f58c5984
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "3부 들어가며" =>
%%%
tag := "part-3"
file := "part-3"
number := false
%%%

:::chapterGuide
*이 부에서.* 3부([30–37장](chapter-30/index.html)): 단항·이항 논리 관계, 초기 대수와 식의 접기, Scott 영역과 고정점 귀납, PCF의 건전성·계산적 적절성·완전 추상화를 다룬다.

*1부와 2부에서 이어서.* [1부](part-1/index.html)는 Kleene 최소 고정점으로 표시적 의미론을 세웠고([7–9장](chapter-07/index.html)), [2부](part-2/index.html)에서는 구문적 방법으로 STLC·일반 재귀·존재 패키지의 타입 안전성을 증명했다([17–21장](chapter-17/index.html), [26장](chapter-26/index.html)).

*이어지는 내용.* [30장](chapter-30/index.html)은 단항 논리 관계로 STLC 강정규화를 증명하고, [31장](chapter-31/index.html)은 이항 논리 관계로 표현 독립성을 증명하며([`CounterClients.lean`](lean/CounterClients.html), [`TypedCounter.lean`](lean/TypedCounter.html)), [32장](chapter-32/index.html)은 식의 접기를 초기 대수 및 Lambek 보조정리와 잇고([`Fold.lean`](lean/Fold.html), [`Algebra.lean`](lean/Algebra.html)), [33–37장](chapter-33/index.html)은 영역·PCF·적절성·완전 추상화를 전개한다.
:::

# III.1 왜 구문을 넘어서는가, 그리고 세 중심 질문
%%%
tag := "part-3-s1"
number := false
%%%

궁금한 문제에 따라 읽을 줄기를 고르자. [30–31장](chapter-30/index.html)은 논리 관계로 종료와 표현 독립성을 다룬다. 30장이 정리를 증명하는 순수 STLC에는 변수, 람다 추상, 적용만 있다. 아래 예의 수 항은 더 풍부한 언어를 미리 보여 준다. 영역과 PCF를 다루는 [33–37장](chapter-33/index.html)은 [7–8장](chapter-07/index.html)의 반복문 근사에서 출발해 건전성, 적절성, 완전 추상화로 나아간다. 34장은 함수 언어에 수 항, 산술 연산, 조건문, 재귀를 더한다.

2부의 구문적 타입 안전성 정리는 타입이 있는 닫힌 프로그램이 결코 막히지 않음을 보장한다. 엔지니어에게는 여전히 세 가지 물음이 있다. 최적화기는 축약이 언제 종료하는지 알아야 한다. 라이브러리 관리자는 카운터의 내부 표현을 바꾸어도 어느 클라이언트도 차이를 알아챌 수 없는지 묻는다. 재귀 언어의 컴파일러를 검증하려면 실행과 일치하는 재귀의 수학적 의미론이 필요하다. 타입 유도에 대한 구문적 귀납은 셋 모두에 너무 약하다. 3부는 성질을 _타입에 대한 재귀로_ 또는 _순서 집합의 최소 고정점으로_ 정의한 뒤 구문이 그 성질을 존중함을 증명하는 의미론적 방법을 도입한다. 3부는 세 질문에 답한다.

1. *타입이 있는 STLC 프로그램은 모두 종료하는가, 그리고 타입 유도에 대한 직접 귀납은 왜 실패하는가?* ([30장](chapter-30/index.html), 단항 논리 관계와 강정규화.)
2. *추상 타입의 두 구현은 언제 관찰상 구분되지 않는가?* ([31장](chapter-31/index.html), 이항 논리 관계와 표현 독립성.)
3. *귀납 타입과 재귀 프로그램은 어떻게 수학적 의미를 얻으며, 그 의미는 실행과 얼마나 정확히 일치하는가?* ([32장](chapter-32/index.html), 초기 대수와 접기; [33–37장](chapter-33/index.html), Scott 영역, PCF, 건전성, 적절성, 완전 추상화.)

# III.2 계산 예: 종료에 대해 타입 유도에 대한 귀납이 실패하는 이유
%%%
tag := "part-3-s2"
number := false
%%%

[2부 들어가며](part-2/index.html#part-2-s2)의 STLC 항 $`t=(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0))\ (\lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x)`를 다시 보자. “타입이 있는 모든 항은 강정규화한다”를 타입 유도에 대한 귀납으로 직접 증명하려 해 보자. T-App($`t=t_1\,t_2`) 경우에서 귀납가정은 $`t_1`과 $`t_2`가 강정규화함을 주므로, 예를 들어 $`t_1\to_\beta^*\lambda x{:}T.t_{12}`이고 $`t_2\to_\beta^*u_2`라면 $`t`는 $`[x\mapsto u_2]t_{12}`로 축약될 수 있다. 그러나 이 치환된 본체는 $`t`의 부분항도 아니고 타입 유도의 크기가 더 작지도 않으므로, 귀납가정은 이에 대해 아무 말도 해 주지 못한다.

해법은 각 항이 _앞으로의 적용에 대한 약속을 스스로 지니도록_ 술어를 강화하는 것이다. 타입 $`T`에 대한 재귀로 기저 타입에서는 강정규화 $`\mathrm{SN}`을, 화살표 타입에서는 $`t\in\mathrm{Red}_{T_1\to T_2}\iff\forall s\in\mathrm{Red}_{T_1}.\,t\,s\in\mathrm{Red}_{T_2}`를 요구하는 $`\mathrm{Red}_T`를 정의하면 적용 경우는 한 줄의 전건 긍정으로 풀린다. $`s=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`에 대해 $`s\in\mathrm{Red}_{\mathsf{Nat}\to\mathsf{Nat}}`는 이미 $`s\,(s\,0)`의 강정규화를 약속하여 직접 증명에 모자랐던 고리를 채워 준다. 화살표 조항이 논리 함의를 그대로 비추므로 가족 $`\{\mathrm{Red}_T\}_T`를 _논리 관계_ 라 부른다. [30장](chapter-30/index.html)은 이 구상을 완전 $`\beta`-축약 아래의 기본 보조정리와 강정규화 정리로 완성한다.

# III.3 대상 언어와 두 가지 핵심 대조
%%%
tag := "part-3-s3"
number := false
%%%

3부는 네 가지 작은 대상 언어를 다룬다. 완전 $`\beta`-축약 아래의 순수 STLC([30장](chapter-30/index.html), [람다 카드 C.1](lambda-card/index.html#lambda-c1)과 [C.3](lambda-card/index.html#lambda-c3)), 존재 패키지 카운터 인터페이스에 맞춘 타입 있는 카운터 언어([31장](chapter-31/index.html), [람다 카드 C.7](lambda-card/index.html#lambda-c7)), 초기 대수로 바라본 IMP 산술식([32장](chapter-32/index.html), [IMP 카드](imp-card/index.html)), 그리고 `fix`·`Nat`·`Bool`·함수를 갖춘 이름 호출 PCF([33–37장](chapter-33/index.html), 구문과 규칙은 [34장](chapter-34/index.html#ch34-s1))이다. 두 가지 대조가 3부 전체의 뼈대를 이룬다. 단항 대 이항 논리 관계(표 III.1)와 PCF의 건전성–적절성–완전 추상화 사다리(표 III.2)이다.

*표 III.1 (단항 논리 관계 대 이항 논리 관계).*

:::table +header
*
  * 비교 축
  * 단항 논리 관계 (30장)
  * 이항 논리 관계 (31장)
*
  * 항수
  * 항 하나에 대한 술어: $`t\in\mathrm{Red}_T`
  * 두 의미 값에 대한 관계: $`d\mathrel{R_T} d'`
*
  * 기저 조항
  * 강정규화($`\mathrm{SN}`)
  * $`X`에서는 선택한 표현 관계 $`R`, $`\mathsf{Nat}`에서는 상등
*
  * 화살표 조항
  * 환원 가능한 인자를 환원 가능한 결과로 보냄
  * 관계된 인자 쌍을 관계된 결과 쌍으로 보냄
*
  * 목표 성질
  * STLC 강정규화 (정리 30.14)
  * 추상 타입의 표현 독립성 (따름정리 31.9)
*
  * 기본 정리
  * 환원 가능한 닫는 치환 아래 타입이 있는 모든 항이 $`\mathrm{Red}_T`에 속함
  * 관계된 환경 아래 타입이 있는 모든 항이 자기 자신과 관계됨
:::

*표 III.2 (PCF의 건전성, 계산적 적절성, 완전 추상화).*

:::table +header
*
  * 성질
  * 방향
  * 표준 PCF 영역에서의 성립 여부
*
  * 건전성 (34장)
  * 실행 $`\Rightarrow` 의미: $`t\Downarrow v\Rightarrow [\![t]\!]=[\![v]\!]`
  * 성립 (정리 34.11)
*
  * 계산적 적절성 (35–36장)
  * 기저 타입에서 의미 $`\Rightarrow` 실행: $`[\![t]\!]=[\![v]\!]\Rightarrow t\Downarrow v`
  * 성립 (정리 35.2)
*
  * 완전 추상화 (37장)
  * 문맥 동치 $`\Leftrightarrow` 표시 상등
  * “$`\Leftarrow`”만 성립; “$`\Rightarrow`”는 병렬 논리합 때문에 실패
:::

# III.4 3부 장 지도
%%%
tag := "part-3-s4"
number := false
%%%

30–31장은 단항·이항 논리 관계를 전개하고, 32장은 1부 직후에 독립적으로 읽을 수 있으며 귀납 타입의 대수·함자 어휘를 제공한다. 33–37장은 Scott 영역과 고정점 귀납에서 출발해 PCF 건전성·적절성·완전 추상화로 올라간다. 표 III.3이 여덟 장을 요약한다.

*표 III.3 (3부 장 지도, 30–37장).*

:::table +header
*
  * 장
  * 주제
  * 선행
  * 핵심 결과와 Lean 모듈
*
  * [30장](chapter-30/index.html)
  * 단항 논리 관계와 STLC 강정규화
  * 15, 19
  * 환원 가능성 후보(CR1–CR3), 기본 보조정리, 강정규화
*
  * [31장](chapter-31/index.html)
  * 이항 논리 관계와 표현 독립성
  * 26, 30
  * 모의, 기본 정리, 표현 독립성([`CounterClients.lean`](lean/CounterClients.html), [`TypedCounter.lean`](lean/TypedCounter.html))
*
  * [32장](chapter-32/index.html)
  * 초기 대수, 접기와 범주론
  * 1, 3
  * 접기의 유일성, 접기 융합, Lambek 보조정리([`Fold.lean`](lean/Fold.html), [`Algebra.lean`](lean/Algebra.html))
*
  * [33장](chapter-33/index.html)
  * 함수 영역과 Scott 귀납
  * 7, 8
  * 연속 함수 영역, 최소 고정점, 허용 성질 귀납
*
  * [34장](chapter-34/index.html)
  * PCF: 운영적·표시적 의미론
  * 21, 33
  * 평가의 건전성과 펼침 등식
*
  * [35장](chapter-35/index.html)
  * 계산적 적절성 I
  * 30, 34
  * 형식 근사 관계 $`\lhd_T`, 평가에 대한 닫힘, 허용성
*
  * [36장](chapter-36/index.html)
  * 계산적 적절성 II
  * 35
  * 기본 성질과 기저 타입에서의 계산적 적절성
*
  * [37장](chapter-37/index.html)
  * 적절성 활용, 완전 추상화와 현대 PL
  * 36
  * 의미론적 문맥 동치 증명, 병렬 논리합, 현대 연구 지평
:::

# III.5 반복되는 증명 기법과 범위
%%%
tag := "part-3-s5"
number := false
%%%

3부는 네 가지 증명 기법을 결합한다. (1) *타입으로 색인된 논리 관계* — 관계된 모든 닫는 치환이나 환경 아래의 열린 항에 대해 증명한다([30–31장](chapter-30/index.html)). (2) *초기성과 유일성* — 귀납 타입에서 나가는 두 함수가 모두 대수 준동형임을 보여 상등을 증명한다([32장](chapter-32/index.html)). (3) *Scott(고정점) 귀납* — $`P(\bot)`, 걸음 보존 $`P(x)\Rightarrow P(f(x))`, 허용성을 검증한다([33장](chapter-33/index.html)). (4) *구문–의미 논리 관계* — 형식 근사 관계 $`d\lhd_T t`에서 (1)과 (3)을 결합한다([35–36장](chapter-35/index.html)). 3부는 프로그램이 종료하거나 발산하는 순수 언어를 다루며, 가변 상태·제어·효과 핸들러·의존 타입으로의 확장(단계 색인·Kripke 논리 관계)은 [37장](chapter-37/index.html)에서 개관한다.
