-- English SHA-256: 3ffebdf1f6689f0fc63a3167937c3cd470725d4c8533c14ef27d99baae19a5f9
-- Terminology SHA-256: 2888690bae0f23d12ec36a47ef285e9f684fdafe8a1c7ea89a929135a8f274ad
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "2부 들어가며" =>
%%%
tag := "part-2"
file := "part-2"
number := false
%%%

:::chapterGuide
*이 부에서.* 2부([14–29장](chapter-14/index.html)): 값 호출 람다 계산을 고정된 핵심으로 삼아 타입·일반 재귀와 재귀 타입·타입 추론과 다형성·서브타이핑·가변 상태·타입 추상화·비국소 제어·선형/소유권 타입으로 확장한다.

*1부에서 이어서.* [1부](part-1/index.html)에서는 IMP에 운영적·표시적·공리적 의미론을 부여했다. 모든 IMP 명령은 정적 검사 없이 실행되며, 실패 방식은 비종료뿐이다.

*이어지는 내용.* [14장](chapter-14/index.html)은 바인딩과 포획 회피 치환으로 시작하고, [15장](chapter-15/index.html)은 평가 전략과 합류성을 증명하며, [16장](chapter-16/index.html)은 환경·클로저·CEK 기계([`CEK.lean`](lean/CEK.html) 포함)를 도입한다. [17–20장](chapter-17/index.html)은 STLC 타입 안전성([`ArithSafety.lean`](lean/ArithSafety.html), [`STLC.lean`](lean/STLC.html) 포함)을 증명하고, [21장](chapter-21/index.html)은 `fix`와 재귀 타입을 더하며, [22–26장](chapter-22/index.html)은 타입 추론([`Unify.lean`](lean/Unify.html)), `let` 다형성, 서브타이핑([`Subtyping.lean`](lean/Subtyping.html)), 가변 참조, System F를 전개하고, [27–28장](chapter-27/index.html)은 예외/CPS와 선형·소유권 타입을 더한다. [29장](chapter-29/index.html)이 2부를 마무리하고([`Safety.lean`](lean/Safety.html)) [3부](part-3/index.html)로 이어 준다.
:::

# II.1 왜 새 언어인가, 그리고 세 중심 질문
%%%
tag := "part-2-s1"
number := false
%%%

IMP에는 함수를 인자로 받는 함수도, 코드인 값도, 실행 전에 프로그램을 거부하는 수단도 없다. 컴파일러·시스템·하드웨어 엔지니어가 날마다 만나는 세계는 다르다. C++ 람다는 변수를 포획하고, Rust 클로저는 버퍼의 소유권을 이동시키며, OCaml 함수는 `1 + true`가 타입 검사를 통과하지 못해 거부되고, Java 메서드는 `Animal` 자리에 `Cat`을 받으며, C 프로그램은 잘못된 역참조로 멈춘다. 이런 현상을 연구하기 위해 _함수가 값_이고 _정적 판단_(타입)이 동적 동작을 예측하는 가장 작은 언어인 값 호출 람다 계산으로 옮겨 간다. 2부는 세 질문에 답한다.

1. *항은 어떻게 계산되는가?* 매개변수 치환이 어떻게 변수 포획을 피하며([14장](chapter-14/index.html)), 값 호출·이름 호출·완전 베타 축약은 어떻게 이어지고([15장](chapter-15/index.html)), 환경 기반 추상 기계(CEK)는 치환과 어떻게 일치하는가([16장](chapter-16/index.html))?
2. *타입은 무엇을 약속하는가?* 닫힌 항 $`t`가 타입 $`T`를 가지면($`\vdash t:T`) 평가는 결코 _막힌_ 항(값이 아닌 정규형)에 이르지 않는다. “타입이 맞는 프로그램은 잘못되지 않는다”는 구호는 _진행_과 _보존_ 두 정리로 구체화된다([17–20장](chapter-17/index.html)).
3. *그 약속은 확장 아래에서 어디까지 살아남는가?* 일반 재귀와 재귀 타입([21장](chapter-21/index.html)), 타입 추론과 다형성([22–23장](chapter-22/index.html)), 서브타이핑과 변성([24장](chapter-24/index.html)), 가변 참조([25장](chapter-25/index.html)), System F와 존재 타입([26장](chapter-26/index.html)), 예외와 CPS([27장](chapter-27/index.html)), 그리고 선형·소유권 타입([28장](chapter-28/index.html))을 더해도 안전성이 유지되는가? 깨지는 자리에서는 어떤 제한(값 제한, `Ref T`의 불변성, 문맥 분할 등)이 안전성을 되찾아 주는가?

# II.2 정의에 앞선 계산 예
%%%
tag := "part-2-s2"
number := false
%%%

[람다 카드 C.3](lambda-card/index.html#lambda-c3)의 구문으로 $`t = (\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0))\ (\lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x)`를 보자. $`\Gamma = f{:}\mathsf{Nat}\to\mathsf{Nat}`, $`s = \lambda x{:}\mathsf{Nat}.\ \mathsf{succ}\ x`라 쓰면 $`\Gamma\vdash 0:\mathsf{Nat}`(T-Zero), $`\Gamma\vdash f\,0:\mathsf{Nat}`과 $`\Gamma\vdash f\,(f\,0):\mathsf{Nat}`(T-Var, T-App)을 거쳐 $`\vdash \lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0):(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}`(T-Abs)을 얻고, $`\vdash s:\mathsf{Nat}\to\mathsf{Nat}`(T-Succ, T-Abs)과 합쳐 $`\vdash t:\mathsf{Nat}`(T-App)을 얻는다. 값 호출 평가는 표 II.1과 같이 진행된다.

*표 II.1 ($`t`의 값 호출 추적, 모든 중간 항의 타입은 $`\mathsf{Nat}`).*

:::table +header
*
  * 단계
  * 항
  * 규칙
*
  * 0
  * $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ f\,(f\,0))\ s`
  * —
*
  * 1
  * $`s\,(s\,0)`
  * E-AppAbs (인자 $`s`는 값)
*
  * 2
  * $`s\,(\mathsf{succ}\ 0)`
  * E-App2, 그 안에서 E-AppAbs
*
  * 3
  * $`\mathsf{succ}\ (\mathsf{succ}\ 0)`
  * E-AppAbs (인자는 수 값)
:::

모든 중간 항이 타입 $`\mathsf{Nat}`을 유지하며 값으로 끝난다. 반면 타입이 없는 $`\mathsf{succ}\ \mathsf{true}`는 막힌 항이며 T-Succ가 거부한다. 1단계에서 본체 안의 $`f`를 $`s`로 바꿀 때 단순 문자열 치환은 변수를 포획할 수 있으므로 2부는 [14장](chapter-14/index.html)의 바인딩과 치환에서 출발한다.

# II.3 대상 언어, 참조 카드, 두 가지 대조
%%%
tag := "part-2-s3"
number := false
%%%

2부의 모든 문법·판단·규칙 이름은 Pierce의 _Types and Programming Languages_를 따라 [람다 언어 카드](lambda-card/index.html)([C.1](lambda-card/index.html#lambda-c1)–[C.9](lambda-card/index.html#lambda-c9))에 모아 두었다. 판단은 한 걸음 $`t\to t'`([25장](chapter-25/index.html)부터는 저장소를 붙여 $`t\mid\mu\to t'\mid\mu'`), 여러 걸음 $`t\to^*t'`, 타입 판단 $`\Gamma\vdash t:T`(저장소 포함 시 $`\Gamma\mid\Sigma\vdash t:T`, [28장](chapter-28/index.html)에서는 $`\Gamma\vdash_{\mathrm L} t:T`)으로 고정한다. 2부는 서로 다른 두 운영 모델(표 II.2)과 타입 안전성의 두 절반(표 II.3)을 사용한다.

*표 II.2 (치환 모델 대 CEK 환경 모델).*

:::table +header
*
  * 비교 축
  * 치환 모델 (14–15장, 17–29장)
  * 환경·클로저·CEK 모델 (16장)
*
  * 변수 바인딩
  * 매개변수를 본체 안에서 $`[x\mapsto v]t`로 치환
  * 매개변수를 환경 $`\rho`에서 조회
*
  * 함수 값
  * 람다 추상 $`\lambda x.t`
  * 클로저 $`\langle\lambda x.t,\rho\rangle`
*
  * 다음 계산 위치
  * 합동 규칙(평가 문맥 $`E[\,]`)
  * 명시적 연속 스택 $`\kappa`
*
  * 비용 모델
  * 항을 복사함; 추상 명세
  * 환경을 공유함; 실제 인터프리터에 가까움
*
  * 주된 증명 용도
  * 진행, 보존, 치환 보조정리
  * 치환 모델과의 동치 (정리 16.17)
:::

*표 II.3 (진행 대 보존).*

:::table +header
*
  * 비교 축
  * 진행
  * 보존
*
  * 전제
  * $`\vdash t:T`
  * $`\vdash t:T`이고 $`t\to t'`
*
  * 결론
  * $`t`는 값이거나, $`t\to t'`인 $`t'`가 존재
  * $`\vdash t':T`
*
  * 막힌 항 배제에서의 역할
  * 현재 항이 막혀 있지 않음
  * 다음 항도 다시 타입을 가져 진행을 다시 적용할 수 있음
*
  * 전형적 증명
  * 타입 유도에 대한 귀납 + 정준형
  * 타입 유도(또는 걸음)에 대한 귀납 + 치환 보조정리
:::

# II.4 2부 장 지도
%%%
tag := "part-2-s4"
number := false
%%%

핵심 척추는 14 → 17 → 18 → 19 → 20 → 21로 이어지며, 14 → 15 → 16은 비타입 운영적 의미론과 CEK 기계를 전개하고, 이후 장들은 단순 타입에서 가지를 뻗는다. 표 II.4는 2부 전체 열여섯 개 장(14–29장)을 요약한다.

*표 II.4 (2부 장 지도, 14–29장).*

:::table +header
*
  * 장
  * 주제
  * 핵심 결과
*
  * [14장](chapter-14/index.html)
  * 바인딩과 포획 회피 치환
  * 치환은 알파 동치와 자유 변수를 존중한다
*
  * [15장](chapter-15/index.html)
  * 평가 전략과 합류성
  * 값 호출·이름 호출 결정성, $`\Omega` 발산, 병렬 축약을 통한 Church–Rosser
*
  * [16장](chapter-16/index.html)
  * 환경, 클로저, CEK 기계
  * CEK와 값 호출 치환의 동치 ([`CEK.lean`](lean/CEK.html))
*
  * [17장](chapter-17/index.html)
  * Bool과 Nat의 타입 안전성
  * 정준형, 진행, 보존 ([`ArithSafety.lean`](lean/ArithSafety.html))
*
  * [18장](chapter-18/index.html)
  * 약화, 치환, 문맥
  * 타입 보존 항 치환 보조정리 ([`STLC.lean`](lean/STLC.html))
*
  * [19장](chapter-19/index.html)
  * 함수, 진행과 보존
  * STLC의 타입 안전성 ([`STLC.lean`](lean/STLC.html))
*
  * [20장](chapter-20/index.html)
  * 곱, 합, 커리–하워드 대응
  * 안전성의 확장, 증명은 프로그램이다 ([`STLC.lean`](lean/STLC.html))
*
  * [21장](chapter-21/index.html)
  * `fix`, 재귀 타입, ADT
  * `fix`의 보존, 동형 재귀 대 동치 재귀 타입
*
  * [22장](chapter-22/index.html)
  * 타입 검사, 제약과 단일화
  * 단일화의 건전성·완전성·종료성 ([`Unify.lean`](lean/Unify.html))
*
  * [23장](chapter-23/index.html)
  * let 다형성
  * Hindley–Milner 일반화
*
  * [24장](chapter-24/index.html)
  * 서브타이핑과 변성
  * 포섭 아래의 진행과 보존; 알고리즘적 서브타이핑 ([`Subtyping.lean`](lean/Subtyping.html))
*
  * [25장](chapter-25/index.html)
  * 가변 참조와 값 제한
  * 저장소 타입 확장 $`\Sigma\subseteq\Sigma'` 아래의 보존
*
  * [26장](chapter-26/index.html)
  * System F와 존재 타입
  * 매개변수적 다형성과 추상 타입
*
  * [27장](chapter-27/index.html)
  * 예외와 CPS
  * 미포착 예외를 포함한 진행; 타입 보존 CPS 변환과 `callcc`
*
  * [28장](chapter-28/index.html)
  * 선형 타입과 소유권 타입
  * 문맥 분할, 선형 치환, 자원 안전성, Rust 소유권
*
  * [29장](chapter-29/index.html)
  * 2부 결말
  * 안전성 결과 종합([`Safety.lean`](lean/Safety.html))과 3부로의 다리
:::

# II.5 반복되는 증명 기법, 한계, 3부로의 다리
%%%
tag := "part-2-s5"
number := false
%%%

2부는 구조적 귀납법([1장](chapter-01/index.html))과 유도에 대한 귀납법([3장](chapter-03/index.html))에 네 가지 핵심 기법을 더한다. (1) 알파 동치를 법으로 한 항 크기에 대한 귀납([14장](chapter-14/index.html)), (2) 타입 유도에 대한 귀납([17–29장](chapter-17/index.html)), (3) 역전과 정준형, (4) 임의의 문맥에 대해 일반화된 타입 보존 항 치환 보조정리([18장](chapter-18/index.html))이며, [25장](chapter-25/index.html)의 저장소 타입 확장과 [28장](chapter-28/index.html)의 서로소 문맥 분할이 같은 패턴을 되풀이한다. 구문적 타입 안전성은 종료(안전성은 발산을 허용하지만 순수 STLC가 왜 종료하는가), 프로그램 동치(추상 타입의 두 구현이 언제 구별 불가능한가), 재귀 프로그램의 수학적 의미라는 세 물음을 남겨 둔다. [3부](part-3/index.html)는 이에 차례로 답한다. [30장](chapter-30/index.html)은 단항 논리 관계로 강정규화를 증명하고, [31장](chapter-31/index.html)은 이항 논리 관계로 표현 독립성을 증명하며, [32장](chapter-32/index.html)은 식의 접기와 초기 대수를 다루고, [33–37장](chapter-33/index.html)은 PCF를 위한 영역 이론과 계산적 적절성을 세운다.
