-- English SHA-256: 647d7192e08eb12717d9c1f09abf39ae1f3ffb4a316aadf022677804e70f31bb
-- Terminology SHA-256: f28ec9dceff19f7074609fd7857494a7615767002c278d3358f89afe370f1c6e
import PLBook.Disclosure
import PLBook.Lambda.ArithSafety

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Bool·Nat의 타입 안전성" =>
%%%
tag := "ch17"
file := "chapter-17"
%%%

:::chapterGuide
*이 장에서.* 2부 · 산술–불리언 언어([C.2](lambda-card/index.html#lambda-c2))의 정적·동적 의미론. 값, 한 걸음 나아가는 항, 막힌 항을 구별하고 정준형·진행·보존을 증명한 뒤 이를 묶어 타입 안전성을 얻으며, 안전성이 _주장하지 않는_ 바를 정확히 밝힌다.

*15–16장의 한계.* 한 걸음 평가는 결정적이다([15장](chapter-15/index.html#ch15-s3)). 곧 모든 항에는 다음 걸음이 _많아야 하나_ 존재한다. 결정성의 눈에는 끝난 값과 막힌 항이 똑같이 보인다. 둘 다 다음 걸음이 없기 때문이다.

*이어지는 내용.* [18장](chapter-18/index.html)에서 함수에 필요한 약화와 치환 보조정리를 증명하고, [19장](chapter-19/index.html)에서 여기서 시작한 안전성 표에 2행을 더해 단순 타입 람다 계산으로 진행과 보존을 확장한다.
:::

이 장은 함수와 CEK 기계를 잠시 내려놓고 C.2의 변수 없는 Bool/Nat 산술 언어에서 시작한다. 이 작은 언어에 타입을 주어 진행과 보존을 따로 살핀다(1행). 아래 다섯 결과를 본문에서 증명하며 Lean 4로도 검증한다.

*Lean 4* · [ArithSafety.lean](lean/ArithSafety.html) (5개 결과: 역전, 정준형, 진행, 보존, 타입 안전성)

# 동기: 결정성만으로는 부족하다
%%%
tag := "ch17-motivation"
%%%

*이 장의 목표.* 이 장을 마치면 막힌 항을 값이나 한 걸음 나아가는 항과 구별할 수 있다. 타입 유도를 세우고 역전할 수 있다. 진행과 보존을 각각 증명에 필요한 정보를 담은 유도에 대한 귀납으로 증명할 수 있다. 두 정리를 묶어 타입 안전성을 얻을 수 있다. 또한 안전성이 _약속하지 않는_ 것이 무엇인지 정확히 말할 수 있다.

[15장](chapter-15/index.html#ch15-s3)은 든든한 사실 하나로 끝났다. 한 걸음 평가는 결정적이다. 모든 항 $`t`에 대해 $`t\to t'`인 $`t'`는 _많아야 하나_ 존재한다. 다음 걸음이 있다면, 그것은 이미 정해져 있다.

이제 이 진술을 항 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`에 비추어 읽어 보자. 가드 $`0`은 이미 값이므로, 가드의 한 걸음을 요구하는 E-If는 적용되지 않는다. E-IfTrue와 E-IfFalse는 가드가 $`\mathsf{true}`나 $`\mathsf{false}`이어야 하므로 이것들도 적용되지 않는다. 이 항에는 다음 걸음이 _없다_. 그래도 이 항에 대해 결정성은 성립한다. 0개는 많아야 하나이기 때문이다. 결정성의 눈으로 보면, 답을 내고 끝난 항과 중간에 실패한 항은 똑같아 보인다. 둘 다 다음 걸음이 없다.

그래서 우리는 이와 다른 두 번째 보장을 원한다. _항이 값이 아니면 다음 걸음이 있다._ 또한 이 보장을 프로그램을 실행하기 _전에_ 확인하고 싶다. 위의 실패에는 알아볼 수 있는 모양이 있다. 모든 규칙이 불리언을 기대하는 자리에 수가 놓여 있다. 타입은 항이 만들어 낼 수 있는 값의 종류로 항을 분류한다. 타입 유도는 아무것도 평가하지 않고 검사할 수 있다. 컴파일러 엔지니어에게 익숙한 패턴이다. 타입 검사기는 컴파일 시간에 돌고, 이 장의 정리는 그 검사가 실행 시간에 무엇을 보장하는지 설명한다.

이 장 전체에서 하나의 실행 예 항을 따라간다.

$$`t_{\mathrm{run}}\;\coloneqq\;\mathsf{if}\ \mathsf{iszero}\ 0\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0.`

§17.3에서는 $`t_{\mathrm{run}}`에 타입 유도를 주고, $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`에는 왜 타입 유도가 없는지 살핀다. §17.4에서는 E-IszeroZero를 전제로 둔 E-If로 이루어지는 $`t_{\mathrm{run}}`의 첫 걸음이 진행 증명의 본보기가 된다. 같은 걸음에서 보존이 타입을 어떻게 다시 세우는지도 본다. §17.5에서는 $`t_{\mathrm{run}}`을 $`\mathsf{succ}\ 0`까지 끝까지 따라가고, 그 여정의 어느 부분을 안전성 정리가 설명하는지 정확히 묻는다.

# 값, 걸음, 막힌 항
%%%
tag := "ch17-s1"
%%%

먼저 손으로 계산하고, 그다음에 정의한다.

*예 17.1 (규칙 세 개로 된 한 걸음 유도).* 다음 항을 보자.

$$`u\;\coloneqq\;\mathsf{pred}\ (\mathsf{succ}\ (\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)).`

아직 E-PredSucc는 적용되지 않는다. 이 규칙은 $`\mathsf{pred}\ (\mathsf{succ}\ nv_1)` 꼴을 요구하는데, succ의 인자가 수 값이 아니라 조건식이기 때문이다. 조건식은 E-IfTrue로 한 걸음 나아간다. E-Succ가 이 걸음을 succ 위로 올리고, E-Pred가 그 결과를 pred 위로 올린다.

$$`\dfrac{\dfrac{\dfrac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0\to 0}\;\textsf{E-IfTrue}}{\mathsf{succ}\ (\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0)\to\mathsf{succ}\ 0}\;\textsf{E-Succ}}{u\to\mathsf{pred}\ (\mathsf{succ}\ 0)}\;\textsf{E-Pred}`

이것은 _한_ 걸음이고, 그 유도에는 규칙이 세 개 있다. 다음 걸음은 $`nv_1=0`으로 둔 E-PredSucc에 의한 $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0`이며, 그 유도에는 규칙이 하나뿐이다. 한 걸음의 유도 크기와 걸음 수는 서로 다른 것을 잰다. 진행과 보존은 한 걸음에 관한 것이고, 안전성은 임의 개수의 걸음에 관한 것이다. ([16장](chapter-16/index.html#ch16-s4)의 용어로 말하면, E-Pred 위에 E-Succ를 쌓은 것은 레덱스를 둘러싼 평가 문맥 $`\mathsf{pred}\ (\mathsf{succ}\ [\cdot])`이다.)

실행 예 항도 같은 방식으로 움직인다. 첫 걸음은 E-If로 올린 E-IszeroZero, 즉 $`\mathsf{iszero}\ 0\to\mathsf{true}`이다.

$$`t_{\mathrm{run}}\to\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0.`

이 걸음은 §17.4에서 다시 쓴다.

*예 17.2 (막힌 항).* $`\mathsf{pred}\ (\mathsf{succ}\ \mathsf{false})`를 보자. 구문상으로는 pred가 succ 바로 위에 있지만, 어떤 규칙도 적용되지 않는다.

1. E-PredZero는 인자로 $`0`을 요구한다.
2. E-PredSucc는 $`\mathsf{succ}\ nv_1`을 요구하는데, $`\mathsf{false}`는 수 값이 아니다.
3. E-Pred는 걸음 $`\mathsf{succ}\ \mathsf{false}\to t_1'`을 요구한다. 결론이 succ로 시작하는 규칙은 E-Succ뿐이고, 이 규칙은 $`\mathsf{false}`에서의 걸음을 요구한다. 결론이 $`\mathsf{false}`로 시작하는 규칙은 없다.

따라서 이 항에는 다음 걸음이 없다. pred로 시작하는 값은 없으므로 이 항은 값도 아니다. 첫머리의 항 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`도 같은 방식의 점검으로 실패한다. 두 항 모두, 모든 규칙이 한 종류의 값을 기대하는 자리에 다른 종류의 값이 놓여 있다.

*정의 17.3 (값, 평가 유도, 막힌 항).* [C.2](lambda-card/index.html#lambda-c2)의 항과 평가 규칙을 사용한다.

* *값*은 $`v::=\mathsf{true}\mid\mathsf{false}\mid nv`이고, 여기서 *수 값*은 $`nv::=0\mid\mathsf{succ}\ nv`이다.
* 각 평가 규칙은 [A.3](imp-card/index.html#imp-a3)에서와 같은 추론 규칙이다. 한 걸음 관계 $`t\to t'`은 그 유도가 존재할 때, 그리고 오직 그 때에만 성립한다. 이러한 유도를 *평가 유도*(evaluation derivation)라 한다.
* $`t\to t'`인 $`t'`가 존재하지 않으면 항 $`t`를 *정규형*이라 한다.
* 정규형이면서 값이 아닌 항을 *막힌 항*(stuck term)이라 한다.

이 언어에는 변수가 없으므로 C.2의 모든 항은 닫힌 항이다. [4장](chapter-04/index.html#ch04-progress)의 막힌 IMP 구성과 비교해 보라. 거기서 진행은 타입이 있는 항이 아니라 구성의 성질이었다.

# 타입 판단, 역전, 정준형
%%%
tag := "ch17-s2"
%%%

*정의 17.4 (타입 판단).* 타입은 $`T::=\mathsf{Bool}\mid\mathsf{Nat}`이다. C.2의 타입 규칙을 빈 문맥으로 쓰고 $`\vdash t:T`로 적는다. 규칙은 T-True, T-False($`\vdash\mathsf{true}:\mathsf{Bool}`, $`\vdash\mathsf{false}:\mathsf{Bool}`), T-Zero($`\vdash 0:\mathsf{Nat}`), T-Succ와 T-Pred($`\vdash t_1:\mathsf{Nat}`에서 $`\vdash\mathsf{succ}\ t_1:\mathsf{Nat}`과 $`\vdash\mathsf{pred}\ t_1:\mathsf{Nat}`을 결론), T-IsZero($`\vdash t_1:\mathsf{Nat}`에서 $`\vdash\mathsf{iszero}\ t_1:\mathsf{Bool}`을 결론), 그리고 다음 규칙이다.

$$`\frac{\vdash t_1:\mathsf{Bool}\quad\vdash t_2:T\quad\vdash t_3:T}{\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T}\;\textsf{T-If}.`

어떤 타입 $`T`에 대해 $`\vdash t:T`이면 항 $`t`를 *타입이 있는 항*이라 한다.

실행 예 항의 타입 유도는 다음과 같다.

$$`\dfrac{\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{iszero}\ 0:\mathsf{Bool}}\;\textsf{T-IsZero}\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{succ}\ 0:\mathsf{Nat}}\;\textsf{T-Succ}\qquad\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash t_{\mathrm{run}}:\mathsf{Nat}}\;\textsf{T-If}`

문법은 어떤 트리가 항인지 정한다. 타입 규칙은 이 언어의 *정적 의미론*(static semantics)으로, 트리를 실행하지 않고 분류한다. 평가 규칙은 *동적 의미론*(dynamic semantics)으로, 항이 어떻게 한 걸음 나아가는지 정한다. 두 질문의 답은 서로 다를 수 있다.

막힌 항 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`에는 타입이 없다. 유도가 있다면 결론이 조건식인 유일한 타입 규칙 T-If로 끝나야 하고, 그 첫 전제는 $`\vdash 0:\mathsf{Bool}`이어야 한다. 그런데 결론에서 $`0`에 타입을 주는 규칙은 T-Zero뿐이고, 그 타입은 Nat이다. 같은 이유로 $`\mathsf{pred}\ (\mathsf{succ}\ \mathsf{false})`에도 타입이 없다. T-Succ가 $`\vdash\mathsf{false}:\mathsf{Nat}`을 요구하기 때문이다. 다음 보조정리는 이 추론을 모든 항의 꼴에 대해 한 번에 정리한다.

*보조정리 17.5 (타입 판단의 역전).* 모든 타입 $`T`와 모든 항 $`t_1,t_2,t_3`에 대해 다음이 성립한다.

* (a) $`\vdash\mathsf{true}:T`이거나 $`\vdash\mathsf{false}:T`이면 $`T=\mathsf{Bool}`이다.
* (b) $`\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T`이면 $`\vdash t_1:\mathsf{Bool}`, $`\vdash t_2:T`, $`\vdash t_3:T`이다.
* (c) $`\vdash 0:T`이면 $`T=\mathsf{Nat}`이다.
* (d) $`\vdash\mathsf{succ}\ t_1:T`이거나 $`\vdash\mathsf{pred}\ t_1:T`이면 $`T=\mathsf{Nat}`이고 $`\vdash t_1:\mathsf{Nat}`이다.
* (e) $`\vdash\mathsf{iszero}\ t_1:T`이면 $`T=\mathsf{Bool}`이고 $`\vdash t_1:\mathsf{Nat}`이다.

*증명 전략.* 귀납은 필요 없다. 항의 각 꼴은 정확히 한 타입 규칙의 결론이므로, 어떤 유도든 마지막 규칙이 강제된다.

*증명.*

1. 항의 꼴 하나와 가정의 유도 $`D`를 고정한다.
2. 정의 17.4의 규칙들의 결론을 살펴본다. 항의 각 꼴에 대해, 결론이 그 꼴인 규칙은 정확히 하나다.
3. 역전([1장, §1.3](chapter-01/index.html#ch01-s4))에 의해 $`D`는 그 규칙으로 끝난다.
4. 그 규칙의 결론이 $`T`를 정하고, 전제들이 나머지 주장이다. $`\square`

:::disclosure
Lean 4 형식화 · `inversion_ite` / `inversion_succ` / `inversion_pred` / `inversion_iszero`

```signature
theorem PLBook.Lambda.Arith.inversion_ite
    {c t e : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (h : PLBook.Lambda.Arith.HasType (PLBook.Lambda.Arith.Tm.ite c t e) T) :
    PLBook.Lambda.Arith.HasType c PLBook.Lambda.Arith.Ty.bool ∧
      PLBook.Lambda.Arith.HasType t T ∧ PLBook.Lambda.Arith.HasType e T
```

```signature
theorem PLBook.Lambda.Arith.inversion_iszero
    {t : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (h : PLBook.Lambda.Arith.HasType (PLBook.Lambda.Arith.Tm.iszero t) T) :
    T = PLBook.Lambda.Arith.Ty.bool ∧ PLBook.Lambda.Arith.HasType t PLBook.Lambda.Arith.Ty.nat
```

각 역전 절은 귀납 관계 `HasType`에 대한 `cases` 한 번으로 증명된다. [ArithSafety.lean에서 전체 증명 보기](lean/ArithSafety.html#inversion_ite)
:::

이제 세 가드를 비교해 보자. 항 $`\mathsf{iszero}\ (\mathsf{pred}\ 0)`은 타입이 Bool이지만 값이 아니다. 이 가드를 가진 조건식은 E-If로 가드 안에서 한 걸음 나아간다. 항 $`\mathsf{succ}\ 0`은 값이지만 타입이 Nat이다. 이것으로 가지를 고르는 규칙은 없다. 항 $`\mathsf{true}`는 값이면서 _동시에_ 타입이 Bool이고, E-IfTrue가 적용된다. 두 사실이 함께 있어야만 계산 규칙이 요구하는 모양이 나온다. 어떤 타입의 *정준형*(canonical form)이란 그 타입의 값이 가질 수 있는 모양이다.

*보조정리 17.6 (정준형).* $`v`를 값이라 하자.

* (a) $`\vdash v:\mathsf{Bool}`이면 $`v=\mathsf{true}`이거나 $`v=\mathsf{false}`이다.
* (b) $`\vdash v:\mathsf{Nat}`이면 $`v`는 수 값이다.

*증명 전략.* 값의 문법(정의 17.3)에 대한 경우 분석을 하고, 보조정리 17.5로 맞지 않는 경우를 배제한다.

*증명.*

1. 정의 17.3에 의해 $`v`는 $`\mathsf{true}`, $`\mathsf{false}`, $`0`, 또는 어떤 수 값 $`nv_1`에 대한 $`\mathsf{succ}\ nv_1`이다.
2. (a) $`v=0`이면 보조정리 17.5(c)에서 $`\mathsf{Bool}=\mathsf{Nat}`을 얻는다. $`v=\mathsf{succ}\ nv_1`이면 보조정리 17.5(d)에서 $`\mathsf{Bool}=\mathsf{Nat}`을 얻는다. 둘 다 불가능하므로 $`v`는 $`\mathsf{true}`나 $`\mathsf{false}`이다.
3. (b) $`v`가 $`\mathsf{true}`나 $`\mathsf{false}`이면 보조정리 17.5(a)에서 $`\mathsf{Nat}=\mathsf{Bool}`을 얻는데, 이는 불가능하다. 따라서 $`v`는 $`0`이거나 $`\mathsf{succ}\ nv_1`, 즉 수 값이다. $`\square`

:::disclosure
Lean 4 형식화 · `canonical_bool` / `canonical_nat`

```signature
theorem PLBook.Lambda.Arith.canonical_bool
    {v : PLBook.Lambda.Arith.Tm}
    (hv : PLBook.Lambda.Arith.Value v)
    (ht : PLBook.Lambda.Arith.HasType v PLBook.Lambda.Arith.Ty.bool) :
    v = PLBook.Lambda.Arith.Tm.tru ∨ v = PLBook.Lambda.Arith.Tm.fls
```

```signature
theorem PLBook.Lambda.Arith.canonical_nat
    {v : PLBook.Lambda.Arith.Tm}
    (hv : PLBook.Lambda.Arith.Value v)
    (ht : PLBook.Lambda.Arith.HasType v PLBook.Lambda.Arith.Ty.nat) :
    PLBook.Lambda.Arith.NumVal v
```

두 증명 모두 `Value v`를 경우 분할하고 맞지 않는 생성자를 `cases ht`로 배제한다. [ArithSafety.lean에서 전체 증명 보기](lean/ArithSafety.html#canonical_bool)
:::

$`v`가 값이라는 가정은 뺄 수 없다. $`\vdash\mathsf{iszero}\ 0:\mathsf{Bool}`이지만 $`\mathsf{iszero}\ 0`은 $`\mathsf{true}`도 $`\mathsf{false}`도 아니다.

# 진행과 보존
%%%
tag := "ch17-s3"
%%%

실행 예 항의 첫 걸음이 진행의 패턴을 보여 준다. 가드 $`\mathsf{iszero}\ 0`이 $`\mathsf{true}`로 한 걸음 나아가고, E-If가 이 걸음을 $`t_{\mathrm{run}}`으로 올린다. 그 걸음 뒤의 가드는 타입이 Bool인 값 $`\mathsf{true}`이고, E-IfTrue가 적용된다. 진행의 증명은 이 패턴을 따른다. _먼저 가드에게 묻는다._

증명에 앞서, 이 장이 기대고 있는 개념 쌍을 정리한다.

:::table +header
*
  * 측면
  * 진행 (정리 17.7)
  * 보존 (정리 17.8)
*
  * 전제
  * $`\vdash t:T`
  * $`\vdash t:T` 그리고 $`t\to t'`
*
  * 결론
  * $`t`는 값이거나 $`\exists t'.\ t\to t'`
  * $`\vdash t':T`
*
  * 귀납 대상
  * $`\vdash t:T`의 타입 유도
  * $`t\to t'`의 평가 유도
*
  * 마지막 규칙이 주는 정보
  * $`t`의 꼴과 부분항의 타입
  * $`t`와 $`t'` 사이에서 바뀐 것
*
  * 핵심 보조정리
  * 정준형(보조정리 17.6), 값인 경우에만
  * 역전(보조정리 17.5)
*
  * 막힌 항 배제에서의 역할
  * 현재의 타입 있는 항은 막혀 있지 않다
  * 다음 항도 다시 타입이 있으므로 진행을 다시 적용할 수 있다
:::

*정리 17.7 (진행).* 모든 항 $`t`와 모든 타입 $`T`에 대해, $`\vdash t:T`이면 $`t`는 값이거나 $`t\to t'`인 항 $`t'`가 존재한다.

*증명 전략.* $`\vdash t:T`의 타입 유도 $`D`에 대한 귀납을 한다([1장, §1.4](chapter-01/index.html#ch01-s5)). 마지막 타입 규칙에서 $`t`의 꼴과 적용 가능한 평가 규칙을 찾는다. 그 규칙의 전제는 부분항의 타입을 준다. 부분항에 대한 귀납가정은 두 경우의 _논리합_이다. 부분항이 값인 경우에만 정준형을 쓴다. $`D:\ \vdash t:T`에 대한 귀납 성질은 다음과 같다.

$$`P(D)\coloneqq t\ \text{is a value}\ \lor\ \exists t',\ t\to t'.`

T-If 경우는 T-If(정의 17.4)와 C.2의 평가 규칙 세 개를 쓴다.

$$`\frac{t_1\to t_1'}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3}\;\textsf{E-If}\quad\frac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t_2}\;\textsf{E-IfTrue}\quad\frac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t_3}\;\textsf{E-IfFalse}`

*증명. T-If 경우.* $`D`가 T-If로 끝난다고 하자. 그러면 $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`이고, $`D`의 전제는 $`D_1:\ \vdash t_1:\mathsf{Bool}`, $`D_2:\ \vdash t_2:T`, $`D_3:\ \vdash t_3:T`이다. 가드에 대한 귀납가정은 다음과 같다.

$$`P(D_1):\quad t_1\ \text{is a value}\ \lor\ \exists t_1',\ t_1\to t_1'.`

1. $`t`가 값이거나 한 걸음 나아감을 보여야 한다. 조건식인 값은 없으므로 목표는 다음이 된다. 목표: $`\exists t'.\ \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t'`.
2. $`P(D_1)`을 적용한다. 이것은 선언이므로 목표가 두 개로 갈라진다. 같은 목표에 각각 새 가정이 하나씩 붙는다. (증명 보조기에서와 똑같이, 가정에 대한 경우 나누기다.) 두 경우가 3단계와 4–5단계이다.
3. $`t_1\to t_1'`이라 하자. 이 걸음을 전제로 둔 E-If에서 $`t\to\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`을 얻는다.
4. $`t_1`이 값이라 하자. $`D_1`의 결론은 $`\vdash t_1:\mathsf{Bool}`이다. 값 $`t_1`에 보조정리 17.6(a)를 적용하면 $`t_1=\mathsf{true}`이거나 $`t_1=\mathsf{false}`이다.
5. $`t_1=\mathsf{true}`이면 E-IfTrue에서 $`t\to t_2`를 얻는다. $`t_1=\mathsf{false}`이면 E-IfFalse에서 $`t\to t_3`을 얻는다.

모든 경우에 $`t`는 한 걸음 나아간다. $`D_1`의 _결론_을 쓰는 곳은 4단계뿐이며, 2단계는 $`D_1`을 귀납가정을 통해서만 쓴다. 귀납가정 $`P(D_2)`와 $`P(D_3)`은 쓰지 않는다. 조건식이 한 걸음 나아가는 데에는 가지가 값일 필요도, 한 걸음 나아갈 필요도 없다.

*T-True, T-False, T-Zero 경우.* $`t`는 $`\mathsf{true}`, $`\mathsf{false}`, $`0` 중 하나로 값이다.

*단항 경우 T-Succ, T-Pred, T-IsZero.* 각 경우 $`D`에는 전제가 정확히 하나, $`D_1:\ \vdash t_1:\mathsf{Nat}`이 있고, 그 귀납가정은 다음과 같다.

$$`P(D_1):\quad t_1\ \text{is a value}\ \lor\ \exists t_1',\ t_1\to t_1'.`

위의 2단계처럼 $`P(D_1)`을 적용한다. $`P(D_1)`이 선언이므로 아래 두 경우가 모든 가능성을 덮는다. $`t_1`의 구문으로 경우를 나누지 _않는다_.

1. T-Succ, $`t=\mathsf{succ}\ t_1`. $`t_1\to t_1'`이면 E-Succ에서 $`t\to\mathsf{succ}\ t_1'`을 얻는다. $`t_1`이 값이면 $`D_1`과 보조정리 17.6(b)에 의해 수 값 $`nv_1`이 되므로, $`t=\mathsf{succ}\ nv_1` 자체가 값이다.
2. T-Pred, $`t=\mathsf{pred}\ t_1`. $`t_1\to t_1'`이면 E-Pred가 적용된다. $`t_1`이 값이면 보조정리 17.6(b)에 의해 $`t_1=0`이거나 $`t_1=\mathsf{succ}\ nv_1`이고, E-PredZero나 E-PredSucc가 적용된다.
3. T-IsZero: T-Pred와 같고, E-IsZero, E-IszeroZero, E-IszeroSucc를 쓴다.

T-If 경우와 마찬가지로 정준형은 $`P(D_1)`의 값인 경우에서만 쓴다. 이로써 모든 $`D`에 대해 $`P(D)`가 증명되었다. $`\square`

:::disclosure
Lean 4 형식화 · `progress`

```signature
theorem PLBook.Lambda.Arith.progress
    {t : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (ht : PLBook.Lambda.Arith.HasType t T) :
    PLBook.Lambda.Arith.Value t ∨ ∃ t', PLBook.Lambda.Arith.Step t t'
```

Lean 증명은 `ht : HasType t T`에 대해 귀납하며, 각 부분항 귀납가정의 선언을 경우 분할하고 값인 가지에서만 `canonical_bool`이나 `canonical_nat`을 호출한다. [ArithSafety.lean에서 전체 증명 보기](lean/ArithSafety.html#progress)
:::

보존은 한 걸음을 따라가며 타입을 지킨다. 실행 예 항은 E-IszeroZero를 전제로 둔 E-If로 $`t'=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0`으로 나아간다. 보조정리 17.5(b)로 $`\vdash t_{\mathrm{run}}:\mathsf{Nat}`을 역전하면 $`\vdash\mathsf{iszero}\ 0:\mathsf{Bool}`, $`\vdash\mathsf{succ}\ 0:\mathsf{Nat}`, $`\vdash 0:\mathsf{Nat}`을 얻는다. T-True에 의해 $`\vdash\mathsf{true}:\mathsf{Bool}`이므로 가드의 걸음은 타입 Bool을 지킨다. T-If가 새 가드 타입과 옛 두 가지의 타입으로부터 $`\vdash t':\mathsf{Nat}`을 세운다. E-IfTrue에 의한 다음 걸음은 $`\mathsf{succ}\ 0`을 주며, 그 타입은 이미 전제에 있다. 첫 걸음에서는 증명이 T-If로 새 유도를 세우고, 둘째 걸음에서는 전제를 재사용한다.

*정리 17.8 (보존).* 모든 항 $`t,t'`와 모든 타입 $`T`에 대해, $`\vdash t:T`이고 $`t\to t'`이면 $`\vdash t':T`이다.

*증명 전략 — 무엇에 대해 귀납할 것인가.* 진행과 보존 모두 전제에 타입 판단이 들어 있으므로, 전제의 _종류_만으로는 귀납 대상을 정할 수 없다. 이를 정하는 것은 유도의 마지막 규칙이 주는 정보다. 진행에서는 마지막 타입 규칙이 $`t`의 꼴과 부분항의 타입을 주는데, 이것이 바로 평가 규칙을 고르는 데 필요한 것이다. 보존에서는 마지막 평가 규칙이 $`t`와 $`t'` 사이에서 무엇이 바뀌었는지 알려 준다. 평가 전제가 있는 규칙(E-If, E-Succ, E-Pred, E-IsZero)만 귀납가정이 필요하며, 그 전제에 귀납가정을 적용한다. (대신 타입 판단에 대해 귀납하면, T-If 경우에서 어느 평가 규칙이 걸음을 만들었는지에 대해 두 번째 경우 나누기를 해야 한다.) $`E:t\to t'`에 대한 귀납 성질은 다음과 같다.

$$`Q(E)\coloneqq\forall T,\ (\vdash t:T)\Rightarrow(\vdash t':T).`

[3장](chapter-03/index.html#ch03-s2)에서 최종 상태를 그렇게 했듯이, 타입은 $`Q(E)` _안에서_ 양화한다. 그러면 귀납가정을 한 걸음 나아가는 부분항의 타입에서 쓸 수 있는데, 그 타입은 $`T`와 다를 수 있다. E-IsZero 경우에는 $`T=\mathsf{Bool}`이지만 부분항의 타입은 Nat이다.

*증명.* $`E`에 대한 귀납으로 증명한다.

1. *E-If.* 여기서 $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, $`t'=\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`이고, 전제는 $`E_1:t_1\to t_1'`이며 $`Q(E_1):\forall S,\ (\vdash t_1:S)\Rightarrow(\vdash t_1':S)`이다. $`\vdash t:T`라 하자. 보조정리 17.5(b)에서 $`\vdash t_1:\mathsf{Bool}`, $`\vdash t_2:T`, $`\vdash t_3:T`를 얻는다. $`S=\mathsf{Bool}`에서의 $`Q(E_1)`이 $`\vdash t_1':\mathsf{Bool}`을 준다. T-If에서 $`\vdash t':T`를 얻는다.
2. *E-Succ, E-Pred, E-IsZero.* 여기서 $`t`는 $`\mathsf{succ}\ t_1`, $`\mathsf{pred}\ t_1`, $`\mathsf{iszero}\ t_1` 중 하나이고, 전제는 $`E_1:t_1\to t_1'`이며 $`Q(E_1)`은 위와 같다. $`\vdash t:T`라 하자. 보조정리 17.5(d) 또는 (e)에서 $`\vdash t_1:\mathsf{Nat}`과 $`T`의 값을 얻는다. $`S=\mathsf{Nat}`에서의 $`Q(E_1)`이 $`\vdash t_1':\mathsf{Nat}`을 주고, T-Succ, T-Pred, T-IsZero 중 하나에서 $`\vdash t':T`를 얻는다.
3. *E-IfTrue, E-IfFalse.* 여기서 $`t=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`이고 $`t'=t_2`이거나, 가드가 $`\mathsf{false}`이고 $`t'=t_3`이다. $`\vdash t:T`라 하자. 보조정리 17.5(b)에서 $`\vdash t_2:T`와 $`\vdash t_3:T`를 얻는다.
4. *E-PredZero, E-PredSucc.* $`\vdash t:T`라 하자. 보조정리 17.5(d)에서 $`T=\mathsf{Nat}`을 얻는다. $`\mathsf{pred}\ 0\to 0`의 경우 T-Zero가 $`\vdash 0:\mathsf{Nat}`을 준다. $`\mathsf{pred}\ (\mathsf{succ}\ nv_1)\to nv_1`의 경우 보조정리 17.5(d)에서 $`\vdash\mathsf{succ}\ nv_1:\mathsf{Nat}`을 얻고, 이를 한 번 더 적용해 $`\vdash nv_1:\mathsf{Nat}`을 얻는다.
5. *E-IszeroZero, E-IszeroSucc.* $`\vdash t:T`라 하자. 보조정리 17.5(e)에서 $`T=\mathsf{Bool}`을 얻는다. 결과 $`\mathsf{true}` 또는 $`\mathsf{false}`는 T-True 또는 T-False에 의해 타입이 Bool이다.

이로써 모든 $`E`에 대해 $`Q(E)`가 증명되었다. 주어진 $`T`에서 이를 적용한다. $`\square`

:::disclosure
Lean 4 형식화 · `preservation`

```signature
theorem PLBook.Lambda.Arith.preservation
    {t t' : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (ht : PLBook.Lambda.Arith.HasType t T)
    (hstep : PLBook.Lambda.Arith.Step t t') :
    PLBook.Lambda.Arith.HasType t' T
```

Lean 증명은 `generalizing T`를 붙여 `hstep : Step t t'`에 대해 귀납하며, 본문의 전략을 한 줄씩 그대로 따른다. [ArithSafety.lean에서 전체 증명 보기](lean/ArithSafety.html#preservation)
:::

# 안전성, 그리고 안전성이 말하지 않는 것
%%%
tag := "ch17-s4"
%%%

실행 예 항을 끝까지 따라가 보자.

$$`t_{\mathrm{run}}\to\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0\to\mathsf{succ}\ 0.`

이 경로의 모든 항은 타입이 Nat이다. 앞의 두 항은 한 걸음 나아가고, 마지막 항은 값이다. 어느 지점에서도 평가가 막히지 않는다. *타입 안전성*은 바로 이 마지막 관찰 — _경로 위의 어떤 항도 막혀 있지 않다_ — 을 일반화한 것이며, 그 이상은 아니다.

*정리 17.9 (타입 안전성).* 모든 항 $`t,t'`와 모든 타입 $`T`에 대해, $`\vdash t:T`이고 $`t\to^*t'`이면 $`t'`는 값이거나 $`t'\to t''`인 $`t''`가 존재한다. 동치로 말하면, 타입이 있는 항에서 도달 가능한 어떤 항도 막혀 있지 않다.

*증명 전략.* 보존이 경로를 따라 타입을 실어 나르고, 진행은 끝에서 한 번만 적용한다. 타입을 고정하고 경로 $`\pi:t\to^*t'`([A.6](imp-card/index.html#imp-a6))에 대해 귀납한다.

$$`R(\pi)\coloneqq(\vdash t:T)\Rightarrow(\vdash t':T).`

*증명.*

1. *0걸음.* 이때 $`t'=t`이고 $`R(\pi)`는 자명하다.
2. *첫 걸음 $`t\to r`, 나머지 $`\pi':r\to^*t'`.* $`\vdash t:T`라 하자. 정리 17.8에서 $`\vdash r:T`를 얻는다. 그러면 귀납가정 $`R(\pi')`에서 $`\vdash t':T`를 얻는다.
3. 따라서 $`\vdash t':T`이다. 이 타입 판단에 정리 17.7을 적용하면 $`t'`는 값이거나 한 걸음 나아간다. $`\square`

:::disclosure
Lean 4 형식화 · `safety`

```signature
theorem PLBook.Lambda.Arith.safety
    {t t' : PLBook.Lambda.Arith.Tm} {T : PLBook.Lambda.Arith.Ty}
    (ht : PLBook.Lambda.Arith.HasType t T)
    (hsteps : PLBook.Lambda.Arith.Steps t t') :
    PLBook.Lambda.Arith.HasType t' T ∧
      (PLBook.Lambda.Arith.Value t' ∨ ∃ t'', PLBook.Lambda.Arith.Step t' t'')
```

`preservation_steps`가 반사적·추이적 닫힘 `Steps`를 따라 `HasType`을 실어 나르고, 끝 항 `t'`에서 `progress`로 마무리한다. [ArithSafety.lean에서 전체 증명 보기](lean/ArithSafety.html#safety)
:::

실행 예 경로에서는 정리 17.8을 두 번 써서 타입 Nat을 앞으로 실어 나르고, 끝에서 정리 17.7을 한 번 적용한다. 진행만으로는 부족하다. 진행은 타입이 있는 항에 관한 것이고, 다음 항이 다시 타입을 갖게 하는 것은 보존뿐이다.

*정리가 말하지 않는 것.* 정리 17.9는 $`t`의 평가가 값에 도달한다고 말하지 _않는다_. 이 정리는 평가가 _이미_ 도달한 모든 항 $`t'`에 관한 것이고, 그 $`t'`가 막혀 있지 않다고 말한다. 우리 경로가 두 걸음 뒤 $`\mathsf{succ}\ 0`에서 끝났다는 것은 이 특정 항에 관한 사실이며, 실행해 보고 확인한 것이다. 정리의 귀결이 아니다. 이 작은 언어에서는 타입이 있는 모든 항이 실제로 종료하지만, 그것은 별개의 증명을 요하는 별개의 주장이다(함수에 대해서는 [30장](chapter-30/index.html)에서 강정규화로 다시 나온다). 게다가 [21장](chapter-21/index.html)에서 $`\mathsf{fix}`를 추가하면 그 주장은 아예 거짓이 된다.

:::table +header
*
  * 측면
  * $`t_{\mathrm{run}}`의 구체적 평가
  * 타입 안전성 (정리 17.9)
*
  * 대상
  * 특정한 항 하나
  * 타입이 있는 모든 항
*
  * 확립 방법
  * 실행으로: 명시적 유도 세 개
  * 증명으로: 정리 17.7과 17.8
*
  * 값에 도달하는가?
  * 그렇다, 두 걸음 뒤 $`\mathsf{succ}\ 0`
  * 주장하지 않음
*
  * 결코 막히지 않는가?
  * 이 경로 하나에서 관찰함
  * 모든 경로에서 보장함
:::

*안전성 표.* 17–26장은 안전성 증명을 하나의 표 [C.8](lambda-card/index.html#lambda-c8)에 기록한다. 표에는 구문 묶음마다 한 행이 있다. 각 행은 그 행을 추가한 장을 밝히고 항목 세 개를 갖는다. 정준형 항목에는 그 행의 타입마다 진술이 하나씩 있다. 진행 항목에는 정리 17.7에서처럼 타입 규칙마다 경우가 하나씩 있고, 걸음을 제공하는 평가 규칙을 적는다. 보존 항목에는 정리 17.8에서처럼 평가 규칙마다 경우가 하나씩 있고, 역전과 귀납가정 외에 쓴 보조정리를 모두 적는다. 이 장은 첫 행을 쓴다.

*1행 · 불리언과 자연수 · 17장.*

* *정준형.* $`v`가 값이고 $`\vdash v:\mathsf{Bool}`이면 $`v=\mathsf{true}`이거나 $`v=\mathsf{false}`이다. $`v`가 값이고 $`\vdash v:\mathsf{Nat}`이면 $`v`는 수 값이다.
* *진행.* T-True, T-False, T-Zero: 값. T-Succ: 값 또는 E-Succ. T-If: E-If, E-IfTrue 또는 E-IfFalse. T-Pred: E-Pred, E-PredZero 또는 E-PredSucc. T-IsZero: E-IsZero, E-IszeroZero 또는 E-IszeroSucc.
* *보존.* E-IfTrue, E-IfFalse, E-PredZero, E-PredSucc, E-IszeroZero, E-IszeroSucc: 보조정리 없음. E-If, E-Succ, E-Pred, E-IsZero: 전제.

“보조정리 없음”은 그 경우가 역전(보조정리 17.5)과 타입 규칙 하나만 쓴다는 뜻이다. “전제”는 그 경우가 평가 전제에 귀납가정을 적용한 뒤 _원래 타입 유도의 마지막 타입 규칙_으로 타입을 다시 세운다는 뜻이다. E-If 경우에 그 규칙은 T-If이다. $`t_{\mathrm{run}}`의 첫 걸음에서와 똑같이, 새 가드 타입 $`\vdash t_1':\mathsf{Bool}`과 옛 두 가지의 타입이 그 전제가 된다. [25장](chapter-25/index.html)부터는 모든 보존 항목이 저장소 타입도 함께 적으며, C.8은 1행도 그 형태로 싣는다.

# 범위, 반례, 그리고 18장으로의 다리
%%%
tag := "ch17-s5"
%%%

각 가정은 모두 필요하며, 각 정리는 다른 정리와 독립적이다.

* *타입 판단은 일부 좋은 항도 거부한다.* $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{false}\to 0`은 값에 도달하지만 타입이 없다. T-If가 두 가지에 같은 타입을 요구하기 때문이다. 안전성은 한 방향의 보장이다. 타입이 있으면 막히지 않지만, 그 역은 성립하지 않는다.
* *타입 규칙을 약화하면 진행이 깨진다.* T-If에서 전제 $`\vdash t_1:\mathsf{Bool}`을 빼면 막힌 항 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`에 타입이 생긴다(연습문제 17.4).
* *평가 규칙을 추가하면 보존과 결정성은 깨질 수 있지만 진행은 깨지지 않는다*(심화 문제).
* *안전성은 종료가 아니다*(§17.5).

이 장의 언어에는 변수가 없으므로 타입 문맥은 언제나 비어 있고, 어떤 걸음도 변수에 항을 치환하지 않는다. C.8은 보존을 모든 문맥 $`\Gamma`([C.3](lambda-card/index.html#lambda-c3))에 대해 진술한다. C.2의 규칙은 $`\Gamma`를 전혀 들여다보지 않으므로, 정리 17.8의 증명은 그대로 모든 $`\Gamma`에 대해 통한다. 이 사정은 곧 바뀐다. [19장](chapter-19/index.html)은 함수를 추가하고, 걸음 $`(\lambda x{:}T_1.\,t_{12})\ v_2\to[x\mapsto v_2]t_{12}`는 변수를 값으로 바꾼다. 이 걸음의 보존에는 새 사실, 즉 치환이 타입을 보존한다는 사실이 필요하다. [18장](chapter-18/index.html)은 이를 약화와 함께 증명해, [19장](chapter-19/index.html)이 안전성 표에 2행을 추가할 수 있게 한다. 새 행은 새로운 값의 꼴인 람다 추상도 추가하므로, 보조정리 17.6(a)에 경우가 하나 늘어난다. 어떤 람다 추상도 타입 Bool을 갖지 않는다.

# 연습문제
%%%
tag := "ch17-exercises"
number := false
%%%

*17.1.* $`\mathsf{if}\ \mathsf{iszero}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`을 값까지 축약하라. 각 걸음마다 그 유도의 규칙들을 나열하고, 도달한 항의 타입을 적어라.

*17.2 (중간 항의 타입).* $`u`를 예 17.1의 항이라 하자. (a) $`u`의 타입 유도를 제시하라. (b) $`u`에서 값까지의 평가 경로를 적어라. 각 화살표 아래에, 다음 항이 같은 타입을 가짐을 보장하는 정리와 현재 항이 막혀 있지 않음을 보장하는 정리를 적어라. (c) (b)의 답 가운데 정리 17.9의 귀결이 아닌 사실은 무엇이며, 그것을 어떻게 확립했는가?

*17.3.* 타입은 없지만 수 값으로 한 걸음 나아가는 조건식을 제시하라. 실패하는 타입 전제를 지목하라. 이 예는 정리 17.7이나 정리 17.8에 모순되는가?

*17.4.* T-If에서 전제 $`\vdash t_1:\mathsf{Bool}`을 빼고 나머지 규칙은 모두 유지하라. (a) $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`의 타입을 제시하라. (b) 정리 17.7이 여전히 성립하는가? 성립하지 않는다면, T-If 경우에서 정당화가 더는 없는 번호 매긴 단계를 인용하고 그 단계가 쓴 사실을 지목하라. (c) (b)와 독립적으로, 정리 17.8은 여전히 성립하는가? 모든 평가 규칙을 점검하라.

*17.5.* 정리 17.8의 E-If 경우를 정리 17.7의 T-If 경우와 같은 형식으로, “목표:” 줄을 넣은 번호 매긴 단계로 써라. $`Q(E_1)`을 수식으로 적고, 그것을 어느 타입에서 적용하는지 밝혀라.

*심화 문제.* 원래 규칙들은 모두 그대로 유효함을 기억하라. 규칙 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to\mathsf{true}`를 추가하라. 세 성질을 따로따로 점검하라. 보존이 실패하는 타입이 있는 항을 제시하라. 진행은 여전히 성립하는가? 한 걸음 평가는 [15장](chapter-15/index.html#ch15-s3)의 의미에서(즉 $`t\to t'`인 $`t'`가 많아야 하나라는 의미에서) 여전히 결정적인가?

::::proofExercise
T-If로 타입이 주어진 조건식에 대해 진행을 증명하라. 가드가 한 걸음 나아갈 수 있으면 다음 걸음을 구성하라. 가드가 값이면 어떤 꼴일 수 있는가?

:::disclosure
증명 개요

정준형: 값의 꼴을 나열하고 보조정리 17.5로 맞지 않는 꼴을 배제한다. 진행: $`\vdash t:T`의 $`D`에 대한 귀납, 귀납 성질은 $`P(D)\coloneqq t\ \text{is a value}\ \lor\ \exists t',\ t\to t'`. $`P(D_1)`로 경우를 나누고 값인 경우에서만 보조정리 17.6(a)를 쓴다. 보존: $`t\to t'`의 $`E`에 대한 귀납, 귀납 성질은 $`Q(E)\coloneqq\forall T,\ (\vdash t:T)\Rightarrow(\vdash t':T)`.
:::
::::

# 세미나 읽기
%%%
tag := "ch17-seminar"
number := false
%%%

*정의 · 10분.* $`\mathsf{true}`, $`\mathsf{iszero}\ (\mathsf{pred}\ 0)`, $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`를 각각 값, 한 걸음 나아가는 항, 막힌 항으로 분류하라. $`\mathsf{succ}\ 0`에 도달하는 조건식인 실행 예 항 $`t_{\mathrm{run}}`의 타입 유도를 그려라. 막힌 항에 대해 결정성([15장](chapter-15/index.html#ch15-s3))이 왜 공허하게 성립하는지 설명하라.

*공동 증명 · 30분.* 보조정리 17.6(a)를 증명하라. 이어서 진행의 T-If 경우를 칠판에서 다섯 단계로 발표하되, 2단계의 경우 나누기와 4단계에서 보조정리 17.6을 쓰는 곳을 표시하라. 시간이 남으면 보존의 E-If 경우를 다뤄라.

*증명 검토 · 20분.* 연습문제 17.4를 풀고 깨진 단계를 찾아라. 연습문제 17.3과 대비하라. 안전성 표의 1행을 써라. “안전성은 $`t_{\mathrm{run}}`이 값에 도달한다고 말해 주는가?”라고 물어라. (답: 아니다.)

*진행자 힌트.* 가드에 대한 귀납가정은 선언이며, 정준형은 그 값인 경우에서만 쓸 수 있다. 두 정리의 나머지 경우는 독학 읽기로 지정한다.

# 해답과 더 읽을거리
%%%
tag := "ch17-solutions"
number := false
%%%

*17.1.* 세 걸음이다. (1) E-PredSucc에 의한 $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0`을 E-IsZero, 이어서 E-If로 올려 $`\mathsf{if}\ \mathsf{iszero}\ 0\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`에 도달한다. (2) E-IszeroZero에 의한 $`\mathsf{iszero}\ 0\to\mathsf{true}`를 E-If로 올려 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`에 도달한다. (3) E-IfTrue가 $`0`을 준다. 모든 항의 타입은 Nat이고, 모든 가드의 타입은 Bool이다.

*17.2.* (a) T-If를 전제로 둔 T-Succ, 이를 다시 전제로 둔 T-Pred이며, T-If의 전제는 T-True, T-Zero, 그리고 T-Zero를 전제로 둔 T-Succ이다. 보조정리 17.5(d)가 요구하는 대로 뿌리는 $`\vdash u:\mathsf{Nat}`이다. (b) $`u\to\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0`. 각 화살표에서 정리 17.7은 현재 항이 막혀 있지 않다고 말하고, 정리 17.8은 다음 항도 타입이 Nat이라고 말한다. (c) 경로가 두 걸음 뒤 값 $`0`에서 끝난다는 사실이다. 이는 예 17.1의 유도를 계산해서 확립했다. 정리 17.9의 결론은 “값이거나 한 걸음 나아간다”뿐이다.

*17.3.* $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{false}\to 0`. T-If는 두 가지에 같은 타입을 요구하지만, 보조정리 17.5에 의해 $`0`은 Nat만, $`\mathsf{false}`는 Bool만 갖는다. 두 정리 모두 $`\vdash t:T`를 가정하므로 어느 쪽에도 모순되지 않는다.

*17.4.* (a) T-True, T-False와 줄어든 T-If가 타입 Bool을 준다. (b) 성립하지 않는다. 이 타입이 있는 항은 막혀 있다. 2단계는 정당화를 잃는다. $`P(D_1)`은 제거된 전제 $`D_1`에 딸린 것이었기 때문이다. 4단계도 실패한다. 보조정리 17.6(a)는 $`\vdash t_1:\mathsf{Bool}`을 요구하기 때문이다. (c) 성립한다. E-If 경우에 T-If는 $`\vdash t_2:T`와 $`\vdash t_3:T`만으로 다시 세워지며, 다른 어떤 경우도 제거된 전제를 쓰지 않았다.

*17.5.* (1) $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, $`t'=\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, 전제 $`E_1:t_1\to t_1'`, $`Q(E_1):\forall S,\ (\vdash t_1:S)\Rightarrow(\vdash t_1':S)`. (2) $`T`를 고정하고 $`\vdash t:T`를 가정한다. 목표: $`\vdash t':T`. (3) 보조정리 17.5(b)가 세 전제의 타입을 준다. (4) $`S=\mathsf{Bool}`에서의 $`Q(E_1)`이 $`\vdash t_1':\mathsf{Bool}`을 준다. (5) T-If가 $`\vdash t':T`를 준다.

*심화 문제.* $`t=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`은 타입이 Nat이지만, 새 규칙은 타입이 Bool뿐인 $`t\to\mathsf{true}`를 준다. 따라서 보존이 실패한다. E-IfTrue는 여전히 $`t\to 0\neq\mathsf{true}`를 주므로 결정성도 실패한다. 진행은 여전히 성립한다. 그 증명은 원래 규칙만 쓰고, 그 규칙들은 모두 남아 있기 때문이다. 진행은 어떤 걸음이 있기만을 요구할 뿐, 그 걸음이 유일하거나 타입을 지키기를 요구하지 않는다.

*더 읽을거리 · 두 가지 귀납.* TAPL §8.3은 보존을 타입 유도에 대한 귀납으로 증명한다. 여기서 쓴 평가에 대한 귀납도 통하며, 안전성 표의 평가 규칙별 보존 항목과 잘 맞는다.

*더 읽을거리 · 타입의 유일성.* C.2의 모든 항은 타입을 많아야 하나 갖는다(보조정리 17.5를 쓰는 구조적 귀납법; TAPL §8.2). 정리 17.7–17.8은 이 사실을 쓰지 않는다. [C.5](lambda-card/index.html#lambda-c5)의 주석 없는 항에서는 이 사실이 성립하지 않는다. 거기서 $`\lambda x.x`는 $`\mathsf{Nat}\to\mathsf{Nat}`과 $`X\to X`를 둘 다 갖는다.

# 출처와 형식화
%%%
tag := "ch17-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL). C.2의 항, 값, 평가 규칙은 §§3.2, 3.5의 것이고, 타입과 타입 규칙은 §§8.1–8.2의 것이다. TAPL은 이 타입 판단을 문맥 없이 쓴다. 빈 문맥을 쓰면 두 규칙 체계는 일치한다. [원전 절](lambda-card/index.html#lambda-sources) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

이 장의 번호 붙은 결과 다섯 가지는 모두 순수 Lean 4 모듈 [`PLBook.Lambda.Arith`](lean/ArithSafety.html)에서 공리 없이 기계 검증되었다.

* *보조정리 17.5 (역전).* 원전: TAPL §8.2. Lean으로 검사됨: [`inversion_ite`](lean/ArithSafety.html#inversion_ite), [`inversion_succ`](lean/ArithSafety.html#inversion_succ), [`inversion_pred`](lean/ArithSafety.html#inversion_pred), [`inversion_iszero`](lean/ArithSafety.html#inversion_iszero) ([§17.3](chapter-17/index.html#ch17-s2)).
* *보조정리 17.6 (정준형).* 원전: TAPL §8.3. Lean으로 검사됨: [`canonical_bool`](lean/ArithSafety.html#canonical_bool), [`canonical_nat`](lean/ArithSafety.html#canonical_nat) ([§17.3](chapter-17/index.html#ch17-s2)).
* *정리 17.7 (진행).* 원전: TAPL §8.3. Lean으로 검사됨: [`progress`](lean/ArithSafety.html#progress) ([§17.4](chapter-17/index.html#ch17-s3)).
* *정리 17.8 (보존).* 원전: TAPL §8.3. Lean으로 검사됨: [`preservation`](lean/ArithSafety.html#preservation) ([§17.4](chapter-17/index.html#ch17-s3)).
* *정리 17.9 (타입 안전성).* 원전: TAPL §8.3 (정리 8.3.3 뒤의 논의). Lean으로 검사됨: [`safety`](lean/ArithSafety.html#safety) ([§17.5](chapter-17/index.html#ch17-s4)).
