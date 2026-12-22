-- English SHA-256: 55ce0fda0ec7aeae0df25fe9e36489e8ba5c071da18f90b23bbf1b70c5735ee8
-- Terminology SHA-256: 2ce991eacde8cb2a94853874a0ed02b2778fd2151a47b540bd96eed6dcb43eff
import PLBook.Disclosure
import PLBook.Lambda.STLC

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "약화와 치환 보조정리" =>
%%%
tag := "ch18"
file := "chapter-18"
%%%

:::chapterGuide
*이 장에서.* 2부 · 타입 문맥의 구조 성질(순열과 약화)과 치환 보조정리. 타입 유도가 문맥의 순서 바꾸기, 확장, 포획 회피 치환 아래에서 모두 보존됨을 증명한다.

*17장의 한계.* [17장](chapter-17/index.html)의 불리언·자연수 언어에는 변수가 없으므로 문맥은 늘 비어 있고, 어떤 평가 규칙도 변수에 항을 치환하지 않는다.

*이어지는 내용.* [19장](chapter-19/index.html)은 치환 보조정리(정리 18.11)를 E-AppAbs에 적용해 단순 타입 람다 계산의 보존과 타입 안전성을 증명한다. 뒤이어 [28장](chapter-28/index.html)(선형·소유권 타입)에서는 여기서 비교한 구조 규칙을 다시 다루며 축약과 약화를 제한한다.
:::

C.2 산술에 변수와 타입 있는 함수(C.3)를 더하고 열린 항의 타입 유도를 다룬다. 먼저 가정의 순서를 바꾸고, 충돌할 매개변수 이름을 바꾼 뒤, 새 가정을 추가해 약화한다. 마지막으로 이 도구들을 써서 타입이 있는 항을 치환한다. 평가의 안전성은 19장에서 다룬다. 종이 증명은 변수 이름을 쓰고, Lean 4는 바인더를 위치로 가리키는 de Bruijn 인덱스로 일곱 결과 중 여섯을 검증한다. 이름을 쓰는 매개변수 개명은 종이로 증명한다.

*Lean 4* · [STLC.lean](lean/STLC.html) (7개 중 6개 결과: 문맥 범위, 닫힘, 교환, 약화, 치환 보조정리, 닫힌 치환을 de Bruijn 표현으로 검증; 이름 있는 매개변수 이름 바꾸기는 종이 증명)

자유 변수가 있는 항을 타입 검사하려면 각 자유 변수에 가정한 타입을 기록해 두어야 한다. 이 기록이 *타입 문맥*이다. $`n{:}\mathsf{Nat}` 하나만 담은 문맥 $`\Gamma`에서 시작하자. 바인딩 $`x{:}\mathsf{Nat}`를 더하면 항 $`\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0`의 타입은 $`\mathsf{Bool}\to\mathsf{Nat}`이다. $`\Gamma`만으로는 $`\mathsf{succ}\ n`의 타입이 $`\mathsf{Nat}`이다. 이제 $`x`를 $`\mathsf{succ}\ n`으로 바꾸자. $`\Gamma`에서 $`\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ \mathsf{succ}\ n\ \mathsf{else}\ 0`의 타입도 $`\mathsf{Bool}\to\mathsf{Nat}`인가?

컴파일러 엔지니어는 인라이너가 호출을 피호출 함수 본체로 바꿀 때마다 이 질문을 만난다. 인자 식은 호출 지점에서 타입 검사를 받았지만, 인라인 뒤에는 호출 지점에 없던 바인더(여기서는 $`z`) 아래에 놓인다. 이 장에서는 치환이 포획을 피하기만 하면 답이 언제나 “그렇다”임을 증명한다. 이 증명이 [19장](chapter-19/index.html)에 필요한 핵심 도구다.

# 동기와 손으로 따라가는 유도
%%%
tag := "ch18-s1"
%%%

타입 판단 $`\Gamma\vdash t:T`는 [언어 카드](lambda-card/index.html) [C.2](lambda-card/index.html#lambda-c2)절과 [C.3](lambda-card/index.html#lambda-c3)절의 타입 규칙으로 유한한 유도를 만들 수 있을 때 성립한다. 이 판단은 문맥·항·타입 사이의 관계이며, 항의 구문과는 따로 정의한다.

*정의 18.1 (타입 문맥, 정의역, 확장).* *타입 문맥* $`\Gamma`는 바인딩 $`x{:}T`의 유한한 열이다(C.3). 그 _정의역_ $`\mathrm{dom}(\Gamma)`는 이 문맥이 묶는 변수의 집합이다. *확장* $`\Gamma,x{:}T`는 $`x\notin\mathrm{dom}(\Gamma)`일 때만 만든다. 따라서 만들어진 문맥에서는 모든 변수가 많아야 한 번 묶이고, T-Var의 측면 조건 $`x{:}T\in\Gamma`는 $`x`와 $`\Gamma`로부터 $`T`를 유일하게 결정한다.

*예 18.2 (유도 $`E_2`와 $`E`).* $`\Gamma_2`를 $`n{:}\mathsf{Nat},x{:}\mathsf{Nat},z{:}\mathsf{Bool}`이라 하자. 유도 $`E_2`는 첫머리 항의 본체에 타입을 준다. 잎은 차례로 T-Var, T-Var, T-Zero의 사례다.

$$`E_2:\quad\frac{\dfrac{z{:}\mathsf{Bool}\in\Gamma_2}{\Gamma_2\vdash z:\mathsf{Bool}}\,\textsf{T-Var}\qquad\dfrac{x{:}\mathsf{Nat}\in\Gamma_2}{\Gamma_2\vdash x:\mathsf{Nat}}\,\textsf{T-Var}\qquad\dfrac{}{\Gamma_2\vdash 0:\mathsf{Nat}}\,\textsf{T-Zero}}{\Gamma_2\vdash\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0:\mathsf{Nat}}\;\textsf{T-If}`

유도 $`E`는 $`E_2` 아래에 T-Abs 노드 하나를 더한다.

$$`E:\quad\frac{\Gamma_2\vdash\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0:\mathsf{Nat}}{n{:}\mathsf{Nat},x{:}\mathsf{Nat}\vdash\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0:\mathsf{Bool}\to\mathsf{Nat}}\;\textsf{T-Abs}`

$`E`를 뿌리에서 위로 읽어 보자. T-Abs는 바인딩 $`z{:}\mathsf{Bool}`을 항에서 전제의 문맥으로 옮기므로, 세 잎은 모두 같은 문맥 $`\Gamma_2`를 쓴다. $`z`의 잎은 $`z{:}\mathsf{Bool}`을 찾고, $`x`의 잎은 $`x{:}\mathsf{Nat}`를 찾으며, $`n{:}\mathsf{Nat}`를 찾는 잎은 없다.

그러므로 타입 판단은 문맥의 모든 변수가 항에 나타난다고 말하지 _않는다_. 유도가 찾아보는 모든 변수의 타입을 문맥이 제공한다고 말할 뿐이다. 이 관찰이 장 전체를 이끈다.

* 새 변수의 바인딩을 *더해도* 모든 찾기가 그대로 유지된다. 이것이 약화다(§18.2).
* 바인딩의 *순서를 바꿔도* 모든 찾기가 그대로 유지된다. 이것이 순열이다(§18.2).
* $`x{:}\mathsf{Nat}`를 *지우면* $`x`의 잎이 무너진다. 치환(§18.3)은 그 잎을 인자에 대한 유도로 바꿔 끼워야 한다.

*정의 18.3 (타입 유도의 높이).* T-Var의 전제 $`x{:}T\in\Gamma`는 측면 조건이다(A.5). 유도하는 것이 아니라 확인하는 것이므로 T-Var 노드는 잎이다. 타입 유도 $`D`의 *높이* $`h(D)`는 마지막 규칙에 타입 전제가 없으면 $`0`이고, 그렇지 않으면 직속 부분 유도 $`D_i`들에 대해 $`1+\max_i h(D_i)`이다. (이는 [2장](chapter-02/index.html)의 높이를 타입 유도에 옮긴 것이다.) $`E_2`에서 세 잎의 높이는 0, 뿌리의 높이는 1이며, $`E`의 높이는 2다.

$`E`에서 본체의 자유 변수 $`z`, $`x`는 $`\mathrm{dom}(\Gamma_2)=\{n,x,z\}`에 속하고, 뿌리 항의 유일한 자유 변수 $`x`는 $`\{n,x\}`에 속한다. 우연이 아니다.

*보조정리 18.4 (자유 변수는 문맥 안에 있다).* 모든 문맥 $`\Gamma`, 항 $`t`, 타입 $`T`에 대해, $`\Gamma\vdash t:T`이면 $`\mathrm{FV}(t)\subseteq\mathrm{dom}(\Gamma)`이다.

*증명 전략.* 판단은 유도로 주어지므로 그 유도에 대해 귀납한다. 문맥을 바꾸는 규칙은 T-Abs 하나뿐이고, 거기서 묶인 변수는 문맥에 더해지는 만큼 정확히 $`\mathrm{FV}`에서 빠진다.

*증명.* $`\Gamma\vdash t:T`의 유도 $`D`에 대한 귀납으로 다음을 보인다.

$$`F(D)\coloneqq\mathrm{FV}(t)\subseteq\mathrm{dom}(\Gamma).`

1. *T-Var.* $`t=x`이고 $`x{:}T\in\Gamma`이므로 $`\mathrm{FV}(t)=\{x\}\subseteq\mathrm{dom}(\Gamma)`이다.
2. *상수* (T-True, T-False, T-Zero, T-Unit). $`\mathrm{FV}(t)=\varnothing`이다.
3. *T-If, T-Succ, T-Pred, T-IsZero, T-App.* 각 전제 $`D_i`의 문맥은 $`\Gamma`이고 대상은 직속 부분항 $`t_i`이다. 귀납가정 $`F(D_i):\mathrm{FV}(t_i)\subseteq\mathrm{dom}(\Gamma)`에서 $`\mathrm{FV}(t)=\bigcup_i\mathrm{FV}(t_i)\subseteq\mathrm{dom}(\Gamma)`를 얻는다.
4. *T-Abs.* $`t=\lambda y{:}T_1.t_2`이고 전제 $`D_2`는 $`\Gamma,y{:}T_1\vdash t_2:T_2`를 유도한다. 귀납가정은 $`F(D_2):\mathrm{FV}(t_2)\subseteq\mathrm{dom}(\Gamma)\cup\{y\}`이다. 따라서 $`\mathrm{FV}(t)=\mathrm{FV}(t_2)\setminus\{y\}\subseteq\mathrm{dom}(\Gamma)`이다. $`\square`

*따름정리 18.5 (빈 문맥에서 타입이 있는 항은 닫혀 있다).* 빈 문맥에서 $`\vdash t:T`이면 $`t`는 닫힌 항이다.

*증명.* $`\mathrm{dom}(\emptyset)=\varnothing`으로 두고 보조정리 18.4를 적용한다. $`\square`

:::disclosure
Lean 4 형식화 · `hasType_closedAt` / `closed_of_empty_ctx`

```signature
theorem PLBook.Lambda.STLC.hasType_closedAt
    {Γ : PLBook.Lambda.STLC.Ctx} {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType Γ t T) :
    t.closedAt Γ.length
```

```signature
theorem PLBook.Lambda.STLC.closed_of_empty_ctx
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T) :
    t.closedAt 0
```

`STLC.lean`은 de Bruijn 인덱스(`Ctx := List Ty`)를 사용하므로 “모든 자유 변수가 $`\mathrm{dom}(\Gamma)`에 속한다”는 성질은 `t.closedAt Γ.length`(모든 자유 인덱스가 `Γ.length`보다 작음)로 표현되며, 증명은 18–20장의 C.2–C.4 + `Empty` 언어 전체를 포괄한다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#hasType_closedAt)
:::

[19장](chapter-19/index.html)은 진행의 증명(C.8)에서 따름정리 18.5를 쓴다.

# 구조 규칙: 순열과 약화
%%%
tag := "ch18-s2"
%%%

## 직관
%%%
tag := "ch18-s2-intuition"
%%%

$`\Gamma_2`의 바인딩은 다른 순서로, 예컨대 $`n{:}\mathsf{Nat},z{:}\mathsf{Bool},x{:}\mathsf{Nat}`로 나열할 수도 있다. $`E_2`의 각 잎은 여전히 자기 바인딩을 찾으므로, 같은 세 잎과 T-If가 순서를 바꾼 문맥에서 같은 판단을 유도한다. 마찬가지로 $`n{:}\mathsf{Nat}\vdash\mathsf{succ}\ n:\mathsf{Nat}`에는 높이 1의 유도(T-Var, T-Succ)가 있다. 이 유도의 두 문맥에 모두 $`z{:}\mathsf{Bool}`을 더하면 $`n{:}\mathsf{Nat},z{:}\mathsf{Bool}\vdash\mathsf{succ}\ n:\mathsf{Nat}`의 유도를 얻고, 높이는 역시 1이다.

이 둘은 고전적인 *구조 규칙* 가운데 두 가지다. 구조 규칙이란 항을 보지 않고 문맥만 조작하는 규칙이다. 세 번째 규칙인 축약은 같은 타입의 두 가정을 하나로 합친다. 우리 체계에서는 축약이 드러나지 않는다. 만들어진 문맥은 한 변수를 두 번 묶지 않고, 한 바인딩은 몇 번이든 찾아볼 수 있기 때문이다. [28장](chapter-28/index.html)에서는 세 규칙을 모두 드러낸 다음 이를 _제한_한다.

:::table +header
*
  * 구조 규칙
  * 문맥 변화
  * STLC에서의 지위(이 장)
  * 프로그램에 대한 의미
  * 선형 / 아핀 타입에서의 지위(28장)
*
  * 교환(순열)
  * $`\Gamma,x{:}A,y{:}B,\Delta\ \leadsto\ \Gamma,y{:}B,x{:}A,\Delta`
  * 허용 가능: 보조정리 18.7, 높이 보존
  * 선언 순서는 무관하다
  * 유지된다(순서 논리·비가환 논리는 버린다)
*
  * 약화
  * $`\Gamma\ \leadsto\ \Gamma,y{:}U` ($`y`는 새 변수)
  * 허용 가능: 보조정리 18.9, 높이 보존
  * 자원을 쓰지 않고 남겨 둘 수 있다
  * 아핀 타입은 유지, 선형 타입은 *버린다*(“적어도 한 번 사용”)
*
  * 축약
  * 한 가정을 두 번 쓸 때 그 가정을 공유한다
  * 내장됨: T-Var는 $`x`를 몇 번이든 찾을 수 있다
  * 자원을 복제할 수 있다
  * 선형·아핀 타입 모두 *버린다*(“많아야 한 번 사용”); 이것이 Rust의 이동 의미론이다
:::

이 비교가 [28장](chapter-28/index.html)이 존재하는 이유다. 소유권에 의한 메모리 안전성은 바로 축약을 거부하고(소유 포인터를 몰래 복사하지 않음), 선형 타입의 경우 약화까지 거부해서(몰래 누수하지 않음) 얻는다.

## 정식 진술과 증명
%%%
tag := "ch18-s2-formal"
%%%

*정의 18.6 (문맥의 순열).* 문맥 $`\Delta`가 $`\Gamma`와 같은 바인딩들로 이루어지되 순서만 다를 수 있을 때, $`\Delta`를 $`\Gamma`의 *순열*이라 한다. 이때 $`\mathrm{dom}(\Delta)=\mathrm{dom}(\Gamma)`이고, $`x{:}T\in\Gamma\iff x{:}T\in\Delta`이다.

*보조정리 18.7 (순열).* 모든 $`\Gamma,\Delta,t,T`에 대해, $`D`가 $`\Gamma\vdash t:T`를 유도하고 $`\Delta`가 $`\Gamma`의 순열이면, 높이가 $`h(D)`인 유도로 $`\Delta\vdash t:T`가 성립한다.

*증명 전략.* $`D`에 대해 귀납한다. T-Abs의 전제는 결론보다 _더 긴_ 문맥을 가지므로 순열을 미리 고정할 수 없다. 순열은 귀납 성질 안에서 전칭 양화해야 한다.

*증명.* $`D`에 대한 귀납으로 다음을 보인다.

$$`Q(D)\coloneqq\forall\Delta,\ \Delta\text{ is a permutation of }\Gamma\ \Rightarrow\ \Delta\vdash t:T\text{ by a derivation of height }h(D).`

1. *T-Var.* $`x{:}T\in\Gamma`에서 $`x{:}T\in\Delta`를 얻는다(정의 18.6). T-Var로 높이 0의 유도를 얻는다.
2. *상수.* C.2의 공리와 T-Unit은 문맥을 보지 않는다.
3. *T-If, T-Succ, T-Pred, T-IsZero, T-App.* 각 전제 $`D_i`에 대해, 같은 $`\Delta`에서의 $`Q(D_i)`로 높이 $`h(D_i)`인 $`\Delta\vdash t_i:T_i`를 얻는다. 같은 규칙으로 마무리한다.
4. *T-Abs.* 전제 $`D_2`는 $`\Gamma,y{:}T_1\vdash t_2:T_2`를 유도한다. $`y\notin\mathrm{dom}(\Gamma)=\mathrm{dom}(\Delta)`이므로 문맥 $`\Delta,y{:}T_1`을 만들 수 있고, 이는 $`\Gamma,y{:}T_1`의 순열이다. 따라서 $`\Delta,y{:}T_1`에서의 $`Q(D_2)`로 높이 $`h(D_2)`인 $`\Delta,y{:}T_1\vdash t_2:T_2`를 얻고, T-Abs로 $`\Delta\vdash t:T`를 얻는다.
5. *높이.* 새 유도는 모두 같은 높이의 전제들 위에 $`D`와 같은 규칙으로 끝나므로 높이가 $`h(D)`이다. $`\square`

:::disclosure
Lean 4 형식화 · `rename_typing` / `exchange`

```signature
theorem PLBook.Lambda.STLC.rename_typing
    {Γ Δ : PLBook.Lambda.STLC.Ctx} {ρ : Nat → Nat}
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (hρ : ∀ x U, Γ[x]? = some U → Δ[ρ x]? = some U)
    (ht : PLBook.Lambda.STLC.HasType Γ t T) :
    PLBook.Lambda.STLC.HasType Δ (t.rename ρ) T
```

```signature
theorem PLBook.Lambda.STLC.exchange
    {Γ : PLBook.Lambda.STLC.Ctx} {A B T : PLBook.Lambda.STLC.Ty}
    {t : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType (A :: B :: Γ) t T) :
    PLBook.Lambda.STLC.HasType (B :: A :: Γ) (t.rename PLBook.Lambda.STLC.swap0) T
```

`STLC.lean`은 de Bruijn 인덱스(`Ctx := List Ty`)를 사용하므로, 바인딩 맞바꾸기(`exchange`), 순서 재배열, 약화를 포함한 모든 타입 보존 인덱스 사상 `ρ`가 새 변수 조건이나 높이 관리 없이 `rename_typing` 한 번으로 따라 나온다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#rename_typing)
:::

약화는 유도의 모든 문맥에 바인딩 $`y{:}U`를 더한다. 그런데 매개변수가 $`y`인 T-Abs 노드에서는 이것이 실패한다. $`\vdash\lambda y{:}\mathsf{Nat}.\,y:\mathsf{Nat}\to\mathsf{Nat}`에 $`y{:}\mathsf{Bool}`을 더해 보자. 전제에는 $`y{:}\mathsf{Bool},y{:}\mathsf{Nat}`가 필요한데, 이 문맥은 만들 수 없다. 그러나 같은 항($`\alpha`-동치 기준, C.1)은 $`\lambda w{:}\mathsf{Nat}.\,w`이기도 하며, 그 유도의 전제는 $`y{:}\mathsf{Bool},w{:}\mathsf{Nat}\vdash w:\mathsf{Nat}`이다. 다음 보조정리는 이 이름 바꾸기를 임의의 유도 안에서 수행한다.

*보조정리 18.8 (매개변수 이름 바꾸기).* $`D`가 $`\Gamma\vdash t:T`를 유도하고 T-Abs로 끝난다고 하자. $`V`가 변수의 유한 집합이면, $`\Gamma\vdash t:T`에는 높이가 $`h(D)`이고 T-Abs로 끝나며 매개변수가 $`V`에 속하지 않는 유도가 존재한다.

*증명 전략.* 전제 유도 전체에서 매개변수를 완전히 새 변수로 바꾼다. 새 변수이므로 모든 측면 조건이 유지되고, $`\alpha`-동치(C.1)에 의해 결과는 $`t`와 같은 항이다.

*증명.*

1. $`t=\lambda w{:}T_1.t_2`라 하고, $`D_2`가 $`\Gamma,w{:}T_1\vdash t_2:T_2`를 유도한다고 하자.
2. $`D` 어디에도 나타나지 않는 $`z\notin V`를 고른다. $`D_2`의 모든 판단에서 $`w`의 모든 출현을 $`z`로 바꾼다.
3. $`z`가 새 변수이므로 서로 다른 변수는 계속 서로 다르다. $`D_2`에 대한 귀납으로, 모든 측면 조건 $`x{:}T\in\Delta`와 모든 문맥 확장이 여전히 유효하고 각 노드가 같은 규칙의 사례임을 보인다. $`w\notin\mathrm{dom}(\Gamma)`이므로 $`\Gamma`는 바뀌지 않는다.
4. 결과는 높이 $`h(D_2)`인 $`\Gamma,z{:}T_1\vdash t_2':T_2`의 유도다. $`t_2` 안의 어떤 람다 추상도 매개변수가 $`w`가 아닌데, $`D_2`가 그 각각에 이미 $`w`를 묶은 문맥에서 타입을 주기 때문이다. 따라서 $`t_2'=[w\mapsto z]t_2`이다.
5. $`\lambda z{:}T_1.t_2'`는 $`t`와 $`\alpha`-동치이므로 $`t`와 같다(C.1). T-Abs로 매개변수가 $`z\notin V`이고 높이가 $`h(D)`인 유도를 얻는다. $`\square`

*보조정리 18.9 (약화).* 모든 $`\Gamma,t,T,y,U`에 대해, $`\Gamma\vdash t:T`이고 $`y\notin\mathrm{dom}(\Gamma)`이면, 같은 높이의 유도로 $`\Gamma,y{:}U\vdash t:T`가 성립한다.

*증명 전략.* $`D`에 대한 단순 귀납은 T-Abs에서 실패한다. 보조정리 18.8로 이름을 바꾸면 전제의 유도가 달라진다. 이 유도는 $`D`의 부분 유도에 _해당하지 않는다_. 보조정리 18.8과 18.7은 모두 높이를 보존하므로, 대신 높이에 대해 귀납한다.

*증명.* 높이에 대한 강한 귀납법을 쓴다. $`\Gamma\vdash t:T`의 유도 $`D`에 대해

$$`W(D)\coloneqq\forall y,U,\ y\notin\mathrm{dom}(\Gamma)\ \Rightarrow\ \Gamma,y{:}U\vdash t:T\text{ by a derivation of height }h(D).`

라 하자. $`h(D)=h`로 두고, $`h(D')<h`인 모든 $`D'`에 대해 $`W(D')`를 가정한다.

1. *T-Var.* $`x{:}T\in\Gamma`에서 $`x{:}T\in(\Gamma,y{:}U)`를 얻는다.
2. *상수.* 같은 공리를 쓴다.
3. *바인더가 없는 규칙.* 각 전제(높이 $`<h`)에 $`W`를 적용하고 같은 규칙을 다시 쓴다.
4. *T-Abs.* $`V=\{y\}`로 보조정리 18.8을 적용하면, $`\Gamma\vdash t:T`에는 높이 $`h`이고 T-Abs로 끝나며 매개변수가 $`z\neq y`인 유도가 있다. 이때 $`t=\lambda z{:}T_1.t_2`이고, 그 전제 $`D_2'`는 높이 $`h-1`로 $`\Gamma,z{:}T_1\vdash t_2:T_2`를 유도한다.
5. $`y\notin\mathrm{dom}(\Gamma,z{:}T_1)`이므로 $`W(D_2')`에서 높이 $`h-1`인 $`\Gamma,z{:}T_1,y{:}U\vdash t_2:T_2`를 얻는다.
6. $`\Gamma,y{:}U,z{:}T_1`은 만들 수 있는 문맥이다($`z\notin\mathrm{dom}(\Gamma)`, $`z\neq y`). 보조정리 18.7로 높이 $`h-1`을 유지한 채 이 문맥으로 순서를 바꾸고, T-Abs로 높이 $`h`인 $`\Gamma,y{:}U\vdash t:T`를 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · `weakening`

```signature
theorem PLBook.Lambda.STLC.weakening
    {Γ : PLBook.Lambda.STLC.Ctx} {U T : PLBook.Lambda.STLC.Ty}
    {t : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType Γ t T) :
    PLBook.Lambda.STLC.HasType (U :: Γ) t.shift T
```

`STLC.lean`의 de Bruijn 표현에서는 새 바인딩을 앞에 붙일 때 자유 인덱스를 `+1` 밀어 올리므로(`t.shift`), 약화는 `rename_typing`의 한 줄 따름정리가 되고 보조정리 18.8의 이름 바꾸기는 필요하지 않다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#weakening)
:::

$`D_2'`는 _이름을 바꾼_ 유도의 전제이지 $`D`의 부분 유도가 아님에 유의하라. 유도에 대한 귀납법([1장](chapter-01/index.html)과 같은)은 직속 부분 유도에 대해서만 귀납가정을 준다. 높이에 대한 귀납법은 높이가 $`h-1`이므로 $`D_2'`까지 다룬다.

# 치환은 타입을 보존한다
%%%
tag := "ch18-s3"
%%%

## 손으로 따라가는 예
%%%
tag := "ch18-s3-example"
%%%

첫머리의 예로 돌아가자. $`\Gamma=n{:}\mathsf{Nat}`, $`S=\mathsf{Nat}`, $`s=\mathsf{succ}\ n`, $`t=\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ x\ \mathsf{else}\ 0`이다. 포획 회피 치환의 등식([14장](chapter-14/index.html), C.1, C.3)에 따라 $`[x\mapsto s]t=\lambda z{:}\mathsf{Bool}.\,\mathsf{if}\ z\ \mathsf{then}\ \mathsf{succ}\ n\ \mathsf{else}\ 0`이다.

*예 18.10 (치환한 유도).* $`\Gamma_3=n{:}\mathsf{Nat},z{:}\mathsf{Bool}`로 두면, 치환한 본체에는 다음 유도가 있다.

$$`\frac{\dfrac{z{:}\mathsf{Bool}\in\Gamma_3}{\Gamma_3\vdash z:\mathsf{Bool}}\,\textsf{T-Var}\qquad\dfrac{\dfrac{n{:}\mathsf{Nat}\in\Gamma_3}{\Gamma_3\vdash n:\mathsf{Nat}}\,\textsf{T-Var}}{\Gamma_3\vdash\mathsf{succ}\ n:\mathsf{Nat}}\,\textsf{T-Succ}\qquad\dfrac{}{\Gamma_3\vdash 0:\mathsf{Nat}}\,\textsf{T-Zero}}{\Gamma_3\vdash\mathsf{if}\ z\ \mathsf{then}\ \mathsf{succ}\ n\ \mathsf{else}\ 0:\mathsf{Nat}}\;\textsf{T-If}`

이어서 T-Abs로 $`\Gamma\vdash[x\mapsto s]t:\mathsf{Bool}\to\mathsf{Nat}`를 얻는다. $`E_2`와 비교해 보자. 문맥에서 $`x{:}\mathsf{Nat}`가 빠졌고, $`x`의 잎은 $`z{:}\mathsf{Bool}`로 약화한 $`\mathsf{succ}\ n`의 유도가 되었으며(보조정리 18.9), 본체 유도의 높이는 1에서 2로 늘었다. 인자 $`s`는 열린 항이다. $`\Gamma`의 $`n`을 쓰기 때문이다.

## 진술과 전략
%%%
tag := "ch18-s3-statement"
%%%

*정리 18.11 (치환 보조정리).* 모든 문맥 $`\Gamma`, 변수 $`x`, 항 $`s,t`, 타입 $`S,T`에 대해, $`\Gamma,x{:}S\vdash t:T`이고 $`\Gamma\vdash s:S`이면 $`\Gamma\vdash[x\mapsto s]t:T`이다.

첫째 가정에는 $`\Gamma,x{:}S`를 만들 수 있다는 사실, 즉 $`x\notin\mathrm{dom}(\Gamma)`가 포함되어 있다. 이 _타입_ 치환 보조정리는 [10장 보조정리 10.3](chapter-10/index.html#ch10-s2)의 IMP 식에 대한 _평가_ 치환 보조정리와 다른 진술이다.

*증명 전략.*

* *무엇에 대해 귀납하는가.* 항이 아니라 $`t`의 타입 유도에 대해 귀납한다. 경우는 타입 규칙별로 나뉜다.
* *왜 단순 유도 귀납이 아닌가.* T-Abs 경우에서 전제의 문맥은 $`\Gamma,x{:}S,y{:}T_1`이며 $`x{:}S`로 _끝나지_ 않는다. 이를 보조정리 18.7로 $`\Gamma,y{:}T_1,x{:}S`로 순서를 바꾸면 부분 유도가 아닌 유도가 생긴다. 순열은 높이를 보존하므로 높이에 대해 귀납한다.
* *일반화.* $`\Gamma`를 귀납 전에 고정하지 _않는다_. 유도에서 읽어 내므로 귀납가정을 더 긴 문맥 $`\Gamma,y{:}T_1`에서 쓸 수 있다. $`\Gamma`를 미리 고정하면 [3장](chapter-03/index.html#ch03-s2)에서 최종 상태를 고정했을 때와 똑같이 실패한다.
* *다른 재료.* 약화(보조정리 18.9)로 $`s`를 바인더 아래로 옮기고, 보조정리 18.4로 바인더가 $`s`의 자유 변수를 포획할 수 없음을 보인다.

## 증명
%%%
tag := "ch18-s3-proof"
%%%

*증명.* $`x`, $`S`, $`s`를 고정한다. 문맥이 $`x{:}S`로 끝나는 판단 $`\Gamma,x{:}S\vdash t:T`의 유도 $`D`에 대해

$$`P(D)\coloneqq(\Gamma\vdash s:S)\Rightarrow(\Gamma\vdash[x\mapsto s]t:T),`

라 하자. 여기서 $`\Gamma`, $`t`, $`T`는 $`D`의 결론에서 읽는다. $`h(D)=h`로 두고, $`h(D')<h`인 그러한 모든 $`D'`에 대해 $`P(D')`를 가정하며, $`\Gamma\vdash s:S`도 가정한다. $`D`의 마지막 규칙에 따라 경우를 나눈다.

*변수.* $`t=w`이고 $`w{:}T\in(\Gamma,x{:}S)`이다.

1. $`w=x`인 경우: $`x\notin\mathrm{dom}(\Gamma)`이므로 $`x{:}S`가 $`x`의 유일한 바인딩이고 $`T=S`이다. 그러면 $`[x\mapsto s]x=s`이고, $`\Gamma\vdash s:S`는 가정 그 자체다.
2. $`w\neq x`인 경우: $`w{:}T\in\Gamma`이고 $`[x\mapsto s]w=w`이므로 T-Var로 $`\Gamma\vdash w:T`를 얻는다.

*상수.* T-True, T-False, T-Zero, T-Unit에서는 $`[x\mapsto s]t=t`(C.3)이므로 같은 공리가 적용된다.

*바인더가 없는 규칙.* $`D`가 T-If, T-Succ, T-Pred, T-IsZero, T-App 가운데 하나로 끝나고, 전제는 높이 $`<h`인 $`D_i:\Gamma,x{:}S\vdash t_i:T_i`이다. (T-App이면 $`t=t_1\,t_2`, $`T_1=T_{11}\to T_{12}`, $`T_2=T_{11}`, $`T=T_{12}`이다.) 귀납가정은 다음과 같다.

$$`P(D_i):\quad(\Gamma\vdash s:S)\Rightarrow(\Gamma\vdash[x\mapsto s]t_i:T_i).`

가정에서 각 결론을 얻는다. 치환은 성분별로 작용하므로(C.1, C.3), 같은 규칙으로 $`\Gamma\vdash[x\mapsto s]t:T`를 얻는다.

*람다 추상.* $`t=\lambda y{:}T_1.t_2`, $`T=T_1\to T_2`이고, $`D`의 전제는 높이 $`h-1`인 $`D_2:\Gamma,x{:}S,y{:}T_1\vdash t_2:T_2`이다. 귀납가정은 문맥이 $`\Gamma,y{:}T_1,x{:}S`인 유도 $`D_2'`(단계 3)에서, $`\Gamma` 자리에 $`\Gamma,y{:}T_1`을 놓고 읽어 쓴다.

$$`P(D_2'):\quad(\Gamma,y{:}T_1\vdash s:S)\Rightarrow(\Gamma,y{:}T_1\vdash[x\mapsto s]t_2:T_2).`

1. $`D_2`의 문맥은 만들어진 문맥이므로 $`y\notin\mathrm{dom}(\Gamma,x{:}S)`이다. 따라서 $`y\neq x`이고 $`y\notin\mathrm{dom}(\Gamma)`이다.
2. $`\Gamma\vdash s:S`에 보조정리 18.4를 적용하면 $`\mathrm{FV}(s)\subseteq\mathrm{dom}(\Gamma)`이므로 $`y\notin\mathrm{FV}(s)`이다. $`y\neq x`와 함께, 치환의 람다 추상 등식을 이름 바꾸기 없이 적용할 수 있다: $`[x\mapsto s](\lambda y{:}T_1.t_2)=\lambda y{:}T_1.\,[x\mapsto s]t_2`.
3. $`\Gamma,y{:}T_1,x{:}S`는 만들 수 있는 문맥이고(단계 1과 $`x\notin\mathrm{dom}(\Gamma)`), $`\Gamma,x{:}S,y{:}T_1`의 순열이다. 보조정리 18.7로 높이 $`h-1`인 $`D_2':\Gamma,y{:}T_1,x{:}S\vdash t_2:T_2`를 얻는다.
4. 새 변수 $`y`(단계 1)와 타입 $`T_1`으로 $`\Gamma\vdash s:S`에 보조정리 18.9를 적용하면 $`\Gamma,y{:}T_1\vdash s:S`를 얻는다.
5. $`D_2'`의 문맥은 $`x{:}S`로 끝나고 $`h-1<h`이므로 $`P(D_2')`가 성립한다. 단계 4가 그 전제를 주므로 $`\Gamma,y{:}T_1\vdash[x\mapsto s]t_2:T_2`를 얻는다.
6. T-Abs($`y\notin\mathrm{dom}(\Gamma)`)로 $`\Gamma\vdash\lambda y{:}T_1.\,[x\mapsto s]t_2:T_1\to T_2`를 얻고, 단계 2에 의해 이는 $`\Gamma\vdash[x\mapsto s]t:T`이다.

따라서 그러한 모든 $`D`에 대해 $`P(D)`가 성립한다. 첫째 가정의 유도에 이를 적용하고 둘째 가정을 넣으면 정리가 증명된다. $`\square`

:::disclosure
Lean 4 형식화 · `subst_preserves_typing` / `subst_closed`

```signature
theorem PLBook.Lambda.STLC.subst_preserves_typing
    {Γ : PLBook.Lambda.STLC.Ctx} {S T : PLBook.Lambda.STLC.Ty}
    {t s : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType (S :: Γ) t T)
    (hs : PLBook.Lambda.STLC.HasType Γ s S) :
    PLBook.Lambda.STLC.HasType Γ (t.subst0 s) T
```

```signature
theorem PLBook.Lambda.STLC.subst_closed
    {S T : PLBook.Lambda.STLC.Ty} {t s : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType [S] t T)
    (hs : PLBook.Lambda.STLC.HasType [] s S) :
    PLBook.Lambda.STLC.HasType [] (t.subst0 s) T
```

`STLC.lean`은 de Bruijn 인덱스(`Ctx := List Ty`)를 사용하므로 새 변수 조건과 이름 바꾸기가 자동으로 해소된다. `subst_typing`이 `liftSubst_preserves` 안에서 `weakening`을 쓰며 `HasType`에 대한 직접 귀납으로 임의의 병렬 치환 `σ`의 타입 보존을 증명하고, `subst_preserves_typing`은 `σ`를 인덱스 `0`에 대한 치환(`subst0`)으로 특수화한다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#subst_preserves_typing)
:::

*예 18.10 따라가기.* 여기서 $`y`는 $`z`, $`T_1=\mathsf{Bool}`, $`D_2=E_2`이다. 단계 1은 $`z\neq x`, $`z\neq n`을 주고, 단계 2는 $`\mathrm{FV}(\mathsf{succ}\ n)=\{n\}`을 쓴다. 단계 3은 $`\Gamma_2`를 $`n{:}\mathsf{Nat},z{:}\mathsf{Bool},x{:}\mathsf{Nat}`로 순서를 바꾸고, 단계 4는 약화한 $`\mathsf{succ}\ n`의 유도다. 단계 5 안에서는 T-If 경우를 거쳐 변수 경우 $`w=x`가 그 유도를 $`x`의 잎 자리에 끼워 넣는다.

*따름정리 18.12 (닫힌 값의 치환).* $`x{:}S\vdash t:T`이고 $`\vdash v:S`이면 $`\vdash[x\mapsto v]t:T`이다.

*증명.* $`\Gamma=\emptyset`으로 두고 정리 18.11을 적용한다. $`\square`

[19장](chapter-19/index.html)에는 따름정리 18.12만이 아니라 일반적인 정리 18.11이 필요하다. 보존(C.8)은 모든 문맥에 대해 진술되므로, E-AppAbs $`(\lambda x{:}T_{11}.t_{12})\,v_2\to[x\mapsto v_2]t_{12}`의 인자 $`v_2`는 열린 항일 수 있다.

# 범위, 반례, 그리고 19장으로의 다리
%%%
tag := "ch18-s4"
%%%

*새 변수라는 측면 조건은 필수다.* $`y\in\mathrm{dom}(\Gamma)`일 때도 확장 $`\Gamma,y{:}U`를 허용하고 T-Var가 가장 오른쪽 바인딩을 쓴다면 약화가 실패한다. $`y{:}\mathsf{Nat}\vdash\mathsf{succ}\ y:\mathsf{Nat}`이지만, $`y{:}\mathsf{Nat},y{:}\mathsf{Bool}`에서는 이 항에 타입이 없다(연습문제 18.3).

*포획 회피는 필수다.* $`\Gamma=y{:}\mathsf{Nat}`에서 $`\lambda y{:}\mathsf{Bool}.\,x`의 $`x`를 $`y`로 글자 그대로 바꾸면 $`\lambda y{:}\mathsf{Bool}.\,y:\mathsf{Bool}\to\mathsf{Bool}`이 되어, 약속한 타입 $`\mathsf{Bool}\to\mathsf{Nat}`를 잃는다(연습문제 18.2). 람다 추상 경우의 단계 1–2가 바로 포획을 배제하는 곳이다.

*정리가 말하지 않는 것.* 정리 18.11은 결과의 _타입_을 제약할 뿐, 연산 자체를 규정하지 않는다. 포획하는 치환이 올바른 타입이지만 틀린 의미를 지닌, 타입이 있는 항을 만들 때도 있다(해답과 더 읽을거리 참고). 또한 이 정리는 평가에 대해 아무것도 말하지 않는다. 걸음이 아니라 유도에 관한 진술이다.

*다리.* [17장](chapter-17/index.html)은 어떤 축약 규칙도 치환을 하지 않는 Bool·Nat에서 보존을 증명했다. 함수를 더하면 결과가 치환 사례인 E-AppAbs가 추가된다. [19장](chapter-19/index.html)은 정리 18.11을 한 번 적용해 E-AppAbs의 보존 경우를 닫고, 이를 진행(따름정리 18.5와 정준형을 통해)과 결합해 STLC의 타입 안전성을 얻는다.

# 연습문제
%%%
tag := "ch18-s5"
number := false
%%%

*18.1.* $`\Gamma=f{:}\mathsf{Nat}\to\mathsf{Bool}`이고 $`\Gamma\vdash s:\mathsf{Nat}`이라 하자. $`\Gamma,x{:}\mathsf{Nat}\vdash f\,x:\mathsf{Bool}`의 유도에 대해 정리 18.11의 증명을 따라가라. 두 귀납가정을 수식으로 쓰고, 어느 경우가 $`\Gamma\vdash s:\mathsf{Nat}`를 쓰는지 밝혀라.

*18.2.* $`\Gamma=y{:}\mathsf{Nat}`이라 하자. $`\Gamma,x{:}\mathsf{Nat}\vdash\lambda y{:}\mathsf{Bool}.\,x:\mathsf{Bool}\to\mathsf{Nat}`를 유도하고, 그 T-Abs 노드가 써야 하는 매개변수를 말하라. 이 항에 $`[x\mapsto y]`를 계산하라. 이어서 $`\lambda y{:}\mathsf{Bool}.\,x`의 $`x`를 $`y`로 글자 그대로 바꾸고 결과에 타입을 주어라. 람다 추상 경우의 어느 단계가 둘째 결과를 배제하는가?

*18.3.* $`y\in\mathrm{dom}(\Gamma)`일 때도 $`\Gamma,y{:}U`를 허용하고 T-Var가 가장 오른쪽 바인딩을 쓴다고 하자. 보조정리 18.9의 반례를 들어라. 그 증명의 어느 경우가 실패하는가?

*18.4.* $`\Delta`를 바인딩의 열이라 하자. 높이와 보조정리 18.7 없이, 유도에 대한 귀납법으로 다음을 증명하라: $`\Gamma,x{:}S,\Delta\vdash t:T`이고 $`\Gamma\vdash s:S`이면 $`\Gamma,\Delta\vdash[x\mapsto s]t:T`이다. 어느 경우가 약화를 쓰며, 몇 번 쓰는가?

*18.5 (구조 규칙, 28장 미리 보기).* §18.2의 대조표를 이용해, STLC에서 타입이 있으면서 유도가 한 가정을 두 번 쓰는 항과, 유도가 어떤 가정을 한 번도 쓰지 않는 항을 각각 찾아라. 선형 타입 체계는 어느 것을 거부하고, 아핀 타입 체계는 어느 것을 거부하는가?

*심화 문제.* $`\Gamma=f{:}\mathsf{Nat}\to\mathsf{Bool}`, $`V=\lambda y{:}\mathsf{Nat}.\,f\,y`라 하자. $`(\lambda g{:}\mathsf{Nat}\to\mathsf{Bool}.\,\lambda f{:}\mathsf{Nat}.\,g\,f)\,V`를 생각하자. $`\Gamma`에서 이 항의 타입을 유도하고, E-AppAbs 걸음을 밟은 뒤, 남은 바인더를 지나며 정리 18.11의 람다 추상 경우를 따라가라. $`g`를 $`V`로 글자 그대로 바꾸면 무엇이 나오는가?

::::proofExercise
치환 보조정리(정리 18.11)의 람다 추상 경우를 증명하라. 귀납가정에 필요한 문맥을 쓰고, T-Abs를 적용하기 전에 문맥이 바뀔 때마다 그 근거를 밝혀라.

:::disclosure
증명 개요

$`x,S,s`를 고정한다. $`\Gamma,x{:}S\vdash t:T`의 유도 $`D`의 높이에 대해 귀납하며, $`P(D)\coloneqq(\Gamma\vdash s:S)\Rightarrow(\Gamma\vdash[x\mapsto s]t:T)`로 둔다. 여기서 $`\Gamma,t,T`는 $`D`의 결론에서 읽는다. 람다 추상 경우에서 전제의 문맥은 $`x{:}S`가 아니라 매개변수의 바인딩으로 끝난다. 순열(보조정리 18.7)은 높이를 바꾸지 않고 순서를 바꾸므로, 귀납가정을 $`D`의 부분 유도가 아닌 유도에 적용할 수 있다. 약화(보조정리 18.9)로 $`s`를 바인더 아래로 옮기고, 보조정리 18.4로 포획을 배제한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch18-s6"
number := false
%%%

*정의 · 10분.* $`E_2`와 $`E`(예 18.2)를 그리고, 모든 노드에 문맥을 적고, 높이를 계산하라(정의 18.3). 첫머리 예의 문맥으로 보조정리 18.7과 18.9를 진술하라. 구조 규칙 대조표를 훑으며 축약을 [28장](chapter-28/index.html)의 주제로 표시하라.

*공동 증명 · 30분.* 칠판에서 $`P(D)`를 쓰고 정리 18.11의 변수 경우를 발표한 다음, 람다 추상 경우를 여섯 단계로 발표하라. 단계 5 직전에 $`s`가 어느 문맥에서 타입을 가져야 하는지, 왜 귀납가정을 $`D_2`에 바로 적용할 수 없는지 물어라. 보조정리 18.8과 18.9는 독학 읽기로 지정한다.

*증명 검토 · 20분.* 연습문제 18.2를 이름 바꾸기가 있을 때와 없을 때로 나누어 풀고, 찾기 결과가 바뀌는 T-Var 잎을 표시하라. 연습문제 18.4가 어떻게 보조정리 18.7을 필요 없게 만드는지 토론하라.

*진행자 힌트.* 치환 뒤에도 범위가 유지되는 바인더에 동그라미를 쳐라. 약화는 바로 그 바인딩을 $`s`의 유도에 더하고, 순열은 $`x{:}S`를 그 바인딩 뒤로 옮긴다.

# 해답과 더 읽을거리
%%%
tag := "ch18-s7"
number := false
%%%

*18.1.* 유도는 T-App으로 끝나고, 전제는 $`D_1:\Gamma,x{:}\mathsf{Nat}\vdash f:\mathsf{Nat}\to\mathsf{Bool}`과 $`D_2:\Gamma,x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}`이며 둘 다 T-Var로 얻는다. 귀납가정은 $`P(D_1):(\Gamma\vdash s:\mathsf{Nat})\Rightarrow(\Gamma\vdash[x\mapsto s]f:\mathsf{Nat}\to\mathsf{Bool})`과 $`P(D_2):(\Gamma\vdash s:\mathsf{Nat})\Rightarrow(\Gamma\vdash[x\mapsto s]x:\mathsf{Nat})`이다. $`D_1`에서는 $`w=f\neq x`인 변수 경우가 가정 없이 T-Var로 $`\Gamma\vdash f:\mathsf{Nat}\to\mathsf{Bool}`을 준다. $`D_2`에서는 $`w=x`인 경우가 $`[x\mapsto s]x=s`를 주고, 가정이 곧 결론이다. T-App으로 $`\Gamma\vdash f\,s:\mathsf{Bool}`을 얻으며, $`f\,s=[x\mapsto s](f\,x)`이다.

*18.2.* $`y\in\mathrm{dom}(\Gamma)`이므로 $`\Gamma,x{:}\mathsf{Nat},y{:}\mathsf{Bool}`은 만들 수 없다. 그래서 T-Abs는 $`w\notin\{x,y\}`인 대표 항 $`\lambda w{:}\mathsf{Bool}.\,x`를 쓰고, 그 전제 $`\Gamma,x{:}\mathsf{Nat},w{:}\mathsf{Bool}\vdash x:\mathsf{Nat}`는 T-Var로 성립한다. 그러면 $`[x\mapsto y](\lambda w{:}\mathsf{Bool}.\,x)=\lambda w{:}\mathsf{Bool}.\,y`이고, 정리 18.11로 $`y{:}\mathsf{Nat}\vdash\lambda w{:}\mathsf{Bool}.\,y:\mathsf{Bool}\to\mathsf{Nat}`를 얻는다. 글자 그대로 바꾸면 $`\lambda y{:}\mathsf{Bool}.\,y`가 되고 타입은 $`\mathsf{Bool}\to\mathsf{Bool}`이다. $`y{:}\mathsf{Nat}`의 찾기를 잃은 것이다. 단계 1은 매개변수가 $`\Gamma`의 모든 변수와 다르게 만들고, 단계 2는 보조정리 18.4로 $`y\notin\mathrm{FV}(s)`를 준다.

*18.3.* $`y{:}\mathsf{Nat}\vdash\mathsf{succ}\ y:\mathsf{Nat}`이다. $`y{:}\mathsf{Nat},y{:}\mathsf{Bool}`에서는 T-Var가 $`y:\mathsf{Bool}`을 주므로 T-Succ를 적용할 수 없다. 보조정리 18.9의 T-Var 경우가 실패한다. 새 바인딩이 옛 바인딩을 가린다.

*18.4.* $`P(D)\coloneqq(\Gamma\vdash s:S)\Rightarrow(\Gamma,\Delta\vdash[x\mapsto s]t:T)`로 두고, $`\Gamma,\Delta`는 $`D`에서 읽는다. 변수 경우 $`w=x`이면 $`T=S`이고, $`\Delta`의 바인딩마다 보조정리 18.9를 한 번씩 적용해 $`\Gamma,\Delta\vdash s:S`를 얻는다($`\Gamma,x{:}S,\Delta`가 만들어진 문맥이므로 $`\Delta`의 각 변수는 새 변수다). $`w\neq x`이면 $`w`의 바인딩은 $`\Gamma,\Delta`에 있다. 람다 추상 경우에 전제 $`\Gamma,x{:}S,\Delta,y{:}T_1\vdash t_2:T_2`는 $`\Delta,y{:}T_1`로 이미 필요한 꼴이므로 직속 전제의 귀납가정을 적용할 수 있다. 보조정리 18.4가 $`y\notin\mathrm{FV}(s)`를 주고, T-Abs로 닫는다. 유도에 대한 귀납법으로 충분하다. 정리 18.11은 $`\Delta=\emptyset`인 경우다. 약화는 람다 추상 경우에서 변수 경우로 옮겨 갔고, $`|\Delta|`번 쓰인다.

*18.5.* $`\lambda x{:}\mathsf{Nat}.\,\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ x\ \mathsf{else}\ \mathsf{pred}\ x`는 $`x`를 두 번 이상 찾는다(축약). 선형·아핀 체계 모두 거부한다. $`\lambda x{:}\mathsf{Nat}.\,0`은 $`x`를 한 번도 찾지 않는다(약화). 선형 체계는 거부하고 아핀 체계는 받아들인다. [28장](chapter-28/index.html)에서 이를 정확히 다룬다(조건식은 가법적으로 처리한다).

*심화 문제.* $`f\in\mathrm{dom}(\Gamma)`이므로 유도는 $`\lambda g{:}\mathsf{Nat}\to\mathsf{Bool}.\,\lambda w{:}\mathsf{Nat}.\,g\,w`를 쓰고, 그 타입은 $`(\mathsf{Nat}\to\mathsf{Bool})\to(\mathsf{Nat}\to\mathsf{Bool})`이다. 또 $`\Gamma\vdash V:\mathsf{Nat}\to\mathsf{Bool}`이다. T-App으로 적용의 타입은 $`\mathsf{Nat}\to\mathsf{Bool}`이다. $`w\neq g`, $`w\notin\mathrm{FV}(V)=\{f\}`이므로 E-AppAbs는 $`[g\mapsto V](\lambda w{:}\mathsf{Nat}.\,g\,w)=\lambda w{:}\mathsf{Nat}.\,V\,w`를 준다. $`x=g`로 둔 정리 18.11에서 단계 4는 $`\Gamma,w{:}\mathsf{Nat}\vdash V:\mathsf{Nat}\to\mathsf{Bool}`을, 단계 5는 $`\Gamma,w{:}\mathsf{Nat}\vdash V\,w:\mathsf{Bool}`을 주고, T-Abs가 원래 타입을 되찾는다. $`\lambda f{:}\mathsf{Nat}.\,g\,f`에서 글자 그대로 바꾸면 $`\lambda f{:}\mathsf{Nat}.\,(\lambda y{:}\mathsf{Nat}.\,f\,y)\,f`가 된다. $`V`의 자유 변수 $`f`가 포획되어 $`f\,y`가 수를 함수처럼 적용하므로 결과에는 타입이 없다. 이 걸음은 비어 있지 않은 $`\Gamma`에서 일어나며, 모든 문맥에 대한 보존이 이를 허용한다.

*더 읽을거리 · 타입은 치환을 결정하지 않는다.* $`\Gamma=y{:}\mathsf{Bool}`로 두면 $`\Gamma,x{:}\mathsf{Bool}\vdash\lambda w{:}\mathsf{Bool}.\,x:\mathsf{Bool}\to\mathsf{Bool}`이다. 포획 회피 치환은 $`\lambda w{:}\mathsf{Bool}.\,y`를 주고, $`\lambda y{:}\mathsf{Bool}.\,x`에서 글자 그대로 바꾸면 $`\lambda y{:}\mathsf{Bool}.\,y`를 준다. 둘 다 타입이 $`\mathsf{Bool}\to\mathsf{Bool}`이므로 타입 검사로는 포획을 잡아낼 수 없다. 평가로는 잡아낼 수 있다. $`y`에 $`\mathsf{true}`를 치환하고 각각을 $`\mathsf{false}`에 적용하면 결과는 $`\mathsf{true}`와 $`\mathsf{false}`이다. 자유 변수로는 정적으로 잡아낼 수 있다: $`\{y\}` 대 $`\varnothing`.

*더 읽을거리 · 이름 없는 항과 내재적으로 타입이 있는 항.* 이름 없는(de Bruijn) 표현에서 변수는 자기 바인딩의 위치다(TAPL §6.1). 약화는 새 바인딩을 건너뛰는 위치 이름 바꾸기가 되고, 치환은 위치에서 항으로 가는 사상이 된다. 이를 바인더 아래로 넘길 때 각 대체 항을 약화하는데, 이것이 람다 추상 경우의 단계 4다. [`PLBook.Lambda.STLC`](lean/STLC.html)는 Lean 4에서 바로 이 표현을 써서 `rename_typing`과 `subst_typing`이 새 변수 조건과 높이 관리를 아예 피하도록 한다. 본문 산문에서는 이름 있는 변수와 별도 관계로서의 타입 판단(C.3)을 유지하며, 보조정리 18.8은 $`\alpha`-동일시(TAPL §5.3)가 유도에서 취하는 꼴이다.

# 출처와 형식화
%%%
tag := "ch18-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL), §9.3: 단순 타입 람다 계산의 순열, 약화, 치환에 대한 타입 보존. 이 장의 증명은 같은 계획을 따르며 C.2와 C.3의 모든 규칙을 다룬다. 보조정리 18.4와 18.8은 C.1의 묶인 변수 관례를 유도에 대해 엄밀히 한다. [원전 절](lambda-card/index.html#lambda-sources) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

번호 붙은 7개 결과 가운데 6개는 C.2–C.4 + `Empty` 언어 전체를 다루는 [`PLBook.Lambda.STLC`](lean/STLC.html)에서 de Bruijn 인덱스(`Ctx := List Ty`)로 기계 검증되었다. 보조정리 18.8은 이름 있는 변수 바인더에 관한 것이므로 이름 없는 표현에서는 필요 없다.

* *보조정리 18.4.* 자체 진술. Lean으로 검사됨(de Bruijn 범위 경계): [`hasType_closedAt`](lean/STLC.html#hasType_closedAt) ([§18.1](chapter-18/index.html#ch18-s1)).
* *따름정리 18.5.* 자체 진술. Lean으로 검사됨: [`closed_of_empty_ctx`](lean/STLC.html#closed_of_empty_ctx) ([§18.1](chapter-18/index.html#ch18-s1)).
* *보조정리 18.7.* TAPL §9.3에 대응. Lean으로 검사됨(일반 이름 바꾸기와 교환): [`rename_typing`](lean/STLC.html#rename_typing), [`exchange`](lean/STLC.html#exchange) ([§18.2](chapter-18/index.html#ch18-s2)).
* *보조정리 18.8.* 자체 진술. 종이 증명만([§18.2](chapter-18/index.html#ch18-s2); de Bruijn 인덱스에서는 자동 해소).
* *보조정리 18.9.* TAPL §9.3에 대응. Lean으로 검사됨: [`weakening`](lean/STLC.html#weakening) ([§18.2](chapter-18/index.html#ch18-s2)).
* *정리 18.11.* TAPL §9.3에 대응. Lean으로 검사됨: [`subst_preserves_typing`](lean/STLC.html#subst_preserves_typing) ([§18.3](chapter-18/index.html#ch18-s3)).
* *따름정리 18.12.* 자체 진술. Lean으로 검사됨: [`subst_closed`](lean/STLC.html#subst_closed) ([§18.3](chapter-18/index.html#ch18-s3)).
