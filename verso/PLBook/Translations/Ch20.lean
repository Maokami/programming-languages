-- English SHA-256: cb9d2cf28f8696bad16d3908345050db77da3a822ded219c60b6716c8f3894f8
-- Terminology SHA-256: 322d1d60a48143f5c81bb8c3aec9f36e82ccea88c60a11b1b77d4a100fd5e2ac
import PLBook.Disclosure
import PLBook.Lambda.STLC

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "곱과 합, 그리고 커리–하워드 대응" =>
%%%
tag := "ch20"
file := "chapter-20"
%%%

:::chapterGuide
*이 장에서.* 2부 · 곱 타입, 합 타입, 빈 타입과 커리–하워드 대응([C.4](lambda-card/index.html#lambda-c4)). 역전·정준형·치환·진행·보존을 곱, 합, `Empty`로 확장하고, 이렇게 얻은 타입 시스템을 직관주의 명제 논리로 읽는다.

*18–19장의 한계.* [18–19장](chapter-19/index.html)의 단순 타입 람다 계산에는 기본 타입, `Unit`, 함수만 있을 뿐 복합 데이터(`struct`나 태그 달린 `union`)도, 논리곱·논리합·거짓에 해당하는 연결사도 없다.

*이어지는 내용.* [21장](chapter-21/index.html)에서는 일반 재귀(`fix`)와 재귀 타입을 더해 곱과 합을 대수적 데이터 타입으로 바꾸는 한편, 이 장에서 세운 논리적 읽기가 어디서 깨지는지 살펴본다.
:::

C.2–C.3의 단순 타입 함수와 산술, Unit에 곱과 합, Empty를 더한다(C.4, 3행). Unit은 이미 기반 언어에 있다. 재귀와 저장소는 이 장의 범위 밖이다. 종이 증명은 변수 이름을 써서 각 경우를 살핀다. Lean 4는 여섯 결과 중 다섯을 de Bruijn 인덱스로 검증하고 구문 주도 역전은 패턴 매칭으로 처리한다.

*Lean 4* · [STLC.lean](lean/STLC.html) (6개 중 5개 결과: 곱·합 정준형, 확장된 치환, 진행과 보존, 타입 안전성, Empty 안전성을 de Bruijn 표현으로 검증; 구문 주도 역전은 패턴 매칭으로 직접 처리)

# 동기: 막히는 두 가지 방식
%%%
tag := "ch20-s0"
%%%

시스템 프로그래머라면 누구나 `struct`와 태그 달린 `union`을 써 보았다. C 컴파일러는 union의 엉뚱한 필드를 읽는 코드나 함수 포인터를 구조체처럼 다루는 코드를 아무 불평 없이 받아들이고, 그 결과는 정의되지 않은 동작이다. 타입 있는 함수형 언어에서는 같은 두 구성이 안전하다. 이 장에서는 실제로 안전함을 증명한다.

쌍과 합으로 확장한 람다 계산의 닫힌 항 두 개를 보자.

$$`(\lambda z{:}\mathsf{Nat}.z).2 \qquad\qquad \mathsf{case}\ \{0,0\}\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow x\mid\mathsf{inr}\ y\Rightarrow y`

둘 다 값이 아니고, 한 걸음도 나아가지 못한다. 사영에는 쌍이 필요하고, case 항에는 태그 달린 주입이 필요하기 때문이다. 각각 “함수 포인터의 필드를 읽기”와 “구조체의 태그로 분기하기”에 해당한다. 닫힌 항이 타입을 가지면 이런 항에 결코 도달하지 않음을 증명하겠다. 증명은 [19장](chapter-19/index.html)의 구조를 거의 그대로 다시 쓴다. 미묘한 곳은 case 항의 가지를 고르는 걸음 하나뿐이다. 이 걸음은 주입된 값을 가지의 묶인 변수 자리에 치환하므로, 치환 보조정리로 타입을 다시 세워야 한다.

안전성을 증명하고 나면 놀라운 사실이 눈에 들어온다. 타입 규칙에서 항을 지우면 남는 것이 정확히 명제 논리의 자연 연역 규칙이다. 쌍은 “그리고”의 증명이고, 주입은 “또는”의 증명이며, 함수는 “이면”의 증명이다. 이것이 *커리–하워드 대응*(Curry–Howard correspondence)이며, 곁가지가 아니라 이 장의 핵심 개념이다.

# 직관: 한 프로그램, 네 걸음
%%%
tag := "ch20-s1"
%%%

다음과 같이 두자.

$$`\mathit{main}=(\mathsf{case}\ (\mathsf{inl}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow\{x,\mathsf{iszero}\ x\}\mid\mathsf{inr}\ y\Rightarrow\{0,y\}).2`

기호 $`\mathsf{inl}`은 그 수가 $`\mathsf{Nat}+\mathsf{Bool}`의 왼쪽 선택지에 속한다는 태그를 붙인다. case 항은 태그를 읽어 왼쪽 가지를 고르고 쌍을 만든다. 사영 $`.2`는 그 쌍의 둘째 성분을 꺼낸다. 또 다음과 같이 두자.

$$`\mathit{pick}=\mathsf{case}\ (\mathsf{inl}\ 0\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow\{x,\mathsf{iszero}\ x\}\mid\mathsf{inr}\ y\Rightarrow\{0,y\}.`

*예 20.1 ($`\mathit{main}`의 실행).* 항 $`\mathit{main}`은 네 걸음 만에 $`\mathsf{true}`에 이른다(규칙 이름은 아래 정의 20.4와 [C.2–C.4](lambda-card/index.html#lambda-c4)를 따른다).

1. $`\mathit{main}\to\mathit{pick}.2`. 걸음 $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0`은 E-PredSucc이고, E-Inl이 이를 주입 안으로, E-Case가 case 항 안으로, E-Proj2가 사영 안으로 끌어올린다.
2. E-Proj2에 의해 $`\mathit{pick}.2\to\{0,\mathsf{iszero}\ 0\}.2`이다. 그 전제 $`\mathit{pick}\to[x\mapsto 0]\{x,\mathsf{iszero}\ x\}=\{0,\mathsf{iszero}\ 0\}`는 $`0`이 값이므로 E-CaseInl의 한 사례이다.
3. E-IszeroZero를 전제로 E-Pair2, 이어서 E-Proj2를 적용해 $`\{0,\mathsf{iszero}\ 0\}.2\to\{0,\mathsf{true}\}.2`이다. 첫째 성분 $`0`이 값이므로 E-Pair2를 쓸 수 있다.
4. E-PairBeta2에 의해 $`\{0,\mathsf{true}\}.2\to\mathsf{true}`이다.

다섯 항은 모두 빈 문맥에서 타입 Bool을 가진다. 부분항 $`\mathit{pick}`의 타입은 $`\mathsf{Nat}\times\mathsf{Bool}`이다.

$$`\dfrac{\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{inl}\ 0\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool}:\mathsf{Nat}+\mathsf{Bool}}\;\textsf{T-Inl}\qquad x{:}\mathsf{Nat}\vdash\{x,\mathsf{iszero}\ x\}:\mathsf{Nat}\times\mathsf{Bool}\qquad y{:}\mathsf{Bool}\vdash\{0,y\}:\mathsf{Nat}\times\mathsf{Bool}}{\vdash\mathit{pick}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-Case}`

둘째 전제는 T-Var와 T-IsZero로부터 T-Pair로, 셋째 전제는 T-Zero와 T-Var로부터 T-Pair로 얻는다. 걸음 2에서 버려지는 오른쪽 가지 $`\{0,y\}`에도 타입을 매긴다는 점에 주목하라. 이 중복은 낭비가 아니다. 실행 시점에 어느 태그가 오든 case 항의 타입이 그와 무관하게 정해지는 것은 바로 이 중복 덕분이다. $`\square`

# 정식 정의
%%%
tag := "ch20-s2"
%%%

이 장의 타입 있는 언어는 [C.2, C.3, C.4](lambda-card/index.html#lambda-c4)의 형태로 이루어진다. 곧 불리언과 자연수([17장](chapter-17/index.html)), 함수와 Unit([19장](chapter-19/index.html)), 그리고 아래의 새 형태들이다.

*정의 20.2 (곱과 합의 구문).* 타입, 항, 값을 다음과 같이 확장한다.

$$`T ::= \cdots\mid T_1\times T_2\mid T_1+T_2`

$$`t ::= \cdots\mid\{t_1,t_2\}\mid t.1\mid t.2\mid\mathsf{inl}\ t\ \mathsf{as}\ T\mid\mathsf{inr}\ t\ \mathsf{as}\ T\mid\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2`

$$`v ::= \cdots\mid\{v_1,v_2\}\mid\mathsf{inl}\ v\ \mathsf{as}\ T\mid\mathsf{inr}\ v\ \mathsf{as}\ T`

$`T_1\times T_2`를 *곱 타입*(product type), $`\{t_1,t_2\}`를 *쌍*(pair), $`t.1,t.2`를 *사영*(projection)이라 한다. $`T_1+T_2`는 *합 타입*(sum type)이며, $`T_1`을 *왼쪽 합항*(left summand), $`T_2`를 *오른쪽 합항*(right summand)이라 한다. $`\mathsf{inl}\ t\ \mathsf{as}\ T`와 $`\mathsf{inr}\ t\ \mathsf{as}\ T`를 *주입*(injection)이라 하고, 타입 $`T`를 그 *주석*(annotation)이라 한다. *case 항*(case term)에서 $`x_1`은 왼쪽 *가지*(branch) $`t_1`에, $`x_2`는 오른쪽 가지 $`t_2`에 묶인다.

*정의 20.3 (곱과 합의 타입 규칙).*

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma\vdash t_2:T_2}{\Gamma\vdash\{t_1,t_2\}:T_1\times T_2}\;\textsf{T-Pair}\qquad\frac{\Gamma\vdash t_1:T_{11}\times T_{12}}{\Gamma\vdash t_1.1:T_{11}}\;\textsf{T-Proj1}\qquad\frac{\Gamma\vdash t_1:T_{11}\times T_{12}}{\Gamma\vdash t_1.2:T_{12}}\;\textsf{T-Proj2}`

$$`\frac{\Gamma\vdash t_1:T_1}{\Gamma\vdash\mathsf{inl}\ t_1\ \mathsf{as}\ T_1+T_2:T_1+T_2}\;\textsf{T-Inl}\qquad\frac{\Gamma\vdash t_1:T_2}{\Gamma\vdash\mathsf{inr}\ t_1\ \mathsf{as}\ T_1+T_2:T_1+T_2}\;\textsf{T-Inr}`

$$`\frac{\Gamma\vdash t_0:T_1+T_2\quad\Gamma,x_1{:}T_1\vdash t_1:T\quad\Gamma,x_2{:}T_2\vdash t_2:T}{\Gamma\vdash\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2:T}\;\textsf{T-Case}`

주입의 주석은 합 타입 전체를 밝힌다. $`0`만으로는 $`\mathsf{inl}\ 0`의 오른쪽 합항이 정해지지 않기 때문이다.

*정의 20.4 (곱과 합의 평가 규칙).* 계산 규칙은 다음과 같다.

$$`\frac{}{\{v_1,v_2\}.1\to v_1}\;\textsf{E-PairBeta1}\qquad\frac{}{\{v_1,v_2\}.2\to v_2}\;\textsf{E-PairBeta2}`

$$`\frac{}{\mathsf{case}\ (\mathsf{inl}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2\to[x_1\mapsto v_0]t_1}\;\textsf{E-CaseInl}`

$$`\frac{}{\mathsf{case}\ (\mathsf{inr}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2\to[x_2\mapsto v_0]t_2}\;\textsf{E-CaseInr}`

C.4의 합동 규칙 E-Pair1, E-Pair2, E-Proj1, E-Proj2, E-Inl, E-Inr, E-Case는 각각 바로 아래 부분항 하나를 한 걸음 진행시킨다. 쌍의 성분은 왼쪽에서 오른쪽 순서로 진행하고(E-Pair2는 첫째 성분이 값이어야 한다), 사영과 주입은 인자를, case 항은 검사 대상 $`t_0`를 진행시킨다. 가지 안에서 걸음을 밟는 규칙은 없다. 평가는 주석을 무시한다.

*정의 20.5 (case의 자유 변수와 치환).*

$$`\mathrm{FV}(\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2)=\mathrm{FV}(t_0)\cup(\mathrm{FV}(t_1)\setminus\{x_1\})\cup(\mathrm{FV}(t_2)\setminus\{x_2\})`

$$`[x\mapsto s](\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2)=\mathsf{case}\ [x\mapsto s]t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow[x\mapsto s]t_1\mid\mathsf{inr}\ x_2\Rightarrow[x\mapsto s]t_2`

둘째 등식은 $`x_1\neq x`, $`x_2\neq x`, $`x_1,x_2\notin\mathrm{FV}(s)`를 요구한다. 그렇지 않으면 [14장](chapter-14/index.html#ch14)과 C.1에서처럼 문제가 되는 묶인 변수의 이름을 먼저 바꾼다. 나머지 새 형태는 변수를 묶지 않으며, 치환은 주석(항 변수를 포함하지 않는다)을 그대로 둔다.

## 역전
%%%
tag := "ch20-s2-inv"
%%%

타입이 있는 모든 항에 관한 증명은 [19장](chapter-19/index.html#ch19-s2)에서처럼 결론에서 전제를 역전으로 읽어 낸다.

*보조정리 20.6 (곱과 합의 역전).* 모든 문맥 $`\Gamma`, 타입 $`T`, 항 $`t_0,t_1,t_2`에 대해 다음이 성립한다.

* (a) $`\Gamma\vdash\{t_1,t_2\}:T`이면, 어떤 $`T_1,T_2`가 있어 $`T=T_1\times T_2`이고 $`\Gamma\vdash t_1:T_1`, $`\Gamma\vdash t_2:T_2`이다.
* (b) $`\Gamma\vdash t_1.1:T`이면, 어떤 $`U`에 대해 $`\Gamma\vdash t_1:T\times U`이다. $`\Gamma\vdash t_1.2:T`이면, 어떤 $`U`에 대해 $`\Gamma\vdash t_1:U\times T`이다.
* (c) $`\Gamma\vdash\mathsf{inl}\ t_1\ \mathsf{as}\ U:T`이면, $`U=T`이고 어떤 $`T_1,T_2`가 있어 $`T=T_1+T_2`이며 $`\Gamma\vdash t_1:T_1`이다. $`\Gamma\vdash\mathsf{inr}\ t_1\ \mathsf{as}\ U:T`이면, $`U=T`이고 어떤 $`T_1,T_2`가 있어 $`T=T_1+T_2`이며 $`\Gamma\vdash t_1:T_2`이다.
* (d) $`\Gamma\vdash\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2:T`이고 $`x_1,x_2\notin\mathrm{dom}(\Gamma)`이면, $`\Gamma\vdash t_0:T_1+T_2`, $`\Gamma,x_1{:}T_1\vdash t_1:T`, $`\Gamma,x_2{:}T_2\vdash t_2:T`를 만족하는 $`T_1,T_2`가 존재한다.

*증명.*

1. 여섯 항 형태는 각각 정확히 하나의 타입 규칙의 결론 꼴이다. 차례로 T-Pair, T-Proj1, T-Proj2, T-Inl, T-Inr, T-Case이다.
2. 따라서 해당 판단의 유도는 그 규칙으로 끝나고, 각 주장은 그 규칙의 전제와 결론에서 바로 읽어 낸다.
3. (c)에서 T-Inl(각각 T-Inr)의 결론은 주석과 타입을 같은 $`T_1+T_2`로 쓰므로 $`U=T`이다.
4. (d)에서 C.3의 규약에 따라 필요하면 묶인 변수의 이름을 바꾸므로, 가정 $`x_1,x_2\notin\mathrm{dom}(\Gamma)`는 언제나 맞출 수 있다. $`\square`

C.4의 규칙은 새 형태만을 결론으로 가지므로, [보조정리 19.6](chapter-19/index.html#ch19-s2)(C.2–C.3의 역전)은 더 커진 언어에서도 그대로 성립한다. 타입은 구문 트리이다. $`T_1\times T_2=S_1\times S_2`는 $`T_1=S_1`이고 $`T_2=S_2`일 때에만 성립하고, 합도 마찬가지이다. 또 곱 타입은 결코 합 타입이 아니며, Bool, Nat, Unit, 함수 타입도 아니다.

# 정준형과 안전성 정리
%%%
tag := "ch20-s3"
%%%

*예 20.7 (타입을 매길 수 없는 막힌 항).* 항 $`(\lambda z{:}\mathsf{Nat}.z).2`는 막힌 항이다. E-PairBeta2에는 값들의 쌍이 필요하고, E-Proj2에는 람다 추상이 한 걸음 진행해야 하는데 람다 추상은 값이다([C.8](lambda-card/index.html#lambda-c8)). 이 항에는 타입이 없다. 보조정리 20.6(b)에 따르면 람다 추상이 곱 타입을 가져야 하지만, 보조정리 19.6(b)에 따르면 그 타입은 함수 타입이기 때문이다. 마찬가지로 $`\mathsf{case}\ \{0,0\}\ \mathsf{of}\ \cdots`도 막힌 항이며, 보조정리 20.6(d)에 따르면 쌍이 합 타입을 가져야 하지만 보조정리 20.6(a)에 따르면 쌍의 타입은 곱 타입이므로 타입을 매길 수 없다. $`\square`

진행은 이런 항을 배제해야 한다. 진행의 새 경우들을 다루려면 새 타입에서 값이 어떤 모양인지 알아야 한다.

*보조정리 20.8 (곱과 합의 정준형).* $`v`가 값이라 하자.

* (a) $`\vdash v:T_1\times T_2`이면, 어떤 값 $`v_1,v_2`에 대해 $`v=\{v_1,v_2\}`이다.
* (b) $`\vdash v:T_1+T_2`이면, 어떤 값 $`v_1`에 대해 $`v=\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2`이거나, 어떤 값 $`v_2`에 대해 $`v=\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2`이다.
* (c) [보조정리 19.7](chapter-19/index.html#ch19-s2)(Bool, Nat, 함수, Unit의 정준형)는 이 장의 언어에서도 성립한다.

*증명.*

1. 값은 $`\mathsf{true}`, $`\mathsf{false}`, 수 값, 람다 추상, $`\mathsf{unit}`, 값들의 쌍, 값의 주입 가운데 하나이다(정의 20.2).
2. 이 형태들의 유도는 각각 T-True, T-False, T-Zero 또는 T-Succ, T-Abs, T-Unit, T-Pair, T-Inl 또는 T-Inr로 끝나며, 그 타입은 차례로 Bool, Bool, Nat, 함수, Unit, 곱, 합이다.
3. (a) 곱 타입은 다른 모든 타입과 다르므로, 타입 $`T_1\times T_2`의 값은 쌍이다. 값의 문법에 따라 그 성분은 값이다.
4. (b) 마찬가지로 타입 $`T_1+T_2`의 값은 $`v_1` 또는 $`v_2`가 값인 $`\mathsf{inl}\ v_1\ \mathsf{as}\ U` 또는 $`\mathsf{inr}\ v_2\ \mathsf{as}\ U`이다. 보조정리 20.6(c)로부터 $`U=T_1+T_2`를 얻는다.
5. (c) 보조정리 19.7의 증명에서 이제 쌍과 주입도 추가로 배제한다. 그 타입은 곱과 합이기 때문이다. $`\square`

:::disclosure
Lean 4 형식화 · `canonical_prod` / `canonical_sum`

```signature
theorem PLBook.Lambda.STLC.canonical_prod
    {v : PLBook.Lambda.STLC.Tm} {T₁ T₂ : PLBook.Lambda.STLC.Ty}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v (PLBook.Lambda.STLC.Ty.prod T₁ T₂)) :
    ∃ v₁ v₂, v = PLBook.Lambda.STLC.Tm.pair v₁ v₂ ∧
      PLBook.Lambda.STLC.Value v₁ ∧ PLBook.Lambda.STLC.Value v₂
```

```signature
theorem PLBook.Lambda.STLC.canonical_sum
    {v : PLBook.Lambda.STLC.Tm} {T₁ T₂ : PLBook.Lambda.STLC.Ty}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v (PLBook.Lambda.STLC.Ty.sum T₁ T₂)) :
    (∃ v₁, v = PLBook.Lambda.STLC.Tm.inl v₁ (PLBook.Lambda.STLC.Ty.sum T₁ T₂) ∧
      PLBook.Lambda.STLC.Value v₁) ∨
    (∃ v₂, v = PLBook.Lambda.STLC.Tm.inr v₂ (PLBook.Lambda.STLC.Ty.sum T₁ T₂) ∧
      PLBook.Lambda.STLC.Value v₂)
```

두 보조정리 모두 `STLC.lean`(de Bruijn 표현)에서 `Value v`를 경우 분할하고 맞지 않는 값 생성자를 `cases ht`로 배제해 증명한다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#canonical_prod)
:::

$`v`가 값이라는 가정은 뺄 수 없다. $`\vdash\mathit{pick}:\mathsf{Nat}\times\mathsf{Bool}`이지만 $`\mathit{pick}`은 쌍이 아니다.

## 약화와 치환의 확장
%%%
tag := "ch20-s3-subst"
%%%

예 20.1의 걸음 2는 왼쪽 가지에서 $`x`를 $`0`으로 바꾼다. 가지의 유도와 결과의 유도를 비교해 보자.

$$`\dfrac{\dfrac{}{x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}}\;\textsf{T-Var}\qquad\dfrac{\dfrac{}{x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}}\;\textsf{T-Var}}{x{:}\mathsf{Nat}\vdash\mathsf{iszero}\ x:\mathsf{Bool}}\;\textsf{T-IsZero}}{x{:}\mathsf{Nat}\vdash\{x,\mathsf{iszero}\ x\}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-Pair}\qquad\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{iszero}\ 0:\mathsf{Bool}}\;\textsf{T-IsZero}}{\vdash\{0,\mathsf{iszero}\ 0\}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-Pair}`

오른쪽 유도는 왼쪽 유도에서 $`x`에 대한 각 T-Var 잎을 $`\vdash 0:\mathsf{Nat}`의 유도로 바꾸고, 모든 문맥에서 $`x{:}\mathsf{Nat}`를 지운 것이다. [18장](chapter-18/index.html)에서 이렇게 다시 세우는 일이 C.2와 C.3에서 성립함을 증명했다. C.4의 규칙에도 같은 일이 필요하다.

*보조정리 20.9 (곱과 합의 타입 보조정리).* 순열([보조정리 18.7](chapter-18/index.html#ch18-s2)), 약화([보조정리 18.9](chapter-18/index.html#ch18-s2)), 치환 보조정리([정리 18.11](chapter-18/index.html#ch18-s3))는 이 장의 언어에서도 성립한다. 특히 모든 $`\Gamma,x,s,u,S,T`에 대해 다음이 성립한다.

$$`\text{if}\quad\Gamma,x{:}S\vdash u:T\quad\text{and}\quad\Gamma\vdash s:S,\quad\text{then}\quad\Gamma\vdash[x\mapsto s]u:T.`

*증명 전략.* 보조정리 18.4, 18.7–18.9와 정리 18.11은 타입 유도나 유도 높이에 대해 귀납하여 규칙마다 한 경우씩 증명했다. 이제 C.4의 경우를 더한다. 변수를 묶지 않는 형태는 T-App처럼 다룬다. T-Case의 각 가지에는 T-Abs의 방법을 한 번씩 쓴다.

:::disclosure
심화 읽기 · 문맥과 치환의 경우 분석

*증명.*

1. *T-Pair, T-Proj1, T-Proj2, T-Inl, T-Inr.* 이 규칙들은 변수를 묶지 않으며, 모든 전제의 문맥은 결론의 문맥과 같다. T-App에서와 똑같이 각 전제에 귀납가정을 적용하고 같은 규칙을 다시 적용한다.
2. *T-Case, 검사 대상 전제.* 결론과 같은 문맥이므로 단계 1처럼 다룬다.
3. *T-Case, 가지 전제.* 이 전제들은 문맥을 $`x_1{:}T_1`과 $`x_2{:}T_2`로 확장한다. $`x_1` 또는 $`x_2`를 매개변수 자리에 두고, 각각을 T-Abs의 전제처럼 다룬다.
4. *이름 바꾸기(보조정리 18.8).* T-Case로 끝나는 유도에서 $`t_1`에 대한 전제의 $`x_1`과 $`t_2`에 대한 전제의 $`x_2`를, 피해야 할 집합 $`V` 밖에 있으면서 유도 어디에도 나타나지 않는 변수로 각각 바꾼다. 이름을 바꾼 전제 안의 어떤 바인더도 바뀐 변수를 묶지 않는다. T-Abs와 T-Case는 문맥에 이미 묶인 변수가 아닌 변수로만 문맥을 확장하기 때문이다.
5. *약화(보조정리 18.9).* 먼저 단계 4로 두 묶인 변수를 새로 추가하는 변수와 다르게 이름을 바꾼 뒤, 귀납가정을 적용한다.
6. *치환(정리 18.11).* 가지의 문맥은 잘 만들어져 있으므로 $`x_1,x_2\notin\mathrm{dom}(\Gamma)\cup\{x\}`이다. 보조정리 18.4에서 $`x_1,x_2\notin\mathrm{FV}(s)`를 얻으므로 이름 바꾸기 없이 정의 20.5를 적용할 수 있다. 순열, 약화, 귀납가정으로부터 $`\Gamma,x_1{:}T_1\vdash[x\mapsto s]t_1:T`와 $`\Gamma,x_2{:}T_2\vdash[x\mapsto s]t_2:T`를 얻는다. $`\Gamma\vdash[x\mapsto s]t_0:T_1+T_2`와 함께 T-Case로 이 경우를 마친다. $`\square`
:::

:::disclosure
Lean 4 형식화 · `subst_preserves_typing` (`pair`, `inl`/`inr`, `case`, `abort` 포함)

```signature
theorem PLBook.Lambda.STLC.subst_preserves_typing
    {Γ : PLBook.Lambda.STLC.Ctx} {S T : PLBook.Lambda.STLC.Ty}
    {t s : PLBook.Lambda.STLC.Tm}
    (ht : PLBook.Lambda.STLC.HasType (S :: Γ) t T)
    (hs : PLBook.Lambda.STLC.HasType Γ s S) :
    PLBook.Lambda.STLC.HasType Γ (t.subst0 s) T
```

`STLC.lean`은 de Bruijn 인덱스로 C.2–C.4 + `Empty` 전체에 대해 `Tm`과 `HasType`을 정의하므로, `case`의 두 가지도 `liftSubst`로 치환을 올리기만 하면 바인더 이름 바꾸기나 새 변수 조건 없이(단계 4–5가 자동으로 해소되어) 증명된다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#subst_preserves_typing)
:::

## 정리
%%%
tag := "ch20-s3-thm"
%%%

*정리 20.10 (곱과 합의 진행과 보존).* 이 장의 타입 있는 언어에서 다음이 성립한다.

* (a) *진행.* 모든 항 $`t`와 타입 $`T`에 대해, $`\vdash t:T`이면 $`t`는 값이거나 $`t\to t'`인 $`t'`가 존재한다.
* (b) *보존.* 모든 $`\Gamma,t,t',T`에 대해, $`\Gamma\vdash t:T`이고 $`t\to t'`이면 $`\Gamma\vdash t':T`이다.

*증명 전략.* [19장](chapter-19/index.html)에서처럼 (a)는 타입 유도에 대한 귀납으로 증명한다. 이때 T-Case의 가지 전제는 비어 있지 않은 문맥을 가지므로, 귀납 성질을 모든 문맥으로 일반화하되 문맥이 비었다는 조건을 붙인다. (b)는 평가 유도에 대한 귀납으로 증명한다. 부분항의 타입에서 귀납가정을 쓸 수 있도록 $`\Gamma`와 $`T`를 귀납 성질 안에서 전칭 양화한다. 진행의 새 경우는 정준형(보조정리 20.8)이 이끌고, 보존의 핵심 경우 E-CaseInl/E-CaseInr은 역전(보조정리 20.6)과 치환(보조정리 20.9)이 이끈다.

두 절반은 서로 다른 역할을 하며, 아래 표에 정리한다(17장과 19장의 진행 vs 보존 대조표를 여기서 확장한다).

:::table +header
*
  * 관점
  * 진행(정리 20.10(a))
  * 보존(정리 20.10(b))
*
  * 전제
  * $`\vdash t:T` (닫힌 항, 빈 문맥)
  * $`\Gamma\vdash t:T`이고 $`t\to t'`
*
  * 결론
  * $`t`는 값이거나 $`\exists t'.\,t\to t'`
  * $`\Gamma\vdash t':T` (같은 타입)
*
  * 귀납 대상
  * 타입 유도 $`D`
  * 평가 유도 $`E`
*
  * 새 경우의 핵심 보조정리
  * 정준형(보조정리 20.8)
  * 역전(보조정리 20.6) + 치환(보조정리 20.9)
*
  * 막힌 항 배제에서의 역할
  * 타입이 있는 항은 _지금_ 막혀 있지 않다
  * 타입이 매 걸음 유지되므로 진행을 _다시_ 적용할 수 있다
:::

첫 읽기에서는 T-Case에서 E-CaseInl로 이어지는 합의 경우를 따라가자. 진행은 실행할 가지를 찾고, 보존은 그 가지에 주입된 값을 치환한 뒤의 타입을 확인한다. Empty 제거에서는 닫힌 피연산자의 타입이 Empty라면 그 항이 값일 수 없다. 따라서 진행으로 피연산자의 한 걸음을 얻는다. 뒤의 Empty 안전성 증명에서 이 경우를 직접 확인한다.

*(a)의 증명.* 모든 유도 $`D:\Gamma\vdash t:T`에 대해 $`D`에 대한 귀납으로 $`P(D)`를 증명한다. 여기서

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\text{ is a value}\ \vee\ \exists t',\ t\to t'\bigr).`

C.2와 C.3의 경우는 [정리 19.8(a)](chapter-19/index.html#ch19-s3)의 경우와 같되, 이제 보조정리 20.8(c)를 쓴다.

*T-Case.* $`t=\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2`이고, 첫째 전제는 $`D_0:\Gamma\vdash t_0:T_1+T_2`이며 귀납가정은

$$`P(D_0):\quad(\Gamma=\varnothing)\Rightarrow\bigl(t_0\text{ is a value}\ \vee\ \exists t_0',\ t_0\to t_0'\bigr).`

$`\Gamma=\varnothing`이라 가정하자. case 항인 값은 없으므로 걸음을 찾아야 한다.

1. $`t_0\to t_0'`이면 E-Case로 $`t\to\mathsf{case}\ t_0'\ \mathsf{of}\ \cdots`이다.
2. 그렇지 않으면 $`P(D_0)`에 의해 $`t_0`는 값이고, $`D_0`에 보조정리 20.8(b)를 적용하면 값 $`v_1`, $`v_2`에 대해 $`t_0=\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2`이거나 $`t_0=\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2`이다.
3. 그러면 E-CaseInl로 $`t\to[x_1\mapsto v_1]t_1`이고, 또는 E-CaseInr로 $`t\to[x_2\mapsto v_2]t_2`이다.

가지 전제는 비어 있지 않은 문맥 $`\Gamma,x_i{:}T_i`를 가지므로, 그 귀납가정은 공허하게 참이며 쓰이지 않는다.

:::disclosure
심화 읽기 · 나머지 진행의 경우 분석

*T-Proj1.* $`t=t_1.1`, 전제는 $`D_1:\Gamma\vdash t_1:T_{11}\times T_{12}`이다. $`\Gamma=\varnothing`이라 가정하자.

1. $`t_1\to t_1'`이면 E-Proj1로 $`t\to t_1'.1`이다.
2. 그렇지 않으면 $`P(D_1)`에 의해 $`t_1`은 값이다. 보조정리 20.8(a)로 $`t_1=\{v_1,v_2\}`이고, E-PairBeta1로 $`t\to v_1`이다.

T-Proj2는 E-Proj2와 E-PairBeta2로 똑같이 다룬다.

*T-Pair.* $`t=\{t_1,t_2\}`, 전제는 $`D_1,D_2`이다. $`\Gamma=\varnothing`이라 가정하자.

1. $`t_1`이 한 걸음 진행하면 E-Pair1을 적용한다.
2. 그렇지 않으면 $`P(D_1)`에 의해 $`t_1`은 값이다. $`t_2`가 한 걸음 진행하면 E-Pair2를 적용한다.
3. 그렇지 않으면 $`P(D_2)`에 의해 $`t_2`는 값이고, $`\{t_1,t_2\}`는 값이다.

*T-Inl, T-Inr.* $`t=\mathsf{inl}\ t_1\ \mathsf{as}\ T_1+T_2`, 전제는 $`D_1`이다. $`t_1`이 한 걸음 진행하면 E-Inl을 적용한다. 그렇지 않으면 $`P(D_1)`에 의해 $`t_1`은 값이고 $`t`도 값이다. T-Inr도 E-Inr로 마찬가지이다. $`\square`
:::

*(b)의 증명.* 모든 유도 $`E:t\to t'`에 대해 $`E`에 대한 귀납으로 $`Q(E)`를 증명한다. 여기서

$$`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T).`

전제 $`E_i:t_i\to t_i'`를 가진 합동 경우에서 귀납가정은 다음과 같다.

$$`Q(E_i):\quad\forall\Gamma'\,\forall S,\ (\Gamma'\vdash t_i:S)\Rightarrow(\Gamma'\vdash t_i':S).`

*E-CaseInl (핵심 경우).* $`t=\mathsf{case}\ (\mathsf{inl}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2`이고 $`t'=[x_1\mapsto v_0]t_1`이다. 평가 전제가 없으므로 귀납가정도 없다. $`\Gamma,T`를 고정하고 $`D:\Gamma\vdash t:T`를 가정한 뒤, $`x_1,x_2\notin\mathrm{dom}(\Gamma)`가 되도록 묶인 변수의 이름을 바꾼다($`\alpha`-동치 안에서 $`t`와 $`t'`는 바뀌지 않는다). 목표는 $`\Gamma\vdash[x_1\mapsto v_0]t_1:T`이다.

1. $`D`에 보조정리 20.6(d)를 적용하면 다음을 만족하는 $`T_1,T_2`를 얻는다. (i) $`\Gamma\vdash\mathsf{inl}\ v_0\ \mathsf{as}\ T_0:T_1+T_2`, (ii) $`\Gamma,x_1{:}T_1\vdash t_1:T`, (iii) $`\Gamma,x_2{:}T_2\vdash t_2:T`.
2. (i)에 보조정리 20.6(c)를 적용하면 $`T_0=T_1+T_2`이고, $`T_1+T_2=U_1+U_2`와 (iv) $`\Gamma\vdash v_0:U_1`을 만족하는 $`U_1,U_2`를 얻는다.
3. 왼쪽 합항을 비교하면 $`U_1=T_1`이므로, (iv)는 $`\Gamma\vdash v_0:T_1`이 된다.
4. $`x\coloneqq x_1`, $`S\coloneqq T_1`, $`u\coloneqq t_1`, $`s\coloneqq v_0`로 두고 보조정리 20.9를 (ii)와 (iv)에 적용하면 $`\Gamma\vdash[x_1\mapsto v_0]t_1:T`를 얻는다.

결과 타입 $`T`는 전제 (ii)에서 온다. 맞춰야 하는 것은 주입된 값의 타입이며, 단계 2–3은 이를 T-Inl로부터, 평가는 무시하지만 타입 판단은 고정하는 주석을 거쳐 얻는다. 전제 (iii)은 쓰이지 않고, 단계 4는 $`v_0`가 값이라는 사실을 쓰지 않는다. 예 20.1의 걸음 2에서는 $`\Gamma=\varnothing`, $`T_0=\mathsf{Nat}+\mathsf{Bool}`, $`v_0=0`, $`T_1=\mathsf{Nat}`, $`T=\mathsf{Nat}\times\mathsf{Bool}`이며, 단계 4는 보조정리 20.9 위에 보인 오른쪽 유도를 내놓는다.

:::disclosure
심화 읽기 · 나머지 보존의 경우 분석

*E-CaseInr.* 보조정리 20.6(c)의 둘째 부분, 오른쪽 합항, 전제 (iii)을 써서 대칭적으로 증명한다(연습문제 20.2).

*E-PairBeta1.* $`t=\{v_1,v_2\}.1`, $`t'=v_1`이다. 보조정리 20.6(b)로 $`\Gamma\vdash\{v_1,v_2\}:T\times U`인 $`U`를 얻고, 보조정리 20.6(a)로 $`T\times U=T_1\times T_2`와 $`\Gamma\vdash v_1:T_1`을 얻는다. 첫째 성분을 비교하면 $`T_1=T`이다. E-PairBeta2도 마찬가지이다.

*E-Proj1.* 보조정리 20.6(b)로 $`\Gamma\vdash t_1:T\times U`를 얻는다. $`\Gamma'\coloneqq\Gamma`, $`S\coloneqq T\times U`에서 $`Q(E_1)`을 쓰면 $`\Gamma\vdash t_1':T\times U`이고, T-Proj1로 $`\Gamma\vdash t':T`를 얻는다. E-Proj2는 $`U\times T`에서 같은 방식으로 한다.

*E-Pair1, E-Pair2.* 보조정리 20.6(a)로 $`T=T_1\times T_2`와 성분의 타입 판단을 얻는다. $`T_1`에서 $`Q(E_1)`을(각각 $`T_2`에서 $`Q(E_2)`를) 쓰고 T-Pair를 적용한다.

*E-Inl, E-Inr.* 보조정리 20.6(c)로 $`U=T=T_1+T_2`와 $`\Gamma\vdash t_1:T_1`을 얻는다. $`T_1`에서 $`Q(E_1)`을 쓰고 T-Inl을 적용하면 $`\Gamma\vdash t':T`이다. E-Inr은 $`T_2`로 한다.

*E-Case.* E-CaseInl에서처럼 이름을 바꾼다. 보조정리 20.6(d)로 검사 대상과 가지의 타입 판단을 얻고, $`T_1+T_2`에서 $`Q(E_0)`을 쓴 뒤 T-Case로 이 경우를 마친다.

*C.2와 C.3의 규칙.* [정리 19.8(b)](chapter-19/index.html#ch19-s4)와 같다. 다만 E-AppAbs에서는 본체와 인자가 새 형태를 포함할 수 있으므로, 치환 보조정리로 이제 보조정리 20.9를 쓴다. $`\square`
:::

:::disclosure
Lean 4 형식화 · `progress` / `preservation` (곱, 합, `Empty`)

```signature
theorem PLBook.Lambda.STLC.progress
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T) :
    PLBook.Lambda.STLC.Value t ∨ ∃ t', PLBook.Lambda.STLC.Step t t'
```

```signature
theorem PLBook.Lambda.STLC.preservation
    {Γ : PLBook.Lambda.STLC.Ctx} {t t' : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType Γ t T)
    (hstep : PLBook.Lambda.STLC.Step t t') :
    PLBook.Lambda.STLC.HasType Γ t' T
```

`STLC.lean`의 두 정리는 de Bruijn 표현에서 `canonical_prod`, `canonical_sum`, `no_empty_value`, `subst_preserves_typing`을 써서 곱(`pair`/`fst`/`snd`), 합(`inl`/`inr`/`case`), `Empty`(`abort`) 경우를 모두 포함한다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#progress)
:::

*따름정리 20.11 (타입 안전성).* 모든 닫힌 항 $`t`, $`t'`와 타입 $`T`에 대해, $`\vdash t:T`이고 $`t\to^*t'`이면 $`\vdash t':T`이며, $`t'`는 값이거나 $`t'\to t''`인 $`t''`가 존재한다.

*증명.* 걸음 수 $`n`에 대한 귀납으로 증명하며, 귀납 성질은 $`R(n)\coloneqq\forall t\,t',\ (\vdash t:T\wedge t\to^n t')\Rightarrow\ \vdash t':T`이다.

1. $`R(0)`: $`t'=t`이다.
2. $`R(n)\Rightarrow R(n+1)`: $`t\to t_1\to^n t'`이면 정리 20.10(b)로 $`\vdash t_1:T`이고, $`R(n)`으로 $`\vdash t':T`이다.
3. $`\vdash t':T`에 정리 20.10(a)를 적용하면 선언을 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · `safety`

```signature
theorem PLBook.Lambda.STLC.safety
    {t t' : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T)
    (hsteps : PLBook.Lambda.STLC.Steps t t') :
    PLBook.Lambda.STLC.HasType [] t' T ∧
      (PLBook.Lambda.STLC.Value t' ∨ ∃ t'', PLBook.Lambda.STLC.Step t' t'')
```

`STLC.lean`의 단일 `safety` 정리가 C.2–C.4와 `Empty` 전체를 한꺼번에 포괄한다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#safety)
:::

이는 [따름정리 19.10](chapter-19/index.html#ch19-s5)의 논증을 글자 그대로 옮긴 것이며, 정리의 두 절반만을 쓴다.

## 안전성 표, 3행
%%%
tag := "ch20-s3-table"
%%%

[C.8](lambda-card/index.html#lambda-c8)의 형식으로 쓰면, 여기서 증명한 경우들이 안전성 표의 3행을 이룬다.

:::table +header
*
  * 3행 · 곱과 합
  * 항목
*
  * 정준형
  * 곱의 값 $`=\{v_1,v_2\}`; 합의 값 $`=\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2` 또는 $`\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2`
*
  * 진행
  * T-Pair: 값 또는 E-Pair1/E-Pair2 · T-Proj1/2: E-Proj1/2 또는 E-PairBeta1/2 · T-Inl/T-Inr: 값 또는 E-Inl/E-Inr · T-Case: E-Case, E-CaseInl 또는 E-CaseInr
*
  * 보존
  * E-PairBeta1/2: 보조정리 불필요 · E-CaseInl/Inr: 치환(보조정리 20.9) · 합동 규칙: 전제
:::

3행을 더하면 앞 행이 두 곳에서 바뀐다. 1–2행의 정준형은 쌍과 주입을 배제해야 하고(보조정리 20.8(c)), 2행의 E-AppAbs는 보조정리 20.9를 쓴다.

# 명제로서의 타입: 커리–하워드 대응
%%%
tag := "ch20-s4"
%%%

*예 20.12 (논리합 뒤바꾸기).* 임의의 타입 $`T,S`에 대해 다음과 같이 두자.

$$`\mathit{swap}=\lambda z{:}T+S.\ \mathsf{case}\ z\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow\mathsf{inr}\ x\ \mathsf{as}\ S+T\mid\mathsf{inr}\ y\Rightarrow\mathsf{inl}\ y\ \mathsf{as}\ S+T.`

$`T+S`를 “$`T` 또는 $`S`”로 읽자. 그러면 $`\vdash\mathit{swap}:T+S\to S+T`의 유도는 하나의 논증으로 읽힌다.

1. T-Var: $`z{:}T+S\vdash z:T+S`. _$`T` 또는 $`S`라고 가정하자._
2. T-Var, T-Inr: $`z{:}T+S,x{:}T\vdash\mathsf{inr}\ x\ \mathsf{as}\ S+T:S+T`. _$`T`인 경우, $`S` 또는 $`T`라고 결론짓는다._
3. T-Var, T-Inl: $`z{:}T+S,y{:}S\vdash\mathsf{inl}\ y\ \mathsf{as}\ S+T:S+T`. _$`S`인 경우, $`S` 또는 $`T`라고 결론짓는다._
4. 1–3에 T-Case: case 항은 문맥 $`z{:}T+S`에서 타입 $`S+T`를 가진다. _두 경우 모두 $`S` 또는 $`T`가 성립한다._
5. T-Abs: $`\vdash\mathit{swap}:T+S\to S+T`. _남은 가정 없이, $`T` 또는 $`S`이면 $`S` 또는 $`T`이다._ $`\square`

사전을 완성하려면 논리 상수 “거짓”이 필요하다. 지금까지의 언어에는 값이 없는 타입이 없으므로 하나를 더한다([C.4](lambda-card/index.html#lambda-c4)에 수록).

*정의 20.13 (빈 타입 확장).* 타입에 $`\mathsf{Empty}`를, 항에 $`\mathsf{abort}_T\ t`를 더한다. 새 값은 없으며 규칙은 다음과 같다.

$$`\frac{\Gamma\vdash t:\mathsf{Empty}}{\Gamma\vdash\mathsf{abort}_T\ t:T}\;\textsf{T-Abort}\qquad\frac{t\to t'}{\mathsf{abort}_T\ t\to\mathsf{abort}_T\ t'}\;\textsf{E-Abort}`

$`\mathsf{Empty}`의 도입 규칙은 없고, $`\mathsf{abort}`의 계산 규칙도 없다.

*보조정리 20.14 (Empty가 있는 안전성).* 정리 20.10과 따름정리 20.11은 정의 20.13으로 확장한 언어에서도 성립한다. 더욱이 타입 $`\mathsf{Empty}`를 가지는 닫힌 값은 없다.

*증명.*

1. *정준형 없음.* 모든 값 형태는 타입이 $`\mathsf{Empty}`가 아닌 규칙의 결론이다(보조정리 20.8, 단계 2). 따라서 어떤 값 $`v`에 대해서도 $`\vdash v:\mathsf{Empty}`는 성립하지 않는다.
2. *진행, T-Abort.* $`t=\mathsf{abort}_T\ t_1`이고 $`D_1:\varnothing\vdash t_1:\mathsf{Empty}`이다. $`P(D_1)`에 의해 $`t_1`이 한 걸음 진행하거나(그러면 E-Abort를 적용한다) $`t_1`이 값인데, 후자는 단계 1이 배제한다.
3. *보존, E-Abort.* T-Abort를 역전하면 $`\Gamma\vdash t_1:\mathsf{Empty}`이다. $`\mathsf{Empty}`에서 $`Q(E_1)`을 쓰고 T-Abort를 적용하면 $`\Gamma\vdash t':T`이다.
4. *타입 보조정리.* T-Abort는 아무것도 묶지 않으므로, 보조정리 20.9에서 T-Proj1처럼 다룬다. $`\square`

:::disclosure
Lean 4 형식화 · `no_empty_value`

```signature
theorem PLBook.Lambda.STLC.no_empty_value
    {v : PLBook.Lambda.STLC.Tm}
    (hv : PLBook.Lambda.STLC.Value v) :
    ¬ PLBook.Lambda.STLC.HasType [] v PLBook.Lambda.STLC.Ty.empty
```

`no_empty_value`는 모든 값 생성자를 `.empty`와 대조해 배제하며, `STLC.lean`의 `progress`, `preservation`, `safety`는 이미 `abort` 경우를 포함하고 있다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#no_empty_value)
:::

*정의 20.15 (커리–하워드 읽기).* 각 타입을 명제로, 각 문맥을 가정의 목록으로, $`\Gamma\vdash t:T`의 각 유도를 $`\Gamma`로부터 $`T`를 이끄는 자연 연역 증명으로 읽는다. 항 $`t`는 그 증명을 기록한다. 구체적으로는 다음과 같다.

:::table +header
*
  * 타입 시스템
  * 명제 논리
*
  * 타입 $`T`
  * 명제 $`T`
*
  * $`\Gamma\vdash t:T`인 항 $`t`
  * 가정 $`\Gamma`로부터 $`T`의 증명
*
  * 문맥 $`x_1{:}T_1,\dots,x_n{:}T_n`
  * 가정 $`T_1,\dots,T_n`
*
  * 규칙 T-Var
  * 가정 사용
*
  * 함수 타입 $`T_1\to T_2`; T-Abs / T-App
  * 함의 $`T_1\supset T_2`; $`\supset`-도입 / 전건 긍정
*
  * 곱 $`T_1\times T_2`; T-Pair / T-Proj1, T-Proj2
  * 논리곱 $`T_1\wedge T_2`; $`\wedge`-도입 / $`\wedge`-제거
*
  * 합 $`T_1+T_2`; T-Inl, T-Inr / T-Case
  * 논리합 $`T_1\vee T_2`; $`\vee`-도입 / 경우 나누기 증명
*
  * $`\mathsf{Empty}`; 규칙 T-Abort
  * 거짓 $`\bot`; 모순에서 무엇이든(ex falso quodlibet)
*
  * $`\mathsf{Unit}`; $`\mathsf{unit}`
  * 참 $`\top`; 자명한 증명
*
  * 계산 걸음(E-AppAbs, E-PairBeta, E-CaseInl/Inr)
  * 도입 바로 뒤에 오는 제거를 없애기(증명 정규화)
*
  * 보존
  * 정규화는 증명된 명제를 유지한다
:::

부정 $`\neg T`는 $`T\to\mathsf{Empty}`로 읽는다. 계산에도 논리적 읽기가 있다. E-AppAbs는 T-Abs 바로 뒤의 T-App을 없애고, E-PairBeta1/2는 T-Pair 바로 뒤의 사영을 없애며, E-CaseInl/Inr은 주입 바로 뒤의 T-Case를 없앤다. 정리 20.10(b)의 E-CaseInl 경우에서 단계 4는 말 그대로 왼쪽 선택지의 증명을 가정 $`x_1{:}T_1`의 자리에 꽂아 넣는다.

다음 대조표는 엔지니어가 관심을 두는 축을 따라 논리와 계산을 짝짓는다.

:::table +header
*
  * 축
  * 계산으로서의 프로그램 읽기
  * 프로그램으로서의 증명 읽기
*
  * 항이란 무엇인가
  * 실행할 코드
  * 명제가 성립한다는 증거
*
  * 쌍 / 주입
  * 구조체 / 태그 달린 union
  * $`\wedge`의 증명 / 어느 쪽인지 증인을 가진 $`\vee`의 증명
*
  * 합에 대한 case
  * 태그 분기
  * 경우 나누기 증명
*
  * 평가
  * 실행
  * 증명의 우회로 없애기
*
  * $`\mathsf{Empty}`의 원소
  * 도달할 수 없는 코드
  * 거짓의 증명(무모순인 체계에서는 불가능)
:::

# 범위, 반례, 그리고 21장으로의 다리
%%%
tag := "ch20-s5"
%%%

*기본 타입은 논리가 아니다.* $`\lambda z{:}\mathsf{Nat}.\mathsf{true}`는 타입 $`\mathsf{Nat}\to\mathsf{Bool}`을 가진다. 그러나 Nat과 Bool을 임의의 명제로 읽으면 “Nat이면 Bool이다”는 논리 법칙이 아니다. 이 대응은 원소를 가진 상수가 아니라, 타입 변수(예 20.12의 $`T,S`처럼)로부터 $`\to,\times,+,\mathsf{Empty},\mathsf{Unit}`로 지은 타입을 가진 항에 관한 것이다.

*고전 논리가 아니라 직관주의 논리이다.* Peirce 법칙 $`((T\to S)\to T)\to T`는 모든 진리표에서 참이지만, 임의의 $`T,S`에 대해 이 타입의 닫힌 항은 없다. $`T+(T\to\mathsf{Empty})`(배중률)도 마찬가지이다. 이 논리는 직관주의 논리이다. 논리합의 증명은 어느 쪽이 성립하는지 밝혀야 한다.

*전제는 하나하나 중요하다.* T-Case에서 오른쪽 가지 전제를 빼면, 진행은 살아남지만 보존이 깨진다(연습문제 20.3). 주입의 주석을 빼면 안전성은 유지되지만 타입의 유일성을 잃는다(해답 참조).

*안전성은 종료가 아니다.* 정리 20.10은 타입이 있는 항이 결코 막히지 않는다고 말할 뿐, 계산이 끝난다고 말하지 않는다. 이 언어에서는 실제로 모든 항이 종료하지만, 그것은 별개의 정리([30장](chapter-30/index.html))이며 논리적 읽기에 꼭 필요한 바로 그 성질이다. 타입 $`\mathsf{Empty}`를 가진 비종료 항이 있다면 그것은 거짓의 “증명”이 될 것이다.

*다리.* 곱과 합은 모든 데이터 타입의 구성 요소이다. 다만 유한한 것에 한해서이다. 자연수 목록은 “Unit이거나, 자연수와 목록의 쌍”이다. 곧 $`L=\mathsf{Unit}+\mathsf{Nat}\times L`로, 자기 자신으로 정의되는 타입이다. [21장](chapter-21/index.html)에서는 이런 재귀 타입과 고정점 연산자 `fix`를 더해 곱과 합을 대수적 데이터 타입으로 바꾼다. 안전성은 여기와 같은 증명 골격으로 확장된다. 그러나 논리적 읽기는 확장되지 않는다. $`\mathsf{fix}\ (\lambda x{:}\mathsf{Empty}.\,x)`는 타입 $`\mathsf{Empty}`를 가지므로, 일반 재귀가 있으면 모든 타입에 원소가 생기고 커리–하워드 논리는 모순이 된다. 커리–하워드가 정확히 어디서 무너지는지 확인하는 것이 다음 장의 주요 교훈 가운데 하나이다.

# 연습문제
%%%
tag := "ch20-s6"
number := false
%%%

*20.1.* $`\mathsf{case}\ (\mathsf{inr}\ (\mathsf{iszero}\ 0)\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow x\mid\mathsf{inr}\ y\Rightarrow\mathsf{if}\ y\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`을 값까지 계산하라. 각 걸음마다 그 유도에 쓰인 규칙과 도달한 항의 타입을 적어라.

*20.2.* 보존의 E-CaseInr 경우를 E-CaseInl과 같은 방식으로 번호 매긴 네 단계로 써라. T-Case의 어느 전제가 쓰이지 않는가?

*20.3.* T-Case를 오른쪽 가지 전제가 없는 규칙으로 바꾸어라. (a) 새 규칙 아래에서 타입이 있으면서 막힌 항에 도달하는 닫힌 항을 하나 제시하라. (b) 정리 20.10의 어느 부분이, 어느 경우의 어느 단계에서 실패하는가? (c) 다른 부분은 여전히 성립하는가?

*20.4.* 임의의 타입 $`T,S`에 대해 타입 $`T\times S\to S\times T`의 닫힌 항을 제시하고, 그 유도를 논증으로 읽어라.

*20.5.* 타입 $`(T\to\mathsf{Empty})+S\to(T\to S)`와 $`T\to((T\to\mathsf{Empty})\to\mathsf{Empty})`의 닫힌 항을 제시하라. 임의의 $`T`에 대해 타입 $`((T\to\mathsf{Empty})\to\mathsf{Empty})\to T`의 닫힌 항을 쓸 수 없는 이유를 설명하라.

*심화 문제.* 모든 쌍 $`\{t_1,t_2\}`를 값으로 만들고, E-Pair1/E-Pair2를 지우고, 게으른 사영 $`\{t_1,t_2\}.i\to t_i`를 쓰라. 3행을 다시 진술하라. 진행과 보존은 여전히 성립하는가? $`\{0,\mathsf{pred}\ 0\}.1`의 실행을 비교하라.

::::proofExercise
E-CaseInl에 의한 걸음에 대해 보존을 증명하라. 주입된 값이 왼쪽 가지의 바인더가 요구하는 타입을 가지는 이유를 설명하라.

:::disclosure
증명 개요

$`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T)`로 두고 평가 유도 $`E:t\to t'`에 대한 귀납으로 증명한다. E-CaseInl 경우에는 귀납가정이 없다. T-Case를 역전(보조정리 20.6(d))하여 $`T_1+T_2`에서의 검사 대상과 $`x_1{:}T_1` 아래 $`T`에서의 왼쪽 가지를 얻는다. T-Inl을 역전(보조정리 20.6(c))하여 $`T_1+T_2=U_1+U_2`와 $`\Gamma\vdash v_0:U_1`을 얻는다. 왼쪽 합항을 비교해 $`U_1=T_1`을 얻고, 치환 보조정리(보조정리 20.9)를 적용한다. 바인더의 타입과 값의 타입이 일치하는 까닭은 둘 다 주석이 고정한 같은 합 타입에서 읽어 내기 때문이다.
:::
::::

# 세미나 읽기
%%%
tag := "ch20-s7"
number := false
%%%

*정의 · 10분.* T-Inl, T-Case, E-CaseInl, 보조정리 20.9를 칠판에 쓴다. 예 20.1의 네 걸음을 따라가며 각 항의 타입을 말한다. $`\mathit{pick}`의 T-Case 유도를 그린다.

*공동 증명 · 30분.* 칠판에서는 정리 20.10(b)의 E-CaseInl 경우를 증명한다. 미지의 $`T`에서 레덱스의 타입 판단으로 출발해 T-Case를, 이어서 T-Inl을 역전하고, 왼쪽 합항을 비교하고, 보조정리 20.9를 명시적으로 사례화한 뒤, 예 20.1의 걸음 2에서 확인한다. 그다음 연습문제 20.2를 푼다. 나머지 진행·보존 경우는 독학 읽기로 지정한다.

*증명 검토 · 20분.* 진행의 T-Case 경우, 연습문제 20.3과 깨지는 단계, 3행을 검토한다. 마지막 5–7분에는 커리–하워드 표(정의 20.15)를 기억에 의지해 채우고, $`\mathit{swap}`을 경우 나누기 논증으로 읽는다. `fix`가 표를 깨뜨리는 이유([21장](chapter-21/index.html))를 미리 살펴본다.

*진행자 힌트.* 이렇게 묻자. 결과 타입은 어디서 오는가? (T-Case의 전제 (ii).) $`v_0`의 타입은 어디서 오는가? (평가가 무시하는 주석을 거쳐 T-Inl에서.)

# 해답과 더 읽을거리
%%%
tag := "ch20-s8"
number := false
%%%

*20.1.* 세 걸음이다. (1) E-IszeroZero로 $`\mathsf{iszero}\ 0\to\mathsf{true}`이고, E-Inr에 이어 E-Case가 이를 끌어올린다. (2) E-CaseInr로 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0`을 얻는다. (3) E-IfTrue로 $`0`을 얻는다. 모든 항의 타입은 Nat이다. 첫 항의 타입은 T-Zero를 전제로 T-IsZero, 이어서 T-Inr을 적용해 얻은 유도와 $`x{:}\mathsf{Nat}\vdash x:\mathsf{Nat}`, $`y{:}\mathsf{Bool}\vdash\mathsf{if}\ y\ \mathsf{then}\ 0\ \mathsf{else}\ \mathsf{succ}\ 0:\mathsf{Nat}`로부터 T-Case로 얻는다.

*20.2.* $`t=\mathsf{case}\ (\mathsf{inr}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \cdots`, $`t'=[x_2\mapsto v_0]t_2`이다. $`x_1,x_2\notin\mathrm{dom}(\Gamma)`가 되도록 이름을 바꾼다.

1. 보조정리 20.6(d): (i) $`\Gamma\vdash\mathsf{inr}\ v_0\ \mathsf{as}\ T_0:T_1+T_2`, (ii), (iii)은 앞과 같다.
2. 보조정리 20.6(c)의 둘째 부분: $`T_0=T_1+T_2`이고, $`T_1+T_2=U_1+U_2`에 대해 (iv) $`\Gamma\vdash v_0:U_2`이다.
3. 오른쪽 합항: $`U_2=T_2`.
4. $`x\coloneqq x_2`, $`S\coloneqq T_2`, $`u\coloneqq t_2`, $`s\coloneqq v_0`로 두고 보조정리 20.9를 (iii), (iv)에 적용한다.

전제 (ii)는 쓰이지 않는다.

*20.3.* (a) $`\mathsf{case}\ (\mathsf{inr}\ \mathsf{true}\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool})\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow x\mid\mathsf{inr}\ y\Rightarrow\mathsf{succ}\ y`는 새 규칙 아래에서 타입 Nat을 가지며, 막힌 항 $`\mathsf{succ}\ \mathsf{true}`로 한 걸음 진행한다. (b) E-CaseInr 경우에서 보존이 실패한다. 단계 1이 더 이상 (iii)을 내놓지 않으므로, 단계 4에서 치환을 적용할 대상이 없다. (c) 진행은 성립한다. 진행의 T-Case 경우는 첫째 전제만 쓴다.

*20.4.* $`\lambda z{:}T\times S.\{z.2,z.1\}`: $`T\wedge S`를 가정한다. $`\wedge`-제거로 $`S`와 $`T`를 얻는다. $`\wedge`-도입으로 $`S\wedge T`를 얻는다. 가정을 해소한다.

*20.5.* $`\lambda z{:}(T\to\mathsf{Empty})+S.\ \mathsf{case}\ z\ \mathsf{of}\ \mathsf{inl}\ n\Rightarrow\lambda x{:}T.\mathsf{abort}_S\ (n\ x)\mid\mathsf{inr}\ s\Rightarrow\lambda x{:}T.s`와 $`\lambda x{:}T.\lambda k{:}T\to\mathsf{Empty}.\ k\ x`. 이중 부정 제거는 직관주의적으로 증명할 수 없다. 그 타입의 닫힌 항이 있다면, 정규화([30장](chapter-30/index.html))와 정준형에 의해 아무 자료 없이 임의의 $`T`의 값을 만들어 내야 하기 때문이다.

*심화 문제.* 곱의 정준형은 임의의 항에 대한 $`\{t_1,t_2\}`가 된다. T-Pair에 대한 진행은 값을 내놓고, 새 사영 규칙은 역전만 쓴다. 두 성질 모두 성립한다. 조급한 평가: $`\{0,\mathsf{pred}\ 0\}.1\to\{0,0\}.1\to 0`. 게으른 평가: 한 걸음이며 $`\mathsf{pred}\ 0`은 결코 평가되지 않는다. 안전성은 평가 순서가 아니라 각 규칙이 타입 판단과 어떻게 관계하는지를 제약한다([15장](chapter-15/index.html)과 비교하라).

*더 읽을거리 · 주석과 타입의 유일성.* TAPL §11.9는 먼저 주석 없는 합을 제시하며, $`\mathsf{inl}\ t_1`에 모든 $`T_2`에 대해 $`T_1+T_2`를 매긴다. 안전성은 같은 증명으로 성립하지만 타입은 더 이상 유일하지 않다. 주석이 유일성을 되살리므로 검사기가 타입을 계산할 수 있다. 이 때문에 [C.5](lambda-card/index.html#lambda-c5)의 추론 형식에는 합이 빠져 있다.

*더 읽을거리 · 역사.* TAPL §9.4가 이 대응을 제시하고, Philip Wadler, “Propositions as Types”, _Communications of the ACM_ 58(12), 2015가 그 역사를 들려준다. TAPL §11.6은 쌍을, §11.9는 합을 정의하며, §11.10에서는 Empty와 비슷한 변형들을 함께 다룬다. [TAPL 목차.](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

# 출처와 형식화
%%%
tag := "ch20-notes"
number := false
%%%

Benjamin C. Pierce, _Types and Programming Languages_(TAPL): 쌍 §11.6; 주석 달린 합 §11.9; 함수의 진행과 보존 §9.3(정리 20.10은 곱과 합에 대해 같은 꼴이다); 커리–하워드 §9.4. 빈 타입 확장(정의 20.13)은 $`\bot`에 대한 표준 자연 연역 읽기를 따른다. [원전 절](lambda-card/index.html#lambda-sources)

번호 붙은 6개 결과 가운데 5개는 C.2–C.4 + `Empty` 언어 전체를 다루는 [`PLBook.Lambda.STLC`](lean/STLC.html)에서 de Bruijn 인덱스로 기계 검증되었다. 구문 주도 역전(보조정리 20.6)은 `HasType`에 대한 패턴 매칭으로 직접 처리된다.

* *보조정리 20.6 (역전).* TAPL §9.3. 종이 증명만([§20.3](chapter-20/index.html#ch20-s2-inv); `STLC.lean`에서는 패턴 매칭으로 직접 처리).
* *보조정리 20.8 (정준형).* TAPL §9.3. Lean으로 검사됨: [`canonical_prod`](lean/STLC.html#canonical_prod), [`canonical_sum`](lean/STLC.html#canonical_sum) ([§20.4](chapter-20/index.html#ch20-s3)).
* *보조정리 20.9 (타입 보조정리).* TAPL §9.3. Lean으로 검사됨: [`rename_typing`](lean/STLC.html#rename_typing), [`weakening`](lean/STLC.html#weakening), [`subst_preserves_typing`](lean/STLC.html#subst_preserves_typing) ([§20.4](chapter-20/index.html#ch20-s3-subst)).
* *정리 20.10 (진행과 보존).* TAPL §9.3. Lean으로 검사됨: [`progress`](lean/STLC.html#progress), [`preservation`](lean/STLC.html#preservation) ([§20.4](chapter-20/index.html#ch20-s3-thm)).
* *따름정리 20.11 (타입 안전성).* TAPL §8.3/§9.3. Lean으로 검사됨: [`safety`](lean/STLC.html#safety) ([§20.4](chapter-20/index.html#ch20-s3-thm)).
* *보조정리 20.14 (Empty가 있는 안전성).* 표준 확장. Lean으로 검사됨: [`no_empty_value`](lean/STLC.html#no_empty_value), [`progress`](lean/STLC.html#progress), [`preservation`](lean/STLC.html#preservation) ([§20.5](chapter-20/index.html#ch20-s4)).
