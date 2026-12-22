-- English SHA-256: b2a319e1982faaa907157b46e974cd662cfc2dc4d0a4a039e477467e661bee53
-- Terminology SHA-256: 68fb05987ceda6c9b4d14f5f31c1a6a0d259e26efec5ce0d531b060ae9de6475
import PLBook.Disclosure
import PLBook.Lambda.STLC

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "함수의 진행과 보존" =>
%%%
tag := "ch19"
file := "chapter-19"
%%%

:::chapterGuide
*이 장에서.* 2부 · Bool, Nat, Unit을 갖춘 단순 타입 람다 계산(STLC, [C.2](lambda-card/index.html#lambda-c2)–[C.3](lambda-card/index.html#lambda-c3))의 진행, 보존, 타입 안전성.

*17–18장의 한계.* [17장](chapter-17/index.html)은 변수와 함수가 없는 언어에서만 타입 안전성을 증명했고, [18장](chapter-18/index.html)은 약화와 치환 보조정리(정리 18.11)를 평가와 연결하지 않은 채 유도에 대해서만 증명했다.

*이어지는 내용.* [20장](chapter-20/index.html)은 곱·합과 커리–하워드 대응을 안전성 표의 3행으로 덧붙이고, [21장](chapter-21/index.html)은 `fix`와 재귀 타입을 더해 안전성은 유지하면서 종료성을 잃는 전환을 다룬다. `fix`가 없는 강정규화는 [30장](chapter-30/index.html)에서 단항 논리 관계로 증명한다.
:::

C.2 산술과 18장의 C.3 문맥 보조정리에서 출발한다. Bool, Nat, Unit을 갖춘 언어에서 함수 평가의 안전성 증명을 완성한다(2행). 곱과 합, 저장소는 이 증명의 범위 밖이다. 본문에서는 역전으로 전제를 복원해 진행과 보존을 증명한다. Lean 4는 역전을 패턴 매칭으로 처리하고 네 결과 중 세 가지를 de Bruijn 표현으로 검증한다.

*Lean 4* · [STLC.lean](lean/STLC.html) (4개 중 3개 결과: 정준형, 진행과 보존, 타입 안전성을 de Bruijn 표현으로 검증; 구문 주도 역전은 패턴 매칭으로 직접 처리)

# 동기와 손으로 따라가는 실행
%%%
tag := "ch19-s1"
%%%

$`\mathit{inc}=\lambda z{:}\mathsf{Nat}.\mathsf{succ}\ z`라 하자. 항

$$`t_0=((\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.f)\ \mathit{inc})\ (\mathsf{pred}\ (\mathsf{succ}\ 0))`

의 타입은 Nat이다. 이 항은 세 걸음 만에 값 $`\mathsf{succ}\ 0`에 도달하고, 도중에 거치는 모든 항의 타입도 Nat이다. 컴파일러 엔지니어는 타입이 붙은 모든 중간 표현에서 같은 약속을 기대한다. 입력이 타입 검사를 통과하면 어떤 최적화나 평가 단계도 그것을 타입이 맞지 않는 코드로 바꾸지 못하고, 런타임은 실행할 수 없는 명령어를 만나지 않는다. 이 장은 이 현상이 한 예에서만 우연히 일어나는 일이 아님을 증명한다. 타입이 있는 닫힌 항은 값이거나 한 걸음 나아간다. 그리고 한 걸음은 타입을 보존한다.

세 걸음 가운데 마지막 걸음이 까다롭다. 적용 하나가 사라지고, 매개변수 자리에 인자가 들어간 $`\mathit{inc}`의 본체가 나타난다. 새 항의 타입은 이전 타입 유도에서 그대로 읽어 낼 수 없으므로 다시 세워야 한다. 그 재구성을 치환 보조정리([18장 정리 18.11](chapter-18/index.html#ch18-s3))가 맡는다.

## 타입이 있는 언어
%%%
tag := "ch19-s1-lang"
%%%

이 장의 타입이 있는 언어는 세 묶음의 구문으로 이루어진다. [C.2](lambda-card/index.html#lambda-c2)의 불리언과 자연수, 그리고 [C.3](lambda-card/index.html#lambda-c3)의 함수와 Unit이다. 여기서 필요한 부분을 번호 붙은 정의로 모아 둔다.

*정의 19.1 (값).* *값*은 다음 가운데 하나이다.

* $`\mathsf{true}`;
* $`\mathsf{false}`;
* 수 값 $`nv` ($`0` 또는 $`\mathsf{succ}\ nv`);
* 람다 추상 $`\lambda x{:}T.t`;
* $`\mathsf{unit}`.

*정의 19.2 (함수와 Unit의 타입 규칙).* 타입 판단 $`\Gamma\vdash t:T`는 C.2의 규칙(T-True, T-False, T-If, T-Zero, T-Succ, T-Pred, T-IsZero)과 다음 규칙들로 정의한다.

$$`\frac{x{:}T\in\Gamma}{\Gamma\vdash x:T}\;\textsf{T-Var}\qquad\frac{\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\lambda x{:}T_1.t_2:T_1\to T_2}\;\textsf{T-Abs}\qquad\frac{\Gamma\vdash t_1:T_{11}\to T_{12}\quad\Gamma\vdash t_2:T_{11}}{\Gamma\vdash t_1\,t_2:T_{12}}\;\textsf{T-App}\qquad\frac{}{\Gamma\vdash\mathsf{unit}:\mathsf{Unit}}\;\textsf{T-Unit}`

타입 $`T_1\to T_2`의 함수는 타입 $`T_1`, 곧 _정의역_ 의 인자를 받는다. 그 함수가 돌려주는 결과의 타입은 $`T_2`, 곧 _공역_ 이다. 타입인 이 정의역을 문맥에 묶인 변수들의 집합 $`\mathrm{dom}(\Gamma)`와 혼동하지 말라. 타입은 구문 트리이므로 다음 두 사실이 성립한다.

* $`T_1\to T_2=S_1\to S_2`는 $`T_1=S_1`이고 $`T_2=S_2`일 때에만 성립한다.
* 함수 타입은 결코 Bool, Nat, Unit이 아니다.

*정의 19.3 (적용에 대한 값 호출 평가).* 한 걸음 관계 $`t\to t'`는 C.2의 규칙과 다음 규칙들로 이루어진다.

$$`\frac{t_1\to t_1'}{t_1\,t_2\to t_1'\,t_2}\;\textsf{E-App1}\qquad\frac{t_2\to t_2'}{v_1\,t_2\to v_1\,t_2'}\;\textsf{E-App2}\qquad\frac{}{(\lambda x{:}T_{11}.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}`

이 규칙의 세 가지 특징이 뒤에서 중요하다.

1. 피연산자는 연산자가 값이 된 뒤에야 평가한다.
2. 레덱스는 피연산자가 값일 때에만 축약한다.
3. T-Abs는 본체에 타입을 주지만, 람다 추상 안으로 들어가 걸음을 내딛는 규칙은 없다.

이것이 [15장](chapter-15/index.html)의 값 호출 전략이다. 치환 $`[x\mapsto v]t`는 [14장](chapter-14/index.html)의 포획 회피 치환이다.

*예 19.4 (세 걸음 실행).* $`t_0`를 카드의 괄호 생략 규약에 따라 읽자. 그 실행은 다음과 같다.

1. E-App1에 의해 $`t_0\to\mathit{inc}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))`. $`\mathit{inc}`가 값이므로 전제 $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.f)\ \mathit{inc}\to[f\mapsto\mathit{inc}]f=\mathit{inc}`는 E-AppAbs의 한 사례이다.
2. 연산자 $`\mathit{inc}`가 값이므로 E-App2에 의해 $`\mathit{inc}\ (\mathsf{pred}\ (\mathsf{succ}\ 0))\to\mathit{inc}\ 0`. 전제 $`\mathsf{pred}\ (\mathsf{succ}\ 0)\to 0`는 E-PredSucc의 한 사례이다.
3. E-AppAbs에 의해 $`\mathit{inc}\ 0\to[z\mapsto 0](\mathsf{succ}\ z)=\mathsf{succ}\ 0`.

네 항 모두 빈 문맥에서 타입 Nat을 갖는다. 3단계 전후의 타입 유도를 비교해 보라.

$$`\dfrac{\dfrac{\dfrac{\dfrac{z{:}\mathsf{Nat}\in z{:}\mathsf{Nat}}{z{:}\mathsf{Nat}\vdash z:\mathsf{Nat}}\;\textsf{T-Var}}{z{:}\mathsf{Nat}\vdash\mathsf{succ}\ z:\mathsf{Nat}}\;\textsf{T-Succ}}{\vdash\mathit{inc}:\mathsf{Nat}\to\mathsf{Nat}}\;\textsf{T-Abs}\qquad\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathit{inc}\ 0:\mathsf{Nat}}\;\textsf{T-App}\qquad\qquad\dfrac{\dfrac{}{\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}}{\vdash\mathsf{succ}\ 0:\mathsf{Nat}}\;\textsf{T-Succ}`

오른쪽 유도는 왼쪽 유도의 부분 유도가 아니다. 본체의 유도 $`z{:}\mathsf{Nat}\vdash\mathsf{succ}\ z:\mathsf{Nat}`에서 세 가지 조작으로 얻는다.

* $`z`를 $`0`으로 바꾼다.
* 바인딩 $`z{:}\mathsf{Nat}`를 없앤다.
* T-Var 잎을 $`\vdash 0:\mathsf{Nat}`의 유도로 바꾼다.

치환 보조정리는 모든 본체와 모든 인자에 대해 이 재구성을 수행한다.

*예 19.5 (막힌 항).* 닫힌 항 $`(\mathsf{succ}\ 0)\ 0`은 막혀 있다. 값이 아니고, 적용할 수 있는 규칙도 없다.

* 두 부분항이 모두 값이고 값은 걸음을 내딛지 않으므로([C.8](lambda-card/index.html#lambda-c8)) E-App1과 E-App2는 적용되지 않는다.
* 연산자가 람다 추상이 아니므로 E-AppAbs도 적용되지 않는다.

이 항에는 타입도 없다. 타입 유도가 있다면 T-App으로 끝나야 하므로 연산자가 함수 타입을 가져야 하는데, $`\mathsf{succ}`에 대한 유일한 규칙은 Nat을 준다. 진행은 이런 항을 배제해야 한다. 그러려면 증명의 적용 경우에 한 가지 사실이 필요하다. 함수 타입을 갖는 닫힌 값은 람다 추상이라는 사실이다.

# 역전과 정준형
%%%
tag := "ch19-s2"
%%%

타입이 있는 모든 항에 대한 증명은 특정한 유도 하나를 들여다볼 수 없다. 대신 결론에서 전제를 읽어 낸다. 예 19.4에서 항 $`\mathit{inc}\ 0`은 적용이므로 그 유도의 마지막 규칙은 T-App이어야 한다. 그 규칙의 전제들은 $`\mathit{inc}`에 함수 타입을, $`0`에 그에 맞는 인자 타입을 준다. 다시 람다 추상 $`\mathit{inc}`는 T-Abs로 타입을 받으며, 그 전제는 $`z{:}\mathsf{Nat}` 아래에서 본체에 타입을 준다.

*보조정리 19.6 (함수에 대한 역전).* 모든 문맥 $`\Gamma`와 모든 타입 $`T`에 대해 다음이 성립한다.

* (a) $`\Gamma\vdash x:T`이면 $`x{:}T\in\Gamma`이다.
* (b) $`\Gamma\vdash\lambda x{:}T_1.t_2:T`이고 $`x\notin\mathrm{dom}(\Gamma)`이면, $`T=T_1\to T_2`이고 $`\Gamma,x{:}T_1\vdash t_2:T_2`인 타입 $`T_2`가 존재한다.
* (c) $`\Gamma\vdash t_1\,t_2:T`이면, $`\Gamma\vdash t_1:U\to T`이고 $`\Gamma\vdash t_2:U`인 타입 $`U`가 존재한다.
* (d) $`\Gamma\vdash\mathsf{unit}:T`이면 $`T=\mathsf{Unit}`이다.

*증명 전략.* 정의 19.2의 타입 체계는 구문 주도적이다. 각 항의 꼴은 정확히 한 규칙의 결론 꼴이다. 따라서 귀납이 필요 없고, 유도의 마지막 규칙에 대한 경우 나누기로 충분하다.

*증명.*

1. 변수, 람다 추상, 적용, $`\mathsf{unit}`은 C.2–C.3의 규칙 가운데 각각 정확히 한 규칙, 곧 T-Var, T-Abs, T-App, T-Unit의 결론 꼴이다.
2. 따라서 각 판단의 유도는 대응하는 규칙으로 끝난다. 각 주장은 그 규칙의 전제와 결론에서 읽어 낸다.
3. (c)에서 증인 $`U`는 해당 T-App 사례의 타입 $`T_{11}`이다.
4. (b)에서는 C.3의 바인더 규약이 필요하면 매개변수 이름을 바꾸므로, 가정 $`x\notin\mathrm{dom}(\Gamma)`는 일반성을 잃지 않는다. $`\square`

*보조정리 19.7 (정준형).* $`v`를 값이라 하자.

* (a) $`\vdash v:T_1\to T_2`이면, 어떤 변수 $`x`와 항 $`t_2`에 대해 $`v=\lambda x{:}T_1.t_2`이다.
* (b) $`\vdash v:\mathsf{Unit}`이면 $`v=\mathsf{unit}`이다.
* (c) $`\vdash v:\mathsf{Bool}`이면 $`v=\mathsf{true}` 또는 $`v=\mathsf{false}`이다. $`\vdash v:\mathsf{Nat}`이면 $`v`는 수 값이다.

*증명 전략.* 정의 19.1의 다섯 가지 값 꼴로 나눈다. 각 꼴에 대해 그 꼴의 유일한 규칙이 부여하는 타입을 정한다. 그런 다음 서로 다른 타입 생성자는 결코 같지 않다는 사실을 쓴다.

*증명.*

1. 정의 19.1에 의해 $`v`는 $`\mathsf{true}`, $`\mathsf{false}`, 수 값, 람다 추상, $`\mathsf{unit}` 가운데 하나이다.
2. 이 꼴들 각각의 유도는 차례로 T-True, T-False, T-Zero 또는 T-Succ, T-Abs, T-Unit으로 끝난다.
3. 이 규칙들은 차례로 Bool, Bool, Nat, 함수 타입, Unit을 부여한다. 이 타입들은 서로 다르다.
4. (a): 타입 $`T_1\to T_2`의 값은 람다 추상 $`\lambda x{:}T_1'.t_2`이어야 한다. 보조정리 19.6(b)에 의해 그 타입은 어떤 $`T_2'`에 대해 $`T_1'\to T_2'`이다. 정의역을 비교하면 $`T_1'=T_1`이다.
5. (b): 타입 Unit의 값은 $`\mathsf{unit}`이어야 한다.
6. (c): 이것은 [17장](chapter-17/index.html#ch17-s2)의 정준형 보조정리이다. 이제 그 증명은 람다 추상과 $`\mathsf{unit}`도 배제해야 한다. 3단계에 의해 이들은 함수 타입과 Unit을 가지며, 결코 Bool이나 Nat을 갖지 않는다. $`\square`

:::disclosure
Lean 4 형식화 · `canonical_arrow` / `canonical_unit` / `canonical_bool` / `canonical_nat`

```signature
theorem PLBook.Lambda.STLC.canonical_arrow
    {v : PLBook.Lambda.STLC.Tm} {T₁ T₂ : PLBook.Lambda.STLC.Ty}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v (PLBook.Lambda.STLC.Ty.arrow T₁ T₂)) :
    ∃ t, v = PLBook.Lambda.STLC.Tm.abs T₁ t
```

```signature
theorem PLBook.Lambda.STLC.canonical_unit
    {v : PLBook.Lambda.STLC.Tm}
    (hv : PLBook.Lambda.STLC.Value v)
    (ht : PLBook.Lambda.STLC.HasType [] v PLBook.Lambda.STLC.Ty.unit) :
    v = PLBook.Lambda.STLC.Tm.unit
```

`STLC.lean`은 de Bruijn 인덱스(`Ctx := List Ty`)를 사용하므로 람다 추상은 변수 이름 없이 `.abs T₁ t`로 표현되며, 네 정준형 보조정리(`canonical_arrow`, `canonical_unit`, `canonical_bool`, `canonical_nat`)는 20장에서 더해지는 쌍과 주입까지 함께 배제한다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#canonical_arrow)
:::

# 진행
%%%
tag := "ch19-s3"
%%%

*정리 19.8 (진행과 보존).*

* (a) *진행.* 모든 항 $`t`와 타입 $`T`에 대해, $`\vdash t:T`이면 $`t`는 값이거나 $`t\to t'`인 항 $`t'`가 존재한다.
* (b) *보존.* 모든 문맥 $`\Gamma`, 모든 항 $`t,t'`, 모든 타입 $`T`에 대해, $`\Gamma\vdash t:T`이고 $`t\to t'`이면 $`\Gamma\vdash t':T`이다.

두 부분은 서로 다른 귀납으로 증명하므로, 먼저 그 역할을 비교해 둔다.

:::table +header
*
  * 측면
  * 진행 (19.8a)
  * 보존 (19.8b)
*
  * 전제
  * $`\vdash t:T` (닫힌 항)
  * $`\Gamma\vdash t:T`이고 $`t\to t'`
*
  * 결론
  * $`t`는 값이거나 $`\exists t',\ t\to t'`
  * $`\Gamma\vdash t':T`
*
  * 귀납 대상
  * 타입 유도
  * 평가 유도
*
  * 핵심 보조정리
  * 정준형 (보조정리 19.7)
  * 치환 보조정리 ([18장 정리 18.11](chapter-18/index.html#ch18-s3))
*
  * 막힌 항 배제에서의 역할
  * 현재 항이 막히지 않았다
  * 다음 항이 다시 진행의 적용 범위 안에 있다
*
  * 닫힘 가정 없이 실패하는가?
  * 그렇다: $`x{:}\mathsf{Nat}\to\mathsf{Nat}\vdash x\ 0:\mathsf{Nat}`
  * 아니다: 모든 문맥 $`\Gamma`에서 성립한다
:::

*(a)의 증명 전략.* 진술은 닫힌 항에 관한 것이지만, T-Abs의 전제는 문맥을 $`x{:}T_1`로 확장한다. 그래서 문맥을 $`\varnothing`으로 고정한 귀납은 알맞은 꼴이 되지 않는다. 임의의 문맥으로 일반화하고, 닫힘을 함의의 전제로 덧붙인다. 흥미로운 경우는 T-App이다. 두 부분항이 모두 값이 되면 정준형이 연산자를 람다 추상으로 바꾸어 주고, E-AppAbs가 적용된다.

*(a)의 증명.* 모든 타입 유도 $`D:\Gamma\vdash t:T`에 대해 $`D`에 대한 귀납으로 $`P(D)`를 증명한다. 여기서

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\text{ is a value}\ \vee\ \exists t',\ t\to t'\bigr).`

진술 (a)는 $`\vdash t:T`의 유도 $`D`에 대한 $`P(D)`의 사례이다.

1. *T-Var 경우.* 여기서 $`t=x`이고 $`x{:}T\in\Gamma`이다. 빈 문맥에는 바인딩이 없으므로 $`\Gamma\neq\varnothing`이다. $`P(D)`의 전제가 거짓이므로 $`P(D)`는 공허하게 성립한다.
2. *T-Abs, T-Unit 경우.* 항이 값이다. 람다 추상 본체에 대한 귀납가정은 필요 없으며, 어차피 그 문맥 $`\Gamma,x{:}T_1`은 비어 있지 않다.
3. *T-App 경우.* 여기서 $`t=t_1\,t_2`이고 $`T=T_{12}`이다. 전제는 $`D_1:\Gamma\vdash t_1:T_{11}\to T_{12}`와 $`D_2:\Gamma\vdash t_2:T_{11}`이다. 귀납가정은

$$`\begin{aligned}
P(D_1)&:\quad(\Gamma=\varnothing)\Rightarrow\bigl(t_1\text{ is a value}\ \vee\ \exists t_1',\ t_1\to t_1'\bigr),\\
P(D_2)&:\quad(\Gamma=\varnothing)\Rightarrow\bigl(t_2\text{ is a value}\ \vee\ \exists t_2',\ t_2\to t_2'\bigr).
\end{aligned}`

$`\Gamma=\varnothing`이라 가정하자. 두 전제의 문맥이 같은 $`\Gamma`이므로 두 귀납가정이 모두 적용된다. 세 하위 경우로 나눈다. (i) 어떤 $`t_1'`에 대해 $`t_1\to t_1'`이면 E-App1에 의해 $`t_1\,t_2\to t_1'\,t_2`이다. (ii) 그렇지 않으면 $`P(D_1)`에 의해 $`t_1`은 값이고, 어떤 $`t_2'`에 대해 $`t_2\to t_2'`이면 E-App2에 의해 $`t_1\,t_2\to t_1\,t_2'`이다. (iii) 그렇지 않으면 $`P(D_2)`에 의해 $`t_2`는 값이며, $`D_1`에 보조정리 19.7(a)를 적용해 어떤 $`x`와 $`t_{12}`에 대해 $`t_1=\lambda x{:}T_{11}.t_{12}`를 얻고 E-AppAbs로 $`t_1\,t_2\to[x\mapsto t_2]t_{12}`를 얻는다.

4. *C.2 규칙들의 경우.* 이들은 [17장](chapter-17/index.html#ch17-s3)에서 증명한 1행([C.8](lambda-card/index.html#lambda-c8))의 진행 경우이다. 조건식의 가드, 그리고 $`\mathsf{succ}`, $`\mathsf{pred}`, $`\mathsf{iszero}`의 인자는 같은 문맥 $`\Gamma`에서 타입을 받으므로 그 귀납가정이 적용된다. 이 경우들이 쓰는 정준형은 보조정리 19.7(c)이다. $`\square`

:::disclosure
Lean 4 형식화 · `progress`

```signature
theorem PLBook.Lambda.STLC.progress
    {t : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType [] t T) :
    PLBook.Lambda.STLC.Value t ∨ ∃ t', PLBook.Lambda.STLC.Step t t'
```

Lean 증명은 본문 전략과 똑같이 `ht`에 귀납하기 전에 `hΓ : [] = Γ`로 빈 문맥 `[]`을 임의의 문맥 `Γ`로 일반화하며, de Bruijn 인덱스로 19–20장의 C.2–C.4 + `Empty` 언어 전체를 다룬다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#progress)
:::

결론에 이르는 데 가정 $`\Gamma=\varnothing`을 직접 쓰는 경우는 T-Var 하나뿐이다. 나머지 경우는 이 가정을 문맥이 같은 전제로 넘겨줄 뿐이다. T-App 경우는 이 가정으로 보조정리 19.7도 적용하는데, 이 보조정리는 빈 문맥에 대해서만 진술되어 있다.

이 가정은 뺄 수 없다. T-App으로 성립하는 $`x{:}\mathsf{Nat}\to\mathsf{Nat}\vdash x\ 0:\mathsf{Nat}`을 보라. 항 $`x\ 0`은 값도 아니고 걸음을 내딛지도 못한다. 이 항의 T-App 경우에서 연산자 $`x`에 대한 귀납가정은 전제가 거짓이므로, $`x`가 값인지 걸음을 내딛는지에 대해 아무것도 말해 주지 않는다.

# 보존
%%%
tag := "ch19-s4"
%%%

*(b)의 증명 전략.* 타입 유도가 아니라 평가 유도에 대해 귀납한다. $`t'`의 꼴을 알려 주는 것은 평가 규칙뿐이기 때문이다. 귀납 성질은 $`\Gamma`와 $`T`를 성질 _안에서_ 양화한다. 합동 경우들이 귀납가정을 부분항에 다른 타입, 곧 함수 타입이나 그 정의역에서 적용하므로 이 일반화가 필요하다. 계산 경우 E-AppAbs에는 귀납가정이 전혀 없다. 이 경우에는 역전 두 번, 화살표 타입 사이의 등식, 치환 보조정리가 필요하다.

치환 보조정리([18장 정리 18.11](chapter-18/index.html#ch18-s3))는 다음과 같다. 모든 문맥 $`\Gamma`, 모든 변수 $`x\notin\mathrm{dom}(\Gamma)`, 모든 항 $`u,s`, 모든 타입 $`S,T`에 대해

$$`\text{if}\quad\Gamma,x{:}S\vdash u:T\quad\text{and}\quad\Gamma\vdash s:S,\quad\text{then}\quad\Gamma\vdash[x\mapsto s]u:T.`

*(b)의 증명.* 모든 평가 유도 $`E:t\to t'`에 대해 $`E`에 대한 귀납으로 $`Q(E)`를 증명한다. 여기서

$$`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T).`

1. *E-AppAbs 경우.* 여기서 $`t=(\lambda x{:}T_{11}.t_{12})\,v_2`이고 $`t'=[x\mapsto v_2]t_{12}`이다. 이 규칙에는 평가 전제가 없으므로 귀납가정도 없다. $`\Gamma`와 $`T`를 고정하고 $`D:\Gamma\vdash(\lambda x{:}T_{11}.t_{12})\,v_2:T`라 가정하자. 필요하면 $`x\notin\mathrm{dom}(\Gamma)`가 되도록 $`x`의 이름을 바꾼다. $`\alpha`-동치를 법으로 보면 이 이름 바꾸기는 $`t`도 $`t'`도 바꾸지 않는다. 보여야 할 것은 $`\Gamma\vdash[x\mapsto v_2]t_{12}:T`이다. (i) $`D`에 보조정리 19.6(c)를 적용하면 $`\Gamma\vdash\lambda x{:}T_{11}.t_{12}:U\to T`와 $`\Gamma\vdash v_2:U`인 타입 $`U`를 얻는다. (ii) 보조정리 19.6(b)를 적용하면 $`U\to T=T_{11}\to T_{12}`와 $`\Gamma,x{:}T_{11}\vdash t_{12}:T_{12}`인 타입 $`T_{12}`를 얻는다. (iii) 정의역과 공역을 비교하면 $`U=T_{11}`이고 $`T=T_{12}`이므로 $`\Gamma\vdash v_2:T_{11}`과 $`\Gamma,x{:}T_{11}\vdash t_{12}:T`를 얻는다. (iv) 정리 18.11을 $`S\coloneqq T_{11}`, $`u\coloneqq t_{12}`, $`s\coloneqq v_2`로 적용하면 $`\Gamma\vdash[x\mapsto v_2]t_{12}:T`를 얻는다.
2. *E-App1 경우.* 여기서 $`t=t_1\,t_2`, $`t'=t_1'\,t_2`이고, 전제는 $`E_1:t_1\to t_1'`이며 귀납가정은

$$`Q(E_1):\quad\forall\Gamma'\,\forall S,\ (\Gamma'\vdash t_1:S)\Rightarrow(\Gamma'\vdash t_1':S).`

$`\Gamma`와 $`T`를 고정하고 $`\Gamma\vdash t_1\,t_2:T`라 가정하자. 보조정리 19.6(c)에서 $`\Gamma\vdash t_1:U\to T`이고 $`\Gamma\vdash t_2:U`인 $`U`를 얻는다. $`Q(E_1)`을 $`\Gamma'\coloneqq\Gamma`, $`S\coloneqq U\to T`로 적용하면 $`\Gamma\vdash t_1':U\to T`를 얻고, T-App에서 $`\Gamma\vdash t_1'\,t_2:T`를 얻는다.

3. *E-App2 경우.* 이 경우는 귀납가정을 정의역 $`U`에서 적용한다는 점만 빼면 E-App1과 같다(연습문제 19.2).
4. *C.2 규칙들의 경우.* 이들은 [17장](chapter-17/index.html#ch17-s3)에서 증명한 1행([C.8](lambda-card/index.html#lambda-c8))의 보존 경우이다. C.2의 어떤 타입 규칙도 문맥을 들여다보지 않으므로 임의의 $`\Gamma`는 그대로 전달된다. $`\square`

:::disclosure
Lean 4 형식화 · `preservation`

```signature
theorem PLBook.Lambda.STLC.preservation
    {Γ : PLBook.Lambda.STLC.Ctx} {t t' : PLBook.Lambda.STLC.Tm} {T : PLBook.Lambda.STLC.Ty}
    (ht : PLBook.Lambda.STLC.HasType Γ t T)
    (hstep : PLBook.Lambda.STLC.Step t t') :
    PLBook.Lambda.STLC.HasType Γ t' T
```

`STLC.lean`에서 증명은 `generalizing Γ T`를 붙여 `hstep : Step t t'`에 대해 귀납하며, `appAbs` 경우에서는 두 번의 `cases`로 `T-App`과 `T-Abs`를 역전한 뒤 `subst_preserves_typing`으로 마무리한다. de Bruijn 인덱스를 쓰므로 알파 이름 바꾸기가 필요 없다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#preservation)
:::

역전은 본체 $`t_{12}`에만, 그것도 추가 바인딩 $`x{:}T_{11}` 아래에서만 타입을 준다. 그러므로 결과의 타입은 $`D`의 부분 유도가 아니라 치환 보조정리에서 나온다. 또한 하위 단계 (iv)는 $`v_2`가 값이라는 사실을 쓰지 않는다는 점에 주목하라. E-AppAbs가 값을 요구하는 것은 레덱스를 _언제_ 축약할지 정하기 위해서일 뿐이다. 치환 보조정리는 타입만 맞으면 어떤 항이든 받아들인다.

*예 19.9 (함수를 만들어 내는 레덱스에서의 보존).* 예 19.4의 3단계에서 E-AppAbs 경우는 $`\Gamma=\varnothing`, $`T_{11}=\mathsf{Nat}`, $`t_{12}=\mathsf{succ}\ z`, $`v_2=0`으로 읽힌다. 축약의 결과는 레덱스보다 클 수도 있고, 새 레덱스를 담을 수도 있다.

$$`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda y{:}\mathsf{Nat}.f\ y)\ \mathit{inc}\to\lambda y{:}\mathsf{Nat}.\mathit{inc}\ y.`

여기서 $`T_{11}=\mathsf{Nat}\to\mathsf{Nat}`, $`t_{12}=\lambda y{:}\mathsf{Nat}.f\ y`, $`v_2=\mathit{inc}`이다.

* 하위 단계 (ii)–(iii)에서 $`f{:}\mathsf{Nat}\to\mathsf{Nat}\vdash\lambda y{:}\mathsf{Nat}.f\ y:\mathsf{Nat}\to\mathsf{Nat}`와 $`T=\mathsf{Nat}\to\mathsf{Nat}`를 얻는다.
* 하위 단계 (iv)에서 $`\vdash\lambda y{:}\mathsf{Nat}.\mathit{inc}\ y:\mathsf{Nat}\to\mathsf{Nat}`를 얻는다.

결과는 본체에 레덱스 $`\mathit{inc}\ y`를 담은 값이다. 치환 보조정리의 증명 안에서, 바인더 $`y` 아래로 들어가는 단계는 약화([18장 보조정리 18.9](chapter-18/index.html#ch18-s2))를 써서 문맥 $`y{:}\mathsf{Nat}`에서 $`\mathit{inc}`에 타입을 준다.

# 타입 안전성과 안전성 표
%%%
tag := "ch19-s5"
%%%

*따름정리 19.10 (타입 안전성).* 모든 항 $`t,t'`와 모든 타입 $`T`에 대해, $`\vdash t:T`이고 $`t\to^*t'`이면 $`\vdash t':T`이고, $`t'`는 값이거나 $`t'\to t''`인 $`t''`가 존재한다.

*증명 전략.* 이제 걸음 관계를 반복하므로 걸음 수 $`n`에 대해 귀납한다. 각 걸음에 보존을 적용해 같은 타입을 유지한다. 진행은 마지막 항에 한 번만 적용한다.

*증명.* $`T`를 고정한다. $`n\in\mathbb{N}`에 대한 귀납으로 다음 명제를 증명한다.

$$`R(n)\coloneqq\forall t\,\forall t',\ \bigl(\vdash t:T\ \wedge\ t\to^n t'\bigr)\Rightarrow\ \vdash t':T.`

1. *기저 경우.* $`t\to^0 t'`는 $`t'=t`를 뜻하므로 $`R(0)`이 성립한다.
2. *귀납 단계.* $`R(n)`을 가정하자. $`\vdash t:T`이고 $`t\to t_1\to^n t'`라 하자. 정리 19.8(b)를 $`\Gamma=\varnothing`으로 적용하면 $`\vdash t_1:T`이다. 그러면 $`R(n)`에서 $`\vdash t':T`를 얻는다. 따라서 $`R(n+1)`이 성립한다.
3. *결론.* 정의에 의해 $`t\to^*t'`는 어떤 $`n`에 대해 $`t\to^n t'`임을 뜻한다. 1–2단계에 의해 $`\vdash t':T`이다. 정리 19.8(a)를 $`\vdash t':T`에 적용하면 마지막 주장을 얻는다. $`\square`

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

`preservation_steps`가 `Steps t t'`를 따라 타입 판단을 전파하고, `t'`에서 `progress`로 마무리한다. [STLC.lean에서 전체 증명 보기](lean/STLC.html#safety)
:::

이 증명은 정리 19.8의 두 부분만 쓴다. 따라서 안전성 표의 이후 각 행은 자기 몫의 진행·보존 경우만 갖추면 된다. 이 장에서 증명한 경우들이 안전성 표([C.8](lambda-card/index.html#lambda-c8), [17장 §17.5](chapter-17/index.html#ch17-s4)에서 시작)의 2행을 이룬다.

*2행 · 함수와 Unit · 19장.*

* *정준형.* 타입 $`T_1\to T_2`의 값은 람다 추상 $`\lambda x{:}T_1.t_2`이고, 타입 Unit의 값은 $`\mathsf{unit}`이다.
* *진행.* T-Var: $`\vdash x:T`의 유도는 존재하지 않는다. T-Abs, T-Unit: 항이 값이다. T-App: 항이 E-App1, E-App2, E-AppAbs 가운데 하나로 걸음을 내딛는다.
* *보존.* E-AppAbs: 치환 보조정리([정리 18.11](chapter-18/index.html#ch18-s3))로. E-App1, E-App2: 전제에 대한 귀납가정과 보조정리 19.6(c), T-App으로.

2행을 더하면 1행이 두 곳에서 바뀐다.

1. Bool과 Nat의 정준형은 이제 새 값 $`\lambda x{:}T_1.t_2`와 $`\mathsf{unit}`을 배제해야 한다.
2. 1행의 보존 경우들은 이제 임의의 문맥 $`\Gamma`에서 읽는다.

# 범위, 반례, 다음 장으로의 다리
%%%
tag := "ch19-s6"
%%%

정리 19.8은 여러 방향에서 빈틈이 없다. 아래 각 항목은 가정 하나나 경계 하나를 짚고, 그것이 없으면 어떻게 되는지 보인다.

* *진행에는 닫힘이 필수이다.* 열린 항 $`x\ 0`이 이를 보여 준다(§19.3 끝).
* *정준형이 하중을 받치는 보조정리이다.* $`\Gamma\vdash\mathsf{bad}:\mathsf{Nat}\to\mathsf{Nat}`이고 평가 규칙이 없는 상수 값 $`\mathsf{bad}`를 더한다고 하자. 그러면 닫힌 항 $`\mathsf{bad}\ 0`은 타입이 있으면서 막혀 있다(연습문제 19.4). 보조정리 19.7(a)가 깨지고, 그와 함께 T-App 진행 증명의 하위 경우 (iii)도 깨진다.
* *안전성은 종료성이 아니다.* $`\mathsf{loop}:\mathsf{Unit}`과 규칙 $`\mathsf{loop}\to\mathsf{loop}`를 더한다고 하자. 진행과 보존은 여전히 성립하지만, $`(\lambda u{:}\mathsf{Unit}.\mathsf{unit})\ \mathsf{loop}`는 결코 값에 이르지 않는다(심화 문제). 두 정리 어느 것도 걸음 수를 제한하지 않는다.
* *타입 판단은 보수적이다.* 항 $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.0)\ (\lambda z{:}\mathsf{Nat}.z\ 0)`은 $`0`으로 나아가고 결코 막히지 않지만, 타입이 없다. 타입 판단은 평가가 결코 닿지 않는 본체 $`z\ 0`까지 검사한다. 따라서 막히지 않는 실행은 항에 타입을 줄 수 있다는 증거가 되지 못한다.

이 한계들이 다음 장들의 무대를 마련한다.

* [20장](chapter-20/index.html)은 곱과 합을 더한다. 새 타입 생성자는 저마다 자기 정준형 조항과 자기 경우만을 안전성 표의 새 행으로 갖추면 된다. 이어서 이 장의 규칙을 _명제로서의 타입_으로 읽으면 커리–하워드 대응이 나온다.
* [21장](chapter-21/index.html)은 타입이 있는 `fix`를 더한다. 그러면 `loop` 현상을 언어 안에서 표현할 수 있게 된다. 새 보존 경우 하나만 더하면 안전성은 살아남지만, 종료성은 잃는다.
* 이 장의 순수 언어에서는 타입이 있는 모든 닫힌 항이 _실제로_ 값으로 평가된다. 함수에 대한 귀납가정이 그 함수의 적용에 대해 아무것도 말하지 않으므로, 타입 판단에 대한 단순 귀납으로는 이를 증명할 수 없다. [30장](chapter-30/index.html)은 이 강정규화 정리를 증명하려고 단항 논리 관계를 도입한다.

# 연습문제
%%%
tag := "ch19-ex"
number := false
%%%

*19.1.* $`\vdash(\lambda f{:}\mathsf{Unit}\to\mathsf{Unit}.f\ \mathsf{unit})\ (\lambda z{:}\mathsf{Unit}.z):\mathsf{Unit}`을 유도하라. 이어서 그 두 걸음을 제시하고, 각 걸음에 쓴 규칙과 각 항의 타입을 밝혀라.

*19.2.* 보존의 E-App2 경우를 E-App1 경우의 형식으로 써라. 귀납가정은 어느 타입에서 적용되는가? 이 증명은 $`v_1`이 값이라는 사실을 쓰는가?

*19.3.* $`x{:}\mathsf{Nat}\vdash(\lambda y{:}\mathsf{Nat}.y)\ (\mathsf{succ}\ x):\mathsf{Nat}`을 보여라. 이어서 이 항이 값도 아니고 걸음을 내딛지도 못함을 보여라. $`P(D)`가 $`\Gamma=\varnothing`을 가정하지 않는다면 정리 19.8(a) 증명의 어느 경우가 실패하는가?

*19.4.* 모든 $`\Gamma`에 대해 $`\Gamma\vdash\mathsf{bad}:\mathsf{Nat}\to\mathsf{Nat}`이고 평가 규칙이 없는 상수 값 $`\mathsf{bad}`를 더하라. 번호 붙은 결과 가운데 어느 것이 거짓이 되는가? 타입이 있으면서 막힌 닫힌 항을 하나 제시하라.

*심화 문제.* 값이 아니고, 모든 $`\Gamma`에 대해 $`\Gamma\vdash\mathsf{loop}:\mathsf{Unit}`이며 규칙 $`\mathsf{loop}\to\mathsf{loop}`를 갖는 상수 $`\mathsf{loop}`를 더하라. 진행과 보존이 여전히 성립함을 확인하라. 평가가 결코 값에 이르지 않는, 타입이 있는 닫힌 적용을 하나 제시하라.

::::proofExercise
E-AppAbs에 의한 걸음에 대해 보존을 증명하라. 먼저 본체와 인자의 타입을 복원하라. 그런 다음 치환 결과에 타입을 주어라.

:::disclosure
증명 개요

진행: 타입 유도 $`D:\Gamma\vdash t:T`에 대한 귀납으로, $`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\text{ is a value}\vee\exists t',\ t\to t'\bigr)`를 증명한다. T-App 경우는 보조정리 19.7을 쓴다.

보존: 평가 유도 $`E:t\to t'`에 대한 귀납으로, $`Q(E)\coloneqq\forall\Gamma\,\forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T)`를 증명한다. 합동 경우들은 귀납가정을 함수 타입이나 그 정의역에서 적용한다. E-AppAbs 경우는 역전 두 번, $`\to`의 단사성, 치환 보조정리를 쓴다.
:::
::::

# 세미나 읽기
%%%
tag := "ch19-seminar"
number := false
%%%

*정의 · 10분.* T-Abs, T-App, E-AppAbs와 치환 보조정리([18장 정리 18.11](chapter-18/index.html#ch18-s3))를 칠판에 적는다. 예 19.4의 두 유도를 그린다.

*공동 증명 · 30분.* 칠판에서 다룰 경우는 이것이다. 미지의 타입 $`T`에서 레덱스 $`(\lambda x{:}T_{11}.t_{12})\,v_2`의 타입 유도로 시작한다. 그런 다음

1. 역전을 두 번 한다.
2. $`U`를 $`T_{11}`과, $`T_{12}`를 $`T`와 같다고 놓는다.
3. 치환 보조정리를 명시적으로 사례화한다.

마지막으로 이 경우를 예 19.9에서 확인한다.

*증명 검토 · 20분.* 진행의 T-App 경우를 증명한다. 이어서 연습문제 19.4의 상수를 더하고 어느 하위 경우가 실패하는지 보인다.

*독학.* 진행의 나머지 경우, 보존의 E-App1/E-App2 경우, 따름정리 19.10을 읽는다.

*진행자 힌트.* 치환된 본체에 타입을 주는 결과가 무엇인지 모임에 물어보라. 역전은 원래 본체에만, 그것도 $`x{:}T_{11}` 아래에서만 타입을 준다.

# 해답과 더 읽을거리
%%%
tag := "ch19-sol"
number := false
%%%

*19.1.* 연산자:

* T-Var와 T-Unit을 T-App으로 결합하면 $`f{:}\mathsf{Unit}\to\mathsf{Unit}\vdash f\ \mathsf{unit}:\mathsf{Unit}`을 얻는다.
* 이어서 T-Abs가 연산자에 타입 $`(\mathsf{Unit}\to\mathsf{Unit})\to\mathsf{Unit}`을 준다.

피연산자: T-Var와 T-Abs에서 $`\vdash\lambda z{:}\mathsf{Unit}.z:\mathsf{Unit}\to\mathsf{Unit}`을 얻는다. T-App이 전체 항에 타입 Unit을 준다.

실행:

1. 첫 걸음은 E-AppAbs로 $`(\lambda z{:}\mathsf{Unit}.z)\ \mathsf{unit}`에 이르며, 그 타입은 Unit이다.
2. 둘째 걸음은 E-AppAbs로 $`\mathsf{unit}`에 이르며, 그 타입은 Unit이다. 보조정리 19.7(b)가 요구하는 대로 최종 값은 $`\mathsf{unit}`이다.

*19.2.* 여기서 $`t=v_1\,t_2`, $`t'=v_1\,t_2'`이고, 전제는 $`E_2:t_2\to t_2'`이다. 귀납가정은 $`Q(E_2):\forall\Gamma'\,\forall S,\ (\Gamma'\vdash t_2:S)\Rightarrow(\Gamma'\vdash t_2':S)`이다.

1. $`\Gamma`와 $`T`를 고정하고 $`\Gamma\vdash v_1\,t_2:T`라 가정한다.
2. 보조정리 19.6(c)에서 $`\Gamma\vdash v_1:U\to T`이고 $`\Gamma\vdash t_2:U`인 $`U`를 얻는다.
3. $`Q(E_2)`를 $`\Gamma'\coloneqq\Gamma`와 정의역 $`S\coloneqq U`로 적용한다. 그러면 $`\Gamma\vdash t_2':U`를 얻는다.
4. T-App에서 $`\Gamma\vdash v_1\,t_2':T`를 얻는다.

$`v_1`이 값이라는 사실은 쓰지 않는다.

*19.3.* 문맥 $`x{:}\mathsf{Nat}`에서 연산자 $`\lambda y{:}\mathsf{Nat}.y`의 타입은 $`\mathsf{Nat}\to\mathsf{Nat}`이고 피연산자 $`\mathsf{succ}\ x`의 타입은 Nat이므로, 적용의 타입은 Nat이다. 이 항은 적용이므로 값이 아니다. 또한 걸음을 내딛지 못한다.

* 연산자가 값이어서 걸음을 내딛지 못하므로 E-App1은 실패한다.
* E-App2는 $`\mathsf{succ}\ x`의 걸음이 필요하다. E-Succ에 의해 그것은 $`x`의 걸음을 요구하는데, 변수를 걸음 내딛게 하는 규칙은 없다.
* $`\mathsf{succ}\ x`가 값이 아니므로 E-AppAbs는 실패한다.

가정 $`\Gamma=\varnothing`이 없으면 T-Var 경우가 실패한다. $`x`는 값도 아니고 걸음을 내딛지도 못하기 때문이다. 이 항에서는 T-App 경우의 하위 경우 (ii)를 거쳐 T-Succ 경우를 지나 그 경우에 도달한다.

*19.4.* 보조정리 19.7(a)가 거짓이 되고, 그와 함께 T-App 진행 증명의 하위 경우 (iii)도 거짓이 된다. 항 $`\mathsf{bad}\ 0`은 타입 Nat을 갖지만 막혀 있다. 평가 규칙을 더하지 않았으므로 보존은 영향을 받지 않는다.

*심화 문제.*

* *보존*에는 $`\mathsf{loop}\to\mathsf{loop}` 경우가 더해진다. 도착 항이 같은 항이므로 타입 유도를 그대로 다시 쓴다.
* *진행*에는 새 타입 규칙의 경우가 더해지며, 이 경우는 걸음 $`\mathsf{loop}\to\mathsf{loop}`를 내놓는다.
* *비종료.* $`(\lambda u{:}\mathsf{Unit}.\mathsf{unit})\ \mathsf{loop}`를 택하라. 이 항의 유일한 걸음은 E-App2에 의한 것이며 같은 항으로 돌아온다. $`n`에 대한 귀납으로, 이 항의 모든 $`n`걸음 결과는 이 항 자신이고 값이 아니다.

*더 읽을거리.*

* *열린 항의 닫힌 사례.* 진행은 타입이 있는 열린 항의 닫힌 사례에 대해서도 진술할 수 있다. 그런 진술에는 각 자유 변수 자리에 넣을, 그 변수 타입의 닫힌 값이 필요하다.
* *원전.* TAPL §9.3은 불리언을 갖춘 함수에 대해 이 정리들을 증명한다. TAPL §11.2는 Unit을 더한다. TAPL §12.1은 정규화를 증명하며, [30장](chapter-30/index.html)에서 이를 전개한다.

# 출처와 형식화
%%%
tag := "ch19-notes"
number := false
%%%

Benjamin C. Pierce, _Types and Programming Languages_ (TAPL), §9.3, 그리고 §8.3(Nat)과 §11.2(Unit). 보조정리 19.6–19.7과 정리 19.8은 이 더 큰 언어에 대해서도 같은 꼴이다. [원전 절](lambda-card/index.html#lambda-sources)

정준형, 진행, 보존, 타입 안전성은 C.2–C.4 + `Empty` 언어 전체를 다루는 [`PLBook.Lambda.STLC`](lean/STLC.html)에서 de Bruijn 인덱스로 기계 검증되었다. 구문 주도 역전(보조정리 19.6)은 `HasType`에 대한 `cases`로 직접 처리된다.

* *보조정리 19.6 (역전).* TAPL §9.3을 따른다. 종이 증명만([§19.2](chapter-19/index.html#ch19-s2); `STLC.lean`에서는 패턴 매칭으로 직접 처리).
* *보조정리 19.7 (정준형).* TAPL §9.3을 따른다. Lean으로 검사됨: [`canonical_arrow`](lean/STLC.html#canonical_arrow), [`canonical_unit`](lean/STLC.html#canonical_unit), [`canonical_bool`](lean/STLC.html#canonical_bool), [`canonical_nat`](lean/STLC.html#canonical_nat) ([§19.2](chapter-19/index.html#ch19-s2)).
* *정리 19.8 (진행과 보존).* TAPL §9.3을 따른다. Lean으로 검사됨: [`progress`](lean/STLC.html#progress), [`preservation`](lean/STLC.html#preservation) ([§19.3](chapter-19/index.html#ch19-s3)–[§19.4](chapter-19/index.html#ch19-s4)).
* *따름정리 19.10 (타입 안전성).* 자체 진술. Lean으로 검사됨: [`safety`](lean/STLC.html#safety) ([§19.5](chapter-19/index.html#ch19-s5)).
