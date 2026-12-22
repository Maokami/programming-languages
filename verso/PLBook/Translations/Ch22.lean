-- English SHA-256: dd2a856a7c722327b0cc0e1c55311198cb75c34894fc59b92b883d3073c746d1
-- Terminology SHA-256: 87c3298513fbf971bd718c17d1afdd40156e3731689c048b5024c2f226b0cbf1
import PLBook.Disclosure
import PLBook.Lambda.Unify

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "타입 검사와 추론·단일화" =>
%%%
tag := "ch22"
file := "chapter-22"
%%%

:::chapterGuide
*이 장에서.* 2부 · 주석 달린 항의 검사(`check`), 공유 새 이름 규율 아래에서의 제약 생성, 그리고 `unify`의 종료성과 주 단일화자 증명([C.5](lambda-card/index.html#lambda-c5)).

*17–21장의 한계.* [17–21장](chapter-21/index.html)의 모든 안전성 정리는 타입 유도 $`\vdash t:T`를 가정하고 시작할 뿐, 그런 유도가 존재하는지 판정하는 알고리즘은 주지 않는다.

*이어지는 내용.* [23장](chapter-23/index.html)은 `let`에서 추론한 타입을 일반화하며(Hindley–Milner), 일반화 단계마다 정리 22.8을 호출한다.
:::

*Lean 4* · [Unify.lean](lean/Unify.html) (5개 결과 중 2개: 보조정리 22.7 `solved_var`와 정리 22.8 `unify` 종료성·`unify_sound`·`unify_complete`; 검사기와 제약 타입 판단의 건전성·완전성은 종이 증명)

# 동기: 안전성은 유도를 전제한다
%%%
tag := "ch22-s0"
%%%

*학습 목표.* 이 장을 마치면 다음을 할 수 있다. (1) 이미 아는 타입끼리 비교해 주석 달린 항을 검사한다. (2) 주석을 지웠을 때 그 비교를 등식으로 바꾼다. (3) 생성한 등식이 원래 의미에 충실하도록 만드는 새 변수 조건을 진술하고, 그 조건이 없을 때 생기는 충돌을 보인다. (4) $`\mathrm{unify}`로 등식을 풀고, 그 답이 가장 일반적인 답임을 증명한다. (5) _$`t`의 주 타입을 추론하는 일_과 _$`t`가 후보 타입 $`T`를 가질 수 있는지 검사하는 일_을 구별한다.

[17–21장](chapter-21/index.html)의 모든 안전성 정리는 같은 방식으로 시작한다. $`\vdash t:T`라고 _가정하자_. 진행과 보존은 타입이 있는 프로그램이 무엇을 할 수 없는지 말해 줄 뿐, 주어진 프로그램에 타입이 있는지 알아내는 방법은 말하지 않는다. 컴파일러가 받는 것은 유도가 아니라 항이다. 따라서 안전성이 실제 프로그램을 보호하려면 먼저 어떤 알고리즘이 유도의 존재 여부를 판정해야 한다.

이 장 전체에서 쓰는 예는 다음 항이다.

$$`u_{\mathsf N}=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\,\lambda x{:}\mathsf{Nat}.\,f\,(f\,x).`

주석 덕분에 검사기는 본체를 읽기 전에 $`f`와 $`x`의 타입을 안다. 나머지 단계는 모두 이미 계산한 두 타입을 비교하는 일이다(§22.2). 이제 주석을 지우자: $`u=\lambda f.\lambda x.f\,(f\,x)`. $`u`에는 Nat도 Bool도 나오지 않지만, $`f`의 두 사용은 여전히 정보를 준다. 안쪽 호출의 결과가 바깥쪽 호출의 인자이므로, $`f`의 결과 타입은 매개변수 타입과 같아야 한다. 추론은 이런 요구를 미지의 타입 사이의 등식으로 기록하고(§22.3), 등식을 풀며(§22.4), 그 해가 $`u`가 가질 수 있는 모든 타입을 기술함을 보인다(§22.5).

이 장의 언어는 [C.2](lambda-card/index.html#lambda-c2), [C.3](lambda-card/index.html#lambda-c3), [C.5](lambda-card/index.html#lambda-c5)의 Bool/Nat/화살표 조각이다. [20–21장](chapter-21/index.html)의 `fix`, 곱, 합, 재귀 타입 구문은 제외한다. 연습문제 22.4에서 곱을 덧붙이고, `fix`는 다리 절에서 다룬다.

# 주석 달린 항의 검사
%%%
tag := "ch22-s1"
%%%

여기서 항은 매개변수 타입을 지니고, 각 항 꼴마다 그 꼴을 결론으로 갖는 타입 규칙이 정확히 하나 있다.

_구체적 실행._ 빈 문맥에서 $`u_{\mathsf N}`을 검사하자. T-Abs를 두 번 적용하면 문맥이 $`\Gamma_{\mathsf N}=f{:}\mathsf{Nat}\to\mathsf{Nat},x{:}\mathsf{Nat}`으로 확장된다. 본체의 $`f\,x`에서 연산자의 타입은 $`\mathsf{Nat}\to\mathsf{Nat}`, 피연산자의 타입은 Nat이다. 정의역이 일치하므로 $`f\,x:\mathsf{Nat}`이다. 다음 $`f\,(f\,x)`도 같은 비교를 거쳐 결과는 Nat이다. 따라서 $`\vdash u_{\mathsf N}:(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}`이다. 모든 단계는 문맥 조회, 주석 읽기, 또는 이미 아는 두 타입의 비교였다.

*정의 22.1 (타입 검사기).* 함수 $`\mathrm{check}`는 문맥 $`\Gamma`와 주석 달린 항 $`t`를 받아 타입을 돌려주거나 실패한다.

$$`\begin{aligned}
\mathrm{check}(\Gamma,x)&=T&&\text{if }x{:}T\in\Gamma\\
\mathrm{check}(\Gamma,\lambda x{:}T_1.t_2)&=T_1\to T_2&&\text{if }\mathrm{check}((\Gamma,x{:}T_1),t_2)=T_2\\
\mathrm{check}(\Gamma,t_1\,t_2)&=T_{12}&&\text{if }\mathrm{check}(\Gamma,t_1)=T_{11}\to T_{12}\text{ and }\mathrm{check}(\Gamma,t_2)=T_{11}\\
\mathrm{check}(\Gamma,\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3)&=T&&\text{if }\mathrm{check}(\Gamma,t_1)=\mathsf{Bool},\ \mathrm{check}(\Gamma,t_2)=T=\mathrm{check}(\Gamma,t_3)\\
\mathrm{check}(\Gamma,\mathsf{succ}\ t_1)&=\mathsf{Nat}&&\text{if }\mathrm{check}(\Gamma,t_1)=\mathsf{Nat}
\end{aligned}`

$`\mathsf{true}`, $`\mathsf{false}`, $`0`, $`\mathsf{pred}`, $`\mathsf{iszero}`에 대한 절은 T-True, T-False, T-Zero, T-Pred, T-IsZero를 따른다. 그 밖의 모든 경우에 $`\mathrm{check}`는 실패한다. 예를 들어 $`(\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x)\,\mathsf{true}`에서 적용 절은 Nat과 Bool을 비교하다 실패한다. C.3에서처럼 $`x\in\mathrm{dom}(\Gamma)`이면 $`\Gamma,x{:}T_1`은 매개변수의 이름을 바꾼다. 재귀 호출은 모두 직속 부분항에 대해 이루어지므로 $`\mathrm{check}`는 종료한다. 검사기가 잘못될 수 있는 두 방식, 즉 타입 있는 항에서 _실패하는 것_과 _틀린 타입을 돌려주는 것_을 구별해 두자. 정리 22.2는 둘 다 배제한다.

*정리 22.2 (타입 검사기의 정확성).* 모든 문맥 $`\Gamma`, 주석 달린 항 $`t`, 타입 $`T`에 대해, $`\mathrm{check}(\Gamma,t)=T`일 때, 그리고 오직 그 때에만 $`\Gamma\vdash t:T`이다.

*증명 전략.* 두 방향을 두 번의 귀납으로 보인다. (⇒)는 $`\mathrm{check}`의 재귀, 곧 $`t`의 구조를 따른다. 추상 절은 확장된 문맥 아래에서 재귀하므로, 귀납 성질 안에서 $`\Gamma`를 전칭 양화해야 한다. (⇐)는 주어진 유도를 따른다.

*증명.*

1. (⇒) $`P(t)\coloneqq\forall\Gamma\,\forall T,\ \mathrm{check}(\Gamma,t)=T\Rightarrow\Gamma\vdash t:T`로 두고, 구조적 귀납법으로 $`\forall t.\,P(t)`를 증명한다.
2. 경우 $`t=\lambda x{:}T_1.t_2`: $`\mathrm{check}`는 $`\mathrm{check}((\Gamma,x{:}T_1),t_2)=T_2`인 상태에서 $`T_1\to T_2`를 돌려주었다. 귀납가정 $`P(t_2)`를 $`\Gamma,x{:}T_1`에서 사례화하면 $`\Gamma,x{:}T_1\vdash t_2:T_2`를 얻고, T-Abs로 결론짓는다.
3. 경우 $`t=t_1\,t_2`: 귀납가정 $`P(t_1),P(t_2)`가 $`\mathrm{check}(\Gamma,t_1)=T_{11}\to T_{12}`와 $`\mathrm{check}(\Gamma,t_2)=T_{11}`을 유도로 바꾸고, T-App으로 $`\Gamma\vdash t_1\,t_2:T_{12}`를 얻는다. 나머지 경우도 꼴이 같다. 각 절의 조건이 유일한 규칙의 전제다.
4. (⇐) $`\Gamma\vdash t:T`의 유도에 대한 귀납법으로 보인다. 경우 T-App: 귀납가정에서 $`\mathrm{check}(\Gamma,t_1)=T_{11}\to T_{12}`와 $`\mathrm{check}(\Gamma,t_2)=T_{11}`을 얻으므로 적용 절은 $`T_{12}`를 돌려준다. 다른 경우도 마찬가지다. $`\square`

$`\mathrm{check}(\Gamma,t)`의 결과는 많아야 하나이므로, 주석 달린 항은 $`\Gamma` 아래에서 많아야 하나의 타입을 갖는다. 모든 검사는 이미 아는 타입끼리의 비교이고, 매개변수 타입을 아는 것은 추상이 그 타입을 지니기 때문이다. 주석이 없으면 검사기는 $`\lambda x.t_2`의 본체에 도달해도 $`x`에 대해 아무것도 모른다. 추론은 대신 $`x`에 타입 변수를 주고, 각 비교를 등식으로 바꾸며, 항 전체를 훑은 뒤 모든 등식을 한꺼번에 푼다.

# 제약, 새 이름, 단일화 알고리즘
%%%
tag := "ch22-s2"
%%%

이제부터 항에는 주석이 없고, 타입에는 타입 변수가 나올 수 있다.

$$`T ::= X\mid\mathsf{Bool}\mid\mathsf{Nat}\mid T\to T\qquad t ::= x\mid\lambda x.t\mid t\ t\mid\mathsf{true}\mid\mathsf{false}\mid\mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid 0\mid\mathsf{succ}\ t\mid\mathsf{pred}\ t\mid\mathsf{iszero}\ t`

$`\mathrm{FV}(\cdot)`는 타입, 문맥, 제약 집합에 나오는 타입 변수의 집합이며, 튜플에는 합집합으로 확장한다. 제약 집합 안의 $`S=T`는 성립할 수도 그렇지 않을 수도 있는 등식이고, 그 밖의 곳에서 타입 사이의 $`=`는 동일함을 뜻한다.

_준비 예._ $`s=(\lambda x.\mathsf{succ}\ x)\,0`을 보자. $`x`는 새 변수 $`X`를 받는다. $`\mathsf{succ}\ x`는 $`X=\mathsf{Nat}`을 내놓는다. 적용은 새 변수 $`Y`를 받고, $`\mathrm{check}`라면 했을 비교인 $`X\to\mathsf{Nat}=\mathsf{Nat}\to Y`를 내놓는다. 따라서 $`C_s=\{X=\mathsf{Nat},\ X\to\mathsf{Nat}=\mathsf{Nat}\to Y\}`이고, $`[X\mapsto\mathsf{Nat},Y\mapsto\mathsf{Nat}]`가 이를 푼다.

위의 각 “새”는 정확한 의미에서 새로워야 한다. 소박한 국소 해석은 CT-App의 새 결과 변수에만 “새”를 붙이고, 형제 전제 사이의 관계에 대해서는 아무 말도 하지 않는다. 다음 예가 보이듯 이것으로는 부족하다.

*예 22.3 (국소 새 변수 조건 아래의 거짓 충돌).* 다음 항을 보자.

$$`t_\times=(\lambda a.\lambda b.a)\,((\lambda z.z)\,0)\,((\lambda w.w)\,\mathsf{true}).`

이 항에는 타입이 있다. $`(\lambda z{:}\mathsf{Nat}.z)\,0:\mathsf{Nat}`, $`(\lambda w{:}\mathsf{Bool}.w)\,\mathsf{true}:\mathsf{Bool}`이고 선택자의 타입은 $`\mathsf{Nat}\to\mathsf{Bool}\to\mathsf{Nat}`이므로 $`\vdash t_\times:\mathsf{Nat}`이다.

이제 두 인자의 제약을 _따로_ 생성하되, 각 전제가 자기 부분 유도에 대해서만 “새로운” 이름을 고르게 하자. 둘 다 묶인 변수에 $`X`, 적용 결과에 $`Z`를 고른다.

$$`\vdash(\lambda z.z)\,0:Z\mid\{X\to X=\mathsf{Nat}\to Z\},\qquad\vdash(\lambda w.w)\,\mathsf{true}:Z\mid\{X\to X=\mathsf{Bool}\to Z\}.`

각 집합은 따로는 풀린다. 그러나 합집합은 풀리지 않는다. 화살표 경우에서 $`X=\mathsf{Nat}`, $`X=Z`, $`X=\mathsf{Bool}`, $`X=Z`가 나오고, $`[X\mapsto\mathsf{Nat}]` 뒤에 $`\mathsf{Nat}=\mathsf{Bool}`에 이르러 $`\mathrm{unify}`가 실패한다. 서로 독립이던 두 미지수가 하나로 강제되어, 타입 있는 항이 타입 없는 항처럼 보인다. 어긴 조건은 정의 22.4의 $`\mathcal X_1\cap\mathcal X_2=\varnothing`이다. 조건부와 then 가지가 이름을 재사용하면 $`\mathsf{if}\ (\lambda x.x)\,\mathsf{true}\ \mathsf{then}\ (\lambda y.y)\,0\ \mathsf{else}\ 0`에서도 CT-If를 통해 같은 충돌이 생긴다(연습문제 22.2).

*정의 22.4 (새 이름 공급을 공유하는 제약 타입 판단).* $`\Gamma\vdash t:S\mid_{\mathcal X}C`를 다음과 같이 읽자. 등식 $`C`가 성립하면 문맥 $`\Gamma`에서 항 $`t`의 타입은 $`S`다. 집합 $`\mathcal X`에는 이 유도가 _도입한_ 타입 변수를 모은다. 알고리즘은 항 전체를 순회하며 하나의 이름 공급기를 쓴다. 이미 쓴 이름과 초기 문맥의 $`\mathrm{FV}(\Gamma_0)`에 속한 이름은 피한다. 선언적 규칙에서는 어떤 집합들이 서로소여야 하는지 부수 조건으로 명시한다.

$$`\frac{x{:}T\in\Gamma}{\Gamma\vdash x:T\mid_{\varnothing}\varnothing}\;\textsf{CT-Var}\qquad\frac{\Gamma,x{:}X\vdash t_2:T_2\mid_{\mathcal X}C\quad X\notin\mathcal X\cup\mathrm{FV}(\Gamma)}{\Gamma\vdash\lambda x.t_2:X\to T_2\mid_{\mathcal X\cup\{X\}}C}\;\textsf{CT-AbsInf}`

$$`\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X_1}C_1\quad\Gamma\vdash t_2:T_2\mid_{\mathcal X_2}C_2\quad (\dagger)}{\Gamma\vdash t_1\,t_2:X\mid_{\mathcal X_1\cup\mathcal X_2\cup\{X\}}C_1\cup C_2\cup\{T_1=T_2\to X\}}\;\textsf{CT-App}`

여기서 $`(\dagger)`는 다음과 같다.

* $`\mathcal X_1\cap\mathcal X_2=\varnothing`;
* $`\mathcal X_1\cap\mathrm{FV}(\Gamma,T_2,C_2)=\varnothing`이고 $`\mathcal X_2\cap\mathrm{FV}(\Gamma,T_1,C_1)=\varnothing`;
* $`X\notin\mathcal X_1\cup\mathcal X_2\cup\mathrm{FV}(\Gamma,T_1,T_2,C_1,C_2)`.

$$`\frac{\Gamma\vdash t_i:T_i\mid_{\mathcal X_i}C_i\ (i=1,2,3)\quad(\ddagger)}{\Gamma\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T_2\mid_{\mathcal X_1\cup\mathcal X_2\cup\mathcal X_3}C_1\cup C_2\cup C_3\cup\{T_1=\mathsf{Bool},T_2=T_3\}}\;\textsf{CT-If}`

여기서 $`(\ddagger)`는 다음과 같다: 모든 $`i\neq j`에 대해 $`\mathcal X_i\cap\mathcal X_j=\varnothing`이고 $`\mathcal X_i\cap\mathrm{FV}(\Gamma,T_j,C_j)=\varnothing`. 상수는 $`\mathcal X=C=\varnothing`으로 Bool 또는 Nat을 준다. CT-Succ, CT-Pred, CT-IsZero는 인자 타입 $`T`에 대해 $`T=\mathsf{Nat}`을 덧붙이고 $`\mathcal X`를 물려받는다.

공유 공급을 쓰는 순회는 $`(\dagger)`와 $`(\ddagger)`를 자동으로 만족한다. 한 전제에서 낸 이름은 다시 나오지 않고, 형제 전제의 출력에도 나타날 수 없다. 형제의 출력에는 $`\mathrm{FV}(\Gamma)`와 그 형제가 직접 낸 이름만 나오기 때문이다. 정리 22.9(b)의 증명이 쓰는 것은 이 선언적 조건이다.

여기서 제약 생성이 끝나고 풀이가 시작된다. 앞의 예에서 생성 단계는 공유 이름 공급기에서 $`X`와 $`Y`를 꺼내고 방정식 두 개를 $`C_s`에 기록했다. 이제 남은 방정식과 재귀 호출에서 돌아올 때 합성할 치환을 따라가자. $`X=\mathsf{Nat}`을 풀면 새 이름을 꺼낼 필요 없이 나머지 식이 $`\mathsf{Nat}\to\mathsf{Nat}=\mathsf{Nat}\to Y`로 바뀐다.

*정의 22.5 (치환, 일반성, unify).*

* (a) 치환은 Bool, Nat을 바꾸지 않고 $`S\to T`에는 성분별로 작용한다. $`(\sigma\circ\gamma)T=\sigma(\gamma T)`이므로 오른쪽 인자가 먼저 작용한다. 두 치환이 모든 타입에서 일치하면 _같다_고 한다. 타입에 대한 구조적 귀납법으로, 모든 타입 변수에서 일치하면 충분하다. 모든 $`S=T\in C`에 대해 $`\sigma S=\sigma T`이면 치환 $`\sigma`가 $`C`를 _단일화한다_고 한다.
* (b) 어떤 $`\gamma`가 있어 $`\sigma'=\gamma\circ\sigma`일 때, 그리고 오직 그 때에만 $`\sigma\sqsubseteq\sigma'`(_$`\sigma`가 $`\sigma'`보다 더 일반적이다_)이다. $`C`의 단일화자 $`\sigma`가 $`C`의 모든 단일화자 $`\sigma'`에 대해 $`\sigma\sqsubseteq\sigma'`이면 이를 _주_ 단일화자라 한다.
* (c) $`\mathrm{unify}(C)`는 $`C`의 등식 $`S=T`를 하나 고르고($`\mathrm{unify}`가 함수가 되도록 어떤 고정된 규칙으로), 나머지를 $`C'`이라 한다.

:::table +header
*
  * 경우
  * 적용 조건
  * 다음 계산
  * 반환
*
  * 빈 경우 (empty)
  * $`C=\varnothing`
  * —
  * $`[\,]`
*
  * 첫째 (first)
  * $`S`, $`T`가 동일
  * $`\mathrm{unify}(C')`
  * 그 결과
*
  * 둘째 (second)
  * $`S=X`, $`X\notin\mathrm{FV}(T)`
  * $`\mathrm{unify}([X\mapsto T]C')`
  * 결과 $`\circ[X\mapsto T]`
*
  * 셋째 (third)
  * $`T=X`, $`X\notin\mathrm{FV}(S)`
  * $`\mathrm{unify}([X\mapsto S]C')`
  * 결과 $`\circ[X\mapsto S]`
*
  * 화살표 (arrow)
  * $`S=S_1\to S_2`, $`T=T_1\to T_2`
  * $`\mathrm{unify}(C'\cup\{S_1=T_1,S_2=T_2\})`
  * 그 결과
*
  * 실패 (fail)
  * 위 어느 경우도 아님
  * —
  * 실패
:::

검사 $`X\notin\mathrm{FV}(T)`를 *출현 검사*(occurs check)라 한다.

*예 22.6 ($`u`의 타입 추론).* $`u=\lambda f.\lambda x.f\,(f\,x)`라 하자. 공유 공급은 $`f`에 $`X`, $`x`에 $`Y`를 내고, 이어서 안쪽·바깥쪽 적용에 $`Z_1`, $`Z_2`를 낸다. $`\Gamma=f{:}X,x{:}Y`로 두자.

1. CT-Var: $`\Gamma\vdash f:X\mid_{\varnothing}\varnothing`이고 $`\Gamma\vdash x:Y\mid_{\varnothing}\varnothing`.
2. $`Z_1`으로 CT-App: $`\Gamma\vdash f\,x:Z_1\mid_{\{Z_1\}}\{X=Y\to Z_1\}`. 조건 $`(\dagger)`: $`Z_1\notin\{X,Y\}`.
3. $`Z_2`로 CT-App, 연산자 $`f`(1단계), 피연산자 $`f\,x`(2단계): $`C_u=\{X=Y\to Z_1,\ X=Z_1\to Z_2\}`에 대해 $`\Gamma\vdash f\,(f\,x):Z_2\mid_{\{Z_1,Z_2\}}C_u`. $`f`의 두 출현은 모두 $`\Gamma`에서 같은 $`X`를 읽는다. 이 공유는 의도한 것이며, $`X\in\mathrm{FV}(\Gamma)`이고 어느 $`\mathcal X_i`에도 속하지 않으므로 $`(\dagger)`가 막지 않는다.
4. CT-AbsInf 두 번: $`\vdash u:X\to Y\to Z_2\mid_{\{X,Y,Z_1,Z_2\}}C_u`.
5. $`X=Y\to Z_1`을 고른다. *second* ($`X\notin\{Y,Z_1\}`): $`\mathrm{unify}(\{Y\to Z_1=Z_1\to Z_2\})\circ[X\mapsto Y\to Z_1]`.
6. *화살표(arrow)*: $`\mathrm{unify}(\{Y=Z_1,\ Z_1=Z_2\})`.
7. $`Y=Z_1`을 고른다. *second*: $`\mathrm{unify}(\{Z_1=Z_2\})\circ[Y\mapsto Z_1]`.
8. $`Z_1=Z_2`를 고른다. *second* 다음 *empty*: $`[Z_1\mapsto Z_2]`.

따라서 $`\mathrm{unify}(C_u)=[Z_1\mapsto Z_2]\circ[Y\mapsto Z_1]\circ[X\mapsto Y\to Z_1]`이다. 가장 오른쪽부터 적용하면 $`X\mapsto Y\to Z_1\mapsto Z_1\to Z_1\mapsto Z_2\to Z_2`이므로

$$`\mathrm{unify}(C_u)=[X\mapsto Z_2\to Z_2,\ Y\mapsto Z_2,\ Z_1\mapsto Z_2],`

이고 $`u`의 타입은 $`(Z_2\to Z_2)\to Z_2\to Z_2`가 된다. 합성 순서가 중요하다. 세 바인딩을 동시에 적용하면 $`X`는 $`Y\to Z_1`로 가지만 $`Y\to Z_1`은 $`Z_1\to Z_2`로 가므로 $`C_u`를 단일화하지 못한다. 다른 단일화자로 $`\sigma'=[X\mapsto\mathsf{Nat}\to\mathsf{Nat},Y,Z_1,Z_2\mapsto\mathsf{Nat}]`이 있고, $`\sigma'=[Z_2\mapsto\mathsf{Nat}]\circ\mathrm{unify}(C_u)`이므로 $`\mathrm{unify}(C_u)\sqsubseteq\sigma'`이다. 실패 예: $`\lambda x.x\,x`는 $`\{X=X\to Y\}`를 내고 출현 검사에 막힌다. $`\mathsf{succ}\ \mathsf{true}`는 $`\{\mathsf{Bool}=\mathsf{Nat}\}`을 내며, 이는 생성자 충돌이다.

이 장의 두 활동은 모든 축에서 다르다.

:::table +header
*
  * 축
  * 타입 검사 ($`\mathrm{check}`, §22.2)
  * 타입 추론 (제약 + $`\mathrm{unify}`, §§22.3–22.5)
*
  * 입력
  * 주석 달린 항, 문맥
  * 주석 없는 항, 문맥
*
  * 한 단계가 하는 일
  * 이미 아는 두 타입을 비교
  * 미지일 수 있는 타입 사이의 등식을 내놓음
*
  * 미지수
  * 없음
  * 공유 이름 공급기에서 꺼낸 새 타입 변수
*
  * 출력
  * 유일한 타입, 또는 실패
  * 주 타입(이름 바꾸기를 제외하고 유일), 또는 실패
*
  * 핵심 정리
  * 정리 22.2 (건전·완전)
  * 정리 22.8 + 따름정리 22.10 (주 타입)
*
  * 증명 기법
  * 구조적 귀납법 / 유도에 대한 귀납법
  * 사전식 척도; 호출 횟수에 대한 귀납
:::

:::table +header
*
  * 축
  * 국소 새 변수 조건 (소박한 해석)
  * 공유 공급 / 서로소 조건 (정의 22.4)
*
  * 형제 전제
  * 이름을 재사용할 수 있음
  * 도입 집합이 쌍마다 서로소이고 형제에 나타나지 않음
*
  * 예 22.3
  * 거짓 $`\mathsf{Nat}=\mathsf{Bool}`
  * unify 성공, 타입 Nat
*
  * 완전성 (정리 22.9(b))
  * 성립하지 않음
  * 성립
:::

# 단일화의 정확성
%%%
tag := "ch22-s3"
%%%

$`\mathrm{size}(X)=\mathrm{size}(\mathsf{Bool})=\mathrm{size}(\mathsf{Nat})=1`, $`\mathrm{size}(S\to T)=1+\mathrm{size}(S)+\mathrm{size}(T)`로 두고, $`\mathrm{size}(C)`는 모든 등식의 양변 크기의 합으로 둔다. $`C`의 *차수*는 $`(|\mathrm{FV}(C)|,\mathrm{size}(C))`이며 사전식으로 비교한다. 예 22.6에서 차수는 $`(4,8)`, $`(3,6)`, $`(3,4)`, $`(2,2)`, $`(0,0)`이다.

*보조정리 22.7 (풀린 변수).* 모든 치환 $`\sigma'`, 타입 변수 $`X`, 타입 $`T,U`에 대해, $`\sigma'X=\sigma'T`이면 $`\sigma'([X\mapsto T]U)=\sigma'U`이다.

*증명.* $`P(U)\coloneqq\sigma'([X\mapsto T]U)=\sigma'U`로 두고 $`U`에 대한 구조적 귀납법으로 보인다.

1. $`U=X`: $`\sigma'([X\mapsto T]X)=\sigma'T=\sigma'X`.
2. $`U`가 다른 변수, Bool, Nat: $`[X\mapsto T]U=U`.
3. $`U=U_1\to U_2`, 귀납가정 $`P(U_1),P(U_2)`: $`\sigma'([X\mapsto T]U)=\sigma'([X\mapsto T]U_1)\to\sigma'([X\mapsto T]U_2)=\sigma'U_1\to\sigma'U_2=\sigma'U`. $`\square`

:::disclosure
Lean 4 형식화 · `solved_var`

```signature
theorem PLBook.Lambda.Unify.solved_var
    (σ' : PLBook.Lambda.Unify.Subst) (x : Nat)
    (T U : PLBook.Lambda.Unify.Ty)
    (h : σ' x = T.subst σ') :
    (U.subst (PLBook.Lambda.Unify.Subst.single x T)).subst σ' = U.subst σ'
```

`Unify.lean`에서 `U`에 대한 구조적 귀납법으로 증명하며, 변수 경우에서는 `n = x` 여부에 따라 경우를 나눈다. [Unify.lean에서 전체 증명 보기](lean/Unify.html#solved_var)
:::

*정리 22.8 (단일화).* 모든 제약 집합 $`C`에 대해 다음이 성립한다.

* (a) $`\mathrm{unify}(C)`는 종료하며, 실패하거나 치환을 돌려준다.
* (b) $`\mathrm{unify}(C)`가 $`\sigma`를 돌려주면 $`\sigma`는 $`C`를 단일화한다.
* (c) $`\sigma'`이 $`C`를 단일화하면, $`\mathrm{unify}(C)`는 $`\sigma\sqsubseteq\sigma'`인 어떤 $`\sigma`를 돌려준다.

따라서 $`C`에 단일화자가 없을 때, 그리고 오직 그 때에만 $`\mathrm{unify}(C)`는 실패하고, 그렇지 않으면 주 단일화자를 돌려준다.

*증명 전략.* arrow 경우에는 집합이 _더 커질_ 수 있어 $`C`에 대한 구조적 귀납법을 쓸 수 없다. 그래서 (a)는 사전식 순서로 증명한다. 종료성을 보인 뒤에는 $`\mathrm{unify}(C)`의 호출 횟수를 $`k(C)\in\mathbb N`으로 두자. $`C''`에 대해 재귀 호출을 하면 $`k(C'')=k(C)-1`이다. 따라서 (b)와 (c)는 $`k(C)`에 대해 귀납한다. (c)에서는 제약을 바꿔 재귀 호출하므로 귀납 성질 안에서 $`\sigma'`을 전칭 양화한다. 핵심은 변수의 해를 대입하는 second 경우다. 보조정리 22.7로 기존 해 $`\sigma'`이 새 제약도 만족함을 보인다.

*(a)의 증명.*

1. first: $`S=S`를 지운다. 변수는 늘지 않고 크기는 줄어든다.
2. second: $`[X\mapsto T]C'`에는 $`X`가 없고($`X\notin\mathrm{FV}(T)`이므로) $`\mathrm{FV}(C)` 밖의 변수도 없다. 첫 성분이 줄어든다. third: 대칭이다.
3. arrow: 변수는 늘지 않고, 화살표 노드 두 개가 사라져 크기가 줄어든다.
4. $`\mathbb N\times\mathbb N`에서 사전식으로 감소하는 열은 유한하다. $`\square`

*(b)의 증명.* $`B(C)\coloneqq\forall\sigma,\ \mathrm{unify}(C)=\sigma\Rightarrow\sigma\text{ unifies }C`로 두고, 재귀 인자 $`C''`에 대한 $`B(C'')`를 귀납가정으로 둔다.

1. empty: $`[\,]`는 $`\varnothing`을 단일화한다.
2. first: 귀납가정으로 $`\sigma`는 $`C'`을 단일화하고, $`\sigma S=\sigma S`이다.
3. second: $`\sigma=\sigma_1\circ[X\mapsto T]`이고, 귀납가정으로 $`\sigma_1`은 $`[X\mapsto T]C'`을 단일화한다. $`U_1=U_2\in C'`에 대해 $`\sigma U_1=\sigma_1([X\mapsto T]U_1)=\sigma_1([X\mapsto T]U_2)=\sigma U_2`. 고른 등식에 대해서는 $`X\notin\mathrm{FV}(T)`를 써서 $`\sigma X=\sigma_1T=\sigma_1([X\mapsto T]T)=\sigma T`. third: 대칭이다.
4. arrow: 귀납가정으로 $`\sigma`는 $`C'\cup\{S_1=T_1,S_2=T_2\}`를 단일화하므로 $`\sigma(S_1\to S_2)=\sigma S_1\to\sigma S_2=\sigma T_1\to\sigma T_2=\sigma(T_1\to T_2)`. $`\square`

*(c)의 증명.* 다음과 같이 두자.

$$`Q(C)\coloneqq\forall\sigma',\ \sigma'\text{ unifies }C\Rightarrow\exists\sigma,\ \mathrm{unify}(C)=\sigma\wedge\sigma\sqsubseteq\sigma'.`

귀납가정은 재귀 인자에 대한 $`Q(C'')`이다. $`C`를 단일화하는 $`\sigma'`을 고정하자.

_second 경우_ ($`C=\{X=T\}\cup C'`, $`X\notin\mathrm{FV}(T)`):

1. $`\sigma'X=\sigma'T`.
2. $`U_1=U_2\in C'`에 대해, 1단계와 보조정리 22.7로 $`\sigma'([X\mapsto T]U_1)=\sigma'U_1=\sigma'U_2=\sigma'([X\mapsto T]U_2)`. 따라서 $`\sigma'`은 $`[X\mapsto T]C'`을 단일화한다.
3. $`Q([X\mapsto T]C')`를 $`\sigma'`과 2단계에 적용하면, $`\mathrm{unify}([X\mapsto T]C')=\sigma_1`이고 어떤 $`\gamma`에 대해 $`\sigma'=\gamma\circ\sigma_1`이다.
4. 그러므로 $`\mathrm{unify}(C)=\sigma=\sigma_1\circ[X\mapsto T]`이다. 남은 일은 모든 변수에서 $`\sigma'=\gamma\circ\sigma`임을 보이는 것이다.
5. $`Z\neq X`: 3단계로 $`(\gamma\circ\sigma)Z=\gamma(\sigma_1Z)=\sigma'Z`.
6. $`X`: 3단계와 1단계로 $`(\gamma\circ\sigma)X=\gamma(\sigma_1T)=\sigma'T=\sigma'X`.
7. 따라서 $`\sigma'=\gamma\circ\sigma`, 즉 $`\sigma\sqsubseteq\sigma'`이다.

(예 22.6의 첫 호출에서 거기의 $`\sigma'`을 쓰면 $`\sigma_1=[Z_1\mapsto Z_2]\circ[Y\mapsto Z_1]`, $`\gamma=[X\mapsto\mathsf{Nat}\to\mathsf{Nat},Z_2\mapsto\mathsf{Nat}]`이다. $`\sigma_1`이 이를 그대로 두므로 $`\gamma`가 $`X`를 묶어야 한다.)

_나머지 경우._ empty: $`\sigma'=\sigma'\circ[\,]`. first: $`\sigma'`은 $`C'`을 단일화하므로 $`Q(C')`을 적용한다. third: 양변을 바꾼 second 경우다. arrow: 두 화살표 타입은 정의역과 공역이 각각 동일할 때, 그리고 오직 그 때에만 동일하므로 $`\sigma'`은 $`C'\cup\{S_1=T_1,S_2=T_2\}`를 단일화한다. 귀납가정을 적용한다.

_실패는 일어날 수 없다._ 고른 $`S=T`가 어느 경우에도 맞지 않는다고 하자. (i) $`S=X`, $`X\in\mathrm{FV}(T)`, $`T\neq X`: 그러면 $`T`는 $`X`를 포함하는 화살표이므로 $`\mathrm{size}(\sigma'T)>\mathrm{size}(\sigma'X)`가 되어 $`\sigma'X=\sigma'T`에 모순이다. (ii) 대칭인 경우. (iii) 어느 쪽도 변수가 아니고 Bool, Nat, $`\to` 중 가장 바깥 생성자가 다르다: 치환은 이를 보존하므로 $`\sigma'S\neq\sigma'T`, 모순이다. $`\square`

_귀결._ $`C`에 단일화자가 없으면 (b)에 의해 결과를 돌려줄 수 없으므로, (a)에 의해 $`\mathrm{unify}(C)`는 실패한다. $`C`에 단일화자가 있으면 (c)가 결과 $`\sigma`를 주고, (b)에 의해 이는 $`C`를 단일화한다. 결과가 유일하므로 (c)에서 모든 단일화자 $`\sigma''`에 대해 $`\sigma\sqsubseteq\sigma''`을 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · `unify`, `unify_sound`, `unify_complete`

```signature
def PLBook.Lambda.Unify.unify :
    List (PLBook.Lambda.Unify.Ty × PLBook.Lambda.Unify.Ty) →
    Option PLBook.Lambda.Unify.Subst
```

```signature
theorem PLBook.Lambda.Unify.unify_sound
    {C : List (PLBook.Lambda.Unify.Ty × PLBook.Lambda.Unify.Ty)}
    {σ : PLBook.Lambda.Unify.Subst}
    (h : PLBook.Lambda.Unify.unify C = some σ) :
    PLBook.Lambda.Unify.Unifies σ C
```

```signature
theorem PLBook.Lambda.Unify.unify_complete
    {C : List (PLBook.Lambda.Unify.Ty × PLBook.Lambda.Unify.Ty)}
    {σ' : PLBook.Lambda.Unify.Subst}
    (h : PLBook.Lambda.Unify.Unifies σ' C) :
    ∃ σ, PLBook.Lambda.Unify.unify C = some σ ∧
      PLBook.Lambda.Unify.MoreGeneral σ σ'
```

`Unify.lean`에서 `unify`는 사전식 차수 `(numVars C, constraintSize C)`에 대한 정초 재귀로 종료성이 보증되며((a)), `unify_sound`와 `unify_complete`는 `solved_var`와 크기 부등식 `Ty.size_lt_subst_of_occurs_ne`를 써서 `unify`에 대한 함수 귀납으로 증명한다. [Unify.lean에서 전체 증명 보기](lean/Unify.html#unify_sound)
:::

# 주 타입
%%%
tag := "ch22-s4"
%%%

예 22.6의 타입 $`(Z_2\to Z_2)\to Z_2\to Z_2`는 $`u`의 타입이고, $`[Z_2\mapsto\mathsf{Nat}]`에 의한 그 상도 그렇다. 모든 상은 $`(U\to U)\to U\to U` 꼴이므로 $`(\mathsf{Bool}\to\mathsf{Nat})\to\mathsf{Bool}\to\mathsf{Nat}`은 상이 아니다. 다음 결과들은 $`u`의 타입이 정확히 이러한 상들임을 말한다.

*정리 22.9 (제약 타입 판단의 건전성과 완전성).* $`\vdash t:S\mid_{\mathcal X}C`라 하자(정의 22.4).

* (a) $`\sigma`가 $`C`를 단일화하면 $`\vdash t:\sigma S`이다.
* (b) $`\vdash t:T`이면, $`\sigma'S=T`를 만족하는 $`C`의 단일화자 $`\sigma'`이 존재한다.

*증명 전략.* 두 부분 모두 임의의 문맥으로 일반화해야 한다. (a)는 “$`\Gamma\vdash t:S\mid_{\mathcal X}C`이고 $`\sigma`가 $`C`를 단일화한다” $`\Rightarrow\sigma\Gamma\vdash t:\sigma S`라는 성질로 제약 유도에 대해 귀납한다. (b)는 단일화자를 조각조각 만든다. 각 새 변수에, 주어진 유도에서 그 자리에 놓인 타입을 대응시킨다. 형제 전제에서 온 조각들을 하나의 치환으로 _이어 붙여야_ 하는데, 이 이어 붙이기가 잘 정의되고 해가 없는 것은 바로 $`(\dagger)`/$`(\ddagger)` 덕분이다. 예 22.3은 이 조건 없이는 (b)가 거짓임을 보인다.

*(a)의 증명.*

1. 성질: $`\Gamma\vdash t:S\mid_{\mathcal X}C`의 유도 $`\mathcal D`에 대해 $`A(\mathcal D)\coloneqq\forall\sigma,\ \sigma\text{ unifies }C\Rightarrow\sigma\Gamma\vdash t:\sigma S`.
2. CT-AbsInf: 귀납가정으로 $`\sigma\Gamma,x{:}\sigma X\vdash t_2:\sigma T_2`이고, 매개변수 타입 $`\sigma X`로 T-Abs를 쓰면 $`\sigma\Gamma\vdash\lambda x.t_2:\sigma(X\to T_2)`.
3. CT-App: $`\sigma`는 $`C_1`, $`C_2`, $`T_1=T_2\to X`를 단일화한다. 귀납가정으로 $`\sigma\Gamma\vdash t_1:\sigma T_2\to\sigma X`와 $`\sigma\Gamma\vdash t_2:\sigma T_2`를 얻고, T-App으로 $`\sigma\Gamma\vdash t_1\,t_2:\sigma X`.
4. 다른 규칙도 $`\sigma\mathsf{Bool}=\mathsf{Bool}`, $`\sigma\mathsf{Nat}=\mathsf{Nat}`을 써서 마찬가지다. $`\Gamma=\varnothing`으로 둔다. $`\square`

*(b)의 증명 (주석 없는 추상에 맞춘 각색).* 주석 없는 추상에 대해 TAPL §22.3(정리 22.3.7)과 §22.6을 따라, 다음 일반화

$$`G(\mathcal D)\coloneqq\forall\sigma_0\,\forall T,\ \big(\mathrm{dom}(\sigma_0)\cap\mathcal X=\varnothing\wedge\sigma_0\Gamma\vdash t:T\big)\Rightarrow\exists\sigma,\ \sigma|_{\overline{\mathcal X}}=\sigma_0|_{\overline{\mathcal X}}\wedge\sigma\text{ unifies }C\wedge\sigma S=T`

를 $`\mathcal D`의 유도에 대한 귀납법으로 증명한다. 여기서 $`\sigma|_{\overline{\mathcal X}}`는 $`\mathcal X` 밖의 변수로의 제한이다.

1. CT-Var: $`\sigma=\sigma_0`으로 둔다. $`\sigma_0\Gamma\vdash x:T`에 대한 T-Var 역전에서 $`T=\sigma_0S`가 강제된다.
2. CT-AbsInf: T-Abs 역전으로 어떤 매개변수 타입 $`U`에 대해 $`T=U\to T'`이고 $`\sigma_0\Gamma,x{:}U\vdash t_2:T'`이다. $`\sigma_0'=\sigma_0[X\mapsto U]`로 두자. $`X\notin\mathrm{FV}(\Gamma)`이므로 $`\sigma_0'\Gamma=\sigma_0\Gamma`이고 $`(\sigma_0'\Gamma,x{:}\sigma_0'X)=(\sigma_0\Gamma,x{:}U)`이다. $`X\notin\mathcal X`이고 $`\mathrm{dom}(\sigma_0)\cap(\mathcal X\cup\{X\})=\varnothing`이므로 $`\mathrm{dom}(\sigma_0')\cap\mathcal X=\varnothing`이다. 귀납가정은 $`\mathcal X` 밖에서 $`\sigma_0'`과 일치하고(따라서 $`\sigma X=U`이고 $`\sigma`는 $`\mathcal X\cup\{X\}` 밖에서 $`\sigma_0`과 일치하며) $`C`를 단일화하며 $`\sigma T_2=T'`인 $`\sigma`를 준다. 따라서 $`\sigma(X\to T_2)=U\to T'`.
3. CT-App: T-App 역전으로 $`\sigma_0\Gamma\vdash t_1:T_{11}\to T`와 $`\sigma_0\Gamma\vdash t_2:T_{11}`을 얻는다. $`\mathrm{dom}(\sigma_0)`은 $`\mathcal X_1\cup\mathcal X_2\cup\{X\}`와 서로소이므로, 귀납가정은 $`\sigma_1T_1=T_{11}\to T`인 $`\sigma_1`($`\sigma_0`을 $`\mathcal X_1`에서만 바꿈)과 $`\sigma_2T_2=T_{11}`인 $`\sigma_2`($`\sigma_0`을 $`\mathcal X_2`에서만 바꿈)를 주며, 각각 자기 $`C_i`를 단일화한다.
4. _이어 붙이기._ $`Y\in\mathcal X_1`이면 $`\sigma(Y)=\sigma_1Y`, $`Y\in\mathcal X_2`이면 $`\sigma_2Y`, $`Y=X`이면 $`T`, 그 밖에는 $`\sigma_0Y`로 정의한다. $`\mathcal X_1`, $`\mathcal X_2`, $`\{X\}`가 쌍마다 서로소이므로($`(\dagger)`의 조건 1과 3) 이것은 하나의 함수다.
5. $`\sigma`는 $`\mathrm{FV}(T_1,C_1)`에서 $`\sigma_1`과 일치한다. 그런 변수는 $`\mathcal X_1`에 속하거나 $`\mathcal X_1\cup\mathcal X_2\cup\{X\}` 밖에 있기 때문이다($`\mathcal X_2\cap\mathrm{FV}(T_1,C_1)=\varnothing`이고 $`X\notin\mathrm{FV}(T_1,C_1)`이므로). 대칭적으로 $`\mathrm{FV}(T_2,C_2)`에서 $`\sigma_2`와 일치한다. *$`(\dagger)`를 쓰는 곳이 바로 여기다.* 예 22.3에서는 4단계가 공유된 $`X`에 Nat과 Bool을 동시에 배정해야 했을 것이다.
6. 따라서 $`\sigma`는 $`C_1\cup C_2`를 단일화하고, $`\sigma T_1=T_{11}\to T=\sigma T_2\to\sigma X`이므로 $`T_1=T_2\to X`도 단일화한다. $`\sigma X=T`이다. 또 $`\mathcal X_1\cup\mathcal X_2\cup\{X\}` 밖에서 $`\sigma_0`과 일치한다.
7. CT-If: $`(\ddagger)`를 써서 같은 방식으로 셋을 이어 붙인다. 나머지 규칙: CT-Var/CT-App과 같다.
8. $`\Gamma=\varnothing`, $`\sigma_0=[\,]`로 $`G`를 적용한다. $`\square`

$`u`에서 $`f{:}\mathsf{Nat}\to\mathsf{Nat}`, $`x{:}\mathsf{Nat}`인 유도는 $`X\mapsto\mathsf{Nat}\to\mathsf{Nat}`, $`Y,Z_1,Z_2\mapsto\mathsf{Nat}`을 지정한다. 정확히 예 22.6의 $`\sigma'`이다.

*따름정리 22.10 (주 타입).* $`\vdash t:S\mid_{\mathcal X}C`라 하자. $`\mathrm{unify}(C)`가 실패하면 $`t`에는 타입이 없다. $`\sigma`를 돌려주면 $`\vdash t:\sigma S`이고, $`\vdash t:T`인 모든 $`T`에 대해 어떤 $`\gamma`가 있어 $`T=\gamma(\sigma S)`이다. 즉 $`\sigma S`는 $`t`의 주 타입이다.

*증명.*

1. $`\vdash t:T`이면 정리 22.9(b)가 $`\sigma'S=T`인 단일화자 $`\sigma'`을 주므로, 정리 22.8에 의해 $`\mathrm{unify}(C)`는 실패하지 않는다. 대우: 실패하면 타입이 없다.
2. $`\mathrm{unify}(C)=\sigma`이면 $`\sigma`는 $`C`를 단일화하므로(22.8(b)) $`\vdash t:\sigma S`이다(22.9(a)).
3. $`\vdash t:T`가 주어지면 1단계의 $`\sigma'`을 잡는다. 22.8(c)로 $`\sigma'=\gamma\circ\sigma`를 얻으므로 $`T=\gamma(\sigma S)`. $`\square`

*예 22.11 (추론과 후보 검사).* 추론은 _$`t`의 가장 일반적인 타입은 무엇인가?_를 묻고 $`C`만 단일화한다. 닫힌(기저) 후보 $`T`의 검사는 _$`t`가 타입 $`T`를 가질 수 있는가?_를 묻고 $`C\cup\{S=T\}`를 단일화한다. ($`T`에 자유 타입 변수가 있으면 추론 변수 $`\mathcal X`를 $`\mathrm{FV}(T)`와 서로소로 잡고 $`\mathrm{FV}(T)`의 모든 변수를 고정(rigid) 상수처럼 취급해야 한다—동치로, 단일화자 $`\sigma`가 $`\mathrm{FV}(T)` 위에서 항등이어야 한다. 고정 조건이 없으면 $`S=A\to A`와 $`C=\varnothing`을 내는 $`\lambda x.x`를 서로 다른 $`X,Y`에 대한 $`X\to Y`로 검사할 때 $`X`와 $`Y`를 같게 놓아 잘못 단일화해 버리지만, 실제로는 $`\nvdash\lambda x.x:X\to Y`이다.) $`u`에 대해 $`S=X\to Y\to Z_2`이고, 기저 후보 $`T=(\mathsf{Bool}\to\mathsf{Nat})\to\mathsf{Bool}\to\mathsf{Nat}`을 시험해 보자. 새 등식을 먼저 고른다. *arrow* 두 번: $`X=\mathsf{Bool}\to\mathsf{Nat}`, $`Y=\mathsf{Bool}`, $`Z_2=\mathsf{Nat}`. 이들에 *second*를 적용하면 $`C_u`는 $`\{\mathsf{Bool}\to\mathsf{Nat}=\mathsf{Bool}\to Z_1,\ \mathsf{Bool}\to\mathsf{Nat}=Z_1\to\mathsf{Nat}\}`이 된다. *arrow* 다음 *third*로 $`Z_1\mapsto\mathsf{Nat}`이 정해지고 $`\mathsf{Bool}\to\mathsf{Nat}=\mathsf{Nat}\to\mathsf{Nat}`이 남는다. *arrow*는 $`\mathsf{Bool}=\mathsf{Nat}`을 낸다: *fail*, 부분 경우 (iii). 항 $`u`에는 타입이 있다. 추가한 등식 때문에만 집합이 풀리지 않게 되었다. “타입이 없다”와 “_이_ 타입을 가질 수 없다”는 서로 다른 판정이다.

주석 달린 항은 정리 22.2에 의해 많아야 하나의 타입을 갖지만, 주석 없는 항은 여러 타입을 가질 수 있다($`\lambda x.x:\mathsf{Nat}\to\mathsf{Nat}`이고 $`\mathsf{Bool}\to\mathsf{Bool}`). 주 타입이 유일성을 대신한다. 모든 타입이 주 타입의 치환 인스턴스다.

# 범위, 반례, 23장으로 가는 다리
%%%
tag := "ch22-s5"
%%%

_결과가 말하지 않는 것._

* *새 변수 조건은 가정이다.* 정리 22.9(b)와 따름정리 22.10은 $`(\dagger)`/$`(\ddagger)`를 만족하는 유도에 대해서만 성립한다. 예 22.3의 항에는 타입이 있지만, 국소적으로만 새 변수를 고르면 풀 수 없는 등식 집합이 생긴다. 건전성인 정리 22.9(a)는 이름 충돌에도 살아남는다. 충돌은 제약을 덧붙일 뿐이다.
* *주(principal)는 유일하다는 뜻이 아니다.* $`\mathrm{unify}(\{X=Y\})=[X\mapsto Y]`이지만 $`\mathrm{unify}(\{Y=X\})=[Y\mapsto X]`이며, 각각이 다른 쪽보다 더 일반적이다. 주 타입은 이름 바꾸기를 제외하고만 유일하다.
* *출현 검사는 유한 타입에 의존한다.* [21장](chapter-21/index.html)의 동치 재귀 타입에서는 $`X=X\to Y`가 무한 해 $`((\cdots\to Y)\to Y)\to Y`를 갖는다. 그 경우 출현 검사를 빼는 것은 오류가 아니라 설계 선택이다. 동형 재귀 타입에서는 이 등식이 여전히 실패하고, `fold`/`unfold`를 명시해야 한다.
* *`fix`는 여기서 해가 없다:* $`\mathsf{fix}\ t:X`에 대해 $`T=X\to X`를 덧붙이는 규칙 CT-Fix는 정리 22.8–22.9를 보존한다. 알고리즘은 추론할 뿐 종료성을 판정하지 않는다.
* *다형성이 없다.* $`\mathsf{let}\ id=\lambda x.x\ \mathsf{in}\ (id\ 0,\ id\ \mathsf{true})`는 여기서 실패한다. $`id`의 매개변수를 위한 단 하나의 변수가 Nat과 Bool 모두와 같아야 하기 때문이다. 이것은 예 22.3과 달리 진짜 한계다. 두 사용이 하나의 바인딩을 _공유_한다.

_다리._ [23장](chapter-23/index.html)은 `let`으로 묶인 이름의 각 사용이 추론된 타입의 새 사본을 따로 받게 한다. 규칙 CT-LetGen은 우변의 제약에 $`\mathrm{unify}`를 실행하고(정리 22.8), 결과를 적용한 뒤, 문맥에 자유롭게 나타나지 않는 변수를 양화한다. 인스턴스화는 정의 22.4의 같은 공유 이름 공급기에서 새 변수를 꺼낸다.

## 양방향 타입 검사
%%%
tag := "ch22-s5-bidirectional"
%%%

함수가 $`\mathsf{Nat}\to\mathsf{Nat}` 타입의 인자를 기대한다면 인자 $`\lambda x.x`의 본체를 보기 전에 무엇을 알 수 있을까? 이미 $`x`의 타입을 안다. Rust, TypeScript, Lean도 주변 문맥의 정보를 활용한다. 기대 타입을 쓰면 전체 방정식을 다 풀기 전에 해당 위치에서 타입을 판단하고 어디서 어긋나는지 짚을 수 있다. 이 방법은 단일화와 함께 쓸 수 있다.

변수, 주석 없는 람다 추상, 적용만 있는 작은 계산을 생각하자. 타입 합성 $`\Gamma\vdash t\Rightarrow T`에서는 항에서 타입이 위로 올라온다. 타입 검사 $`\Gamma\vdash t\Leftarrow T`에서는 문맥에서 기대 타입이 아래로 내려온다. 여기서는 이미 아는 단순 타입으로 다음 네 규칙만 쓴다.

1. 변수. 문맥에서 $`x{:}A\in\Gamma`를 확인하면 $`\Gamma\vdash x\Rightarrow A`를 얻는다.
2. 람다 추상. $`\Gamma\vdash\lambda x.t\Leftarrow A\to B`를 검사하려면 본체에 대해 $`\Gamma,x{:}A\vdash t\Leftarrow B`를 검사한다.
3. 적용. $`f\,u`의 타입을 합성하려면 먼저 함수의 타입을 합성해 $`\Gamma\vdash f\Rightarrow A\to B`를 얻는다. 이어서 인자에 대해 $`\Gamma\vdash u\Leftarrow A`를 검사한다. 성공하면 $`\Gamma\vdash f\,u\Rightarrow B`를 얻는다.
4. 전환. $`\Gamma\vdash t\Rightarrow A`이고 두 타입이 구문상 일치하면($`A=B`) $`\Gamma\vdash t\Leftarrow B`를 받아들인다.

이제 $`\lambda x.x`를 $`\mathsf{Nat}\to\mathsf{Nat}`에 대해 검사하자. 람다 추상 규칙으로 문맥에 $`x{:}\mathsf{Nat}`을 넣는다. 변수 규칙으로 본체의 타입을 합성하면 $`\mathsf{Nat}`이므로 전환에 성공한다. 이번에는 같은 항만 놓고 $`\varnothing\vdash\lambda x.x\Rightarrow T`를 시도하자. 람다 추상에 적용할 합성 규칙이 없어 시작할 수 없다. 이 장 앞에서 배운 제약 알고리즘은 이 항의 타입을 $`X\to X`로 추론할 수 있다.

자매 교재에서 의존 타입을 공부할 때 전환 규칙을 떠올려 보자. 타입 안에 계산이 들어가면 겉모양이 다른 두 타입이 일치하는지 어떻게 판단할까?

# 연습문제
%%%
tag := "ch22-s6"
number := false
%%%

*22.1.* 결함 있는 검사기가 정의 22.1의 적용 절에서 $`T_{12}` 대신 $`T_{11}`을 돌려준다. 이 검사기가 항이 갖지 않는 타입을 돌려주는(실패가 아니라 틀린 답을 내는) 닫힌 주석 달린 항을 찾아라. 항등 함수만 적용하는 테스트로 이 오류를 잡을 수 있겠는가?

*22.2.* $`\mathsf{if}\ (\lambda x.x)\,\mathsf{true}\ \mathsf{then}\ (\lambda y.y)\,0\ \mathsf{else}\ 0`의 제약을 두 번 생성하라. 한 번은 공유 공급으로, 한 번은 조건부와 then 가지가 이름을 재사용하게 하라. 둘 모두에 $`\mathrm{unify}`를 실행하라. 두 번째는 $`(\ddagger)`의 어느 절을 어기는가?

*22.3.* $`0\ \mathsf{true}`와 $`\lambda x.x\,x`의 제약을 생성하라. 각각에 대해 $`\mathrm{unify}`가 왜 실패하는지 설명하고, 정리 22.8(c)의 실패 부분 경우를 밝혀라.

*22.4.* $`S\times T`와 $`\mathrm{unify}`의 곱 경우를 추가하라. 보조정리 22.7, 정리 22.8(a)–(c), 정의 22.4의 새 변수 조건을 규칙 CT-Pair로 확장하라.

*22.5.* (두 단계.) (1) $`\lambda x.\lambda f.f\,(f\,x)`의 주 타입을 구하라. (2) 예 22.11처럼 기저 후보 $`\mathsf{Bool}\to(\mathsf{Bool}\to\mathsf{Nat})\to\mathsf{Nat}`을 검사하고, 실패하는 등식과 그 부분 경우를 찾아라. 기저가 아닌 후보 $`A\to(A\to B)\to B`(서로 다른 $`A,B`)를 검사할 때 $`A`와 $`B`를 왜 고정(rigid)으로 취급해야 하는지 짧게 설명하라.

::::proofExercise
두 부분으로 이루어진다. 먼저 $`C_u`를 생성하고 $`\mathrm{unify}`를 실행하라(예 22.6, 1–8단계). 다음으로 정리 22.9(b)의 CT-App 경우(3–6단계)를 증명하되, $`(\dagger)`를 쓰는 곳마다 밝혀라.

:::disclosure
증명 개요

귀납가정에서 $`\sigma_1`, $`\sigma_2`를 만든다. 이어 붙인 치환을 $`\mathcal X_1`, $`\mathcal X_2`, $`\{X\}`에서 정의하고, 나머지에서는 $`\sigma_0`으로 둔다. 세 집합이 서로소이므로 이어 붙인 것이 함수가 된다. $`\mathcal X_2\cap\mathrm{FV}(T_1,C_1)=\varnothing`과 $`X\notin\mathrm{FV}(T_1,C_1)`에 의해, $`\sigma_1`이 중요한 곳에서 이어 붙인 치환은 $`\sigma_1`과 일치한다($`\sigma_2`도 대칭적으로). 마지막으로 $`T_1=T_2\to X`를 확인한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch22-s7"
number := false
%%%

*정의 · 10분.* $`u_{\mathsf N}`에 $`\mathrm{check}`를 실행한다. 주석을 지우고 정의 22.4를 진술한 뒤, 칠판에서 예 22.3(두 가지 생성 모두)을 보인다.

*공동 증명 · 30분.* 첫 발표자는 경우 표를 써서 예 22.6을 실행한다. 둘째 발표자는 정리 22.8(c)의 second 경우(1–7단계)를 증명한다. 셋째 발표자는 $`(\dagger)`를 짚으며 정리 22.9(b)의 CT-App 이어 붙이기를 증명한다. 칠판 필수 범위는 이 두 경우이며, 나머지는 독학으로 읽는다.

*증명 검토 · 20분.* 예 22.11과 연습문제 22.3을 풀고 각 실패를 분류한다. 출현 검사를 빼면 무엇이 깨지는지, 그리고 예 22.3이 §22.6의 `let` 한계와 왜 다른지 토론한다.

*진행자 힌트.* 22.8(c)의 6단계에서는 $`[X\mapsto T]`가 먼저 작용한다. 1단계가 $`\sigma'T`를 다시 $`\sigma'X`로 바꿔 준다.

# 해답과 더 읽을거리
%%%
tag := "ch22-s8"
number := false
%%%

*22.1.* $`(\lambda x{:}\mathsf{Nat}.\mathsf{true})\,0`: 올바른 검사기는 Bool을, 결함 있는 검사기는 Nat을 돌려준다. 정리 22.2와 유일성에 의해 Nat은 틀렸다. 항등 함수는 정의역과 공역이 같으므로 이 버그를 숨긴다.

*22.2.* 공유 공급: $`x{:}X`, $`Z_1`; $`y{:}Y`, $`Z_2`; 제약 $`X\to X=\mathsf{Bool}\to Z_1`, $`Y\to Y=\mathsf{Nat}\to Z_2`, $`Z_1=\mathsf{Bool}`, $`Z_2=\mathsf{Nat}`; unify가 성공하고 타입은 Nat이다. 이름 재사용($`X`, $`Z`)은 $`X\to X=\mathsf{Bool}\to Z`, $`X\to X=\mathsf{Nat}\to Z`를 내고 $`\mathsf{Bool}=\mathsf{Nat}`에서 실패한다. 어긴 조건: $`\mathcal X_1\cap\mathcal X_2=\varnothing`.

*22.3.* $`0\ \mathsf{true}`: $`\{\mathsf{Nat}=\mathsf{Bool}\to Y\}`, 부분 경우 (iii). $`\lambda x.x\,x`: $`\{X=X\to Y\}`, 부분 경우 (i). 단일화자가 있다면 $`\mathrm{size}(\sigma'X)\ge\mathrm{size}(\sigma'X)+2`여야 한다.

*22.4.* 곱 경우는 화살표와 같다. 크기는 $`\times` 노드도 센다. 실패 (iii)에 생성자가 하나 늘어난다. CT-Pair는 결과 변수에 관한 조건을 뺀 같은 $`(\dagger)` 조건을 지닌다.

*22.5.* (1) $`x{:}X`, $`f{:}Y`, $`C=\{Y=X\to Z_1,Y=Z_1\to Z_2\}`, 주 타입 $`Z_2\to(Z_2\to Z_2)\to Z_2`. (2) 기저 후보를 덧붙이면 $`X=\mathsf{Bool}`, $`Y=\mathsf{Bool}\to\mathsf{Nat}`, $`Z_2=\mathsf{Nat}`, 이어서 $`Z_1=\mathsf{Nat}`, 이어서 $`\mathsf{Bool}=\mathsf{Nat}`: 부분 경우 (iii). 안쪽 $`f\,x`만으로는 문제가 없다. 바깥 호출이 정의역이 Bool인 $`f`에 Nat을 넘긴다. $`A\to(A\to B)\to B`의 경우 보통의 단일화는 $`A`와 $`B`를 같게 놓아 후보를 잘못 받아들이지만, $`A,B`를 고정하면 $`\mathsf{Bool}=\mathsf{Nat}`과 마찬가지로 $`A=B`가 실패한다.

*더 읽을거리.* TAPL §10.3은 검사기를 구현한다. 서브타이핑([24장](chapter-24/index.html))이 있으면 T-App 자체가 바뀐다. Robinson의 원래 단일화와 Martelli–Montanari의 규칙 기반 제시는 다른 종료성 증명을 준다. TAPL 20–21장은 무한(재귀) 타입을 다룬다.

# 출처와 형식화
%%%
tag := "ch22-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL): 제약 타입 판단 §22.3, 단일화 §22.4, 주 타입 §22.5, CT-AbsInf §22.6. 명시적 서로소 조건 $`(\dagger)`/$`(\ddagger)`와 일반화한 성질 $`G`는 공유 공급 관례를 명시하기 위해 이 책에서 정식화했다. [원전 절](lambda-card/index.html#lambda-sources)

* *정리 22.2.* 자체 진술. 종이 증명만 ([§22.2](chapter-22/index.html#ch22-s1)).
* *보조정리 22.7.* 자체 진술. Lean으로 검사됨 ([`solved_var`](lean/Unify.html#solved_var) · [§22.4](chapter-22/index.html#ch22-s3)).
* *정리 22.8.* TAPL §22.4. Lean으로 검사됨 ([`unify`](lean/Unify.html#unify), [`unify_sound`](lean/Unify.html#unify_sound), [`unify_complete`](lean/Unify.html#unify_complete) · [§22.4](chapter-22/index.html#ch22-s3)).
* *정리 22.9.* (a) TAPL §22.3; 종이 증명만. (b) 주석 달린 추상에 대해 TAPL §22.3(정리 22.3.7); CT-AbsInf로의 각색은 이 책, 종이 증명만 ([§22.5](chapter-22/index.html#ch22-s4)).
* *따름정리 22.10.* TAPL §22.5. 종이 증명만 ([§22.5](chapter-22/index.html#ch22-s4)).
