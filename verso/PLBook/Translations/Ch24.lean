-- English SHA-256: 9628a3c0313902dd2806c0baa8488d44700c12f8f55fd5def3e797a0ab082fec
-- Terminology SHA-256: d2f5674005d51e375c44c9a3007a3ea31198c6de34264a382376f534e444815f
import PLBook.Disclosure
import PLBook.Lambda.Subtyping

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "서브타이핑과 변성" =>
%%%
tag := "ch24"
file := "chapter-24"
%%%

:::chapterGuide
*이 장에서.* 레코드, `Top`, 하위 타입 관계 $`S<:T`, 포섭(`T-Sub`)을 도입하고, 함수·레코드·참조의 변성을 정하며, 포섭 아래에서 보존과 진행을 증명하고, 알고리즘적 서브타이핑의 건전성과 완전성을 보인다.

*17–23장의 한계.* 17–23장에서는 항의 타입이 항의 모양으로 정해지고 `T-App`이 두 타입이 _같기_를 요구한다. 그래서 필드 $`x`만 읽는 함수도 필드 $`y`를 함께 가진 레코드는 받지 못한다.

*이어지는 내용.* [25장](chapter-25/index.html)은 $`\mathsf{Ref}\ T`가 왜 불변이어야 하는지 보인다. [26장](chapter-26/index.html)은 명시적 전칭·존재 양화를 더하고, [29장](chapter-29/index.html)은 포섭을 2부 안전성 그림 속에 배치한다.
:::

곱과 합을 뺀 C.2–C.3에서 출발해 레코드, Top, T-Sub를 독립적으로 더한다(C.5′, 6행). let 일반화와 가변 저장소는 이 계산법의 범위 밖이며, 참조는 변성을 살펴보는 예고에 등장한다. Lean 4는 여덟 결과 중 알고리즘적 서브타이핑 동치 한 가지를 검증한다. 항의 안전성은 종이로 증명한다.

*Lean 4* · [Subtyping.lean](lean/Subtyping.html) (번호 붙은 보조정리·정리 8개 중 1개 Lean으로 검사됨: 정리 24.20 — 기본 타입, `Top`, 화살표, 서로 다른 레이블의 레코드에 대한 `SubA.refl`, `SubA.trans`, 선언적 서브타이핑과의 동치; [출처와 형식화](chapter-24/index.html#ch24-notes) 참조).

# 동기: 타입 체계는 평가보다 엄격하다
%%%
tag := "ch24-s1"
%%%

$`f=\lambda r{:}\{x{:}\mathsf{Nat}\}.\,\mathsf{succ}\ (r.x)`라 하자. 이 함수는 필드 하나만 읽는다. 여기에 필드가 둘인 레코드를 넘겨 보자.

$$`f\ \{x{=}0,\ y{=}\mathsf{true}\}\ \to\ \mathsf{succ}\ (\{x{=}0,\ y{=}\mathsf{true}\}.x)\ \to\ \mathsf{succ}\ 0.`

실행은 한 번도 막히지 않는다. 그런데 [19장](chapter-19/index.html)의 타입 규칙은 이 항을 거부한다. T-App은 인자 타입 $`\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}`이 정의역 $`\{x{:}\mathsf{Nat}\}`과 _똑같기_를 요구하기 때문이다. 타입 체계가 실행에 실제로 필요한 것보다 엄격한 셈이다.

이 문제는 원리 하나로 고친다. *안전한 대체 원리*에 따르면, 타입 $`T`의 값을 기대하는 모든 자리에 타입 $`S`의 값을 넣어도 실행이 막히지 않을 때 $`S`를 $`T`의 _하위 타입_이라 하고 $`S<:T`로 쓴다. 이 원리는 두 가지로 구현한다. 하나는 규칙으로 정의한 타입 사이의 관계 $`S<:T`이고, 다른 하나는 타입 $`S`인 항을 타입 $`T`로 쓰도록 허락하는 새 타입 규칙 하나, 곧 _포섭_이다.

엔지니어에게는 이 원리의 양면이 모두 익숙하다. 앞부분이 다른 구조체와 일치하는 C 구조체나 인터페이스를 구현한 객체는 더 작은 기술을 기대하는 자리에 쓰인다. 위험한 면도 그만큼 익숙하다. Java는 배열을 공변으로 다루어 $`\mathtt{Object[]}`를 기대하는 자리에 $`\mathtt{String[]}`을 허용하고, 그 대가로 배열에 저장할 때마다 실행 시간 검사를 해야 한다. 그 검사가 왜 필요한지는 §24.6에서 정확히 설명한다.

# 레코드, 하위 타입 관계, 포섭
%%%
tag := "ch24-s2"
%%%

이 장의 언어는 불리언·수·함수·Unit(카드 [C.2](lambda-card/index.html#lambda-c2)–[C.3](lambda-card/index.html#lambda-c3))에 레코드와 최대 타입 $`\mathsf{Top}`을 더한 것이다([C.5′](lambda-card/index.html#lambda-c5p)). 경우 나누기를 짧게 하려고 [20장](chapter-20/index.html)의 곱과 합은 뺀다. 연습문제 24.6에서 다시 넣는다.

*정의 24.1 (레코드와 Top의 구문).*

$$`T ::= \cdots\mid\mathsf{Top}\mid\{\ell_i{:}T_i\}^{i\in 1..n}\qquad t ::= \cdots\mid\{\ell_i{=}t_i\}^{i\in 1..n}\mid t.\ell\qquad v ::= \cdots\mid\{\ell_i{=}v_i\}^{i\in 1..n}`

_레이블_ $`\ell,k`는 변수와 겹치지 않는 가산 집합의 원소를 나타낸다. 한 레코드 안의 레이블은 서로 다르며, $`n=0`도 허용한다(타입이 $`\{\}`인 빈 레코드 $`\{\}`). $`l` 대신 $`\ell`을 쓰는 까닭은 [25장](chapter-25/index.html)에서 $`l`이 위치를 나타내기 때문이다. 레코드 타입은 구문 트리이므로 타입으로서 $`\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}\neq\{y{:}\mathsf{Bool},x{:}\mathsf{Nat}\}`이다. 서브타이핑이 이 둘을 양방향으로 관계 짓게 된다. $`=`나 $`:`를 담은 레코드 중괄호는 20장의 쌍 $`\{t_1,t_2\}`와 다르다.

*정의 24.2 (레코드의 평가).* 필드는 왼쪽에서 오른쪽으로 평가한다.

$$`\frac{}{\{\ell_i{=}v_i\}^{i\in1..n}.\ell_j\to v_j}\;\textsf{E-ProjRcd}\qquad\frac{t_1\to t_1'}{t_1.\ell\to t_1'.\ell}\;\textsf{E-Proj}`

$$`\frac{t_j\to t_j'}{\{\ell_i{=}v_i\}^{i\in1..j-1},\ell_j{=}t_j,\{\ell_k{=}t_k\}^{k\in j+1..n}\ \to\ \{\ell_i{=}v_i\}^{i\in1..j-1},\ell_j{=}t_j',\{\ell_k{=}t_k\}^{k\in j+1..n}}\;\textsf{E-Rcd}`

(E-Rcd의 양변에는 레코드의 바깥 중괄호가 포함되어 있다.) E-ProjRcd는 $`\ell_j`가 레이블 가운데 하나일 때만 적용된다.

*예 24.3.* E-Proj(전제는 E-PredSucc를 쓴 E-Rcd)와 E-ProjRcd를 차례로 적용하면 $`\{x{=}\mathsf{pred}\ (\mathsf{succ}\ 0),\,y{=}\mathsf{true}\}.y\to\{x{=}0,\,y{=}\mathsf{true}\}.y\to\mathsf{true}`이다. 한편 항 $`\{x{=}0\}.y`는 막힌 항이다. 정규형이지만 값이 아니다.

*정의 24.4 (레코드의 타입 규칙).*

$$`\frac{\Gamma\vdash t_i:T_i\ \text{for each }i\in1..n}{\Gamma\vdash\{\ell_i{=}t_i\}^{i\in1..n}:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{T-Rcd}\qquad\frac{\Gamma\vdash t_1:\{\ell_i{:}T_i\}^{i\in1..n}}{\Gamma\vdash t_1.\ell_j:T_j}\;\textsf{T-Proj}`

_바인더와 새 이름에 관한 약속._ 이 장의 바인더는 람다 추상뿐이다. C.3에서처럼 $`\Gamma,x{:}T`는 $`x\notin\mathrm{dom}(\Gamma)`일 때만 만들고, 필요하면 매개변수 이름을 바꾼다. 이 장의 어떤 규칙도 새 타입 변수를 도입하지 않는다. 서브타이핑을 [22장](chapter-22/index.html)의 제약 생성과 결합할 경우에는 그 장의 약속을 그대로 따른다. 곧 _새_ 타입 변수란 현재 전제에 없는 것에 그치지 않고 생성 과정 전체에서 한 번도 쓰이지 않은 변수이며, 한 규칙의 서로 다른 전제가 생성하는 변수 집합은 서로소여야 한다.

*정의 24.5 (서브타이핑).* 판단 $`S<:T`("$`S`는 $`T`의 하위 타입이다")는 아래 규칙으로 정의되는 귀납적으로 정의된 관계이다. 유한한 유도가 있을 때, 그리고 그때에만 성립한다.

$$`\frac{}{S<:S}\;\textsf{S-Refl}\qquad\frac{S<:U\quad U<:T}{S<:T}\;\textsf{S-Trans}\qquad\frac{}{S<:\mathsf{Top}}\;\textsf{S-Top}\qquad\frac{T_1<:S_1\quad S_2<:T_2}{S_1\to S_2<:T_1\to T_2}\;\textsf{S-Arrow}`

$$`\frac{}{\{\ell_i{:}T_i\}^{i\in1..n+k}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdWidth}\qquad\frac{S_i<:T_i\ \text{for each }i}{\{\ell_i{:}S_i\}^{i\in1..n}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdDepth}`

$$`\frac{\{k_j{:}S_j\}^{j\in1..n}\ \text{is a permutation of}\ \{\ell_i{:}T_i\}^{i\in1..n}}{\{k_j{:}S_j\}^{j\in1..n}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdPerm}`

너비 규칙은 끝에 붙은 필드를 잊고, 깊이 규칙은 필드 타입을 정제하며, 순열 규칙은 순서를 바꾼다. 셋을 S-Trans와 함께 쓰면 레코드 타입에서 어떤 필드든 잊고 나머지 필드를 정제할 수 있다.

*정의 24.6 (포섭이 있는 타입 판단).* 이 장의 타입 판단 $`\Gamma\vdash t:T`는 C.2–C.3의 규칙, T-Rcd, T-Proj, 그리고 다음 규칙으로 정의한다.

$$`\frac{\Gamma\vdash t:S\quad S<:T}{\Gamma\vdash t:T}\;\textsf{T-Sub}`

*예 24.7.* $`R_2=\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}`, $`R_1=\{x{:}\mathsf{Nat}\}`로 두자. T-Rcd로 $`\vdash\{x{=}0,y{=}\mathsf{true}\}:R_2`, S-RcdWidth로 $`R_2<:R_1`, T-Sub로 $`\vdash\{x{=}0,y{=}\mathsf{true}\}:R_1`을 얻고, $`\vdash f:R_1\to\mathsf{Nat}`와 T-App으로 $`\vdash f\ \{x{=}0,y{=}\mathsf{true}\}:\mathsf{Nat}`을 얻는다. 다른 길도 있다. $`R_2<:R_1`과 $`\mathsf{Nat}<:\mathsf{Nat}`에 S-Arrow를 적용하면 $`R_1\to\mathsf{Nat}<:R_2\to\mathsf{Nat}`이므로, 인자 대신 $`f`에 T-Sub를 적용해도 된다. 두 유도는 같은 판단에서 끝난다.

# 변성
%%%
tag := "ch24-s3"
%%%

*정의 24.8 (변성).* $`C[\,\cdot\,]`를 표시된 자리가 하나인 타입이라 하자. $`S<:T`이면 $`C[S]<:C[T]`일 때 그 자리는 _공변_이고, $`S<:T`이면 $`C[T]<:C[S]`일 때 _반변_이다. 건전한 체계가 $`S`와 $`T`가 서로의 하위 타입일 때에만 $`C[S]`와 $`C[T]`를 관계 지을 수 있으면 _불변_이다.

S-Arrow는 공역을 공변으로, 정의역을 반변으로 만든다. 계약으로 읽으면 이해가 쉽다. 타입이 $`T_1\to T_2`인 함수는 $`T_1` 타입 인자를 받기로 약속되어 있고 $`T_2`를 돌려주어야 한다. _더 많이_ 받고($`T_1<:S_1`) _더 적게_ 돌려주는($`S_2<:T_2`) 함수는 이 계약을 지킨다.

*예 24.9 (공변 정의역은 건전하지 않다).* S-Arrow의 첫 전제를 $`S_1<:T_1`로 바꿨다고 하자. $`g=\lambda r{:}\{x{:}\mathsf{Nat}\}.r.x`라 하면 $`\vdash g:\{x{:}\mathsf{Nat}\}\to\mathsf{Nat}`이다. S-RcdWidth로 $`\{x{:}\mathsf{Nat}\}<:\{\}`이므로 바꾼 규칙은 $`\{x{:}\mathsf{Nat}\}\to\mathsf{Nat}<:\{\}\to\mathsf{Nat}`을 주고, T-Sub와 T-App으로 $`\vdash g\ \{\}:\mathsf{Nat}`을 얻는다. 그러나 $`g\ \{\}\to\{\}.x`이고 이 항은 막혀 있다. 진행이 깨진다.

*표 24.A (타입 생성자의 변성).*

:::table +header
*
  * 생성자
  * 자리
  * 변성
  * 규칙
  * 이유
*
  * $`T_1\to T_2`
  * 정의역 $`T_1`
  * 반변
  * 규칙 S-Arrow
  * 함수는 $`T_1`을 _받는다_(입력)
*
  * $`T_1\to T_2`
  * 공역 $`T_2`
  * 공변
  * 규칙 S-Arrow
  * 함수는 $`T_2`를 _내준다_(출력)
*
  * $`\{\ell_i{:}T_i\}`
  * 필드 타입
  * 공변
  * 규칙 S-RcdDepth
  * 필드는 읽기만 한다
*
  * $`\{\ell_i{:}T_i\}`
  * 필드 집합
  * 필드가 많을수록 작다
  * 규칙 S-RcdWidth
  * 남는 필드는 읽히지 않는다
*
  * $`T_1\times T_2`, $`T_1+T_2`
  * 양쪽
  * 공변
  * 연습문제 24.6
  * 성분은 읽기만 한다
*
  * $`\mathsf{Ref}\ T`
  * 내용
  * *불변*
  * §24.6
  * 셀은 읽기_와_ 쓰기를 모두 한다
*
  * $`\mathsf{Source}\ T` / $`\mathsf{Sink}\ T`
  * 내용
  * 공변 / 반변
  * 정의 24.18
  * 읽기 전용 / 쓰기 전용 권한
:::

경험칙은 다음과 같다. 값을 만들어 내는 자리는 공변, 값을 소비하는 자리는 반변, 둘 다 하는 자리는 불변이다.

# 역전, 정준형, 치환
%%%
tag := "ch24-s4"
%%%

먼저 T-Rcd로 `{x = 0, y = true}`의 타입 `{x: Nat, y: Bool}`을 얻는다. 그 위에 폭 서브타이핑을 이용한 T-Sub 층을 얹으면 같은 항에 `{x: Nat}`을 줄 수 있다. 각 필드의 타입을 복원하려면 유도에서 포섭 층을 거슬러 올라가 레코드에 직접 타입을 준 규칙을 찾는다.

*증명 전략.* 17–20장에서는 항의 모양마다 그 모양을 결론으로 하는 타입 규칙이 정확히 하나였으므로 역전은 한 줄짜리 경우 나누기였다. T-Sub는 이 성질을 깨뜨린다. 그 결론에는 _어떤_ 모양의 항이든 올 수 있다. 마찬가지로 S-Refl과 S-Trans는 임의의 타입 쌍을 결론으로 한다. 따라서 역전은 유도에 대한 귀납법으로 증명해야 하고, 각 증명의 핵심은 추이 경우이다. [3장](chapter-03/index.html)에서처럼 귀납 성질은 아직 모르는 부분(여기서는 $`T_1,T_2`)에 대해 양화해야 한다. S-Trans 경우에 귀납가정을 미리 아무것도 알 수 없는 _중간_ 타입 $`U`에 적용하기 때문이다.

*보조정리 24.10 (서브타이핑의 역전).*

* (a) $`S<:T_1\to T_2`이면 $`S=S_1\to S_2`이고 $`T_1<:S_1`, $`S_2<:T_2`이다.
* (b) $`S<:\{\ell_i{:}T_i\}^{i\in1..n}`이면 $`S=\{k_j{:}S_j\}^{j\in1..m}`이고, 각 $`\ell_i`는 어떤 $`k_j`와 같으며, $`k_j=\ell_i`일 때마다 $`S_j<:T_i`이다.
* (c) $`B\in\{\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}\}`에 대해 $`S<:B`이면 $`S=B`이다.

*(a)의 증명.* $`S<:T`의 유도 $`D`에 대한 귀납법으로 보인다. 귀납 성질은 $`P(D)\coloneqq\forall T_1,T_2,\ T=T_1\to T_2\Rightarrow\exists S_1,S_2,\ S=S_1\to S_2\wedge T_1<:S_1\wedge S_2<:T_2`이다.

1. _S-Refl._ $`S=T_1\to T_2`이다. $`S_1=T_1`, $`S_2=T_2`로 잡고 S-Refl을 두 번 쓴다.
2. _S-Arrow._ 전제가 곧 주장이다.
3. _S-Top, S-RcdWidth, S-RcdDepth, S-RcdPerm._ 결론의 오른쪽이 $`\mathsf{Top}`이거나 레코드 타입이므로 화살표일 수 없다. $`P(D)`는 공허하게 성립한다.
4. _S-Trans._ 전제는 $`D_1:S<:U`와 $`D_2:U<:T_1\to T_2`이다. $`P(D_2)`에 의해 $`U=U_1\to U_2`이고 $`T_1<:U_1`, $`U_2<:T_2`이다.
5. 이제 $`U`가 화살표이므로 $`P(D_1)`을 $`U_1,U_2`에 적용할 수 있다. 따라서 $`S=S_1\to S_2`이고 $`U_1<:S_1`, $`S_2<:U_2`이다.
6. S-Trans로 $`T_1<:S_1`($`T_1<:U_1<:S_1`에서)과 $`S_2<:T_2`($`S_2<:U_2<:T_2`에서)를 얻는다. $`\square`

*(b)와 (c)의 증명.* 같은 귀납법을 쓴다. (b)에서는 S-Refl과 S-RcdPerm이 같은 필드 타입으로 레이블 집합을 보존하고(S-Refl 사용), S-RcdWidth는 앞의 $`n`개 레이블을 같은 타입으로 남기며, S-RcdDepth는 같은 레이블에 대해 $`S_i<:T_i`를 바로 준다. S-Trans 경우에는 레이블 포함 관계가 합성되고 필드의 하위 타입 관계가 S-Trans로 이어진다(한 레코드 안의 레이블은 서로 다르므로 $`k_j=\ell_i`에 대응하는 중간 필드가 유일하다). (c)에서 S-Refl은 $`S=B`를 준다. S-Trans 말고는 오른쪽이 $`B`인 결론을 내는 규칙이 없으며, S-Trans 경우에는 $`D_2`에 대한 귀납가정으로 $`U=B`를, 이어서 $`D_1`에 대한 귀납가정으로 $`S=B`를 얻는다. (c)는 $`\mathsf{Top}`에 대해서는 성립하지 않는다는 점에 유의하라. 모든 타입이 $`\mathsf{Top}`의 하위 타입이기 때문이다. $`\square`

*보조정리 24.11 (타입 판단의 역전).*

* (a) $`\Gamma\vdash\lambda x{:}S_1.s_2:T_1\to T_2`이고 $`x\notin\mathrm{dom}(\Gamma)`이면 $`T_1<:S_1`이고 $`\Gamma,x{:}S_1\vdash s_2:T_2`이다.
* (b) $`\Gamma\vdash\{k_j{=}t_j\}^{j\in1..m}:\{\ell_i{:}T_i\}^{i\in1..n}`이면 각 $`\ell_i`는 어떤 $`k_j`와 같고, $`k_j=\ell_i`일 때마다 $`\Gamma\vdash t_j:T_i`이다.

*(a)의 증명.* 타입 유도 $`D`에 대한 귀납법으로 보이며, 주장은 $`T_1,T_2`에 대해 양화한다.

1. _T-Abs._ 이때 $`T_1=S_1`이고 전제는 $`\Gamma,x{:}S_1\vdash s_2:T_2`이다. S-Refl을 쓴다.
2. _T-Sub._ 전제는 $`\Gamma\vdash\lambda x{:}S_1.s_2:U`와 $`U<:T_1\to T_2`이다. 보조정리 24.10(a)에 의해 $`U=U_1\to U_2`이고 $`T_1<:U_1`, $`U_2<:T_2`이다.
3. 첫 전제에 대한 귀납가정으로 $`U_1<:S_1`과 $`\Gamma,x{:}S_1\vdash s_2:U_2`를 얻는다.
4. S-Trans로 $`T_1<:S_1`을, T-Sub로 $`\Gamma,x{:}S_1\vdash s_2:T_2`를 얻는다.
5. 람다 추상을 결론으로 하는 규칙은 이 밖에 없다. $`\square`

*(b)의 증명.* 같은 틀을 따른다. T-Rcd 경우에는 레이블이 정확히 일치하고 각 필드가 T-Rcd의 전제에서 요구된 타입을 그대로 갖는다. T-Sub 경우에는 보조정리 24.10(b), 귀납가정, 그리고 각 필드에 대한 T-Sub로 주장을 얻는다. $`\square`

*보조정리 24.12 (정준형).* $`v`를 닫힌 값이라 하자.

* (a) $`\vdash v:T_1\to T_2`이면 어떤 $`x,S_1,t_2`에 대해 $`v=\lambda x{:}S_1.t_2`이다.
* (b) $`\vdash v:\{\ell_i{:}T_i\}^{i\in1..n}`이면 $`v=\{k_j{=}v_j\}^{j\in1..m}`이고 각 $`\ell_i`는 어떤 $`k_j`이다.
* (c) $`\vdash v:\mathsf{Bool}`이면 $`v\in\{\mathsf{true},\mathsf{false}\}`이고, $`\vdash v:\mathsf{Nat}`이면 $`v`는 수 값이며, $`\vdash v:\mathsf{Unit}`이면 $`v=\mathsf{unit}`이다.

*증명.* 타입 유도에 대한 귀납법. 값에 대한 유도는 그 모양에 해당하는 규칙(T-True, T-False, T-Zero, T-Succ, T-Abs, T-Unit, T-Rcd)이나 T-Sub로 끝난다. 모양에 해당하는 규칙은 Bool, Nat, 화살표, Unit, 레코드 타입 가운데 하나를 주므로, 주장한 타입과 비교하면 된다. T-Sub 경우에는 전제가 어떤 타입 $`U<:T`를 갖는다. 보조정리 24.10에 의해 $`U`의 가장 바깥 모양은 $`T`와 같으므로(화살표, $`T`의 레이블을 적어도 모두 가진 레코드 타입, 또는 $`T` 자신) 귀납가정을 적용할 수 있다. (a)에서 매개변수 타입 $`S_1`이 $`T_1`과 같을 필요는 없고 $`T_1<:S_1`만 성립한다. $`\mathsf{Top}`에 대한 항목은 두지 않는다. 모든 값의 타입이 $`\mathsf{Top}`이 될 수 있기 때문이다. $`\square`

*보조정리 24.13 (약화와 치환).*

* (a) $`\Gamma\vdash t:T`이고 $`y\notin\mathrm{dom}(\Gamma)`이면 $`\Gamma,y{:}S\vdash t:T`이다.
* (b) $`\Gamma,x{:}S\vdash t:T`이고 $`\Gamma\vdash s:S`이면 $`\Gamma\vdash[x\mapsto s]t:T`이다.

*증명.* [18장](chapter-18/index.html#ch18-s3)의 귀납법(약화 보조정리 18.9와 타입 보존 항 치환 정리 18.11)에 새 경우 셋을 더한다. T-Rcd와 T-Proj에서는 각 전제에 귀납가정을 적용한 뒤 같은 규칙을 다시 쓴다. T-Sub에서는 타입 전제에 귀납가정을 적용하고 서브타이핑 전제는 그대로 다시 쓴다. $`S<:T`는 문맥을 언급하지 않기 때문이다. $`\square`

# 보존과 진행
%%%
tag := "ch24-s5"
%%%

*정리 24.14 (보존).* 모든 $`\Gamma,t,t',T`에 대해, $`\Gamma\vdash t:T`이고 $`t\to t'`이면 $`\Gamma\vdash t':T`이다.

*정리 24.15 (진행).* 모든 $`t,T`에 대해, $`\vdash t:T`이면 $`t`는 값이거나 어떤 $`t'`에 대해 $`t\to t'`이다.

*증명 전략.* [19장](chapter-19/index.html)에서는 항의 모양마다 타입 규칙이 하나였으므로 항에 대한 경우 나누기로 충분했다. 여기서는 _타입 유도_에 대한 귀납법을 쓴다. 그러면 T-Sub는 같은 항을 더 작은 타입 $`S`에서 다루는 귀납가정을 가진 평범한 경우가 된다. 까다로운 경우는 계산 규칙 E-AppAbs와 E-ProjRcd이다. 포섭을 써서 레덱스에 타입을 주었을 수 있다. 보조정리 24.11로 포섭이 감춘 정보를 되찾는다.

*정리 24.14의 증명.* $`D:\Gamma\vdash t:T`에 대한 귀납법으로 보이며, 귀납 성질은 $`P(D)\coloneqq\forall t',\ t\to t'\Rightarrow\Gamma\vdash t':T`이다.

1. _T-Var, T-Abs, T-True, T-False, T-Zero, T-Unit._ 변수나 값에는 어떤 평가 규칙도 적용되지 않으므로 $`P(D)`는 공허하게 성립한다. T-If, T-Succ, T-Pred, T-IsZero 경우는 [17장](chapter-17/index.html)과 같다.
2. _T-Sub._ 전제는 $`D_1:\Gamma\vdash t:S`와 $`S<:T`이다. $`t\to t'`이면 $`P(D_1)`로 $`\Gamma\vdash t':S`를 얻고, T-Sub로 $`\Gamma\vdash t':T`를 얻는다.
3. _T-App, 합동 걸음._ $`t=t_1\,t_2`이고 $`\Gamma\vdash t_1:T_{11}\to T_{12}`, $`\Gamma\vdash t_2:T_{11}`이다. E-App1이나 E-App2이면 걸음을 내딛는 부분항에 귀납가정을 적용하고 T-App을 다시 쓴다.
4. _T-App, E-AppAbs._ $`t_1=\lambda x{:}S_{11}.t_{12}`, $`t_2=v_2`, $`t'=[x\mapsto v_2]t_{12}`이다. 보조정리 24.11(a)에 의해 $`T_{11}<:S_{11}`이고 $`\Gamma,x{:}S_{11}\vdash t_{12}:T_{12}`이다.
5. $`\Gamma\vdash v_2:T_{11}`과 $`T_{11}<:S_{11}`에 T-Sub를 적용하면 $`\Gamma\vdash v_2:S_{11}`이다. 보조정리 24.13(b)로 $`\Gamma\vdash[x\mapsto v_2]t_{12}:T_{12}`를 얻는다. _반변성이 효과를 보는 곳이 바로 이 단계이다._ 인자는 _기대한_ 화살표의 정의역 $`T_{11}`에서 타입이 매겨졌지만 본체는 $`S_{11}`을 기대하며, 그 틈을 $`T_{11}<:S_{11}`이 메운다.
6. _T-Rcd, E-Rcd._ 걸음을 내딛는 필드에 귀납가정을 적용하고 T-Rcd를 다시 쓴다.
7. _T-Proj, E-Proj._ $`t_1`에 귀납가정을 적용하고 T-Proj를 다시 쓴다.
8. _T-Proj, E-ProjRcd._ $`t=\{k_j{=}v_j\}^{j\in1..m}.\ell_i`이고 $`\Gamma\vdash\{k_j{=}v_j\}:\{\ell_p{:}T_p\}^{p\in1..n}`, $`T=T_i`이며, $`k_j=\ell_i`일 때 $`t'=v_j`이다. 보조정리 24.11(b)로 $`\Gamma\vdash v_j:T_i`를 얻는다. $`\square`

*정리 24.15의 증명.* $`D:\Gamma\vdash t:T`에 대한 귀납법으로 보이며, 귀납 성질은 19장과 똑같이 $`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow(t\text{ is a value}\vee\exists t',\ t\to t')`이다.

1. _T-Var._ 빈 문맥은 아무것도 묶지 않으므로 공허하게 성립한다. _값 규칙._ $`t`는 값이다.
2. _T-Sub._ 전제의 항과 문맥이 같으므로 귀납가정이 곧 주장이다.
3. _T-App._ $`t_1`이 걸음을 내디디면 E-App1이다. $`t_1`이 값이고 $`t_2`가 걸음을 내디디면 E-App2이다. 둘 다 값이면 보조정리 24.12(a)에 의해 $`t_1`은 람다 추상이고 E-AppAbs가 적용된다.
4. _T-Rcd._ 모든 필드가 값이면 $`t`는 값이다. 그렇지 않으면 값이 아닌 가장 왼쪽 필드를 $`t_j`라 하자. 그 귀납가정이 걸음을 주고, E-Rcd가 적용된다.
5. _T-Proj._ $`t=t_1.\ell_i`이고 $`\vdash t_1:\{\ell_p{:}T_p\}`이다. $`t_1`이 걸음을 내디디면 E-Proj이다. 그렇지 않으면 $`t_1`은 값이고, 보조정리 24.12(b)로 $`t_1=\{k_j{=}v_j\}`이며 $`\ell_i`가 $`k_j`들 가운데 있으므로 E-ProjRcd가 적용된다.
6. 불리언과 수 경우는 보조정리 24.12(c)를 써서 17장과 같이 처리한다. $`\square`

정리 24.14–24.15와 보조정리 24.12는 `Top`, 레코드, 포섭(T-Sub)을 더하는 독립 확장으로서 안전성 표([C.8](lambda-card/index.html#lambda-c8))의 *6행 · 서브타이핑과 레코드 · 24장*을 이룬다.

# 참조: 불변성과 읽기/쓰기 분리
%%%
tag := "ch24-s6"
%%%

[25장](chapter-25/index.html)에서는 셀을 더한다. $`\mathsf{ref}\ t`, $`{!}t`, $`t_1\mathrel{:=}t_2`와 타입 $`\mathsf{Ref}\ T`이다(카드 [C.6](lambda-card/index.html#lambda-c6)). $`\mathsf{Ref}`에는 어떤 서브타이핑 규칙을 주어야 할까? 어느 방향도 실패한다.

*예 24.16 (공변 Ref는 건전하지 않다).* $`S<:T`이면 $`\mathsf{Ref}\ S<:\mathsf{Ref}\ T`라고 해 보자. $`w=\lambda q{:}\mathsf{Ref}\ \{x{:}\mathsf{Nat}\}.\,q\mathrel{:=}\{x{=}0\}`로 두고 다음 항을 보자.

$$`t=(\lambda r{:}\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}.\ (w\ r;\ ({!}r).y))\ (\mathsf{ref}\ \{x{=}0,y{=}0\}).`

공변 규칙 아래에서는 $`\vdash t:\mathsf{Nat}`이다. 호출 $`w\ r`에서 $`\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}<:\mathsf{Ref}\ \{x{:}\mathsf{Nat}\}`로 T-Sub를 쓰면 된다. 실행은 셀 $`l`을 할당하고, $`w`를 통해 그 셀에 $`\{x{=}0\}`을 쓴 다음 $`\{x{=}0\}.y`에 이르러 막힌다. 쓰기가 _더 넓은_ 관점을 통해 이루어진 것이 문제이다.

*예 24.17 (반변 Ref는 건전하지 않다).* 이번에는 $`S<:T`이면 $`\mathsf{Ref}\ T<:\mathsf{Ref}\ S`라고 해 보자. 그러면 $`\mathsf{Ref}\ \{x{:}\mathsf{Nat}\}<:\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}`이고, $`(\lambda q{:}\mathsf{Ref}\ \{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}.({!}q).y)\ (\mathsf{ref}\ \{x{=}0\})`은 타입이 Nat이지만 $`\{x{=}0\}.y`에 이른다. 이번에는 _읽기_가 더 좁은 셀을 통해 이루어졌다.

따라서 읽기와 쓰기를 모두 하는 셀은 불변이어야 한다. 25장에서는 $`\mathsf{Ref}`에 $`S<:T`이고 $`T<:S`일 때 $`\mathsf{Ref}\ S<:\mathsf{Ref}\ T`라는 규칙(TAPL의 S-Ref) 하나만 준다. Java의 공변 배열은 예 24.16에서 막힌 상태를 실행 시간 예외로 바꾼 것이다.

*정의 24.18 (읽기·쓰기 권한, 미리 보기).* 셀의 두 권한을 각각 타입 $`\mathsf{Source}\ T`(읽기만 가능)와 $`\mathsf{Sink}\ T`(쓰기만 가능)로 나눈다.

$$`\frac{S<:T}{\mathsf{Source}\ S<:\mathsf{Source}\ T}\;\textsf{S-Source}\qquad\frac{T<:S}{\mathsf{Sink}\ S<:\mathsf{Sink}\ T}\;\textsf{S-Sink}\qquad\frac{}{\mathsf{Ref}\ T<:\mathsf{Source}\ T}\qquad\frac{}{\mathsf{Ref}\ T<:\mathsf{Sink}\ T}`

$`{!}`는 $`\mathsf{Source}\ T`에서, $`\mathrel{:=}`는 $`\mathsf{Sink}\ T`에서 타입을 매긴다. 각 권한은 따로 보면 표 24.A의 경험칙을 따른다. 이 확장의 안전성 증명은 25장의 몫이며 여기서는 다루지 않는다.

# 알고리즘적 서브타이핑
%%%
tag := "ch24-s7"
%%%

정의 24.5는 _선언적_이다. 어떤 쌍이 관계되는지는 말해 주지만 하나를 어떻게 검사하는지는 말해 주지 않는다. $`S<:T`를 아래에서 위로 판정하려면 S-Trans의 중간 타입 $`U`를 추측해야 하고, S-Refl과 T-Sub는 어떤 목표에든 적용된다.

*표 24.B (선언적 서브타이핑과 알고리즘적 서브타이핑).*

:::table +header
*
  * 측면
  * 선언적 (정의 24.5, 24.6)
  * 알고리즘적 (정의 24.19, 24.21)
*
  * 목적
  * 명세. 확장하고 추론하기 쉽다
  * 결정 절차. 재귀적 검사기
*
  * 반사성, 추이성
  * 규칙 S-Refl, S-Trans
  * 허용 가능한 성질(증명으로 보임)
*
  * 레코드
  * 규칙 셋(너비, 깊이, 순열)
  * 규칙 하나 SA-Rcd
*
  * 포섭이 일어나는 곳
  * 어디서든(T-Sub)
  * 적용에서만(TA-App)
*
  * 구문 주도성
  * 아니다
  * 그렇다. 가장 바깥 모양의 쌍 / 항의 모양마다 규칙 하나
*
  * 타입 판단의 결과
  * 어떤 타입
  * 최소 타입
:::

*정의 24.19 (알고리즘적 서브타이핑).* 판단 $`\vdash_{\mathrm a}S<:T`는 다음 규칙으로 정의한다.

$$`\frac{}{\vdash_{\mathrm a}S<:\mathsf{Top}}\;\textsf{SA-Top}\qquad\frac{B\in\{\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}\}}{\vdash_{\mathrm a}B<:B}\;\textsf{SA-Base}\qquad\frac{\vdash_{\mathrm a}T_1<:S_1\quad\vdash_{\mathrm a}S_2<:T_2}{\vdash_{\mathrm a}S_1\to S_2<:T_1\to T_2}\;\textsf{SA-Arrow}`

$$`\frac{\{\ell_i\}^{i\in1..n}\subseteq\{k_j\}^{j\in1..m}\qquad k_j=\ell_i\ \Rightarrow\ \vdash_{\mathrm a}S_j<:T_i}{\vdash_{\mathrm a}\{k_j{:}S_j\}^{j\in1..m}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{SA-Rcd}`

모든 전제는 엄격히 더 작은 타입끼리 비교하므로, 규칙을 재귀 함수 $`\mathit{subtype}(S,T)`로 읽으면 종료하는 검사기가 된다(척도: $`S`의 크기와 $`T`의 크기의 합). $`T=\mathsf{Top}`이면 검사기는 $`S`를 보기도 전에 "예"라고 답한다.

*정리 24.20 (알고리즘적 서브타이핑의 건전성과 완전성).* 레코드 안의 레이블이 서로 다른 타입들에 대해, $`S<:T`일 필요충분조건은 $`\vdash_{\mathrm a}S<:T`이다.

첫 읽기에서는 일치하는 레코드 필드 하나에서 추이성을 확인하자. 필드의 중간 타입은 가운데 레코드 타입보다 작으므로 귀납가정으로 두 필드 비교를 합성할 수 있다. 다른 필드와 화살표에도 같은 논리를 쓴다. 화살표의 인자 타입은 비교 순서가 뒤집힌다. 선언적 서브타이핑에서 알고리즘적 서브타이핑으로 갈 때는 알고리즘적 추이성으로 S-Trans를 처리하고, 역방향으로 갈 때는 레코드의 순열·폭·깊이 규칙으로 SA-Rcd를 재구성한다.

:::disclosure
심화 읽기 · 알고리즘적 서브타이핑 동치의 경우 분석

*증명.*

1. ($`\Leftarrow`) 알고리즘적 유도에 대한 귀납법. SA-Top, SA-Base, SA-Arrow는 각각 S-Top, S-Refl, S-Arrow의 사례이다. SA-Rcd에서는 $`\{k_j{:}S_j\}`와 $`\{\ell_i{:}T_i\}`의 레이블이 서로 다르고 모든 $`\ell_i`가 $`k_j`들 가운데 있으므로, S-RcdPerm으로 일치하는 필드 $`\ell_1,\ldots,\ell_n`을 순서대로 앞으로 옮기고 S-RcdWidth로 뒤의 필드를 버린 뒤 S-RcdDepth로 각 $`S_j`를 $`T_i`로 정제하며, 이를 S-Trans로 이어 붙인다.
2. ($`\Rightarrow`) 선언적 유도에 대한 귀납법. S-Refl과 S-Trans를 뺀 각 규칙은 귀납가정이 주어지면 SA-Rcd, SA-Arrow, SA-Top의 사례이다(S-RcdWidth와 S-RcdPerm의 각 필드에는 3단계의 반사성을 쓴다).
3. _반사성:_ 모든 $`S`에 대해 $`\vdash_{\mathrm a}S<:S`이다. $`S`에 대한 구조적 귀납법으로 보인다(연습문제 24.4).
4. _추이성(어려운 단계):_ $`\vdash_{\mathrm a}S<:U`이고 $`\vdash_{\mathrm a}U<:T`이면 $`\vdash_{\mathrm a}S<:T`이다. 중간 타입 $`U`의 크기에 대한 강한 귀납법을 쓰고 $`T`와 $`U`의 모양으로 경우를 나눈다. $`T=\mathsf{Top}`이면 SA-Top으로 결론짓는다. 그렇지 않으면 $`U`와 $`T`의 바깥 모양이 같고 $`S`와 $`U`도 마찬가지이다. 화살표 경우에는 $`U_1`에서 $`T_1<:U_1<:S_1`에(_순서를 뒤집어_) 귀납가정을, $`U_2`에서 $`S_2<:U_2<:T_2`에 귀납가정을 적용한다. 레코드 경우에는 레이블 포함 관계를 합성하고 각 중간 필드 타입에 귀납가정을 적용한다(연습문제 24.5). $`\square`
:::

:::disclosure
Lean 4 형식화 · `Subtyping.lean`

이 장의 전체 타입 언어(기본 타입, `Top`, 화살표, 레코드; `SubA`의 건전성은 정의 24.1과 같이 서로 다른 레코드 레이블을 전제)에 대해 Lean으로 검사됨:

```signature
theorem PLBook.Lambda.Subtyping.SubA.refl
    (S : PLBook.Lambda.Subtyping.Ty) :
    PLBook.Lambda.Subtyping.SubA S S
```

```signature
theorem PLBook.Lambda.Subtyping.SubA.trans
    {S U T : PLBook.Lambda.Subtyping.Ty}
    (hSU : PLBook.Lambda.Subtyping.SubA S U)
    (hUT : PLBook.Lambda.Subtyping.SubA U T) :
    PLBook.Lambda.Subtyping.SubA S T
```

```signature
theorem PLBook.Lambda.Subtyping.sub_to_subA
    {S T : PLBook.Lambda.Subtyping.Ty} :
    PLBook.Lambda.Subtyping.Sub S T →
    PLBook.Lambda.Subtyping.SubA S T
```

```signature
theorem PLBook.Lambda.Subtyping.subA_to_sub
    {S T : PLBook.Lambda.Subtyping.Ty}
    (h : PLBook.Lambda.Subtyping.SubA S T)
    (hS : S.DistinctLabels) (hT : T.DistinctLabels) :
    PLBook.Lambda.Subtyping.Sub S T
```

```signature
theorem PLBook.Lambda.Subtyping.sub_iff_subA
    {S T : PLBook.Lambda.Subtyping.Ty}
    (hS : S.DistinctLabels) (hT : T.DistinctLabels) :
    PLBook.Lambda.Subtyping.Sub S T ↔
    PLBook.Lambda.Subtyping.SubA S T
```

`SubA.trans`는 위 4단계 및 연습문제 24.5와 동일하게 중간 타입 `U`의 크기에 대한 강한 귀납법으로 증명된다. [Subtyping.lean에서 전체 증명 보기](lean/Subtyping.html#sub_iff_subA)
:::

*정의 24.21 (알고리즘적 타입 판단, if 없는 부분 언어).* $`\Gamma\vdash_{\mathrm a}t:T`는 선언적 체계에서 T-Sub를 빼고, T-App을 다음 규칙으로 바꾸며,

$$`\frac{\Gamma\vdash_{\mathrm a}t_1:T_{11}\to T_{12}\quad\Gamma\vdash_{\mathrm a}t_2:T_2\quad\vdash_{\mathrm a}T_2<:T_{11}}{\Gamma\vdash_{\mathrm a}t_1\,t_2:T_{12}}\;\textsf{TA-App}`

T-Succ, T-Pred, T-IsZero의 인자 전제는 $`\vdash_{\mathrm a}T_1<:\mathsf{Nat}`으로 검사한 규칙들로 이루어진다(보조정리 24.10(c)에 의해 이는 $`T_1=\mathsf{Nat}`을 뜻한다). 조건식에는 두 가지 타입의 최소 공통 상위 타입(_이음_)이 필요하며, 연습문제 24.7에서 정의한다.

*정리 24.22 (최소 타입; 진술).* if 없는 부분 언어에서 (i) $`\Gamma\vdash_{\mathrm a}t:T`이면 $`\Gamma\vdash t:T`이고, (ii) $`\Gamma\vdash t:T`이면 $`S<:T`인 어떤 $`S`에 대해 $`\Gamma\vdash_{\mathrm a}t:S`이다. _증명 착상:_ (i)은 T-App 앞에 T-Sub를 끼워 넣는 귀납법으로, (ii)는 선언적 유도에 대한 귀납법으로 보이며 T-App 경우에 보조정리 24.10(a)와 정리 24.20을 쓴다. 이 장에서는 이 개요만 제시한다.

# 범위, 반례, 다음으로 가는 다리
%%%
tag := "ch24-s8"
%%%

_증명한 것._ 정의역이 반변이고(예 24.9) 셀이 불변이면(예 24.16–24.17), 포섭을 더해도 함수·레코드·Top에 대한 타입 안전성이 유지된다. 평가는 타입을 들여다보지 않으므로, 값을 어떤 타입으로 보든 그 실행은 하나이다. 이것이 서브타이핑의 _포함_ 해석이다.

*표 24.C ($`S<:T`의 두 가지 해석).*

:::table +header
*
  * 측면
  * 포함 (이 장)
  * 강제 변환
*
  * 의미
  * $`S`의 모든 값이 _곧_ $`T`의 값이다
  * 변환 함수 $`S\to T`를 끼워 넣는다
*
  * 실행 시간 비용
  * 없다
  * 변환 비용(예: Nat에서 Float로)
*
  * 새로운 증명 의무
  * 없다
  * 일관성: 모든 유도가 같은 변환을 끼워 넣어야 한다
*
  * 예
  * 레코드 너비
  * 수 확장
:::

_증명하지 않은 것._ if를 포함한 전체 언어의 결정 가능성(연습문제 24.7의 이음과 화살표 정의역의 만남이 필요하다), 다형성과 서브타이핑의 결합($`F_{<:}`. 완전한 서브타이핑은 결정 불가능하다고 알려져 있다. 더 읽을거리 참고), 재귀 타입([21장](chapter-21/index.html)의 타입은 여기서 관계 짓지 않는다).

_다리._ [25장](chapter-25/index.html)은 저장소 타입으로 셀에 타입을 매기며, 여기서 논증한 불변성을 그대로 쓴다. [26장](chapter-26/index.html)은 $`\forall X.T`를 도입하는데, 유계 양화 $`\forall X{<:}U.T`는 그곳에서 언급만 한다. [29장](chapter-29/index.html)은 T-Sub, T-Rcd, T-Proj와 함께 2부의 안전성 표 행들을 모은다.

# 연습문제
%%%
tag := "ch24-ex"
number := false
%%%

*24.1.* (★) $`\{x{:}\mathsf{Nat}\}\to\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}<:\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}\to\{x{:}\mathsf{Nat}\}`을 유도하라. _힌트:_ S-Arrow 한 번, 각 전제에서 S-RcdWidth 한 번.

*24.2.* (★) $`\{x{:}\mathsf{Nat}\}`과 $`\{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}`에 대한 $`\mathsf{Source}`, $`\mathsf{Sink}`, $`\mathsf{Ref}` 사이에서 정의 24.18과 S-Trans로 관계되는 비반사 여덟 쌍을 모두 나열하라. _힌트:_ 먼저 표 24.A를 확인하라.

*24.3.* (★★) 카드 C.6의 규칙을 써서 예 24.16의 걸음 전체를 저장소와 함께 적고, 처음으로 막히는 항을 찾아라. _힌트:_ 순차 합성 $`t_1;t_2`는 적용의 약어이다(C.3).

*24.4.* (★★) $`\vdash_{\mathrm a}`의 반사성을 증명하라. _힌트:_ $`S`에 대한 구조적 귀납법. $`\mathsf{Top}`에는 SA-Top을 쓴다.

*24.5.* (★★★) $`\vdash_{\mathrm a}`의 추이성(정리 24.20의 4단계)을 증명하라. _힌트:_ $`U`의 크기에 대해 귀납하라. SA-Rcd가 레이블 포함 관계를 합성하는 이유를 설명하라.

*24.6.* (★★) 공변 규칙 S-Prod와 S-Sum을 가진 곱과 합을 더하고, 보조정리 24.10–24.12와 정리 24.14–24.15의 경우를 확장하라. _힌트:_ 보조정리 24.13(b)를 T-Sub와 함께 써야 하는 경우는 E-CaseInl/E-CaseInr뿐이다.

*24.7.* (★★★) 이음 $`S\vee T`와 부분 만남 $`S\wedge T`를 상호 재귀로 정의하고, $`S,T<:S\vee T`와 그것이 최소임을 증명하라. 그런 다음 TA-If를 제시하라. _힌트:_ $`\mathsf{Bool}\vee\mathsf{Nat}=\mathsf{Top}`이다. 화살표의 이음에는 정의역의 만남이 필요하며, 그 만남이 존재하지 않으면 이음은 $`\mathsf{Top}`이다.

::::proofExercise
(a) 귀납 성질 $`P(D)`를 명시적으로 적고 S-Trans의 모든 쓰임을 짚으면서 보조정리 24.10(a)를 완전히 증명하라. (b) 정리 24.14의 T-App / E-AppAbs 경우를 증명하고 반변성이 쓰이는 정확한 단계를 짚어라. (c) $`U`의 크기에 대한 강한 귀납법으로 정리 24.20의 4단계($`\vdash_{\mathrm a}`의 추이성)를 완성하라.

:::disclosure
증명 개요

보조정리 24.10(a): S-Trans에서 $`P(D_2)`로 $`U=U_1\to U_2`를 알아낸 뒤 $`P(D_1)`을 쓸 수 있도록 $`T_1,T_2`를 $`P(D)` 안에서 양화한다. 정리 24.14 (E-AppAbs): 보조정리 24.11(a)로 $`T_{11}<:S_{11}`과 $`\Gamma,x{:}S_{11}\vdash t_{12}:T_{12}`를 얻고, T-Sub로 $`v_2`를 $`T_{11}`에서 $`S_{11}`로 올린 뒤 보조정리 24.13(b)로 치환한다. 정리 24.20 4단계: $`T`와 $`U`로 경우를 나누며, 화살표는 정의역 방향을 뒤집고($`T_1<:U_1<:S_1`), 레코드는 레이블 조회를 합성한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch24-seminar"
number := false
%%%

*정의 · 10분.* 정의 24.5와 24.8: 칠판에 S-Arrow와 S-RcdWidth를 적고 예 24.9(공변 정의역이 막힘)와 예 24.16–24.17(공변·반변 Ref 모두 막힘)을 확인한다.

*공동 증명 · 30분.* 칠판에서 보조정리 24.10(a)와 보조정리 24.11(a)를 증명한 뒤, 정리 24.14의 4–5단계를 따라가며 반변성이 $`T_{11}<:S_{11}`을 잇는 지점을 본다. 알고리즘적 추이성(정리 24.20, 4단계)의 화살표 경우로 마무리한다.

*증명 검토 · 20분.* 정리 24.20의 1단계에서 S-RcdPerm, S-RcdWidth, S-RcdDepth가 어떻게 결합하는지 확인하고, 표 24.B를 `Subtyping.lean`과 비교한다. 보조정리 24.12–24.13과 정리 24.15의 나머지 경우는 독학으로 읽는다.

*진행자 힌트.* T-Sub가 타입을 바꾸는데도 정리 24.14에서 타입 유도에 대한 단순 구조적 귀납법이 통하는 이유를 물어보라. T-Sub는 항을 바꾸지 않으므로 그 전제가 유도로서 엄격히 작다.

# 해답과 더 읽을거리
%%%
tag := "ch24-sol"
number := false
%%%

*24.1.* $`R_2=\{x{:}\mathsf{Nat},y{:}\mathsf{Bool}\}`, $`R_1=\{x{:}\mathsf{Nat}\}`라 쓰자. S-RcdWidth로 $`R_2<:R_1`을 얻고, 반변 정의역과 공변 공역 양쪽에 $`R_2<:R_1`을 넣어 S-Arrow를 적용하면 $`R_1\to R_2<:R_2\to R_1`이다.

*24.2.* $`R_2=\{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}`, $`R_1=\{x{:}\mathsf{Nat}\}`라 쓰면 $`R_2<:R_1`이다. 비반사 여덟 쌍은 변성 두 쌍 $`\mathsf{Source}\ R_2<:\mathsf{Source}\ R_1`과 $`\mathsf{Sink}\ R_1<:\mathsf{Sink}\ R_2`, 직접 권한 주입 네 쌍 $`\mathsf{Ref}\ R_1<:\mathsf{Source}\ R_1`, $`\mathsf{Ref}\ R_2<:\mathsf{Source}\ R_2`, $`\mathsf{Ref}\ R_1<:\mathsf{Sink}\ R_1`, $`\mathsf{Ref}\ R_2<:\mathsf{Sink}\ R_2`, 그리고 추이적 두 쌍 $`\mathsf{Ref}\ R_2<:\mathsf{Source}\ R_1`과 $`\mathsf{Ref}\ R_1<:\mathsf{Sink}\ R_2`이다.

*24.3.* 빈 저장소 $`\varnothing`에서 시작해 `ref {x=0, y=0}`이 새 위치 $`l`을 할당하여 $`\mu_1=(l\mapsto\{x{=}0,y{=}0\})`가 된다. β-축약이 $`r`에 $`l`을 치환하고, $`w\ l`이 $`l`을 $`\mu_2=(l\mapsto\{x{=}0\})`로 갱신하고 `unit`을 돌려준다. 순차 합성이 `unit`을 버리고, $`(!l).y`가 $`\mu_2`에서 $`l`을 역참조하여 막힌 항 $`\{x{=}0\}.y`에 이른다.

*24.4.* $`S`에 대한 구조적 귀납법: Top은 SA-Top, 기본 타입은 SA-Base, $`S_1\to S_2`는 두 귀납가정에 SA-Arrow, $`\{\ell_i{:}S_i\}`는 모든 레이블이 존재하고 귀납가정으로 각 $`\vdash_{\mathrm a}S_i<:S_i`이므로 SA-Rcd를 쓴다(`Subtyping.lean`의 `SubA.refl` 참고).

*24.5.* $`\mathrm{size}(U)`에 대한 강한 귀납법: $`T=\mathsf{Top}`이면 바로 SA-Top이다. 그렇지 않으면 $`T`가 $`U`와 $`S`의 바깥 모양을 정한다. 기본 타입은 같고, 화살표는 정의역 방향을 뒤집어($`\mathrm{size}(U_1)<\mathrm{size}(U)`인 $`U_1`에서 $`T_1<:U_1<:S_1`) 공역 방향은 유지하며($`U_2`에서 $`S_2<:U_2<:T_2`), 레코드는 레이블 조회를 합성한다($`\ell_i`가 $`U`에 크기가 엄격히 작은 타입 $`U_r`로 나타나므로 $`S`에도 $`S_j<:U_r<:T_i`로 나타난다). `Subtyping.lean`의 `SubA.trans` 참고.

*24.6.* S-Prod는 $`S_1<:T_1`과 $`S_2<:T_2`일 때 $`S_1\times S_2<:T_1\times T_2`를, S-Sum은 같은 전제로 $`S_1+S_2<:T_1+T_2`를 관계 짓는다. 역전과 정준형은 화살표·레코드 경우를 본뜬다. 보존에서 E-Proj1/E-Proj2는 쌍의 역전을 쓰고, E-CaseInl/E-CaseInr는 보조정리 24.13(b)를 부르기 전에 T-Sub로 내부 값을 끌어올린다.

*24.7.* 기본 타입의 이음은 같으면 자기 자신, 다르면 $`\mathsf{Top}`이다. $`S\vee\mathsf{Top}=\mathsf{Top}\vee T=\mathsf{Top}`이며, 레코드의 이음은 공통 레이블 집합에서 일치하는 필드 타입의 이음을 취한다. 화살표의 이음은 정의역의 만남 $`S_1\wedge T_1`이 존재하면 $`(S_1\wedge T_1)\to(S_2\vee T_2)`, 그렇지 않으면 $`\mathsf{Top}`이다. TA-If는 $`\vdash_{\mathrm a}T_1<:\mathsf{Bool}`을 요구하고 $`T_2\vee T_3`을 돌려준다.

*더 읽을거리.* Pierce의 _Types and Programming Languages_ 15장(Subtyping)과 16장(Metatheory of Subtyping)은 더 많은 구성 요소를 다루며 같은 길을 따라가고, 이음/만남 알고리즘과 Source/Sink 분리도 포함한다. Cardelli의 _A Semantics of Multiple Inheritance_(1988)는 이런 형태의 레코드 서브타이핑을 처음 도입했다. Pierce와 Sangiorgi는 이동 프로세스의 타입과 서브타이핑에 관한 연구에서 채널에 대한 읽기/쓰기 권한 타입을 도입했다. Harper의 _Practical Foundations for Programming Languages_는 서브타이핑을 강제 변환 의미론과 함께 다룬다. 완전한 $`F_{<:}`의 결정 불가능성은 Pierce(1992/1994)의 결과이다.

# 출처와 형식화
%%%
tag := "ch24-notes"
number := false
%%%

Pierce, _Types and Programming Languages_, 15장(서브타이핑, 변성, 보존과 진행, Source/Sink)과 16장(알고리즘적 서브타이핑, 최소 타입, 이음과 만남). [원전 절](lambda-card/index.html#lambda-sources)

* *보조정리 24.10.* TAPL 보조정리 15.3.1에 대응. 종이 증명만 ([§24.4](chapter-24/index.html#ch24-s4)).
* *보조정리 24.11.* TAPL 보조정리 15.3.2에 대응. 종이 증명만 ([§24.4](chapter-24/index.html#ch24-s4)).
* *보조정리 24.12.* TAPL 보조정리 15.3.5에 대응. 종이 증명만 ([§24.4](chapter-24/index.html#ch24-s4)).
* *보조정리 24.13.* TAPL 보조정리 15.3.6에 대응. 종이 증명만 ([§24.4](chapter-24/index.html#ch24-s4)).
* *정리 24.14.* TAPL 정리 15.3.3에 대응. 종이 증명만 ([§24.5](chapter-24/index.html#ch24-s5)).
* *정리 24.15.* TAPL 정리 15.3.4에 대응. 종이 증명만 ([§24.5](chapter-24/index.html#ch24-s5)).
* *정리 24.20.* TAPL §16.1에 대응. 이 장의 타입 언어(기본 타입, `Top`, 화살표, 서로 다른 레이블의 레코드)에 대해 Lean으로 검사됨 ([`SubA.refl`](lean/Subtyping.html#SubA.refl), [`SubA.trans`](lean/Subtyping.html#SubA.trans), [`sub_to_subA`](lean/Subtyping.html#sub_to_subA), [`subA_to_sub`](lean/Subtyping.html#subA_to_sub), [`sub_iff_subA`](lean/Subtyping.html#sub_iff_subA) · [§24.7](chapter-24/index.html#ch24-s7)).
* *정리 24.22.* TAPL §16.2에 대응(진술과 증명 착상만). 종이 증명만 ([§24.7](chapter-24/index.html#ch24-s7)).

Lean 모듈: [PLBook/Lambda/Subtyping.lean](lean/Subtyping.html). 항 수준 타입 판단과 평가(보조정리 24.11–24.13, 정리 24.14–24.15, 24.22)는 종이 증명으로 남아 있다.
