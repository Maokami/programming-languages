-- English SHA-256: 12a76ca2f9a8603ef14fed85538117f5972f98c266c8a3ea9a62caa1365346b7
-- Terminology SHA-256: cd6d2036241c48343985c3220f673b0b0b64d6e27a746329db1b459045314aeb
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "선형 타입과 소유권 타입" =>
%%%
tag := "ch28"
file := "chapter-28"
%%%

:::chapterGuide
*이 장에서.* 2부 · 제어와 효과. 문맥의 구조 규칙을 명시적으로 드러내고, 약화와 축약을 제거해 이중 문맥 선형 람다 계산([C.9](lambda-card/index.html#lambda-c9))을 세우며, 선형 치환과 자원 안전성을 증명하고 선형·아핀 타입을 Rust 소유권 모형과 대조한다.

*18–27장의 한계.* [18장](chapter-18/index.html) 이후의 타입 규칙은 모두 변수를 몇 번이든 쓰도록 허용한다. 약화([18장, 보조정리 18.9](chapter-18/index.html#ch18-s2))와 암묵적 문맥 복사가 타입 체계를 값의 사용 횟수에 눈멀게 만든다. [25장](chapter-25/index.html)은 한 셀의 별칭이 타입 안전성에 문제가 없음을 보였지만, “이 셀을 누가 해제해도 되는가”라는 질문에는 답하지 못한다.

*이어지는 내용.* [29장](chapter-29/index.html)은 타입 안전성이 무엇을 보장하고 무엇을 보장하지 않는지 모은다. 이 장은 같은 진행·보존 증명 틀로 얻는 두 번째 보장, 곧 _자원 안전성_을 마련한다.
:::

작은 타입 함수 계산법을 바탕으로 독립적인 부분구조 계산법을 세운다(C.9, 10행). 무제한 문맥과 선형 문맥을 구분해 자원을 정확히 한 번 쓰는지 확인한다. 아핀 변형에서는 자원을 버려도 된다. 앞 장의 저장소와 제어 연산은 이 규칙에 포함하지 않는다. 여섯 결과 모두 종이로 다루며 Lean 4 검증 항목은 없다. 자원 안전성은 이 계산법에 대한 결과다.

*Lean 4* · 종이 증명만 (번호 붙은 보조정리·정리·따름정리 6개: 보조정리 28.11–28.14, 정리 28.15, 따름정리 28.17; [출처와 형식화](chapter-28/index.html#ch28-notes) 참고).

# 동기: 정확히 한 번 써야 하는 자원
%%%
tag := "ch28-s1"
%%%

엔지니어가 다루는 값 가운데에는 마음대로 복사할 수 없는 것이 많다.

* *메모리.* 힙 블록은 정확히 한 번 해제해야 한다. 한 번도 해제하지 않으면 누수가 생기고, 두 번 해제하면 할당기가 망가지며, 해제한 뒤에 쓰면 쓰레기 값을 읽는다.
* *락.* 획득한 락은 모든 경로에서 정확히 한 번 놓아야 한다.
* *핸들.* 파일 디스크립터, DMA 버퍼, 하드웨어 채널은 한 번 닫아야 하며, 닫은 뒤에는 누구도 쓰면 안 된다.

[17–26장](chapter-17/index.html)(카드 [C.2](lambda-card/index.html#lambda-c2)–[C.6](lambda-card/index.html#lambda-c6))의 타입 있는 언어로는 이런 규율을 하나도 표현할 수 없다. 항

$$`\lambda h{:}\mathsf{Handle}.\ \{\mathsf{close}\ h,\ \mathsf{close}\ h\}`

은 T-Abs와 T-Pair로 타입이 붙는다. 문맥 $`h{:}\mathsf{Handle}`이 두 전제에 그대로 복사되기 때문이다. 항 $`\lambda h{:}\mathsf{Handle}.\ \mathsf{unit}`에도 타입이 붙는다. T-Unit은 문맥을 무시하는데, 이것이 바로 약화가 말하는 내용이다.

이 장의 질문은 다음과 같다. _타입 체계의 어떤 규칙이 변수의 복제와 폐기를 허용하며, 그 규칙을 없애면 무엇을 얻는가?_ 답은 이 허용이 세 개의 *구조 규칙*에서 나오며, 이 규칙이 없는 계산 체계에서는 보통의 타입 안전성으로는 표현조차 할 수 없는 정리—모든 선형 변수가 정확히 한 번 쓰인다는 정리—를 증명할 수 있다는 것이다.

# 구조 규칙을 드러내기
%%%
tag := "ch28-s2"
%%%

카드 [C.3](lambda-card/index.html#lambda-c3)의 표현에서 문맥의 구조적 성질은 _허용 가능한_ 성질이다. 규칙으로 적지 않고 보조정리로 증명한다. [18장](chapter-18/index.html#ch18-s2)은 순열(보조정리 18.7)과 약화(보조정리 18.9)를 증명했고, 축약은 T-App과 T-If가 모든 전제에 같은 $`\Gamma`를 넘긴다는 사실 속에 숨어 있다. 이 성질들을 없애려면 먼저 명시적 규칙으로 드러내야 한다.

*정의 28.1 (구조 규칙).* 문맥을 열로 다루는 타입 판단 $`\Gamma\vdash t:T`에 대한 세 구조 규칙은 다음과 같다.

$$`\frac{\Gamma_1,y{:}U,x{:}S,\Gamma_2\vdash t:T}{\Gamma_1,x{:}S,y{:}U,\Gamma_2\vdash t:T}\;\textsf{S-Exch}\qquad
\frac{\Gamma\vdash t:T}{\Gamma,x{:}U\vdash t:T}\;\textsf{S-Weak}\qquad
\frac{\Gamma,x_1{:}U,x_2{:}U\vdash t:T}{\Gamma,x{:}U\vdash [x_1\mapsto x][x_2\mapsto x]t:T}\;\textsf{S-Contr}`

단, S-Weak와 S-Contr에서 $`x\notin\mathrm{dom}(\Gamma)`이다.

*예 28.2.* C.3 체계에서 판단 $`h{:}\mathsf{Handle}\vdash\{\mathsf{close}\ h,\mathsf{close}\ h\}:\mathsf{Unit}\times\mathsf{Unit}`은 이렇게 읽을 수 있다. 먼저 각 변수를 한 번씩 쓰는 $`h_1{:}\mathsf{Handle},h_2{:}\mathsf{Handle}\vdash\{\mathsf{close}\ h_1,\mathsf{close}\ h_2\}:\mathsf{Unit}\times\mathsf{Unit}`을 유도하고, 여기에 S-Contr를 적용한다. 마찬가지로 $`h{:}\mathsf{Handle}\vdash\mathsf{unit}:\mathsf{Unit}`은 $`\vdash\mathsf{unit}:\mathsf{Unit}` 다음에 S-Weak를 적용한 것이다. 곧 “두 번 닫기”가 _바로_ 축약이고, “한 번도 닫지 않기”가 _바로_ 약화이다.

*정의 28.3 (부분구조 타입 체계).* S-Exch, S-Weak, S-Contr 가운데 적어도 하나를 (어떤 타입들에 대해) 빼 버린 타입 체계를 *부분구조*(substructural) 타입 체계라 한다. 표 28.1은 표준적인 체계들을 요약한다.

*표 28.1 (부분구조 타입 체계의 분류).*

:::table +header
*
  * 체계
  * 교환
  * 약화(폐기)
  * 축약(복사)
  * 변수에 대한 규율
*
  * 보통 체계(무제한, C.3)
  * 있음
  * 있음
  * 있음
  * 횟수 제한 없음
*
  * 아핀
  * 있음
  * 있음
  * 없음
  * 많아야 한 번
*
  * 관련
  * 있음
  * 없음
  * 있음
  * 적어도 한 번
*
  * 선형
  * 있음
  * 없음
  * 없음
  * 정확히 한 번
*
  * 순서
  * 없음
  * 없음
  * 없음
  * 정확히 한 번, 순서대로
:::

이 장은 선형 타입을 자세히 전개하고 §28.7에서 아핀 타입을 다룬다. 관련 체계와 순서 체계는 전체 지도를 보여 주려고 포함했다.

# 선형 람다 계산
%%%
tag := "ch28-s3"
%%%

교환은 유지한다. 따라서 문맥을 변수가 서로 다른 바인딩들의 유한 _집합_으로 다룬다([18장](chapter-18/index.html#ch18-s2)에서는 순열이 허용 가능한 성질이었는데, 여기서는 아예 문맥의 정의에 넣어 둔다). 선형 부분에서는 약화와 축약을 없애고, 무제한 사용은 명시적 양상 $`!`를 통해 되찾는다.

*정의 28.4 (선형 타입과 항의 구문).*

$$`T ::= \mathsf{Unit}\mid \mathsf{Bool}\mid T\multimap T\mid T\otimes T\mid\ !T`

$$`t ::= x\mid \mathsf{unit}\mid \mathsf{true}\mid\mathsf{false}\mid \mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid \lambda x{:}T.t\mid t\ t\mid \{t,t\}\mid \mathsf{let}\ \{x,y\}=t\ \mathsf{in}\ t\mid\ !t\mid \mathsf{let}\ !x=t\ \mathsf{in}\ t`

$$`v ::= \mathsf{unit}\mid\mathsf{true}\mid\mathsf{false}\mid \lambda x{:}T.t\mid \{v,v\}\mid\ !t`

$`T_1\multimap T_2`(“롤리팝”)는 *선형 함수*의 타입이다. 선형 함수는 인자를 정확히 한 번 쓴다. $`T_1\otimes T_2`는 *텐서* 쌍이다. 두 성분은 패턴 $`\mathsf{let}\ \{x,y\}=t_1\ \mathsf{in}\ t_2`로 함께 소비되며, 이 패턴은 $`t_2` 안에서 $`x`와 $`y`를 묶는다. 사영 $`t.1`, $`t.2`는 두지 않는다. 사영을 하면 다른 성분이 버려지기 때문이다. $`!T`(“물론 $`T`”)는 *무제한* 값의 타입이고, $`\mathsf{let}\ !x=t_1\ \mathsf{in}\ t_2`는 $`t_2` 안에서 $`x`를 무제한 변수로 묶는다. 자유 변수 $`\mathrm{FV}`, 알파 동치, 포획 회피 치환은 [C.1](lambda-card/index.html#lambda-c1)/[C.3](lambda-card/index.html#lambda-c3)을 확장하며 두 `let` 형태는 바인더이다.

_$`!` 표기에 관한 주의._ 선형 양상 $`!T`와 승격 형태 $`!t`는 [C.6](lambda-card/index.html#lambda-c6)의 참조 역참조 연산자 $`{!}t`와 무관하다. 참조와 선형 양상을 함께 다루는 곳(§28.9와 연습문제 28.7)에서는 역참조에 C.6의 띄어쓰기 $`{!}r`을 유지하고 양상은 $`!T`, $`!t`, $`\mathsf{let}\ !x=\cdots`처럼 적는다.

*정의 28.5 (이중 문맥과 문맥 분할).* 판단은 $`\Delta;\Gamma\vdash t:T` 꼴이며 다음을 만족한다.

* $`\Delta`는 *무제한 문맥*으로, 0번을 포함해 몇 번이든 쓸 수 있는 바인딩 $`x{:}T`들의 모임이다.
* $`\Gamma`는 *선형 문맥*으로, 정확히 한 번 써야 하는 바인딩들의 모임이다.
* $`\mathrm{dom}(\Delta)\cap\mathrm{dom}(\Gamma)=\varnothing`이다.

$`\Gamma=\Gamma_1\cup\Gamma_2`이고 $`\mathrm{dom}(\Gamma_1)\cap\mathrm{dom}(\Gamma_2)=\varnothing`일 때 $`\Gamma=\Gamma_1\uplus\Gamma_2`로 쓰고 이를 *문맥 분할*이라 한다. 모든 선형 바인딩은 정확히 한쪽으로만 간다. 문맥은 변수가 서로 다른 유한 집합이므로, 서로소 합 $`\uplus`은 항등원 $`\varnothing`을 가지며 참여하는 정의역들이 쌍마다 서로소일 때마다 교환법칙과 결합법칙을 만족한다. 곧 $`(\Gamma_a\uplus\Gamma_b)\uplus\Gamma_c`가 정의되면 $`\Gamma_a\uplus(\Gamma_b\uplus\Gamma_c)`와 $`(\Gamma_a\uplus\Gamma_c)\uplus\Gamma_b`도 정의되어 그와 같다.

_바인더와 새 이름에 관한 규약._ 아래의 바인더 규칙은 $`\Gamma`나 $`\Delta`에 변수 $`x`를 덧붙인다. C.3과 마찬가지로 이 확장은 $`x\notin\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)`일 때만 만들 수 있으며, 필요하면 묶인 변수의 이름을 바꾼다. 아래 증명(보조정리 28.11)에서 _새_ 변수를 고른다는 말은 만들고 있는 유도 전체 어디에도 나타나지 않는 변수를 고른다는 뜻이고, 두 전제가 새 변수를 도입할 때는 도입된 두 변수 집합이 서로소이며 모든 문맥과도 서로소이다.

*정의 28.6 (선형 타입 규칙; [C.9](lambda-card/index.html#lambda-c9)).*

$$`\frac{}{\Delta;\,x{:}T\vdash x:T}\;\textsf{L-Var}\qquad
\frac{x{:}T\in\Delta}{\Delta;\,\varnothing\vdash x:T}\;\textsf{L-UVar}`

$$`\frac{}{\Delta;\varnothing\vdash\mathsf{unit}:\mathsf{Unit}}\;\textsf{L-Unit}\qquad
\frac{}{\Delta;\varnothing\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{L-True}\qquad
\frac{}{\Delta;\varnothing\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{L-False}`

$$`\frac{\Delta;\Gamma_1\vdash t_1:\mathsf{Bool}\quad \Delta;\Gamma_2\vdash t_2:T\quad \Delta;\Gamma_2\vdash t_3:T}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T}\;\textsf{L-If}`

$$`\frac{\Delta;\Gamma,x{:}T_1\vdash t_2:T_2}{\Delta;\Gamma\vdash\lambda x{:}T_1.t_2:T_1\multimap T_2}\;\textsf{L-Abs}\qquad
\frac{\Delta;\Gamma_1\vdash t_1:T_{11}\multimap T_{12}\quad\Delta;\Gamma_2\vdash t_2:T_{11}}{\Delta;\Gamma_1\uplus\Gamma_2\vdash t_1\,t_2:T_{12}}\;\textsf{L-App}`

$$`\frac{\Delta;\Gamma_1\vdash t_1:T_1\quad\Delta;\Gamma_2\vdash t_2:T_2}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\{t_1,t_2\}:T_1\otimes T_2}\;\textsf{L-Pair}\qquad
\frac{\Delta;\Gamma_1\vdash t_1:T_1\otimes T_2\quad\Delta;\Gamma_2,x{:}T_1,y{:}T_2\vdash t_2:T}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{let}\ \{x,y\}=t_1\ \mathsf{in}\ t_2:T}\;\textsf{L-LetPair}`

$$`\frac{\Delta;\varnothing\vdash t:T}{\Delta;\varnothing\vdash\ !t:\ !T}\;\textsf{L-Bang}\qquad
\frac{\Delta;\Gamma_1\vdash t_1:\ !T_1\quad \Delta,x{:}T_1;\Gamma_2\vdash t_2:T}{\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{let}\ !x=t_1\ \mathsf{in}\ t_2:T}\;\textsf{L-LetBang}`

조건문의 가드는 $`\Gamma_1`을 사용한다. L-If는 그와 서로소인 몫 $`\Gamma_2`로 두 가지를 모두 검사한다. 몫 $`\Gamma_2`에 선형 바인딩 `x:Unit`이 있으면 `if true then x else x`는 허용된다. 실행되는 가지에서 `x`를 한 번 쓰기 때문이다. `if true then x else unit`은 실행되지 않을 else 가지가 `x`를 버리므로 기각된다. 치환도 바인딩이 속한 몫을 따라간다. 두 가지의 공통 몫에 바인딩이 있으면 두 가지 전제 모두에 치환한다.

카드 C.3과 견주어 규칙을 읽어 보자.

1. *L-Var는 선형 문맥이 정확히 $`x{:}T`이기를 요구한다.* T-Var에서는 $`x{:}T`를 포함하는 문맥이면 무엇이든 되는데, 이는 잎에 약화가 내장되어 있다는 뜻이다. 여기서는 쓰이지 않는 선형 바인딩이 하나라도 더 있으면 잎 규칙을 적용할 수 없다.
2. *전제가 여럿인 규칙은 모두 $`\Gamma`를 분할한다.* T-App은 $`\Gamma`를 복사하지만 L-App은 나눈다. 이것이 축약을 없애는 방식이다.
3. *$`\Delta`는 어디에나 복사되며,* L-UVar는 무엇도 소비하지 않고 무제한 변수를 쓴다. 따라서 $`\Delta`에서는 세 구조 규칙이 모두 살아 있다.
4. *L-If는 두 가지에 같은 $`\Gamma_2`를 준다.* 실제로 실행되는 가지는 하나뿐이므로, 각 가지는 같은 선형 자원을 소비해야 한다. 이것은 분할이 아니라 _가법적_ 사용이다.
5. *L-Bang은 선형 문맥이 비어 있기를 요구한다.* 복사될 수 있는 값이 한 번만 써야 하는 것을 품고 있어서는 안 된다.

*예 28.7 (통과하는 항).* $`\Delta=\varnothing`일 때 다음과 같다.

$$`\frac{\dfrac{\dfrac{}{\varnothing;\,y{:}T_2\vdash y:T_2}\;\textsf{L-Var}\quad\dfrac{}{\varnothing;\,x{:}T_1\vdash x:T_1}\;\textsf{L-Var}}{\varnothing;\,x{:}T_1,y{:}T_2\vdash\{y,x\}:T_2\otimes T_1}\;\textsf{L-Pair}}{\varnothing;\,\varnothing\vdash \lambda x{:}T_1.\lambda y{:}T_2.\{y,x\}:T_1\multimap T_2\multimap T_2\otimes T_1}\;\textsf{L-Abs}\times 2`

L-Pair에서의 분할은 $`\{x{:}T_1,y{:}T_2\}=\{y{:}T_2\}\uplus\{x{:}T_1\}`이다.

*예 28.8 (거부되는 항).* $`\lambda x{:}T.\{x,x\}`는 타입 $`T\multimap T\otimes T`를 가질 수 없다. L-Pair를 쓰려면 $`x{:}T=\Gamma_1\uplus\Gamma_2`이면서 두 $`\Gamma_i`가 모두 $`x`를 포함해야 하는데, 이는 불가능하다. $`\lambda x{:}T.\mathsf{unit}`도 타입 $`T\multimap\mathsf{Unit}`을 가질 수 없다. L-Abs를 쓰려면 $`\varnothing;x{:}T\vdash\mathsf{unit}:\mathsf{Unit}`이 필요한데, L-Unit은 선형 문맥이 비어 있어야 하기 때문이다. 이 둘은 예 28.2의 “두 번 닫기”와 “한 번도 닫지 않기”이며, 이제 거부된다.

*예 28.9 ($`!`로 복사를 되찾기).*

$$`\varnothing;\varnothing\vdash\lambda z{:}\,!T.\ \mathsf{let}\ !x=z\ \mathsf{in}\ \{x,x\}:\ !T\multimap T\otimes T.`

L-LetBang이 $`x`를 $`\Delta`로 옮기고, 두 성분은 모두 빈 선형 문맥에서 L-UVar로 타입이 붙으며, $`\varnothing\uplus\varnothing=\varnothing`이다. 복제는 복제 가능하다고 _선언된_ 값에만 허용된다.

*표 28.2 (보통 함수와 선형 함수의 대조).*

:::table +header
*
  * 측면
  * $`T_1\to T_2` (C.3)
  * $`T_1\multimap T_2`
  * $`!T_1\multimap T_2`
*
  * 인자를 버릴 수 있는가
  * 예
  * 아니요
  * 예
*
  * 인자를 복사할 수 있는가
  * 예
  * 아니요
  * 예
*
  * 적용에서 문맥 처리
  * 양쪽에 복사
  * 분할 $`\Gamma_1\uplus\Gamma_2`
  * 분할, 인자는 빈 $`\Gamma`에서 구성
*
  * 논리적 읽기([20장](chapter-20/index.html))
  * 직관주의 함의
  * 선형 함의
  * Girard의 $`\to` 매장
:::

마지막 열은 직관주의적 $`T_1\to T_2`를 $`!T_1\multimap T_2`로 옮기는 표준 번역이다(여기서는 증명 없이 적는다).

# 평가
%%%
tag := "ch28-s4"
%%%

*정의 28.10 (값 호출 평가).* 합동 규칙은 C.1–C.2의 규칙(E-App1, E-App2, E-If)에 쌍에 대한 왼쪽에서 오른쪽으로의 합동 규칙(E-Pair1, E-Pair2)과 각 `let`의 검사 대상에 대한 합동 규칙(E-LetPair1, E-LetBang1)을 더한 것이다. 계산 규칙은 E-IfTrue, E-IfFalse, 그리고 다음 규칙이다.

$$`\frac{}{(\lambda x{:}T.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}\qquad
\frac{}{\mathsf{let}\ \{x,y\}=\{v_1,v_2\}\ \mathsf{in}\ t\to[x\mapsto v_1][y\mapsto v_2]t}\;\textsf{E-LetPair}`

$$`\frac{}{\mathsf{let}\ !x=\ !t_1\ \mathsf{in}\ t_2\to[x\mapsto t_1]t_2}\;\textsf{E-LetBang}`

$`!t`는 값이고 E-LetBang은 _평가하지 않은_ 본체 $`t_1`을 치환한다는 점에 유의하라. 복제 가능한 값은 보류된 계산이며, 쓰일 때마다 새로 실행된다. 다른 설계에서는 $`!` 아래에서도 평가해 $`!v`만 값으로 두는데, 그러면 E-LetBang이 값만 치환하게 되지만 모든 값이 항이므로 보조정리 28.12는 그대로 성립한다.

# 핵심 결과
%%%
tag := "ch28-s5"
%%%

네 보조정리가 [18장](chapter-18/index.html)의 결과를 분할 문맥으로 일반화하고, 주 정리가 타입 안전성과 자원 안전성을 함께 진술한다.

*보조정리 28.11 (선형 치환).* $`\Delta;\Gamma_1,x{:}U\vdash t:T`이고 $`\Delta;\Gamma_2\vdash s:U`이며 $`\Gamma_1\uplus\Gamma_2`가 정의되면, $`\Delta;\Gamma_1\uplus\Gamma_2\vdash[x\mapsto s]t:T`이다.

*보조정리 28.12 (무제한 치환).* $`\Delta,x{:}U;\Gamma\vdash t:T`이고 $`\Delta;\varnothing\vdash s:U`이면, $`\Delta;\Gamma\vdash[x\mapsto s]t:T`이다.

*보조정리 28.13 (무제한 약화).* $`\Delta;\Gamma\vdash t:T`이고 $`y\notin\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)`이면, 높이가 같은 유도로 $`\Delta,y{:}U;\Gamma\vdash t:T`이다.

선형 약화 보조정리는 일부러 두지 _않는다_. 예 28.8이 그 반례이다.

*보조정리 28.14 (선형 변수는 가지 선택마다 정확히 한 번 나타난다).* $`\Delta;\Gamma\vdash t:T`라 하자. 그러면 다음이 성립한다.

* (a) $`\mathrm{FV}(t)\subseteq\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)`이다.
* (b) 모든 $`x\in\mathrm{dom}(\Gamma)`와, $`t`의 각 `if` 부분항에서 한 가지(`then` 또는 `else`)를 고르는 모든 선택에 대해, 그렇게 얻은 $`t`의 가지 조각에서 $`x`는 _정확히 한 번_ 자유롭게 나타난다. 특히 $`t`에 `if`가 없으면 $`x`는 $`t`에 정확히 한 번 자유롭게 나타난다.

*정리 28.15 (선형 계산의 타입 안전성과 자원 안전성).*

* (a) _진행._ $`\varnothing;\varnothing\vdash t:T`이면 $`t`는 값이거나, 어떤 $`t'`에 대해 $`t\to t'`이다.
* (b) _선형 문맥을 그대로 지키는 보존._ $`\Delta;\Gamma\vdash t:T`이고 $`t\to t'`이면 $`\Delta;\Gamma\vdash t':T`이다—선형 문맥 $`\Gamma`가 _똑같다_.
* (c) _자원 안전성._ 따라서 닫힌 타입이 있는 항 $`t`와 $`t\to^* t'`인 모든 $`t'`에 대해, $`t'`의 부분항이 선형 바인딩 $`x{:}U`를 가진 부분 유도에서 타입이 붙을 때마다 $`x`는 보조정리 28.14의 뜻에서 모든 가지 선택마다 본체에 의해 정확히 한 번 소비된다—바인더가 도입한 선형 자원은 평가 중에 결코 복제되거나 슬그머니 버려지지 않는다.

(c)는 순수한 치환 계산 체계에서 증명할 수 있는 “정확히 한 번 쓰인다”의 정확한 형태이다. 이보다 강한 실행 시간 진술을 얻으려면 자원을 계측하는 운영적 의미론이 왜 필요한지는 §28.9에서 다룬다.

# 증명 전략과 증명
%%%
tag := "ch28-s6"
%%%

*증명 전략.* 보존 (b)는 [19장](chapter-19/index.html#ch19-s4)과 마찬가지로 각 계산 규칙에서의 치환 문제로 환원된다. 새로운 점은 귀납이 _분할을 추적_해야 한다는 것이다. 먼저 보조정리 28.13과 보조정리 28.14를 유도에 대한 귀납법으로 바로 증명한다(둘 다 치환에 의존하지 않는다). 그런 다음 보조정리 28.11에서는 $`\Delta;\Gamma_1,x{:}U\vdash t:T`의 유도 $`D`에 대한 귀납법을 쓰되, 귀납 성질 안에서 $`\Gamma_1`, $`\Gamma_2`, $`s`를 전칭 양화한다—L-Abs가 $`\Gamma_1`을 늘리므로 문맥을 전칭 양화해야 한다는 [18장, 정리 18.11](chapter-18/index.html#ch18-s3)의 교훈 그대로이다. 분할할 때는 바인딩 $`x{:}U`를 받은 _정확히 한_ 쪽을 찾는다. 그쪽에 대체 항의 문맥 $`\Gamma_2`와 함께 귀납가정을 적용한다. L-If에서 두 가지가 그 몫을 공유하면 각 가지 전제에 적용한다. 다른 몫에는 변수 $`x`의 자유 발생이 없음을 보조정리 28.14(a)에서 얻는다. 선형 문맥의 약화는 한 번도 필요하지 않으며, 그래서 S-Weak 없이도 보조정리가 성립한다. 쓰이는 유일한 약화는 무제한 문맥 $`\Delta`에 대한 것으로 보조정리 28.13이 제공한다.

*보조정리 28.13의 증명.* $`\Delta;\Gamma\vdash t:T`의 유도에 대한 귀납법을 쓴다. 모든 규칙에서 $`\Delta`가 복사되므로, 각 규칙을 $`\Delta,y{:}U`로 다시 적용하면 된다. 바인더(L-Abs, L-LetPair, L-LetBang)에서 묶인 변수가 $`y`와 같으면 이름을 바꾼다([18장, 보조정리 18.8](chapter-18/index.html#ch18-s2)과 같다). L-Var와 L-UVar는 없는 바인딩을 살피지 않는다. $`\square`

*보조정리 28.14의 증명.* $`\Delta;\Gamma\vdash t:T`의 유도에 대한 귀납법을 쓴다.

1. *잎 규칙.* L-Var에서는 $`t=x`이고 $`\Gamma=\{x{:}T\}`이므로 $`\mathrm{FV}(x)=\{x\}`이고 $`x`가 자유롭게 한 번 나타난다. L-UVar, L-Unit, L-True, L-False에서는 $`\Gamma=\varnothing`이므로 (b)는 공허하게 참이고 (a)는 곧바로 성립한다.
2. *분할 규칙(L-App, L-Pair, L-LetPair, L-LetBang).* 두 전제가 모두 (a)를 만족하므로 그 합집합(묶인 변수를 뺀 것)은 $`\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma_1\uplus\Gamma_2)`에 속한다. (b)에서는 $`x\in\mathrm{dom}(\Gamma_1\uplus\Gamma_2)`에 대해 서로소 조건으로 $`x`가 $`\Gamma_1`과 $`\Gamma_2` 중 정확히 하나에 속한다. (a)와 $`\Delta`, $`\Gamma_1`, $`\Gamma_2`의 서로소 조건으로 $`x`는 다른 부분항에 자유롭게 나타나지 않으므로, 모든 가지 선택에서 $`x`의 자유 출현 횟수는 $`1+0=1`이다.
3. *L-If.* $`\Gamma=\Gamma_1\uplus\Gamma_2`이다. $`x\in\mathrm{dom}(\Gamma_1)`이면 $`x`는 $`t_1`의 모든 가지 조각에 한 번 나타나고 (a)에 의해 $`t_2`와 $`t_3`에는 자유롭게 나타나지 않는다. $`x\in\mathrm{dom}(\Gamma_2)`이면 $`x`는 $`t_1`에 자유롭게 나타나지 않고 $`t_2`의 모든 가지 조각에 한 번, $`t_3`의 모든 가지 조각에 한 번 나타나므로 어느 가지를 고르든 $`x`의 자유 출현 횟수는 $`0+1=1`이다.
4. *L-Abs와 L-Bang.* L-Abs에서는 묶인 변수 $`y`가 모든 $`x\in\mathrm{dom}(\Gamma)`와 다르므로 $`\lambda y{:}T_1.t_2`에서 $`x`의 자유 출현은 $`t_2`에서와 같다. L-Bang에서는 $`\Gamma=\varnothing`이므로 (b)는 공허하게 참이고 (a)는 전제에서 따른다. $`\square`

*보조정리 28.11의 증명.* 다음과 같이 두자.

$$`S(D)\coloneqq\forall\Gamma_1,\Gamma_2,s.\ D:\Delta;\Gamma_1,x{:}U\vdash t:T\ \wedge\ \Delta;\Gamma_2\vdash s:U\ \wedge\ \Gamma_1\uplus\Gamma_2\text{ defined}\Rightarrow \Delta;\Gamma_1\uplus\Gamma_2\vdash[x\mapsto s]t:T.`

알파 동치로 $`t`의 모든 묶인 변수가 정의 28.5의 뜻에서 새 변수라고 가정한다(특히 $`x`와 다르고 $`\mathrm{FV}(s)\cup\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma_2)`에 속하지 않는다). $`D`의 마지막 규칙으로 경우를 나눈다.

1. *L-Var.* 선형 문맥이 정확히 $`x{:}U`이므로 $`\Gamma_1=\varnothing`, $`t=x`, $`T=U`이다. 그러면 $`[x\mapsto s]x=s`이고 $`\varnothing\uplus\Gamma_2=\Gamma_2`이므로, 둘째 가정이 곧 목표이다.
2. *L-UVar, L-Unit, L-True, L-False.* 선형 문맥이 비어 있으므로 $`x{:}U`를 포함할 수 없다. 이 경우들은 일어나지 않는다. (보통 체계에서는 치환이 아무 일도 하지 않던 경우들인데, 여기서는 모든 선형 바인딩이 반드시 쓰여야 하므로 아예 생기지 않는다.)
3. *L-App.* $`t=t_1\,t_2`이고 $`\Gamma_1,x{:}U=\Gamma_a\uplus\Gamma_b`이며 전제는 $`D_1:\Delta;\Gamma_a\vdash t_1:T_{11}\multimap T`와 $`D_2:\Delta;\Gamma_b\vdash t_2:T_{11}`이다. $`\uplus`는 서로소 합이므로 $`x`는 $`\Gamma_a,\Gamma_b` 가운데 정확히 하나에 있다. $`\Gamma_a=\Gamma_a',x{:}U`라 하자(다른 경우도 대칭적이다). 보조정리 28.14(a)에 의해 $`x\notin\mathrm{FV}(t_2)`이므로 $`[x\mapsto s]t_2=t_2`이다. $`\Gamma_1=\Gamma_a'\uplus\Gamma_b`이고 $`\Gamma_1\uplus\Gamma_2`가 정의되므로 $`\Gamma_a'\uplus\Gamma_2`도 정의된다. $`S(D_1)`에서 $`\Delta;\Gamma_a'\uplus\Gamma_2\vdash[x\mapsto s]t_1:T_{11}\multimap T`를 얻는다. 이것과 $`D_2`에 L-App을 적용하면 $`\uplus`의 결합법칙과 교환법칙(정의 28.5)에 의해 $`(\Gamma_a'\uplus\Gamma_2)\uplus\Gamma_b=\Gamma_1\uplus\Gamma_2` 위에서 목표를 얻는다.
4. *L-Pair.* 3단계와 똑같다.
5. *L-If.* $`\Gamma_1,x{:}U=\Gamma_a\uplus\Gamma_b`이고, 가드는 $`\Gamma_a` 위에서, 두 가지는 모두 $`\Gamma_b` 위에서 타입이 붙는다. $`x\in\mathrm{dom}(\Gamma_a)`이면 3단계처럼 가드에서 치환하며, 보조정리 28.14(a)에 의해 $`x`는 어느 가지에도 자유롭게 나타나지 않는다. $`x\in\mathrm{dom}(\Gamma_b)`이면 가드는 건드리지 않은 채 _두_ 가지 유도 모두에 같은 $`\Gamma_2`로 귀납가정을 적용하고 L-If를 다시 적용한다. 여기서 $`s`는 두 가지에 구문적으로 복제되지만, 두 가지는 실제로 하나만 실행되는 가법적 대안이므로 자원 안전성이 유지되며 이는 보조정리 28.14(b)와 일치한다.
6. *L-Abs.* $`t=\lambda y{:}T_1.t_2`이고 전제는 $`D_2:\Delta;\Gamma_1,x{:}U,y{:}T_1\vdash t_2:T_2`이며 $`y`는 새 변수이다. $`\Gamma_1` 대신 $`\Gamma_1,y{:}T_1`로 $`S(D_2)`를 적용한다($`\Gamma_1`을 $`S` 안에서 양화한 이유가 이것이다). $`y\notin\mathrm{dom}(\Gamma_2)`이므로 $`(\Gamma_1,y{:}T_1)\uplus\Gamma_2`는 정의된다. L-Abs를 다시 적용한다. $`y\notin\mathrm{FV}(s)`이므로 $`[x\mapsto s](\lambda y{:}T_1.t_2)=\lambda y{:}T_1.[x\mapsto s]t_2`이다.
7. *L-LetPair.* 3단계처럼 분할한다. $`x`가 검사 대상 쪽에 있으면 거기서 치환한다. $`x`가 본체 쪽에 있으면 3단계와 6단계를 결합한다. 본체 문맥은 $`\Gamma_b',x{:}U,y_1{:}T_1,y_2{:}T_2`이고 $`y_1,y_2`는 새 변수이다.
8. *L-LetBang.* 3단계처럼 분할한다. $`x`가 본체 쪽에 있으면 본체의 무제한 문맥은 $`\Delta,z{:}T_1`이다. 먼저 $`\Delta;\Gamma_2\vdash s:U`에 보조정리 28.13을 적용해 $`\Delta,z{:}T_1;\Gamma_2\vdash s:U`를 얻고($`z`는 새 변수), 그다음 귀납가정을 쓴다.
9. *L-Bang.* 선형 문맥이 비어 있으므로 $`x{:}U`를 포함할 수 없다. 일어나지 않는다. $`\square`

*보조정리 28.12의 증명.* $`\Gamma`를 전칭 양화한 채로 $`\Delta,x{:}U;\Gamma\vdash t:T`의 유도에 대한 귀납법을 쓴다. 여기서 $`x`는 무제한 변수이다. $`x`에 대한 L-UVar에서는 선형 문맥이 비어 있으므로 $`\Delta;\varnothing\vdash s:U`를 그대로 쓴다. 분할하는 규칙에서는 두 전제가 모두 $`\Delta,x{:}U`를 유지하므로 _두_ 전제에 모두 귀납가정을 적용하는데, 이것이 정당한 까닭은 바로 $`s`가 빈 선형 문맥에서 타입이 붙었기 때문이다—$`s`를 복사해도 선형 자원은 하나도 복사되지 않는다. $`\Delta`의 바인더(L-LetBang)에서는 $`s`에 보조정리 28.13을 쓴다. 나머지 경우는 [18장, 정리 18.11](chapter-18/index.html#ch18-s3)을 따른다. $`\square`

*정리 28.15(b)의 증명.* $`t\to t'`의 유도에 대한 귀납법을 쓴다.

1. *합동 규칙(E-App1, E-App2, E-If, E-Pair1, E-Pair2, E-LetPair1, E-LetBang1).* 타입 규칙의 역전으로 분할을 얻는다. 귀납가정은 한 걸음 가는 부분항의 타입을 _같은 선형 부분 문맥_으로 보존하므로, 원래 분할을 그대로 다시 쓴다.
2. *E-AppAbs.* $`t=(\lambda x{:}T_{11}.t_{12})\,v_2`이다. L-App의 역전으로 $`\Gamma=\Gamma_1\uplus\Gamma_2`, $`\Delta;\Gamma_1\vdash\lambda x{:}T_{11}.t_{12}:T_{11}\multimap T`, $`\Delta;\Gamma_2\vdash v_2:T_{11}`을 얻는다. L-Abs의 역전으로 $`\Delta;\Gamma_1,x{:}T_{11}\vdash t_{12}:T`를 얻는다. 보조정리 28.11에서 $`\Delta;\Gamma_1\uplus\Gamma_2\vdash[x\mapsto v_2]t_{12}:T`이다.
3. *E-LetPair.* L-LetPair와 L-Pair의 역전으로 $`\Gamma=(\Gamma_a\uplus\Gamma_b)\uplus\Gamma_c`를 얻는다. 여기서 $`v_1`은 $`\Gamma_a` 위에서, $`v_2`는 $`\Gamma_b` 위에서, 본체는 $`\Gamma_c,x{:}T_1,y{:}T_2` 위에서 타입이 붙는다. $`\uplus`의 결합법칙을 써서 보조정리 28.11을 두 번(먼저 $`y`, 다음 $`x`) 적용한다.
4. *E-LetBang.* L-LetBang과 L-Bang의 역전으로 $`\Gamma=\varnothing\uplus\Gamma_2=\Gamma_2`, $`\Delta;\varnothing\vdash t_1:T_1`, $`\Delta,x{:}T_1;\Gamma_2\vdash t_2:T`를 얻는다. 보조정리 28.12에서 $`\Delta;\Gamma_2\vdash[x\mapsto t_1]t_2:T`이다.
5. *E-IfTrue와 E-IfFalse.* L-If와 L-True/L-False의 역전으로 가드의 선형 문맥이 비어 있음을 얻으므로 $`\Gamma_1=\varnothing`이고 $`\Gamma=\Gamma_2`이다. 선택된 가지는 $`\Gamma_2` 위에서 타입이 붙는다. $`\square`

*정리 28.15(a)와 (c)의 증명.* (a)는 [19장, 정리 19.8](chapter-19/index.html#ch19-s3)을 따르되 정준형을 확장한다. 타입 $`T_1\multimap T_2`의 닫힌 값은 람다 추상이고, $`T_1\otimes T_2`의 닫힌 값은 값의 쌍이며, $`!T`의 닫힌 값은 $`!t`이다. (c): (b)를 써서 걸음 수에 대해 귀납하면 모든 축약 결과 $`t'`이 $`\varnothing;\varnothing\vdash t':T`를 만족하고, 보조정리 28.14가 모든 부분 유도에 적용된다. $`\square`

보조정리 28.11과 정리 28.15를 합친 것이 안전성 표([C.8](lambda-card/index.html#lambda-c8))의 *10행 · 선형 타입과 아핀 타입 · 28장*이며, 문맥 분할 $`\Gamma_1\uplus\Gamma_2`를 쓰는 독립 부분구조 계산([C.9](lambda-card/index.html#lambda-c9))을 기록한다.

# 아핀 타입
%%%
tag := "ch28-s7"
%%%

*정의 28.16 (아핀 계산).* 아핀 계산은 다섯 잎 규칙(L-Var, L-UVar, L-Unit, L-True, L-False) 모두와 L-Bang의 결론을 임의의 쓰지 않은 선형 문맥 $`\Gamma`를 허용하는 형태—예컨대 $`\Delta;\Gamma,x{:}T\vdash x:T`, $`\Delta;\Gamma\vdash x:T`($`x{:}T\in\Delta`일 때), $`\Delta;\Gamma\vdash\mathsf{unit}:\mathsf{Unit}`, 그리고 $`\Delta;\varnothing\vdash t:T`로부터 $`\Delta;\Gamma\vdash\ !t:\ !T`($`!t`가 여전히 아핀 자원을 포획하지 못하도록 L-Bang의 전제는 빈 선형 문맥으로 유지한다)—로 바꾼 체계이다. 같은 말로 선형 문맥에 구조 약화 규칙 S-Weak를 더한 체계이다. 분할 $`\uplus`는 그대로 두므로 축약은 여전히 없다.

*따름정리 28.17 (아핀 치환과 안전성).* 보조정리 28.11–28.12와 정리 28.15(a)–(b)는 아핀 계산에서도 성립하며, 보조정리 28.14(b)와 정리 28.15(c)의 “정확히 한 번”은 “많아야 한 번”으로 약해진다. _증명 개요:_ 유도에 대한 귀납법으로 선형 약화($`\Delta;\Gamma\vdash t:T`이고 $`\Gamma\uplus\Gamma'`가 정의되면 $`\Delta;\Gamma\uplus\Gamma'\vdash t:T`)가 허용 가능하다. 다섯 아핀 잎 규칙과 아핀 L-Bang의 결론이 $`\Gamma'`를 흡수하고, 나머지 규칙은 $`\Gamma'`를 한 전제(또는 L-If의 두 가지 모두)로 넘긴다. 보조정리 28.11에서 1단계($`x`에 대한 L-Var)는 이제 비어 있지 않은 $`\Gamma_1`을 허용하므로 $`s`에 $`\Gamma_1`에 의한 선형 약화를 쓰고, 2단계(나머지 잎 규칙)와 9단계(전제가 여전히 빈 선형 문맥인 L-Bang)에서는 $`x\notin\mathrm{FV}(t)`이므로 $`[x\mapsto s]t=t`이고 $`x{:}U`를 $`\Gamma_2`로 바꾸면 각 경우가 닫힌다. 보조정리 28.12는 L-UVar에서 선형 약화를 쓰고, 정리 28.15(b)는 가드나 $`!t_1`이 버린 아핀 문맥을 유지하기 위해 E-IfTrue, E-IfFalse, E-LetBang에서 선형 약화를 쓴다. $`\square`

아핀 타입은 “버릴 수는 있지만 복사할 수는 없는” 값을 모형화한다. 값을 다른 곳으로 옮길 수 있고, 버려지면 소멸자 같은 암묵적 동작이 그것을 처리한다.

# 소유권과 빌림: 비형식적 대응
%%%
tag := "ch28-s8"
%%%

_이 절은 비유이며 형식화가 아니다._ Rust의 빌림 검사기에는 수명, 비어휘적 생존 분석, 2단계 빌림, 내부 가변성, `unsafe` 코드가 있다. 여기서는 이 가운데 어느 것도 모형화하지 않으며, Rust에 관한 어떤 정리도 주장하지 않는다.

* *소유권 ≈ 아핀 변수.* `Vec<u8>`을 함수로 이동하면 원래 이름은 더 쓸 수 없다. 축약이 거부되는 것이다. 유효 범위를 벗어나게 두는 것은 허용된다. 컴파일러가 `drop`을 끼워 넣으므로, 암묵적 소멸자 호출을 대가로 약화가 허용되는 셈이다.
* *`Copy` 타입 ≈ $`!`.* `u32`나 `&T` 같은 타입은 $`\Delta` 안의 값처럼 동작한다.
* *공유 빌림 `&T` ≈ 일시적으로 복제 가능한 보기.* 원래 소유자가 동결된 동안 수명으로 범위가 정해진 제한된 $`!`와 비슷하며, §28.3의 어떤 구성도 수명을 포착하지 못한다.
* *가변 빌림 `&mut T` ≈ 반드시 돌려주어야 하는 선형 권한.* 선형 계산에서는 자원을 넘겨 주고 받는 방식으로 가변 빌림을 흉내 낼 수 있다. 함수 $`T\multimap(R\otimes T)`는 자원을 받아 결과와 함께 되돌려 준다.

*표 28.3 (보통, 아핀, 선형 체계와 Rust 소유권의 비교).*

:::table +header
*
  * 측면
  * 보통 체계 (C.3)
  * 아핀 (정의 28.16)
  * 선형 (정의 28.6)
  * Rust 소유권 (비형식적)
*
  * 변수 복사
  * 자유
  * 금지
  * 금지
  * `Copy` 타입만
*
  * 변수 폐기
  * 자유
  * 허용
  * 금지
  * 허용, `drop` 삽입
*
  * 복제 가능한 값
  * 모두
  * $`!`를 통해
  * $`!`를 통해
  * `Copy`, `&T`
*
  * 자원 해제
  * 추적 안 함
  * 많아야 한 번
  * 정확히 한 번, 명시적
  * 많아야 한 번, 암묵적 `Drop`
*
  * 대표적인 공학적 쓰임
  * 순수한 값
  * 이동 의미론
  * 반드시 닫아야 하는 핸들, 세션 채널
  * 힙 메모리, `MutexGuard`, 파일 핸들
*
  * 이 책에서의 지위
  * 증명됨([19장](chapter-19/index.html))
  * 따름정리 28.17
  * 정리 28.15
  * 비유일 뿐
:::

락 예가 차이를 잘 보여 준다. Rust의 `MutexGuard`는 아핀이며 해제는 `Drop`에서 일어난다. _선형_ 락 타입이라면 프로그램이 모든 경로에서 `unlock`을 명시적으로 호출하도록 강제할 것이다—L-If의 가지 공유 문맥이 강제하는 것이 바로 이것이다.

# 범위, 반례, 그리고 29장으로 가는 다리
%%%
tag := "ch28-s9"
%%%

* *선형 약화가 없다(18장과 대조).* [18장, 보조정리 18.9](chapter-18/index.html#ch18-s2)는 여기서 $`\Delta`에 대해서만 성립하며(보조정리 28.13), $`\Gamma`에 대해서는 예 28.8이 반례이다.
* *참조는 순진한 선형성을 깨뜨린다.* 정의 28.6에 [C.6](lambda-card/index.html#lambda-c6)의 참조를 순진하게 더한다고 하자: 할당은 $`\Delta;\Gamma\vdash t:T`로부터 $`\Delta;\Gamma\vdash\mathsf{ref}\ t:\mathsf{Ref}\ T`를 주고, 참조 바인딩은 무제한 문맥 $`\Delta`에 들어가며($`\Delta;\Gamma_1\vdash t_1:\mathsf{Ref}\ T`와 $`\Delta,r{:}\mathsf{Ref}\ T;\Gamma_2\vdash t_2:U`로부터 $`\Delta;\Gamma_1\uplus\Gamma_2\vdash\mathsf{let}\ r=t_1\ \mathsf{in}\ t_2:U`), C.6 역참조 $`{!}t`는 셀을 소비하지 않고 읽는다($`\Delta;\Gamma\vdash t:\mathsf{Ref}\ T`로부터 $`\Delta;\Gamma\vdash{!}t:T`). 이 규칙들 아래에서 $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{let}\ r=\mathsf{ref}\ h\ \mathsf{in}\ \{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}`는(L-Var, L-UVar, 그리고 $`\varnothing\uplus\varnothing` 위의 L-Pair로) 타입이 잘 붙지만, 평가하면 선형 핸들 $`h`를 저장소에 남긴 채 복사본 두 개를 만들어 낸다. 건전한 참조는 무제한 별칭을 무제한 내용물(예컨대 $`!U`)을 담는 셀로 제한하고, 선형 내용물에 대한 비소비적 읽기를 금지해야 한다(연습문제 28.7).
* *재귀.* [21장](chapter-21/index.html)의 $`\mathsf{fix}`는 함수 인자가 $`!` 안에 있어야 한다. 선형 $`\mathsf{fix}`라면 선형 값을 임의로 여러 번 펼치게 된다.
* *정리 28.15(c)가 말하지 않는 것.* 우리의 평가는 치환으로 이루어지며 명시적인 `free`나 `close` 연산이 없다. 그러므로 “핸들이 정확히 한 번 닫힌다”는 변수 사용에 관한 진술이지, 실행 시간의 연산 기록에 관한 진술이 아니다. 그런 더 강한 정리를 얻으려면 자원을 계측하는 운영적 의미론(예컨대 소비되면 셀이 사라지는 저장소)이 필요하다.

*표 28.4 (타입 안전성과 자원 안전성의 대조).*

:::table +header
*
  * 측면
  * 타입 안전성 ([19장](chapter-19/index.html))
  * 자원 안전성 (정리 28.15(c))
*
  * 배제하는 것
  * 막힌 항
  * 복제되거나 버려진 선형 자원
*
  * 핵심 보조정리
  * 약화를 동반한 치환
  * 분할을 보존하는 치환
*
  * 보존에서의 문맥
  * 같은 $`\Gamma` (약화로 커질 수 있음)
  * 정확히 같은 선형 $`\Gamma`
:::

[29장](chapter-29/index.html)은 타입 안전성이 _말하는_ 바를 정리한다. 타입 안전성은 막힌 상태를 배제할 뿐, 그 이상은 말하지 않는다. 이 장은 구조 규칙을 조절하면, 같은 진행·보존 증명 틀로 타입 체계가 자원 사용에 관한 두 번째 종류의 보장도 세울 수 있음을 보여 준다.

# 연습문제
%%%
tag := "ch28-ex"
number := false
%%%

*28.1.* (★) 모든 문맥 분할을 밝히면서 $`\varnothing;\varnothing\vdash\lambda p{:}T_1\otimes T_2.\ \mathsf{let}\ \{x,y\}=p\ \mathsf{in}\ \{y,x\}:T_1\otimes T_2\multimap T_2\otimes T_1`을 유도하라. _힌트:_ 자명하지 않은 분할은 L-Pair에서 하나뿐이다.

*28.2.* (★) 어떤 선형 타입 유도도 $`\lambda f{:}T\multimap T.\lambda x{:}T.f\,(f\,x)`에 타입 $`(T\multimap T)\multimap T\multimap T`를 줄 수 없음을 보이고, $`!`를 써서 타입이 붙는 변형을 제시하라. _힌트:_ $`f`가 분할의 양쪽에 모두 나타나야 한다.

*28.3.* (★★) L-LetPair에서의 이름 바꾸기 경우를 포함해 보조정리 28.13을 완전히 증명하라.

*28.4.* (★★) 어느 선형 문맥이 어느 전제로 가는지 밝히면서 보조정리 28.11 증명의 7단계(L-LetPair)를 완성하라.

*28.5.* (★★) 아핀 계산(정의 28.16)에서 선형 약화가 허용 가능하고 보조정리 28.11이 성립함을 증명하며, 선형 약화가 쓰이는 곳을 정확히 짚어라. _힌트:_ 바뀐 여섯 규칙(L-UVar와 L-Bang 포함)을 모두 확인하고, $`\Gamma_1`이 비어 있지 않을 때의 $`x`에 대한 L-Var 경우도 확인하라.

*28.6.* (★★) 선형 $`\mathsf{Handle}` API $`\mathsf{open}:\mathsf{Unit}\multimap\mathsf{Handle}`, $`\mathsf{write}:\mathsf{Handle}\multimap\mathsf{Bool}\multimap\mathsf{Handle}`, $`\mathsf{close}:\mathsf{Handle}\multimap\mathsf{Unit}`을 설계하라. 두 번 쓰고 닫는 프로그램에 타입을 붙이고, 닫은 뒤에 쓰는 프로그램에는 타입을 붙일 수 없음을 보여라.

*28.7.* (★★★) §28.9의 순진한 참조 규칙들이 $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{let}\ r=\mathsf{ref}\ h\ \mathsf{in}\ \{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}`를 받아들임을 완전한 타입 유도로 보여라. 그런 다음 선형 계산을 위한 건전한 참조 규칙을 설계하고, 선형 내용물에 대한 별칭과 비소비적 읽기가 모두 배제됨을 보여라. _힌트:_ 저장된 타입이 무제한(예컨대 $`\mathsf{Ref}\ (!U)`)일 때에만 무제한 별칭과 C.6 역참조를 허용하거나, $`\mathsf{Ref}\ T`를 선형으로 유지하고 선형 내용물에 대한 $`{!}r`을 소비하는 `free`나 선형 `swap`으로 교체하라.

*28.8.* (★★★) L-If가 가지들 사이에서 $`\Gamma_2`를 분할하지 않고 공유하는 이유는 무엇인가? 분할할 때 타입을 붙일 수 없게 되는 프로그램 하나와, 두 가지가 서로 다른 문맥을 쓸 때 자원을 누수하거나 복제하는 프로그램 하나를 제시하라.

::::proofExercise
(a) 보조정리 28.14(a)와 $`\uplus`의 결합법칙·교환법칙이 쓰이는 지점을 밝히면서 보조정리 28.11(선형 치환)의 L-App과 L-If 경우(3단계와 5단계)를 증명하라. (b) 정리 28.15(b)(선형 문맥을 그대로 지키는 보존)의 E-AppAbs와 E-LetPair 경우를 증명하라.

:::disclosure
증명 개요

보조정리 28.11 (L-App): 서로소 조건으로 $`x`는 $`\Gamma_a,\Gamma_b` 중 정확히 하나에 있고, 보조정리 28.14(a)로 $`x`가 다른 부분항에 자유롭게 나타나지 않음을 얻는다. $`x`를 담은 부분항에 귀납가정을 적용하고 $`(\Gamma_a'\uplus\Gamma_2)\uplus\Gamma_b=\Gamma_1\uplus\Gamma_2`로 합친다. 보조정리 28.11 (L-If): $`x\in\mathrm{dom}(\Gamma_b)`이면 같은 $`\Gamma_2`로 두 가지 모두에 귀납가정을 적용하고 L-If를 다시 적용한다. 정리 28.15(b): L-App + L-Abs(또는 L-LetPair + L-Pair)를 역전하고 보조정리 28.11을 한 번(또는 두 번) 불러 정확히 같은 선형 문맥 $`\Gamma`를 유지한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch28-seminar"
number := false
%%%

*정의 · 10분.* 칠판에 정의 28.1(S-Exch, S-Weak, S-Contr)과 표 28.1을 적고, 예 28.2와 예 28.8을 확인해 “두 번 닫기”가 축약이고 “한 번도 닫지 않기”가 약화임을 짚는다.

*공동 증명 · 30분.* L-App과 L-If에 대해 보조정리 28.14(a)–(b)를 증명한 뒤, 보조정리 28.11의 1–6단계(특히 L-App과 L-If)와 정리 28.15(b)의 2–4단계를 증명한다.

*증명 검토 · 20분.* 따름정리 28.17과 표 28.3으로 선형·아핀 체계를 대조하고, §28.9의 참조 반례를 따라가며 표 28.4를 [19장](chapter-19/index.html)과 비교한다. 보조정리 28.12–28.13과 연습문제 28.4는 독학으로 읽는다.

*진행자 힌트.* 보조정리 28.11의 5단계가 $`s`를 구문적으로 복제하는데도 선형성이 깨지지 않는 이유를 물어보라. L-If의 두 가지는 실행 시 서로 배타적이므로 $`s`의 복사본 가운데 하나만 실행될 수 있다.

# 해답과 더 읽을거리
%%%
tag := "ch28-sol"
number := false
%%%

*28.1.* 바깥 L-Abs에서 $`\varnothing;p{:}T_1\otimes T_2`로 확장한다. L-LetPair에서 $`\{p{:}T_1\otimes T_2\}=\{p{:}T_1\otimes T_2\}\uplus\varnothing`으로 분할하면 검사 대상은 $`p`에 대한 L-Var로, 본체는 $`\varnothing;x{:}T_1,y{:}T_2` 아래에서 타입이 붙는다. L-Pair에서 $`\{x{:}T_1,y{:}T_2\}=\{y{:}T_2\}\uplus\{x{:}T_1\}`로 분할하고 $`y`와 $`x`에 대한 L-Var로 마무리한다.

*28.2.* L-Abs를 두 번 적용하려면 $`\varnothing;f{:}T\multimap T,x{:}T\vdash f\,(f\,x):T`가 필요하다. L-App은 $`\{f,x\}=\Gamma_1\uplus\Gamma_2`로 분할해야 하는데, 바깥 $`f`에 타입을 붙이려면 $`f\in\mathrm{dom}(\Gamma_1)`, $`f\,x`에 타입을 붙이려면 $`f\in\mathrm{dom}(\Gamma_2)`여야 하므로 $`\mathrm{dom}(\Gamma_1)\cap\mathrm{dom}(\Gamma_2)=\varnothing`에 모순된다. $`!`를 쓰면 $`\lambda f{:}\,!(T\multimap T).\,\lambda x{:}T.\,\mathsf{let}\ !g=f\ \mathsf{in}\ g\,(g\,x)`가 타입 $`!(T\multimap T)\multimap T\multimap T`를 가진다. L-LetBang이 $`g`를 $`\Delta`로 옮기고 $`x`는 안쪽 적용에서 한 번 쓰인다.

*28.3.* $`\Delta;\Gamma\vdash t:T`의 유도에 대한 귀납법을 쓴다. L-LetPair 경우의 전제는 $`\Delta;\Gamma_2,x_1{:}T_1,x_2{:}T_2\vdash t_2:T`이다. $`y\in\{x_1,x_2\}`이면 먼저 겹치는 바인더를 $`\mathrm{dom}(\Delta)\cup\mathrm{dom}(\Gamma)\cup\{y,x_1,x_2\}`에 없는 새 변수로 이름을 바꾼다([18장, 보조정리 18.8](chapter-18/index.html#ch18-s2)처럼 높이를 보존하는 이름 바꾸기). 그러면 $`y`가 확장된 문맥과 서로소이므로 귀납가정으로 같은 높이의 $`\Delta,y{:}U;\Gamma_2,x_1'{:}T_1,x_2'{:}T_2\vdash t_2':T`를 얻고 L-LetPair로 결론짓는다.

*28.4.* $`\Gamma_1,x{:}U=\Gamma_a\uplus\Gamma_b`이고 $`D_1:\Delta;\Gamma_a\vdash t_1:T_1\otimes T_2`, $`D_2:\Delta;\Gamma_b,y_1{:}T_1,y_2{:}T_2\vdash t_2:T`($`y_1,y_2`는 새 변수)라 하자. $`\Gamma_a=\Gamma_a',x{:}U`이면 보조정리 28.14(a)로 $`x\notin\mathrm{FV}(t_2)`이고, $`S(D_1)`으로 $`\Delta;\Gamma_a'\uplus\Gamma_2\vdash[x\mapsto s]t_1:T_1\otimes T_2`를 얻어 $`D_2`와 L-LetPair로 $`(\Gamma_a'\uplus\Gamma_2)\uplus\Gamma_b=\Gamma_1\uplus\Gamma_2` 위의 목표를 얻는다. $`\Gamma_b=\Gamma_b',x{:}U`이면 $`x\notin\mathrm{FV}(t_1)`이고, $`\Gamma_1` 자리에 $`\Gamma_b',y_1{:}T_1,y_2{:}T_2`를 넣어($`y_1,y_2\notin\mathrm{dom}(\Gamma_2)`이므로 타당하다) $`S(D_2)`를 적용하면 $`\Delta;(\Gamma_b'\uplus\Gamma_2),y_1{:}T_1,y_2{:}T_2\vdash[x\mapsto s]t_2:T`를 얻고 $`D_1`과 L-LetPair로 $`\Gamma_a\uplus(\Gamma_b'\uplus\Gamma_2)=\Gamma_1\uplus\Gamma_2` 위의 목표를 얻는다.

*28.5.* 먼저 선형 약화를 증명한다: $`\Delta;\Gamma\vdash t:T`이고 $`\Gamma\uplus\Gamma'`가 정의되며 $`\Delta`와 서로소이면 $`\Delta;\Gamma\uplus\Gamma'\vdash t:T`이다. 유도에 대한 귀납법으로 다섯 아핀 잎 규칙(L-Var, L-UVar, L-Unit, L-True, L-False)과 아핀 L-Bang의 결론이 $`\Gamma'`를 바로 흡수하며(L-Bang의 전제는 $`\Delta;\varnothing\vdash t_1:T_1`로 유지된다), L-Abs는 바인더를 $`\Gamma'`와 겹치지 않게 이름을 바꾼 뒤 귀납가정을 쓰고, 분할 규칙은 $`\Gamma'`를 한 전제로 보내며, L-If는 $`\Gamma'`를 가드(또는 두 가지 모두)로 넘긴다. 이어서 보조정리 28.11에서는 1단계($`x`에 대한 L-Var)에서 이제 $`\Gamma_1`이 비어 있지 않을 수 있으므로 $`\Delta;\Gamma_2\vdash s:U`에 $`\Gamma_1`에 의한 선형 약화를 적용해 $`\Delta;\Gamma_1\uplus\Gamma_2\vdash s:U`를 얻는다. 2단계($`z\neq x`인 L-Var, L-UVar, L-Unit, L-True, L-False)와 9단계(빈 선형 문맥 전제와 보조정리 28.14(a)로 $`x\notin\mathrm{FV}(t_1)`인 L-Bang)에서는 $`[x\mapsto s]t=t`이고, 결론 문맥에서 $`x{:}U`를 $`\Gamma_2`로 바꾸면 곧바로 $`\Delta;\Gamma_1\uplus\Gamma_2\vdash t:T`를 얻는다(같은 말로 $`\Gamma_1` 위에서 다시 유도하고 $`\Gamma_2`로 선형 약화한다). 보존을 위해 아핀 L-Bang이 필요한 까닭에 주목하라: $`\varnothing;x{:}\mathsf{Unit}` 아래에서 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ !\mathsf{unit}\ \mathsf{else}\ !\mathsf{unit}`은 $`!\mathsf{unit}`으로 한 걸음 가며, 이것이 $`\varnothing;x{:}\mathsf{Unit}` 아래에서 타입을 유지하는 것은 바로 아핀 L-Bang이 결론에 쓰이지 않은 아핀 바인딩을 허용하기 때문이다.

*28.6.* 각 쓰기마다 핸들을 이어 넘기면 $`\lambda u{:}\mathsf{Unit}.\,\mathsf{close}\ (\mathsf{write}\ (\mathsf{write}\ (\mathsf{open}\ u)\ \mathsf{true})\ \mathsf{false}):\mathsf{Unit}\multimap\mathsf{Unit}`이 된다(또는 `let` 꼴의 β-레덱스로 중간 핸들 $`h_0,h_1,h_2`에 이름을 붙인다). 닫은 뒤에 쓰는 항 $`(\lambda u{:}\mathsf{Unit}.\,\mathsf{write}\ h\ \mathsf{true})\ (\mathsf{close}\ h)`는 L-App의 두 전제 모두에 $`h`를 요구하므로 문맥 분할에 의해 거부된다.

*28.7.* §28.9의 순진한 규칙들 아래에서 $`\{h{:}\mathsf{Handle}\}=\{h{:}\mathsf{Handle}\}\uplus\varnothing`으로 분할한다. 순진한 `let`의 왼쪽 전제에서는 L-Var가 $`\varnothing;h{:}\mathsf{Handle}\vdash h:\mathsf{Handle}`을, 순진한 할당이 $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{ref}\ h:\mathsf{Ref}\ \mathsf{Handle}`을 준다. $`r{:}\mathsf{Ref}\ \mathsf{Handle};\varnothing` 아래의 오른쪽 전제에서는 L-UVar가 $`r:\mathsf{Ref}\ \mathsf{Handle}`을, 순진한 역참조가 $`{!}r:\mathsf{Handle}`을 주며, $`\varnothing\uplus\varnothing` 위의 L-Pair로 $`r{:}\mathsf{Ref}\ \mathsf{Handle};\varnothing\vdash\{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}`을 얻는다. 순진한 `let`으로 두 전제를 합치면 $`\varnothing;h{:}\mathsf{Handle}\vdash\mathsf{let}\ r=\mathsf{ref}\ h\ \mathsf{in}\ \{{!}r,{!}r\}:\mathsf{Handle}\otimes\mathsf{Handle}`이 유도된다. 자원 안전성을 복구하는 상보적 설계는 두 가지이다. (a) _무제한 내용물에만 무제한 참조 허용:_ 저장된 타입이 무제한($`!U` 꼴)일 때에만 $`\Delta;\Gamma\vdash t:\ !U`로부터 할당 $`\Delta;\Gamma\vdash\mathsf{ref}\ t:\mathsf{Ref}\ (!U)`, $`\Delta`로의 무제한 바인딩, 그리고 비소비적 역참조 $`{!}t`를 허용한다. $`\mathsf{Handle}`은 $`!U` 꼴이 아니므로 $`\mathsf{ref}\ h`는 $`\Delta`에 들어갈 수도, $`{!}r`로 읽힐 수도 없다. (b) _임의의 선형 내용물 $`T`에 대한 선형 참조:_ $`\mathsf{Ref}\ T`를 선형으로 유지해($`r{:}\mathsf{Ref}\ T`가 $`\Delta`가 아닌 $`\Gamma`에 머물므로 L-Pair가 두 성분 모두에 $`r`을 쓸 수 없다), 저장된 선형 값을 복사하거나 슬그머니 버리는 비소비적 $`{!}r`과 덮어쓰기 $`r\mathrel{:=}t` 대신 소유권을 이동하는 연산—소비하는 $`\mathsf{free}:\mathsf{Ref}\ T\multimap T`와 선형 $`\mathsf{swap}:\mathsf{Ref}\ T\otimes T\multimap\mathsf{Ref}\ T\otimes T`—을 둔다. 어느 설계에서도 위 반례는 타입이 붙지 않으며, 저장소를 통해 선형 핸들을 복제할 수 없다.

*28.8.* L-If가 $`\Gamma_2`를 `then` 가지와 `else` 가지에 $`\Gamma_2'\uplus\Gamma_2''`로 분할하면, $`\lambda h{:}\mathsf{Handle}.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{close}\ h\ \mathsf{else}\ \mathsf{close}\ h`는 $`h`가 $`\Gamma_2'`와 $`\Gamma_2''` 양쪽에 모두 들어갈 수 없어 타입을 붙이지 못한다. 반대로 두 가지가 서로 무관한 선형 문맥 $`\Gamma_2`와 $`\Gamma_3`을 쓰도록 허용하면 $`\lambda h{:}\mathsf{Handle}.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{close}\ h\ \mathsf{else}\ \mathsf{unit}`에 타입이 붙어 $`b=\mathsf{false}`일 때 $`h`가 슬그머니 누수된다.

*더 읽을거리.* Girard, “Linear Logic”(1987); Wadler, “Linear types can change the world!”(1990); Walker, “Substructural Type Systems”, Pierce 편, _Advanced Topics in Types and Programming Languages_(2005) 1장—이 장의 이중 문맥 표현은 그 정신을 따른다; Harper, _Practical Foundations for Programming Languages_. Rust에 대해서는 Rust Reference와 RustBelt 프로젝트(Jung 외, 2018)가 실제 형식적 설명을 제공하며, 이 장은 그것을 재현하지 않는다.

# 출처와 형식화
%%%
tag := "ch28-notes"
number := false
%%%

Walker, “Substructural Type Systems”, Pierce 편, _Advanced Topics in Types and Programming Languages_(2005), 1장; Girard(1987); Wadler(1990). [원전 절](lambda-card/index.html#lambda-sources)

* *보조정리 28.11 (선형 치환).* Walker(ATTAPL 1장)를 따라 이 책에서 정식화. 종이 증명만 ([§28.6](chapter-28/index.html#ch28-s6)).
* *보조정리 28.12 (무제한 치환).* Walker(ATTAPL 1장)를 따라 이 책에서 정식화. 종이 증명만 ([§28.6](chapter-28/index.html#ch28-s6)).
* *보조정리 28.13 (무제한 약화).* Walker(ATTAPL 1장)를 따라 이 책에서 정식화. 종이 증명만 ([§28.6](chapter-28/index.html#ch28-s6)).
* *보조정리 28.14 (선형 변수는 가지 선택마다 정확히 한 번 나타난다).* 이 책에서 정식화. 종이 증명만 ([§28.6](chapter-28/index.html#ch28-s6)).
* *정리 28.15 (타입 안전성과 자원 안전성).* Walker(ATTAPL 1장)를 따라 이 책에서 정식화. 종이 증명만 ([§28.6](chapter-28/index.html#ch28-s6)).
* *따름정리 28.17 (아핀 치환과 안전성).* 이 책에서 정식화. 종이 증명만 ([§28.7](chapter-28/index.html#ch28-s7)).

이 장을 다루는 Lean 모듈은 아직 없으며, 이 장의 모든 결과는 종이 증명이다.
