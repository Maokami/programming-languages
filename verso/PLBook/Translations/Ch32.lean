-- English SHA-256: 46ba8cb4b82597a74f6e2be0ab6dc194877c1881581472af6d5126eea6c531b9
-- Terminology SHA-256: cf5f30df023758629ffa145c99391fd91e1173271527a72cc3c1548b4eaba447
import PLBook.Disclosure
import PLBook.IMP.Fold
import PLBook.Category.Algebra

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "초기 대수·fold와 범주론 연결" =>
%%%
tag := "ch32"
file := "chapter-32"
%%%

:::chapterGuide
*이 장에서.* 3부(논리 관계, 영역 이론, PCF)의 셋째 장으로, [30–31장](chapter-30/index.html)의 논리 관계를 마친 뒤 [1장](chapter-01/index.html)의 산술식과 [21장](chapter-21/index.html)의 재귀 타입으로 돌아간다.

*이 장의 목표.* 식 트리에서 네 생성자 등식이 함수 하나(_접기_)를 유일하게 정함을 보이고 접기 융합 법칙을 증명한다. 이어서 두 결과를 자기 함자에 대한 $`F`-대수의 초기성으로 다시 표현한다. 여기서 Lambek 보조정리를 이끌어 낸다.

*이어지는 내용.* [33장](chapter-33/index.html)은 집합과 초기 대수를 완비 부분 순서와 최소 고정점으로 바꾸어, PCF의 일반 재귀([34–36장](chapter-34/index.html))에 의미를 부여할 틀을 마련한다.
:::

*Lean 4* · [Fold.lean](lean/Fold.html), [Algebra.lean](lean/Algebra.html) (번호 붙은 결과 6개 중 3개 검사됨: 정리 32.4, 보조정리 32.8, 보조정리 32.13; 따름정리 32.5, 32.7과 정리 32.12는 종이 증명; [출처와 형식화](chapter-32/index.html#ch32-notes) 참조).

# 동기: 트리 하나, 여러 가지 읽기
%%%
tag := "ch32-s0"
%%%

[31장의 클라이언트 트리](chapter-31/index.html#ch31-s1)에서 각 노드는 무엇을 만들었을까? 시작 상태를 나중에 정하면 트리 $`k`의 결과는 함수 $`d\mapsto\mathrm{obs}(k,d)`다. 따라서 결과 공간은 $`A\to\mathbb N`이다. 잎 $`\mathsf{done}`은 읽기 연산 $`g`를 준다. 자식의 결과가 $`h`라면 $`\mathsf{adv}`의 결과는 $`h\circ f`다. 먼저 카운터를 증가시킨 다음 자식을 실행하기 때문이다. $`\mathsf{test}`에서는 상태 $`d`를 어느 자식의 함수에 넘길지 고른다. $`g(d)=0`이면 첫째 함수에, 아니면 둘째 함수에 같은 상태를 넘긴다.

이 세 규칙이 접기를 유일하게 정한다. 두 후보가 자식들에서 같은 결과를 내면 부모에서도 규칙에 따라 같은 결과를 내야 한다. 트리와 결과를 모두 바꾸어도 이 논증이 통할까?

$`\sigma(x)=3`인 상태 $`\sigma`를 고정하자. 식 $`x+4`는 7로 평가된다. 이 식의 구문 트리에는 노드가 세 개 있다. 변수 잎, 리터럴 잎, 그리고 뿌리의 덧셈이다. 평가는 잎에서 위로 진행한다. $`x`를 조회하고, 리터럴 $`4`를 읽고, 뿌리에서 두 결과를 더한다.

컴파일러 엔지니어는 같은 트리를 다른 여러 방식으로 읽는다. 예쁜 출력기는 문자열을 만든다. 레지스터 할당기는 노드 수를 센다. 의존성 분석은 자유 변수를 모은다. 코드 생성기는 스택 명령어 목록을 내보낸다([부록 A.1](appendix-a1/index.html#app-a1-s1)). 이 패스들은 모두 같은 꼴이다. 각 잎에 결과를 하나 고르고, 각 이항 노드에서 두 자식의 결과를 어떻게 결합할지 고른다.

[1장, §1.2](chapter-01/index.html#ch01-s2)에서는 이런 등식 네 개로 평가를 정의했다. 그때는 네 등식이 함수를 유일하게 정한다는 사실을 일반적으로 증명하지 않고 넘어갔다. 이제 그 이유를 밝혀 보자. _같은 생성자에 새 연산을 지정해도 그 등식을 만족하는 함수가 둘일 수 없는 이유는 무엇일까?_

먼저 구체적인 식 트리에서 답을 찾자. 구조적 귀납법으로 1장의 네 생성자에 대해 접기의 존재와 유일성을 증명한다(정리 32.4). 이어서 융합 법칙을 얻는다(보조정리 32.8). 두 증명은 [`Fold.lean`](lean/Fold.html)에서 확인할 수 있다. 다음으로 범주론의 관점에서 보자. 데이터 타입의 한 층을 자기 함자 $`F`로 나타내면 같은 논증을 _모든_ 귀납적 데이터 타입에 적용할 수 있다. 여기서 _초기 $`F`-대수_라는 개념이 나온다. 그 구조 사상은 언제나 전단사다(Lambek 보조정리, 보조정리 32.13, [`Algebra.lean`](lean/Algebra.html)에서 검사됨). 이 관점으로 세 가지 질문에 답해 보자. [21장](chapter-21/index.html#ch21)의 동형재귀 타입에 왜 `fold`와 `unfold`가 나타날까? 어떤 “데이터 타입”은 왜 존재할 수 없을까? [33장](chapter-33/index.html#ch33)의 최소 고정점은 어떻게 같은 패턴을 일반화할까?

# 집합 위의 네 연산
%%%
tag := "ch32-s1"
%%%

정의는 뒤로 미루고 손 계산부터 시작한다.

*고정된 상태에서의 평가.* 변수는 $`\sigma`에서의 조회로, 리터럴은 그 정수로, 뿌리는 정수 덧셈으로 해석한다. $`x+4`에서는 $`3+4=7`이다. $`x-4`에서는 뿌리에서 뺄셈을 써서 $`-1`을 얻는다. 결과는 $`\mathbb Z`에 속한다.

*노드 수 세기.* 각 잎에 수 $`1`을 준다. 두 이항 노드 어디에서든 자식의 수 $`i,j`를 $`1+i+j`로 결합한다. $`x+4`와 $`x-4`는 모두 노드가 세 개이다. 결과는 $`\mathbb N`에 속한다.

*잎 단어.* 글자 `N`과 `X`로 이루어진 유한 단어를 결과로 잡는다. 모든 리터럴은 `N`으로, 모든 변수는 `X`로 보낸다. 이항 노드에서는 두 자식 단어를 순서대로 이어 붙인다. 그러면 $`\operatorname{add}(\operatorname{var}(x),\operatorname{lit}(7))`은 `XN`을, $`\operatorname{add}(\operatorname{lit}(7),\operatorname{var}(x))`는 `NX`를 준다. 정수 덧셈은 모든 상태에서 이 두 트리에 같은 값을 주므로, 이 읽기는 평가가 같다고 보는 트리들을 구별한다.

$`E`를 [1장, 정의 1.1](chapter-01/index.html#ch01-s1)의 식들의 집합, $`V`를 변수 이름(문자열)의 집합이라 하자.

*정의 32.1 (식 연산).* *식 대수*(expression algebra)는 집합 $`A`와 다음 네 연산의 묶음이다.

$$`L:\mathbb Z\to A,\qquad V_A:V\to A,\qquad P,M:A\times A\to A.`

연산은 어떤 법칙도 만족할 필요가 없다. 결합법칙, 교환법칙, 항등원을 전혀 가정하지 않는다.

*예 32.2 (세 대수).* 표 32.1은 위의 세 읽기를 식 대수로 정리한 것이다.

*표 32.1 (세 식 대수).*

:::table +header
*
  * 읽기
  * 바탕 집합 $`A`
  * $`L(n)`
  * $`V_A(x)`
  * $`P(a,b)`
  * $`M(a,b)`
*
  * $`\sigma`에서의 평가
  * $`\mathbb Z`
  * $`n`
  * $`\sigma(x)`
  * $`a+b`
  * $`a-b`
*
  * 노드 수
  * $`\mathbb N`
  * $`1`
  * $`1`
  * $`1+a+b`
  * $`1+a+b`
*
  * 잎 단어
  * $`\{N,X\}^*`
  * `N`
  * `X`
  * $`ab`
  * $`ab`
:::

특별한 역할을 하는 넷째 대수가 있다. _트리 대수_는 바탕 집합이 $`E` 자신이고, 그 연산은 생성자 $`\operatorname{lit},\operatorname{var},\operatorname{add},\operatorname{sub}`이다. 예를 들어 덧셈 연산은 주어진 두 트리로 덧셈 노드를 만든다.

트리 $`\operatorname{add}(\operatorname{lit}(1),\operatorname{lit}(2))`와 $`\operatorname{lit}(3)`은 모든 상태에서 $`3`으로 평가되지만, 노드 수는 각각 $`3`과 $`1`이다. 트리 대수는 이 두 트리를 구별해 둔다. 트리 대수는 어떤 법칙도 부과하지 않으므로, 뺄셈처럼 결합적이지도 교환적이지도 않은 연산을 가진 대수를 포함해 모든 식 대수에서 읽을 수 있다.

*정의 32.3 (생성자 등식; 접기).* $`A`를 식 대수라 하자. 함수 $`h:E\to A`가 모든 정수 $`n`, 모든 이름 $`x`, 모든 $`e_1,e_2\in E`에 대해 다음을 만족하면 $`A`에 대한 *생성자 등식*(constructor equations)을 만족한다고 한다.

$$`\begin{aligned}
h(\operatorname{lit} n)&=L(n) & h(\operatorname{var} x)&=V_A(x)\\
h(\operatorname{add}(e_1,e_2))&=P(h(e_1),h(e_2)) & h(\operatorname{sub}(e_1,e_2))&=M(h(e_1),h(e_2)).
\end{aligned}`

네 등식을 모두 만족하는 함수를 $`A`에 대한 *접기*(fold)라 한다. 이항 노드에서 연산은 왼쪽 자식의 결과를 첫째로, 오른쪽 자식의 결과를 둘째로 받는다.

# 접기의 존재와 유일성
%%%
tag := "ch32-s2"
%%%

접기 후보 $`g,h`를 식 $`(x+1)+2`에서 비교하자. 뿌리의 덧셈 등식에 따라 $`g((x+1)+2)`와 $`h((x+1)+2)`는 각각 두 자식 $`x+1`과 $`2`에서 얻은 값에 해당 대수의 연산을 적용한 결과다. 두 자식에서 값이 같으면 뿌리에서도 같다. $`x+1`에서 한 번 더 내려가면 잎 $`x`와 $`1`이 남는다. 잎에서는 등식이 두 함수의 값을 똑같이 정한다. 이 과정을 구조적 귀납법으로 정리할 수 있다.

*정리 32.4 (접기의 존재와 유일성).* 모든 식 대수 $`(A,L,V_A,P,M)`에 대해, 정의 32.3의 생성자 등식을 만족하는 함수 $`h:E\to A`가 존재한다. 더욱이 같은 등식을 만족하는 모든 $`g:E\to A`에 대해 $`g=h`이다.

*증명 전략.* 존재는 구조적 재귀에 의한 정의이다. 재귀 정의의 각 절이 _곧_ 네 등식 가운데 하나이고, 자식의 높이가 더 작으므로 재귀는 끝난다. 유일성은 $`e\in E`에 대한 구조적 귀납법([1장, §1.1](chapter-01/index.html#ch01-s1))으로, 귀납 성질은 $`Q(e)\coloneqq g(e)=h(e)`이다. $`g`에 대한 양화는 귀납 _바깥_에서 고정한다. $`g`나 $`A`를 바꿀 필요가 전혀 없으므로 귀납가정을 일반화할 필요가 없다. 귀납가정을 쓰는 경우는 두 이항 경우뿐이다.

*증명.* 존재. 구조적 재귀로 $`h`를 정의한다.

1. $`h(\operatorname{lit} n)\coloneqq L(n)`이고 $`h(\operatorname{var} x)\coloneqq V_A(x)`이다.
2. $`h(\operatorname{add}(e_1,e_2))\coloneqq P(h(e_1),h(e_2))`이고 $`h(\operatorname{sub}(e_1,e_2))\coloneqq M(h(e_1),h(e_2))`이다.
3. 모든 재귀 호출은 높이가 엄격히 더 작은 직접 자식에 대해 일어난다. 따라서 $`h`는 모든 유한 트리에서 정의되고, 네 등식은 정의에 의해 성립한다.

유일성. 등식을 만족하는 $`g:E\to A`를 고정한다. 구조적 귀납법으로 $`\forall e\in E.\ Q(e)`를 증명한다.

1. 경우 $`e=\operatorname{lit} n`. $`g`의 등식과 $`h`의 정의에 의해 $`g(e)=L(n)=h(e)`이다.
2. 경우 $`e=\operatorname{var} x`. $`g(e)=V_A(x)=h(e)`이다.
3. 경우 $`e=\operatorname{add}(e_1,e_2)`. 귀납가정은 $`Q(e_1):\ g(e_1)=h(e_1)`과 $`Q(e_2):\ g(e_2)=h(e_2)`이다.
4. $`g`의 덧셈 등식에서 $`g(e)=P(g(e_1),g(e_2))`를 얻는다.
5. 왼쪽 인수를 $`Q(e_1)`로, 오른쪽 인수를 $`Q(e_2)`로 바꿔 쓰면 $`P(h(e_1),h(e_2))`를 얻는다.
6. $`h`의 정의에 의해 이것은 $`h(e)`와 같으므로 $`Q(e)`가 증명된다.
7. 경우 $`e=\operatorname{sub}(e_1,e_2)`. 같은 가정으로 $`g(e)=M(g(e_1),g(e_2))=M(h(e_1),h(e_2))=h(e)`이다.

모든 $`e`에 대해 $`g(e)=h(e)`이므로 함수 외연성에 의해 $`g=h`이다. $`\square`

[부록 A.1](appendix-a1/index.html#app-a1-s2)의 컴파일러 정당성 증명에 필요한 결과가 바로 정리 32.4다. 여기서 [표 32.2](chapter-32/index.html#ch32-s4-p-8b5532938985)로 건너뛰어 유한 트리의 구조적 귀납법과 Scott 귀납을 비교한 뒤 곧장 부록이나 [33장](chapter-33/index.html)으로 가도 좋다. 범주론으로 일반화하는 과정이 궁금하면 이 장의 심화 내용인 [$`F`-대수와 초기성](chapter-32/index.html#ch32-s4), Lambek 보조정리(보조정리 32.13)까지 이어서 읽자.

여기서 함자 $`F`는 트리 한 층의 모양을 나타낸다. [정의 33.7](chapter-33/index.html#ch33-s2)의 카운트다운 연산자 $`F`는 후보 함수 $`g`를 받아 다음 근사 $`F(g)`를 만든다.

:::disclosure
Lean 4 형식화 · PLBook.IMP.uniqueFold

```signature
theorem PLBook.IMP.uniqueFold {A : Type u} (ops : PLBook.IMP.Operations A) :
    ∃ h, PLBook.IMP.constructorEquations ops h ∧
      ∀ g, PLBook.IMP.constructorEquations ops g → g = h
```

증인은 구조적 재귀로 정의한 `fold ops`이며, 네 등식은 `rfl`로 성립한다. 유일성은 `funext` 뒤에 `induction e`를 적용하고, 각 이항 경우에서 경쟁 함수의 등식과 두 귀납가정으로 바꿔 쓴다. 구조체 `Operations`는 `aexp` 생성자 `CONST`, `VAR`, `PLUS`, `MINUS`에 대응하는 정의 32.1의 네 연산을 묶는다.

[Fold.lean에서 전체 증명 보기](lean/Fold.html#uniqueFold)
:::

# 접기로서의 평가, 준동형, 초기성
%%%
tag := "ch32-s3"
%%%

예 32.2의 평가 대수는 고정된 상태 하나에 의존한다. 모든 상태를 한꺼번에 해석하려면 변수의 결과가 _모든_ 상태에서의 값을 기록해야 한다. 그래서 바탕 집합을 $`A=\Sigma\to\mathbb Z`로 잡는다. 여기서 $`\Sigma`는 상태들의 집합이다([1장, 정의 1.2](chapter-01/index.html#ch01-s1)). 네 연산은 다음과 같다.

* 리터럴은 상수 함수 $`\sigma\mapsto n`을 준다.
* 변수는 조회 함수 $`\sigma\mapsto\sigma(x)`를 준다.
* 덧셈은 점별 합 $`(q,r)\mapsto(\sigma\mapsto q(\sigma)+r(\sigma))`이다.
* 뺄셈은 점별 차이다.

이 대수에서 접기는 $`x+4`를 $`\sigma\mapsto\sigma(x)+4`로 보낸다.

*따름정리 32.5 (표시는 접기이다; 합성성).* 사상 $`e\mapsto\llbracket e\rrbracket\coloneqq(\sigma\mapsto\mathrm{eval}(e,\sigma))`는 함수 대수 $`\Sigma\to\mathbb Z`로 가는 유일한 접기이다.

*증명.* [1장, 정의 1.3](chapter-01/index.html#ch01-s2)에 의해 $`\mathrm{eval}`은 모든 상태에서 네 정의 등식을 만족한다. 이 등식들을 $`\sigma`에 대해 점별로 읽으면 정확히 함수 대수의 생성자 등식이 된다. 그러면 정리 32.4에 의해 $`\llbracket\cdot\rrbracket`는 접기와 같다. $`\square`

이것이 1장에서 말한 _합성적_이라는 낱말의 정확한 내용이다. 부모 노드의 의미는 자식들의 의미만으로 계산된다.

*정의 32.6 (준동형; 초기 대수).* $`A`와 $`B`를 식 대수라 하자. 함수 $`\varphi:A\to B`가 네 연산을 모두 보존하면, 즉 모든 $`n,x,a,a'`에 대해 다음이 성립하면 *준동형*(homomorphism)이라 한다.

$$`\varphi(L_A n)=L_B n,\quad \varphi(V_A x)=V_B x,\quad \varphi(P_A(a,a'))=P_B(\varphi a,\varphi a'),\quad \varphi(M_A(a,a'))=M_B(\varphi a,\varphi a').`

대수 $`I`는 모든 대수 $`A`로 가는 준동형 $`I\to A`가 정확히 하나 존재할 때 *초기 대수*(initial algebra)라 한다.

트리 대수에서 출발하는 사상에서는 “준동형”과 “생성자 등식을 만족함”이 같은 조건이다. 따라서 정리 32.4는 다음과 같이 읽힌다.

*따름정리 32.7 (트리 대수는 초기 대수이다).* 모든 식 대수 $`A`에 대해 트리 대수 $`E`에서 $`A`로 가는 준동형이 정확히 하나 존재하며, 그것은 정의 32.3의 접기이다. $`\square`

범주론의 언어로는 이 유일한 사상을 $`A`로의 *카타모피즘*(catamorphism)이라 하며, 흔히 $`(\!|A|\!)`로 쓴다. 이 책에서는 _접기_라는 이름을 계속 쓴다.

초기성의 유일성 절반은 재사용할 수 있는 증명 원리이다. 생성자 등식을 만족하는 사상은 _모두_ 접기이므로, 새로 귀납을 쓰지 않고 국소 등식만 확인해 두 함수가 같음을 보일 수 있다.

*보조정리 32.8 (융합).* $`h_A:E\to A`를 $`A`로의 접기라 하고, $`\varphi:A\to B`를 준동형이라 하자. 그러면 $`\varphi\circ h_A=h_B`이다. 여기서 $`h_B`는 $`B`로의 접기이다.

*증명 전략.* 귀납을 쓰지 않는다. 대신 $`\varphi\circ h_A`가 $`B`의 생성자 등식을 만족함을 보이고 정리 32.4의 유일성 절반에 기댄다.

*증명.*

1. 잎: $`\varphi(h_A(\operatorname{lit} n))=\varphi(L_A n)=L_B n`이고, 마찬가지로 $`\varphi(h_A(\operatorname{var} x))=V_B x`이다.
2. 덧셈: $`\varphi(h_A(\operatorname{add}(e_1,e_2)))=\varphi(P_A(h_A e_1,h_A e_2))=P_B(\varphi(h_A e_1),\varphi(h_A e_2))`.
3. 뺄셈: $`M_A,M_B`로 같은 계산을 한다.
4. 따라서 $`\varphi\circ h_A`는 $`B`에 대한 생성자 등식을 만족한다. 정리 32.4의 유일성 부분에 의해 $`\varphi\circ h_A=h_B`이다. $`\square`

:::disclosure
Lean 4 형식화 · PLBook.IMP.foldFusion

```signature
theorem PLBook.IMP.foldFusion {α : Type u} {β : Type v}
    (A : PLBook.IMP.Operations α) (B : PLBook.IMP.Operations β)
    (φ : α → β) (hφ : A.Hom B φ) :
    φ ∘ PLBook.IMP.fold A = PLBook.IMP.fold B
```

새 귀납 없이 종이 증명을 그대로 따른다. `hφ`로 `φ ∘ fold A`가 `constructorEquations B`를 만족함을 보인 뒤, `uniqueFold B`의 유일성 부분으로 이를 `fold B`와 동일시한다.

[Fold.lean에서 전체 증명 보기](lean/Fold.html#foldFusion)
:::

예를 들어 고정된 상태 $`\sigma`에서의 평가는 함수 대수에서 고정 상태 대수 $`\mathbb Z`로 가는 준동형 $`q\mapsto q(\sigma)`를 준다. 융합에 의해 “함수로 접은 뒤 $`\sigma`에 적용하기”는 모든 트리에서 한꺼번에 “$`\sigma`에서의 조회를 써서 $`\mathbb Z`로 곧바로 접기”와 같다. $`\sigma(x)=3`일 때 $`x-4`에서 두 길은 모두 $`-1`을 준다. 컴파일러 작성자는 같은 보조정리로 트리 위의 연속된 두 패스를 하나로 합친다.

# 범주론적 일반화: $`F`-대수
%%%
tag := "ch32-s4"
%%%

정리 32.4의 증명은 생성자가 _네_ 개라는 사실이나 각 생성자의 항수에 전혀 의존하지 않았다. 이제 “트리 한 층의 모양”을 함자로 추상화한다. 범주 $`\mathbf{Set}`에서 작업한다. 그 대상은 집합이고 사상은 함수이다.

*정의 32.9 (자기 함자; 식 함자).* $`\mathbf{Set}` 위의 _자기 함자_ $`F`는 각 집합 $`X`에 집합 $`F X`를, 각 함수 $`f:X\to Y`에 함수 $`F f:F X\to F Y`를 대응시키며 $`F(\mathrm{id}_X)=\mathrm{id}_{FX}`와 $`F(g\circ f)=F g\circ F f`를 만족한다. _식 함자_는 다음과 같다.

$$`F_E X\;=\;\mathbb Z\;+\;V\;+\;X\times X\;+\;X\times X,`

여기서 $`+`는 꼬리표 붙은 서로소 합집합이다. 사상에는 $`F_E f(\mathrm{in}_1 n)=\mathrm{in}_1 n`, $`F_E f(\mathrm{in}_2 x)=\mathrm{in}_2 x`로 작용하고, 두 곱 합항에서는 두 성분 모두에 $`f`를 적용한다. $`F_E X`의 원소는 “자식들에 $`X`의 원소가 붙은 노드 하나”이다.

*정의 32.10 ($`F`-대수; 준동형; 초기 대수).* 자기 함자 $`F`에 대해 _$`F`-대수_는 $`\alpha:F A\to A`인 쌍 $`(A,\alpha)`이다. *준동형*(homomorphism) $`\varphi:(A,\alpha)\to(B,\beta)`는 다음을 만족하는 함수 $`\varphi:A\to B`이다.

$$`\varphi\circ\alpha\;=\;\beta\circ F\varphi\qquad\text{(as maps } FA\to B).`

모든 $`F`-대수 $`(A,\alpha)`에 대해 준동형 $`(\!|\alpha|\!):(I,\mathrm{in})\to(A,\alpha)`가 정확히 하나 존재하면 $`F`-대수 $`(I,\mathrm{in})`을 *초기 대수*(initial algebra)라 하고, 그 준동형을 *카타모피즘*(catamorphism) 또는 *접기*(fold)라 한다.

*예 32.11 (네 연산은 대수 사상 하나이다).* 정의 32.1의 의미의 식 대수는 $`F_E`-대수와 같은 것이다. $`L,V_A,P,M`이 주어지면 그 _쌍대 짝_(copairing) $`[L,V_A,P,M]:F_E A\to A`를 만든다. 이 사상은 첫째 합항에 $`L`을, 둘째 합항에 $`V_A`를 적용하는 식으로 작용한다. 거꾸로 $`\alpha`를 각 합항으로 제한하면 네 연산을 되찾는다. 준동형 사각형을 합항별로 풀어 쓰면 정확히 정의 32.6의 네 등식이 나온다. 예를 들어 둘째 합항은 $`\varphi(V_A x)=V_B x`를, 셋째 합항은 $`\varphi(P_A(a,a'))=P_B(\varphi a,\varphi a')`를 준다.

다른 친숙한 데이터 타입은 다른 함자에서 나온다.

* $`F X=1+X`의 초기 대수는 $`[\mathsf{zero},\mathsf{succ}]`를 갖춘 자연수이다. 여기서 나가는 접기는 반복이다: $`h(0)=z`, $`h(k+1)=s(h(k))`.
* $`F X=1+\mathbb Z\times X`의 초기 대수는 $`[\mathsf{nil},\mathsf{cons}]`를 갖춘 정수 리스트이고, 그 접기는 `foldr`이다.

*정리 32.12 (식 트리는 초기 $`F_E`-대수이다).* $`\mathrm{in}_E=[\operatorname{lit},\operatorname{var},\operatorname{add},\operatorname{sub}]:F_E E\to E`라 하자. 그러면 $`(E,\mathrm{in}_E)`는 초기 $`F_E`-대수이다.

*증명.* 예 32.11에 의해 $`F_E`-대수는 식 대수에 대응하고, 두 개념의 준동형은 같은 함수들이다. 이 대응 아래에서 이 진술은 정확히 따름정리 32.7이며, 그것은 정리 32.4에서 따른다. $`\square`

같은 증명이 모든 _다항_ 함자, 즉 상수 집합과 $`X`의 복사본들의 유한 곱을 유한 번 더한 함자에 대해 통한다. 초기 대수는 노드 모양이 $`F`가 나열한 것들인 유한 트리들의 집합이다. 존재는 구조적 재귀이고 유일성은 구조적 귀납법이다.

*Lambek 보조정리: 초기 대수는 고정점이다.* 직관적으로 식 트리는 _곧_ 트리들에 함자 한 층을 적용한 것이다. 트리를 뿌리 생성자와 자식들로 쪼개도 잃는 것이 없고, 다시 조립하면 원래 트리를 되찾는다. 초기성은 이것이 일반적으로 성립하도록 강제한다.

*보조정리 32.13 (Lambek).* $`(I,\mathrm{in})`이 초기 $`F`-대수이면 $`\mathrm{in}:F I\to I`는 전단사이다. 따라서 $`I\cong F I`이다.

*증명 전략.* 역사상 $`\mathrm{out}:I\to FI`가 필요하다. 초기성으로는 $`I`에서 _나가_ 대수로 가는 사상만 만들 수 있으므로, $`FI`를 대수로 만들고 접기를 취한다. 그 뒤 준동형 $`I\to I`에 유일성을 적용하고 함자 법칙을 쓴다.

*증명.*

1. $`F\,\mathrm{in}:F(FI)\to FI`이므로 $`(FI,F\,\mathrm{in})`은 $`F`-대수이다. $`\mathrm{out}:I\to FI`를 유일한 준동형이라 하면 $`\mathrm{out}\circ\mathrm{in}=F\,\mathrm{in}\circ F\,\mathrm{out}`이다.
2. 필요한 사각형 $`\mathrm{in}\circ F\,\mathrm{in}=\mathrm{in}\circ F\,\mathrm{in}`이 자명하게 성립하므로, $`\mathrm{in}` 자체가 준동형 $`(FI,F\,\mathrm{in})\to(I,\mathrm{in})`이다.
3. 준동형은 합성에 닫혀 있으므로 $`\mathrm{in}\circ\mathrm{out}:(I,\mathrm{in})\to(I,\mathrm{in})`은 준동형이다. $`\mathrm{id}_I`도 준동형이다. 초기 대수에서 나가는 준동형의 유일성에 의해 $`\mathrm{in}\circ\mathrm{out}=\mathrm{id}_I`이다.
4. 1단계와 함자 법칙에 의해 $`\mathrm{out}\circ\mathrm{in}=F\,\mathrm{in}\circ F\,\mathrm{out}=F(\mathrm{in}\circ\mathrm{out})=F(\mathrm{id}_I)=\mathrm{id}_{FI}`이다.
5. 3단계와 4단계에서 $`\mathrm{in}`과 $`\mathrm{out}`은 서로 역사상이다. $`\square`

:::disclosure
Lean 4 형식화 · PLBook.Category.lambek

```signature
theorem PLBook.Category.lambek {F : Type u → Type u} [Functor F] [LawfulFunctor F]
    (I : PLBook.Category.FAlg F) (hI : PLBook.Category.IsInitial I) :
    ∃ out : I.carrier → F I.carrier,
      (∀ x, I.alg (out x) = x) ∧ (∀ y, out (I.alg y) = y)
```

순수 Lean 4에서 `[LawfulFunctor F]`를 사용해 증명한다. `FI := ⟨F I.carrier, (I.alg <$> ·)⟩`를 구성해 `hI FI`로 `out`을 얻고, `hI I`와 `FAlg.isHom_comp`/`FAlg.isHom_id`로 `I.alg ∘ out = id`를 보인 뒤 `comp_map`과 `id_map`으로 `out (I.alg y)`를 줄인다.

[Algebra.lean에서 전체 증명 보기](lean/Algebra.html#lambek)
:::

식에서 $`\mathrm{out}`은 패턴 매칭이다. $`\operatorname{add}(e_1,e_2)`를 $`\mathrm{in}_3(e_1,e_2)`로 보낸다.

*연결: 재귀 타입(21장)과 최소 고정점(33장).*

*재귀 타입.* [21장](chapter-21/index.html#ch21)에서 동형재귀 타입 $`\mu X.\,T`에는 두 항 형식 `fold`($`T[\mu X.T/X]\to\mu X.T`)와 반대 방향의 `unfold`가 딸려 있고, 타입 체계는 둘을 서로 역으로 다룬다. 보조정리 32.13을 통해 읽으면 이 둘은 $`\mathrm{in}`과 $`\mathrm{out}`이다. $`\mathsf{List}=\mu X.\,\mathsf{Unit}+\mathsf{Int}\times X` 같은 타입은 $`F X=1+\mathbb Z\times X`의 초기 대수를 가리키며, 그 생성자 $`\mathsf{nil},\mathsf{cons}`는 $`\mathrm{in}`을 각 합항으로 제한한 것이다.

이름이 겹친다는 점에 주의하자. 21장의 `fold`는 한 층짜리 생성자 $`\mathrm{in}`이고, 이 장의 _접기_는 트리 전체에 대한 카타모피즘 $`(\!|\alpha|\!)`이다. 카타모피즘은 21장의 기본 연산으로부터 일반 재귀로 정의할 수 있다: $`(\!|\alpha|\!)=\mathsf{fix}\,(\lambda h.\ \alpha\circ F h\circ\mathsf{unfold})`. 이 재귀가 해를 정확히 하나 가지며 그 해가 전체 함수임을 보장하는 것이 초기성이다. PCF처럼 일반 재귀가 있으면 타입 $`\mu X.T`에 발산하는 값과 무한 값이 들어오고, 이 보장은 깨진다. [33장](chapter-33/index.html#ch33)이 다루는 간극이 바로 이것이다.

*최소 고정점.* 다항 함자의 초기 대수는 공집합에서 출발하는 반복으로 만든다.

$$`E_0=\varnothing,\qquad E_{k+1}=F_E(E_k),\qquad E=\textstyle\bigcup_k E_k,`

여기서 $`E_k`는 높이가 $`k`보다 작은 트리들을 담는다(자명한 포함 사상을 따라 동일시한다). 이것은 [8장](chapter-08/index.html#ch08)의 Kleene 사슬 $`\bot\sqsubseteq f(\bot)\sqsubseteq f^2(\bot)\sqsubseteq\cdots`과 같은 패턴이다. 초기성은 “최소 고정점”의 집합 수준 대응물이다. [33장](chapter-33/index.html#ch33)은 완비 부분 순서에서 이 유비를 정확하게 만든다.

*표 32.2 (초기 대수 대 최소 고정점).*

:::table +header
*
  * 관점
  * 초기 대수 (이 장)
  * 최소 고정점 ([8장](chapter-08/index.html), [33장](chapter-33/index.html))
*
  * 바탕 구조
  * 범주 $`\mathbf{Set}`, 자기 함자 $`F`
  * 영역 $`D`, 연속 함수 $`f:D\to D`
*
  * 특징지어지는 대상
  * $`I\cong FI`인 $`(I,\mathrm{in})` (보조정리 32.13)
  * $`f(\mathrm{lfp}(f))=\mathrm{lfp}(f)`인 $`\mathrm{lfp}(f)`
*
  * “최소 / 초기”의 뜻
  * 모든 대수로 가는 유일한 준동형
  * $`f(d)\sqsubseteq d`인 모든 $`d`에 대해 $`\mathrm{lfp}(f)\sqsubseteq d`
*
  * 구성
  * $`\bigcup_k F^k(\varnothing)`
  * $`\bigsqcup_k f^k(\bot)`
*
  * 증명 원리
  * 접기의 유일성 / 구조적 귀납법
  * Scott (고정점) 귀납
*
  * 비종료를 다루는가?
  * 아니다: 모든 값이 유한 트리이고 모든 접기가 전체 함수이다
  * 그렇다: $`\bot`이 발산을 나타낸다
:::

이 장의 구체적 관점과 범주론적 관점도 나란히 정리해 둔다.

*표 32.3 (식 접기의 구체적 관점 대 범주론적 관점).*

:::table +header
*
  * 관점
  * 구체적 관점 (§§32.2–32.4)
  * 범주론적 관점 (§32.5)
*
  * 대수
  * $`L,V_A,P,M`을 갖춘 집합
  * $`\alpha:F_E A\to A`
*
  * 준동형
  * 보존 등식 네 개
  * 사각형 하나 $`\varphi\circ\alpha=\beta\circ F\varphi`
*
  * 주 정리
  * 정리 32.4 ([`Fold.lean`](lean/Fold.html#uniqueFold))
  * 정리 32.12와 보조정리 32.13 ([`Algebra.lean`](lean/Algebra.html#lambek))
*
  * 적용 범위
  * 데이터 타입 하나
  * 모든 다항 함자 (자연수, 리스트, 트리, ADT)
:::

# 범위, 반례, 33장으로 가는 다리
%%%
tag := "ch32-s5"
%%%

정리 32.4는 유한 트리가 아닌 구조에 대해서는 아무것도 말하지 않는다. 세 반례로 그 한계를 표시한다.

*예 32.14 (초기성이 실패하는 경우).*

1. *순환 대상.* $`E`에 $`q=\operatorname{add}(q,q)`인 대상 $`q`를 추가한다. 노드 수 세기 등식은 $`k=1+2k`인 자연수를 요구하는데, 그런 수는 없다. 증명의 존재 절반은 모든 자식이 엄격히 작다는 사실을 썼다. 순환 트리나 무한 트리는 이 사실을 깨뜨리며, 이런 대상은 초기 대수가 아니라 _종대수_(final coalgebra)로 자연스럽게 기술된다.
2. *바탕 집합 위의 법칙.* $`E`를 $`\operatorname{add}(e_1,e_2)=\operatorname{add}(e_2,e_1)`로 몫을 내면, `XN` $`\neq` `NX`이므로 잎 단어 대수는 더 이상 잘 정의된 접기를 주지 않는다. 트리 대수가 초기인 까닭은 바로 어떤 법칙도 만족하지 않기 때문이다.
3. *다항이 아닌 함자.* 멱집합 함자 $`\mathcal P`는 초기 대수를 갖지 않는다. $`(I,\mathrm{in})`이 초기 대수라면 보조정리 32.13에 의해 전단사 $`I\cong\mathcal P(I)`가 생기는데, 이는 Cantor 정리에 모순이다. 따라서 “원소가 자기 자신의 집합들인 데이터 타입”은 귀납적 타입으로 존재할 수 없다.

셋째 반례에는 타입 쪽 짝이 있다. $`\mu X.\,X\to\mathbb Z`처럼 화살표 왼쪽을 거치는 재귀는 다항이 아니며, $`\mathbf{Set}`에서는 같은 기수 문제를 겪는다. 비타입 람다 계산에는 바로 이런 “타입” $`D\cong D\to D`가 필요하다.

*33장으로 가는 다리.* [21장](chapter-21/index.html#ch21)의 `fix`와 PCF의 일반 재귀는 발산할 수 있는 프로그램을 만든다. 그 의미는 전체 함수인 접기를 갖춘 보통 집합 안에 있을 수 없다. [33장](chapter-33/index.html#ch33)은 완비 부분 순서와 연속 함수로 옮겨 간다. 거기서는 모든 연속 사상이 최소 고정점을 가지며, 이 장에서 접기의 유일성이 하던 역할을 Scott 귀납이 맡는다. 이 이동이 있어야 PCF의 표시 의미론([34장](chapter-34/index.html))과 그 계산적 적절성 증명([35–36장](chapter-35/index.html))이 가능하다.

# 연습문제
%%%
tag := "ch32-s6"
number := false
%%%

*32.1.* 트리에 나타나는 변수 이름의 집합을 돌려주는 접기의 네 연산을 제시하라.

*32.2.* 보조정리 32.8을 써서, 모든 상태 $`\sigma`와 모든 $`e`에 대해 $`\llbracket e\rrbracket(\sigma)`가 예 32.2의 고정 상태 대수로의 $`e`의 접기와 같음을 증명하라. $`q\mapsto q(\sigma)`가 준동형임을 확인하라.

*32.3.* $`q=\operatorname{add}(q,q)`일 때 노드 수 세기 등식이 $`E\cup\{q\}`에서 해를 갖지 않음을 보여라.

*32.4 (동시 접기).* $`A,B`를 식 대수라 하자. 접기 한 번으로 원래의 두 접기를 모두 얻도록 $`A\times B` 위의 연산을 정의하라. 이를 유일성으로 증명하라. 곱의 덧셈이 둘째 좌표에서만 인수를 맞바꾸면 논증이 왜 실패하는지 설명하라.

*32.5.* $`F X=1+X`에 대해 $`(\mathbb N,[0,\mathsf{succ}])\to(A,[z,s])`의 준동형 사각형을 적고, 접기가 반복임을 보여라. 이어서 보조정리 32.13의 $`\mathrm{out}`을 명시적으로 계산하라.

*32.6.* 정수 리스트 위의 `foldr`를 $`F X=1+\mathbb Z\times X`에 대한 카타모피즘으로 나타내고, 리스트에 대한 융합 법칙(보조정리 32.8)을 진술하라.

::::proofExercise
(a) $`g,h:E\to A`가 같은 네 생성자 등식을 만족한다고 하자. 덧셈 노드 $`\operatorname{add}(e_1,e_2)`에서 두 귀납가정을 써서 $`g(\operatorname{add}(e_1,e_2))=h(\operatorname{add}(e_1,e_2))`임을 보여라(정리 32.4). (b) 보조정리 32.13의 3단계, 즉 $`\mathrm{in}\circ\mathrm{out}`이 $`F`-대수 준동형 $`(I,\mathrm{in})\to(I,\mathrm{in})`임을 증명하라.

:::disclosure
힌트

(a)에서는 $`g`의 덧셈 등식에서 시작해 $`P`의 두 인수가 무엇인지 확인하라. (b)에서는 두 사각형 $`\mathrm{out}\circ\mathrm{in}=F\,\mathrm{in}\circ F\,\mathrm{out}`과 $`\mathrm{in}\circ F\,\mathrm{in}=\mathrm{in}\circ F\,\mathrm{in}`을 합성하고, 함자 합성 법칙 $`F(\mathrm{in}\circ\mathrm{out})=F\,\mathrm{in}\circ F\,\mathrm{out}`을 쓰라.
:::

:::disclosure
증명 개요

(a): 등식을 이어 $`g(\operatorname{add}(e_1,e_2))=P(g e_1,g e_2)=P(h e_1,h e_2)=h(\operatorname{add}(e_1,e_2))`를 얻는다(정리 32.4의 4–6단계). (b): $`(\mathrm{in}\circ\mathrm{out})\circ\mathrm{in}=\mathrm{in}\circ(\mathrm{out}\circ\mathrm{in})=\mathrm{in}\circ(F\,\mathrm{in}\circ F\,\mathrm{out})=\mathrm{in}\circ F(\mathrm{in}\circ\mathrm{out})`이므로 $`\mathrm{in}\circ\mathrm{out}:(I,\mathrm{in})\to(I,\mathrm{in})`의 준동형 사각형이 성립한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch32-s7"
number := false
%%%

*정의 · 10분.* $`x+4`의 트리를 그린다. 세 대수 모두에 대해 표 32.1을 채우고, 한 행을 사상 하나 $`F_E A\to A`로 다시 쓴다(예 32.11).

*공동 증명 · 30분.* 칠판에서 정리 32.4를 증명한다(유일성의 덧셈 경우를 끝까지 증명하며, 뺄셈 경우는 똑같다). 이어서 초기성만으로 보조정리 32.13을 증명한다—이 장에서 유일하게 진짜 범주론적인 증명이다.

*증명 검토 · 20분.* $`\sigma(x)=3`일 때 $`x-4`에서 보조정리 32.8을 돌려 본다. 예 32.14, 특히 멱집합 논증을 토론하고, $`\mathrm{in}/\mathrm{out}`을 [21장](chapter-21/index.html)의 `fold`/`unfold`와 관련짓는다.

*진행자 힌트.* 유일성에서는 결과 집합을 임의로 두고, 귀납을 시작하기 전에 경쟁 함수를 고정한다. 경쟁 함수 자신의 등식을 먼저 적용하고, 그 뒤에 자식 귀납가정을 쓴다. Lambek 보조정리에서는 모든 사각형을 명시적으로 적게 한다. 사각형 하나를 건너뛰면 함자 법칙을 쓰는 유일한 자리가 가려진다.

# 해답과 더 읽을거리
%%%
tag := "ch32-s8"
number := false
%%%

*32.1.* $`V`의 부분집합을 바탕 집합으로 쓴다: $`L(n)=\varnothing`, $`V_A(x)=\{x\}`, $`P=M=\cup`.

*32.2.* $`\mathrm{ev}_\sigma(q)=q(\sigma)`는 상수 함수를 그 상수로, 조회 함수를 $`\sigma(x)`로, 점별 합을 값들의 합으로 보내므로 준동형이다. 보조정리 32.8에서 $`\mathrm{ev}_\sigma\circ\llbracket\cdot\rrbracket=h_\sigma`를 얻는다.

*32.3.* $`q`에서의 값 $`k`는 $`k=1+2k`를 만족해야 하는데, 그런 자연수는 없다. 정리 32.4는 유한 트리의 자식들이 엄격히 작은 높이를 갖는다는 사실에 기댔다.

*32.4.* $`L(n)=(L_A n,L_B n)`, $`V(x)=(V_A x,V_B x)`, $`P((a,b),(a',b'))=(P_A(a,a'),P_B(b,b'))`로 두고, $`M`도 같은 순서로 성분별로 정의한다. 두 사영이 모두 준동형이므로, 보조정리 32.8에 의해 곱으로의 접기의 각 사영은 해당 성분의 접기와 같다. 맞바꾸면 둘째 사영은 $`P_B(b',b)=P_B(b,b')`일 때만 준동형이다. $`B`를 이어 붙이기와 십진 리터럴을 갖춘 문자열로 잡으면, $`1+2`에서 참된 접기는 `"12"`를, 맞바꾼 성분은 `"21"`을 준다.

*32.5.* 사각형은 $`h(0)=z`와 $`h(k+1)=s(h(k))`를 뜻한다. 사상 $`\mathrm{out}`은 $`0\mapsto\mathrm{in}_1(\ast)`, $`k+1\mapsto\mathrm{in}_2(k)`이며, 영 검사가 딸린 앞수 함수이다.

*32.6.* $`\mathrm{foldr}\ z\ c=(\!|[z,c]|\!)`. 융합: $`\varphi(z)=z'`이고 $`\varphi(c(n,a))=c'(n,\varphi a)`이면 $`\varphi\circ\mathrm{foldr}\ z\ c=\mathrm{foldr}\ z'\ c'`이다.

*컴파일러 미리보기.* [기계 카드 B.6](machine-card/index.html#machine-b6)의 식 컴파일러는 스택 명령어 리스트로의 접기이다. 잎은 $`[\mathsf{load}(x)]`와 $`[\mathsf{push}(n)]`을 주고, 뿌리는 자식들의 코드를 이어 붙인 뒤 $`\mathsf{plus}`를 덧붙인다. [부록 A.1](appendix-a1/index.html#app-a1-s1)은 정리 32.4의 유일성으로 두 접기를 비교해 이 컴파일러가 정확함을 증명한다.

*더 읽을거리.* 주최자의 특별 강의 [S1 (초기 대수)](static/slides/s1/index.html#/15)는 범주론적 정식화를 슬라이드로 제시한다. 합성적 해석은 [Reynolds, §§1.1–1.2](https://www.cs.cmu.edu/~jcr/tpl-toc.html)를 보라. 무한 데이터와 순환 데이터를 다루는 이 장의 쌍대인 종대수는 선택적 확장이며 이 책의 뒷부분에서는 필요하지 않다.

# 출처와 형식화
%%%
tag := "ch32-notes"
number := false
%%%

유일성과 범주론 논증은 초기 대수에 대한 주최자의 특별 강의 S1을 따른다. 네 생성자 등식은 Leroy IMP의 문자열 이름과 식 트리에 대해 진술한다. [출처와 증명 참고문헌](imp-card/index.html#imp-sources)

* *정리 32.4 (접기의 존재와 유일성).* 이 책에서 정식화했다. Lean: [`PLBook.IMP.uniqueFold`](lean/Fold.html#uniqueFold) ([§32.3](chapter-32/index.html#ch32-s2); [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
* *따름정리 32.5 (표시는 접기이다; 합성성).* 이 책에서 정식화했다. 종이 증명만 ([§32.4](chapter-32/index.html#ch32-s3)).
* *따름정리 32.7 (트리 대수는 초기 대수이다).* 이 책에서 정식화했다. 종이 증명만 ([§32.4](chapter-32/index.html#ch32-s3)).
* *보조정리 32.8 (융합).* 이 책에서 정식화했다. Lean: [`PLBook.IMP.foldFusion`](lean/Fold.html#foldFusion) ([§32.4](chapter-32/index.html#ch32-s3)).
* *정리 32.12 (식 트리는 초기 $`F_E`-대수이다).* 이 책에서 정식화했다. 종이 증명만 ([§32.5](chapter-32/index.html#ch32-s4)).
* *보조정리 32.13 (Lambek).* 표준 범주론 보조정리(Lambek 1968). Lean: [`PLBook.Category.lambek`](lean/Algebra.html#lambek) ([§32.5](chapter-32/index.html#ch32-s4)).

Lean 모듈: [PLBook/IMP/Fold.lean](lean/Fold.html), [PLBook/Category/Algebra.lean](lean/Algebra.html).
