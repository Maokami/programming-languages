-- English SHA-256: 821f9d710ac475fed59cc365fdb8211f0da7ca03886cc9dacdd70d6c0af78301
-- Terminology SHA-256: c622b17ab66f9f0871e5e2e9d086fb77c7a0e923da0babe6cf8734c0aafe4d0a
import PLBook.Disclosure
import PLBook.IMP.Arithmetic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "산술식" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

:::chapterGuide
*이 장에서.* 1부 · 산술식. 운영적 의미론과 표시적 의미론을 축소판으로 함께 도입한다.

*선수 지식.* 프로그래밍 경험만 있으면 된다. 구조적 귀납법과 추론 규칙은 여기서 처음부터 도입한다.

:::

*Lean 4* · [Arithmetic.lean](lean/Arithmetic.html) (4개 정리)

:::keyTerms
*
  * 용어
  * 기호
  * 뜻
  * 처음 나오는 곳
*
  * [추상 구문](glossary/index.html#term-abstract-syntax)
  * —
  * 각 마디가 생성자로 이루어진 트리다.
  * [1장](chapter-01/index.html#ch01-s1)
*
  * [산술식](glossary/index.html#term-arithmetic-expression)
  * $`e`
  * 산술 평가에 넣는 구문이다.
  * [IMP 카드](imp-card/index.html#imp-a1)
*
  * [상태](glossary/index.html#term-imp-state)
  * $`\sigma`
  * 변수 이름마다 정수 값을 준다.
  * [1장](chapter-01/index.html#ch01-s1)
*
  * [평가 함수](glossary/index.html#term-evaluation-function)
  * $`\mathrm{eval}(e,\sigma)`
  * 식의 정수 값을 계산한다.
  * [1장](chapter-01/index.html#ch01-s2)
*
  * [평가 판단](glossary/index.html#term-evaluation-judgment)
  * $`\sigma\vdash e\Downarrow n`
  * 유한한 규칙 적용 트리로 증명하는 주장이다.
  * [1장](chapter-01/index.html#ch01-s4)
*
  * [구조적 귀납법](glossary/index.html#term-structural-induction)
  * $`P(e)`
  * 바로 아래 자식에서 성질을 가정하고 부모에서 증명한다.
  * [1장](chapter-01/index.html#ch01-s1)
:::

계산기에 쓸 작은 언어를 만들어 보자. 이 언어에서는 정수와 변수로 덧셈과 뺄셈을 할 수 있다. $`x+4`라는 식을 쓰고, 그 식을 통째로 넣어 $`(x+4)-(y+1)`이라는 새 식을 쓸 수도 있다. 이런 식으로 얼마든지 긴 식을 만들 수 있다. 계산기는 이렇게 만든 식을 어떻게 빠짐없이 처리할 수 있을까?

두 번째 식에 $`x=3`, $`y=1`을 넣어 보자. 왼쪽 괄호 안의 합은 $`7`이고 오른쪽 괄호 안의 합은 $`2`이므로, 둘의 차는 $`5`다. 이제 왼쪽의 $`x+4`를 더 긴 식으로 바꿔 보자. 왼쪽 값을 구하는 데는 손이 더 갈 수 있지만 마지막에 할 일은 같다. 양쪽 값을 구한 다음 왼쪽 값에서 오른쪽 값을 빼면 된다.

# 추상 구문과 상태
%%%
tag := "ch01-s1"
%%%

*기호 읽기 안내.* 본문에 들어가기 앞서, 이 장에서 자주 쓰는 표준 수학 기호의 읽는 법을 아래 표에 정리했다. 전체 문법과 규칙 요약은 [IMP 언어 카드](imp-card/index.html#imp-a1)에서 확인할 수 있다.

:::table +header
*
  * 기호
  * 읽는 법
  * 이 장의 첫 예시
*
  * $`\forall`, $`\in`
  * “모든 …에 대해”, “…에 속한다” (집합 소속)
  * $`\forall e\in E,\ P(e)`: 집합 $`E`에 속하는 모든 식 $`e`에 대해 $`P(e)`가 성립한다
*
  * $`\land`, $`\Rightarrow`(또는 $`\Longrightarrow`)
  * “그리고”, “~이면”
  * $`P(e_1)\land P(e_2)\Rightarrow P(e_1+e_2)`: $`P(e_1)`과 $`P(e_2)`가 성립하면 $`P(e_1+e_2)`가 성립한다
*
  * $`\to`, $`\times`
  * 함수 화살표, 입력의 순서쌍
  * $`\mathrm{eval}:E\times\Sigma\to\mathbb Z`: 식 하나와 상태 하나를 받아 정수를 돌려준다
*
  * $`\mapsto`
  * “…으로 대응한다” (함수 값 또는 상태 갱신)
  * $`\sigma[x\mapsto n]`: $`x`에서만 값이 $`n`이고 나머지 이름에서는 $`\sigma`와 같은 상태
*
  * $`\vdash`, $`\Downarrow`
  * “상태 … 아래에서”, “…으로 평가된다”
  * $`\sigma\vdash e\Downarrow n`: 상태 $`\sigma`에서 식 $`e`는 정수 $`n`으로 평가된다
:::

*정의 1.1 (산술식).* $`x`는 변수 이름(문자열)을, $`n`은 수학적 정수를 나타낸다. 산술식은 유한한 트리다. 이 장에서 다루는 식은 모두 산술식이므로, 이제부터는 줄여서 ‘식’이라고 부른다. 정수나 변수 이름은 그 자체로 식이다. 트리에서 이들은 자식이 없는 노드이며, 이런 노드를 *잎*(leaf)이라고 한다. 두 식의 트리를 덧셈이나 뺄셈 기호 아래에 붙이면 더 큰 식이 된다.

$$`e ::= n \mid x \mid (e_1+e_2) \mid (e_1-e_2).`

위 한 줄은 이 계산기에 어떤 식을 쓸 수 있는지 알려 준다. $`4`도 식이고 $`x`도 식이다. 두 식을 더하거나 빼면 그 결과로 쓴 것 역시 하나의 식이다. 그래서 $`x+4`를 통째로 다른 식에 넣어 $`(x+4)-1`이라고 쓸 수 있다. 문법식의 $`e_1`과 $`e_2`는 이렇게 이미 만든 식이 들어갈 자리다.

$`::=`는 “다음 중 한 가지 모양이다”라고 읽고, 세로줄은 각 경우를 나눈다. 이처럼 가능한 형태를 나열하는 표기를 *BNF식 표기*(Backus–Naur Form)라고 한다. 문법에서 어떤 대상을 대신하는 글자를 *메타변수*(metavariable)라고 한다. 여기서 $`e`는 식을, $`n`은 정수를, $`x`는 변수 이름을 대신한다. 예제 $`x+4`에서 글자 x는 특정한 변수 하나의 이름이다. 식에 직접 적은 정수를 *리터럴*(literal)이라고 한다. 음의 정수도 잎 하나이고, 뺄셈은 두 트리를 연결한다.

네 경우에는 각각 식을 만드는 방법이 하나씩 있다. 이처럼 재료를 받아 특정한 모양의 식을 만드는 연산을 *생성자*(constructor)라고 한다. 정수 하나로 잎 $`\operatorname{lit}(n)`을 만들고, 이름 하나로 잎 $`\operatorname{var}(x)`를 만든다. 두 식의 트리가 있으면 $`\operatorname{add}(e_1,e_2)`나 $`\operatorname{sub}(e_1,e_2)`를 만들 수 있다. 예컨대 $`x + 4`라고 쓰면 다음 트리 $`\operatorname{add}\left( {\operatorname{var}(x),\operatorname{lit}(4)} \right)`가 된다. 변수의 값을 몰라도 이 트리를 그릴 수 있다.

$$`\begin{matrix} & \operatorname{add} & \\ \swarrow & & \searrow \\ \operatorname{var}(x) & & \operatorname{lit}(4) \end{matrix}`

괄호를 포함해 우리가 적는 문자들이 *구체 구문*(concrete syntax)이고, 이 문자들이 지정하는 트리가 *추상 구문*(abstract syntax)이다. `x+4`, `x + 4`, `(x+4)`는 공백이나 괄호가 다른 세 가지 구체 표기이며, 모두 위에 그린 트리를 가리킨다.

:::ch01SyntaxFigure
*그림 1.1 (구체 구문과 추상 구문 트리).* 위: `x+4`, `x + 4`, `(x+4)`는 공백과 바깥 괄호가 달라도 모두 같은 트리 $`\operatorname{add}(\operatorname{var}(x),\operatorname{lit}(4))`로 파싱된다. 아래: `(x - 4) + 1`과 `x - (4 + 1)`의 묶음 괄호는 트리의 계층 구조(뿌리가 $`\operatorname{add}`인가 $`\operatorname{sub}`인가)를 정한 뒤, 트리가 만들어지면 노드로는 남지 않는다.
:::

모든 식에서는 가장 바깥쪽 생성자가 하나로 정해진다. 이것은 트리의 뿌리를 만드는 생성자다. 곧 그 트리를 만들 때 마지막에 적용하는 생성자다. $`(x+4)-1`에서는 $`\operatorname{sub}`가 가장 바깥쪽 생성자다. 잎을 만드는 생성자가 아니다. 잎 하나뿐인 식 $`4`에서는 그 잎이 곧 뿌리다. 그래서 가장 바깥쪽 생성자는 $`\operatorname{lit}`이다. 이항 노드의 두 자식과 그 순서도 유일하다. 따라서 뿌리의 형태에 따라 정의하거나 증명할 때 각 식은 정확히 한 경우에 속한다. 문자열의 집합을 $`V=\mathrm{Name}`, 정수의 집합을 $`\mathbb Z`, 식 트리의 집합을 $`E`로 쓴다.

식의 집합이 어떻게 늘어나는지 보자. 먼저 $`x`와 $`4` 같은 잎은 그 자체로 식이다. 이 둘을 덧셈으로 이으면 새 식 $`x+4`가 생긴다. 이 식에서 $`1`을 빼면 또 다른 식 $`(x+4)-1`이 생긴다. 이처럼 처음에 어떤 식에서 출발하는지 정한다. 그리고 이미 만든 식으로 새 식을 만드는 방법을 정한다. 이 출발점과 만드는 규칙이 식의 집합을 정의한다.

이것은 *귀납적 정의*(inductive definition)다. 네 생성자를 유한 번 적용해 얻는 트리들이 정확히 모든 식을 이룬다. 달리 말하면 식의 집합은 이 생성자들에 대해 닫혀 있는 가장 작은 트리 집합이다. 귀납 원리는 이 구성 방식을 따른다.

두 표현을 풀어 쓰면 뜻이 분명해진다. 어떤 트리 집합이 네 생성자에 대해 _닫혀 있다_는 것은, 모든 잎 $`\operatorname{lit}(n)`과 $`\operatorname{var}(x)`를 포함하고, 집합 안의 두 트리를 $`\operatorname{add}`나 $`\operatorname{sub}`로 이어도 그 결과가 여전히 집합 안에 남는다는 뜻이다. 그렇다면 왜 _가장 작은_ 집합일까? 잎에 닿지 않는 무한 사슬 $`\operatorname{add}(\operatorname{lit}(1),\operatorname{add}(\operatorname{lit}(1),\ldots))` 같은 무한 트리까지 _모두_ 포함한 유한·무한 트리 전체의 집합 $`T`도 모든 생성자에 대해 여전히 닫혀 있지만 가장 작은 집합은 아니다. 가장 작은 닫힌 집합을 택해야 무한 트리를 걸러 내고, 잎에서 유한 번 만에 조립한 유한 트리만 정확히 남는다.

우리가 만들 수 있는 모든 식에서 어떤 성질이 성립한다는 것을 어떻게 보일 수 있을까? $`x+4`의 트리에는 잎이 $`x`와 $`4` 두 개이고, 덧셈은 한 번 나온다. $`(x+4)-1`에서는 잎이 세 개이고 연산은 두 번 나온다. 어떤 식을 만들더라도 잎의 수가 연산의 수보다 하나 더 많을까?

정수나 변수 하나로 된 식에는 잎이 하나이고 연산은 없다. 이제 잎이 연산보다 하나씩 더 많은 두 식을 골라 보자. 두 식을 이어도 잎은 모두 그대로 남는다. 두 트리를 통틀어 잎이 연산보다 두 개 더 많았는데, 뿌리에 연산이 하나 생겼으므로 이제는 잎이 꼭 하나 더 많다. 두 식을 덧셈으로 잇든 뺄셈으로 잇든 마찬가지다. 이로써 식을 만드는 모든 경우를 확인했다.

방금 잎과 연산을 센 방법은 일반적인 증명법의 한 예다. 먼저 잎에서 성질을 확인했다. 그다음 이 성질을 이미 가진 두 식을 골랐다. 그리고 둘을 새 뿌리 아래에 이은 트리에서도 성질이 성립함을 확인했다. 여기서 식을 만드는 순서란 잎에서 뿌리 쪽으로 트리를 쌓아 올리는 순서다. 두 부분 트리 가운데 어느 쪽을 먼저 만드는지는 상관없다. 이처럼 식을 만드는 순서를 따라 성질을 증명하는 방법이 *구조적 귀납법*(structural induction)이다. 다른 성질도 같은 방법으로 증명할 수 있다. 식 $`e`에 대해 보이려는 명제를 $`P(e)`라고 쓰자. 방금 예에서 이 명제는 ‘$`e`의 잎의 수가 연산의 수보다 하나 더 많다’이다. 증명하려는 성질 $`P`를 *귀납 성질*(induction property)이라 한다. 두 식을 이을 때 각 부분에 대해 가정하는 명제 $`P(e_1)`과 $`P(e_2)`를 *귀납가정*(induction hypothesis)이라 한다. 모든 식에서 이 성질이 성립함을 보이려면, 즉 $`\forall e\in E,\ P(e)`를 증명하려면 다음 네 경우를 보이면 된다.

$$`\begin{aligned}
&P(n)\ \text{for every integer}\ n,\qquad P(x)\ \text{for every name}\ x,\\
&P(e_1)\land P(e_2)\Rightarrow P(e_1+e_2)\ \text{ and }\ P(e_1)\land P(e_2)\Rightarrow P(e_1-e_2)\ \text{ for all}\ e_1,e_2.
\end{aligned}`

네 경우는 네 생성자에 하나씩 대응한다. 성질이 네 개라는 뜻은 아니다. 귀납 성질은 $`P` 하나이고, 이를 식의 모양마다 증명한다. 두 잎 경우에는 $`P(n)`과 $`P(x)`를 증명한다. 각 이항 경우에는 ‘~이면’으로 이은 명제 전체를 증명한다. $`P(e_1)`과 $`P(e_2)`를 가정한 다음 $`P(e_1+e_2)`나 $`P(e_1-e_2)`를 증명한다. 이 두 명제를 가정해도 되는 까닭은 무엇일까? $`x+4`를 보자. 잎의 경우에서 $`P(\operatorname{var}(x))`와 $`P(\operatorname{lit}(4))`를 얻고, 덧셈의 경우에서 이 둘을 이용해 $`P(x+4)`를 얻는다. 모든 식을 잎에서 시작해 유한 번 만에 만들 수 있으므로 네 경우를 적용하면 모든 노드에 도달한다. 귀납가정은 자식에 대해 이미 얻은 명제다.

*정의 1.2 (상태).* IMP 프로그램은 초기 상태를 입력으로 받아 실행된다. 이 책에서는 초기 상태가 모든 변수 이름에 정수를 하나씩 대응시킨다고 가정한다. 프로그램이 어떤 변수에 처음 대입하기 전에 그 변수를 읽으면 초기 상태에서 주어진 값을 얻는다. 각 상태는 모든 이름에서 값이 정해진 함수, 곧 *전체 함수*(total function) $`\sigma:\mathrm{Name}\to\mathbb Z`다. 상태들의 집합을 $`\Sigma`로 쓴다. 상태 갱신 $`\sigma[x\mapsto n]`은 이름 $`x`에서 값이 $`n`이고, 그 밖의 모든 이름 $`y`에서는 값이 $`\sigma(y)`인 함수다. 두 상태가 같다는 것은 모든 이름에서 값이 같다는 뜻이다.

예를 들어 상태 $`\sigma`가 이름 $`x`에서 $`3`을, 다른 모든 이름에서 $`0`을 돌려준다고 하자. 여기에는 $`x+4`에 나타나지 않는 $`y` 같은 이름도 포함된다. 다른 이름들에 0을 준 것은 이 예에서 고른 초기 상태의 특징이다. 다른 초기 상태에서는 이 이름들에 다른 정수를 줄 수 있다. 기호 $`x`는 $`V`의 원소이고, 트리 $`\operatorname{var}(x)`는 $`E`의 원소이며, 값 $`\sigma(x) = 3`은 $`\mathbb{Z}`의 원소다. 이 중 선택한 상태에 따라 달라지는 것은 마지막 값뿐이다.

갱신은 새 상태를 만들고 기존 상태 $`\sigma`는 그대로 둔다. $`\sigma[x\mapsto 8]`은 이름 $`x`에서 $`8`이고, 나머지 모든 이름 $`y`에서는 $`\sigma(y)`이다. 한편 $`\sigma(x)`는 여전히 $`3`이다.

# 평가
%%%
tag := "ch01-s2"
%%%

*정의 1.3 (평가).* 평가 함수 $`\mathrm{eval}`은 식과 상태를 받아 정수를 돌려준다. 이 함수는 아래 네 등식으로 정의한다. 각 등식은 생성자 하나에 대응한다. 정수 리터럴의 값은 그 리터럴이 나타내는 정수이고, 변수의 값은 상태에서 그 이름에 대응하는 정수다. 덧셈식과 뺄셈식에서는 같은 상태에서 양쪽 식의 값을 각각 구한다. 덧셈식이면 두 값을 더하고, 뺄셈식이면 왼쪽 값에서 오른쪽 값을 뺀다. 이 등식들은 정의 1.1의 산술식, 곧 이 책의 IMP에서 쓰는 식에 대한 것이다. 다른 언어는 식의 모양과 값이 다를 수 있으므로 그에 맞는 등식을 따로 정해야 한다. 생성자마다 등식을 하나씩 주는 방법은 다른 언어에도 널리 쓴다.

$$`\begin{aligned}
\mathrm{eval}(n,\sigma)&=n\\
\mathrm{eval}(x,\sigma)&=\sigma(x)\\
\mathrm{eval}(e_1+e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)\\
\mathrm{eval}(e_1-e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma).
\end{aligned}`

여기서 $`\mathrm{eval}:E\times\Sigma\to\mathbb Z`이다. 첫 번째 인자는 연구 대상인 언어, 곧 *대상 언어*(object language)의 구체 구문으로 쓴 트리다. 등식 자체는 *메타언어*(metalanguage), 곧 그 언어를 설명하는 데 쓰는 수학으로 쓴 것이다. 왼쪽 첫 번째 인자의 $`n`, $`x`, $`e_1+e_2`는 §1.1의 트리 $`\operatorname{lit}(n)`, $`\operatorname{var}(x)`, $`\operatorname{add}(e_1,e_2)`이며, Lean 형식화에서도 같은 생성자를 쓴다. 오른쪽에서 $`n`은 정수이고, $`\sigma(x)`의 $`x`는 이름이며, $`+`는 두 정수를 더한다.

앞 절에서는 어떤 식을 만들 수 있는지 정의했다. 이제 평가로 각 식의 의미를 정의한다. $`x+4`를 보자. $`\sigma(x)=3`인 상태에서 값은 $`7`이고, $`\sigma(x)=8`인 상태에서는 $`12`다. $`x+4`의 의미는 이 두 숫자 가운데 어느 것도 아니다. 상태를 받아 그 상태에서의 값을 돌려주는 함수 $`\sigma\mapsto\sigma(x)+4` 전체가 의미다. 일반적으로는 식 $`e`를 하나 고정하고 함수 $`\sigma\mapsto\mathrm{eval}(e,\sigma)`를 $`e`의 의미라고 부른다. 이 함수를 $`\llbracket e\rrbracket`로 쓴다. 따라서 $`\mathrm{eval}`과 식의 의미는 같은 것이 아니다. 함수 $`\mathrm{eval}`은 식과 상태를 모두 받는다. 의미 $`\llbracket e\rrbracket`는 식 $`e` 하나에 딸린 것이며 상태만 받는다.

덧셈식의 의미는 두 부분식의 의미로부터 계산할 수 있다. $`x+4`라면 상태 $`\sigma`에서 $`x`의 값과 $`4`의 값을 각각 구해 더한다. 곧 $`\llbracket x+4\rrbracket(\sigma)=\llbracket x\rrbracket(\sigma)+\llbracket 4\rrbracket(\sigma)`다. $`\sigma(x)=3`이면 $`3+4=7`이다. 이때는 각 부분이 무엇을 뜻하는지만 알면 되고, 어떻게 썼는지는 알 필요가 없다. 예를 들어 $`x`와 $`x+0`은 다르게 쓴 식이지만 의미가 같다. 그래서 $`x+4`의 $`x`를 $`x+0`으로 바꿔도 전체 덧셈식의 의미는 그대로다. 뺄셈식도 마찬가지다. 이 성질을 *합성성*(compositionality)이라고 한다. 곧 뿌리의 생성자와 직접 부분식들의 의미가 전체 식의 의미를 정한다.

$`x+4`에는 상태에서 정수로 가는 함수를 대응시킨다. 이 함수는 $`x`의 값을 찾아 $`4`를 더한다. 일반적으로 각 식에 수학적 대상을 하나 대응시켜 그 식의 의미로 삼고, 그 대상을 부분식들의 의미로부터 만든다. 이렇게 구문에 의미를 주는 방법을 *표시적 의미론*(denotational semantics)이라고 한다. 평가 함수 $`\mathrm{eval}`은 이 방법의 한 예다. §1.3의 표 1.1에서 이 함수를 평가 규칙과 직접 대조하고, 더 읽을거리 「구문과 의미」에서 표기 $`\llbracket e\rrbracket`를 자세히 다룬다.

각 등식은 식이 만들어진 방식을 따른다. 덧셈식과 뺄셈식에서 $`\mathrm{eval}`은 뿌리 바로 아래에 있는 두 부분 트리, 곧 *직접 자식*에 대해 자기 자신을 호출한다. 잎에서는 재귀 호출 없이 값을 돌려준다. 이렇게 함수를 정의하는 방법을 *구조적 재귀*(structural recursion)라고 한다. 호출할 때마다 트리가 작아지므로 유한한 식을 계산하다 보면 결국 값이 정해진 잎에 이른다. 따라서 네 등식은 유일한 전체 함수를 정한다.

예를 들어 $`\sigma(x)=3`이라 하자. 등식에 따라 $`x`의 값은 $`3`이고 $`4`의 값은 $`4`이므로, $`x+4`의 값은 $`7`일 수밖에 없다. 상태 $`\sigma`도 전체 함수지만, 네 등식이 정한다고 한 전체 함수는 $`\mathrm{eval}`이다. 여기서 *전체*는 $`\mathrm{eval}`이 모든 식과 상태에 값을 준다는 뜻이고, *유일*은 네 등식을 모두 만족하는 함수가 하나뿐이라는 뜻이다.

구조적 재귀는 자식의 값으로 부모의 값을 정의한다. 구조적 귀납법은 자식에 대한 귀납가정으로 부모의 성질을 증명한다. 둘 다 귀납적 정의에 쓰인 생성자를 따른다.

*예 1.4.* $`\sigma(x) = 3`이면 다음과 같다.

$$`\begin{aligned}
\mathrm{eval}(x+4,\sigma)
&=\mathrm{eval}(x,\sigma)+\mathrm{eval}(4,\sigma)&&\text{by the addition equation}\\
&=3+4=7&&\text{by the variable and literal equations.}
\end{aligned}`

$`\sigma[x\mapsto8]`에서는 $`x`에서 조회하는 값만 달라져 결과가 $`8+4=12`가 된다.

# 평가 판단
%%%
tag := "ch01-s4"
%%%

앞 절에서는 식과 상태를 받아 정수를 돌려주는 함수를 정의했다. 이번에는 다른 방법으로 식의 의미를 정의해 보자.

상태에서 $`x`의 값이 $`3`이라고 하자. $`x`의 값은 $`3`이다. 리터럴 $`4`의 값은 $`4`다. 두 값을 더하면 $`x+4`의 값은 $`7`이다. 이미 성립한 주장으로부터 어떤 결론을 얻을 수 있을까? 이를 정하는 규칙을 *추론 규칙*(inference rule)이라고 한다. 이러한 규칙들을 이용하면 평가 함수를 호출하지 않고도 어떤 식이 어떤 값으로 평가되는지를 정의할 수 있다. 어떤 주장은 다른 주장 없이 곧바로 얻을 수 있고, 어떤 주장은 앞서 얻은 주장들을 결합해 얻는다. 이번 절에서는 이 방법으로 식의 평가 관계를 정의한다. 앞 절의 평가 함수와 같은 결과를 주는지는 다음 절에서 증명한다. 식의 집합은 생성자를 유한 번 적용해 정의했고, 평가 관계는 추론 규칙을 유한 번 적용해 정의한다.

“상태 $`\sigma`에서 식 $`e`의 값은 $`n`이다”라는 주장을 *평가 판단*이라 하고 $`\sigma \vdash e \Downarrow n`으로 쓴다. *판단*(judgment)은 값을 찾아가는 과정이 아니라 주장 한 줄이므로, $`\sigma\vdash x+4\Downarrow7`과 $`\sigma\vdash x+4\Downarrow8`을 모두 적어 볼 수 있다. 반면 *추론 규칙*은 전제 판단들에서 결론 판단을 얻는 일반 법칙이고, 예 1.6 뒤에서 정의하는 *유도*(derivation)는 규칙 적용을 쌓아 한 판단을 증명한 트리 전체다. 아래 규칙은 이 가운데 어떤 판단에 증명이 있는지를 정한다.

추론 규칙은 가로선 위에 전제를, 아래에 결론을 적어 나타낸다. 모든 전제를 정당화하면 결론도 정당화된다. 전제가 없는 규칙을 *공리*(axiom)라고 한다. 평가에는 규칙 네 개를 쓴다. $`n`과 마찬가지로 $`n_1`과 $`n_2`도 정수를 나타낸다.

:::annotatedFormula
*평가 판단 읽기*

$$`\sigma\vdash e\Downarrow n`

* $`\sigma`는 변수 값을 준다. 덧셈의 두 자식은 같은 상태에서 값을 읽는다.
* $`e`는 구문이다. 예를 들어 $`x+4`는 덧셈 트리다.
* $`n`은 결과로 제시한 수학적 정수다. $`\sigma(x)=3`이면 규칙으로 결과 $`7`을 얻는다.
:::

*정의 1.5 (평가 판단).* $`\sigma\vdash e\Downarrow n`이 성립한다는 것은 전제가 없는 규칙에서 출발해 아래 규칙들을 유한 번 적용하여 이 판단을 얻을 수 있다는 뜻이다. 여기서 $`\sigma`는 변수 값을 담은 상태, $`e`는 평가할 식, $`n`은 그 결과로 제시한 정수다. 곧 *평가*(evaluation)는 식과 상태에 결과 정수를 대응시키는 계산이나 관계 전체(정의 1.3의 함수 $`\mathrm{eval}` 또는 이 절의 평가 관계)를 가리키고, *평가 판단*은 특정 세쌍 $`(\sigma,e,n)`이 그 관계에 속한다고 단언하는 형식적 문장이다. 예를 들어 $`\sigma(x)=3`이면 아래 규칙들로 $`\sigma\vdash x+4\Downarrow 7`을 얻으며, 이는 $`\mathrm{eval}(x+4,\sigma)=7`과 같은 결과를 나타낸다.

$$`\frac{}{\sigma\vdash n\Downarrow n}\qquad\frac{}{\sigma\vdash x\Downarrow\sigma(x)}`

$$`\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1+e_2\Downarrow n_1+n_2}
\qquad\frac{\sigma\vdash e_1\Downarrow n_1\quad \sigma\vdash e_2\Downarrow n_2}{\sigma\vdash e_1-e_2\Downarrow n_1-n_2}`

이 네 규칙을 리터럴 공리, 변수 공리, 덧셈 규칙, 뺄셈 규칙이라 부른다. 문법에서와 마찬가지로 규칙 속 글자는 메타변수다. 글자마다 특정 대상을 하나 정해 그 글자가 나타나는 모든 곳에 대입하면 규칙의 한 사례를 얻는다. 상태 $`\sigma`와 특정 이름 $`x`에 변수 공리를 적용한 사례가 $`\sigma\vdash x\Downarrow \sigma(x)`, 즉 $`\sigma\vdash x\Downarrow3`이다.

*예 1.6.* $`\sigma(x) = 3`라고 하자. 세 단계로 $`\sigma\vdash x+4\Downarrow7`을 정당화한다.

1. 변수 공리에서 $`\sigma \vdash x \Downarrow 3`을 얻는다.
2. $`n:=4`를 택한 리터럴 공리에서 $`\sigma \vdash 4 \Downarrow 4`를 얻는다.
3. 덧셈 규칙에 $`e_1:=x`, $`e_2:=4`, $`n_1:=3`, $`n_2:=4`를 대입하면 이 두 판단이 전제가 된다. 결론은 $`\sigma\vdash x+4\Downarrow 3+4`, 곧 $`\sigma\vdash x+4\Downarrow7`이다.

각 규칙의 전제를 정당화한 판단들 아래에 그 규칙의 결론을 적으면 트리가 된다. 정수 $`7`은 뿌리에서 합 $`n_1+n_2`으로 처음 나타난다.

$$`\dfrac{\dfrac{\vphantom{\sigma}}{\sigma \vdash x \Downarrow 3}\qquad\dfrac{\vphantom{\sigma}}{\sigma \vdash 4 \Downarrow 4}}{\sigma \vdash x+4 \Downarrow 7}`

*운영적 의미론*(operational semantics)은 실행이 어떻게 진행되는지를 기술한다. 여기서는 네 추론 규칙으로 평가 관계를 정의한다. 전제를 가로선 위에 적으므로 이 트리는 아래에서 위로 자란다. 가로선 위에 아무것도 없는 맨 위의 공리 결론들($`\sigma\vdash x\Downarrow 3`과 $`\sigma\vdash 4\Downarrow 4`)이 잎이고, 맨 아래에 놓인 최종 목표 결론($`\sigma\vdash x+4\Downarrow 7`)이 트리의 *뿌리 판단*(root judgment)이다. 각 판단은 $`x+4`의 뿌리 판단처럼 식 전체의 최종 결과를 한 번에 나타내므로 이 형식을 *큰걸음 운영적 의미론*(big-step operational semantics)이라고 한다. 운영적 의미론과 표시적 의미론은 모두 함수나 관계를 쓸 수 있으며, 더 읽을거리 「구문과 의미」에서 이를 예시한다.

$`8`도 정당화할 수 있을까? 트리를 만드는 과정을 거꾸로 읽어 보자. 이런 방식으로 만들어진 어떤 트리의 결론이 $`\sigma\vdash x+4\Downarrow n`라고 하자.

1. 공리의 결론은 잎에 관한 판단이고 뺄셈 규칙의 결론은 뺄셈에 관한 판단이다. 그러므로 뿌리에는 덧셈 규칙이 있다. 어떤 정수 $`n_1,n_2`에 대해 그 전제는 $`\sigma\vdash x\Downarrow n_1`과 $`\sigma\vdash 4\Downarrow n_2`이고, $`n=n_1+n_2`이다.
2. 변수에 관한 판단을 결론으로 삼는 것은 변수 공리뿐이며 그 결과는 $`\sigma(x)`이다. 따라서 $`n_1=3`이다.
3. 리터럴 $`4`에 관한 판단을 결론으로 삼는 것은 리터럴 공리뿐이다. 따라서 $`n_2=4`이다.
4. 그러므로 $`n=7`이다. $`\sigma\vdash x+4\Downarrow 8`을 결론으로 갖는 이런 트리는 없다.

트리를 만들고 거꾸로 읽는 두 활동에는 각각 이름이 있다. *유도*는 규칙 적용으로 이루어진 유한 트리다. 뿌리는 증명한 판단이고, 자식들은 각 전제 판단의 유도다. 예 1.6의 트리가 유도의 한 예다. $`D`가 판단 $`J`를 뿌리로 하는 유도라면 $`D:J`라고 쓰고 $`D`가 $`J`를 유도한다고 읽는다. 유도의 *마지막 규칙*은 뿌리에 적용한 규칙이다. *역전*은 유도의 마지막 규칙으로 가능한 것과 그 결론이 강제하는 전제 및 등식을 복원하는 추론이다. 1–4단계에서 거꾸로 읽은 것이 역전이다.

이제부터 정리 1.7에서처럼 $`\sigma\vdash e\Downarrow n`라고 단언하면 해당 판단의 유도가 존재한다는 뜻이다. ‘판단 $`\sigma\vdash x+4\Downarrow8`’라는 표현은 주장 자체의 이름일 뿐이다.

각 생성자는 정확히 한 규칙의 결론에 나타난다. 따라서 $`x+4`의 뿌리에서 보았듯이 판단 속의 가장 바깥쪽 생성자가 그 판단을 유도하는 마지막 규칙을 정한다.

:::disclosure
왜 가장 작은 닫힌 집합을 택하는가?

판단 $`\sigma\vdash e\Downarrow n`을 세쌍 $`(\sigma,e,n)\in\Sigma\times E\times\mathbb Z`와 동일시하자. 어떤 규칙의 전제가 모두 집합에 속할 때마다 그 결론도 집합에 속하면, 이 집합은 *규칙에 대해 닫혀 있다*고 한다. 모든 세쌍의 집합은 닫혀 있지만 여기에는 $`\sigma \vdash 4 \Downarrow 9`까지 들어 있다. 하지만 역전을 적용하면 이 판단에는 유도가 없음을 알 수 있다. 마지막 규칙이 될 수 있는 것은 리터럴 공리뿐인데, 이 공리가 주는 값은 $`4`다.

유도가 있는 세쌍들은 규칙들에 대해 닫혀 있다. 전제를 유도하는 트리 아래에 규칙을 놓으면 결론의 유도가 되기 때문이다. 또한 모든 닫힌 부분집합은 이 세쌍들을 포함한다. 유도의 잎에서는 각 공리의 결론이 그 집합에 들어가고, 아래로 내려갈 때마다 다음 결론이 들어가 뿌리까지 이른다. 따라서 이 세쌍들이 가장 작은 닫힌 부분집합을 이룬다.
:::

이처럼 평가는 *귀납적으로 정의된 관계*(inductively defined relation)다. 이 관계에 속하는 판단은 정확히 이 규칙들로 유도할 수 있는 판단들이다. §1.2와 §1.3은 이제 같은 산술식에 서로 독립적인 두 의미론, 곧 합성적 함수와 귀납적 큰걸음 관계를 부여했다. §1.4에서 둘의 일치를 증명하기 전에 표 1.1로 둘을 나란히 비교하자.

*표 1.1 (표시적 평가 함수 대 큰걸음 운영적 규칙).*

:::table +header
*
  * 관점
  * 표시적: $`\mathrm{eval}(e,\sigma)` (§1.2)
  * 운영적 큰걸음: $`\sigma\vdash e\Downarrow n` (§1.3)
*
  * 대상의 종류
  * 함수 $`E\times\Sigma\to\mathbb Z`
  * 귀납적으로 정의된 관계 $`\subseteq\Sigma\times E\times\mathbb Z`
*
  * 정의 방식
  * 구조적 재귀: 생성자마다 등식 하나 (정의 1.3)
  * 추론 규칙: 생성자마다 규칙 하나 (정의 1.5)
*
  * 의미를 세우는 방식
  * 직접 자식의 의미로부터 합성적으로 계산 ($`\llbracket e_1+e_2\rrbracket(\sigma)=\llbracket e_1\rrbracket(\sigma)+\llbracket e_2\rrbracket(\sigma)`)
  * 전제 유도들로 만든 유한 유도 트리
*
  * 존재성과 유일성
  * 자동: 구조적 재귀가 유일한 전체 함수를 정함
  * 규칙으로부터 증명해야 함 (정리 1.7, 따름정리 1.8)
*
  * 주된 증명 도구
  * $`e`에 대한 구조적 귀납법
  * 역전과 유도에 대한 귀납법
*
  * $`\sigma(x)=3`에서 $`x+4` 비교
  * 두 자식의 값을 덧셈 등식에 넣어 $`7`을 계산한다.
  * 두 자식의 판단을 전제로 $`\sigma\vdash x+4\Downarrow7`을 유도한다.
:::

식과 상태를 하나씩 고정하면, 이 규칙들로 언제나 결과를 하나는 유도할 수 있을까? 서로 다른 두 결과를 유도할 수도 있을까?

# 대응과 결정성
%%%
tag := "ch01-s5"
%%%

지금까지 $`x+4`에 대해 두 가지를 보았다. 규칙으로 계산기와 같은 답 $`7`을 얻을 수 있었고, 다른 답을 얻을 수는 없었다. 변수 공리(규칙 $`\frac{}{\sigma\vdash x\Downarrow\sigma(x)}`)를 빠뜨렸다고 생각해 보자. $`\sigma(x)=3`일 때 리터럴 공리로 $`\sigma\vdash 4\Downarrow 4`는 여전히 얻지만 덧셈 규칙의 왼쪽 전제 $`\sigma\vdash x\Downarrow 3`은 유도할 수 없다. 평가 함수는 여전히 $`x`의 값을 조회해 $`x+4`에 대해 $`7`을 돌려준다. 네 규칙을 모두 갖추었을 때는 어떤 식에서나 두 방식의 결과가 일치할까?

앞의 두 절에서는 같은 산술식에 대해 서로 독립적인 두 의미론을 정의했다. 다음 정리는 두 의미론이 모든 식과 상태에 같은 평가 결과를 준다는 것을 보인다.

*정리 1.7 (대응).* 모든 $`e \in E`, $`\sigma \in \Sigma`, $`n \in {\mathbb{Z}}`에 대해 다음이 성립한다.

$$`\sigma \vdash e \Downarrow n\quad\Longleftrightarrow\quad\operatorname{eval}\left( {e,\sigma} \right) = n.`

평가 함수를 기준으로 두 방향에 이름을 붙인다. *건전성*(soundness)은 규칙으로 정당화한 모든 결과가 계산 결과와 같다는 성질이고, *완전성*(completeness)은 계산한 모든 결과를 규칙으로 정당화할 수 있다는 성질이다. 두 방향에서 출발점이 다르다.

* *건전성 (왼쪽에서 오른쪽).* 유도 $`D:\sigma\vdash e\Downarrow n`이 _주어져 있다_. 이를 분해하면 마지막 규칙과 더 작은 트리인 각 전제의 유도가 손에 들어온다. 그래서 $`D`에 대한 귀납법을 쓴다.
* *완전성 (오른쪽에서 왼쪽).* 주어진 것은 _식_ $`e`뿐이고, 유도는 _만들어야_ 한다. 아직 분해할 유도는 없지만 $`e`는 분해할 수 있다. 가장 바깥쪽 생성자를 보면 어떤 규칙을 뿌리에 놓을지 알 수 있고, 자식을 보면 전제가 어느 식에 관한 것인지 알 수 있다. 그래서 $`e`에 대한 구조적 귀납법을 쓴다.

*유도에 대한 귀납법*은 유도 트리에 적용하는 구조적 귀납법이다. 직접 부분 트리는 마지막 규칙의 전제 유도들이다. $`\forall D,\ P(D)`를 증명하려면 $`D`가 공리 하나일 때 $`P(D)`를 보이고, $`D`가 $`D_1`과 $`D_2`에 덧셈 또는 뺄셈 규칙을 적용해 끝날 때 $`P(D_1)\land P(D_2)\Rightarrow P(D)`를 보인다. 이때 $`P(D_1)`과 $`P(D_2)`가 귀납가정이다.

자가 점검. $`(x+4)-1`에서 뺄셈 규칙이 요구하는 식 두 개는 무엇인가? 바로 아래 자식인 $`x+4`와 $`1`이다. $`x`는 덧셈의 자식이므로 덧셈 경우를 증명할 때 다룬다. 뿌리는 지금 증명할 목표다. 뿌리의 성질까지 가정하면 증명할 결론을 전제로 삼게 된다.

*증명 (유도에서 값으로).* 정의 1.5에 따라 $`\sigma\vdash e\Downarrow n`이면 유도 $`D:\sigma\vdash e\Downarrow n`이 있다. 따라서 모든 유도에 대해 다음 성질을 증명하면 된다. 여기서 $`\coloneqq`는 ‘다음과 같이 정의한다’로 읽고, $`\square`는 증명의 끝을 나타낸다. 유도 $`D:\sigma\vdash e\Downarrow n`의 결론에서 $`\sigma`, $`e`, $`n`을 읽어 $`D`에 관한 성질을 다음과 같이 정의한다.

$$`P(D)\coloneqq\mathrm{eval}(e,\sigma)=n.`

$`D`에 대한 귀납법으로 모든 $`D`에 대해 $`P(D)`를 보인다. 리터럴과 변수의 경우에는 결론이 정의 1.3의 해당 등식과 일치한다. 예컨대 변수 공리의 결론은 $`\sigma\vdash x\Downarrow\sigma(x)`이고 $`\mathrm{eval}(x,\sigma)=\sigma(x)`이다. 덧셈의 경우를 보자.

1. 먼저 전제로부터 $`e`와 $`n`을 표현한다. 마지막 규칙은 덧셈 규칙이고 전제 유도는 $`D_1:\sigma\vdash e_1\Downarrow n_1`과 $`D_2:\sigma\vdash e_2\Downarrow n_2`이다. 결론은 $`\sigma\vdash e_1+e_2\Downarrow n_1+n_2`이므로 $`e=e_1+e_2`이고 $`n=n_1+n_2`이다.
2. 다음으로 자식에 대한 사실을 구한다. 두 귀납가정이 각각 $`P(D_1):\mathrm{eval}(e_1,\sigma)=n_1`과 $`P(D_2):\mathrm{eval}(e_2,\sigma)=n_2`이다.
3. 목표는 $`\mathrm{eval}(e,\sigma)=n`이다. 정의 1.3의 덧셈 등식, 2단계, 1단계를 차례로 적용하면 $`\mathrm{eval}(e_1+e_2,\sigma)=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)=n_1+n_2=n`이다.

뺄셈의 경우 마지막 규칙이 $`n=n_1-n_2`를 정한다. 뺄셈 등식에 두 귀납가정을 적용하면 $`\mathrm{eval}(e_1-e_2,\sigma)=n_1-n_2=n`을 얻는다.

*증명 (값에서 유도로).* 상태 $`\sigma`를 고정한다. 모든 규칙의 전제에서 결론과 같은 상태를 쓰므로 증명 내내 $`\sigma`는 그대로다. $`e`에 대한 구조적 귀납법으로 다음을 보인다.

$$`Q(e)\coloneqq \sigma\vdash e\Downarrow\mathrm{eval}(e,\sigma).`

리터럴에는 리터럴 공리를 쓴다. 변수에는 변수 공리를 쓴다. 이 공리의 결과 $`\sigma(x)`는 $`\mathrm{eval}(x,\sigma)`이다. 덧셈의 경우를 보자.

1. 먼저 자식에 대한 유도가 필요하다. 귀납가정 $`Q(e_1):\sigma\vdash e_1\Downarrow\mathrm{eval}(e_1,\sigma)`와 $`Q(e_2):\sigma\vdash e_2\Downarrow\mathrm{eval}(e_2,\sigma)`가 바로 그 유도들을 준다.
2. 뿌리가 $`e_1+e_2`에 관한 판단인 유도를 만든다. 두 유도의 뿌리가 전제가 되도록 그 아래에 $`n_1:=\mathrm{eval}(e_1,\sigma)`, $`n_2:=\mathrm{eval}(e_2,\sigma)`를 택한 덧셈 규칙을 놓는다. 그 결과는 $`\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)`이다.
3. 이 결과가 $`Q(e_1+e_2)`에서 요구하는 값인지 확인한다. 정의 1.3에 따라 이 정수는 $`\mathrm{eval}(e_1+e_2,\sigma)`이다.

뺄셈의 경우 같은 두 자식 유도에 뺄셈 규칙을 적용한다. 결과는 $`\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma)=\mathrm{eval}(e_1-e_2,\sigma)`이다. 끝으로 $`\mathrm{eval}(e,\sigma)=n`이면 방금 만든 유도의 결과가 원하는 값 $`n`이다. $`\square`

:::disclosure
Lean 4 형식화 · correspondence

```signature
theorem PLBook.IMP.correspondence
    (s : PLBook.IMP.store) (e : PLBook.IMP.aexp) (n : Int) :
    PLBook.IMP.Evaluates s e n ↔ PLBook.IMP.aeval s e = n
```

정방향은 유도 `Evaluates s e n`에 대한 귀납법으로 진행하며 `aeval`의 정의로 정리한다. 역방향은 `n = aeval s e`를 대입한 뒤 `e`에 대한 구조적 귀납법으로 대응하는 `Evaluates` 트리를 구성한다. [Arithmetic.lean에서 전체 증명 보기](lean/Arithmetic.html#correspondence)

인자 순서에 유의하자. 본문은 식을 먼저 적어 $`\mathrm{eval}(e,\sigma)`로 쓰지만, Lean 코드의 `aeval s e`는 상태 `s`를 먼저, 식 `e`를 나중에 받는다.
:::

구문에 대한 귀납법이 만들어 주는 것은 계산한 정수에 대한 유도지만, 정리는 임의의 후보 정수 $`n`에 관한 명제다. 역방향 증명의 마지막 문장에서 가정 $`\mathrm{eval}(e,\sigma)=n`을 사용해 두 정수가 같음을 확인했다. $`x+4`에 이 구성을 적용하면 예 1.6의 트리가 다시 만들어진다.

*따름정리 1.8 (평가 결과의 존재성과 유일성).* 모든 $`e\in E`와 $`\sigma\in\Sigma`에 대해 $`\sigma\vdash e\Downarrow n`을 만족하는 정수 $`n`이 있고, $`\sigma\vdash e\Downarrow m`도 성립한다면 $`n=m`이다. 즉 평가 판단은 *전체성*(totality)과 *결정성*(determinacy)을 갖는다. 모든 상태에서 모든 식의 결과가 존재하고, 그 결과는 많아야 하나다. 두 성질은 서로 다르다. 이후 명령의 의미론에서는 결정성은 성립해도 전체성은 성립하지 않을 수 있다.

*증명.* $`n=\mathrm{eval}(e,\sigma)`으로 놓는다. 정리 1.7의 역방향에서 $`\sigma\vdash e\Downarrow n`을 얻는다. $`\sigma\vdash e\Downarrow m`이면 정방향에서 $`\mathrm{eval}(e,\sigma)=m`을 얻으므로 $`n=m`이다. $`\square`

:::disclosure
Lean 4 형식화 · uniqueValue

```signature
theorem PLBook.IMP.uniqueValue
    (s : PLBook.IMP.store) (e : PLBook.IMP.aexp) :
    ∃ n, PLBook.IMP.Evaluates s e n ∧ ∀ m, PLBook.IMP.Evaluates s e m → n = m
```

`aeval s e`를 증인으로 제시하고, `correspondence`의 역방향으로 존재성을, 정방향으로 유일성을 얻는다. [Arithmetic.lean에서 전체 증명 보기](lean/Arithmetic.html#uniqueValue)
:::

# 자유 변수와 일치 보조정리
%%%
tag := "ch01-s3"
%%%

식의 값을 구할 때 상태에 기록된 값이 모두 필요할까? $`x+4`를 계산할 때는 상태에서 $`x`의 값을 찾았다. $`x+(y-x)`를 계산할 때는 어떤 이름을 찾아야 할까? $`x`는 두 번, $`y`는 한 번 찾는다. 두 식 모두 식 안에서 이 이름들에 따로 값을 정해 주는 곳이 없다. 변수가 나올 때마다 식 바깥에서 주어진 상태를 보고 값을 찾는다. 이때 변수의 각 출현은 *자유롭다*고 하고, 그런 자리에 나타난 이름을 이 식의 *자유 변수*(free variable)라고 한다. 두 번째 식의 자유 변수 집합은 $`\{x,y\}`다.

*정의 1.9 (자유 변수).* 함수 $`\operatorname{FV}:E\rightarrow\mathcal{P}(V)`는 각 식에 변수 이름의 집합을 대응시킨다. 여기서 $`\mathcal{P}(V)`는 $`V`의 모든 부분집합의 집합이고, $`\varnothing`는 공집합이며, $`\cup`는 합집합이다. 다음과 같이 정의한다.

$$`\begin{aligned}
\mathrm{FV}(n)&=\varnothing & \mathrm{FV}(x)&=\{x\}\\
\mathrm{FV}(e_1+e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2)\\
\mathrm{FV}(e_1-e_2)&=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2).
\end{aligned}`

변수 이름이 붙은 잎 하나가 그 이름의 한 출현이다. *바인더*(binder)는 항의 특정 부분, 곧 자신의 유효 범위에 지역 이름을 도입한다. 변수의 한 출현이 자신을 둘러싼 어떤 바인더에도 묶이지 않으면 *자유롭다*. 함수의 매개변수가 한 예다. 매개변수가 $`x`이고 본문이 $`x+y`인 함수에서 $`y`의 출현은 자유롭고 $`x`의 출현은 매개변수에 묶인다. 우리 언어의 네 생성자는 바인더를 도입하지 않으므로 변수의 모든 출현이 자유롭다. 같은 이름이 두 번 나타나도 집합에는 원소 하나만 들어간다. 우리 예에서는 $`\mathrm{FV}(x+4)=\{x\}\cup\varnothing=\{x\}`이다.

$`S \subseteq V`에 대해 $`\sigma`를 $`S`에 제한한 함수를 $`\sigma \rvert_{S}:S\rightarrow{\mathbb{Z}}`로 쓴다. 따라서 $`\sigma \rvert_{S} = \sigma'\rvert_{S}`, 즉 ‘$`\sigma`와 $`\sigma'`이 $`S` 위에서 일치한다’는 것은 모든 $`x \in S`에 대해 $`\sigma(x) = \sigma'(x)`인 것과 동치다.

상태 $`\sigma'`이 $`\mathrm{FV}(x+4)` 위에서 $`\sigma`와 일치한다면, 즉 $`\sigma'(x)=\sigma(x)`이면 다음과 같다.

$$`\mathrm{eval}(x+4,\sigma)=\sigma(x)+4=\sigma'(x)+4=\mathrm{eval}(x+4,\sigma').`

이 계산에서 노드마다 쓰인 사실을 살펴보자. 잎 $`\operatorname{var}(x)`에서는 $`\sigma'(x)=\sigma(x)`라는 일치를 썼다. 잎 $`\operatorname{lit}(4)`에서는 리터럴이 상태를 읽지 않으므로 상태에 관한 사실이 필요 없었다. 뿌리에서는 덧셈 등식을 썼다. 한 번의 계산으로 모든 형태의 트리를 다룰 수는 없다. 구조적 귀납법을 쓰면 각 노드에서 이런 계산을 할 수 있다.

*보조정리 1.10 (일치).* 모든 $`e \in E`와 $`\sigma,\sigma' \in \Sigma`에 대해 다음이 성립한다.

$$`\sigma \rvert_{\operatorname{FV}{(e)}} = \sigma' \rvert_{\operatorname{FV}{(e)}}\quad\Longrightarrow\quad\operatorname{eval}\left( {e,\sigma} \right) = \operatorname{eval}\left( {e,\sigma'} \right).`

:::disclosure
보조정리 1.10의 증명

*증명.* $`e`에 대한 구조적 귀납법으로 아래 성질을 보인다.

$$`P(e)\ \coloneqq\ \forall \sigma,\sigma'\in\Sigma,\quad \sigma|_{\mathrm{FV}(e)}=\sigma'|_{\mathrm{FV}(e)}
\ \Longrightarrow\ \mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma').`

각 경우에 $`\mathrm{FV}(e)` 위에서 일치하는 $`\sigma`와 $`\sigma'`을 고정한다. 목표는 $`\mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma')`이다.

$`e=n`이면 두 평가의 결과가 모두 $`n`이다. $`e=x`이면 $`\mathrm{FV}(e)=\{x\}`이므로 $`\sigma(x)=\sigma'(x)`이고, 따라서 $`\mathrm{eval}(x,\sigma)=\sigma(x)=\sigma'(x)=\mathrm{eval}(x,\sigma')`이다.

$`e=e_1+e_2`이면 귀납가정은 두 자식 각각에 대한 같은 형태의 명제다.

$$`P(e_i):\ \forall \sigma,\sigma'\in\Sigma,\quad \sigma|_{\mathrm{FV}(e_i)}=\sigma'|_{\mathrm{FV}(e_i)}\ \Longrightarrow\ \mathrm{eval}(e_i,\sigma)=\mathrm{eval}(e_i,\sigma')\qquad(i=1,2).`

1. 먼저 $`\sigma`와 $`\sigma'`이 $`P(e_1)`과 $`P(e_2)`에 있는 함의의 전건을 만족함을 보인다. 즉 두 상태가 $`\mathrm{FV}(e_1)` 위에서도 $`\mathrm{FV}(e_2)` 위에서도 일치함을 보인다. $`\mathrm{FV}(e_1)`의 각 이름은 $`\mathrm{FV}(e)=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2)`에 속하며, 이 집합에서 $`\sigma`와 $`\sigma'`은 일치한다. $`\mathrm{FV}(e_2)`에 대해서도 마찬가지다. 이 단계에서 보조정리가 가정한 일치를 썼다.
2. 이제 뿌리의 두 값이 같음을 보인다. 덧셈 등식을 적용하고, $`\sigma,\sigma'`에서 $`P(e_1)`과 $`P(e_2)`를 적용한 다음, 다시 덧셈 등식을 쓴다.

$$`\begin{aligned}\mathrm{eval}(e_1+e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)\\ &=\mathrm{eval}(e_1,\sigma')+\mathrm{eval}(e_2,\sigma')\\ &=\mathrm{eval}(e_1+e_2,\sigma').\end{aligned}`

$`e=e_1-e_2`이면 $`\mathrm{FV}(e)`는 앞과 같은 합집합이므로 1단계는 그대로다. 피연산자의 값을 원래 순서대로 빼면 다음을 얻는다.

$$`\mathrm{eval}(e,\sigma)=\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma)
=\mathrm{eval}(e_1,\sigma')-\mathrm{eval}(e_2,\sigma')=\mathrm{eval}(e,\sigma').\quad\square`
:::

:::disclosure
Lean 4 형식화 · coincidence

```signature
theorem PLBook.IMP.coincidence
    (e : PLBook.IMP.aexp) (s t : PLBook.IMP.store)
    (agree : ∀ x, PLBook.IMP.occurs x e → s x = t x) :
    PLBook.IMP.aeval s e = PLBook.IMP.aeval t e
```

`e`에 대한 구조적 귀납법으로 증명한다. `PLUS`와 `MINUS`에서는 일치 가정 `agree`를 `Or.inl`과 `Or.inr`로 두 피연산자에 제한한 뒤 `aeval`의 정의로 정리한다. [Arithmetic.lean에서 전체 증명 보기](lean/Arithmetic.html#coincidence)
:::

자유 변수에서 일치하면 결과가 같지만, 자유 변수가 결과에 반드시 영향을 주는 것은 아니다. 다음 예를 보자.

$$`\mathrm{FV}(x-x)=\{x\},\qquad \mathrm{eval}(x-x,\sigma)=0\quad\text{for every state }\sigma.`

평가 함수는 $`x`의 값을 두 번 읽지만 두 값이 상쇄된다. 자유 변수는 구문에 관한 개념이고, 실제 의존 여부는 이름 하나의 값을 바꾸었을 때 결과가 달라질 수 있는가에 관한 것이다. 심화 문제에서 이 의존성을 정확히 판별하는 기준을 구한다.

*따름정리 1.11 (상태 갱신).* $`x\notin\mathrm{FV}(e)`를 만족하는 모든 $`e\in E`, $`\sigma\in\Sigma`, $`x\in V`, $`n\in\mathbb Z`에 대해 다음이 성립한다.

$$`\operatorname{eval}\left( {e,\sigma\left\lbrack {x\mapsto n} \right\rbrack} \right) = \operatorname{eval}\left( {e,\sigma} \right).`

*증명.* $`y\in\mathrm{FV}(e)`라 하자. $`x\notin\mathrm{FV}(e)`이므로 $`y\neq x`이고, 갱신의 정의에 따라 $`\sigma[x\mapsto n](y)=\sigma(y)`이다. 따라서 $`\sigma[x\mapsto n]`과 $`\sigma`는 $`\mathrm{FV}(e)` 위에서 일치한다. 보조정리 1.10을 적용하면 된다. $`\square`

:::disclosure
Lean 4 형식화 · updateIrrelevant

```signature
theorem PLBook.IMP.updateIrrelevant
    (s : PLBook.IMP.store) (e : PLBook.IMP.aexp) (x : PLBook.IMP.ident) (n : Int)
    (h : ¬ PLBook.IMP.occurs x e) :
    PLBook.IMP.aeval (PLBook.IMP.update x n s) e = PLBook.IMP.aeval s e
```

`coincidence`를 적용한 뒤, `e`에 나타나는 임의의 이름 `y`는 `x`와 다름을 보여 `update x n s y = s y`로 일치를 확인한다. [Arithmetic.lean에서 전체 증명 보기](lean/Arithmetic.html#updateIrrelevant)
:::

예를 들어 $`\sigma(x)=3`이라 하자. $`y\notin\mathrm{FV}(x+4)`이므로 이름 $`y`에 따름정리 1.11을 적용하면 $`\mathrm{eval}(x+4,\sigma[y\mapsto5])=\mathrm{eval}(x+4,\sigma)=7`을 얻는다. 갱신하는 이름이 자유 변수가 아니라는 가정을 빼면 따름정리는 일반적으로 성립하지 않는다. $`x\in\mathrm{FV}(x+4)`이고, 갱신 $`\sigma[x\mapsto8]`은 값을 $`12`로 바꾼다. 다만 갱신하는 이름이 자유 변수이더라도, 앞에서 본 $`x-x`처럼 평가 결과가 변하지 않는 경우는 있다.

[2장](chapter-02/index.html)에서는 상태를 갱신하는 명령이 식에서 값을 얻는다. `while true do skip` 같은 루프는 최종 상태에 이르지 않으므로 식의 평가 함수와 같은 전체 함수로 그 실행을 기술할 수 없다.

# 연습문제
%%%
tag := "ch01-s7"
number := false
%%%

*1.1.* $`x,y,z`가 서로 다르고 $`e = \operatorname{add}\left( {\operatorname{var}(x),\operatorname{add}\left( {\operatorname{lit}(4),\operatorname{var}(z)} \right)} \right)`라 하자. $`\sigma(x) = 2`, $`\sigma(y) = 9`, $`\sigma(z) = 5`이라고 가정한다. 정의 등식을 써서 $`\operatorname{eval}\left( {e,\sigma} \right)`과 $`\operatorname{FV}(e)`를 계산하라. 따름정리 1.11을 이용해 $`\operatorname{eval}\left( {e,\sigma\left\lbrack {y\mapsto - 1} \right\rbrack} \right)`를 구하라.

*1.2.* $`x \neq y`이고 $`e = \operatorname{add}\left( {\operatorname{var}(x),\operatorname{var}(y)} \right)`라 하자.

1. $`x`에서 일치하고 $`e`에 서로 다른 값을 주는 두 상태를 제시하라.
2. $`x`와 $`y` 모두에서 서로 다르면서 $`e`에는 같은 값을 주는 두 상태를 제시하라. 보조정리 1.10의 역을 진술하고, 이 예가 왜 그 역의 반례인지 설명하라.

*1.3.* 자연수 집합을 $`{\mathbb{N}} = \left\{ {0,1,2,\ldots} \right\}`로 쓴다. $`E_+`는 리터럴, 변수, 덧셈으로 만든 식들의 집합이다. 각 $`x \in V`에 대해 $`m_{x}(e)`가 $`e`에서 $`x`의 출현 횟수를 세도록 $`m_{x}:E_+\rightarrow{\mathbb{N}}`를 구조적 재귀로 정의하라. 모든 $`e \in E_+`, $`\sigma \in \Sigma`, $`k \in {\mathbb{Z}}`에 대해 다음 등식이 성립함을 구조적 귀납법으로 증명하라.

$$`\operatorname{eval}\left( {e,\sigma\left\lbrack {x\mapsto \sigma(x) + k} \right\rbrack} \right) = \operatorname{eval}\left( {e,\sigma} \right) + k \cdot m_{x}(e).`

$`S` 위에서의 일치가 $`e`의 평가 결과가 같음을 함의할 때 $`S \subseteq V`가 $`e`에 충분하다고 하자. 보조정리 1.10과 $`k = 1`인 경우의 등식을 이용하여, 포함 관계에서 $`\operatorname{FV}(e)`가 가장 작은 충분 집합임을 보여라.

*1.4.* 정수의 부호를 바꾸는 $`\operatorname{neg}(e)`를 문법에 추가하라. 정의 1.3에 등식 하나를, 정의 1.5에 규칙 하나를 추가하라. 정리 1.7의 두 방향에서 새 경우를 각각 증명하고, 각 증명에서 귀납가정이 주는 것을 정확히 적어라.

*심화 문제.* 이제 정의 1.1처럼 이항 뺄셈도 허용하자. 한 이름에서만 값이 다른 두 상태가 식에 서로 다른 값을 줄 수 있을 때 그 이름이 해당 식에 필수적이라고 하자. §1.5의 예 $`x-x`에서 보았듯 자유 변수라도 필수적이지 않을 수 있다. 이 언어 전체에 대해 필수 여부를 정확히 판별하는 절차를 제시하고 양방향을 정당화하라.

::::proofExercise
상태 $`\sigma`에서 $`\sigma(x)=3`이다. 평가 함수로 $`x+4`의 값을 계산한 뒤, 같은 결과를 주는 유도 트리를 그려 보라.

:::disclosure
힌트

덧셈 규칙을 쓴다. 두 피연산자에 각각 어떤 근거가 필요한가?
:::

:::disclosure
전제

변수 공리로 $`\sigma\vdash x\Downarrow3`을, 리터럴 공리로 $`\sigma\vdash 4\Downarrow4`를 얻는다.
:::

:::disclosure
결론

덧셈 규칙으로 $`\sigma\vdash x+4\Downarrow7`을 얻는다.
:::

:::disclosure
두 방향의 증명

결과가 $`n`인 유도가 주어지면 유도에 대한 귀납법으로 평가 함수가 $`n`을 돌려줌을 증명한다. 역방향에서는 식에 대한 구조적 귀납법으로 계산 결과의 유도를 만든다.
:::
::::

# 해답과 더 읽을거리
%%%
tag := "ch01-s9"
number := false
%%%

*더 읽을거리 · 평가 규칙의 반례.* 변수 공리를 없애면 원래 유도 중 일부만 남는다. 원래 규칙에 대한 정리 1.7의 정방향에 따라 남은 모든 유도의 결과는 평가 함수의 결과와 같다. 그러나 $`\operatorname{eval}\left( {\operatorname{var}(x),\sigma} \right) = \sigma(x)`인데도 이제는 $`\operatorname{var}(x)`에 관한 판단을 결론으로 삼는 규칙이 없다. 따라서 건전성은 유지되지만 완전성은 깨진다.

원래 규칙을 유지하면서 모든 상태에서 $`\sigma \vdash \operatorname{lit}(0) \Downarrow 1`을 유도하는 공리를 추가하자. 같은 상태에서 원래 리터럴 공리는 여전히 $`\sigma \vdash \operatorname{lit}(0) \Downarrow 0`을 유도하고, 평가 함수도 여전히 $`\operatorname{eval}\left( {\operatorname{lit}(0),\sigma} \right) = 0`을 준다. 이제 같은 트리와 상태에서 0과 1이 모두 유도된다. 원래 유도가 모두 남으므로 완전성은 유지되지만, 1은 평가 함수의 결과와 다르므로 건전성은 깨진다.

*1.1.* 평가 등식에서 $`\operatorname{eval}\left( {e,\sigma} \right) = 2 + \left( {4 + 5} \right) = 11`을 얻고, 자유 변수의 등식에서 $`\operatorname{FV}(e) = \left\{ x \right\} \cup \left( {\varnothing \cup \left\{ z \right\}} \right) = \left\{ {x,z} \right\}`를 얻는다. $`y \notin \operatorname{FV}(e)`이므로 따름정리 1.11에 따라 $`\operatorname{eval}\left( {e,\sigma\left\lbrack {y\mapsto - 1} \right\rbrack} \right) = 11`이다.

*1.2.* 좌표를 $`\left( {x,y} \right)` 순서로 쓰고 다른 모든 이름에는 값 0을 준다. 상태 $`\left( {1,2} \right)`과 $`\left( {1,3} \right)`은 $`x`에서 일치하지만 결과는 각각 $`3`과 $`4`이다. 상태 $`\left( {1,2} \right)`과 $`\left( {2,1} \right)`는 두 자유 변수 모두에서 다르지만 결과는 둘 다 $`3`이다. 따라서 두 상태의 평가 결과가 같다고 해서 자유 변수에서 일치하는 것은 아니다.

*1.3.* 리터럴에서 출현 횟수는 0이다. 변수 잎에서는 이름이 $`x`이면 1이고 아니면 0이다. 덧셈에서는 두 횟수를 더한다. 리터럴의 값이 변하는 양은 0이고, 변수 잎에서는 이름이 $`x`일 때에만 상태 갱신으로 값이 $`k`만큼 달라진다. 덧셈에서는 두 귀납가정에 의해 자식의 변화량이 각각 $`k \cdot m_{x}\left( e_{1} \right)`과 $`k \cdot m_{x}\left( e_{2} \right)`이다. 둘을 더하면 $`k \cdot m_{x}\left( {\operatorname{add}\left( {e_{1},e_{2}} \right)} \right)`를 얻는다.

보조정리 1.10에 의해 $`\operatorname{FV}(e)`는 충분하다. 어떤 충분 집합 $`S`에서 $`x \in \operatorname{FV}(e)`인 이름 하나가 빠졌다면 $`x`의 출현 횟수는 양수다. 임의의 상태에서 $`x`의 값만 1 늘려 보자. 두 상태는 $`S` 위에서 일치하지만 방금 증명한 등식에 따르면 평가 결과가 다르다. 충분성에 모순이다. 따라서 모든 충분 집합 $`S`에 대해 $`\operatorname{FV}(e) \subseteq S`이다.

*1.4.* 등식은 $`\operatorname{eval}\left( {\operatorname{neg}(e),\sigma} \right) = - \operatorname{eval}\left( {e,\sigma} \right)`이고, 새 규칙은 다음과 같다.

$$`\frac{\sigma \vdash e \Downarrow n_1}{\sigma \vdash \operatorname{neg}(e) \Downarrow - n_1}.`

마지막 규칙이 이 규칙인 유도가 주어지면 전제에 대한 귀납가정으로 $`\operatorname{eval}\left( {e,\sigma} \right) = n_1`을 얻는다. 새 등식을 쓰면 결론이 나온다. 거꾸로 구조적 귀납법에서는 자식에 대해 결과가 $`\operatorname{eval}\left( {e,\sigma} \right)`인 유도를 얻는다. 새 규칙을 한 번 적용하면 목표 유도가 만들어진다.

*심화 문제.* `x − x`에는 변수 `x`가 두 번 나오지만 이 식의 값은 모든 상태에서 0이다. 한 이름이 결과에 영향을 주는지 판별하려면 이름마다 부호 있는 정수 계수를 계산한다. 리터럴에서 계수는 0이다. 변수 잎에서는 이름이 일치하면 1이고 아니면 0이다. 덧셈 노드에서는 계수를 더하고, 뺄셈 노드에서는 왼쪽 계수에서 오른쪽 계수를 뺀다.

변수 이름 하나를 고르자. 그 이름을 제외한 모든 이름에서 값이 같은 두 상태를 잡는다. 선택한 이름에 대해 두 번째 상태의 값에서 첫 번째 상태의 값을 뺀 차이를 `d`라 하자. 구조적 귀납법으로 더 강한 명제를 보일 수 있다. 두 번째 평가 결과에서 첫 번째 결과를 빼면 계수에 `d`를 곱한 값이다. 이름이 같은 잎에서는 차이가 정확히 `d`이고, 뺄셈 노드에서는 두 귀납가정에서 `a*d − b*d = (a−b)*d`을 얻는다. 리터럴, 다른 이름의 잎, 덧셈은 각각의 평가 등식에서 바로 따라온다. 계수가 0이면 차이는 언제나 0이다. 계수가 0이 아니면 임의의 상태에서 그 좌표를 1 늘려 보자. 두 값은 0이 아닌 그 계수만큼 달라진다. 이 계산은 자유 변수가 필수적이지 않을 수 있어도 언어 전체에서 일치 보조정리(보조정리 1.10)가 성립하는 이유도 설명한다.

*더 읽을거리 · 구문과 의미.*

*TAPL과 비교.* Pierce는 §§3.2–3.3에서 불리언 항과 자연수 항을 귀납적으로 구성한다. 조건식을 다루는 증명에서는 세 직접 부분항마다 가정이 하나씩 있다. 우리 문법에는 이항 생성자가 두 개 있고, 각 이항 귀납 단계에서 가정을 두 개 얻는다. 새로운 문법의 귀납 원리를 구하려면 각 생성자의 인자 중 무엇이 재귀적인지 살펴보자.

*Concrete Semantics의 평가 함수.* [_Concrete Semantics_, §§3.1.1–3.1.2, 27–29쪽](https://concrete-semantics.org/)에서 Nipkow와 Klein은 리터럴, 변수, 덧셈 생성자를 N, V, Plus로 쓴다. 함수 aval은 먼저 트리를, 그다음 상태를 받는다. 예를 들어 aval (Plus (V x) (N 4)) s는 상태 s에서 예 1.4의 트리를 평가하며 $`s(x)+4`를 계산한다. §1.2에서는 우리 문법의 네 생성자에 대해 같은 방식으로 평가 함수를 정의했다. [동반 자료 AExp의 aval 정의](https://isabelle.in.tum.de/library/HOL/HOL-IMP/AExp.html)

*합성적 해석.* §1.3의 표 1.1은 평가 함수와 큰걸음 규칙의 대조를 요약했다. 여기서는 Reynolds(§§1.1–1.2)의 표시 표기 $`\llbracket e\rrbracket`를 조금 더 살핀다. 임의의 식 $`e`의 *표시*(denotation)는 $`\llbracket e\rrbracket(\sigma) = \operatorname{eval}\left( {e,\sigma} \right)`로 정의되는 함수 $`\llbracket e\rrbracket:\Sigma\to\mathbb Z`다. 리터럴은 상수 함수를, 변수는 상태 조회 함수를 표시하며, 덧셈은 두 함수 $`f,g:\Sigma\rightarrow{\mathbb{Z}}`의 점별 합 $`\sigma\mapsto f(\sigma)+g(\sigma)`을 취한다. 그 결과 $`x`와 $`x+0`은 서로 다른 구문 트리이지만 모든 상태 $`\sigma`에서 $`\sigma(x)+0=\sigma(x)`이므로 의미가 같다(한 상태에서의 일치만으로는 부족하다). 마찬가지로 $`x+y`와 $`y+x`도 정수 덧셈의 교환법칙에 의해 의미가 같지만 서로 다른 트리다.

*함수와 관계.* 운영적 설명에는 환원 의미론, 정의적 해석기, 그리고 [스택 기계](machine-card/index.html#machine-b4) 같은 추상 기계가 있다. 예를 들어 결정적 기계의 다음 구성을 (있으면) 계산하는 함수는 운영적 기술이 된다. 추론 규칙은 그 유도 트리가 역전과 귀납을 지원하므로 여기서 편리하다. 관계도 표시가 될 수 있다. 예를 들어 비결정적 명령은 초기 상태와 가능한 최종 상태의 쌍으로 이루어진 집합 $`\llbracket c\rrbracket\subseteq\Sigma\times\Sigma`를 표시할 수 있다. 선택에 대한 합성적 절은 두 분기의 관계의 합집합을 취한다.

*더 읽을거리 · 자유 변수.*

자유 변수의 집합이 비어 있는 식을 *닫힌 식*(closed expression)이라 한다. 공집합에는 두 상태가 다를 만한 이름이 없으므로 임의의 두 상태는 공집합 위에서 일치한다. 따라서 보조정리 1.10에 의해 닫힌 식의 값은 모든 상태에서 같다.

상태를 자유 변수 이름들의 유한 집합에 제한한 것만이 결과에 영향을 줄 수 있다. 이 제한된 할당을 모든 이름으로 확장하는 두 방법을 택해도 값은 같다. 두 확장을 일치 보조정리의 두 상태로 쓰면 된다. 따라서 전체 상태를 받는 평가 함수도 제한된 할당만으로 값을 정한다. 빠진 이름의 기본값을 0으로 두든 다른 값으로 두든 결과는 같다.

*더 읽을거리 · 판단.*

*원전의 표기.* Winskel은 식과 명령의 평가 전체를 각각 $`\langle a,\sigma\rangle \rightarrow n`(§2.2, 13쪽)와 $`\langle c,\sigma\rangle \rightarrow \sigma'`(§2.4, 19쪽)로 쓴다. 이 책에서는 두 판단에 모두 이중 아래쪽 화살표를 쓴다. Winskel의 덧셈 규칙에서는 결론이 두 전제 결과의 합이라는 등식을 측면 조건으로 둔다. 정의 1.5에서는 그 합을 결론에 직접 적는다. [Winskel, §§2.2, 2.4](https://doi.org/10.7551/mitpress/3054.001.0001)

_PLFA_의 BigStep 장에서는 람다 항의 평가에 $`\gamma \vdash M \Downarrow V`를 쓴다. 여기서 $`\gamma`는 변수를 클로저(항과 그 자유 변수의 환경을 짝지은 것)에 대응시키는 환경이다. 우리 명령형 언어에서 판단 기호 왼쪽에 주어지는 것은 정수 변수들의 현재 상태다. [PLFA, BigStep](https://plfa.github.io/BigStep/#big-step-evaluation)

*결정성의 직접 증명.* Winskel은 §3.2의 명제 3.3에서 식에 대한 구조적 귀납법으로 규칙에서 바로 유일성을 증명한다. 우리 문법의 덧셈 경우를 보자. $`e = \operatorname{add}\left( {e_{1},e_{2}} \right)`를 고정하고 같은 상태에서 두 유도의 결과가 $`n`과 $`n'`이라고 하자. 마지막 규칙들을 역전하면 자식의 결과 $`n_1,n_2`와 $`n_1',n_2'`을 얻으며 $`n = n_1 + n_2`이고 $`n' = n_1' + n_2'`이다. $`e_{1}`에 대한 귀납가정을 이 상태에서의 두 평가에 적용하면 $`n_1 = n_1'`이다. $`e_{2}`의 귀납가정에서 $`n_2 = n_2'`을 얻는다. 따라서 $`n = n'`이다. 공리의 경우에는 결과가 리터럴 자체 또는 해당 이름에 저장된 값으로 정해진다. 이 증명은 평가 함수를 정의하기 전에도 유일성을 보장한다. 존재는 별도의 주장이며, 여기서는 정리 1.7의 역방향에서 얻는다.

여기서 식에 대한 귀납법이 통하는 이유는 규칙의 각 전제가 결론에 나오는 식의 자식에 관한 것이기 때문이다. 정리 1.7의 정방향도 이렇게 증명할 수 있다. 2장에서는 반복 규칙의 한 전제가 새 상태에서 같은 반복 명령을 실행하는 판단이다. 그 유도는 더 작지만 명령은 더 작아지지 않는다. 유도에 대한 귀납법은 그 전제에 쓸 가정을 주지만 명령 구문에 대한 귀납법은 주지 않는다.

*더 읽을거리 · 출처.*

Glynn Winskel, [_The Formal Semantics of Programming Languages: An Introduction_](https://doi.org/10.7551/mitpress/3054.001.0001) (MIT Press, 1993). 2장 [§§2.1–2.2, 11–16쪽](https://doi.org/10.7551/mitpress/3054.001.0001)에서 형성 규칙, 상태의 정의, 수·위치·합의 평가를 읽어 보자. 우리 문법에는 뺄셈이 있고 변수 이름으로 문자열을 쓴다. 3장 [§3.2 명제 3.3, 30쪽](https://doi.org/10.7551/mitpress/3054.001.0001)에서는 합의 두 유도를 따라가 보자. 명제 3.3은 결정성을 증명하고 같은 쪽의 연습문제 3.4는 존재를 묻는다. 이 장의 정리 1.7은 규칙을 함수와 연결해 두 사실을 모두 준다. 이에 대응하는 그래프의 등식이 Winskel의 §5.3 보조정리 5.3이다.

Tobias Nipkow와 Gerwin Klein, [_Concrete Semantics with Isabelle/HOL_](https://concrete-semantics.org/), 3장 §§3.1.1–3.1.2, 27–29쪽. §1.2와 함께 산술식 자료형에서 aval의 등식까지 읽어 보자. [Isabelle 이론과 평가 예제](https://isabelle.in.tum.de/library/HOL/HOL-IMP/AExp.html)

John C. Reynolds, [_Theories of Programming Languages_](https://www.cs.cmu.edu/~jcr/tpl-toc.html) (Cambridge University Press, 1998), 1장 §§1.1–1.2, 1–11쪽과 §1.4, 15쪽부터. 생성자별로 해석을 어떻게 정하는지 따라가 보자.

Benjamin C. Pierce, [_Types and Programming Languages_](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) (MIT Press, 2002), 3장 §§3.2–3.3, 26–31쪽. §1.1의 선택 읽을거리다. Pierce의 문법에서 귀납법의 각 경우를 도출한 뒤 정의 1.1에도 같은 일을 해 보자.

Xavier Leroy의 _Compiler Verification_ 강의, Wojciech Różowski의 Lean 4 이식판. [산술식과 자유 변수](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Imp.lean#L14-L64). §1.5의 선택 읽을거리다. 그 자료의 일치 증명과 보조정리 1.10의 일치 가정을 비교해 보자.

# 출처와 형식화
%%%
tag := "ch01-notes"
number := false
%%%

구문, 상태, 평가 함수는 Leroy의 IMP에서 산술 부분을 따른다. 네 평가 규칙은 그 구문 위에 이 책에서 진술했다. Winskel은 식의 의미를 나타내는 함수의 그래프, 즉 상태와 그 상태에서의 값을 짝지은 집합이 자신의 규칙으로 정당화한 상태와 정수의 쌍들의 집합과 같음을 보인다. [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Winskel, §5.3, 61–62쪽](https://doi.org/10.7551/mitpress/3054.001.0001)

* *정의 1.5.* 자체 진술.
* *정리 1.7.* 자체 진술. Winskel 보조정리 5.3에 대응한다. Lean: [`correspondence`](lean/Arithmetic.html#correspondence) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 1.8.* 자체 진술. Lean: [`uniqueValue`](lean/Arithmetic.html#uniqueValue) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 1.10.* 자체 진술. Lean: [`coincidence`](lean/Arithmetic.html#coincidence) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 1.11.* 자체 진술. Lean: [`updateIrrelevant`](lean/Arithmetic.html#updateIrrelevant) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
