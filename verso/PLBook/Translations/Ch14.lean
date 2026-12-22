-- English SHA-256: de8e20f1757b7f56052961238234cfcb84f5b7af595ee303f5a6eb23f9c44327
-- Terminology SHA-256: 9e65ed7b9364fe0a80b971fbf931ab66c3c252800a6f358cc05def260736aad2
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "바인딩과 포획 회피 치환" =>
%%%
tag := "ch14"
file := "chapter-14"
%%%

:::chapterGuide
*이 장에서.* 2부(람다 계산, 타입 시스템, 제어와 효과)가 여기서 시작한다. 1부의 바인더 없는 식([1장](chapter-01/index.html#ch01-s1)의 산술식, [10장](chapter-10/index.html#ch10-s2)의 IMP 치환 $`a[e/x]`)에서 람다 계산의 항으로 넘어간다.

*이 장의 목표.* 자유 출현과 묶인 출현, 알파 동치, 포획 회피 치환을 정의한다. 이어서 치환 뒤에 어떤 변수가 자유로운지를 항의 크기에 대한 귀납으로 정확히 증명한다(정리 14.10).

*이어지는 내용.* [15장](chapter-15/index.html)은 이 치환을 규칙 E-AppAbs에 써서 값 호출과 이름 호출 평가를 정의한다. [16장](chapter-16/index.html)은 치환을 환경과 클로저로 대체한다. [17–19장](chapter-17/index.html)은 닫힌 프로그램이 계속 닫혀 있음을 보이는 데 따름정리 14.12를 쓴다.
:::

*Lean 4* · 종이 증명만 (4개 결과: 보조정리 14.5·14.9, 정리 14.10, 따름정리 14.12; 이름 있는 변수 치환은 `PLBook/Lambda/`에 형식화되지 않음)

*동기: 이름이 묶이기 시작할 때.* 1부에서는 이름이 어디에 나타나든 언제나 같은 것을 뜻했다. [1장](chapter-01/index.html#ch01-s1)의 산술식은 정수, 변수, 합, 차로 만든다(정의 1.1). 이 가운데 어느 형태도 자기만의 이름을 새로 도입하지 않는다. 그래서 IMP 식 안의 변수에 식을 치환하는 연산, 곧 [10장 정의 10.1](chapter-10/index.html#ch10-s2)의 $`a[e/x]`는 잎을 하나씩 바꾸어 나가면 충분했다. 잎 $`x`를 모두 바꾸고 나면 더 확인할 것이 없었다.

2부에서는 함수가 더해진다. 매개변수가 $`y`이고 본체가 $`x\,y`, 즉 $`x`를 $`y`에 적용하는 함수를 생각하자. 람다 계산에서는 이 함수를 $`\lambda y.x\,y`로 쓰고 *람다 추상*이라 부른다. 본체에 나타난 $`y`는 매개변수를 가리킨다. 반면 $`x`의 출현은 *자유*롭다. 그 뜻은 항 바깥에서 정해진다. 함수를 인자에 적용하려면 본체의 매개변수 자리에 인자를 넣는다. 따라서 이제 치환은 프로그램을 실행하는 단계 그 자체이다. 또 치환은 어떤 항을 다른 람다 추상 안으로 집어넣을 수도 있다. 예를 들어 $`\lambda y.x\,y`의 자유로운 $`x`를 어떤 항 $`s`로 바꾸는 경우가 그렇다.

이제 잎 단위 교체는 더 이상 안전하지 않다. $`x`를 글자 그대로 $`y`로 바꾸면 $`\lambda y.y\,y`가 된다. 두 출현이 모두 매개변수를 가리키게 된다. 바깥의 무언가를 가리키던 삽입된 $`y`가 *포획*된 것이다. 원래 항은 바깥의 함수를 인자에 적용했지만, 결과 항은 인자를 자기 자신에 적용한다. 바인딩을 존중하는 치환은 먼저 매개변수의 이름을 바꾸어 $`\lambda z.y\,z`를 만든다. 여기서는 삽입된 $`y`가 자유로운 채로 남는다.

이 장은 예 $`[x\mapsto y](\lambda y.x\,y)` 하나를 끝까지 따라간다. 이 장을 마치면 다음을 할 수 있어야 한다.

1. 항의 자유 변수를 두 가지 방법으로 계산한다.
2. 이름 바꾸기 단계를 포함해 포획 회피 치환을 수행하고, 새 이름을 고른 근거를 댄다.
3. 치환 뒤에 어떤 변수가 자유로운지 증명한다(정리 14.10).
4. 그 정리가 보장하지 _않는_ 것을 말한다.

# 바인더와 알파 동치
%%%
tag := "ch14-s1"
%%%

*직관: 구문 트리 위의 바인딩 선.* $`x,y,z` 외에 $`w,a,b,c`도 변수를 나타낸다. 변수는 무한 집합에서 뽑는다.

$`\lambda y.x\,y`에서 $`y`의 출현은 매개변수가 $`y`인 람다 추상의 본체 안에 있으므로 묶여 있다. $`x`의 출현은 자유롭다. 중첩된 람다 추상들이 같은 매개변수를 가지면, 출현은 가장 가까운 람다 추상에 속한다. $`\lambda x.(\lambda x.x)\,y`에서 $`x`의 출현은 안쪽 람다 추상에 속한다. 바깥 람다 추상은 아무 출현도 묶지 않으며, 유일한 자유 변수는 $`y`이다.

바인딩은 구문 트리에서 읽어 낼 수 있다. 변수 잎에서 뿌리 쪽으로 경로를 따라 올라가다가, 매개변수가 그 변수인 첫 람다 추상을 만나는지 보자. 만나면 그 람다 추상이 출현을 묶는다. 잎에서 그 람다 추상까지 *바인딩 선*을 긋는다. 경로가 먼저 뿌리에 닿으면 그 출현은 자유롭다. $`(\lambda x.x)\,x`에서 왼쪽 잎은 경로에서 $`\lambda x`를 만난다. 오른쪽 잎의 경로는 적용 노드만 지난다. 연산자 쪽 람다 추상은 피연산자를 묶지 않는다. 그 유효 범위는 자기 본체뿐이기 때문이다.

*정의 14.1 (항, 자유 변수).* [C.1](lambda-card/index.html#lambda-c1)을 따라 *항*은 다음으로 생성한다.

$$`t ::= x \mid \lambda x.t \mid t\,t.`

람다 추상 $`\lambda x.t_1`은 [1장](chapter-01/index.html#ch01-s3)의 의미에서 *바인더*이다. 매개변수 $`x`를 묶고, *유효 범위*는 본체 $`t_1`이다. *자유 변수*의 집합은 구조적 재귀로 정의한다.

$$`\mathrm{FV}(x)=\{x\}\qquad \mathrm{FV}(\lambda x.t_1)=\mathrm{FV}(t_1)\setminus\{x\}\qquad \mathrm{FV}(t_1\,t_2)=\mathrm{FV}(t_1)\cup\mathrm{FV}(t_2).`

어떤 출현의 경로가 같은 매개변수의 람다 추상을 만나면 그 출현은 *묶인 출현*이고, 그렇지 않으면 *자유 출현*이다. $`t`에 대한 구조적 귀납법([1장](chapter-01/index.html#ch01-s1))으로, $`\mathrm{FV}(t)`가 $`t`에 자유 출현을 적어도 하나 가진 자유 변수들의 집합과 정확히 같음을 보일 수 있다.

예를 들어 $`\mathrm{FV}(\lambda y.x\,y)=\{x,y\}\setminus\{y\}=\{x\}`이고 $`\mathrm{FV}((\lambda x.x)\,x)=\{x\}`이다.

매개변수의 이름은 중요하지 않다. 중요한 것은 그 매개변수가 어떤 출현을 묶느냐이다.

*정의 14.2 (알파 동치).* *이름 바꾸기 단계*는 항 안의 람다 추상 하나 $`\lambda y.t_1`을 $`\lambda z.t_1'`로 바꾼다. 여기서 $`z`는 $`t_1`의 어디에도 나타나지 않고, $`t_1'`은 $`t_1`에서 $`y`의 자유 출현을 모두 $`z`로 바꾼 항이다. 두 항 사이를 이름 바꾸기 단계와 그 역의 유한열로 이을 수 있으면 두 항은 *알파 동치*이다. C.1에서처럼 알파 동치인 항을 같은 것으로 본다. 이제부터 $`t=t'`는 $`t`와 $`t'`가 알파 동치라는 뜻이다.

따라서 $`\lambda x.\lambda y.x`와 $`\lambda a.\lambda b.a`는 알파 동치이지만, $`\lambda a.\lambda b.b`는 이들과 알파 동치가 아니다. 측면 조건이 중요하다. $`\lambda y.x\,y`에서 $`y`를 $`x`로 바꾸면 $`\lambda x.x\,x`가 되어, 첫 출현이 더 이상 자유롭지 않다. 바인딩 선으로 말하면, 이름 바꾸기 단계는 모든 선이 전과 같은 람다 추상에서 끝나도록 두어야 한다.

*정의 14.3 (새 변수).* 어떤 항들과 변수들에 대해, 한 변수가 그 항들의 어디에도(출현으로도 매개변수로도) 나타나지 않고 주어진 변수들 각각과 다르면 그 변수를 *새 변수*라 한다. 항은 유한하고 변수 집합은 무한하다. 따라서 항과 변수의 유한한 목록마다 새 변수가 존재한다.

*정의 14.4 (크기).* 항의 *크기*는 구문 트리의 노드 수이다.

$$`\mathrm{size}(x)=1\qquad\mathrm{size}(\lambda x.t_1)=1+\mathrm{size}(t_1)\qquad\mathrm{size}(t_1\,t_2)=1+\mathrm{size}(t_1)+\mathrm{size}(t_2).`

예를 들어 $`\mathrm{size}(\lambda y.x\,y)=4`이다. $`y`를 $`z`로 바꾸면 $`\lambda z.x\,z`가 된다. 이름을 바꾼 본체 $`x\,z`의 크기는 $`x\,y`와 같은 3이고, $`\mathrm{FV}(x\,z)\setminus\{z\}=\{x\}=\mathrm{FV}(x\,y)\setminus\{y\}`이다. 다음 보조정리는 이것이 언제나 성립함을 말한다.

*보조정리 14.5 (이름 바꾸기).* $`t_1`을 항, $`y`를 변수, $`z\neq y`를 $`t_1`의 어디에도 나타나지 않는 변수라 하자. $`t_1'`을 $`t_1`에서 $`y`의 자유 출현을 모두 $`z`로 바꾼 항이라 하자. 그러면

$$`\mathrm{size}(t_1')=\mathrm{size}(t_1)\qquad\text{and}\qquad\mathrm{FV}(t_1')\setminus\{z\}=\mathrm{FV}(t_1)\setminus\{y\}.`

특히 $`\lambda z.t_1'`과 $`\lambda y.t_1`은 크기가 같고 자유 변수도 같다.

*증명 전략.* 여기에는 재귀가 없다. 교체는 잎의 이름표만 바꾸므로, 두 트리를 노드별로 비교하고 변수별로 논증한다.

*증명.*

1. 교체는 일부 변수 잎을 변수 잎으로 바꾸고 나머지 노드는 모두 그대로 둔다. 따라서 $`\mathrm{size}(t_1')=\mathrm{size}(t_1)`이다.
2. $`t_1'`의 각 잎은 $`t_1`의 대응하는 잎과 뿌리까지의 경로가 같고, 경로 위의 람다 추상도 같다.
3. $`w\notin\{y,z\}`를 잡자. $`t_1`과 $`t_1'`에서 이 변수의 출현은 경로가 같은 같은 잎들이다. 따라서 $`w\in\mathrm{FV}(t_1')`일 때, 그리고 오직 그 때에만 $`w\in\mathrm{FV}(t_1)`이다.
4. $`y\notin\mathrm{FV}(t_1')`이다. 자유 출현은 모두 바뀌었고, 나머지 출현은 여전히 묶여 있다.
5. $`z`는 $`t_1`에 나타나지 않으므로 $`z\notin\mathrm{FV}(t_1)`이다.
6. 4–5단계에 따라 등식의 어느 변에도 $`y`나 $`z`가 들어 있지 않다. 3단계에 따라 두 변은 나머지 모든 변수에서 일치한다.
7. 끝으로 $`\mathrm{FV}(\lambda z.t_1')=\mathrm{FV}(t_1')\setminus\{z\}=\mathrm{FV}(t_1)\setminus\{y\}=\mathrm{FV}(\lambda y.t_1)`이고, 두 람다 추상의 크기는 모두 $`1+\mathrm{size}(t_1)`이다. $`\square`

더 큰 항 안의 이름 바꾸기 단계는 람다 추상 하나를 크기와 자유 변수가 같은 다른 람다 추상으로 바꾼다(보조정리 14.5). 크기와 $`\mathrm{FV}`의 등식은 항을 직접적인 부분들로부터 계산한다. 따라서 둘러싼 항에 대한 구조적 귀납법으로 그 항의 크기와 자유 변수도 바뀌지 않음을 보일 수 있다. 그러므로 알파 동치인 항은 크기가 같고 자유 변수도 같다. 두 함수는 알파 동치를 같다고 본 항 위에서 잘 정의된다.

# 포획 회피 치환
%%%
tag := "ch14-s2"
%%%

[10장](chapter-10/index.html#ch10-s2)은 IMP 식으로의 치환을 $`a[e/x]`로 썼다. 2부는 TAPL을 따라, $`t`에서 $`x`의 자유 출현을 $`s`로 바꾸어 얻는 항을 $`[x\mapsto s]t`로 쓴다. $`s` 안의 어떤 변수의 자유 출현이 결과에서 $`t`의 람다 추상에 묶이게 되면, 치환 $`[x\mapsto s]t`가 그 변수를 *포획*한다고 한다.

*정의 14.6 (포획 회피 치환).* [C.1](lambda-card/index.html#lambda-c1)을 따라

$$`\begin{aligned}
[x\mapsto s]x&=s\\
[x\mapsto s]y&=y&&\text{if }y\neq x\\
[x\mapsto s](\lambda y.t_1)&=\lambda y.\,[x\mapsto s]t_1&&\text{if }y\neq x\text{ and }y\notin\mathrm{FV}(s)\\
[x\mapsto s](t_1\,t_2)&=([x\mapsto s]t_1)\,([x\mapsto s]t_2).
\end{aligned}`

*이름 바꾸기 절.* $`y=x`이거나 $`y\in\mathrm{FV}(s)`이면 셋째 등식을 그대로 적용할 수 없으므로 먼저 이름을 바꾼다. $`s`, $`t_1`, $`x`, $`y`에 대해 새 변수 $`z`(정의 14.3)를 고른다. $`t_1'`을 $`t_1`에서 $`y`의 자유 출현을 $`z`로 바꾼 항이라 하자. $`\lambda y.t_1`을 알파 동치인 항 $`\lambda z.t_1'`로 바꾸고 다음과 같이 정한다.

$$`[x\mapsto s](\lambda y.t_1)=\lambda z.\,[x\mapsto s]t_1'.`

*두 이름 바꾸기 경우 모두에서 $`z\neq y`인 이유.* 새 변수 목록에 $`y`를 넣어도 손해가 없다. 어느 경우든 $`z\neq y`가 어차피 따라 나오기 때문이다.

* $`y=x`이면, $`z`가 $`x`와 다르므로 $`z\neq y`이다.
* $`y\in\mathrm{FV}(s)`이면, $`z`는 $`s`의 어디에도 나타나지 않지만 $`y`는 나타나므로 $`z\neq y`이다.

$`y`를 목록에 넣는 것은 보조정리 14.5의 가정, 즉 $`z\neq y`이고 $`z`가 $`t_1`의 어디에도 나타나지 않는다는 조건을 바로 읽어 낼 수 있게 하기 위해서이다. 나머지 두 조건 $`z\neq x`와 $`z\notin\mathrm{FV}(s)`는 셋째 등식을 $`\lambda z.t_1'`에 적용할 수 있게 한다.

*종료성.* 이름을 바꾼 본체 $`t_1'`은 $`\lambda y.t_1`의 부분항이 아니므로, 정의 14.6은 구조적 재귀가 아니다. 그러나 보조정리 14.5에 따라 $`\mathrm{size}(t_1')=\mathrm{size}(t_1)<\mathrm{size}(\lambda y.t_1)`이다. 등식을 재귀적으로 쓸 때마다 크기가 더 작은 항에 적용하므로 계산은 끝난다. 새 변수 $`z`를 달리 골라도 결과는 알파 동치이다. 이 책은 이 사실을 C.1의 관례에서 가져오며 증명하지 않는다.

*예 14.7 (이 장의 주 예).* $`[x\mapsto y](\lambda y.x\,y)`를 계산하자. $`y\in\mathrm{FV}(y)`이므로 이름 바꾸기 절이 적용된다. 새 변수 $`z`를 잡는다. 그러면 $`\lambda y.x\,y=\lambda z.x\,z`이고

$$`[x\mapsto y](\lambda z.x\,z)=\lambda z.([x\mapsto y]x)\,([x\mapsto y]z)=\lambda z.y\,z.`

삽입된 $`y`는 자유로운 채로 남고, $`z`는 여전히 매개변수를 가리킨다.

두 가지를 덧붙인다. 첫째, $`y=x`이면 람다 추상이 본체 안의 $`x`의 출현을 모두 묶으므로 아무것도 바뀌지 않는다. 즉 $`[x\mapsto s](\lambda x.t_1)=\lambda x.t_1`이다. 이는 아래 보조정리 14.9에서 증명한다. 둘째, 치환은 자유 출현을 모두 한꺼번에 바꾸며 삽입된 항 안은 들여다보지 않는다. 예를 들어 $`[x\mapsto x\,y](x\,x)=(x\,y)\,(x\,y)`이다. 첫째 등식은 $`s`를 그대로 돌려준다.

*예 14.8 (중첩된 람다 추상과 점검).* $`t=\lambda y.x\,(\lambda x.y)`, $`s=y`라 하자. $`y\in\mathrm{FV}(s)`이므로 바깥 매개변수를 새 변수 $`w`로 바꾼다. $`\lambda x` 아래의 $`y`의 출현은 본체 $`x\,(\lambda x.y)`에서 자유롭다. 그 람다 추상은 $`y`가 아니라 $`x`를 묶기 때문이다. 따라서 이 출현도 바뀌고, 이름을 바꾼 본체는 $`x\,(\lambda x.w)`이다. 안쪽 람다 추상은 $`x`를 묶으므로 $`[x\mapsto y](\lambda x.w)=\lambda x.w`이고

$$`[x\mapsto y](\lambda w.x\,(\lambda x.w))=\lambda w.y\,(\lambda x.w).`

매개변수만 바꾸어 $`\lambda w.x\,(\lambda x.y)`로 만들면 틀린다. 마지막 $`y`가 자유로워지고, 치환은 잘못된 항 $`\lambda w.y\,(\lambda x.y)`를 내놓는다.

*점검.* 올바른 결과 $`\lambda w.y\,(\lambda x.w)`와 잘못된 결과 $`\lambda w.y\,(\lambda x.y)`의 $`\mathrm{FV}`를 계산하라. 그다음 각 항의 마지막 잎에서 뿌리 쪽으로 경로를 따라가 보라. 두 집합은 모두 $`\{y\}`이다. 마지막 잎이 $`\lambda w`에서 멈추는 것은 올바른 항뿐이다. 잘못된 항에서는 경로가 뿌리에 닿으므로 그 잎은 자유롭다. 이 쌍을 기억해 두자. 정리 14.10은 치환 뒤의 자유 변수 _집합_을 예측하는데, 집합으로는 이 두 항을 구별할 수 없다.

*표 14.A (세 개념의 대조).*

:::table +header
*
  * 개념
  * 무엇에 관한 것인가
  * 정의 방식
  * 보존·보장하는 것
  * 전형적인 실수
*
  * 자유 출현 vs 묶인 출현
  * 한 항의 잎 하나
  * 뿌리까지의 경로; $`\mathrm{FV}`의 등식(정의 14.1)
  * 없음. 관찰일 뿐이다
  * 연산자 안의 $`\lambda x`가 피연산자 $`x`를 묶게 하는 것
*
  * 알파 동치
  * 두 항 사이의 관계
  * 본체에 없는 변수로의 이름 바꾸기 단계(정의 14.2)
  * 모든 바인딩 선, 크기, $`\mathrm{FV}`(보조정리 14.5)
  * 본체에 이미 있는 이름으로 바꾸는 것($`\lambda y.x\,y\to\lambda x.x\,x`)
*
  * 포획 회피 치환
  * 새 항을 만드는 연산 $`[x\mapsto s]t`
  * 네 등식 + 새 변수 $`z`로의 이름 바꾸기(정의 14.6)
  * $`s`의 자유 출현은 자유로운 채 남음; $`\mathrm{FV}`는 정리 14.10대로
  * 매개변수만 바꾸고 본체의 자유 출현은 바꾸지 않는 것(예 14.8)
:::

# 치환 뒤의 자유 변수
%%%
tag := "ch14-s3"
%%%

예 14.7 전후의 자유 변수를 비교하자. $`\mathrm{FV}(\lambda y.x\,y)=\{x\}`, $`\mathrm{FV}(y)=\{y\}`, $`\mathrm{FV}(\lambda z.y\,z)=\{y\}`이다. 변수 $`x`는 사라지고 삽입된 항의 자유 변수가 들어왔다. 즉 $`\{y\}=(\{x\}\setminus\{x\})\cup\{y\}`이다. 예 14.8도 마찬가지이다. $`x`가 $`t`에서 자유롭지 않으면 아무것도 들어오지 않는다. 예를 들어 $`\mathrm{FV}(y)=\{y\}`인데도 $`[x\mapsto y](\lambda x.x)=\lambda x.x`에는 자유 변수가 없다. 두 상황에서 두 개의 명제를 얻는다.

바꿔 넣을 자유 발생 $`x`가 있는가? 없으면 보조정리 14.9에서 치환 뒤에도 알파 동치까지 같은 항을 얻는 이유를 살핀다. 있으면 정리 14.10에서 사라지는 자유 변수와 새로 들어오는 자유 변수를 추적한다. 두 크기 귀납 모두 이름을 바꾼 본체에서 재귀하는 경우를 다룬다.

*보조정리 14.9 (없는 변수).* 모든 항 $`t,s`와 모든 변수 $`x`에 대해, $`x\notin\mathrm{FV}(t)`이면 $`[x\mapsto s]t=t`이다.

*증명 전략.* 이름을 바꾸면 이름을 바꾼 본체 $`t_1'`에서 치환을 계속한다. 이 본체는 원래 항의 부분항이 아니어서 구조적 귀납법을 적용할 수 없다. 그래서 $`\mathrm{size}(t)`에 대한 귀납을 쓴다. 이는 [3장](chapter-03/index.html#ch03-s1)의 강한 귀납 원리에서 높이 대신 크기를 쓴 것이다. $`x`와 $`s`는 끝까지 고정되어 있으므로, 귀납 성질 안으로 양화사를 옮길 필요가 없다.

*증명.* $`x`와 $`s`를 고정하고 다음 성질을 두자.

$$`Q(t)\coloneqq x\notin\mathrm{FV}(t)\Rightarrow[x\mapsto s]t=t,`

귀납가정은 $`\mathrm{size}(t')<\mathrm{size}(t)`인 모든 $`t'`에 대한 $`Q(t')`이다. $`x\notin\mathrm{FV}(t)`라 가정하자.

1. *변수.* $`t`는 $`x`가 아닌 변수이고, 둘째 등식이 $`t`를 준다.
2. *적용.* $`t=t_1\,t_2`. 그러면 $`x`는 어느 부분에서도 자유롭지 않고, $`Q(t_1)`, $`Q(t_2)`와 넷째 등식이 $`t_1\,t_2`를 준다.
3. *람다 추상, 이름 바꾸기 없음.* $`y\neq x`이고 $`y\notin\mathrm{FV}(s)`인 $`t=\lambda y.t_1`. $`x\notin\mathrm{FV}(t_1)\setminus\{y\}`와 $`x\neq y`에서 $`x\notin\mathrm{FV}(t_1)`을 얻는다. 셋째 등식과 $`Q(t_1)`이 $`\lambda y.t_1`을 준다.
4. *람다 추상, 이름 바꾸기.* 그렇지 않으면 $`y=x`이거나 $`y\in\mathrm{FV}(s)`이고, 치환은 $`y`를 $`s`, $`t_1`, $`x`, $`y`에 대한 새 변수 $`z`로 바꾼다. 첫째 경우에는 $`z\neq x`이므로, 둘째 경우에는 $`z`가 $`s`에 나타나지 않으므로 $`z\neq y`이다. 따라서 보조정리 14.5의 가정, 즉 $`z\neq y`이고 $`z`가 $`t_1`의 어디에도 나타나지 않는다는 조건이 성립한다.
5. 보조정리 14.5에 따라 $`\mathrm{FV}(t_1')\setminus\{z\}=\mathrm{FV}(t_1)\setminus\{y\}=\mathrm{FV}(t)`이고, 이 집합에는 $`x`가 없다. $`z\neq x`이므로 $`x\notin\mathrm{FV}(t_1')`이기도 하다.
6. 보조정리 14.5에서 $`\mathrm{size}(t_1')<\mathrm{size}(t)`도 얻는다. 따라서 $`Q(t_1')`로부터 $`[x\mapsto s](\lambda y.t_1)=\lambda z.t_1'`을 얻고, 이는 $`\lambda y.t_1`과 알파 동치이다. $`\square`

*정리 14.10 (치환 뒤의 자유 변수).* 모든 항 $`t,s`와 모든 변수 $`x`에 대해, $`x\in\mathrm{FV}(t)`이면

$$`\mathrm{FV}([x\mapsto s]t)=(\mathrm{FV}(t)\setminus\{x\})\cup\mathrm{FV}(s).`

*증명 전략.* 보조정리 14.9와 같은 이유로 다시 $`\mathrm{size}(t)`에 대한 귀납을 쓴다. 변수와 적용은 직접 처리한다. 적용 경우에서 $`x`가 없는 부분은 보조정리 14.9로 다룬다. 람다 추상은 두 경우로 나뉜다. 이름 바꾸기가 없으면 집합 계산으로 충분하다. 이름 바꾸기가 있으면 보조정리 14.5가 크기 상한과 자유 변수 정보를 모두 이름 바꾼 본체로 옮겨 준다. $`z`에 붙인 새 변수 조건은 하나도 빠짐없이 쓰인다.

*증명.* $`x`와 $`s`를 고정하고 다음 성질을 두자.

$$`P(t)\coloneqq x\in\mathrm{FV}(t)\Rightarrow\mathrm{FV}([x\mapsto s]t)=(\mathrm{FV}(t)\setminus\{x\})\cup\mathrm{FV}(s),`

귀납가정(IH)은 다음과 같다.

$$`P(t')\quad\text{for every term }t'\text{ with }\mathrm{size}(t')<\mathrm{size}(t).`

$`x\in\mathrm{FV}(t)`라 가정하자.

*변수인 경우.* $`t`가 변수 $`y`이면 $`x\in\{y\}`에서 $`y=x`이다. 첫째 등식이 $`[x\mapsto s]x=s`를 주고, $`\mathrm{FV}(s)=(\{x\}\setminus\{x\})\cup\mathrm{FV}(s)`이다.

*적용인 경우.* $`t=t_1\,t_2`라 하자.

1. $`x\in\mathrm{FV}(t_i)`인 각 부분에 대해, $`t_i`에 대한 IH가 $`\mathrm{FV}([x\mapsto s]t_i)=(\mathrm{FV}(t_i)\setminus\{x\})\cup\mathrm{FV}(s)`를 준다.
2. $`x\notin\mathrm{FV}(t_i)`인 각 부분에 대해, 보조정리 14.9가 $`[x\mapsto s]t_i=t_i`를 주므로 $`\mathrm{FV}([x\mapsto s]t_i)=\mathrm{FV}(t_i)=\mathrm{FV}(t_i)\setminus\{x\}`이다.
3. 적어도 한 부분은 $`x`를 포함하므로 $`\mathrm{FV}(s)`가 적어도 한 번 나타난다. 합집합은 $`(\mathrm{FV}(t_1)\setminus\{x\})\cup(\mathrm{FV}(t_2)\setminus\{x\})\cup\mathrm{FV}(s)=(\mathrm{FV}(t)\setminus\{x\})\cup\mathrm{FV}(s)`이다.

*이름 바꾸기 없는 람다 추상인 경우.* $`t=\lambda y.t_1`이라 하자. $`x\in\mathrm{FV}(t_1)\setminus\{y\}`에서 $`y\neq x`와 $`x\in\mathrm{FV}(t_1)`을 얻는다. 따라서 이름 바꾸기는 $`y\in\mathrm{FV}(s)`일 때, 그리고 오직 그 때에만 일어난다. $`y\notin\mathrm{FV}(s)`라 하자. 셋째 등식, $`t_1`에 대한 IH, $`y\notin\mathrm{FV}(s)`로부터

$$`\begin{aligned}
\mathrm{FV}([x\mapsto s]t)&=\mathrm{FV}([x\mapsto s]t_1)\setminus\{y\}\\
&=((\mathrm{FV}(t_1)\setminus\{x\})\cup\mathrm{FV}(s))\setminus\{y\}\\
&=((\mathrm{FV}(t_1)\setminus\{y\})\setminus\{x\})\cup\mathrm{FV}(s)=(\mathrm{FV}(t)\setminus\{x\})\cup\mathrm{FV}(s).
\end{aligned}`

*이름 바꾸기 있는 람다 추상인 경우.* $`t=\lambda y.t_1`이고 $`y\in\mathrm{FV}(s)`라 하자. 앞에서처럼 $`y\neq x`이고 $`x\in\mathrm{FV}(t_1)`이다. 주 예에서 증명은 세 목표를 거친다.

*표 14.B (예 14.7의 이름 바꾸기 경우에서의 세 목표).*

:::table +header
*
  * 목표
  * 근거
*
  * $`\mathrm{FV}([x\mapsto y](\lambda y.x\,y))=(\{x\}\setminus\{x\})\cup\{y\}`
  * 1단계, 명제
*
  * $`\mathrm{FV}([x\mapsto y](x\,z))\setminus\{z\}=\{y\}`
  * 2단계: $`y`를 $`z`로 바꿈($`z`는 새 변수, $`z\neq y`)
*
  * $`((\{x,z\}\setminus\{x\})\cup\{y\})\setminus\{z\}=\{y\}`
  * 5–6단계: 이름 바꾼 본체 $`x\,z`에 IH, 이어서 $`z\notin\mathrm{FV}(y)`
:::

일반적인 단계는 다음과 같다.

1. $`\mathrm{FV}([x\mapsto s](\lambda y.t_1))=(\mathrm{FV}(\lambda y.t_1)\setminus\{x\})\cup\mathrm{FV}(s)`를 보여야 한다.
2. $`s`, $`t_1`, $`x`, $`y`에 대한 새 변수 $`z`를 고르고, $`t_1'`을 $`t_1`에서 $`y`의 자유 출현을 $`z`로 바꾼 항이라 하자. $`y\in\mathrm{FV}(s)`이고 $`z`는 $`s`에 나타나지 않으므로 $`z\neq y`이다. 정의 14.6이 $`[x\mapsto s](\lambda y.t_1)=\lambda z.[x\mapsto s]t_1'`을 주므로, 1단계의 좌변은 $`\mathrm{FV}([x\mapsto s]t_1')\setminus\{z\}`이다.
3. $`t_1`, $`y`, $`z`에 보조정리 14.5를 적용하자. $`\mathrm{size}(t_1')=\mathrm{size}(t_1)`와 $`\mathrm{FV}(t_1')\setminus\{z\}=\mathrm{FV}(t_1)\setminus\{y\}`를 얻는다.
4. 3단계에 따라 $`x\in\mathrm{FV}(t_1)\setminus\{y\}=\mathrm{FV}(t_1')\setminus\{z\}`이다. 따라서 $`x\in\mathrm{FV}(t_1')`이다.
5. 3단계에 따라 $`\mathrm{size}(t_1')<\mathrm{size}(t)`이다. $`t_1'`에 대한 IH와 4단계에서 $`\mathrm{FV}([x\mapsto s]t_1')=(\mathrm{FV}(t_1')\setminus\{x\})\cup\mathrm{FV}(s)`를 얻는다.
6. 5단계의 양변에서 $`z`를 제거하자. 합집합에서 $`z`를 제거하면 각 부분에서 제거되고, $`x`와 $`z`의 제거는 순서를 바꿀 수 있다. $`z\notin\mathrm{FV}(s)`이므로 $`z`를 제거해도 $`\mathrm{FV}(s)`는 바뀌지 않는다. 따라서 $`\mathrm{FV}([x\mapsto s]t_1')\setminus\{z\}=((\mathrm{FV}(t_1')\setminus\{z\})\setminus\{x\})\cup\mathrm{FV}(s)`이다.
7. 3단계에 따라 6단계의 우변은 $`((\mathrm{FV}(t_1)\setminus\{y\})\setminus\{x\})\cup\mathrm{FV}(s)=(\mathrm{FV}(\lambda y.t_1)\setminus\{x\})\cup\mathrm{FV}(s)`이다. 2단계에 따라 6단계의 좌변은 1단계의 좌변이다.

$`z`에 붙인 조건은 모두 쓰인다. $`z\neq x`와 $`z\notin\mathrm{FV}(s)`는 2단계에서 셋째 등식을 적용할 수 있게 하고, $`z\notin\mathrm{FV}(s)`는 6단계에서 다시 쓰인다. $`z\neq y`와 $`z`가 $`t_1`의 어디에도 나타나지 않는다는 조건은 3단계에서 보조정리 14.5의 가정이다. 이로써 귀납이 끝나며, 모든 $`t`에 대한 $`P(t)`가 바로 정리 14.10이다. $`\square`

*정의 14.11 (닫힌 항).* $`\mathrm{FV}(t)=\varnothing`이면 항 $`t`를 *닫힌 항*이라 한다. 14.1절은 $`\mathrm{FV}(t)`를 계산하는 두 방법, 곧 정의 14.1의 등식과 경로 규칙을 제공한다. 예를 들어 $`\lambda x.x`는 닫힌 항이고 $`(\lambda x.x)\,x`는 닫힌 항이 아니다.

*따름정리 14.12 (닫힌 항).* 모든 항 $`t,s`와 모든 변수 $`x`에 대해 $`\mathrm{FV}([x\mapsto s]t)\subseteq(\mathrm{FV}(t)\setminus\{x\})\cup\mathrm{FV}(s)`이다. 특히 $`\lambda x.t`와 $`s`가 닫힌 항이면 $`[x\mapsto s]t`도 닫힌 항이다.

*증명.*

1. $`x\in\mathrm{FV}(t)`이면 정리 14.10이 등식을 준다.
2. 그렇지 않으면 보조정리 14.9가 $`\mathrm{FV}([x\mapsto s]t)=\mathrm{FV}(t)=\mathrm{FV}(t)\setminus\{x\}`를 준다.
3. 둘째 주장에 대해서는 $`\mathrm{FV}(t)\setminus\{x\}=\mathrm{FV}(\lambda x.t)=\varnothing`이고 $`\mathrm{FV}(s)=\varnothing`이다. $`\square`

# 범위, 반례, 그리고 15–16장으로의 다리
%%%
tag := "ch14-s4"
%%%

*따름정리의 쓰임.* [15장](chapter-15/index.html)부터 쓰는 [C.1](lambda-card/index.html#lambda-c1)의 규칙 E-AppAbs는 $`(\lambda x.t_{12})\,v_2`를 $`[x\mapsto v_2]t_{12}`로 보낸다. $`(\lambda x.t_{12})\,v_2`가 닫힌 항이면 $`\lambda x.t_{12}`와 $`v_2`도 닫힌 항이다. 따름정리 14.12에 따라 이 한 걸음의 결과도 닫힌 항이다. [17–19장](chapter-17/index.html)은 닫힌 프로그램을 평가할 때마다 이 사실을 말없이 쓴다.

*정리 14.10이 말하지 않는 것.* 이 정리는 자유 변수의 _집합_에 대해서만 말한다. 각 출현이 올바른 람다 추상에 묶여 있다고는 말하지 않는다. 예 14.8의 점검이 반례이다. 잘못된 항 $`\lambda w.y\,(\lambda x.y)`는 정리가 예측하는 집합 $`\{y\}`를 정확히 가지지만 틀린 항이다. 바인딩 자체에 대한 정확성 명제를 세우려면 바인딩 선(알파 동치)이나 이름 없는 표현이 필요하다.

*가정을 빼면.* $`x\in\mathrm{FV}(t)`가 없으면 등식은 성립하지 않는다. 서로 다른 $`x,y,z`에 대해 $`[x\mapsto y]z=z`의 자유 변수는 $`\{z,y\}`가 아니라 $`\{z\}`이다(연습문제 14.3). 따름정리 14.12의 포함 관계만 살아남는다.

*새 변수 조건을 빼면.* 새 매개변수 $`z`가 $`\mathrm{FV}(s)`에 들어가도록 허용하면 포획이 되살아나고(연습문제 14.4), 이름 바꾸기 경우의 6단계가 무너진다.

*다리.* 치환은 구문 트리 위의 연산이므로 바인딩과 포획을 다루어야 하고, $`s`를 모든 자유 위치에 복사한다. [15장](chapter-15/index.html)은 치환으로 값 호출과 이름 호출 평가를 정의하고 발산하는 항 $`\Omega`를 만난다. [16장](chapter-16/index.html)은 인터프리터가 정말로 항을 복사해야 하는지 묻는다. 거기서 *환경*은 이름을 값에 대응시키고, *클로저*는 람다 추상을 그것이 정의된 환경과 짝짓는다. 예를 들어 $`x`를 항등 함수에 대응시키는 환경에서 $`\lambda y.x`를 평가하고, 나중에 호출자가 $`x`를 다르게 묶는 곳에서 그 클로저를 호출해 보자. 저장된 환경은 여전히 “항등 함수”라고 답한다. 이는 치환이 호출 전에 $`\lambda y.(\lambda z.z)`를 만들어 냈을 결과와 정확히 같다. [16장](chapter-16/index.html)은 치환 모델과 CEK 기계 사이의 이 대응을 정밀하게 만든다.

# 연습문제
%%%
tag := "ch14-s5"
number := false
%%%

*14.1.* $`[x\mapsto y](\lambda y.(\lambda y.y)\,x)`를 계산하고 결과에서 자유 출현을 표시하라. 결과를 정리 14.10과 대조하라. 바깥 매개변수는 본체에 자유 출현이 없다. 그런데도 왜 이름을 바꾸어야 하는가?

*14.2.* 모든 $`s`에 대해 $`[x\mapsto s]`가 $`x`의 두 출현 가운데 하나만 바꾸는 항을 제시하라.

*14.3.* 가정 $`x\in\mathrm{FV}(t)`를 빼도 정리 14.10의 등식이 모든 $`t`에 대해 성립하겠는가? 반례를 들고, 증명에서 이 가정을 쓰는 경우들을 찾아라.

*14.4.* $`t=\lambda y.x\,y`, $`s=y\,z`라 하자. _이 연습문제에서만_ $`z\in\mathrm{FV}(s)`임에도 $`y`를 $`z`로 바꾸고, 셋째 등식의 측면 조건 $`y\notin\mathrm{FV}(s)`를 무시한 채 이름 바꾼 바인더 아래로 치환을 밀어 넣어라. 계산하기 전에 어떤 등식의 어떤 조건을 무시하는지 적어라. 그다음 결과를 계산하고, 그 자유 변수를 정리 14.10과 비교하고, 이름 바꾸기 경우에서 $`z\notin\mathrm{FV}(s)`를 쓰는 단계를 들어라.

*14.5.* $`\lambda a.\lambda b.a\,b`, $`\lambda b.\lambda a.b\,a`, $`\lambda a.\lambda b.b\,a` 가운데 어느 것들이 알파 동치인가? 이름 바꾸기를 제시하거나, 존재하지 않는 이유를 설명하라.

*14.6.* $`t=\lambda y.(x\,y)\,(\lambda y.x)`, $`s=y`라 하자. $`t`의 바인딩 선을 그려라. $`[x\mapsto y]t`를 단계별로 계산하되, 모든 이름 바꾸기와 고른 새 이름을 적어라. 결과의 바인딩 선을 그리고, 그 $`\mathrm{FV}`를 정리 14.10과 비교하라.

*14.7.* $`\lambda x.x`, $`(\lambda x.x)\,x`, $`\lambda x.\lambda y.y\,z`가 닫힌 항인지 판정하라. 따름정리 14.12의 가정을 두 개의 집합 등식으로 다시 써라.

*심화 문제.* $`x,y,z`가 서로 다를 때 $`p=\lambda z.(x\,z)\,y`라 하자. $`[y\mapsto z]([x\mapsto y]p)`와 $`[x\mapsto y]([y\mapsto z]p)`를 계산하라. 각 치환 뒤의 자유 변수를 나열하고, 두 최종 항이 알파 동치인지 판정하라.

::::proofExercise
$`y\in\mathrm{FV}(s)`일 때 $`t=\lambda y.t_1`에 대해 정리 14.10을 증명하라. 새 이름을 고르고, 그것이 $`y`와 다른 이유를 설명하고, 이름 바꾼 본체에 귀납가정을 적용할 수 있는 근거를 대라.

:::disclosure
증명 개요

$`x`와 $`s`를 고정하고, 본문 증명의 $`P(t)`로 $`\mathrm{size}(t)`에 대한 귀납을 한다. 여기서 $`y\neq x`이고 $`x\in\mathrm{FV}(t_1)`이다. $`s,t_1,x,y`에 대한 새 변수 $`z`를 고른다. $`y\in\mathrm{FV}(s)`이고 $`z`는 $`s`에 나타나지 않으므로 $`z\neq y`이다. 보조정리 14.5가 크기가 같음을 주므로 귀납가정을 $`t_1'`에 적용할 수 있고, 같은 보조정리로 $`x`를 $`\mathrm{FV}(t_1')`로 옮긴다. $`z\notin\mathrm{FV}(s)`를 써서 $`z`를 제거한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch14-s6"
number := false
%%%

*정의 · 10분.* $`\lambda y.x\,(\lambda x.y)`의 구문 트리와 바인딩 선을 그려라. 자유 변수를 정의 14.1과 경로 규칙으로 각각 계산해 비교하라. 표 14.A를 기억에 의지해 채워 보라.

*공동 증명 · 30분.* 한 사람은 $`\lambda y.x\,y`에서 $`x`를 글자 그대로 $`y`로 바꾸고, 다른 사람은 정의 14.6을 적용한다. 자유 변수를 비교하라. 이어서 정리 14.10의 이름 바꾸기 경우(1–7단계)를, 먼저 주 예의 표 14.B로, 그다음 일반적으로 증명하라. 각 단계마다 $`z`에 대한 어느 가정을 쓰는지 말하라. _칠판 핵심:_ 이름 바꾸기 경우만 다룬다. 변수, 적용, 이름 바꾸기 없는 경우는 독학 읽기로 지정한다.

*증명 검토 · 20분.* 연습문제 14.4의 잘못된 선택으로 이름 바꾸기 경우를 다시 하고 실패하는 단계를 찾아라. 연습문제 14.1을 서로 다른 두 새 변수로 풀고 결과가 알파 동치인지 확인하라. 점검 쌍을 토론하라. 정리 14.10은 왜 이 쌍을 가려내지 못하는가?

*진행자 힌트.* 이름을 바꾸기 전에 바인딩 선부터 그리게 하라. 선은 같은 매개변수를 가진 더 가까운 람다 추상을 건너뛸 수 없다. 이름을 바꾼 뒤에도 모든 선은 전과 같은 람다 추상에서 끝나야 한다. $`y=x`인 경우와 $`y\in\mathrm{FV}(s)`인 경우 각각에서 $`z\neq y`인 이유를 한 문장으로 말해 보게 하라.

# 해답과 더 읽을거리
%%%
tag := "ch14-s7"
number := false
%%%

*14.1.* $`\lambda z.(\lambda y.y)\,y`. $`y\in\mathrm{FV}(y)`이므로 바깥 매개변수를 새 변수 $`z`로 바꾼다. 본체에 자유로운 $`y`가 없으므로 이름 바꾼 본체는 그대로이다. 보조정리 14.9가 $`[x\mapsto y](\lambda y.y)=\lambda y.y`를 준다. 마지막 $`y`가 유일한 자유 출현이고, $`\{y\}=(\{x\}\setminus\{x\})\cup\{y\}`이다. 이름을 바꾸지 않으면 결과 $`\lambda y.(\lambda y.y)\,y`가 삽입된 $`y`를 포획해 닫힌 항이 된다.

*14.2.* $`x\,(\lambda x.x)`: $`[x\mapsto s]`는 $`s\,(\lambda x.x)`를 준다.

*14.3.* 아니다. $`t=z`, $`s=y`이면 좌변은 $`\{z\}`, 우변은 $`\{z,y\}`이다. 변수 경우는 이 가정으로 $`y=x`를 끌어내고, 적용 경우는 어떤 부분이 $`\mathrm{FV}(s)`를 보탠다는 것을 알기 위해, 두 람다 추상 경우는 $`y\neq x`와 $`x\in\mathrm{FV}(t_1)`을 얻기 위해 이 가정을 쓴다.

*14.4.* (새 매개변수 $`z`에 적용한) 셋째 등식의 조건 $`y\notin\mathrm{FV}(s)`를 무시한다. 이름 바꾸기로 $`\lambda z.x\,z`, 이어서 $`\lambda z.(y\,z)\,z`를 얻고, $`\mathrm{FV}=\{y\}`이다. 정리 14.10은 $`\{y,z\}`를 예측한다. $`s`의 $`z`가 포획된 것이다. 2단계가 실패하고(셋째 등식을 적용할 수 없음), 6단계가 실패한다($`z`를 제거하면 $`\mathrm{FV}(s)`가 $`\{y,z\}`에서 $`\{y\}`로 바뀜). 새 변수 $`w`를 쓰면 $`\lambda w.(y\,z)\,w`를 얻는다.

*14.5.* 앞의 두 항: $`\lambda a.\lambda b.a\,b\to\lambda c.\lambda b.c\,b\to\lambda c.\lambda a.c\,a\to\lambda b.\lambda a.b\,a`. 셋째 항에서는 연산자가 안쪽 람다 추상을 가리킨다. 이름 바꾸기는 바인딩 선을 보존하므로 동치가 아니다. 세 항은 모두 닫힌 항이므로 $`\mathrm{FV}`로는 구별할 수 없다.

*14.6.* $`y\in\mathrm{FV}(s)`이므로 바깥 $`y`를 새 변수 $`w`로 바꾼다. 본체 $`(x\,y)\,(\lambda y.x)`에서 자유로운 것은 첫째 $`y`뿐이므로(안쪽 $`\lambda y`는 자기 매개변수를 묶는다), 이름 바꾼 본체는 $`(x\,w)\,(\lambda y.x)`이다. 왼쪽 부분에 $`[x\mapsto y]`를 적용하면 $`y\,w`가 된다. 오른쪽 부분 $`\lambda y.x`에서도 다시 $`y\in\mathrm{FV}(s)`이므로 안쪽 매개변수를 새 변수 $`v`로 바꾸면(본체 $`x`에는 자유로운 $`y`가 없다) $`\lambda v.[x\mapsto y]x=\lambda v.y`를 얻는다. 결과는 $`\lambda w.(y\,w)\,(\lambda v.y)`, $`\mathrm{FV}=\{y\}`로 정리 14.10의 예측과 같다.

*14.7.* 닫힌 항; 닫힌 항이 아님($`\{x\}`); 닫힌 항이 아님($`\{z\}`). 가정: $`\mathrm{FV}(t)\setminus\{x\}=\varnothing`이고 $`\mathrm{FV}(s)=\varnothing`.

*심화 문제.* 첫째 순서: $`[x\mapsto y]p=\lambda z.(y\,z)\,y`, 이어서 $`z\to w`로 이름을 바꾸어 $`\lambda w.(z\,w)\,z`, $`\mathrm{FV}=\{z\}`. 둘째 순서: $`[y\mapsto z]p=\lambda w.(x\,w)\,z`, 이어서 $`\lambda w.(y\,w)\,z`, $`\mathrm{FV}=\{y,z\}`. 자유 변수가 다르므로 알파 동치가 아니다(보조정리 14.5).

*더 읽을거리 · 치환의 순서.* 바인더가 없어도 $`[y\mapsto z]([x\mapsto y]x)=z`이지만 $`[x\mapsto y]([y\mapsto z]x)=y`이다. 바인더가 있으면 나중 치환이 앞선 치환이 삽입한 내용에도 작용할 수 있고, 이름 바꾸기는 각 람다 추상이 그 내용을 포획하지 못하게 한다.

*더 읽을거리 · 알파 동치 판정과 이름 없는 항.* 두 트리를 나란히 순회한다. 생성자가 일치해야 하고, 묶인 출현은 서로 대응하는 람다 추상을 가리켜야 하며, 자유 이름은 같아야 한다. 이름 없는(de Bruijn) 표현에서는 알파 동치인 항이 글자 그대로 같아지므로 치환이 이름을 바꿀 일이 없다. TAPL 6장을 보라.

*더 읽을거리 · 출처.* TAPL §5.3; 술어 논리의 양화사에 대해서는 Reynolds, _Theories of Programming Languages_, §1.4. [Pierce.](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) [Reynolds.](https://www.cs.cmu.edu/~jcr/tpl-toc.html)

# 출처와 형식화
%%%
tag := "ch14-notes"
number := false
%%%

항, 자유 변수, 포획 회피 치환은 [C.1](lambda-card/index.html#lambda-c1)에 기록한 대로 Pierce, _Types and Programming Languages_(TAPL) §5.3의 것이다. TAPL은 관례에 따라 알파 동치인 항을 서로 바꾸어 쓸 수 있는 것으로 다룬다. [원전 절](lambda-card/index.html#lambda-sources)

* *보조정리 14.5 (이름 바꾸기).* 자체 진술. 종이 증명만 ([§14.1](chapter-14/index.html#ch14-s1)).
* *보조정리 14.9 (없는 변수).* 자체 진술. 종이 증명만 ([§14.3](chapter-14/index.html#ch14-s3)).
* *정리 14.10 (치환 뒤의 자유 변수).* 자체 진술. 종이 증명만 ([§14.3](chapter-14/index.html#ch14-s3)).
* *따름정리 14.12 (닫힌 항).* 자체 진술. 종이 증명만 ([§14.3](chapter-14/index.html#ch14-s3)).

형식화 현황: 2부에는 이미 `PLBook/Lambda/` 아래에 `sorry` 없이 빌드되는 여섯 개의 Lean 4 모듈([`CEK.lean`](lean/CEK.html), [`ArithSafety.lean`](lean/ArithSafety.html), [`STLC.lean`](lean/STLC.html), [`Unify.lean`](lean/Unify.html), [`Subtyping.lean`](lean/Subtyping.html), [`Safety.lean`](lean/Safety.html))이 구축되어 있으며, 이 가운데 바인딩을 모델링하는 모듈들은 이름 있는 포획 회피 치환 대신 환경이나 de Bruijn 인덱스를 사용한다. 따라서 위 14장의 이름 있는 변수 관련 네 결과는 종이 증명만으로 남고 Lean 4 형식화 카드는 두지 않는다.
