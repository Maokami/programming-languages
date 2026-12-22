-- English SHA-256: 60402fea298a0133de2f7cf2ec01c0b042291b3b2dec134d6dae887763833600
-- Terminology SHA-256: 193b9421720d15b9aba27cf13e40a76ecfdd23795288b9e1e0698e4821a6d865

import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "상수 전파" =>
%%%
tag := "app-a5"
file := "appendix-a5"
number := false
%%%

:::chapterGuide
*이 부록에서.* 부록 A · IMP 정적 분석 보존 트랙(A.4–A.7)이다. [13장 §13.5](chapter-13/index.html#ch13-s5)에 요약되어 있다.

*선수 지식.* [부록 A.4](appendix-a4/index.html)와 [6장](chapter-06/index.html).

*이어지는 내용.* [부록 A.6–A.7](appendix-a6/index.html)은 역방향 생존 분석과 죽은 대입 제거로 넘어간다. 추가로 검증된 최적화는 `lean4-compiler-verification`을 참고하라.
:::

조건문의 두 가지 모두 $`x`에 4를 넣는다. 따라서 컴파일러는 조건문 뒤의 `z := x + 3`을 `z := 7`로 바꾼다. 두 가지는 $`y`에 서로 다른 값을 넣는다. 따라서 같은 위치에서 $`y`를 읽는 부분은 상수로 바꿀 수 없다. 부록 A.4는 조건문 뒤에서 어떤 사실이 알려지는지 설명한다. 뒤따르는 부분에 도달하는 모든 상태는 추상 상태 $`\{x\mapsto4\}`가 기술한다. 이 부록은 이 변환을 정의하고 그것이 안전함을 증명한다. 종료하는 모든 실행에서 변환된 프로그램은 원래 프로그램과 같은 최종 상태에서 끝난다.

# A.5.1 알려진 상수로 식 다시 쓰기
%%%
tag := "app-a5-s1"
number := false
%%%

변수 읽기를 그 지점에서 알려진 상수로 바꾸는 것이 *상수 전파*다. 여기서 이는 *프로그램 변환*이다. 곧 프로그램 텍스트를 입력으로 받아 새 프로그램 텍스트를 만들어 낸다. 추상 상태 $`A=\{x\mapsto4\}`를 보자. $`\sigma\in\gamma(A)`인 모든 상태는 $`\sigma(x)=4`를 만족한다. 그런 상태에서 `x + 3`과 `7`은 같은 값을 가지며, `y + x`와 `y + 4`도 마찬가지다. $`x` 읽기를 리터럴 4로 바꾸는 것이 *상수 전파*다. 컴파일 시점에 $`4+3`을 계산하는 것은 *상수 접기*다. $`A`에는 $`y`에 대한 항목이 없으므로 $`y` 읽기는 그대로 남는다. 항목이 없다는 것은 값이 0이라는 뜻이 아니라 알 수 없다는 뜻이다. `y + x`를 `4`로 바꾸면 $`\sigma(y)\neq0`인 $`\gamma(A)`의 모든 상태에서 그 값이 달라진다.

접기는 식을 만들면서 동시에 단순화하는 함수로 수행한다. 예를 들어 $`3\mathbin{\hat+}4`는 리터럴 7인 반면 $`y\mathbin{\hat+}4`는 합 $`y+4`이다.

*정의 A.5.1 (단순화 생성자).* 여섯 함수가 부분들로부터 식이나 가드를 만든다. $`e_1\mathbin{\hat+}e_2`, $`e_1\mathbin{\hat-}e_2`, $`e_1\mathbin{\hat=}e_2`, $`e_1\mathbin{\hat\le}e_2`, $`\hat\neg\,b`, $`b_1\mathbin{\hat\land}b_2`가 그것이다. 단순화 등식이 적용되지 않는 한 각 함수는 인자에 A.1 또는 A.4의 일반 생성자를 적용한 결과를 돌려준다. 리터럴 $`n_1,n_2`에 대해 $`n_1\mathbin{\hat+}n_2`와 $`n_1\mathbin{\hat-}n_2`는 각각 값 $`n_1+n_2`와 $`n_1-n_2`를 갖는 리터럴이다. 비교 $`n_1\mathbin{\hat=}n_2`는 $`n_1=n_2`이면 가드 $`\mathsf{true}`, 아니면 $`\mathsf{false}`이며 $`n_1\mathbin{\hat\le}n_2`도 마찬가지다. 나아가 $`\hat\neg\,\mathsf{true}=\mathsf{false}`, $`\hat\neg\,\mathsf{false}=\mathsf{true}`, $`\hat\neg\,\neg b=b`, $`\mathsf{true}\mathbin{\hat\land}b=b\mathbin{\hat\land}\mathsf{true}=b`, $`\mathsf{false}\mathbin{\hat\land}b=b\mathbin{\hat\land}\mathsf{false}=\mathsf{false}`이다. 산술 생성자는 더해진 0을 없애고 리터럴을 다시 묶기도 한다. 예컨대 $`e\mathbin{\hat+}0=e`이고 $`(x+1)\mathbin{\hat-}(y+1)=x-y`이다. 이러한 함수를 *단순화 생성자*라 한다. 전체 등식은 해답과 더 읽을거리에 정리해 두었다. 아래의 증명들은 보조정리 A.5.1만 사용한다.

*보조정리 A.5.1 (단순화 생성자는 값을 보존한다).* 모든 상태 $`\sigma`, 모든 식 $`e_1,e_2`, 모든 가드 $`b,b_1,b_2`에 대해,

$$`\begin{aligned}
\mathrm{eval}(e_1\mathbin{\hat+}e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma), & \mathrm{eval}(e_1\mathbin{\hat-}e_2,\sigma)&=\mathrm{eval}(e_1,\sigma)-\mathrm{eval}(e_2,\sigma),\\
B(e_1\mathbin{\hat=}e_2,\sigma)&=B(e_1=e_2,\sigma), & B(e_1\mathbin{\hat\le}e_2,\sigma)&=B(e_1\le e_2,\sigma),\\
B(\hat\neg\,b,\sigma)&=B(\neg b,\sigma), & B(b_1\mathbin{\hat\land}b_2,\sigma)&=B(b_1\land b_2,\sigma).
\end{aligned}`

*증명.* 좌변을 정의하는 등식에 따라 경우를 나눈다. 일반 생성자는 A.3 또는 A.4에 의해 우변을 준다. 각 단순화 등식은 모든 상태에서 같은 값을 갖는 항으로 바꾼다. 다시 묶기는 정수 덧셈의 결합법칙과 교환법칙을 사용한다. $`\square`

*정의 A.5.2 (식과 가드에서의 상수 전파).* 추상 상태 $`A`에 대해 $`\mathrm{cp}(A,e)`와 $`\mathrm{cp}(A,b)`를 구조적 재귀로 정의한다.

$$`\begin{aligned}
\mathrm{cp}(A,n)&=n, & \mathrm{cp}(A,x)&=n\ \text{ if } A \text{ has the entry } x\mapsto n,\quad \mathrm{cp}(A,x)=x\ \text{ if } A \text{ has no entry for } x,\\
\mathrm{cp}(A,e_1+e_2)&=\mathrm{cp}(A,e_1)\mathbin{\hat+}\mathrm{cp}(A,e_2), & \mathrm{cp}(A,e_1-e_2)&=\mathrm{cp}(A,e_1)\mathbin{\hat-}\mathrm{cp}(A,e_2),\\
\mathrm{cp}(A,\mathsf{true})&=\mathsf{true}, & \mathrm{cp}(A,\mathsf{false})&=\mathsf{false},\\
\mathrm{cp}(A,e_1=e_2)&=\mathrm{cp}(A,e_1)\mathbin{\hat=}\mathrm{cp}(A,e_2), & \mathrm{cp}(A,e_1\le e_2)&=\mathrm{cp}(A,e_1)\mathbin{\hat\le}\mathrm{cp}(A,e_2),\\
\mathrm{cp}(A,\neg b)&=\hat\neg\,\mathrm{cp}(A,b), & \mathrm{cp}(A,b_1\land b_2)&=\mathrm{cp}(A,b_1)\mathbin{\hat\land}\mathrm{cp}(A,b_2).
\end{aligned}`

$`A=\{x\mapsto4\}`일 때 이는 $`\mathrm{cp}(A,x+3)=4\mathbin{\hat+}3=7`과 $`\mathrm{cp}(A,y+x)=y\mathbin{\hat+}4=y+4`를 준다. 가드에서는 $`\mathrm{cp}(A,x\le5)=4\mathbin{\hat\le}5=\mathsf{true}`이다. $`A` 대신 $`\{\}`을 쓰면 어떤 변수도 바뀌지 않으며, 단순화 생성자만 식을 바꾼다.

*보조정리 A.5.2 (전파는 값을 보존한다).* 모든 추상 상태 $`A`와 모든 상태 $`\sigma\in\gamma(A)`에 대해, 모든 식 $`e`에서 $`\mathrm{eval}(\mathrm{cp}(A,e),\sigma)=\mathrm{eval}(e,\sigma)`이고 모든 가드 $`b`에서 $`B(\mathrm{cp}(A,b),\sigma)=B(b,\sigma)`이다.

*증명.* $`A`와 $`\sigma\in\gamma(A)`를 고정한다. $`Q(e)\coloneqq\mathrm{eval}(\mathrm{cp}(A,e),\sigma)=\mathrm{eval}(e,\sigma)`를 두고 $`e`에 대한 구조적 귀납법을 쓴다. 리터럴에서는 $`\mathrm{cp}(A,n)=n`이다. $`A`에 항목 $`x\mapsto n`이 있는 변수 $`x`에서는 $`\sigma`가 $`A`의 모든 항목을 만족하므로 $`\mathrm{eval}(n,\sigma)=n=\sigma(x)`이다. 항목이 없는 변수에서는 $`\mathrm{cp}(A,x)=x`이다. 합의 경우 귀납가정은 $`Q(e_1)`과 $`Q(e_2)`이며, 다음이 성립한다.

$$`\begin{aligned}
\mathrm{eval}(\mathrm{cp}(A,e_1+e_2),\sigma)&=\mathrm{eval}(\mathrm{cp}(A,e_1)\mathbin{\hat+}\mathrm{cp}(A,e_2),\sigma) && \text{Definition A.5.2}\\
&=\mathrm{eval}(\mathrm{cp}(A,e_1),\sigma)+\mathrm{eval}(\mathrm{cp}(A,e_2),\sigma) && \text{Lemma A.5.1}\\
&=\mathrm{eval}(e_1,\sigma)+\mathrm{eval}(e_2,\sigma)=\mathrm{eval}(e_1+e_2,\sigma) && Q(e_1),\ Q(e_2),\ \text{A.3}.
\end{aligned}`

차도 같은 방식으로 다룬다. 가드에 대해서는 $`Q'(b)\coloneqq B(\mathrm{cp}(A,b),\sigma)=B(b,\sigma)`를 두고 $`b`에 대한 구조적 귀납법을 쓴다. 상수는 바뀌지 않는다. 비교식은 보조정리 A.5.1과 식에 대한 부분을 쓴다. 부정과 논리곱은 보조정리 A.5.1과 피연산자에 대한 귀납가정을 쓴다. $`\square`

# A.5.2 명령 다시 쓰기
%%%
tag := "app-a5-s2"
number := false
%%%

$`\{\}`에서 시작해 `x := 4; if x = 4 then y := 1 else y := 2`를 보자. 부록 A.4의 전이는 $`f^{\sharp}_{x:=4}(\{\})=\{x\mapsto4\}`를 주므로 조건문의 가드는 $`4\mathbin{\hat=}4=\mathsf{true}`가 된다. 가드가 상수 $`\mathsf{true}`인 조건문은 첫 번째 가지로 바꿀 수 있다. 결과는 `x := 4; y := 1`이다. 조건문과 반복문에 대해 두 개의 단순화 생성자가 더 이 일을 한다.

*정의 A.5.3 (명령에서의 상수 전파).* 가드 $`b`와 명령 $`c,d`에 대해,

$$`\widehat{\mathsf{if}}(b,c,d)=\begin{cases}c&\text{if } b \text{ is } \mathsf{true},\\ d&\text{if } b \text{ is } \mathsf{false},\\ \mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d&\text{otherwise,}\end{cases}\qquad
\widehat{\mathsf{while}}(b,c)=\begin{cases}\mathsf{skip}&\text{if } b \text{ is } \mathsf{false},\\ \mathsf{while}\ b\ \mathsf{do}\ c&\text{otherwise.}\end{cases}`

여기서 “$`b`가 $`\mathsf{true}`이다”는 $`b`가 단순히 값이 참인 가드가 아니라 상수 가드 그 자체임을 뜻한다. 추상 상태 $`A`에 대해 $`\mathrm{cp}(A,c)`를 구조적 재귀로 정의한다.

$$`\begin{aligned}
\mathrm{cp}(A,\mathsf{skip})&=\mathsf{skip}\\
\mathrm{cp}(A,x:=e)&=(x:=\mathrm{cp}(A,e))\\
\mathrm{cp}(A,c_1;c_2)&=\mathrm{cp}(A,c_1);\mathrm{cp}(f^{\sharp}_{c_1}(A),c_2)\\
\mathrm{cp}(A,\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2)&=\widehat{\mathsf{if}}(\mathrm{cp}(A,b),\mathrm{cp}(A,c_1),\mathrm{cp}(A,c_2))\\
\mathrm{cp}(A,\mathsf{while}\ b\ \mathsf{do}\ c_1)&=\widehat{\mathsf{while}}(\mathrm{cp}(X,b),\mathrm{cp}(X,c_1))\quad\text{where } X=f^{\sharp}_{\mathsf{while}\ b\ \mathsf{do}\ c_1}(A).
\end{aligned}`

순차 명령의 두 번째 명령은 첫 번째 명령 뒤의 추상 상태로 다시 쓴다. 조건문의 두 가지는 조건문 앞의 추상 상태로 다시 쓴다. 반복문의 가드와 본체는 진입 시점의 상태가 아니라 반복문 전체에 대한 부록 A.4의 전이 결과 $`X`로 다시 쓴다. [부록 A.4 §A.4.2](appendix-a4/index.html#app-a4-s2)의 진입·보존 포함 관계와 본체에 대한 정리 A.4.8에 의해, $`X`는 $`\gamma(A)`에서 시작하는 실행이 가드를 검사할 때마다 그 시점의 상태를 기술한다. 이 $`X`를 *루프 머리 추상 상태*라 부른다.

*보조정리 A.5.3 (단순화한 조건문과 반복문의 실행).* 모든 가드 $`b`, 모든 명령 $`c,d`, 모든 상태 $`\sigma,\sigma_1,\sigma'`에 대해 다음이 성립한다.

* (a) $`B(b,\sigma)=\mathsf{true}`이면 $`k`를 $`c`, 그렇지 않으면 $`d`라 하자. $`\sigma\vdash k\Downarrow\sigma'`이면 $`\sigma\vdash\widehat{\mathsf{if}}(b,c,d)\Downarrow\sigma'`이다.
* (b) $`B(b,\sigma)=\mathsf{false}`이면 $`\sigma\vdash\widehat{\mathsf{while}}(b,c)\Downarrow\sigma`이다.
* (c) $`B(b,\sigma)=\mathsf{true}`, $`\sigma\vdash c\Downarrow\sigma_1`, $`\sigma_1\vdash\widehat{\mathsf{while}}(b,c)\Downarrow\sigma'`이면 $`\sigma\vdash\widehat{\mathsf{while}}(b,c)\Downarrow\sigma'`이다.

*증명.* (a) $`b`가 $`\mathsf{true}`이면 $`B(b,\sigma)=\mathsf{true}`이므로 $`k=c=\widehat{\mathsf{if}}(b,c,d)`이다. $`\mathsf{false}`의 경우는 대칭이다. 그 밖의 경우에는 $`\widehat{\mathsf{if}}(b,c,d)`가 일반 조건문이므로 A.5의 조건문 규칙이 적용된다. (b) $`b`가 $`\mathsf{false}`이면 skip 규칙이 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`를 준다. 그 밖의 경우에는 일반 반복문에 반복문 종료 규칙이 적용된다. (c) $`B(\mathsf{false},\sigma)=\mathsf{false}`이므로 가드 $`b`는 $`\mathsf{false}`가 아니다. 따라서 $`\widehat{\mathsf{while}}(b,c)`는 일반 반복문이고 반복 규칙이 적용된다. $`\square`

(b)와 (c)는 단순화한 반복문이 A.5의 두 반복문 규칙을 따른다는 뜻이다.

*다시 쓰기 앞의 이음.* $`I=\mathsf{if}\ g=0\ \mathsf{then}\ (x:=4;\ y:=1)\ \mathsf{else}\ (x:=4;\ y:=2)`로 놓고 $`\{\}`에서 시작하는 $`I;\ z:=x+3`을 보자. 가드 $`g=0`을 단순화해 보자. 일반 가드 $`g=0`을 그대로 만드는 경우인 $`g\mathbin{\hat=}0`에 해당한다. 따라서 $`\mathrm{cp}(\{\},I)=I`이다. 가드의 추상 값을 알 수 없다. 부록 A.4의 분석은 두 분기의 결과를 이음으로 합친다. 곧 $`f^{\sharp}_{I}(\{\})=\{x\mapsto4,y\mapsto1\}\sqcup\{x\mapsto4,y\mapsto2\}=\{x\mapsto4\}`이다. 뒤따르는 부분은 이 추상 상태로 다시 쓴다.

$$`\mathrm{cp}(\{\},\ I;\ z:=x+3)=I;\ z:=7.`

$`g=0`인 상태에서는 참 가지가 $`x=4,y=1`인 중간 상태에 도달한다. $`g=9`인 상태에서는 거짓 가지가 $`x=4,y=2`인 중간 상태에 도달한다. 두 중간 상태 모두 $`\{x\mapsto4\}`가 기술하며, 둘 다에서 원래의 뒤따르는 명령은 $`4+3=7`을 쓴다. 두 상태에서 $`y`의 값은 다르므로 이음 뒤에서 $`y` 읽기를 바꾸는 것은 정당화되지 않는다.

*반복문.* $`W=\mathsf{while}\ x\le y\ \mathsf{do}\ x:=x+1`로 놓고 $`\{\}`에서 시작하는 $`(x:=0;\ y:=2);\ W`를 보자. 반복문 앞의 추상 상태는 $`A=\{x\mapsto0,y\mapsto2\}`이다. 부록 A.4는 루프 머리 추상 상태 $`X=f^{\sharp}_{W}(A)=\{y\mapsto2\}`를 계산한다. 이는 부록 A.4의 두 포함 관계를 만족한다. 곧 $`\gamma(A)\subseteq\gamma(X)`이고, $`f^{\sharp}_{x:=x+1}(X)=\{y\mapsto2\}`이므로 $`\gamma(f^{\sharp}_{x:=x+1}(X))\subseteq\gamma(X)`이다. 가드는 $`x\le2`인 $`x\mathbin{\hat\le}2`가 되고 본체는 그대로 남는다.

$$`\mathrm{cp}(\{\},\ (x:=0;\ y:=2);\ W)=(x:=0;\ y:=2);\ \mathsf{while}\ x\le2\ \mathsf{do}\ x:=x+1.`

두 프로그램 모두 $`x=0,1,2`에서 가드를 통과하고 $`x=3`에서 멈춘다. 반대로 진입 상태 $`A`로 가드를 다시 썼다고 하자. 그러면 가드는 $`0\mathbin{\hat\le}2=\mathsf{true}`가 되고 반복문은 종료하는 실행이 없는 $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ x:=x+1`이 된다. 사실 $`x=0`은 첫 번째 가드 검사에서만 성립한다. 다시 쓴 가드는 매 검사마다 평가된다.

# A.5.3 종료하는 실행의 보존
%%%
tag := "app-a5-s3"
number := false
%%%

이음 예에서 $`\sigma(g)=9`인 상태 $`\sigma`에서 시작하자. 원래 프로그램은 거짓 가지를 실행해 $`\sigma_1(x)=4`, $`\sigma_1(y)=2`인 상태 $`\sigma_1`에 도달한 뒤 $`z`에 7을 쓴다. 변환된 프로그램은 같은 가지를 실행해 같은 $`\sigma_1`에 도달하고 $`z`에 리터럴 7을 쓴다. 둘 다 $`\sigma_1[z\mapsto7]`에서 끝난다. 다음 정리는 이 사실이 모든 프로그램, 모든 추상 상태, 종료하는 모든 실행에 대해 성립함을 진술한다.

증명에는 부록 A.4의 정리 A.4.8을 쓴다. 곧 모든 명령 $`c`, 추상 상태 $`A`, 상태 $`\sigma,\sigma'`에 대해 다음이 성립한다.

$$`\bigl(\sigma\in\gamma(A)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Rightarrow\sigma'\in\gamma(f^{\sharp}_{c}(A)).`

변수를 상수로 바꾸기 전에 그 변수를 읽는 위치에서도 해당 값이 보장되는지 묻자. 진입할 때 값이 정해진 변수도 반복문 안에서 바뀔 수 있다. 가드를 고쳐 쓰려면 머리로 돌아올 때마다 성립하는 사실이 필요하다.

*정리 A.5.4 (종료하는 실행의 보존).* 모든 명령 $`c`, 추상 상태 $`A`, 상태 $`\sigma,\sigma'`에 대해, $`\sigma\in\gamma(A)`이고 $`\sigma\vdash c\Downarrow\sigma'`이면 $`\sigma\vdash\mathrm{cp}(A,c)\Downarrow\sigma'`이다.

다음 귀납 성질을 두고 $`c`에 대한 구조적 귀납법(A.4)으로 모든 명령 $`c`에 대해 $`P(c)`를 증명한다.

$$`P(c)\coloneqq\forall A,\sigma,\sigma',\ \bigl(\sigma\in\gamma(A)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Rightarrow\sigma\vdash\mathrm{cp}(A,c)\Downarrow\sigma'.`

추상 상태는 $`P(c)` 안에서 양화한다. 정의 A.5.3은 순차 명령의 $`c_2`를 $`f^{\sharp}_{c_1}(A)`로, 반복문의 본체를 $`X`로 다시 쓰므로 그 추상 상태들에서 귀납가정을 쓸 수 있어야 하기 때문이다. 이 귀납법은 3장처럼 유도에 대한 것이 아니라 명령에 대한 것이다. 반복문 반복에서 마지막 전제 $`\sigma_1\vdash W\Downarrow\sigma'`은 같은 반복문에 관한 것이다. 추상 상태 $`X`에서 그에 대한 귀납가정을 쓰면 루프 머리 추상 상태가 $`f^{\sharp}_{W}(X)`인 $`\mathrm{cp}(X,W)`에 대한 주장을 얻는다. 이를 지금 만들고 있는 반복문과 같다고 보려면 부록 A.4가 루프 머리 추상 상태를 계산하는 방식에 관한 사실인 $`f^{\sharp}_{W}(X)=X`가 필요할 것이다. 대신 반복문 경우에서는 $`X`를 고정하고 안쪽 귀납법을 쓴다.

*skip과 대입.* skip의 경우 유도가 skip 규칙으로 끝나므로 $`\sigma'=\sigma`이고 $`\mathrm{cp}(A,\mathsf{skip})=\mathsf{skip}`이다. $`c=(x:=e)`의 경우 3장 보조정리 3.4에 의해 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다. 보조정리 A.5.2에 의해 $`\mathrm{eval}(\mathrm{cp}(A,e),\sigma)=\mathrm{eval}(e,\sigma)`이므로 대입 규칙이 $`\sigma\vdash x:=\mathrm{cp}(A,e)\Downarrow\sigma'`을 유도한다.

*조건문.* $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`라 하자. 두 가지에 대한 귀납가정은 다음과 같다.

$$`\begin{aligned}
P(c_1)&:\quad\forall A',\sigma'',\sigma''',\ \bigl(\sigma''\in\gamma(A')\land\sigma''\vdash c_1\Downarrow\sigma'''\bigr)\Rightarrow\sigma''\vdash\mathrm{cp}(A',c_1)\Downarrow\sigma''',\\
P(c_2)&:\quad\forall A',\sigma'',\sigma''',\ \bigl(\sigma''\in\gamma(A')\land\sigma''\vdash c_2\Downarrow\sigma'''\bigr)\Rightarrow\sigma''\vdash\mathrm{cp}(A',c_2)\Downarrow\sigma'''.
\end{aligned}`

1. $`\sigma\in\gamma(A)`와 유도 $`D:\sigma\vdash c\Downarrow\sigma'`을 만족하는 $`A,\sigma,\sigma'`을 고정한다. 보일 것은 $`\sigma\vdash\widehat{\mathsf{if}}(\mathrm{cp}(A,b),\mathrm{cp}(A,c_1),\mathrm{cp}(A,c_2))\Downarrow\sigma'`이다. 이 명령이 정의 A.5.3에 의한 $`\mathrm{cp}(A,c)`이기 때문이다.
2. A.5에서 결론이 조건문인 규칙은 조건문 규칙 하나뿐이므로 $`D`는 이 규칙으로 끝난다. 역전으로 $`D_1:\sigma\vdash k\Downarrow\sigma'`을 얻는다. 여기서 $`B(b,\sigma)=\mathsf{true}`이면 $`k=c_1`, 아니면 $`k=c_2`이다.
3. 선택된 가지의 귀납가정 $`P(k)`를 $`A'=A`, $`\sigma''=\sigma`, $`\sigma'''=\sigma'`에서 $`\sigma\in\gamma(A)`와 $`D_1`에 적용한다. 그러면 $`\sigma\vdash\mathrm{cp}(A,k)\Downarrow\sigma'`을 얻는다.
4. 가드 $`b`와 $`\sigma\in\gamma(A)`에 보조정리 A.5.2를 적용한다. 그러면 $`B(\mathrm{cp}(A,b),\sigma)=B(b,\sigma)`를 얻는다. 따라서 $`\mathrm{cp}(A,k)`는 $`B(\mathrm{cp}(A,b),\sigma)=\mathsf{true}`이면 $`\mathrm{cp}(A,c_1)`, 아니면 $`\mathrm{cp}(A,c_2)`이다.
5. 가드 $`\mathrm{cp}(A,b)`와 명령 $`\mathrm{cp}(A,c_1),\mathrm{cp}(A,c_2)`에 보조정리 A.5.3(a)를 적용한다. 4단계에 의해 $`\sigma`에서 이 보조정리가 고르는 명령은 $`\mathrm{cp}(A,k)`이므로 3단계가 그 전제가 된다. 이로써 1단계의 주장을 얻는다.

$`\mathrm{cp}(A,b)`가 상수 $`\mathsf{true}`이면 변환된 명령은 $`\mathrm{cp}(A,c_1)` 하나뿐이다. 이때 4단계는 모든 $`\sigma\in\gamma(A)`에서 $`B(b,\sigma)=\mathsf{true}`임을 주므로, 지워진 가지는 $`\gamma(A)`의 상태에서 결코 선택되지 않는다. 두 가지 모두 같은 $`A`로 다시 쓰므로 이 경우에는 정리 A.4.8이 필요하지 않다.

*순차 명령.* $`c=c_1;c_2`라 하자. 귀납가정 $`P(c_1)`과 $`P(c_2)`는 조건문에서 적은 것과 같은 꼴이다. $`\sigma\in\gamma(A)`와 $`D:\sigma\vdash c_1;c_2\Downarrow\sigma'`을 만족하는 $`A,\sigma,\sigma'`을 고정한다. 보일 것은 $`\sigma\vdash\mathrm{cp}(A,c_1);\mathrm{cp}(f^{\sharp}_{c_1}(A),c_2)\Downarrow\sigma'`이다. 순차 역전(2장 보조정리 2.6)으로 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`을 만족하는 상태 $`\sigma_1`을 얻는다.

1. $`A,\sigma,\sigma_1`에서 $`\sigma\in\gamma(A)`와 $`D_1`에 $`P(c_1)`을 적용한다. 그러면 $`\sigma\vdash\mathrm{cp}(A,c_1)\Downarrow\sigma_1`을 얻는다.
2. $`\sigma\in\gamma(A)`와 $`D_1`에 부록 A.4의 정리 A.4.8을 적용한다. 그러면 $`\sigma_1\in\gamma(f^{\sharp}_{c_1}(A))`를 얻는다.
3. $`f^{\sharp}_{c_1}(A),\sigma_1,\sigma'`에서 2단계와 $`D_2`에 $`P(c_2)`를 적용한다. 그러면 $`\sigma_1\vdash\mathrm{cp}(f^{\sharp}_{c_1}(A),c_2)\Downarrow\sigma'`을 얻는다.
4. 순차 규칙으로 1단계와 3단계를 잇는다.

2단계는 변환된 유도가 아니라 원래 유도 $`D_1`을 쓴다. 1단계가 정확히 같은 상태 $`\sigma_1`을 돌려주므로 3단계는 양쪽 모두 같은 상태에서 시작한다. 부록 A.7에서는 변환된 프로그램이 다른 중간 상태에 도달할 수 있으므로 증명에는 두 상태 사이의 관계가 필요하다.

*반복문.* $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이라 하자($`c`가 전체 명령을 가리키므로 본체는 $`c_1`로 쓴다). 귀납가정은 $`P(c_1)`이다. $`\sigma\in\gamma(A)`와 $`D:\sigma\vdash W\Downarrow\sigma'`을 만족하는 $`A,\sigma,\sigma'`을 고정한다. 보일 것은 $`\sigma\vdash\mathrm{cp}(A,W)\Downarrow\sigma'`이다. $`X=f^{\sharp}_{W}(A)`와 $`W'=\widehat{\mathsf{while}}(\mathrm{cp}(X,b),\mathrm{cp}(X,c_1))`로 놓으면 $`\mathrm{cp}(A,W)=W'`이다. 부록 A.4 §A.4.2는 루프 머리 추상 상태에 대해 진입과 보존 포함 관계를 준다.

$$`\text{(i)}\ \ \gamma(A)\subseteq\gamma(X),\qquad\text{(ii)}\ \ \gamma(f^{\sharp}_{c_1}(X))\subseteq\gamma(X).`

$`X`와 $`W'`을 고정하고 반복문 실행 $`E:\sigma''\vdash W\Downarrow\sigma'''`에 대한 귀납법(3장 §3.3)으로 다음을 증명한다.

$$`R(E)\coloneqq\sigma''\in\gamma(X)\Rightarrow\sigma''\vdash W'\Downarrow\sigma'''.`

$`E`가 반복문 종료 규칙으로 끝나면 $`B(b,\sigma'')=\mathsf{false}`이고 $`\sigma'''=\sigma''`이다. $`X`에서 보조정리 A.5.2를 쓰면 $`B(\mathrm{cp}(X,b),\sigma'')=\mathsf{false}`이고, 보조정리 A.5.3(b)가 $`\sigma''\vdash W'\Downarrow\sigma''`을 준다. $`E`가 반복 규칙으로 끝나면 $`B(b,\sigma'')=\mathsf{true}`이고 $`E_1:\sigma''\vdash c_1\Downarrow\sigma_1`과 $`E_2:\sigma_1\vdash W\Downarrow\sigma'''`이 있으며 귀납가정 $`R(E_2):\sigma_1\in\gamma(X)\Rightarrow\sigma_1\vdash W'\Downarrow\sigma'''`이 주어진다. $`\sigma''\in\gamma(X)`를 가정하자. 보일 것은 $`\sigma''\vdash W'\Downarrow\sigma'''`이다.

1. $`X`에서 보조정리 A.5.2를 쓰면 $`B(\mathrm{cp}(X,b),\sigma'')=\mathsf{true}`를 얻는다.
2. $`X,\sigma'',\sigma_1`에서 $`\sigma''\in\gamma(X)`와 $`E_1`에 $`P(c_1)`을 적용한다. 그러면 $`\sigma''\vdash\mathrm{cp}(X,c_1)\Downarrow\sigma_1`을 얻는다.
3. $`\sigma''\in\gamma(X)`와 $`E_1`에 부록 A.4의 정리 A.4.8을 적용하면 $`\sigma_1\in\gamma(f^{\sharp}_{c_1}(X))`를 얻는다. (ii)에 의해 $`\sigma_1\in\gamma(X)`이다.
4. 3단계에 $`R(E_2)`를 적용한다. 그러면 $`\sigma_1\vdash W'\Downarrow\sigma'''`을 얻는다.
5. 1, 2, 4단계와 보조정리 A.5.3(c)로 $`\sigma''\vdash W'\Downarrow\sigma'''`을 얻는다.

마지막으로 포함 관계 (i)로부터 $`\sigma\in\gamma(X)`를 얻고, $`R(D)`로부터 $`\sigma\vdash W'\Downarrow\sigma'`을 얻는다. $`X`가 중요한 자리가 바로 3단계다. $`X` 대신 진입 상태 $`A`를 썼다면 3단계에서 $`\sigma_1\in\gamma(A)`가 필요했을 것이다. §A.5.2의 반복문에서는 첫 번째 반복 뒤에 $`\sigma_1(x)=1`이 되므로 이것이 성립하지 않는다.

이로써 모든 명령 $`c`에 대해 $`P(c)`가 증명되며, 이것이 곧 정리 A.5.4다. $`\square`

*적용 범위.* 이 정리는 원래 프로그램의 종료하는 실행을 가정한다. 순차 명령의 첫 번째 명령이 $`\sigma`에서 발산하면 두 번째 명령에 도달하는 상태가 없고, 다시 쓴 두 번째 명령도 $`\sigma`에서 결코 실행되지 않는다. 정리는 그러한 입력에 대해 아무것도 말하지 않는다. 전제 $`\sigma\in\gamma(A)`는 뺄 수 없다(연습문제 A.5.2). 또한 이 정리는 한 방향만 말한다. 곧 $`\mathrm{cp}(A,c)`의 종료하는 실행이 $`c`의 실행에서 온다고 말하지는 않는다(심화 문제).

# 연습문제
%%%
tag := "app-a5-s4"
number := false
%%%

*A.5.1.* 이음 예에서 거짓 가지를 `x := 5; y := 2`로 바꾸라. $`f^{\sharp}_{I}(\{\})`과 $`\mathrm{cp}(\{\},\ I;\ z:=x+3)`을 계산하라. 뒤따르는 명령을 `z := 7`로 바꾸면 최종 상태가 달라지는 입력을 하나 제시하라.

*A.5.2.* $`A=\{x\mapsto4\}`이고 $`c=(z:=x)`라 하자. $`\mathrm{cp}(A,c)`를 계산하라. $`\sigma(x)=9`인 상태에서 두 명령을 모두 실행하라. 정리 A.5.4의 어느 전제가 성립하지 않는가?

*A.5.3.* 어떤 컴파일러가 프로그램을 훑어 나가면서 표 하나만 유지한다고 하자. 조건문에서는 참 가지를 처리한 뒤 거짓 가지를 처리하고, 거짓 가지가 남긴 표를 그대로 가지고 조건문 뒤로 진행한다. 이 컴파일러가 최종 상태를 바꾸는 프로그램과 입력을 하나 찾으라. 순차 명령 경우의 어느 단계가 실패하는가?

*A.5.4.* 부록 A.7은 결과가 결코 읽히지 않는 대입을 제거하며, 최종 상태들이 관찰 변수 집합 위에서 일치한다는 사실만 증명한다. `x := 1; y := 2`와 관찰 집합 $`\{y\}`에 대해 첫 번째 대입을 지우면 $`y`의 값은 유지되지만 최종 상태는 달라짐을 보이라. 정리 A.5.4의 결론이 모든 관찰 집합 위에서의 일치를 주는 이유는 무엇인가?

*심화 문제.* $`c`에 반복문이 없고 $`\sigma\in\gamma(A)`이며 $`\sigma\vdash\mathrm{cp}(A,c)\Downarrow\sigma'`이라 하자. $`\sigma\vdash c\Downarrow\sigma'`을 증명하라. 먼저 구조적 귀납법으로 반복문이 없는 모든 명령은 모든 상태에서 종료하는 실행을 가짐을 보이라. 이어서 정리 A.5.4와 3장 정리 3.7을 쓰라. $`c`에 반복문이 들어 있으면 어느 단계가 실패하는가?

::::proofExercise
조건문에 대해 정리 A.5.4를 증명하라. 변환된 가드가 대응하는 가지를 선택함을 보이고 그 실행을 구성하라.

:::disclosure
증명 개요

$`P(c)\coloneqq\forall A,\sigma,\sigma',\ (\sigma\in\gamma(A)\land\sigma\vdash c\Downarrow\sigma')\Rightarrow\sigma\vdash\mathrm{cp}(A,c)\Downarrow\sigma'`을 두고 $`c`에 대한 구조적 귀납법을 쓴다. 순차 명령의 경우 $`f^{\sharp}_{c_1}(A)`에서 $`c_2`의 귀납가정을 적용하고 반복문 경우에서는 루프 머리 추상 상태에서 본체의 귀납가정을 적용하므로 $`P(c)` 안에서 추상 상태를 양화한다. 부록 A.4의 정리 A.4.8은 프로그램의 나머지 부분을 다시 쓰는 데 쓴 추상 상태가 순차 명령의 중간 상태와 반복문의 매 반복 뒤 상태를 기술함을 보인다. 반복문 경우에서는 반복문 실행에 대한 안쪽 귀납법을 덧붙인다.
:::
::::

# 세미나 읽기
%%%
tag := "app-a5-s5"
number := false
%%%

*정의 · 10분.* 이음 예의 두 추상 가지 결과, 둘의 이음, 그리고 변환된 프로그램을 계산하라. 이어서 반복문 예를 루프 머리 추상 상태로 한 번, 진입 상태로 한 번 다시 써 보라.

*함께 증명 · 30분.* 조건문 경우를 다섯 단계로 증명하라. 이어서 순차 명령 경우를 증명하되, 변환된 첫 번째 명령의 실행과 중간 상태가 $`\gamma(f^{\sharp}_{c_1}(A))`에 속한다는 사실을 따로 적어라. 두 가지를 모두 얻은 뒤에야 $`c_2`의 귀납가정을 적용하라.

*증명 검토 · 20분.* 진입 상태로 반복문 가드를 다시 쓴 뒤 반복문 경우를 따라가 보라. 더 이상 증명할 수 없는 단계를 찾아라. 연습문제 A.5.3으로 순차 명령 경우를 점검하라.

*진행자 힌트.* 곧 실행될 코드를 다시 쓰는 데 어느 추상 상태가 쓰였는지 물어라. 그 추상 상태가 그 지점의 구체 상태를 기술해야 한다.

# 해답과 더 읽을거리
%%%
tag := "app-a5-s6"
number := false
%%%

*A.5.1.* 두 결과에 공통 항목이 없으므로 $`f^{\sharp}_{I}(\{\})=\{x\mapsto4,y\mapsto1\}\sqcup\{x\mapsto5,y\mapsto2\}=\{\}`이다. $`x\mathbin{\hat+}3=x+3`이므로 $`\mathrm{cp}(\{\},\ I;\ z:=x+3)=I;\ z:=x+3`이다. $`g=9`인 상태에서 거짓 가지는 $`x`를 5로 설정하고 원래의 뒤따르는 명령은 8을 쓴다. 7을 쓰면 최종 상태가 달라진다.

*A.5.2.* $`\mathrm{cp}(A,c)=(z:=4)`이다. $`\sigma(x)=9`인 $`\sigma`에서 시작하면 원래 명령은 $`z=9`로, 변환된 명령은 $`z=4`로 끝난다. 상태 $`\sigma`는 $`A`가 기술하지 않으므로 전제 $`\sigma\in\gamma(A)`가 성립하지 않는다. 결론도 함께 성립하지 않는다.

*A.5.3.* $`(\mathsf{if}\ g=0\ \mathsf{then}\ y:=1\ \mathsf{else}\ y:=2);\ z:=y`를 보자. 이 컴파일러는 표 $`\{y\mapsto2\}`를 남기고 뒤따르는 명령을 `z := 2`로 바꾼다. $`g=0`인 상태에서 원래 프로그램은 $`z`에 1을 쓴다. 부록 A.4의 전이는 조건문 뒤에서 $`\{y\mapsto1\}\sqcup\{y\mapsto2\}=\{\}`을 준다. 순차 명령 경우의 3단계에서는 중간 상태 $`\sigma_1`이 뒤따르는 명령에 쓰인 추상 상태로 기술되어야 한다. 여기서는 $`\sigma_1(y)=1`이므로 $`\{y\mapsto2\}`가 $`\sigma_1`을 기술하지 않으며, 정리 A.4.8은 $`\sigma_1\in\gamma(\{\})`만 준다.

*A.5.4.* $`\sigma(x)=0`인 상태에서 시작하면 원래 명령은 $`x=1,y=2`로, 줄어든 명령은 $`x=0,y=2`로 끝난다. $`y`의 값은 같지만 최종 상태는 다르다. 정리 A.5.4는 양쪽 모두에서 같은 최종 상태 $`\sigma'`을 준다. 같은 상태는 모든 변수에서 일치하므로 모든 관찰 집합 위에서도 일치한다.

*심화 문제.* 존재성: skip과 대입에는 각각 모든 상태에서 적용되는 규칙이 하나씩 있다. $`c_1;c_2`에서는 $`c_1`의 귀납가정이 $`\sigma\vdash c_1\Downarrow\sigma_1`을 주고, $`\sigma_1`에서 $`c_2`의 귀납가정이 $`\sigma_1\vdash c_2\Downarrow\sigma''`을 준다. 조건문에서는 선택된 가지의 귀납가정이 적용된다. 따라서 어떤 $`\sigma''`에 대해 $`\sigma\vdash c\Downarrow\sigma''`이다. 정리 A.5.4는 $`\sigma\vdash\mathrm{cp}(A,c)\Downarrow\sigma''`을 준다. 명령 $`\mathrm{cp}(A,c)`의 결정성으로부터 $`\sigma'=\sigma''`을 얻으므로 $`\sigma\vdash c\Downarrow\sigma'`이다. 반복문이 있으면 첫 단계가 실패한다. $`c`는 $`\sigma`에서 종료하는 실행이 없을 수도 있고, 정리 A.5.4만으로는 $`\mathrm{cp}(A,c)`가 종료하는 실행을 갖는 경우를 배제하지 못한다. Nipkow와 Klein은 자기 변환에 대해 양방향을 모두 증명한다(CS 보조정리 10.12).

*더 읽을거리 · 완전한 단순화 생성자.* Leroy 강의는 이를 다음과 같이 정의한다(§8.1). 값이 $`k`인 리터럴을 $`\overline{k}`로 쓰고, “$`e`가 $`e_1+\overline{m}`이다”는 “$`e`가 오른쪽 피연산자가 리터럴인 합이다”로 읽는다. 보조 함수는 리터럴을 더한다. $`n=0`이면 $`\mathrm{addc}(e,n)`은 $`e`이다. 그렇지 않으면 $`e`가 $`\overline{m}`일 때 $`\overline{m+n}`, $`e`가 $`e_1+\overline{m}`일 때 $`e_1+\overline{m+n}`, 그 밖의 모든 경우에는 $`e+\overline{n}`이다. 아래 목록에서는 처음 일치하는 줄이 적용된다.

* $`a_1\mathbin{\hat+}a_2`: $`a_1=\overline{m}`이면 $`\mathrm{addc}(a_2,m)`; $`a_2=\overline{m}`이면 $`\mathrm{addc}(a_1,m)`; $`a_1=e_1+\overline{m_1}`이고 $`a_2=e_2+\overline{m_2}`이면 $`\mathrm{addc}(e_1+e_2,m_1+m_2)`; $`a_1=e_1+\overline{m_1}`이면 $`\mathrm{addc}(e_1+a_2,m_1)`; $`a_2=e_2+\overline{m_2}`이면 $`\mathrm{addc}(a_1+e_2,m_2)`; 그 밖에는 $`a_1+a_2`.
* $`a_1\mathbin{\hat-}a_2`: $`a_2=\overline{m}`이면 $`\mathrm{addc}(a_1,-m)`; $`a_1=e_1+\overline{m_1}`이고 $`a_2=e_2+\overline{m_2}`이면 $`\mathrm{addc}(e_1-e_2,m_1-m_2)`; $`a_1=e_1+\overline{m_1}`이면 $`\mathrm{addc}(e_1-a_2,m_1)`; $`a_2=e_2+\overline{m_2}`이면 $`\mathrm{addc}(a_1-e_2,-m_2)`; 그 밖에는 $`a_1-a_2`.
* $`a_1\mathbin{\hat=}a_2`: 둘 다 리터럴이면 $`\mathsf{true}` 또는 $`\mathsf{false}`; $`a_1=e_1+\overline{n_1}`이고 $`a_2=\overline{n_2}`이면 $`e_1=\overline{n_2-n_1}`; 그 밖에는 $`a_1=a_2`. 생성자 $`\hat\le`는 $`\le`를 써서 같은 방식으로 정의한다.
* $`\hat\neg`과 $`\hat\land`은 정의 A.5.1에 완전히 주어져 있다.

*더 읽을거리 · 더 거친 분석.* _Concrete Semantics_ §10.2에서는 반복문 뒤의 표를 반복문 앞의 표에서 본체 안에 대입되는 모든 변수를 지워 얻는다. Leroy의 루프 머리 추상 상태는 더 많은 정보를 유지할 수 있다. $`\{y\mapsto2\}`로 진입하는 $`\mathsf{while}\ b\ \mathsf{do}\ (y:=2;\ x:=x+1)`의 루프 머리 추상 상태는 매 반복마다 $`y`에 같은 상수를 대입하므로 $`\{y\mapsto2\}`이다. 더 거친 표는 $`y`를 잊는다. Nipkow와 Klein은 가드도 그대로 두고, 두 피연산자가 모두 리터럴로 접힐 때만 합을 접는다. 대신 사전 조건 아래에서의 명령 동치를 써서 표가 기술하는 상태들로부터 두 명령이 정확히 같은 종료 실행을 가짐을 증명한다(CS §10.2.3).

# 출처와 형식화
%%%
tag := "app-a5-notes"
number := false
%%%

Xavier Leroy의 _Compiler Verification_ 강의의 상수 전파(Lean 포트의 §§8.1–8.3)다. 단순화 생성자, 변환 $`\mathrm{cp}`, 보조정리 A.5.1–A.5.3, 정리 A.5.4는 모두 거기서 가져왔다. 추상 상태와 전이 $`f^{\sharp}_{c}(A)`는 부록 A.4에 소개한 대로 같은 장에서 왔다. Nipkow와 Klein은 반복문 본체에서 대입되는 모든 변수를 잊는 더 단순한 분석과 가드를 바꾸지 않는 변환에 대해, 표가 기술하는 모든 상태에서 원래 명령과 변환된 명령이 같은 종료 실행을 가짐을 증명한다. [출처와 증명 참고 문헌](imp-card/index.html#imp-sources) · [Concrete Semantics, §10.2, p. 163](https://concrete-semantics.org/concrete-semantics.pdf#page=173)

* *보조정리 A.5.1.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`mk_PLUS_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L95), [`mk_MINUS_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L103), [`mk_EQUAL_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L144), [`mk_LESSEQUAL_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L149), [`mk_NOT_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L154), [`mk_AND_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L159) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *보조정리 A.5.2.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`cp_aexp_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L555), [`cp_bexp_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L563) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *보조정리 A.5.3.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`cexec_mk_IFTHENELSE`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L179), [`cexec_mk_WHILE_done`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L185), [`cexec_mk_WHILE_loop`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L191) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *정리 A.5.4.* CS 보조정리 10.12에 대응한다. 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`cp_com_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L602) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
