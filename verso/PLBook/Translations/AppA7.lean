-- English SHA-256: ad373a37e98eb634866cd1bcf6db1a0b451289c66c24e04c61e1d4db3ffc1362
-- Terminology SHA-256: 04b08ed3a883e4bb3fd7103b96f740a9d87b84e7d7448ccd0881496eda069132

import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "죽은 대입 제거의 정확성" =>
%%%
tag := "app-a7"
file := "appendix-a7"
number := false
%%%

:::chapterGuide
*이 부록에서.* 부록 A · IMP 정적 분석 보존 트랙(A.4–A.7)이다. [13장 §13.5](chapter-13/index.html#ch13-s5)에 요약되어 있다.

*선수 지식.* [부록 A.6](appendix-a6/index.html)과 [6장](chapter-06/index.html).

*이어지는 내용.* [13장](chapter-13/index.html)은 1부와 부록 A의 모든 정리의 전제와 관찰을 비교하며, 기계로 검사하는 컴파일러와 최적화 트랙은 `lean4-compiler-verification`에서 이어진다.
:::

`y := x + 1; z := y + 2; x := w`를 실행한 뒤 $`z`만 읽는다고 하자. 마지막 대입은 $`z`의 값을 그대로 둔다. 따라서 컴파일러는 그 대입을 skip으로 바꿔도 된다. 그러면 두 프로그램은 서로 다른 상태에서 끝난다. 원래 프로그램 뒤에는 $`x`가 $`w`의 초기 값을 갖는다. 변환된 프로그램 뒤에는 $`x`가 자신의 초기 값을 유지한다. 정확성 정리는 끝에서 어느 이름들을 비교하는지 밝혀야 한다. 증명 역시 시작할 때 두 실행이 어느 이름들 위에서 일치하는지 밝혀야 하며, 그 집합은 프로그램 지점마다 달라진다.

# A.7.1 관찰과 변환
%%%
tag := "app-a7-s1"
number := false
%%%

$`x,y,z,w`를 서로 다른 이름이라 하고 다음과 같이 놓자.

$$`c_0=y:=x+1;\ (z:=y+2;\ x:=w).`

관찰 집합 $`L`은 최종 값을 비교할 이름들의 유한 집합이다. $`L=\{z\}`로 두자. [부록 A.6 정의 A.6.2](appendix-a6/index.html#app-a6-s1)는 $`c` 뒤에서 $`L`의 이름들을 관찰할 때 $`c` 앞에서 생존하는 이름들의 집합인 생존 전달 함수 $`\mathrm{live}(c,L)`을 정의한다. 반복문을 제외한 모든 명령 형태에 대한 그 절을 되새기자. 여기서 $`\mathrm{FV}(b)`는 가드 $`b`에 나타나는 이름들의 집합이다(정의 A.6.1).

$$`\begin{aligned}
\mathrm{live}(\mathsf{skip},L)&=L\\
\mathrm{live}(x:=e,L)&=(L\smallsetminus\{x\})\cup\mathrm{FV}(e)\quad\text{if}\ x\in L\\
\mathrm{live}(x:=e,L)&=L\quad\text{if}\ x\notin L\\
\mathrm{live}(c_1;c_2,L)&=\mathrm{live}(c_1,\mathrm{live}(c_2,L))\\
\mathrm{live}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,L)&=\mathrm{FV}(b)\cup\mathrm{live}(c_1,L)\cup\mathrm{live}(c_2,L)
\end{aligned}`

$`W=\mathsf{while}\ b\ \mathsf{do}\ c`에 대해 정의 A.6.3은 제한 반복으로 루프 머리 집합 $`H=\mathrm{live}(W,L)`을 계산하고, [부록 A.6 정리 A.6.6](appendix-a6/index.html#app-a6-s3)은 세 포함 관계를 증명한다.

$$`\text{(1)}\ \ \mathrm{FV}(b)\subseteq H,\qquad\text{(2)}\ \ L\subseteq H,\qquad\text{(3)}\ \ \mathrm{live}(c,H)\subseteq H.`

§A.7.2의 증명은 오직 이 포함 관계들만 쓴다. $`H`를 만들어 낸 반복 과정은 결코 쓰지 않는다.

끝에서부터 $`\mathrm{live}(c_0,\{z\})`를 계산하자. $`x:=w`에서는 $`x\notin\{z\}`이므로 그 앞의 집합은 $`\{z\}`이다. $`z:=y+2`에서는 $`z\in\{z\}`이므로 그 앞의 집합은 $`(\{z\}\smallsetminus\{z\})\cup\{y\}=\{y\}`이다. $`y:=x+1`에서는 $`y\in\{y\}`이므로 $`\mathrm{live}(c_0,\{z\})=\{x\}`이다. 부록 A.6처럼 오른쪽에서 왼쪽으로 읽어 보자.

$$`\{x\}\xleftarrow{\ y:=x+1\ }\{y\}\xleftarrow{\ z:=y+2\ }\{z\}\xleftarrow{\ x:=w\ }\{z\}.`

*정의 A.7.1 (죽은 대입 제거).* 명령 $`c`와 유한 이름 집합 $`L`에 대해, 명령 $`\mathrm{elim}(c,L)`을 $`c`에 대한 구조적 재귀로 다음과 같이 정의한다.

$$`\begin{aligned}
\mathrm{elim}(\mathsf{skip},L)&=\mathsf{skip}\\
\mathrm{elim}(x:=e,L)&=(x:=e)\quad\text{if}\ x\in L\\
\mathrm{elim}(x:=e,L)&=\mathsf{skip}\quad\text{if}\ x\notin L\\
\mathrm{elim}(c_1;c_2,L)&=\mathrm{elim}(c_1,\mathrm{live}(c_2,L));\ \mathrm{elim}(c_2,L)\\
\mathrm{elim}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,L)&=\mathsf{if}\ b\ \mathsf{then}\ \mathrm{elim}(c_1,L)\ \mathsf{else}\ \mathrm{elim}(c_2,L)\\
\mathrm{elim}(\mathsf{while}\ b\ \mathsf{do}\ c,L)&=\mathsf{while}\ b\ \mathsf{do}\ \mathrm{elim}(c,\mathrm{live}(\mathsf{while}\ b\ \mathsf{do}\ c,L)).
\end{aligned}`

$`\mathrm{elim}(x:=e,L)`에서 $`x\notin L`이면 그 대입은 *죽은* 대입이다. 순차 명령에서는 첫 번째 명령을 두 번째 명령 앞에서 생존하는 집합으로 변환한다. 반복문 본체 뒤에는 실행이 루프 머리로 돌아가므로 본체는 루프 머리 집합으로 변환한다. 가드는 결코 바뀌지 않는다. 위의 예에서는 $`\mathrm{elim}(c_0,\{z\})=y:=x+1;\ (z:=y+2;\ \mathsf{skip})`이다.

[1장 §1.5](chapter-01/index.html#ch01-s3)에서처럼 모든 $`y\in X`에 대해 $`\sigma(y)=\sigma''(y)`이면 두 상태 $`\sigma`와 $`\sigma''`은 이름 집합 $`X` 위에서 일치한다고 하며 $`\sigma|_X=\sigma''|_X`로 쓴다. 일치는 부분집합으로 넘어간다. 곧 $`X\subseteq Y`이고 $`\sigma|_Y=\sigma''|_Y`이면 $`\sigma|_X=\sigma''|_X`이다.

$`\sigma(x)=4`, $`\sigma(w)=9`이고 나머지 모든 이름에서 $`0`인 상태 $`\sigma`에서 $`c_0`을 실행하자. $`\sigma''(x)=4`, $`\sigma''(y)=100`, $`\sigma''(z)=-3`, $`\sigma''(w)=20`이고 나머지 모든 이름에서 $`0`인 상태 $`\sigma''`에서 $`\mathrm{elim}(c_0,\{z\})`를 실행하자. 두 상태는 $`\{x\}` 위에서 일치한다. 첫 번째 대입 뒤에는 둘 다 $`y`에서 $`5`를 가지므로 $`\{y\}` 위에서 일치한다. 두 번째 대입 뒤에는 둘 다 $`z`에서 $`7`을 갖는다. 이어서 원래 명령은 $`x`에 $`9`를 쓰고 변환된 명령은 skip한다. 최종 상태들은 $`\{z\}` 위에서 일치한다. $`x`와 $`w`에서는 다르다. 각 프로그램 지점에서 두 상태는 그 지점에 대해 계산된 집합 위에서 일치한다.

# A.7.2 두 개의 실행, 하나의 귀납법
%%%
tag := "app-a7-s2"
number := false
%%%

가드 $`x\le y\land\neg(z=0)`은 $`\mathrm{FV}=\{x,y,z\}`를 갖는다. $`x`, $`y`, $`z` 위에서 일치하는 두 상태는 $`w`에 무엇이 들어 있든 이 가드에 같은 값을 준다.

*보조정리 A.7.1 (가드 일치).* 모든 가드 $`b`, $`\mathrm{FV}(b)\subseteq X`인 모든 유한 이름 집합 $`X`, 그리고 모든 상태 $`\sigma,\sigma''`에 대해, $`\sigma|_X=\sigma''|_X`이면 $`B(b,\sigma)=B(b,\sigma'')`이다.

*증명.* 일치는 부분집합 $`\mathrm{FV}(b)`로 넘어간다. 따라서 다음 성질을 두고 $`b`에 대한 구조적 귀납법으로 모든 가드 $`b`에 대해 $`Q(b)`를 증명하면 충분하다.

$$`Q(b)\coloneqq\forall\sigma,\sigma'',\quad\sigma|_{\mathrm{FV}(b)}=\sigma''|_{\mathrm{FV}(b)}\Rightarrow B(b,\sigma)=B(b,\sigma'').`

상수 $`\mathsf{true}`와 $`\mathsf{false}`는 상태를 읽지 않는다. $`e_1=e_2`와 $`e_1\le e_2`에서는 각 $`\mathrm{FV}(e_i)`가 $`\mathrm{FV}(b)`의 부분집합이므로 보조정리 1.10이 $`i=1,2`에 대해 $`\mathrm{eval}(e_i,\sigma)=\mathrm{eval}(e_i,\sigma'')`을 주고, 비교식은 같은 피연산자들을 받는다. $`\neg b_1`에서는 집합 $`\mathrm{FV}(\neg b_1)`이 $`\mathrm{FV}(b_1)`과 같고 $`Q(b_1)`이 부정 앞의 값이 같음을 준다. $`b_1\land b_2`에서는 각 $`\mathrm{FV}(b_i)`가 $`\mathrm{FV}(b)`의 부분집합이며 $`Q(b_1)`과 $`Q(b_2)`가 두 피연산자 모두 같은 값을 가짐을 준다. $`\square`

분석에서 필요하다고 한 이름을 골라 두 실행 결과를 비교하자. 지울 대입의 왼쪽 변수는 이후에 필요한 집합에 없다. 따라서 그 변수에 값을 쓰지 않아도 필요한 이름의 값은 계속 일치한다. 반복문에서는 A.6의 세 포함 관계를 써서 한 번 반복한 뒤에도 같은 비교를 할 수 있다.

*정리 A.7.2 (죽은 대입 제거의 정확성).* 모든 명령 $`c`, 유한 이름 집합 $`L`, 상태 $`\sigma,\sigma',\sigma''`에 대해, $`\sigma\vdash c\Downarrow\sigma'`이고 $`\sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}`이면 $`\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''`과 $`\sigma'|_L=\sigma'''|_L`을 만족하는 상태 $`\sigma'''`이 존재한다.

$`\sigma''=\sigma`로 잡으면 익숙한 꼴을 얻는다. 곧 같은 초기 상태에서 시작하면 변환된 명령이 종료하고 그 최종 상태가 $`L` 위에서 원래 상태와 일치한다. 정리가 두 개의 초기 상태를 허용하는 것은 증명이 그것을 필요로 하기 때문이다. §A.7.1에서 첫 번째 대입 뒤의 두 상태는 $`z`와 $`w`에서 다르다. 순차 명령 경우는 오직 $`\{y\}` 위에서의 일치만 써서 그러한 쌍에 귀납가정을 적용한다.

*외부 검사가 가정하는 것.* Lean 형식화는 유한 이름 집합을 해시 집합으로 표현한다. 그 형식화는 이 집합들에 관한 한 가지 사실을 증명 없이 공리로 둔다. 곧 이름이 두 집합의 합집합에 속할 필요충분조건은 둘 가운데 하나에 속하는 것이다. 이 책의 수학적 집합에서는 이것이 합집합의 정의 자체이므로 아래의 종이 증명에는 필요하지 않다. 이 부록의 외부 검사는 이 하나의 공리를 전제로 성립한다.

*증명.* 유도 $`D:\sigma\vdash c\Downarrow\sigma'`에 대한 귀납법([3장 §3.3](chapter-03/index.html#ch03-s1))으로 모든 유도 $`D`에 대해 $`P(D)`를 증명한다. 여기서 $`L`과 $`X`는 유한 이름 집합을 범위로 하며 $`\sigma,c,\sigma'`은 $`D`의 결론에서 읽는다. $`L`이 유한하면 $`\mathrm{live}(c,L)`도 $`\mathrm{RV}(c)\cup L`의 부분집합이므로 유한하다([부록 A.6 보조정리 A.6.5](appendix-a6/index.html#app-a6-s3)). 따라서 아래에서 쓰는 집합 $`\mathrm{live}(c_2,L)`, $`\mathrm{live}(c,L)`, $`H`에 귀납가정과 보조정리 A.7.1을 적용할 수 있다.

$$`P(D)\coloneqq\forall L,\ \forall\sigma'',\quad\sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}\ \Rightarrow\ \exists\sigma''',\ \bigl(\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''\bigr)\land\sigma'|_L=\sigma'''|_L.`

*대입.* $`D`가 대입 규칙으로 끝난다고 하자. 그러면 $`c=(x:=e)`이고 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다. 이 규칙에는 실행 전제가 없으므로 귀납가정도 없다. $`L`과 $`\sigma''`을 고정하고 다음을 가정하자.

$$`(\mathrm{A})\qquad\sigma|_{\mathrm{live}(x:=e,L)}=\sigma''|_{\mathrm{live}(x:=e,L)}.`

$`\sigma''\vdash\mathrm{elim}(x:=e,L)\Downarrow\sigma'''`과 $`\sigma'|_L=\sigma'''|_L`을 만족하는 $`\sigma'''`이 존재함을 보여야 한다. $`x\in L`인지 여부에 따라 경우를 나눈다.

*남기는 세부 경우.* $`x\in L`이라 하자. 그러면 $`\mathrm{elim}(x:=e,L)=(x:=e)`이고 $`\mathrm{live}(x:=e,L)=(L\smallsetminus\{x\})\cup\mathrm{FV}(e)`이다.

1. 일치 (A)는 합집합의 두 부분으로 넘어간다. 곧 $`\sigma|_{\mathrm{FV}(e)}=\sigma''|_{\mathrm{FV}(e)}`이고 $`\sigma|_{L\smallsetminus\{x\}}=\sigma''|_{L\smallsetminus\{x\}}`이다.
2. 첫 번째 일치에 보조정리 1.10을 적용한다. 그러면 $`\mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma'')`을 얻는다.
3. $`\sigma'''=\sigma''[x\mapsto\mathrm{eval}(e,\sigma'')]`으로 놓는다. 대입 규칙이 $`\sigma''\vdash x:=e\Downarrow\sigma'''`을 준다.
4. $`y\in L`을 고정한다. 보일 것은 $`\sigma'(y)=\sigma'''(y)`이다. $`y=x`이면 A.2와 2단계에 의해 $`\sigma'(x)=\mathrm{eval}(e,\sigma)=\mathrm{eval}(e,\sigma'')=\sigma'''(x)`이다. $`y\neq x`이면 $`y\in L\smallsetminus\{x\}`이므로 A.2와 1단계의 두 번째 일치에 의해 $`\sigma'(y)=\sigma(y)=\sigma''(y)=\sigma'''(y)`이다.
5. 따라서 $`\sigma'|_L=\sigma'''|_L`이다.

*죽은 세부 경우.* $`x\notin L`이라 하자. 그러면 $`\mathrm{elim}(x:=e,L)=\mathsf{skip}`이고 $`\mathrm{live}(x:=e,L)=L`이다.

1. 일치 (A)는 $`\sigma|_L=\sigma''|_L`이 된다.
2. $`\sigma'''=\sigma''`으로 놓는다. skip 규칙이 $`\sigma''\vdash\mathsf{skip}\Downarrow\sigma''`을 준다.
3. $`y\in L`을 고정한다. 보일 것은 $`\sigma'(y)=\sigma''(y)`이다. $`y\in L`이고 $`x\notin L`이므로 $`y\neq x`이다.
4. A.2와 $`y\neq x`에 의해 $`\sigma'(y)=\sigma[x\mapsto\mathrm{eval}(e,\sigma)](y)=\sigma(y)`이다. 1단계에 의해 $`\sigma(y)=\sigma''(y)`이다.
5. 따라서 $`\sigma'|_L=\sigma'''|_L`이다.

두 세부 경우 모두 $`x`의 초기 값은 비교하지 않는다. 남기는 세부 경우에서 $`x`가 (A)의 집합에 속하는 것은 $`x:=x+1`에서처럼 $`x\in\mathrm{FV}(e)`일 때뿐이다. 죽은 세부 경우에서는 변환된 쪽에서 $`e`를 결코 평가하지 않으므로 $`\mathrm{FV}(e)`가 필요하지 않다. $`\mathrm{elim}`과 $`\mathrm{live}`의 등식을 제외하면, 죽은 세부 경우의 3단계가 $`x\notin L`을 쓰는 유일한 자리다.

*skip.* 그러면 $`\sigma'=\sigma`, $`\mathrm{elim}(\mathsf{skip},L)=\mathsf{skip}`, $`\mathrm{live}(\mathsf{skip},L)=L`이다. $`\sigma'''=\sigma''`으로 놓는다. 가정은 $`\sigma|_L=\sigma''|_L`이며, 이것이 곧 $`\sigma'|_L=\sigma'''|_L`이다.

*순차 명령.* $`D`가 순차 규칙으로 끝난다고 하자. 그러면 $`c=c_1;c_2`이고 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`이다. $`L,\sigma'',\sigma'''`과 구별하기 위해 귀납가정의 속박 변수는 $`X,\sigma_3,\sigma_4`로 쓴다.

$$`\begin{aligned}
P(D_1)&:\ \forall X,\ \forall\sigma_3,\ \sigma|_{\mathrm{live}(c_1,X)}=\sigma_3|_{\mathrm{live}(c_1,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(c_1,X)\Downarrow\sigma_4\bigr)\land\sigma_1|_X=\sigma_4|_X,\\
P(D_2)&:\ \forall X,\ \forall\sigma_3,\ \sigma_1|_{\mathrm{live}(c_2,X)}=\sigma_3|_{\mathrm{live}(c_2,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(c_2,X)\Downarrow\sigma_4\bigr)\land\sigma'|_X=\sigma_4|_X.
\end{aligned}`

$`L`과 $`\sigma''`을 고정하고 $`M=\mathrm{live}(c_2,L)`로 놓는다. 그러면 $`\mathrm{live}(c,L)=\mathrm{live}(c_1,M)`이고 $`\mathrm{elim}(c,L)=\mathrm{elim}(c_1,M);\mathrm{elim}(c_2,L)`이다. $`\sigma|_{\mathrm{live}(c_1,M)}=\sigma''|_{\mathrm{live}(c_1,M)}`을 가정한다. $`X=M`, $`\sigma_3=\sigma''`으로 $`P(D_1)`을 적용한다. 그러면 $`\sigma''\vdash\mathrm{elim}(c_1,M)\Downarrow\sigma_2`와 $`\sigma_1|_M=\sigma_2|_M`을 만족하는 상태 $`\sigma_2`를 얻는다. $`M=\mathrm{live}(c_2,L)`이므로 $`X=L`, $`\sigma_3=\sigma_2`로 $`P(D_2)`를 적용한다. 그러면 $`\sigma_2\vdash\mathrm{elim}(c_2,L)\Downarrow\sigma'''`과 $`\sigma'|_L=\sigma'''|_L`을 만족하는 $`\sigma'''`을 얻는다. 순차 규칙이 $`\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''`을 준다. 첫 번째 귀납가정은 $`L`이 아니라 $`M`에서 쓰였다. 이것이 $`P(D)` 안에서 $`L`을 양화하는 이유다.

*조건문.* $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`라 하고, $`B(b,\sigma)`가 선택하는 가지를 $`k`, 전제를 $`D_1:\sigma\vdash k\Downarrow\sigma'`이라 하자. 귀납가정은 다음과 같다.

$$`P(D_1):\ \forall X,\ \forall\sigma_3,\ \sigma|_{\mathrm{live}(k,X)}=\sigma_3|_{\mathrm{live}(k,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(k,X)\Downarrow\sigma_4\bigr)\land\sigma'|_X=\sigma_4|_X.`

$`L`과 $`\sigma''`을 고정하고, $`\sigma`와 $`\sigma''`이 $`\mathrm{live}(c,L)=\mathrm{FV}(b)\cup\mathrm{live}(c_1,L)\cup\mathrm{live}(c_2,L)` 위에서 일치한다고 가정하자. 보조정리 A.7.1에 의해 $`B(b,\sigma'')=B(b,\sigma)`이므로 변환된 조건문은 $`\sigma''`에서 $`\mathrm{elim}(k,L)`을 선택한다. 일치는 $`\mathrm{live}(k,L)`로 넘어간다. $`X=L`, $`\sigma_3=\sigma''`으로 $`P(D_1)`을 적용해 $`\sigma''\vdash\mathrm{elim}(k,L)\Downarrow\sigma'''`과 $`\sigma'|_L=\sigma'''|_L`을 만족하는 $`\sigma'''`을 얻는다. 조건문 규칙으로 이 경우를 마친다.

*반복문 종료.* $`D`가 반복문 종료 규칙으로 끝난다고 하자. 그러면 $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`($`c`가 전체 명령을 가리키므로 본체는 $`c_1`로 쓴다), $`B(b,\sigma)=\mathsf{false}`, $`\sigma'=\sigma`이다. $`L`과 $`\sigma''`을 고정하고 $`H=\mathrm{live}(W,L)`로 놓은 뒤 $`\sigma|_H=\sigma''|_H`를 가정한다. 그러면 $`\mathrm{elim}(W,L)=\mathsf{while}\ b\ \mathsf{do}\ \mathrm{elim}(c_1,H)`이다. 포함 관계 (1)에 의해 $`\mathrm{FV}(b)\subseteq H`이므로 보조정리 A.7.1이 $`B(b,\sigma'')=\mathsf{false}`를 준다. 반복문 종료 규칙이 $`\sigma''\vdash\mathrm{elim}(W,L)\Downarrow\sigma''`을 준다. $`\sigma'''=\sigma''`으로 놓는다. 포함 관계 (2)에 의해 $`L\subseteq H`이므로 $`\sigma'|_L=\sigma|_L=\sigma''|_L`이다.

*반복.* $`D`가 반복 규칙으로 끝난다고 하자. 그러면 위와 같이 $`c=W`, $`B(b,\sigma)=\mathsf{true}`이고 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`이다. 귀납가정은 다음과 같다.

$$`\begin{aligned}
P(D_1)&:\ \forall X,\ \forall\sigma_3,\ \sigma|_{\mathrm{live}(c_1,X)}=\sigma_3|_{\mathrm{live}(c_1,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(c_1,X)\Downarrow\sigma_4\bigr)\land\sigma_1|_X=\sigma_4|_X,\\
P(D_2)&:\ \forall X,\ \forall\sigma_3,\ \sigma_1|_{\mathrm{live}(W,X)}=\sigma_3|_{\mathrm{live}(W,X)}\Rightarrow\exists\sigma_4,\ \bigl(\sigma_3\vdash\mathrm{elim}(W,X)\Downarrow\sigma_4\bigr)\land\sigma'|_X=\sigma_4|_X.
\end{aligned}`

$`L`과 $`\sigma''`을 고정하고 $`H=\mathrm{live}(W,L)`로 놓은 뒤 $`\sigma|_H=\sigma''|_H`를 가정한다. $`\sigma''\vdash\mathrm{elim}(W,L)\Downarrow\sigma'''`과 $`\sigma'|_L=\sigma'''|_L`을 만족하는 $`\sigma'''`이 존재함을 보여야 한다.

1. 포함 관계 (1)에 의해 $`\mathrm{FV}(b)\subseteq H`이므로 보조정리 A.7.1이 $`B(b,\sigma'')=\mathsf{true}`를 준다.
2. 포함 관계 (3)에 의해 $`\mathrm{live}(c_1,H)\subseteq H`이므로 일치는 $`\mathrm{live}(c_1,H)`로 넘어간다. $`X=H`, $`\sigma_3=\sigma''`으로 $`P(D_1)`을 적용한다. 그러면 $`\sigma''\vdash\mathrm{elim}(c_1,H)\Downarrow\sigma_2`와 $`\sigma_1|_H=\sigma_2|_H`를 만족하는 $`\sigma_2`를 얻는다.
3. $`H=\mathrm{live}(W,L)`이므로 $`X=L`, $`\sigma_3=\sigma_2`로 $`P(D_2)`를 적용한다. 그러면 $`\sigma_2\vdash\mathrm{elim}(W,L)\Downarrow\sigma'''`과 $`\sigma'|_L=\sigma'''|_L`을 만족하는 $`\sigma'''`을 얻는다.
4. 1–3단계와 $`\mathsf{while}\ b\ \mathsf{do}\ \mathrm{elim}(c_1,H)`에 대한 반복 규칙이 $`\sigma''\vdash\mathrm{elim}(W,L)\Downarrow\sigma'''`을 준다.

귀납가정 $`P(D_2)`는 같은 반복문 $`W`에 관한 것이다. 명령 구문에 대한 귀납법은 이 가정을 제공하지 못한다.

이로써 모든 유도 $`D`에 대해 $`P(D)`가 증명된다. 정리 A.7.2의 전제가 주어지면 $`L`과 $`\sigma''`에 $`P(D)`를 적용한다. $`\square`

# A.7.3 정리가 말하지 않는 것
%%%
tag := "app-a7-s3"
number := false
%%%

정리 A.7.2는 원래 명령의 종료하는 실행에서 출발한다. $`c`가 $`\sigma`에서 종료하는 실행을 갖지 않으면 정리는 $`\sigma''`에서의 $`\mathrm{elim}(c,L)`에 대해 아무것도 말하지 않는다. 또한 $`c`의 실행에서 $`\mathrm{elim}(c,L)`의 실행으로 가는 한 방향만 말한다. Nipkow와 Klein은 자기 최적화기에 대해 역방향을 보조정리 10.20으로 증명한다. [13장](chapter-13/index.html)은 이 정리와 앞선 정확성 정리들의 전제와 관찰을 한데 모은다.

최종 상태들은 $`L` 위에서만 일치하며 일반적으로 그 밖에서는 일치하지 않는다. §A.7.1에서 두 최종 상태는 $`x`와 $`w`에서 다르다. [6장 정의 6.2](chapter-06/index.html#ch06-s1)는 최종 상태 전체가 같을 때만 두 명령이 동치라고 한다. 정리 A.7.2는 $`L`에 속한 이름만 비교한다.

식과 가드는 항상 종료하고 상태를 바꾸지 않는다. 따라서 죽은 대입을 지워도 $`L` 밖의 이름의 최종 값만 바뀔 수 있다. 식을 평가할 때 출력하거나 실패할 수도 있다면, 제거가 그 효과까지 없앨 수 있다(연습문제 A.7.4).

[정의 6.2](chapter-06/index.html#ch06-s1)와 비교해 보라. 그 정의는 양방향으로 같은 종료 쌍을 요구하고 모든 이름을 관찰한다. 정리 A.7.2는 원래 실행에서 출발하여 생존 분석이 고른 이름들 위에서의 초기 일치를 요구하고, $`L` 위에서 최종 일치를 이루는 변환된 실행을 구성한다. 타깃 동작 전체가 소스 동작에 포함된다는 주장은 반대 방향으로 양화해야 하며 무엇을 동작으로 볼지에 대한 정의도 필요하다.

# 연습문제
%%%
tag := "app-a7-s4"
number := false
%%%

*A.7.1.* $`c_0` 뒤에서 $`L=\{x,z\}`를 관찰하자. 끝에서부터 각 프로그램 지점의 집합을 계산하라. $`\mathrm{elim}(c_0,L)`은 어느 대입들을 남기는가? 초기 상태들은 어느 이름들 위에서 일치해야 하는가?

*A.7.2.* 처음 두 대입을 바꾸어 $`L=\{z\}`와 함께 $`z:=y+2;\ (y:=x+1;\ x:=w)`를 생각하자. 각 지점의 집합과 변환된 명령을 계산하라. 어느 초기 값이 $`z`의 최종 값을 결정하는가?

*A.7.3.* 어떤 제안된 분석이 모든 반복문에 대해 $`H'=\mathrm{FV}(b)\cup L`을 돌려준다고 하자. 이는 정리 A.6.6의 포함 관계 (1)과 (2)를 만족한다. 서로 다른 $`g,y,z`에 대해 $`L=\{z\}`와 $`W=\mathsf{while}\ g\le 0\ \mathsf{do}\ (z:=y;\ g:=g+1)`을 잡고 본체를 $`H'`으로 변환하라. $`H'` 위에서 일치하지만 정리 A.7.2의 결론이 성립하지 않는 상태 $`\sigma,\sigma''`을 찾으라. 반복 경우의 어느 단계가 깨지는가?

*A.7.4.* 식을 평가할 때 값을 출력할 수도 있다고 하자. 지우면 출력 내용이 달라지는 죽은 대입을 하나 제시하라. 그런 언어의 정확성 정리는 $`L`의 이름들 외에 무엇을 더 비교해야 하는가?

*심화 문제.* $`c`에 반복문이 없다고 하자. 모든 $`L`에 대해 $`\mathrm{live}(\mathrm{elim}(c,L),L)=\mathrm{live}(c,L)`과 $`\mathrm{elim}(\mathrm{elim}(c,L),L)=\mathrm{elim}(c,L)`을 증명하라. 두 번째 주장의 순차 명령 경우에 첫 번째 주장이 왜 필요한지 설명하라.

::::proofExercise
$`x:=e`에 대해 정리 A.7.2를 증명하라. $`x\in L`인 경우와 $`x\notin L`인 경우 모두에서 최종 상태를 $`L` 위에서 비교하라.

:::disclosure
증명 개요

$`P(D)\coloneqq\forall L,\ \forall\sigma'',\ \sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}\Rightarrow\exists\sigma''',\ (\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma''')\land\sigma'|_L=\sigma'''|_L`을 두고 $`D:\sigma\vdash c\Downarrow\sigma'`에 대해 귀납한다. 순차 명령 경우에서 첫 번째 귀납가정을 집합 $`\mathrm{live}(c_2,L)`에 적용하고 반복 경우에서 본체의 귀납가정을 루프 머리 집합에 적용하므로 $`P(D)` 안에 $`L`과 $`\sigma''`을 둔다. 보조정리 A.7.1이 가드를 비교한다. 반복문 경우들은 정리 A.6.6의 세 포함 관계만 사용한다.
:::
::::

# 세미나 읽기
%%%
tag := "app-a7-s5"
number := false
%%%

*정의 · 10분.* 끝에서 시작 쪽으로 $`c_0`의 집합들을 계산하라. 죽은 대입에 표시하고 $`\mathrm{elim}(c_0,\{z\})`를 적어라.

*함께 증명 · 30분.* 서로 다른 두 초기 상태 $`\sigma`와 $`\sigma''`을 두고 대입 경우의 두 세부 경우를 모두 증명하라. 이어서 순차 명령 경우를 증명하고 $`L`이 아닌 다른 집합에서 적용되는 귀납가정을 가리켜라.

*증명 검토 · 20분.* $`\sigma''`의 $`y`, $`z`, $`w` 값을 다르게 바꾸어 §A.7.1의 예를 다시 실행해 보라. 반복 경우의 각 단계가 정리 A.6.6의 어느 포함 관계를 쓰는지 말하라. 연습문제 A.7.3은 포함 관계 (3)이 없을 때 어떤 일이 벌어지는지 보여 준다.

*진행자 힌트.* 죽은 세부 경우에서 관찰 이름 $`y`를 하나 고정하라. 사실 $`y\neq x`가 바로 두 최종 상태의 조회를 비교할 수 있게 해 주는 열쇠다.

# 해답과 더 읽을거리
%%%
tag := "app-a7-s6"
number := false
%%%

*A.7.1.* $`x:=w` 앞: $`x\in L`이므로 집합은 $`\{z\}\cup\{w\}=\{z,w\}`이다. $`z:=y+2` 앞: $`\{w\}\cup\{y\}=\{y,w\}`이다. $`y:=x+1` 앞: $`\{w\}\cup\{x\}=\{x,w\}`이다. 세 대입이 모두 남으므로 $`\mathrm{elim}(c_0,L)=c_0`이다. 초기 상태들은 $`x`와 $`w` 위에서 일치해야 한다.

*A.7.2.* $`x\notin\{z\}`이므로 $`x:=w` 앞의 집합은 $`\{z\}`이다. $`y\notin\{z\}`이므로 $`y:=x+1` 앞에서도 여전히 $`\{z\}`이다. $`z:=y+2` 앞에서는 $`\{y\}`이다. 변환된 명령은 $`z:=y+2;\ (\mathsf{skip};\ \mathsf{skip})`이다. 최종 $`z`는 초기 $`y`에 2를 더한 값이다. 초기 $`x`는 영향을 주지 않는다.

*A.7.3.* 여기서 $`H'=\{g,z\}`이다. 본체에서는 $`\mathrm{live}(g:=g+1,H')=\{g,z\}`이고 $`\mathrm{live}(z:=y,\{g,z\})=\{g,y\}`이다. 두 대입이 모두 남으므로 변환된 반복문은 $`W` 자신이다. $`\sigma`와 $`\sigma''`이 모두 $`g`와 $`z`에서 $`0`을 갖고 $`\sigma(y)=1`, $`\sigma''(y)=2`라 하자. 두 상태는 $`H'` 위에서 일치한다. 각 실행은 한 번 반복하고 $`g=1`로 멈춘다. $`z`의 최종 값은 각각 $`1`과 $`2`이다. 3장 정리 3.7에 의해 $`\sigma''`에서의 실행은 유일하므로 결론을 만족하는 상태 $`\sigma'''`은 존재하지 않는다. 반복 경우의 2단계가 깨진다. 그 단계에서는 $`\mathrm{live}(c_1,H')=\{g,y\}` 위에서의 일치가 필요하지만 $`H'` 위에서의 일치는 $`y`에 대해 아무것도 말하지 않는다. 정리 A.6.6의 포함 관계 (3)이 바로 2단계가 쓰는 사실이다.

*A.7.4.* $`L=\varnothing`과 평가 시 값을 출력하는 식 $`e`를 쓰는 대입 $`x:=e`를 잡자. 그러면 $`\mathrm{elim}(x:=e,\varnothing)=\mathsf{skip}`이다. 원래 명령은 출력하지만 변환된 명령은 출력하지 않는데도 최종 상태는 $`\varnothing` 위에서 일치한다. 정확성 정리는 출력된 내용도 함께 비교해야 한다. 식이 실패할 수 있다면 정리 A.7.2는 여전히 원래 명령이 종료하는 실행에 대해서만 말할 것이다. 그러면 원래 명령이 실패하는 상태에서 변환된 명령은 성공할 수도 있다.

*심화 문제.* 두 주장 모두 모든 $`L`에 대해 양화한 뒤 $`c`에 대한 구조적 귀납법을 쓴다. skip은 두 함수 모두에서 변하지 않는다. 죽은 대입은 skip이 되며 $`\mathrm{live}(\mathsf{skip},L)=L=\mathrm{live}(x:=e,L)`이다. 남기는 대입은 바뀌지 않는다. 조건문에서는 가드가 유지되고 두 가지의 귀납가정이 같은 집합과 변하지 않는 가지를 준다. $`c_1;c_2`에서는 $`M=\mathrm{live}(c_2,L)`로 놓는다. 두 번째 통과에서 첫 번째 명령은 $`\mathrm{live}(\mathrm{elim}(c_2,L),L)`로 변환되는데, 이는 $`c_2`에 대한 첫 번째 주장에 의해 $`M`과 같다. 이어서 $`M`에서의 $`c_1` 귀납가정과 $`L`에서의 $`c_2` 귀납가정이 두 주장을 모두 준다. 반복문에서는 계산된 루프 머리 집합에 대해 별도의 논증이 필요하다. _Concrete Semantics_ 연습문제 10.13은 최소 고정점으로 정의한 생존성에 대해 반복문을 다룬다.

*더 읽을거리.* Nipkow와 Klein의 _Concrete Semantics_ §§10.3–10.4(164–177쪽)다. 정리 10.18(168쪽)은 항등 변환에 대한 정리 A.7.2로, 생존 분석 자체의 정확성을 증명한다. 보조정리 10.20(170쪽)은 역방향이다. 따름정리 10.21(171쪽)은 모든 이름을 관찰하고 두 방향을 합쳐 [6장 정의 6.2](chapter-06/index.html#ch06-s1)의 뜻에서의 동치를 얻는다. 유한한 $`L`에 대해, $`\sigma''=\sigma`이고 $`L`이 $`c`에서 대입되는 모든 이름을 포함하면 정리 A.7.2는 그 동치의 두 포함 관계 가운데 하나를 준다. 증명에는 명령이 결코 대입하지 않는 이름은 바꾸지 않는다는 사실도 필요하다. [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf#page=174)

Xavier Leroy의 _Compiler Verification_ 강의(Wojciech Różowski의 Lean 4 포트) 10부, 생존 분석과 죽은 코드 제거다. 그 강의의 반복 경우 증명을 위의 네 단계와 비교해 보라. [Lean 강의](https://github.com/leanprover/LeroyCompilerVerificationCourse/tree/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01)

# 출처와 형식화
%%%
tag := "app-a7-notes"
number := false
%%%

정의 A.7.1은 언어 카드의 IMP 위에서 옮긴 Xavier Leroy의 컴파일러 검증 강의(Lean 포트)의 죽은 코드 제거다. 보조정리 A.7.1과 정리 A.7.2는 그 강의의 가드 보조정리와 종료하는 실행에 대한 정확성 정리다. Lean 증명은 §A.7.2에 밝힌 유한 집합에 관한 한 가지 사실을 공리로 가정한다. Nipkow와 Klein은 _Concrete Semantics_ §10.3.3에서 자기 최적화기에 대해 같은 명제를 증명하고, §10.4.1에서 그 명제와 증명이 여기서 쓰는 생존성에도 그대로 이어짐을 밝힌다. [출처와 증명 참고 문헌](imp-card/index.html#imp-sources) · [Concrete Semantics, §10.3.3, p. 170](https://concrete-semantics.org/concrete-semantics.pdf#page=180)

* *보조정리 A.7.1.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`beval_agree`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L171) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *정리 A.7.2.* CS 보조정리 10.19에 대응한다. 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`dce_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L208) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
