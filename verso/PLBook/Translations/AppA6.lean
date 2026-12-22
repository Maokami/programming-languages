-- English SHA-256: 0f2d68f45fe604227f617357f62868ceffdd2d66e502d1787d2a0d2e690c50c0
-- Terminology SHA-256: 5c65eb2e4353e6979fa176a5d9c8349f0f481694998e33a7fa069f1d53d73a6c

import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "생존성과 루프 고정점" =>
%%%
tag := "app-a6"
file := "appendix-a6"
number := false
%%%

:::chapterGuide
*이 부록에서.* 부록 A · IMP 정적 분석 보존 트랙(A.4–A.7)이다. [13장 §13.5](chapter-13/index.html#ch13-s5)에 요약되어 있다.

*선수 지식.* [2–6장](chapter-02/index.html)(관찰과 자유 변수).

*이어지는 내용.* [부록 A.7](appendix-a7/index.html)은 여기서 증명하는 세 가지 루프 머리 포함 관계로 죽은 대입 제거를 정당화한다. 추가로 검증된 분석은 `lean4-compiler-verification`을 참고하라.
:::

이름 $`g,x,y,z`는 모두 다르다고 하자. 반복문 $`W=\mathsf{while}\ 0<g\ \mathsf{do}\ (z:=y;\ y:=x;\ g:=g-1)`을 실행해 보자. 실행이 끝나면 $`z`만 읽는다. 어느 초기 값이 최종 $`z`를 바꿀 수 있는가? $`g=2`, $`y=8`, $`x=5`로 시작해 보자. 첫 번째 반복은 $`z`를 8, $`y`를 5, $`g`를 1로 설정한다. 두 번째 반복은 $`z`를 5, $`g`를 0으로 설정하고 반복문은 $`z=5`로 종료한다. 초기 $`x`만 6으로 바꾸면 반복문은 $`z=6`으로 종료한다. $`x`를 $`z`에 직접 복사하는 대입은 없지만 초기 $`x`가 영향을 미친다. 한 번의 반복 뒤에 $`y`를 거쳐 $`z`에 도달하기 때문이다. $`z`에서 거꾸로 프로그램을 읽는 분석은 $`x`를 찾으려면 반복문을 두 바퀴 돌아야 한다.

# A.6.1 명령 앞에서 필요한 이름
%%%
tag := "app-a6-s1"
number := false
%%%

서로 다른 이름 $`x,y,z`와 대입 $`x:=y+1`을 보자. 이 대입 뒤에 $`x`와 $`z`를 읽는다고 하자. 최종 $`x`를 재현하려면 이전 $`y`가 필요하다. 최종 $`z`를 재현하려면 대입이 건드리지 않는 이전 $`z`가 필요하다. 이전 $`x`는 필요하지 않다. 아무도 읽기 전에 대입이 덮어쓰기 때문이다. 따라서 대입 앞에서는 $`\{y,z\}`가 필요하다. 이제 $`z`만 읽는다고 하자. 대입을 지워도 $`z`는 바뀌지 않고, 그러면 $`y`는 결코 읽히지 않는다. 따라서 대입 앞에서는 $`\{z\}`만 필요하다. $`y+1`의 평가에는 다른 효과가 없고 항상 종료하므로(A.3) 이를 생략해도 잃는 것이 없다.

*정의 A.6.1 (가드의 이름과 명령의 읽는 변수).* 1장 정의 1.9의 $`\mathrm{FV}`를 가드(A.4)로 확장한다.

$$`\begin{aligned}
\mathrm{FV}(\mathsf{true})&=\mathrm{FV}(\mathsf{false})=\varnothing & \mathrm{FV}(e_1=e_2)&=\mathrm{FV}(e_1\le e_2)=\mathrm{FV}(e_1)\cup\mathrm{FV}(e_2)\\
\mathrm{FV}(\neg b)&=\mathrm{FV}(b) & \mathrm{FV}(b_1\land b_2)&=\mathrm{FV}(b_1)\cup\mathrm{FV}(b_2).
\end{aligned}`

명령의 *읽는 변수* $`\mathrm{RV}(c)`는 그 명령의 식과 가드에 나타나는 이름들이다.

$$`\begin{aligned}
\mathrm{RV}(\mathsf{skip})&=\varnothing & \mathrm{RV}(x:=e)&=\mathrm{FV}(e) & \mathrm{RV}(c_1;c_2)&=\mathrm{RV}(c_1)\cup\mathrm{RV}(c_2)\\
\mathrm{RV}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2)&=\mathrm{FV}(b)\cup\mathrm{RV}(c_1)\cup\mathrm{RV}(c_2) & \mathrm{RV}(\mathsf{while}\ b\ \mathsf{do}\ c)&=\mathrm{FV}(b)\cup\mathrm{RV}(c).
\end{aligned}`

대입 대상 변수는 읽는 변수가 아니다. 곧 $`\mathrm{RV}(x:=1)=\varnothing`이다. 도입부 반복문의 본체 $`c=(z:=y;\ y:=x;\ g:=g-1)`에서는 $`\mathrm{RV}(c)=\{y\}\cup\{x\}\cup\{g\}=\{g,x,y\}`이다.

명령 $`c`와 $`c` 뒤에서 읽는 이름들의 집합인 *관찰 집합* $`L`을 고정하자. $`c` 뒤에서 읽으려는 값들로부터 거꾸로 추적한다. 이 관찰 결과에 영향을 줄 수 있는 모든 입력 이름을 포함하는 집합이 필요하다. $`L`을 이 집합 $`\mathrm{live}(c,L)`로 보내는 함수가 $`c`의 생존 전달 함수다. $`\mathrm{live}(c,L)`에 속한 이름은 $`c` 앞에서 *생존*한다. 나머지 이름은 그곳에서 *죽은* 상태다. 부록 A.7은 죽은 대입 제거에 필요한 보장을 증명한다.

*정의 A.6.2 (생존 전달 함수, 반복문 없는 절).* 이름들의 모든 집합 $`L`에 대해,

$$`\begin{aligned}
\mathrm{live}(\mathsf{skip},L)&=L\\
\mathrm{live}(x:=e,L)&=(L\smallsetminus\{x\})\cup\mathrm{FV}(e)\ \text{ if } x\in L,\qquad \mathrm{live}(x:=e,L)=L\ \text{ if } x\notin L\\
\mathrm{live}(c_1;c_2,L)&=\mathrm{live}(c_1,\mathrm{live}(c_2,L))\\
\mathrm{live}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,L)&=\mathrm{FV}(b)\cup\mathrm{live}(c_1,L)\cup\mathrm{live}(c_2,L).
\end{aligned}`

반복문 절은 정의 A.6.3이다. 이 함수는 명령에 대한 구조적 재귀로 정의한다. 재귀 호출에서는 두 번째 인자가 바뀐다. 순차 명령 절에서 $`c_1`은 $`L` 대신 $`\mathrm{live}(c_2,L)`로 분석한다. 실행은 $`c_1`을 먼저 실행하지만 분석은 끝에서 시작한다. $`c_2`의 전달 함수는 $`c_2` 바로 앞에서 어느 이름이 맞아야 하는지 말해 준다. 그 지점이 곧 $`c_1` 바로 뒤이므로 이 집합이 $`c_1`의 관찰 집합이 된다. 조건문에서는 분석이 가드를 평가하지 않는다. 어느 가지든 실행될 수 있으므로 두 전달 함수의 합집합을 취하고 가지를 결정하는 가드의 이름들을 더한다.

같은 본체 $`c`와 관찰 집합 $`\{g,y,z\}`에 대해 다음 줄을 오른쪽에서 왼쪽으로 읽어 보자.

$$`\{g,x,y\}\xleftarrow{\ z:=y\ }\{g,x,z\}\xleftarrow{\ y:=x\ }\{g,y,z\}\xleftarrow{\ g:=g-1\ }\{g,y,z\}.`

마지막 대입은 관찰 대상인 $`g`에 쓰면서 $`g`를 읽으므로 집합이 바뀌지 않는다. 가운데 대입은 관찰 대상 $`y`를 $`x`로, 첫 번째 대입은 $`z`를 $`y`로 바꾼다. 따라서 $`\mathrm{live}(c,\{g,y,z\})=\{g,x,y\}`이다. 순차 명령 절이 전달 함수를 합성하므로 세 대입을 어느 쪽으로 묶어도 같은 집합을 얻는다.

# A.6.2 루프 머리
%%%
tag := "app-a6-s2"
number := false
%%%

*루프 머리*는 매번 가드를 검사하기 바로 앞의 지점이다. 그곳의 상태는 첫 번째 검사에서는 반복문의 초기 상태이고, 그 뒤의 각 검사에서는 본체의 최종 상태다. 따라서 하나의 집합이 두 역할을 모두 맡아야 한다. $`W=\mathsf{while}\ b\ \mathsf{do}\ c`와 $`U=\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}`으로 놓자. 6장 정리 6.7에 의해 $`W`와 $`U`는 같은 실행을 갖는다. 관찰 집합 $`L`에 대해 분석이 $`W`의 머리에 주는 집합인 루프 머리 집합을 $`H`라 하자. 안쪽 $`W` 앞에서 필요한 집합을 $`H`로 두고 $`U`에 정의 A.6.2를 적용하면 다음을 얻는다.

$$`\mathrm{FV}(b)\cup\mathrm{live}(c,H)\cup\mathrm{live}(\mathsf{skip},L)=\mathrm{FV}(b)\cup L\cup\mathrm{live}(c,H).`

이름들의 모든 집합 $`X`에 대해 $`F(X)=\mathrm{FV}(b)\cup L\cup\mathrm{live}(c,X)`로 정의하자. 8장에서처럼 $`F`는 $`W`의 *펼침 연산자*이며, 여기서는 이름 집합 위에서 작용한다. 한 번 더 펼쳐도 루프 머리가 제공하는 것보다 더 많이 필요해서는 안 된다. 곧 $`F(H)\subseteq H`이다. $`F(H)`가 합집합이므로 이는 세 포함 관계와 같다.

1. $`\mathrm{FV}(b)\subseteq H` (가드). 두 상태가 루프 머리에서 $`\sigma|_H=\sigma'|_H`를 만족하면, $`b` 안의 모든 비교식 피연산자의 이름 위에서 일치한다. 각 피연산자에 보조정리 1.10을 적용하면 피연산자 값이 같으므로 $`B(b,\sigma)=B(b,\sigma')`이다. 곧 두 실행 모두 종료하거나 모두 반복한다.
2. $`L\subseteq H` (종료). 가드가 거짓이면 루프 머리의 상태가 곧 최종 상태이므로 이미 $`L`을 갖추고 있어야 한다.
3. $`\mathrm{live}(c,H)\subseteq H` (반복). 본체 뒤에서 실행은 다시 $`H`가 필요한 루프 머리에 놓인다. 따라서 본체 앞에서는 $`\mathrm{live}(c,H)`가 필요하며, 본체 앞의 상태는 루프 머리의 상태다.

$`F(H)\subseteq H`를 만족하는 집합 $`H`를 $`F`의 *전고정점*이라 한다([11장](chapter-11/index.html#ch11-s5)에서 $`X\subseteq F(X)`를 후고정점이라 부른 것과 일관된다. Leroy 강의는 $`F(H)\subseteq H`에 반대 이름인 “post-fixed point”를 쓴다). 모든 고정점 $`F(H)=H`는 전고정점이다. 조건을 만족하는 집합은 많다. 모든 이름의 집합은 항상 조건을 만족한다. 루프 머리의 집합이 작을수록 부록 A.7이 더 많은 대입을 지울 수 있으므로 분석은 $`\varnothing`에서 위로 올라가며 찾는다. $`X_0=\varnothing`과 $`X_{k+1}=F(X_k)`로 놓고, $`F(X_k)\subseteq X_k`가 되는 첫 $`k`에서 멈춘다.

도입부 반복문에서는 $`0<g`가 $`\neg(g\le0)`의 약어(A.4)이므로 $`\mathrm{FV}(0<g)=\{g\}`이다. $`L=\{z\}`이면 $`F(X)=\{g,z\}\cup\mathrm{live}(c,X)`이다. 각 행은 §A.6.1처럼 오른쪽에서 왼쪽으로 $`\mathrm{live}(c,X_k)`를 계산한다.

$$`\begin{aligned}
\varnothing&\xleftarrow{\ z:=y\ }\varnothing\xleftarrow{\ y:=x\ }\varnothing\xleftarrow{\ g:=g-1\ }\varnothing=X_0, & F(X_0)&=\{g,z\}\\
\{g,y\}&\xleftarrow{\ z:=y\ }\{g,z\}\xleftarrow{\ y:=x\ }\{g,z\}\xleftarrow{\ g:=g-1\ }\{g,z\}=X_1, & F(X_1)&=\{g,y,z\}\\
\{g,x,y\}&\xleftarrow{\ z:=y\ }\{g,x,z\}\xleftarrow{\ y:=x\ }\{g,y,z\}\xleftarrow{\ g:=g-1\ }\{g,y,z\}=X_2, & F(X_2)&=\{g,x,y,z\}\\
\{g,x,y\}&\xleftarrow{\ z:=y\ }\{g,x,z\}\xleftarrow{\ y:=x\ }\{g,x,y,z\}\xleftarrow{\ g:=g-1\ }\{g,x,y,z\}=X_3, & F(X_3)&=\{g,x,y,z\}.
\end{aligned}`

검사는 $`X_3=\{g,x,y,z\}`에서 처음 통과한다. 도입부 문단의 실행들이 각 이름을 설명해 준다. 가드는 $`g`를 읽는다. 즉시 종료하면 이전 $`z`를 돌려준다. 한 번 반복하면 이전 $`y`를 $`z`에 복사하고, 두 번 반복하면 이전 $`x`를 그곳으로 가져온다. $`z`에 대한 요구는 본체를 한 번 거치면 $`y`에 대한 요구가 되고, 두 번째로 거치면 $`x`에 대한 요구가 된다.

여기서 각 추측은 반대 포함 관계 $`X_k\subseteq F(X_k)`도 만족한다. 곧 추측에 들어 있는 모든 이름이 다시 요구된다. 그러나 그것만으로는 부족하다. $`X_1=\{g,z\}`도 이를 만족하지만 $`X_1`에서 멈추면 $`y`를 놓치게 되고, $`g=1`에서의 실행은 초기 $`y`를 $`z`에 복사한다. 탐색을 끝내는 검사는 반드시 $`F(X)\subseteq X`여야 한다.

*정의 A.6.3 (제한 반복과 반복문 절).* $`F`를 이름 집합에서 이름 집합으로 가는 함수, $`D`를 *대체 집합*이라 부르는 이름 집합, $`n`을 *연료*라 부르는 자연수라 하자. $`\mathrm{iter}(F,D,n,X)`를 $`n`에 대한 재귀로 다음과 같이 정의한다.

$$`\begin{aligned}
\mathrm{iter}(F,D,0,X)&=D\\
\mathrm{iter}(F,D,n+1,X)&=X\ \text{ if } F(X)\subseteq X,\qquad \mathrm{iter}(F,D,n+1,X)=\mathrm{iter}(F,D,n,F(X))\ \text{ otherwise}.
\end{aligned}`

$`W=\mathsf{while}\ b\ \mathsf{do}\ c`에 대한 생존 전달 함수는 다음과 같다.

$$`\mathrm{live}(W,L)=\mathrm{iter}(F,D,20,\varnothing),\qquad F(X)=\mathrm{FV}(b)\cup L\cup\mathrm{live}(c,X),\qquad D=\mathrm{RV}(W)\cup L.`

도입부 반복문에서는 연료가 다 떨어지기 훨씬 전인 $`F`를 네 번 적용한 뒤에 반복이 $`X_3`을 돌려준다. 그 대체 집합은 $`D=\{g\}\cup\{g,x,y\}\cup\{z\}=\{g,x,y,z\}`이다. 20이라는 숫자는 강의의 선택일 뿐 아래의 어떤 내용도 이에 의존하지 않는다. 연료 안에 검사가 성공한다는 보장도 없다. 성공하지 못하면 반복은 검사 없이 $`D`를 돌려준다.

# A.6.3 세 가지 포함 관계
%%%
tag := "app-a6-s3"
number := false
%%%

§A.6.2에서 반복은 $`F(X_3)\subseteq X_3`으로 끝났다. 연료가 2였다면 $`X_1`과 $`X_2`를 계산한 뒤 연료 0에서 $`D`를 돌려주었을 것이다. 첫 번째 보조정리는 가능한 결과가 이 둘뿐임을 말한다.

*보조정리 A.6.4 (제한 반복).* $`F`를 이름 집합에서 이름 집합으로 가는 함수, $`D`를 이름 집합이라 하자. (a) 모든 자연수 $`n`과 집합 $`X`에 대해, 집합 $`R=\mathrm{iter}(F,D,n,X)`는 $`F(R)\subseteq R`이거나 $`R=D`이다. (b) 모든 $`X\subseteq D`에 대해 $`F(X)\subseteq D`이면 $`\mathrm{iter}(F,D,20,\varnothing)\subseteq D`이다.

*증명.* (a) 다음 성질을 두고 $`n`에 대한 귀납법으로 증명한다.

$$`P(n)\coloneqq\forall X,\quad F(\mathrm{iter}(F,D,n,X))\subseteq\mathrm{iter}(F,D,n,X)\ \lor\ \mathrm{iter}(F,D,n,X)=D.`

$`n=0`이면 결과는 $`D`이다. $`n+1`에 대해 $`X`를 고정한다. $`F(X)\subseteq X`이면 결과는 $`X`이고 첫 번째 경우가 성립한다. 그렇지 않으면 결과는 $`\mathrm{iter}(F,D,n,F(X))`이며, 집합 $`F(X)`에서 $`P(n)`을 적용해 주장을 얻는다. 귀납가정이 $`X`가 아니라 $`F(X)`에서 쓰이므로 $`P(n)` 안에서 $`X`를 양화한다.

(b) 다음 성질을 두고 $`n`에 대한 귀납법으로 증명한다.

$$`Q(n)\coloneqq\forall X,\quad X\subseteq D\Rightarrow\mathrm{iter}(F,D,n,X)\subseteq D.`

$`n=0`이면 결과는 $`D`이다. $`n+1`에 대해 $`X\subseteq D`를 고정한다. $`F(X)\subseteq X`이면 결과는 $`X\subseteq D`이다. 그렇지 않으면 $`F`에 대한 가정에 의해 $`F(X)\subseteq D`이고, $`F(X)`에서 $`Q(n)`을 적용해 결과를 한정한다. $`\varnothing\subseteq D`에서 $`Q(20)`을 적용한다. $`\square`

§A.6.1의 본체 $`c`와 $`L=\{g,y,z\}`에 대해 $`\mathrm{live}(c,L)=\{g,x,y\}`인 반면 $`\mathrm{RV}(c)\cup L=\{g,x,y,z\}`이다. 생존 전달 함수는 결코 이름을 지어내지 않는다. 돌려주는 모든 이름은 관찰되거나 명령이 읽는 이름이다.

*보조정리 A.6.5 (상계).* 모든 명령 $`c`와 이름들의 모든 집합 $`L`에 대해 $`\mathrm{live}(c,L)\subseteq\mathrm{RV}(c)\cup L`이다.

*증명.* 다음 성질을 두고 $`c`에 대한 구조적 귀납법으로 증명한다.

$$`P(c)\coloneqq\forall L,\quad\mathrm{live}(c,L)\subseteq\mathrm{RV}(c)\cup L.`

skip은 $`L`을 준다. 대입 $`x:=e`는 $`L` 또는 $`(L\smallsetminus\{x\})\cup\mathrm{FV}(e)`를 주며, 둘 다 $`\mathrm{FV}(e)\cup L` 안에 들어간다. $`c_1;c_2`에서는 $`M=\mathrm{live}(c_2,L)`로 놓는다. $`L`에서의 $`P(c_2)`가 $`M\subseteq\mathrm{RV}(c_2)\cup L`을 주고, $`M`에서의 $`P(c_1)`이 $`\mathrm{live}(c_1,M)\subseteq\mathrm{RV}(c_1)\cup M\subseteq\mathrm{RV}(c_1)\cup\mathrm{RV}(c_2)\cup L`을 준다. 조건문에서는 $`L`에서의 $`P(c_1)`과 $`P(c_2)`가 두 가지 전달 함수를 한정하고, $`\mathrm{FV}(b)`는 읽는 변수의 일부다. 반복문에서는 $`c`가 전체 명령을 가리키므로 본체를 $`c_1`로 쓴다. 귀납가정은 다음과 같다.

$$`P(c_1):\quad\forall X,\quad\mathrm{live}(c_1,X)\subseteq\mathrm{RV}(c_1)\cup X.`

$`F`와 $`D`를 정의 A.6.3의 것으로 두면 $`D=\mathrm{FV}(b)\cup\mathrm{RV}(c_1)\cup L`이 정확히 주장의 우변이다. 보조정리 A.6.4(b)에 의해 모든 $`X\subseteq D`에 대해 $`F(X)\subseteq D`임을 보이면 충분하다. 그러한 $`X`를 고정하자. $`X`에서의 $`P(c_1)`은 $`\mathrm{live}(c_1,X)\subseteq\mathrm{RV}(c_1)\cup X\subseteq D`를 준다. 또한 $`\mathrm{FV}(b)\subseteq D`이고 $`L\subseteq D`이므로 $`F(X)\subseteq D`이다. 여기서 귀납가정이 $`L`이 아니라 $`X`에서 쓰이므로 $`P(c)` 안에서 $`L`을 양화한다. $`\square`

관찰하는 지점에서 거꾸로 읽자. 가드에는 가드가 읽는 이름이 필요하다. 반복문을 빠져나갈 때는 나중에 관찰할 이름을 남긴다. 한 번 더 반복한다면, 다음번 머리에서 두 상태가 일치하도록 본체 실행에 필요한 이름을 남긴다.

*정리 A.6.6 (루프 머리 포함 관계).* 모든 가드 $`b`, 명령 $`c`, 이름 집합 $`L`에 대해 $`W=\mathsf{while}\ b\ \mathsf{do}\ c`와 $`H=\mathrm{live}(W,L)`이라 하자. 그러면 다음이 성립한다.

$$`\text{(1)}\ \ \mathrm{FV}(b)\subseteq H,\qquad\text{(2)}\ \ L\subseteq H,\qquad\text{(3)}\ \ \mathrm{live}(c,H)\subseteq H.`

도입부 반복문에서 $`H=\{g,x,y,z\}`는 $`\mathrm{FV}(b)=\{g\}`, $`L=\{z\}`, 그리고 §A.6.2의 마지막 행인 $`\mathrm{live}(c,H)=\{g,x,y\}`를 모두 포함한다.

*증명.* $`F`와 $`D`를 정의 A.6.3의 것으로 두면 $`H=\mathrm{iter}(F,D,20,\varnothing)`이고 $`D=\mathrm{FV}(b)\cup\mathrm{RV}(c)\cup L`이다. $`n=20`과 $`X=\varnothing`으로 보조정리 A.6.4(a)를 적용하면 $`F(H)\subseteq H`이거나 $`H=D`이다. 포함 관계 (1)과 (2): 첫 번째 경우에서는 $`\mathrm{FV}(b)\subseteq F(H)\subseteq H`이고 $`L\subseteq F(H)\subseteq H`이다. 두 번째 경우에서는 $`D`가 정의상 $`\mathrm{FV}(b)`와 $`L`을 포함한다.

*포함 관계 (3).* 보일 것은 $`\mathrm{live}(c,H)\subseteq H`이다.

1. $`n=20`과 $`X=\varnothing`으로 보조정리 A.6.4(a)를 적용한다. $`H=\mathrm{iter}(F,D,20,\varnothing)`이므로 $`F(H)\subseteq H` 또는 $`H=D`를 얻는다.
2. _첫 번째 경우._ $`F(H)\subseteq H`라 가정한다. $`F`의 정의에 의해 $`F(H)=\mathrm{FV}(b)\cup L\cup\mathrm{live}(c,H)`이므로 $`\mathrm{live}(c,H)\subseteq F(H)`이다.
3. 2단계와 $`F(H)\subseteq H`를 합쳐 $`\mathrm{live}(c,H)\subseteq H`를 얻는다.
4. _두 번째 경우._ $`H=D`라 가정한다. 그러면 $`H=\mathrm{FV}(b)\cup\mathrm{RV}(c)\cup L`이므로 $`\mathrm{RV}(c)\subseteq H`이다.
5. 본체 $`c`와 집합 $`H`에 보조정리 A.6.5를 적용한다. 이 보조정리는 모든 집합에 대해 성립하므로 $`L` 대신 $`H`에서 쓸 수 있다. 그러면 $`\mathrm{live}(c,H)\subseteq\mathrm{RV}(c)\cup H`를 얻는다.
6. 4단계에 의해 $`\mathrm{RV}(c)\cup H=H`이다. 5단계와 합치면 $`\mathrm{live}(c,H)\subseteq H`이다.

이로써 세 가지 포함 관계가 증명된다. $`\square`

이 증명은 20이라는 숫자도, 반복이 어느 전고정점을 찾았는지에 관한 사실도 쓰지 않는다. $`D`의 선택은 오직 두 번째 경우의 (1), (2)와 4단계에서만 중요하다(연습문제 A.6.3). 부록 A.7은 §A.6.2에서 설명한 대로 이 세 포함 관계를 사용한다. (1)은 증명의 두 반복문 경우 모두에서 가드 값을 비교하는 데, (2)는 반복문 종료 경우에, (3)은 반복 경우에 쓴다.

여기서 연산자는 이름 집합 위에서 작용한다. $`F(H)\subseteq H`를 만족하는 집합은 반복문을 한 바퀴 더 돌 때 요구되는 모든 것을 포함한다. 그러한 집합이 작을수록 변환이 더 많은 대입을 지울 수 있다. 제거의 안전성에는 위의 세 포함 관계만 있으면 된다. 이 지점이 분석과 [§8.5의 반복문 표시](chapter-08/index.html#ch08-s5)가 갈리는 곳이다. 그곳에서는 최소 고정점의 선택이 입력에 결과가 있는지 여부를 결정한다.

# 연습문제
%%%
tag := "app-a6-s4"
number := false
%%%

*A.6.1.* 아무것도 관찰하지 않는 $`L=\varnothing`으로 도입부 반복문을 보라. $`\mathrm{live}(W,\varnothing)`을 계산하라. 왜 여기에 $`g`가 들어가는가?

*A.6.2.* 새 이름 $`u,v`를 써서 도입부 반복문 본체의 끝에 대입 $`u:=v`를 덧붙이고 $`L=\{z\}`를 유지하라. $`\mathrm{live}(W,\{z\})`와 대체 집합 $`D`를 계산하라. 연료가 20이 아니라 2였다면 반복은 어느 집합을 돌려주겠는가? 그 집합에 대해 세 포함 관계를 확인하라.

*A.6.3.* 정의 A.6.3에서 대체 집합을 $`\varnothing`으로 바꾸고 연료를 2로 두자. $`L=\{z\}`인 도입부 반복문에 대한 결과를 계산하라. 정리 A.6.6의 어느 포함 관계가 실패하는가? 증명의 어느 단계가 깨지는가?

*심화 문제.* 본체의 처음 두 대입을 바꾸어 $`L=\{z\}`와 함께 $`W'=\mathsf{while}\ 0<g\ \mathsf{do}\ (y:=x;\ z:=y;\ g:=g-1)`을 생각하자. 루프 머리 집합을 계산하라. 어느 초기 값이 빠지는가? 생존 전달 함수와 반복문 실행 양쪽 모두로 답을 정당화하라.

::::proofExercise
반복이 $`F`의 전고정점에서 멈추는 경우와 대체 집합 $`D`를 돌려주는 경우 모두에 대해 포함 관계 (3), 곧 $`\mathrm{live}(c,H)\subseteq H`를 증명하라.

:::disclosure
증명 개요

연료에 대한 귀납법으로 증명한 보조정리 A.6.4(a)는 제한 반복이 $`F`의 전고정점 또는 대체 집합 $`D`를 돌려줌을 말한다. 전고정점에서는 $`F(H)`가 세 좌변의 합집합이므로 $`F(H)\subseteq H`가 세 포함 관계를 모두 포함한다. 대체 집합에서는 $`H=\mathrm{FV}(b)\cup\mathrm{RV}(c)\cup L`이 정의상 처음 두 좌변을 포함하고, 모든 집합 $`X`에 대해 $`\mathrm{live}(c,X)\subseteq\mathrm{RV}(c)\cup X`임을 말하는 보조정리 A.6.5가 세 번째를 준다. 보조정리 A.6.5는 귀납 성질 안에서 관찰 집합을 양화한 뒤 명령에 대한 구조적 귀납법으로 증명하며, 그 반복문 경우에서는 보조정리 A.6.4(b)를 쓴다.
:::
::::

# 세미나 읽기
%%%
tag := "app-a6-s5"
number := false
%%%

*정의 · 10분.* 도입부 반복문의 본체에 대해 마지막 대입부터 첫 대입까지 거슬러 올라가며 $`\mathrm{live}(c,\{g,y,z\})`를 계산하라. 각 단계가 정의 A.6.2의 어느 절을 쓰는지 말하라.

*함께 증명 · 30분.* 검사가 통과할 때까지 $`X_0,\ldots,X_3`을 계산하고 $`X_3`에서 세 포함 관계를 확인하라. 이어서 대체 집합에 보조정리 A.6.5를 써서, 보조정리 A.6.4(a)의 두 경우 모두에 대해 정리 A.6.6의 포함 관계 (3)을 증명하라.

*증명 검토 · 20분.* 연료 2로 연습문제 A.6.2를 풀고 각 확인을 포함 관계 (3)의 증명 단계와 짝지어라. 연습문제 A.6.3으로 대체 집합이 필요한 단계를 찾아라. 보조정리 A.6.5의 반복문 경우에서는 어느 집합에서 귀납가정을 적용하는지 말하라.

*진행자 힌트.* 관찰 집합 $`L`은 고정해 두라. 반복하는 동안 바뀌는 집합은 루프 머리에 대한 추측이다.

# 해답과 더 읽을거리
%%%
tag := "app-a6-s6"
number := false
%%%

*A.6.1.* 여기서는 $`F(X)=\{g\}\cup\mathrm{live}(c,X)`이다. 먼저 $`F(\varnothing)=\{g\}`이다. $`X_1=\{g\}`에서 대입 $`g:=g-1`은 $`\{g\}`를 유지하고, $`y:=x`와 $`z:=y`의 대상 변수는 죽은 상태이므로 $`F(X_1)=\{g\}\subseteq X_1`이다. 결과는 $`\{g\}`이다. 포함 관계 (1)이 요구하는 대로 $`F`가 $`\mathrm{FV}(b)`를 더하므로 $`X_0` 이후의 모든 추측에 이름 $`g`가 들어간다. 루프 머리에서 $`g`의 값이 일치하는 두 실행은 같은 가드 판정을 내리므로 같은 횟수만큼 반복한다. 종료 자체를 비교하기 때문에 아무것도 관찰하지 않을 때도 이는 중요하다. $`\mathsf{while}\ 0<g\ \mathsf{do\ skip}`의 경우 $`g=0`인 상태에는 종료하는 실행이 있지만 $`g=1`인 상태에는 없다. 부록 A.7은 원래 프로그램이 종료할 때마다 변환된 프로그램도 종료함을 증명한다.

*A.6.2.* 이름 $`u`는 관찰되지도 읽히지도 않으므로 어떤 추측에도 들어가지 않는다. $`u:=v`의 절은 인자를 그대로 돌려주므로 $`v`는 결코 더해지지 않는다. 반복은 §A.6.2와 같고 $`\{g,x,y,z\}`를 돌려준다. 대체 집합은 $`D=\{g\}\cup\{g,v,x,y\}\cup\{z\}=\{g,v,x,y,z\}`이다. 연료가 2이면 반복은 $`X_1=\{g,z\}`와 $`X_2=\{g,y,z\}`를 계산한 뒤 연료 0에 닿아 $`D`를 돌려준다. 확인하자. $`\{g\}\subseteq D`이고 $`\{z\}\subseteq D`이다. 본체 끝에서부터 거슬러 올라가면 $`u\notin D`이므로 $`u:=v`는 $`D`를 그대로 두고, $`g:=g-1`도 그대로 두며, $`y:=x`는 $`\{g,v,x,z\}`를, $`z:=y`는 $`\{g,v,x,y\}\subseteq D`를 준다. 이것이 포함 관계 (3) 증명의 4–6단계다. 대체 집합은 죽은 대입만 읽는 $`v`까지 남긴다. 결과는 안전하지만 덜 정밀하다.

*A.6.3.* 반복은 다시 $`X_2`에서 연료 0에 닿고 이번에는 $`\varnothing`을 돌려준다. $`\{g\}\not\subseteq\varnothing`이므로 포함 관계 (1)이 실패하고, $`\{z\}\not\subseteq\varnothing`이므로 (2)도 실패한다. 포함 관계 (3)만 $`\mathrm{live}(c,\varnothing)=\varnothing` 때문에 성립한다. 증명에서는 두 번째 경우가 깨진다. $`H=D`가 더 이상 $`\mathrm{FV}(b)`, $`L`, $`\mathrm{RV}(c)`를 포함하지 않으므로 (1), (2)의 논증과 4단계가 실패한다. $`\varnothing` 위에서 일치하는 두 상태는 $`g`에서 다를 수 있고, 그러면 실행의 반복 횟수가 달라질 수 있다. 또한 $`z`에서도 다를 수 있으므로 즉시 종료하더라도 결과가 달라진다.

*심화 문제.* $`\varnothing`에서 시작한다. 가드와 종료가 $`X_1=\{g,z\}`를 준다. 다음 차례에 $`g:=g-1`은 $`\{g,z\}`를 유지하고, $`z:=y`는 $`\{g,y\}`를, $`y:=x`는 $`\{g,x\}`를 준다. 가드와 종료를 합치면 $`X_2=\{g,x,z\}`이다. 새 본체 $`c'`에 대한 다음 차례는 다음과 같다.

$$`\{g,x\}\xleftarrow{\ y:=x\ }\{g,x,y\}\xleftarrow{\ z:=y\ }\{g,x,z\}\xleftarrow{\ g:=g-1\ }\{g,x,z\}=X_2,`

따라서 $`F(X_2)=\{g,z\}\cup\{g,x\}=X_2`이고 루프 머리 집합은 $`\{g,x,z\}`이다. 이전 $`y`는 빠져 있다. 매 반복마다 $`z`가 그 값을 읽기 전에 $`y`에 대한 대입이 그것을 덮어쓰기 때문이다. 즉시 종료하면 여전히 이전 $`z`를 돌려주고, 한 번 이상 반복하면 이전 $`x`가 $`z`에 남는다. 초기 $`y`만 바꾸어서는 최종 $`z`를 바꿀 수 없다. 원래 순서에서는 $`g=1`에서의 실행이 초기 $`y`를 $`z`에 복사했다. 이 연습문제는 순차 명령 절에서 두 전달 함수의 순서를 점검한다.

*더 읽을거리 · 최소 전고정점.* $`X\subseteq Y`일 때 $`F(X)\subseteq F(Y)`이면 $`F`를 _단조_라 한다. 단조인 $`F`에서는 추측들이 증가하여 $`X_k\subseteq X_{k+1}`이 되고, 모든 전고정점 $`P`는 모든 추측을 포함한다. 곧 $`X_0=\varnothing\subseteq P`이고 $`X_k\subseteq P`이면 $`X_{k+1}=F(X_k)\subseteq F(P)\subseteq P`이다. 따라서 검사가 $`X_k`에서 성공하면 집합 $`X_k`는 $`F`의 최소 전고정점이자 고정점이다. Nipkow와 Klein(_Concrete Semantics_ §10.4)은 반복문 절을 이 최소 집합으로 정의하고, 자기 전달 함수가 단조임을 증명한 뒤(보조정리 10.30) $`\varnothing`에서 시작하는 반복으로 그 집합을 계산한다(보조정리 10.32). 그들은 단계 수를 본체의 읽는 변수 개수에 1을 더한 값으로 한정한다. 그들의 “pre-fixpoint”와 우리의 “전고정점”은 둘 다 $`F(P)\subseteq P`를 뜻한다(Leroy 강의는 같은 부등식에 “post-fixed point”를 쓴다). Leroy 강의 §9.1은 일반 명제를 증명한다. 무한히 엄격히 증가하는 사슬이 없는 순서에서 최소 원소부터 단조 함수를 반복하면 모든 전고정점 아래에 놓이는 고정점에 도달한다. 정리 A.6.6에는 이 중 아무것도 필요하지 않다. 단조성도, 최소성도, 단계 수의 상한도 필요 없다.

*더 읽을거리 · 한 번 훑기 생존성.* _Concrete Semantics_ §10.3은 먼저 대상 변수가 죽은 상태여도 우변을 생존으로 보는 더 단순한 대입 절 $`\mathrm{FV}(e)\cup(L\smallsetminus\{x\})`를 쓴다. 이 절에서는 반복문에 한 번 훑기만 해도 충분하다. 곧 집합 $`\mathrm{FV}(b)\cup L\cup\mathrm{live}(c,L)`이 포함 관계 (3)을 만족한다(CS 보조정리 10.16). 정의 A.6.2의 절에서는 한 번 훑은 집합이 포함 관계 (3)을 어길 수 있다. CS 예 10.22는 $`\mathsf{while}\ 0<x\ \mathsf{do}\ (x:=y;\ y:=z)`와 $`L=\{x\}`를 든다. 한 번 훑으면 $`\{x,y\}`를 얻지만, $`\{x,y\}`에 대한 본체 전달 함수의 결과는 $`\{y,z\}`이다. 이것이 반복문 절이 반복 계산을 하는 이유다.

*더 읽을거리 · 넓히기.* 고정된 프로그램의 이름들에 대해서는 집합들의 엄격히 증가하는 사슬이 유한 개의 이름만 더할 수 있다. 반면 상한이 없는 카운터의 구간 분석은 $`[0,0]`, $`[0,1]`, $`[0,2]`처럼 끝없이 이어질 수 있다. 넓히기(widening)는 커지는 위쪽 끝점을 $`+\infty`로 바꾸어 도달 가능한 모든 값을 계속 덮으면서도 반복이 강제로 멈추게 한다. 이는 정의 A.6.3의 대체 집합과는 다른 방식으로 수렴 문제에 답한다. _Concrete Semantics_ §13.9를 보라.

*더 읽을거리 · 출처.* Xavier Leroy의 _Compiler Verification_ 강의 Lean 포트 §10(생존 분석과 죽은 코드 제거)과 §9.1(고정점 계산), 그리고 Nipkow와 Klein의 _Concrete Semantics_ §§10.3–10.4(164–177쪽)다. [Leroy 강의의 생존 분석](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean) · [Leroy 강의의 고정점](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Fixpoints.lean) · [Concrete Semantics, §10.3, p. 164](https://concrete-semantics.org/concrete-semantics.pdf#page=174)

# 출처와 형식화
%%%
tag := "app-a6-notes"
number := false
%%%

Xavier Leroy의 _Compiler Verification_ 강의의 생존 분석(Lean 포트의 §10.1)이다. 정의 A.6.1–A.6.3은 그 정의들이고, 보조정리 A.6.4–A.6.5와 정리 A.6.6은 그 결과들이다. 강의의 Lean 형식화는 유한 집합에 관한 한 가지 성질을 공리로 받아들인다. 곧 이름이 합집합에 속할 필요충분조건은 두 집합 가운데 하나에 속하는 것이다. Nipkow와 Klein은 반복문 절을 최소 고정점으로 정의하고, 그것이 같은 세 포함 관계인 그들의 제약 (10.1)을 만족함을 밝힌다. [출처와 증명 참고 문헌](imp-card/index.html#imp-sources) · [Concrete Semantics, §10.4, p. 172](https://concrete-semantics.org/concrete-semantics.pdf#page=182)

* *보조정리 A.6.4.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`fixpoint_charact'`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L80), [`fixpoint_upper_bound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L88) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *보조정리 A.6.5.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`live_upper_bound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L117) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *정리 A.6.6.* CS §10.4에 대응한다. 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`live_while_charact`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Deadcode.lean#L123) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
