-- English SHA-256: 7a5cee488ad8f726afef5cf900a053987c94797501903f0c10b4992cf7f6649f
-- Terminology SHA-256: 888a83bab77a6926c869089b9ea129cf29d813c1770d2d5c8798ac23c0ec3e38

import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "추상 해석과 분석 건전성" =>
%%%
tag := "app-a4"
file := "appendix-a4"
number := false
%%%

:::chapterGuide
*이 부록에서.* 부록 A · IMP 정적 분석 보존 트랙(A.4–A.7)이다. [13장 §13.5](chapter-13/index.html#ch13-s5)에 요약되어 있다.

*선수 지식.* [2–6장](chapter-02/index.html)(그리고 정보 순서와 대조하기 위해 [7장](chapter-07/index.html)).

*이어지는 내용.* [부록 A.5](appendix-a5/index.html)는 여기서 증명하는 건전성 정리로 상수 전파를 정당화한다. 기계로 검사하는 더 깊은 분석과 최적화는 `lean4-compiler-verification`에서 이어진다.
:::

아무 정보도 알려지지 않은 상태에서 명령 `if y ≤ 0 then (x := 7; z := 0) else (x := 7; z := 1)`을 실행한다고 하자. 어느 가지로 갈지는 $`y`의 값이 정한다. 컴파일러는 그 값을 모르므로 가지를 고를 수 없다. 그래도 종료하는 모든 실행은 $`x`의 값이 7인 상태에서 끝난다. 따라서 그 뒤에 오는 `w := x + 1`은 `w := 8`로 컴파일할 수 있다. 만약 두 번째 가지가 $`x`에 8을 대입했다면 “$`x`는 7이다”라는 주장은 어떤 실행에서는 거짓이 된다. 이 부록은 “알려져 있다”는 뜻을 정밀하게 정의하고, 모든 명령에 대해 알려진 사실을 계산하며, 그 사실이 모든 최종 상태에서 성립함을 증명한다. 부록 A.5는 이 사실들을 써서 프로그램을 다시 쓴다.

# A.4.1 추상 상태
%%%
tag := "app-a4-s1"
number := false
%%%

위의 조건문 뒤에서 분석은 하나의 사실 $`x=7`만 기록하고 $`y`나 $`z`에 대해서는 아무것도 기록하지 않아야 한다. 이러한 사실들의 유한 목록은 상태들의 집합을 기술한다.

*정의 A.4.1 (추상 상태와 구체화).* *추상 값*은 정수이거나 “알 수 없음”으로 읽는 기호 $`\top`이다. $`\mathbb Z^{\top}=\mathbb Z\cup\{\top\}`으로 쓴다. *추상 상태*는 유한 개의 이름을 제외한 모든 이름 $`x`에서 $`A(x)=\top`인 함수 $`A:\mathrm{Name}\to\mathbb Z^{\top}`이다. 추상 상태들의 집합을 $`\Sigma^{\sharp}`로 쓴다. $`A`의 *항목*은 $`A(x)=n\in\mathbb Z`인 쌍 $`x\mapsto n`이다. 추상 상태는 $`\{x\mapsto7\}`처럼 그 항목들을 나열하여 적는다. 추상 상태 $`\{\}`에는 항목이 없다. 갱신 $`A[x\mapsto a]`는 상태의 갱신(A.2)과 같이 정의한다. $`a=\top`이면 $`x`에 대한 항목을 제거한다. $`A`의 *구체화*는 다음 상태 집합이다.

$$`\gamma(A)=\{\,\sigma\in\Sigma\mid\sigma(x)=n\ \text{for every entry}\ x\mapsto n\ \text{of}\ A\,\}.`

$`\sigma\in\gamma(A)`일 때 $`A`가 $`\sigma`를 *기술한다*고 한다. 예를 들어 $`\gamma(\{x\mapsto7\})`은 다른 이름의 값이 무엇이든 $`\sigma(x)=7`인 상태들의 집합이고, $`\gamma(\{\})=\Sigma`이다.

$`A_1=\{x\mapsto3,\ y\mapsto5\}`와 $`A_2=\{x\mapsto3\}`을 보자. $`A_2`의 모든 항목은 $`A_1`의 항목이다. $`A_1`이 기술하는 상태는 $`x`에서 3을 가지므로 $`A_2`도 그 상태를 기술한다. 반면 $`x`가 3이고 $`y`가 8인 상태는 $`A_2`가 기술하지만 $`A_1`은 기술하지 않는다. 이처럼 $`A_1`은 더 많은 사실을 기록하고 더 적은 상태를 기술한다.

*정의 A.4.2 (정밀도 순서와 이음).* 추상 값 $`a,a'`에 대해 다음을 정의한다.

$$`a\sqsubseteq a'\quad\text{means}\quad a'=\top\ \text{or}\ a=a'.`

추상 상태에 대해서는 모든 이름 $`x`에서 $`A(x)\sqsubseteq A'(x)`일 때 $`A\sqsubseteq A'`으로 정의한다. 동치로, $`A'`의 모든 항목이 $`A`의 항목일 때이다. 두 가지의 정보를 합칠 때는 양쪽이 같은 정수를 알고 있으면 그 정수를 유지하고, 그렇지 않으면 “알 수 없음”을 기록한다. 이 연산인 추상 값의 *이음*은 $`a=a'`이면 $`a\sqcup a'=a`이고, 그렇지 않으면 $`a\sqcup a'=\top`이다. 추상 상태의 이음은 이름별로 취한다. 곧 $`(A\sqcup A')(x)=A(x)\sqcup A'(x)`이다. 그 항목들은 $`A`와 $`A'`에 공통인 항목들이다.

$`A\sqsubseteq A'`은 “$`A`는 $`A'`만큼 또는 그보다 더 정밀하다”로 읽는다. 더 작은 쪽이 더 많은 항목을 기록하고 더 적은 상태를 기술한다. 앞선 예에서는 $`A_1\sqsubseteq A_2`이다. 가장 큰 추상 상태는 $`\{\}`이다. 아무것도 기록하지 않으며 모든 상태를 기술한다. 이 순서는 [7장 정의 7.10](chapter-07/index.html#ch07-s4)의 정보 순서를 뒤집어 놓은 모양이다. 그곳에서는 $`\bot`이 가장 작고 더 작은 결과가 더 적은 정보를 담지만, 여기서는 $`\top`이 가장 크고 더 작은 추상 상태가 더 많은 정보를 담는다.

도입부 예에서 두 가지는 각각 $`\{x\mapsto7,\ z\mapsto0\}`과 $`\{x\mapsto7,\ z\mapsto1\}`로 끝난다. 둘의 이음은 $`\{x\mapsto7\}`이며, 둘보다 위에 놓인다. 둘보다 위에 있는 임의의 추상 상태는 공통 항목만 가질 수 있으므로 이음보다 위에 놓인다. 이음은 어느 한 가지의 결과가 기술하는 모든 상태를 기술하며, 그 이상도 기술한다. 예컨대 $`x`가 7이고 $`z`가 5인 상태는 이음이 기술하지만 두 가지의 결과 가운데 어느 쪽도 기술하지 않는다.

$`\sqsubseteq` 순서에서 위로 갈수록 구체 정보가 줄어든다. x가 7이고 z가 0인 분기와 x가 7이고 z가 1인 분기를 이음으로 합치면 z에 관한 정보가 사라진다. 합친 표는 z가 99인 상태도 허용한다. 허용한 상태를 어느 분기에서도 실제로 만나지 않을 수 있다.

*보조정리 A.4.3 (순서, 이음, 구체화).* 모든 추상 상태 $`A,A'`에 대해 다음이 성립한다. (a) $`A\sqsubseteq A'`이면 $`\gamma(A)\subseteq\gamma(A')`이다. (b) $`A\sqsubseteq A\sqcup A'`이고 $`A'\sqsubseteq A\sqcup A'`이다. (c) $`A\sqsubseteq\{\}`이다.

*증명.* (a) $`\sigma\in\gamma(A)`라 하고 $`x\mapsto n`을 $`A'`의 항목이라 하자. 이는 $`A`의 항목이기도 하므로 $`\sigma(x)=n`이다. (b) $`A\sqcup A'`의 모든 항목은 $`A`의 항목이자 $`A'`의 항목이다. (c) $`\{\}`에는 항목이 없다. $`\square`

# A.4.2 추상 전이
%%%
tag := "app-a4-s2"
number := false
%%%

$`A=\{x\mapsto7\}`이라 하자. $`A`가 기술하는 모든 상태에서 식 $`x+1`의 값은 8이다. $`A`가 $`y`에 대해 아무것도 기록하지 않으므로 식 $`x+y`의 값은 알려져 있지 않다. 가드 $`y\le0`도 알려진 값이 없으므로 도입부 조건문의 분석은 두 가지를 모두 고려해야 한다.

*정의 A.4.4 (추상 평가).* 추상 상태 $`A`에 대해 추상 평가는 A.3을 따른다.

$$`\begin{aligned}
\mathrm{eval}^{\sharp}(n,A)&=n \qquad \mathrm{eval}^{\sharp}(x,A)=A(x)\\
\mathrm{eval}^{\sharp}(e_1+e_2,A)&=n_1+n_2 \qquad \mathrm{eval}^{\sharp}(e_1-e_2,A)=n_1-n_2.
\end{aligned}`

둘째 줄에서는 $`n_1=\mathrm{eval}^{\sharp}(e_1,A)`와 $`n_2=\mathrm{eval}^{\sharp}(e_2,A)`가 모두 정수여야 한다. 어느 한쪽이라도 $`\top`이면 합과 차는 $`\top`으로 평가된다. 가드의 추상 값 $`B^{\sharp}(b,A)`는 $`\mathsf{true}`, $`\mathsf{false}`, $`\top` 가운데 하나이다. 상수는 자기 자신의 값을 낸다. 비교식은 두 피연산자의 값이 모두 정수일 때 그 둘을 비교한다. 부정은 참과 거짓을 바꾼다. 논리곱은 두 피연산자가 모두 참 또는 거짓 값을 가질 때 계산한다. 그 밖의 모든 경우에는 결과가 $`\top`이다.

*보조정리 A.4.5 (추상 평가의 건전성).* $`\sigma\in\gamma(A)`라 하자. 모든 식 $`e`와 정수 $`n`에 대해, $`\mathrm{eval}^{\sharp}(e,A)=n`이면 $`\mathrm{eval}(e,\sigma)=n`이다. 모든 가드 $`b`에 대해, $`B^{\sharp}(b,A)`가 $`\mathsf{true}` 또는 $`\mathsf{false}`이면 $`B(b,\sigma)=B^{\sharp}(b,A)`이다.

*증명.* $`Q(e)\coloneqq\forall n,\ \mathrm{eval}^{\sharp}(e,A)=n\Rightarrow\mathrm{eval}(e,\sigma)=n`을 두고 $`e`에 대한 구조적 귀납법으로 증명한다. 리터럴에서는 양변 모두 그 리터럴이다. 변수에서는 $`\mathrm{eval}^{\sharp}(x,A)=n`이 $`x\mapsto n`이 $`A`의 항목임을 뜻하므로 $`\sigma(x)=n`이다. 합이 정수 값 $`n`을 가지면 두 피연산자도 $`n=n_1+n_2`인 정수 값 $`n_1,n_2`를 갖는다. 그러면 $`Q(e_1)`과 $`Q(e_2)`로 $`\mathrm{eval}(e_1,\sigma)=n_1`과 $`\mathrm{eval}(e_2,\sigma)=n_2`를 얻고, A.3에 의해 $`\mathrm{eval}(e_1+e_2,\sigma)=n`이다. 차도 마찬가지다. 가드에 대해서는 $`b`에 대한 구조적 귀납법을 쓴다. 비교식에서는 식에 대한 결과를 쓰고, 부정과 논리곱에서는 피연산자에 대한 귀납가정을 쓴다. $`\square`

도입부 명령을 $`\{\}`에서 시작해 분석하자. 첫 번째 가지는 $`\{x\mapsto7\}`을 거쳐 $`\{x\mapsto7,\ z\mapsto0\}`을 내놓는다. 두 번째 가지는 $`\{x\mapsto7,\ z\mapsto1\}`을 내놓는다. $`\mathrm{eval}^{\sharp}(y,\{\})=\top`이므로 가드의 추상 값은 $`\top`이고, 결과는 이음 $`\{x\mapsto7\}`이다. 이어지는 `w := x + 1` 뒤의 추상 상태는 $`\{x\mapsto7,\ w\mapsto8\}`이다.

*정의 A.4.6 (추상 전이).* 명령 $`c`의 추상 전이 $`f^{\sharp}_{c}:\Sigma^{\sharp}\to\Sigma^{\sharp}`는 $`c`에 대한 구조적 재귀로 정의한다. $`I=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`에 대해,

$$`\begin{aligned}
f^{\sharp}_{\mathsf{skip}}(A)&=A\\
f^{\sharp}_{x:=e}(A)&=A[x\mapsto\mathrm{eval}^{\sharp}(e,A)]\\
f^{\sharp}_{c_1;c_2}(A)&=f^{\sharp}_{c_2}(f^{\sharp}_{c_1}(A))\\
f^{\sharp}_{I}(A)&=f^{\sharp}_{c_1}(A)\quad\text{if }B^{\sharp}(b,A)=\mathsf{true}\\
f^{\sharp}_{I}(A)&=f^{\sharp}_{c_2}(A)\quad\text{if }B^{\sharp}(b,A)=\mathsf{false}\\
f^{\sharp}_{I}(A)&=f^{\sharp}_{c_1}(A)\sqcup f^{\sharp}_{c_2}(A)\quad\text{if }B^{\sharp}(b,A)=\top.
\end{aligned}`

$`W=\mathsf{while}\ b\ \mathsf{do}\ c`와 추상 상태 $`A`에 대해서는 $`\Phi_A(X)=A\sqcup f^{\sharp}_{c}(X)`로 놓고 반복열 $`X_0=A`와 $`X_{j+1}=\Phi_A(X_j)`를 정의한다. 그러면 $`X_{j+1}=X_j`인 가장 작은 $`j<20`에 대해 $`f^{\sharp}_{W}(A)=X_j`이다. 그러한 $`j`가 없으면 $`f^{\sharp}_{W}(A)=\{\}`이다. 각 반복 단계는 진입 추상 상태 $`A`와 본체를 한 번 더 추상 실행한 결과를 이음한다. 반복문의 가드는 쓰지 않는다. 반복문 절은 $`A`가 아닌 다른 추상 상태에서 $`f^{\sharp}_{c}`를 적용하는데, 이는 본체에 대한 재귀가 제공한다.

`x := 0; y := 5; while x ≤ 10 do x := x + 1`을 보자. 반복문은 $`A=\{x\mapsto0,\ y\mapsto5\}`에서 시작한다. 본체는 $`f^{\sharp}_{c}(X_0)=\{x\mapsto1,\ y\mapsto5\}`를 주므로 $`X_1=A\sqcup\{x\mapsto1,\ y\mapsto5\}=\{y\mapsto5\}`이다. $`X_1`에는 $`x`에 대한 항목이 없으므로 $`f^{\sharp}_{c}(X_1)=\{y\mapsto5\}`이고 $`X_2=\{y\mapsto5\}=X_1`이다. 따라서 $`f^{\sharp}_{W}(A)=\{y\mapsto5\}`이다. 모든 실행은 $`x`가 11이고 $`y`가 5인 상태에서 끝나며, 이 결과가 그 상태를 기술한다. $`A`의 항목 $`x\mapsto0`은 첫 번째 반복 전에만 성립하므로 반복 과정에서 제거된다.

*보조정리 A.4.7 (반복문 결과).* $`W=\mathsf{while}\ b\ \mathsf{do}\ c`라 하고, $`A`를 추상 상태, $`X=f^{\sharp}_{W}(A)`라 하자. 그러면 $`\Phi_A(X)\sqsubseteq X`이다.

*증명.* $`X_{j+1}=X_j`인 $`X=X_j`이면 $`\Phi_A(X)=X_{j+1}=X`이고 $`\sqsubseteq`는 반사적이다. 그렇지 않으면 $`X=\{\}`이므로 보조정리 A.4.3(c)가 적용된다. $`\square`

보조정리 A.4.3(b)에 의해 $`A\sqsubseteq\Phi_A(X)`이고 $`f^{\sharp}_{c}(X)\sqsubseteq\Phi_A(X)`이다. 보조정리 A.4.3(a)는 이 사실들과 보조정리 A.4.7을 $`\gamma(A)\subseteq\gamma(\Phi_A(X))\subseteq\gamma(X)`와 $`\gamma(f^{\sharp}_{c}(X))\subseteq\gamma(\Phi_A(X))\subseteq\gamma(X)`로 바꾼다. 이렇게 얻은 두 포함 관계에 이름을 붙인다.

$$`\gamma(A)\subseteq\gamma(X)\quad\text{(entry)},\qquad \gamma(f^{\sharp}_{c}(X))\subseteq\gamma(X)\quad\text{(preservation)}.`

앞의 예에서는 $`X=\{y\mapsto5\}`이고 $`f^{\sharp}_{c}(X)=X`이다. 20회라는 상한은 정밀도에만 영향을 미친다. $`X_0,\ldots,X_{19}` 가운데 어느 것도 안정되지 않더라도 결과 $`\{\}`은 여전히 보조정리 A.4.7을 만족한다.

# A.4.3 분석의 건전성
%%%
tag := "app-a4-s3"
number := false
%%%

도입부 예에서 $`\sigma(y)=3`인 상태로 시작하는 실행은 두 번째 가지를 따라가며 $`x`가 7, $`z`가 1인 상태에서 끝난다. 분석 결과 $`\{x\mapsto7\}`은 이 최종 상태를 기술한다. 정리 A.4.8은 이 사실이 모든 명령, 종료하는 모든 실행, 그리고 초기 상태를 기술하는 모든 추상 상태에서 성립함을 진술한다.

*정리 A.4.8 (분석 건전성).* 모든 명령 $`c`, 상태 $`\sigma,\sigma'`, 추상 상태 $`A`에 대해, $`\sigma\vdash c\Downarrow\sigma'`이고 $`\sigma\in\gamma(A)`이면 $`\sigma'\in\gamma(f^{\sharp}_{c}(A))`이다.

모든 명령 $`c`에 대해 다음 성질 $`P(c)`를 구조적 귀납법으로 증명한다.

$$`P(c)\coloneqq\forall\sigma,\sigma',A,\ \bigl(\sigma\vdash c\Downarrow\sigma'\ \land\ \sigma\in\gamma(A)\bigr)\Rightarrow\sigma'\in\gamma(f^{\sharp}_{c}(A)).`

*skip과 대입.* skip의 경우 역전으로 $`\sigma'=\sigma`를 얻고 $`f^{\sharp}_{\mathsf{skip}}(A)=A`이다. $`x:=e`의 경우 역전으로 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`를 얻는다. $`y\mapsto n`을 $`A[x\mapsto\mathrm{eval}^{\sharp}(e,A)]`의 항목이라 하자. $`y=x`이면 $`\mathrm{eval}^{\sharp}(e,A)=n`이고 보조정리 A.4.5에 의해 $`\sigma'(x)=\mathrm{eval}(e,\sigma)=n`이다. $`y\neq x`이면 $`y\mapsto n`은 $`A`의 항목이므로 $`\sigma'(y)=\sigma(y)=n`이다.

*순차 명령.* $`c=c_1;c_2`라 하자. $`\sigma\vdash c_1;c_2\Downarrow\sigma'`이고 $`\sigma\in\gamma(A)`라 가정한다. 역전으로 $`\sigma\vdash c_1\Downarrow\sigma_1`과 $`\sigma_1\vdash c_2\Downarrow\sigma'`을 만족하는 상태 $`\sigma_1`을 얻는다. $`\sigma,\sigma_1,A`에서 $`P(c_1)`을 적용해 $`\sigma_1\in\gamma(f^{\sharp}_{c_1}(A))`를 얻는다. 이어서 $`\sigma_1,\sigma'`과 추상 상태 $`f^{\sharp}_{c_1}(A)`에서 $`P(c_2)`를 적용해 $`\sigma'\in\gamma(f^{\sharp}_{c_2}(f^{\sharp}_{c_1}(A)))=\gamma(f^{\sharp}_{c_1;c_2}(A))`를 얻는다. 두 번째 귀납가정은 $`A`가 아닌 다른 추상 상태에서 쓰인다. 이것이 $`P(c)` 안에서 $`A`를 양화하는 이유다.

*조건문.* $`c=I=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`라 하자. 귀납가정은 다음과 같다. 속박된 상태는 $`\sigma'',\sigma'''`으로, 속박된 추상 상태는 $`A'`으로 적는다.

$$`\begin{aligned}
P(c_1)&:\quad\forall\sigma'',\sigma''',A',\ \bigl(\sigma''\vdash c_1\Downarrow\sigma'''\land\sigma''\in\gamma(A')\bigr)\Rightarrow\sigma'''\in\gamma(f^{\sharp}_{c_1}(A')),\\
P(c_2)&:\quad\forall\sigma'',\sigma''',A',\ \bigl(\sigma''\vdash c_2\Downarrow\sigma'''\land\sigma''\in\gamma(A')\bigr)\Rightarrow\sigma'''\in\gamma(f^{\sharp}_{c_2}(A')).
\end{aligned}`

1. $`\sigma,\sigma',A`를 고정한다. $`D:\sigma\vdash I\Downarrow\sigma'`과 $`\sigma\in\gamma(A)`를 가정한다. 보일 것은 $`\sigma'\in\gamma(f^{\sharp}_{I}(A))`이다.
2. A.5에서 조건문에 대한 규칙은 조건문 규칙 하나뿐이다. $`D`의 역전으로 $`\sigma\vdash k\Downarrow\sigma'`을 얻는다. 여기서 $`k`는 $`B(b,\sigma)=\mathsf{true}`이면 $`c_1`, $`B(b,\sigma)=\mathsf{false}`이면 $`c_2`이다.
3. $`\sigma''=\sigma`, $`\sigma'''=\sigma'`, $`A'=A`로 $`P(k)`를 적용한다. 그러면 $`\sigma'\in\gamma(f^{\sharp}_{k}(A))`를 얻는다.
4. $`B^{\sharp}(b,A)=\mathsf{true}`인 경우. $`\sigma\in\gamma(A)`에 보조정리 A.4.5를 적용하면 $`B(b,\sigma)=\mathsf{true}`이다. 따라서 $`k=c_1`이고, 정의 A.4.6에 의해 $`f^{\sharp}_{I}(A)=f^{\sharp}_{c_1}(A)=f^{\sharp}_{k}(A)`이다. 3단계가 곧 보일 주장이다.
5. $`B^{\sharp}(b,A)=\mathsf{false}`인 경우. 같은 방식으로 $`B(b,\sigma)=\mathsf{false}`, $`k=c_2`, $`f^{\sharp}_{I}(A)=f^{\sharp}_{k}(A)`이다.
6. $`B^{\sharp}(b,A)=\top`인 경우. 그러면 $`f^{\sharp}_{I}(A)=f^{\sharp}_{c_1}(A)\sqcup f^{\sharp}_{c_2}(A)`이다. $`k`가 $`c_1`이든 $`c_2`이든 보조정리 A.4.3(b)에 의해 $`f^{\sharp}_{k}(A)\sqsubseteq f^{\sharp}_{I}(A)`이다. 보조정리 A.4.3(a)는 이를 $`\gamma(f^{\sharp}_{k}(A))\subseteq\gamma(f^{\sharp}_{I}(A))`로 바꾼다. 3단계와 합치면 $`\sigma'\in\gamma(f^{\sharp}_{I}(A))`이다.

6단계에서는 어느 가지가 실행되었는지 알 필요가 없다. 분석은 가드의 값을 $`\top`으로 보지만, 실행은 확정된 $`B(b,\sigma)`를 계산한다. 2단계의 역전이 이미 실행된 가지를 정해 주며, 이음은 두 가지 결과 모두의 위에 놓인다. 4단계와 5단계에서는 보조정리 A.4.5가 다른 가지의 실행을 배제한다. $`A`로부터 알려진 가드 값은 $`A`가 기술하는 모든 상태에서의 값이기 때문이다.

*반복문.* $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이라 하자($`c`가 전체 명령을 가리키므로 본체는 $`c_1`로 쓴다). 그러면 $`\Phi_A(X)=A\sqcup f^{\sharp}_{c_1}(X)`이고 귀납가정은 $`P(c_1)`이다. $`A`를 고정하고 $`X=f^{\sharp}_{W}(A)`로 둔다. 보일 것은 다음과 같다.

$$`\forall\sigma,\sigma',\ \bigl(\sigma\vdash W\Downarrow\sigma'\ \land\ \sigma\in\gamma(A)\bigr)\Rightarrow\sigma'\in\gamma(X).`

귀납가정 $`P(c_1)`은 본체의 실행을 다룬다. 그러나 $`\sigma\vdash W\Downarrow\sigma'`의 유도에는 $`W`의 추가 실행도 들어 있으며, 이는 어떤 구조적 귀납가정도 다루지 못한다. 따라서 $`X`를 고정하고 유도 $`D:\sigma\vdash W\Downarrow\sigma'`에 대한 두 번째 귀납법([3장 §3.3](chapter-03/index.html#ch03-s1))을 쓴다.

$$`L(D)\coloneqq\sigma\in\gamma(X)\Rightarrow\sigma'\in\gamma(X).`

$`D`가 반복문 종료 규칙으로 끝나면 $`\sigma'=\sigma`이므로 $`L(D)`가 성립한다. $`D`가 반복 규칙으로 끝난다고 하자. 그 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`이다. $`D_2`에 대한 귀납가정은 $`L(D_2):\sigma_1\in\gamma(X)\Rightarrow\sigma'\in\gamma(X)`이다. $`\sigma\in\gamma(X)`를 가정하자.

1. $`\sigma''=\sigma`, $`\sigma'''=\sigma_1`, $`A'=X`로 $`P(c_1)`을 적용한다. 그러면 $`\sigma_1\in\gamma(f^{\sharp}_{c_1}(X))`를 얻는다.
2. 보존 포함 관계로부터 $`\sigma_1\in\gamma(X)`를 얻는다.
3. $`L(D_2)`로부터 $`\sigma'\in\gamma(X)`를 얻는다.

마지막으로 $`D:\sigma\vdash W\Downarrow\sigma'`과 $`\sigma\in\gamma(A)`를 가정하자. 진입 포함 관계로부터 $`\sigma\in\gamma(X)`를 얻고, $`L(D)`로부터 $`\sigma'\in\gamma(X)`를 얻는다. 이로써 귀납법이 완결된다. $`\square`

따라서 반복문에서는 단일 추상 상태 $`X`에 대해 두 가지를 보여야 한다. $`A`가 기술하는 모든 상태는 $`X`도 기술한다(진입). $`X`가 기술하는 상태에서 본체를 한 번 실행하면 $`X`가 기술하는 상태에서 끝난다(보존). 가드는 역할을 하지 않는다. 성질 $`L`은 $`X`를 고정해 두는 반면 $`P`는 추상 상태가 변할 수 있게 한다. 이는 $`\gamma(X)`를 루프 불변식으로 삼은 11장 §11.4의 논증과 같다.

정리 A.4.8은 종료하는 실행에 대해서만 말하며, 포함 관계만을 준다. 도입부 예에서 결과 $`\{x\mapsto7\}`은 $`z`가 5인 상태도 기술하지만 어떤 실행도 그 상태에 도달하지 않는다. 건전성은 기록된 모든 사실이 참임을 말한다. 참인 모든 사실이 기록된다고 말하지는 않는다(연습문제 A.4.3).

이를 [§8.3의 반복문 표시](chapter-08/index.html#ch08-s3)와 비교해 보자. 그곳에서는 정보 순서에서 증가하는 사슬이 각 입력에서의 정확한 결과를 결정한다. 여기서는 $`\gamma(X)`가 구체 상태들의 *집합*이다. 건전성을 위해서는 진입 상태들을 포함하고, 가드를 만족하는 상태들에서 본체를 실행해도 그 안에 닫혀 있기만 하면 충분하다. 여분의 상태를 포함하면 분석이 상수 하나를 놓칠 수는 있지만 이 보장은 유지된다.

# 연습문제
%%%
tag := "app-a4-s4"
number := false
%%%

*A.4.1.* $`\{x\mapsto7,\ y\mapsto2\}`와 $`\{x\mapsto7,\ y\mapsto3,\ z\mapsto0\}`의 이음을 구하라. 이음은 기술하지만 두 피연산자 가운데 어느 쪽도 기술하지 않는 상태를 하나 제시하라.

*A.4.2.* $`\mathrm{eval}^{\sharp}(e,A)=\top`일 때 $`x:=e`의 추상 전이가 $`x`의 기존 항목을 그대로 둔다고 하자. `x := y`와 $`A=\{x\mapsto4\}`를 써서 정리 A.4.8을 위반하는 실행을 찾으라. 대입 경우의 어느 문장이 실패하는가?

*A.4.3.* $`A`에 $`x`에 대한 항목이 없다고 하자. $`\mathrm{eval}^{\sharp}(x-x,A)`를 계산하고 $`\mathrm{eval}(x-x,\sigma)`와 비교하라. 이것이 정리 A.4.8과 모순되는가?

*A.4.4.* 반복문의 추상 전이가 $`A` 자신을 돌려준다고 하자. $`W`를 `while x ≤ 0 do x := x + 1`이라 하고 $`A=\{x\mapsto0\}`으로 두자. 정리 A.4.8을 위반하는 $`W`의 실행을 찾으라. 두 포함 관계 가운데 어느 것이 실패하는가? 정의 A.4.6에 따라 $`f^{\sharp}_{W}(A)`를 계산하라.

*심화 문제.* 두 가지의 결과로서 그 이음이 어느 한쪽도 기술하지 않는 상태를 포함하는 쌍을 설계하라. 두 가지 결과 가운데 어느 쪽이 기술하는 상태에서도 항상 성립하는 두 변수 사이의 방정식을 하나 찾으라. 두 상태 집합의 합집합만을 정확히 기술하는 단일 추상 상태가 존재하지 않음을 증명하라.

::::proofExercise
조건문에 대해 분석의 건전성을 증명하라. 추상 가드가 $`\top`일 때 이음이 실행된 가지의 결과를 여전히 덮는 이유를 설명하라.

:::disclosure
증명 개요

$`P(c)\coloneqq\forall\sigma,\sigma',A,\ (\sigma\vdash c\Downarrow\sigma'\land\sigma\in\gamma(A))\Rightarrow\sigma'\in\gamma(f^{\sharp}_{c}(A))`를 두고 $`c`에 대한 구조적 귀납법을 쓴다. 순차 명령의 경우 $`f^{\sharp}_{c_1}(A)`에서 $`c_2`의 귀납가정을 적용하므로 $`P(c)` 안에서 추상 상태를 양화한다. 반복문 경우에서는 $`X=f^{\sharp}_{W}(A)`를 고정하고 보조정리 A.4.7을 써서 반복문 실행에 대한 두 번째 귀납법으로 $`\sigma\in\gamma(X)\Rightarrow\sigma'\in\gamma(X)`를 증명한다.
:::
::::

# 세미나 읽기
%%%
tag := "app-a4-s5"
number := false
%%%

*정의 · 10분.* 추상 상태를 상태가 만족해야 하는 방정식들의 목록으로 읽어 보라. 도입부 예의 이음과 §A.4.2의 반복문 예에서 $`X_0,X_1,X_2`를 계산하라.

*함께 증명 · 30분.* $`P(c)`와 조건문 경우의 두 귀납가정을 적어 보라. $`B^{\sharp}(b,A)`의 세 값 모두에 대해 이 경우를 증명하라. 6단계에서는 실행이 택할 수 있는 두 가지를 모두 고려하고, 순서의 방향을 들어 이음으로 넘어가는 단계를 정당화하라.

*증명 검토 · 20분.* 반복문 경우에 필요한 두 포함 관계를 진술하고 반복문 예에서 확인하라. 연습문제 A.4.4로 반복문 전이가 $`A`를 돌려줄 때 어느 포함 관계가 실패하는지 확인하라. 이음이 기술하지만 어떤 실행도 도달하지 않는 상태를 찾고, 그것이 정리 A.4.8과 모순되지 않음을 확인하라.

*진행자 힌트.* 이음의 항목 하나를 골라 보라. 두 가지 결과는 그 이름과 그 값에 대해 어떻게 일치해야 했는가?

# 해답과 더 읽을거리
%%%
tag := "app-a4-s6"
number := false
%%%

*A.4.1.* 이음은 $`\{x\mapsto7\}`이다. $`x`가 7이고 $`y`가 99인 상태는 이음이 기술한다. $`z`의 값이 무엇이든 $`99\neq2`이고 $`99\neq3`이므로 두 피연산자 가운데 어느 쪽도 이 상태를 기술하지 않는다.

*A.4.2.* $`\sigma(x)=4`, $`\sigma(y)=6`인 $`\sigma`를 잡자. 그러면 $`\sigma\in\gamma(\{x\mapsto4\})`이고, 실행은 $`\sigma'=\sigma[x\mapsto6]`에서 끝난다. $`\mathrm{eval}^{\sharp}(y,A)=\top`이므로 바뀐 전이는 $`\{x\mapsto4\}`를 돌려주며, 이는 $`\sigma'`을 기술하지 않는다. 실패하는 문장은 $`y=x` 경우다. 그 문장은 결과에서 $`x`의 항목이 $`\mathrm{eval}^{\sharp}(e,A)=n`에서 왔다고 가정한다. 그대로 남은 항목 $`x\mapsto4`는 그렇지 않다.

*A.4.3.* $`\mathrm{eval}^{\sharp}(x,A)=\top`이므로 $`\mathrm{eval}^{\sharp}(x-x,A)=\top`인 반면, 모든 상태에서 $`\mathrm{eval}(x-x,\sigma)=0`이다. 모순은 없다. 보조정리 A.4.5는 추상 값이 정수일 때만 말하고, 정리 A.4.8은 기록된 항목이 참이기만을 요구한다. 같은 피연산자의 반복을 알아채는 전이 역시 건전하며 더 정밀하다.

*A.4.4.* $`\sigma(x)=0`인 상태에서 시작하면 본체가 한 번 실행되어 $`\sigma_1(x)=1`인 $`\sigma_1`을 얻는다. 그러면 가드가 거짓이므로 $`\sigma'=\sigma_1`이고 $`A=\{x\mapsto0\}`은 $`\sigma'`을 기술하지 않는다. $`X=A`로 두면 진입 포함 관계는 성립하지만 보존이 실패한다. 본체 $`c`는 `x := x + 1`이므로 $`f^{\sharp}_{c}(A)=\{x\mapsto1\}`이고 $`\gamma(\{x\mapsto1\})\not\subseteq\gamma(\{x\mapsto0\})`이다. 정의 A.4.6에 따르면 $`X_1=\{x\mapsto0\}\sqcup\{x\mapsto1\}=\{\}`이다. $`f^{\sharp}_{c}(\{\})=\{\}`이므로 $`X_2=\{\}=X_1`이고, 따라서 $`f^{\sharp}_{W}(A)=\{\}`이다.

*심화 문제.* 다른 항목 없이 $`(x,y)=(2,3)`과 $`(x,y)=(5,6)`을 각각 기록하는 두 결과를 쓰자. 둘이 기술하는 모든 상태는 $`y=x+1`을 만족한다. 두 집합의 상태를 모두 기술하는 추상 상태는 $`x`나 $`y`에 대한 항목을 가질 수 없다. 각각 두 값을 취하기 때문이다. 또한 두 집합 모두에서 제약이 없는 다른 이름에 대한 항목도 가질 수 없다. 따라서 그 추상 상태는 $`\{\}`일 수밖에 없는데, 이는 예컨대 $`(x,y)=(2,6)`인 상태도 기술한다. 그 상태는 방정식을 어긴다. 이 손실은 가드 때문이 아니라 결과를 단일 추상 상태로 기술하기 때문에 생긴다. 두 가지의 정확한 결과라도 손실 없이 이음할 수는 없다.

*더 읽을거리 · 잃어버린 관계.* $`\{\}`에서 시작해 한 가지는 $`(x,y)`를 $`(0,0)`으로, 다른 가지는 $`(1,1)`로 설정한다고 하자. 이음은 $`\{\}`이며, 이는 $`(0,1)`도 기술한다. 두 가지 뒤에서 모두 $`x=y`가 성립하지만 어떤 추상 상태도 두 이름 사이의 관계를 기록할 수 없다. 뒤에 오는 `w := x - y`는 모든 실행에서 0을 내지만, 이음 뒤의 분석은 $`\mathrm{eval}^{\sharp}(x-y,\{\})=\top`을 낸다. 이 사실이 필요한 변환은 각 가지 안에서 단순화하거나 변수 사이의 등식을 추적하는 등 다른 수단으로 이를 찾아야 한다. 정리 A.4.8은 여전히 성립한다. 다만 여기서는 너무 적은 정보만 줄 뿐이다.

*더 읽을거리 · 최종 상태들의 집합.* 상태 집합 $`M`에 대해 $`\mathrm{post}_c(M)=\{\sigma'\mid\exists\sigma\in M,\ \sigma\vdash c\Downarrow\sigma'\}`으로 놓자. 정리 A.4.8은 모든 $`c`와 $`A`에 대해 $`\mathrm{post}_c(\gamma(A))\subseteq\gamma(f^{\sharp}_{c}(A))`임을 말한다. 도입부 예에서는 이 포함 관계가 진부분집합이다. _Concrete Semantics_ §13.3은 상태 집합에 대한 이 관점을 수집 의미론으로 발전시키고, §§13.4–13.5는 이에 대해 일반적인 추상 해석기의 정확성을 증명한다.

*더 읽을거리 · 상한 없는 반복.* Leroy 강의는 20이라는 상한이 없는 반복문 전이도 제시한다. 그 강의는 이 전이가 단조임, 즉 $`A\sqsubseteq A'`이면 $`f^{\sharp}_{c}(A)\sqsubseteq f^{\sharp}_{c}(A')`임을 증명한다. 또한 위로 한 단계 엄격히 올라갈 때마다 항목이 하나씩 사라지므로 추상 상태들의 엄격히 증가하는 열은 모두 유한함도 증명한다. 따라서 $`A`에서 시작해 $`\Phi_A`를 반복하면 $`\Phi_A(X)=X`인 $`X`에서 멈추며, 이 $`X`는 $`\Phi_A(Y)\sqsubseteq Y`인 모든 추상 상태 $`Y` 아래에 놓인다. §A.4.3의 반복문 경우에는 진입과 보존 포함 관계만 필요하며, 강의는 이 버전에 대해서도 그 바탕이 되는 순서 사실들을 증명한다. [8장](chapter-08/index.html)에서 반복문 의미의 최소 고정점과 비교해 보라. 그곳에서는 점점 더 많이 정의되는 근사들을 통해 다가간다. 여기서는 반복 단계가 갈수록 정밀도가 낮아진다.

*더 읽을거리 · 출처.* Nipkow와 Klein의 _Concrete Semantics_ §10.2는 상수 표로 상수 전파를 분석한다. 그들의 보조정리 10.9(162쪽)가 정리 A.4.8과 같은 꼴이다. 그들의 전이는 가드를 평가하지 않으며 반복문에서 반복 계산을 하지 않는다. 같은 책 §§13.1–13.5는 추상 해석을 일반적으로 전개하고, §13.6.2(254쪽)에서 상수 전파를 그 인스턴스로 얻는다. [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf) · [Leroy 강의, 상수 전파](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean)

# 출처와 형식화
%%%
tag := "app-a4-notes"
number := false
%%%

추상 상태와 그 순서 및 이음, 추상 평가, 반복문에 제한 반복을 쓰는 명령의 추상 전이, 그리고 정리 A.4.8은 Xavier Leroy의 _Compiler Verification_ 강의 상수 전파 장의 것이다. Nipkow와 Klein은 자기 상수 표에 대해 같은 명제를 증명한다. 그들의 전이는 조건문에서 항상 이음을 취하고, 반복문에서는 본체에서 대입되는 모든 변수를 잊는다. [출처와 증명 참고 문헌](imp-card/index.html#imp-sources) · [Leroy 강의, 상수 전파](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean) · [Concrete Semantics, §10.2, p. 162](https://concrete-semantics.org/concrete-semantics.pdf#page=172)

* *보조정리 A.4.3.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`matches_Le`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L245), [`Le_Join_l`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L266), [`Le_Join_r`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L268), [`Le_Top`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L249) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *보조정리 A.4.5.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`Aeval_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L312), [`Beval_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L327) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *보조정리 A.4.7.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`fixpoint_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L411) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
* *정리 A.4.8.* CS 보조정리 10.9에 대응한다. 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`Cexec_sound`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Constprop.lean#L447) · [IMP 카드의 참고 문헌](imp-card/index.html#imp-sources)).
