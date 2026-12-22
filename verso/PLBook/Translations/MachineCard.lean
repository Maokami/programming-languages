-- English SHA-256: 92de47df23fc0c3b2b77610528c8cf86e4a0fc42fa1e363e36104fb88442afe7
-- Terminology SHA-256: c8a6abf4326e3777a4d8e329de92ebdca7475c5f4b4295beda6d17dfbfbe3c5c
import VersoManual

open Verso.Genre Manual

#doc (Manual) "스택 기계 카드" =>
%%%
tag := "machine-card"
file := "machine-card"
number := false
%%%

B.1–B.6은 [스택 기계로 식 컴파일하기](appendix-a1/index.html)에 함께 쓰인다. B.7은 [부록 A.2](appendix-a2/index.html)에, B.8–B.9는 [부록 A.3](appendix-a3/index.html)에 함께 쓰인다. 기계 명령어 집합, 전이 규칙, 세 컴파일 함수는 Leroy의 강좌를 변경 없이 따른다. 같은 기계 명령어, 같은 인자 순서, 같은 분기 상대 거리다. 식, 가드, 명령, 상태, 평가는 [IMP 언어 카드](imp-card/index.html)의 정의를 따른다. 기호 약속: $`C`는 전체 프로그램의 코드, $`K`는 코드 블록, $`i`는 기계 명령어, $`\mathit{pc}`는 프로그램 카운터, $`S`는 스택, $`\sigma,\sigma'`은 상태, $`n`은 정수, $`d`는 상대 거리다. [영한 용어집](glossary/index.html)

# B.1 기계 명령어 · 부록 A.1
%%%
tag := "machine-b1"
number := false
%%%

$`n`과 $`d`는 정수를, $`x`는 변수 이름을 나타낸다고 하자. 기계에는 아홉 가지 기계 명령어가 있다.

$$`i ::= \mathsf{push}(n)\mid\mathsf{load}(x)\mid\mathsf{setvar}(x)\mid\mathsf{plus}\mid\mathsf{opp}\mid\mathsf{branch}(d)\mid\mathsf{beq}(d_1,d_0)\mid\mathsf{ble}(d_1,d_0)\mid\mathsf{halt}.`

비형식적으로, $`\mathsf{push}(n)`은 정수 $`n`을 스택에 올리고, $`\mathsf{load}(x)`는 변수 $`x`의 현재 값을 스택에 올린다. $`\mathsf{setvar}(x)`는 정수 하나를 꺼내 $`x`에 대입한다. $`\mathsf{plus}`는 두 정수를 꺼내 그 합을 올린다. $`\mathsf{opp}`는 정수 하나를 꺼내 그 반수를 올린다. $`\mathsf{branch}(d)`는 기계 명령어 $`d`개를 건너뛰며, $`d>0`이면 앞으로, $`d<0`이면 뒤로 이동한다. 조건 분기 명령어 $`\mathsf{beq}(d_1,d_0)`은 두 정수를 꺼내 두 수가 같으면 $`d_1`개, 다르면 $`d_0`개의 기계 명령어를 건너뛴다. $`\mathsf{ble}(d_1,d_0)`은 “아래쪽 정수가 맨 위 정수보다 작거나 같다”는 검사로 같은 동작을 한다. $`\mathsf{halt}`는 기계를 정지시킨다. B.4에서 각 문장을 정확히 정의한다.

뺄셈 기계 명령어는 없다. 상대 거리(부록 A.2)는 분기 명령어 바로 다음 기계 명령어부터 센다. 따라서 $`\mathsf{branch}(0)`은 다음 기계 명령어로 이어진다.

# B.2 코드와 위치 · 부록 A.1
%%%
tag := "machine-b2"
number := false
%%%

*코드*는 기계 명령어들의 유한 목록 $`C=[i_0,i_1,\ldots,i_{\ell-1}]`이다. 그 길이 $`|C|=\ell`은 정수로 사용한다. 이어 붙이기는 $`C_1\mathbin{+\!\!+}C_2`로 쓴다. 이 연산은 결합법칙을 만족하고 빈 목록 $`[\,]`이 항등원이며 $`|C_1\mathbin{+\!\!+}C_2|=|C_1|+|C_2|`이다. 첫 기계 명령어가 $`i`이고 그 뒤에 목록 $`K`가 이어지는 목록을 $`i::K`로 쓴다.

위치는 정수이며 $`0`에서 시작한다. *위치 $`\mathit{pc}`의 기계 명령어*는 $`0\le\mathit{pc}<|C|`일 때 $`C(\mathit{pc})=i_{\mathit{pc}}`이다. 음수를 포함한 그 밖의 모든 정수 $`\mathit{pc}`에서는 $`C(\mathit{pc})`가 정의되지 않는다.

컴파일된 블록은 더 큰 프로그램 안에 놓인다. *위치에 놓인 코드*는 다음 관계다.

$$`\mathrm{at}(C,\mathit{pc},K)\quad\Longleftrightarrow\quad C=C_1\mathbin{+\!\!+}K\mathbin{+\!\!+}C_2\ \text{ for some } C_1,C_2 \text{ with } |C_1|=\mathit{pc}.`

예를 들어 $`C=[\mathsf{push}(1),\mathsf{load}(x),\mathsf{plus},\mathsf{setvar}(y)]`이라 하자. 그러면 $`C(2)=\mathsf{plus}`이고, $`C_1=[\mathsf{push}(1)]`, $`C_2=[\mathsf{setvar}(y)]`에 대해 $`\mathrm{at}(C,1,[\mathsf{load}(x),\mathsf{plus}])`가 성립한다.

이어 붙이기의 괄호를 다시 묶으면 다음 세 사실을 얻는다. 건너뛴 블록 부분만큼 앞부분 $`C_1`이 늘어난다.

1. $`\mathrm{at}(C,\mathit{pc},i::K)`이면 $`C(\mathit{pc})=i`이고 $`\mathrm{at}(C,\mathit{pc}+1,K)`이다.
2. $`\mathrm{at}(C,\mathit{pc},K_1\mathbin{+\!\!+}K_2)`이면 $`\mathrm{at}(C,\mathit{pc},K_1)`이고 $`\mathrm{at}(C,\mathit{pc}+|K_1|,K_2)`이다.
3. $`\mathrm{at}(C,\mathit{pc},K_1\mathbin{+\!\!+}K_2\mathbin{+\!\!+}K_3)`이면 $`\mathrm{at}(C,\mathit{pc}+|K_1|,K_2)`이다.

# B.3 스택과 기계 구성 · 부록 A.1
%%%
tag := "machine-b3"
number := false
%%%

*스택*은 맨 위가 왼쪽에 오는 정수의 유한 목록이다. 빈 스택은 $`[\,]`, 스택 $`S` 위에 $`n`을 올린 스택은 $`n::S`로 쓴다. 따라서 $`[3,8,11]=3::8::11::[\,]`의 맨 위 원소는 $`3`이다. 스택들의 집합을 $`\mathrm{Stack}`으로 쓴다.

*기계 구성* $`\langle\mathit{pc},S,\sigma\rangle`은 세 성분으로 이루어진다. *프로그램 카운터* $`\mathit{pc}`는 다음 기계 명령어의 위치다. 스택 $`S`는 중간 결과를 담는다. 상태 $`\sigma`(A.2)는 변수들의 값을 준다. 코드 $`C`는 실행 내내 고정되어 있으므로 구성에 포함하지 않는다.

# B.4 전이 · 부록 A.1
%%%
tag := "machine-b4"
number := false
%%%

코드 $`C`를 실행하는 기계가 한 번의 *전이*로 구성 $`p`에서 구성 $`q`로 옮겨 갈 때 $`C\vdash p\to q`로 쓴다. 앞머리 $`C\vdash`는 이 전이를 A.6의 IMP 명령 전이와 구별한다. $`\mathsf{halt}`를 제외한 각 기계 명령어마다 규칙이 하나씩 있다. 각 규칙은 현재 프로그램 카운터 위치의 기계 명령어를 읽는다.

$$`\frac{C(\mathit{pc})=\mathsf{push}(n)}{C\vdash\langle\mathit{pc},S,\sigma\rangle\to\langle\mathit{pc}+1,n::S,\sigma\rangle}\qquad
\frac{C(\mathit{pc})=\mathsf{load}(x)}{C\vdash\langle\mathit{pc},S,\sigma\rangle\to\langle\mathit{pc}+1,\sigma(x)::S,\sigma\rangle}`

$$`\frac{C(\mathit{pc})=\mathsf{setvar}(x)}{C\vdash\langle\mathit{pc},n::S,\sigma\rangle\to\langle\mathit{pc}+1,S,\sigma[x\mapsto n]\rangle}`

$`\mathsf{plus}` 규칙에서는 정수 $`n_2`가 맨 위에 있고 $`n_1`이 그 아래에 있다. 합은 $`n_1+n_2`로 쓴다.

$$`\frac{C(\mathit{pc})=\mathsf{plus}}{C\vdash\langle\mathit{pc},n_2::n_1::S,\sigma\rangle\to\langle\mathit{pc}+1,(n_1+n_2)::S,\sigma\rangle}\qquad
\frac{C(\mathit{pc})=\mathsf{opp}}{C\vdash\langle\mathit{pc},n::S,\sigma\rangle\to\langle\mathit{pc}+1,(-n)::S,\sigma\rangle}`

$$`\frac{C(\mathit{pc})=\mathsf{branch}(d)}{C\vdash\langle\mathit{pc},S,\sigma\rangle\to\langle\mathit{pc}+1+d,S,\sigma\rangle}`

두 조건 분기 명령어는 맨 위에서 $`n_2`, 그 아래에서 $`n_1`을 꺼낸다. $`\mathsf{beq}(d_1,d_0)`에서는 $`n_1=n_2`이면 $`\delta`를 $`d_1`, 그렇지 않으면 $`d_0`으로 둔다. $`\mathsf{ble}(d_1,d_0)`에서는 $`n_1\le n_2`이면 $`\delta`를 $`d_1`, 그렇지 않으면 $`d_0`으로 둔다.

$$`\frac{C(\mathit{pc})=\mathsf{beq}(d_1,d_0)}{C\vdash\langle\mathit{pc},n_2::n_1::S,\sigma\rangle\to\langle\mathit{pc}+1+\delta,S,\sigma\rangle}\qquad
\frac{C(\mathit{pc})=\mathsf{ble}(d_1,d_0)}{C\vdash\langle\mathit{pc},n_2::n_1::S,\sigma\rangle\to\langle\mathit{pc}+1+\delta,S,\sigma\rangle}`

오직 $`\mathsf{setvar}`만 상태를 바꾼다. 오직 세 분기 명령어만 프로그램 카운터를 1이 아닌 값만큼 옮긴다. $`C(\mathit{pc})`가 정의되지 않았거나, $`C(\mathit{pc})=\mathsf{halt}`이거나, 기계 명령어가 꺼내야 할 개수보다 스택에 들어 있는 정수가 적을 때 구성에는 전이가 없다.

예를 들어 $`C=[\mathsf{push}(1),\mathsf{load}(x),\mathsf{plus},\mathsf{setvar}(y)]`이고 $`\sigma(x)=4`인 상태를 잡자. 기계는 $`\langle0,[\,],\sigma\rangle`에서 차례로 $`\langle1,[1],\sigma\rangle`, $`\langle2,[4,1],\sigma\rangle`, $`\langle3,[5],\sigma\rangle`, $`\langle4,[\,],\sigma[y\mapsto5]\rangle`로 옮겨 간다. 위치 $`4`에서 블록이 끝나고 스택은 비어 있다. 이 네 기계 명령어가 전체 코드라면 $`C(4)`가 정의되지 않아 기계는 오류로 멈춘다. 위치 $`4`에 $`\mathsf{halt}`를 덧붙이면 바로 그 경로가 [B.9](machine-card/index.html#machine-b9)에서 정상 종료하는 실행이 된다.

# B.5 유한 경로 · 부록 A.1
%%%
tag := "machine-b5"
number := false
%%%

기계의 *유한 경로* $`C\vdash p\to^*q`는 A.6과 같이 정의한다. 전이를 0번 수행하여 $`p=q`이거나, 첫 전이 $`C\vdash p\to r` 뒤에 유한 경로 $`C\vdash r\to^*q`가 이어진다. 경로의 모든 전이는 같은 코드 $`C`를 사용한다.

모든 컴파일러 증명에서 두 가지 사실이 쓰인다. 한 번의 전이는 유한 경로다. $`C\vdash p\to^*q`이고 $`C\vdash q\to^*r`이면 $`C\vdash p\to^*r`이다. 두 경로를 *잇는* 둘째 사실은 첫째 경로에 대한 귀납법으로 증명한다.

# B.6 산술식 컴파일하기 · 부록 A.1
%%%
tag := "machine-b6"
number := false
%%%

함수 $`\mathrm{cexp}`는 각 산술식(A.1)을 코드로 보낸다. 이 함수는 구조적 재귀로 정의한다.

$$`\begin{aligned}
\mathrm{cexp}(n)&=[\mathsf{push}(n)] \qquad \mathrm{cexp}(x)=[\mathsf{load}(x)]\\
\mathrm{cexp}(e_1+e_2)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]\\
\mathrm{cexp}(e_1-e_2)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{opp},\mathsf{plus}].
\end{aligned}`

두 피연산자를 왼쪽부터 오른쪽 순서로 먼저 컴파일하고 연산자가 마지막에 온다. 뺄셈은 오른쪽 피연산자의 반수를 왼쪽 피연산자에 더한다. 예를 들면 다음과 같다.

$$`\mathrm{cexp}(x-(2+1))=[\mathsf{load}(x),\mathsf{push}(2),\mathsf{push}(1),\mathsf{plus},\mathsf{opp},\mathsf{plus}].`

코드 $`\mathrm{cexp}(e)`에는 기계 명령어 $`\mathsf{push}`, $`\mathsf{load}`, $`\mathsf{plus}`, $`\mathsf{opp}`만 들어 있다. 부록 A.1에서는 이 코드가 프로그램 카운터를 $`|\mathrm{cexp}(e)|`만큼 전진시키고 스택에 $`\mathrm{eval}(e,\sigma)`를 올리며 상태를 바꾸지 않음을 증명한다.

# B.7 조건식 컴파일하기 · 부록 A.2
%%%
tag := "machine-b7"
number := false
%%%

가드 $`b`(A.4)의 코드 $`\mathrm{cbexp}(b,d_1,d_0)`은 스택에 참·거짓 값을 올리지 않는다. 이 코드는 스택과 상태를 바꾸지 않은 채, $`B(b,\sigma)=\mathsf{true}`이면 자기 끝에서 기계 명령어 $`d_1`개 뒤로, $`B(b,\sigma)=\mathsf{false}`이면 자기 끝에서 기계 명령어 $`d_0`개 뒤로 이어지도록 의도되어 있다. 부록 A.2가 이를 증명한다. 두 상대 거리 $`d_1,d_0`은 정수다.

$$`\begin{aligned}
\mathrm{cbexp}(\mathsf{true},d_1,d_0)&=[\,]\ \text{ if } d_1=0,\quad\text{otherwise } [\mathsf{branch}(d_1)]\\
\mathrm{cbexp}(\mathsf{false},d_1,d_0)&=[\,]\ \text{ if } d_0=0,\quad\text{otherwise } [\mathsf{branch}(d_0)]\\
\mathrm{cbexp}(e_1=e_2,d_1,d_0)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{beq}(d_1,d_0)]\\
\mathrm{cbexp}(e_1\le e_2,d_1,d_0)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{ble}(d_1,d_0)]\\
\mathrm{cbexp}(\neg b,d_1,d_0)&=\mathrm{cbexp}(b,d_0,d_1)\\
\mathrm{cbexp}(b_1\land b_2,d_1,d_0)&=\mathrm{cbexp}(b_1,0,|K_2|+d_0)\mathbin{+\!\!+}K_2\quad\text{where } K_2=\mathrm{cbexp}(b_2,d_1,d_0).
\end{aligned}`

부정은 두 상대 거리를 맞바꾼다. 논리곱에서 $`b_1`의 코드는 $`b_1`이 참이면 $`K_2`로 이어진다. $`b_1`이 거짓이면 $`K_2`와 그 뒤 기계 명령어 $`d_0`개를 더 건너뛰어, $`b_1\land b_2`의 거짓 결과가 이어져야 할 위치에 도달한다.

예를 들어 $`\mathrm{cbexp}(x\le1,0,3)=[\mathsf{load}(x),\mathsf{push}(1),\mathsf{ble}(0,3)]`이다. $`\sigma(x)=4`이면 비교는 $`n_2=1`과 $`n_1=4`를 꺼낸다. $`4\le1`이 거짓이므로 기계는 블록 끝에서 기계 명령어 세 개 뒤로 이어진다.

# B.8 명령 컴파일하기 · 부록 A.3
%%%
tag := "machine-b8"
number := false
%%%

명령 $`c`(A.4)의 코드 $`\mathrm{ccom}(c)`는 $`c`와 같은 방식으로 상태를 바꾸고, 스택은 그대로 두며, 자기 끝에서 마치도록 의도되어 있다. 부록 A.3이 종료하는 실행에 대해 이를 증명한다.

$$`\begin{aligned}
\mathrm{ccom}(\mathsf{skip})&=[\,]\\
\mathrm{ccom}(x:=e)&=\mathrm{cexp}(e)\mathbin{+\!\!+}[\mathsf{setvar}(x)]\\
\mathrm{ccom}(c_1;c_2)&=\mathrm{ccom}(c_1)\mathbin{+\!\!+}\mathrm{ccom}(c_2)\\
\mathrm{ccom}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2)&=\mathrm{cbexp}(b,0,|K_1|+1)\mathbin{+\!\!+}K_1\mathbin{+\!\!+}[\mathsf{branch}(|K_2|)]\mathbin{+\!\!+}K_2\\
\mathrm{ccom}(\mathsf{while}\ b\ \mathsf{do}\ c)&=K_b\mathbin{+\!\!+}K_c\mathbin{+\!\!+}[\mathsf{branch}(-(|K_b|+|K_c|+1))]
\end{aligned}`

조건문에서 $`K_1=\mathrm{ccom}(c_1)`이고 $`K_2=\mathrm{ccom}(c_2)`다. 반복문에서 $`K_c=\mathrm{ccom}(c)`이고 $`K_b=\mathrm{cbexp}(b,0,|K_c|+1)`이다.

*조건문의 배치.* 그 코드가 위치 $`\mathit{pc}`에 놓였다고 하고 검사 코드를 $`K_t=\mathrm{cbexp}(b,0,|K_1|+1)`이라 쓰자. 검사 코드는 $`\mathit{pc}`, 코드 $`K_1`은 $`\mathit{pc}+|K_t|`, 분기 명령어는 $`\mathit{pc}+|K_t|+|K_1|`, 코드 $`K_2`는 $`\mathit{pc}+|K_t|+|K_1|+1`에서 시작하며, 전체 블록은 $`\mathit{pc}+|K_t|+|K_1|+1+|K_2|`에서 끝난다. 가드가 참이면 검사 코드의 끝, 곧 $`K_1`의 시작에서 이어진다. 가드가 거짓이면 검사 코드 끝에서 기계 명령어 $`|K_1|+1`개를 건너뛰어 $`K_2`의 시작에 도달한다. $`K_1` 뒤의 분기 명령어는 $`K_2`를 건너뛰어 블록 끝에 도달한다.

*반복문의 배치.* 그 코드가 위치 $`\mathit{pc}`에 놓였다고 하자. 검사 코드 $`K_b`는 $`\mathit{pc}`, 본체 $`K_c`는 $`\mathit{pc}+|K_b|`, 뒤로 가는 분기는 $`\mathit{pc}+|K_b|+|K_c|`에서 시작한다. 블록은 $`\mathit{pc}+|K_b|+|K_c|+1`에서 끝난다. 가드가 참이면 본체의 시작에서 이어진다. 가드가 거짓이면 블록의 끝인 $`(\mathit{pc}+|K_b|)+|K_c|+1`에서 이어진다. 뒤로 가는 분기는 검사 코드의 시작인 $`(\mathit{pc}+|K_b|+|K_c|)+1-(|K_b|+|K_c|+1)=\mathit{pc}`로 이어진다.

예를 들어 $`\mathrm{ccom}(\mathsf{while}\ x\le1\ \mathsf{do}\ x:=x+1)`은 다음과 같다.

$$`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{ble}(0,5),\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus},\mathsf{setvar}(x),\mathsf{branch}(-8)].`

여기서 $`|K_b|=3`이고 $`|K_c|=4`다. 위치 $`0`에 놓으면 위치 $`2`의 검사 코드에서 거짓 결과는 블록 끝인 $`2+1+5=8`로 이어진다. 위치 $`7`의 분기 명령어는 $`7+1-8=0`으로 이어진다.

# B.9 전체 프로그램 · 부록 A.3
%%%
tag := "machine-b9"
number := false
%%%

전체 프로그램 $`c`는 $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`로 컴파일된다. 실행은 구성 $`\langle0,[\,],\sigma\rangle`에서 시작한다. 가능한 동작은 세 가지다.

* $`C\vdash\langle0,[\,],\sigma\rangle\to^*\langle\mathit{pc},[\,],\sigma'\rangle`이고 $`C(\mathit{pc})=\mathsf{halt}`인 위치 $`\mathit{pc}`가 존재할 때, 기계는 $`\sigma`에서 최종 상태 $`\sigma'`으로 *정상 종료*한다.
* A.6의 뜻으로 $`\langle0,[\,],\sigma\rangle`에서 출발하는 기계 전이의 무한 경로가 존재할 때, 기계는 $`\sigma`에서 *발산*한다.
* $`C\vdash\langle0,[\,],\sigma\rangle\to^*\langle\mathit{pc},S,\sigma'\rangle`이고 이 구성에 전이가 없으면서 $`C(\mathit{pc})`가 $`\mathsf{halt}`가 아니거나(정의되지 않을 수도 있다) $`S\neq[\,]`일 때, 기계는 $`\sigma`에서 *오류로 멈춘다*.

예를 들어 $`\mathrm{ccom}(x:=x+1)\mathbin{+\!\!+}[\mathsf{halt}]=[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus},\mathsf{setvar}(x),\mathsf{halt}]`이다. $`\sigma(x)=2`인 상태에서 시작하면 기계는 $`\langle4,[\,],\sigma[x\mapsto3]\rangle`에 도달하며, 여기서 $`C(4)=\mathsf{halt}`이다. 기계는 최종 상태 $`\sigma[x\mapsto3]`으로 정상 종료한다.

# 출처와 Lean 이름
%%%
tag := "machine-sources"
number := false
%%%

이 참고 자료는 형식화를 문서화한 것으로, 세미나 준비에 필수는 아니다. 책 전체에서 스택 기계의 Lean 이름이 등장하는 곳은 여기뿐이다. [Lean 소스 목록](lean/index.html)

*출처.* 이 카드의 모든 정의는 Xavier Leroy의 _Compiler Verification_ 강좌 Lean 포트 리비전 `a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01`의 컴파일러 장을 따른다. 유한 경로는 그 sequences 모듈에서 온다. [기계와 컴파일러](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean) · [경로](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Sequences.lean)

* 기계 명령어 $`\mathsf{push}(n)`, $`\mathsf{load}(x)`, $`\mathsf{setvar}(x)`, $`\mathsf{plus}`, $`\mathsf{opp}`, $`\mathsf{branch}(d)`, $`\mathsf{beq}(d_1,d_0)`, $`\mathsf{ble}(d_1,d_0)`, $`\mathsf{halt}`는 타입 [`instr`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L24)의 생성자 [`Iconst n`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L25), [`Ivar x`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L26), [`Isetvar x`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L27), [`Iadd`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L28), [`Iopp`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L29), [`Ibranch d`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L30), [`Ibeq d1 d0`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L31), [`Ible d1 d0`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L32), [`Ihalt`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L33)이다.
* 코드는 [`List instr`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L24)이다. 길이 $`|C|`는 [`codelen C`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L40)다. 등식 $`C(\mathit{pc})=i`는 [`instr_at C pc = .some i`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L59)이고, $`C(\mathit{pc})`가 정의되지 않음은 [`instr_at C pc = .none`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L59)이다.
* $`\mathrm{at}(C,\mathit{pc},K)`는 [`code_at C pc K`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L235)다. B.2의 세 사실은 [`code_at_head`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L268)와 [`code_at_tail`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L279), 다음으로 [`code_at_app_left`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L289)와 [`code_at_app_right`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L299), 이어서 [`code_at_app_right2`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L309)다.
* 스택은 맨 앞 원소가 꼭대기인 정수 목록 [`stack`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L52)이다. 구성 $`\langle\mathit{pc},S,\sigma\rangle`은 타입 [`config`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L54)의 순서 삼중쌍 [`(pc, S, s)`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L54)이다. 상태 $`\sigma`는 Lean에서 [`store`](lean/Language.html#store) 타입을 갖는다. 상태 갱신 $`\sigma[x\mapsto n]`은 [`update x n s`](lean/Language.html#update)다.
* $`C\vdash p\to q`는 [`transition C p q`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L72)다. 그 규칙들은 [`trans_const`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L73), [`trans_var`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L77), [`trans_setvar`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L81), [`trans_add`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L85), [`trans_opp`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L89), [`trans_branch`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L93), [`trans_beq`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L98), [`trans_ble`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L103)다.
* $`C\vdash p\to^*q`는 [`star (transition C) p q`](lean/Language.html#star)로 정의된 [`transitions C p q`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L114)다. 한 번의 전이를 경로로 보는 보조정리는 [`star_one`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Sequences.lean#L19), 두 경로를 잇는 보조정리는 [`star_trans`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Sequences.lean#L22)다. 무한 경로는 [`infseq`](lean/Language.html#infseq)다.
* $`\mathrm{cexp}(e)`, $`\mathrm{cbexp}(b,d_1,d_0)`, $`\mathrm{ccom}(c)`는 각각 [`compile_aexp e`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L154), [`compile_bexp b d1 d0`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L172), [`compile_com c`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L191)다. 컴파일된 전체 프로그램은 [`compile_program c`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L217)다.
* B.9의 정상 종료, 발산, 오류로 멈춤은 각각 [`machine_terminates`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L122), [`machine_diverges`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L129), [`machine_goes_wrong`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L135)이다. 전이가 없는 구성은 [`irred (transition C)`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Sequences.lean#L70)이다.
* 부록 A.1의 따름정리 A.1.4는 [`compile_aexp_correct`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L351), 부록 A.2의 정리 A.2.2는 [`compile_bexp_correct`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L404), 부록 A.3의 정리 A.3.2는 [`compile_com_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L475)이다. 각 선언은 이 책의 진술과 같은 양화사, 전제, 결론을 갖는다.
* 부록 A.1의 정의 A.1.1(목록 실행), 보조정리 A.1.1, 정리 A.1.2, 보조정리 A.1.3은 원전에 대응하는 선언이 없으며, 그 증명은 부록 A.1에 종이 증명으로 실려 있다. 부록 A.2의 정의 A.2.1과 부록 A.3의 정의 A.3.1은 [`compile_bexp_correct`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L404)와 [`compile_com`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L191) 위 주석의 비형식적 명세를 정의로 다시 진술한 것이다. 부록 A.3의 따름정리 A.3.3은 A.5의 큰걸음 실행에 대한 대응 선언이 원전에 없으며, 원전은 연속을 갖춘 작은걸음 의미론으로부터 같은 결론 [`machine_terminates (compile_program c) s s'`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L122)를 [`compile_program_correct_terminating_2`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L988)로 증명한다.
