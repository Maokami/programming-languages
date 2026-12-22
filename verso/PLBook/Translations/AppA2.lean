-- English SHA-256: 7c923fd3e6e3a68761c3e4ab532b08961480ea7b1c1b6bafd0f0bef598bafd6b
-- Terminology SHA-256: 179d79ef89ca1797e31d17fe89959a30277776ca90e163eff5947dc2ae95b0c4

import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "조건식과 분기 컴파일하기" =>
%%%
tag := "app-a2"
file := "appendix-a2"
number := false
%%%

:::chapterGuide
*이 부록에서.* 부록 A · IMP 스택 기계 컴파일러 보존 트랙(A.1–A.3)이다. [13장 §13.5](chapter-13/index.html#ch13-s5)에 요약되어 있다.

*선수 지식.* [부록 A.1](appendix-a1/index.html)과 [스택 기계 카드 B.7](machine-card/index.html#machine-b7).

*이어지는 내용.* [부록 A.3](appendix-a3/index.html)에서는 여기서 증명하는 가드의 계약을 써서 명령과 반복문을 컴파일한다. 더 깊은 컴파일러 패스는 `lean4-compiler-verification`에서 다룬다.
:::

부록 A.3에서는 반복문 $`\mathsf{while}\ x\le1\ \mathsf{do}\ x:=x+1`을 컴파일한다. 코드를 위치 $`0`에 놓아 보자. 검사 코드 $`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{ble}(0,5)]`는 위치 0–2, 본체 $`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus},\mathsf{setvar}(x)]`는 위치 3–6을 차지한다. 위치 7에는 $`\mathsf{branch}(-8)`을 놓는다. $`\sigma(x)=1`인 상태와 빈 스택에서 시작하자. 검사 코드의 첫 두 기계 명령어는 스택에 $`[1,1]`을 남긴다. $`1\le1`이므로 $`\mathsf{ble}(0,5)`는 두 정수를 꺼내고 본체 시작 위치 $`2+1+0=3`으로 간다. 본체는 $`x`의 값을 $`2`로 바꾸고 위치 7의 분기는 $`7+1-8=0`으로 돌아간다. 이번에는 첫 두 기계 명령어가 $`[1,2]`를 남긴다. $`2\le1`이 거짓이므로 실행은 반복문 바로 뒤 $`2+1+5=8`에서 이어진다. 검사 코드는 두 번 모두 시작할 때의 스택과 상태를 그대로 남겼다. 부록 A.3의 증명에는 분기가 몇 개이든 모든 가드에서 이 성질이 필요하다. 가드가 참이면 검사 코드 끝에 도달해야 하고, 거짓이면 그보다 기계 명령어 다섯 개만큼 더 뒤에 도달해야 하며, 어느 쪽도 스택과 상태를 바꾸어서는 안 된다. 이 부록에서는 이 요구를 계약으로 진술하고 컴파일러가 계약을 만족함을 증명한다.

# A.2.1 분기와 컴파일된 조건식
%%%
tag := "app-a2-s1"
number := false
%%%

코드의 다른 위치로 이동할 때 기계는 *분기 명령어* $`\mathsf{branch}(d)`를 실행한다. [B.4](machine-card/index.html#machine-b4)의 규칙은 프로그램 카운터를 $`\mathit{pc}`에서 $`\mathit{pc}+1+d`로 옮기고 나머지는 보존한다. 정수 $`d`는 분기의 *상대 거리*다. 분기 다음의 기계 명령어를 기준으로 세는 거리다. 따라서 $`\mathsf{branch}(0)`은 다음 기계 명령어로 이어지고 $`\mathsf{branch}(2)`는 두 개를 건너뛴다. 상대 거리를 쓰면 컴파일러는 블록이 어디에 놓일지 몰라도 블록을 만들 수 있다. 위 반복문을 $`0` 대신 위치 $`20`에 놓아도 기계 명령어들은 같으며, 위치 $`27`의 $`\mathsf{branch}(-8)`은 여전히 검사 코드의 시작인 $`27+1-8=20`으로 간다.

$`\mathsf{beq}(d_1,d_0)`과 $`\mathsf{ble}(d_1,d_0)`은 *조건 분기 명령어*다. 둘 다 스택에서 맨 위의 정수 $`n_2`와 그 아래 정수 $`n_1`을 꺼낸다. 이어서 $`\mathsf{beq}`는 $`n_1=n_2`를, $`\mathsf{ble}`는 $`n_1\le n_2`를 검사한다. 조건이 성립하면 상대 거리 $`d_1`로, 성립하지 않으면 $`d_0`으로 분기한다. 두 명령어 모두 결과를 스택에 넣지 않는다. 도입부 실행의 두 번째 검사에서 위치 2의 $`\mathsf{ble}(0,5)`가 본 스택은 $`[1,2]`였으므로 $`n_2=1`이고 $`n_1=2`였다. 조건 $`2\le1`이 성립하지 않아 상대 거리는 $`5`였다.

조건식 컴파일러([B.7](machine-card/index.html#machine-b7))는 두 상대 거리를 인자로 받는다.

$$`\begin{aligned}
\mathrm{cbexp}(\mathsf{true},d_1,d_0)&=[\,]\ \text{ if } d_1=0,\quad\text{otherwise } [\mathsf{branch}(d_1)]\\
\mathrm{cbexp}(\mathsf{false},d_1,d_0)&=[\,]\ \text{ if } d_0=0,\quad\text{otherwise } [\mathsf{branch}(d_0)]\\
\mathrm{cbexp}(e_1=e_2,d_1,d_0)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{beq}(d_1,d_0)]\\
\mathrm{cbexp}(e_1\le e_2,d_1,d_0)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{ble}(d_1,d_0)]\\
\mathrm{cbexp}(\neg b,d_1,d_0)&=\mathrm{cbexp}(b,d_0,d_1)\\
\mathrm{cbexp}(b_1\land b_2,d_1,d_0)&=\mathrm{cbexp}(b_1,0,|K_2|+d_0)\mathbin{+\!\!+}K_2\quad\text{where } K_2=\mathrm{cbexp}(b_2,d_1,d_0).
\end{aligned}`

이것이 *거리를 인자로 받는 조건식 컴파일*이다. 호출자가 $`d_1`과 $`d_0`을 정한다. 두 거리 모두 마지막 기계 명령어 바로 다음 위치인 블록 끝을 기준으로 잰다. 코드는 스택에 참·거짓 값을 넣지 않는다. $`b`의 값은 코드를 어느 위치에서 벗어날지만 정한다. 상수에 필요한 분기는 많아야 하나이며, 상대 거리가 $`0`이면 필요 없다. 비교는 $`\mathrm{cexp}`로 두 피연산자를 계산한 뒤 조건 분기 명령어 하나를 실행한다. 부정은 기계 명령어를 생성하는 대신 두 거리를 맞바꾼다. 논리곱은 $`b_2`의 코드 $`K_2`부터 만든다. $`b_1`의 코드를 만드는 데 그 길이가 필요하기 때문이다. $`b_1`이 참이면 $`K_2`로 이어진다. $`b_1`이 거짓이면 $`K_2`를 건너뛴 뒤 기계 명령어 $`d_0`개를 더 건너뛰므로 $`b_2`는 평가하지 않는다.

이제 도입부의 반복문 본체에 가드 $`b=(x\le1)\land\neg(y=0)`을 쓰자. 그 본체의 기계 명령어는 네 개이므로 부록 A.3에서는 거리 $`0`과 $`4+1=5`로 검사 코드를 컴파일한다(B.8). 두 번째 피연산자부터 바깥으로 $`\mathrm{cbexp}(b,0,5)`를 계산한다.

$$`\begin{aligned}
K_2&=\mathrm{cbexp}(\neg(y=0),0,5)=\mathrm{cbexp}(y=0,5,0)=[\mathsf{load}(y),\mathsf{push}(0),\mathsf{beq}(5,0)],\\
K_1&=\mathrm{cbexp}(x\le1,0,|K_2|+5)=\mathrm{cbexp}(x\le1,0,8)=[\mathsf{load}(x),\mathsf{push}(1),\mathsf{ble}(0,8)].
\end{aligned}`

블록 $`K=K_1\mathbin{+\!\!+}K_2`에는 기계 명령어가 여섯 개 있다. 위치 $`0`에 놓으면 $`K_1`은 위치 0–2, $`K_2`는 위치 3–5를 차지하고 블록 끝은 $`6`이다. $`b`가 참이면 본체 시작 위치 $`6+0=6`으로, $`b`가 거짓이면 반복문 뒤 $`6+5=11`로 가야 한다. 각 실행은 빈 스택에서 시작한다.

* $`\sigma(x)=4,\ \sigma(y)=7`. 스택은 차례로 $`[4]`, $`[1,4]`가 된다. 위치 2에서 $`4\le1`이 성립하지 않으므로 $`\mathsf{ble}(0,8)`은 $`2+1+8=11`로 간다. 위치 3–5에 도달하지 않는다. 이때 $`B(b,\sigma)=\mathsf{false}`이다.
* $`\sigma(x)=0,\ \sigma(y)=7`. 스택은 차례로 $`[0]`, $`[1,0]`이 된다. 위치 2에서 $`0\le1`이 성립하므로 기계는 $`3`으로 간다. 이어서 스택은 $`[7]`, $`[0,7]`이 된다. 위치 5에서 $`7=0`이 성립하지 않아 $`\mathsf{beq}(5,0)`은 $`5+1+0=6`으로 간다. 이때 $`B(b,\sigma)=\mathsf{true}`이다.
* $`\sigma(x)=0,\ \sigma(y)=0`. 위치 5까지는 앞의 실행과 같다. 그곳에서 $`0=0`이 성립하고 $`\mathsf{beq}(5,0)`은 $`5+1+5=11`로 간다. 이때 $`B(b,\sigma)=\mathsf{false}`다.

모든 실행에서 스택은 다시 비고 상태는 그대로다. 서로 다른 두 기계 명령어에서 위치 $`11`에 도달한다.

# A.2.2 조건식 코드의 계약
%%%
tag := "app-a2-s2"
number := false
%%%

예에서 각 실행은 $`6+0` 또는 $`6+5`에서 끝나고, 가드의 값이 더할 거리를 결정한다. 이 선택에 이름을 붙이자.

*정의 A.2.1 (조건식 코드의 계약).* 불리언 $`\beta`와 정수 $`d_1,d_0`에 대해 $`\mathrm{sel}(\beta,d_1,d_0)`은 $`\beta=\mathsf{true}`일 때 $`d_1`, $`\beta=\mathsf{false}`일 때 $`d_0`을 뜻한다. $`K`를 코드, $`b`를 조건식, $`d_1,d_0`을 정수라 하자. $`\mathrm{at}(C,\mathit{pc},K)`인 모든 코드 $`C`, 상태 $`\sigma`, 스택 $`S`, 위치 $`\mathit{pc}`에서 다음이 성립하면 코드 $`K`가 $`b,d_1,d_0`에 대한 *계약을 만족한다*고 한다.

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0),\,S,\,\sigma\rangle.`

위치 $`\mathit{pc}+|K|+d_1`과 $`\mathit{pc}+|K|+d_0`은 각각 블록의 *참 출구*와 *거짓 출구*다.

계약에는 네 부분이 있다. 실행은 두 위치 중 하나에서 끝난다. 어느 위치인지는 $`B(b,\sigma)`가 정한다. 스택은 다시 $`S`다. 상태도 다시 $`\sigma`다. 예에서 $`\mathrm{sel}(B(b,\sigma),0,5)`는 $`\sigma(x)\le1`이고 $`\sigma(y)\ne0`일 때 $`0`, 그 밖의 경우 $`5`이다.

기계가 조건식의 코드를 벗어나는 자리에서 세 가지를 확인하자. 선택한 분기의 위치에 도달해야 한다. 스택과 상태도 각각 시작할 때와 같아야 한다. 어느 분기의 이동 거리를 더하든 조건식 코드 바로 다음 위치를 기준으로 삼는다.

*정리 A.2.2 (컴파일된 조건식은 계약을 만족한다).* 모든 코드 $`C`, 상태 $`\sigma`, 스택 $`S`, 조건식 $`b`, 정수 $`d_1,d_0`, 위치 $`\mathit{pc}`에 대해 $`K=\mathrm{cbexp}(b,d_1,d_0)`으로 놓자. $`\mathrm{at}(C,\mathit{pc},K)`이면 다음이 성립한다.

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0),\,S,\,\sigma\rangle.`

즉 $`\mathrm{cbexp}(b,d_1,d_0)`은 $`b,d_1,d_0`에 대한 계약을 만족한다. 부록 A.3에서는 거리 $`0`과 $`|K'|+1`로 이 정리를 적용한다. $`K'`은 반복문 본체 또는 조건문의 첫 갈래에 해당하는 코드다.

정리는 기계가 출구의 구성을 거친다고 말한다. 블록의 모든 기계 명령어를 실행한다는 보장은 없다. 위 첫 실행에서는 위치 3–5를 건너뛰었다. 출구에서 이후에 일어나는 일은 블록을 둘러싼 코드, 곧 출구 위치에 놓인 기계 명령어에 달려 있다.

# A.2.3 구조적 귀납법을 이용한 증명
%%%
tag := "app-a2-s3"
number := false
%%%

*정리 A.2.2의 증명.* $`C`, $`\sigma`, $`S`를 고정한다. $`b`에 대한 구조적 귀납법으로 모든 조건식 $`b`에 대해 $`P(b)`를 증명한다. A.4의 여섯 형태를 하나씩 다룬다. 귀납 성질은 다음과 같다.

$$`P(b)\ \coloneqq\ \forall d_1,d_0,\mathit{pc},\quad\mathrm{at}(C,\mathit{pc},\mathrm{cbexp}(b,d_1,d_0))\ \Longrightarrow\ C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{cbexp}(b,d_1,d_0)|+\mathrm{sel}(B(b,\sigma),d_1,d_0),\,S,\,\sigma\rangle.`

$`\neg b_1`과 $`b_1\land b_2`만 자식으로 조건식을 가지므로 이 두 경우에만 귀납가정이 있다. 비교의 자식은 산술식이며 이에 대해서는 부록 A.1의 결과를 쓴다.

거리와 위치는 $`P(b)` 안에서 양화한다. [3장 §3.4](chapter-03/index.html#ch03-s2)에서는 첫 전제의 귀납가정을 다른 상태에 적용했으므로 귀납 성질 안에서 최종 상태를 양화했다. 여기서는 귀납가정을 서로 다른 거리와 위치에서 적용한다. §A.2.1의 논리곱 $`b`를 거리 $`0`과 $`5`로 컴파일한 경우를 보자. $`x\le1`에 대한 귀납가정은 $`K_1=\mathrm{cbexp}(x\le1,0,8)`을 다뤄야 하고, $`\neg(y=0)`에 대한 귀납가정은 $`0`이 아닌 위치 $`3`에서 시작하는 블록을 다뤄야 한다. 귀납법에 앞서 $`d_1,d_0,\mathit{pc}`를 고정하면 $`x\le1`에 대한 귀납가정이 $`C`에 없는 블록 $`\mathrm{cbexp}(x\le1,0,5)`를 다루게 된다. 한편 모든 귀납가정은 같은 코드 $`C`, 상태 $`\sigma`, 스택 $`S`로 적용하므로 이 셋은 고정해도 된다. 조건식의 코드는 스택과 상태를 보존한다.

*상수.* $`b=\mathsf{true}`라 하자. 그러면 $`\mathrm{sel}(B(b,\sigma),d_1,d_0)=d_1`이다. $`d_1=0`이면 블록이 비므로 전이 0번인 경로가 $`\mathit{pc}+0+0`에서 끝난다. 그 밖의 경우 블록은 $`[\mathsf{branch}(d_1)]`이다. B.2의 사실 1에 의해 $`C(\mathit{pc})=\mathsf{branch}(d_1)`이고, 분기 규칙으로 한 번 전이하면 $`\langle\mathit{pc}+1+d_1,S,\sigma\rangle`에 도달한다. 전이 하나도 경로다(B.5). 블록 길이가 $`1`이므로 이것이 필요한 구성이다. $`b=\mathsf{false}`의 경우 $`d_0`으로 같은 논증을 한다.

*비교(준비 연습).* $`b=(e_1\le e_2)`라 하자. 블록은 $`K=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{ble}(d_1,d_0)]`이다. $`\ell_1=|\mathrm{cexp}(e_1)|`, $`\ell_2=|\mathrm{cexp}(e_2)|`, $`n_1=\mathrm{eval}(e_1,\sigma)`, $`n_2=\mathrm{eval}(e_2,\sigma)`로 놓으면 $`|K|=\ell_1+\ell_2+1`이다. $`\mathrm{at}(C,\mathit{pc},K)`를 가정한다. 다음 단계는 [부록 A.1의 따름정리 A.1.4](appendix-a1/index.html#app-a1-s3)를 두 번 쓴다.

1. B.2의 사실 2를 두 번 적용하면 $`\mathrm{at}(C,\mathit{pc},\mathrm{cexp}(e_1))`, $`\mathrm{at}(C,\mathit{pc}+\ell_1,\mathrm{cexp}(e_2))`, $`\mathrm{at}(C,\mathit{pc}+\ell_1+\ell_2,[\mathsf{ble}(d_1,d_0)])`을 얻는다. 사실 1에 의해 $`C(\mathit{pc}+\ell_1+\ell_2)=\mathsf{ble}(d_1,d_0)`이다.
2. 위치 $`\mathit{pc}`와 스택 $`S`에서 $`e_1`에 따름정리 A.1.4를 적용하면 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+\ell_1,n_1::S,\sigma\rangle`를 얻는다.
3. 위치 $`\mathit{pc}+\ell_1`과 스택 $`n_1::S`에서 $`e_2`에 따름정리 A.1.4를 적용하면 $`C\vdash\langle\mathit{pc}+\ell_1,n_1::S,\sigma\rangle\to^*\langle\mathit{pc}+\ell_1+\ell_2,n_2::n_1::S,\sigma\rangle`를 얻는다.
4. $`\mathsf{ble}` 규칙(B.4)은 $`n_2`와 $`n_1`을 꺼내고 $`\langle\mathit{pc}+\ell_1+\ell_2+1+\delta,S,\sigma\rangle`로 이동한다. 여기서 $`\delta`는 $`n_1\le n_2`일 때 $`d_1`, 그 밖의 경우 $`d_0`이다. A.4에 의해 $`n_1\le n_2`가 성립할 필요충분조건은 $`B(b,\sigma)=\mathsf{true}`이다. 따라서 $`\delta=\mathrm{sel}(B(b,\sigma),d_1,d_0)`이며 새 위치는 $`\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0)`이다.
5. 2–4단계의 경로를 잇는다(B.5).

등호 비교의 경우 $`\mathsf{beq}`와 $`n_1=n_2`를 사용하여 같은 논증을 한다. 3단계에서는 블록의 시작 스택 위에 값 하나가 놓인 $`n_1::S`에 따름정리 A.1.4를 적용한다. 부록 A.1에서 모든 스택에 대해 증명한 이유다. 귀납가정은 쓰지 않았다.

*부정.* $`b=\neg b_1`이라 하자. 블록은 $`K=\mathrm{cbexp}(\neg b_1,d_1,d_0)=\mathrm{cbexp}(b_1,d_0,d_1)`이다. $`\mathrm{at}(C,\mathit{pc},K)`를 가정한다. $`P(b_1)`을 거리 $`d_0,d_1`을 이 순서로 주고 위치 $`\mathit{pc}`에서 적용한다. 그러면 $`\langle\mathit{pc}+|K|+\mathrm{sel}(B(b_1,\sigma),d_0,d_1),S,\sigma\rangle`에 이르는 경로를 얻는다. $`B(b_1,\sigma)=\mathsf{true}`이면 A.4에 의해 $`B(b,\sigma)=\mathsf{false}`이므로 $`\mathrm{sel}(B(b_1,\sigma),d_0,d_1)`과 $`\mathrm{sel}(B(b,\sigma),d_1,d_0)`은 모두 $`d_0`이다. $`B(b_1,\sigma)=\mathsf{false}`이면 둘 다 $`d_1`이다. 따라서 경로는 필요했던 구성에서 끝난다.

*논리곱.* $`b=b_1\land b_2`라 하자. $`d_1,d_0,\mathit{pc}`를 고정하고 다음과 같이 놓는다.

$$`K_2=\mathrm{cbexp}(b_2,d_1,d_0),\qquad K_1=\mathrm{cbexp}(b_1,0,|K_2|+d_0),\qquad K=K_1\mathbin{+\!\!+}K_2.`

B.7에 의해 $`K=\mathrm{cbexp}(b,d_1,d_0)`이고, B.2에 의해 $`|K|=|K_1|+|K_2|`다. 귀납가정은 다음과 같다. 속박된 거리 $`d_1',d_0'`과 위치 $`\mathit{pc}'`에 별도 기호를 써서 이 경우에 고정한 값과 구별한다.

$$`\begin{aligned}
P(b_1):\quad&\forall d_1',d_0',\mathit{pc}',\ \ \mathrm{at}(C,\mathit{pc}',\mathrm{cbexp}(b_1,d_1',d_0'))\Longrightarrow{}\\
&\qquad C\vdash\langle\mathit{pc}',S,\sigma\rangle\to^*\langle\mathit{pc}'+|\mathrm{cbexp}(b_1,d_1',d_0')|+\mathrm{sel}(B(b_1,\sigma),d_1',d_0'),\,S,\,\sigma\rangle,\\
P(b_2):\quad&\forall d_1',d_0',\mathit{pc}',\ \ \mathrm{at}(C,\mathit{pc}',\mathrm{cbexp}(b_2,d_1',d_0'))\Longrightarrow{}\\
&\qquad C\vdash\langle\mathit{pc}',S,\sigma\rangle\to^*\langle\mathit{pc}'+|\mathrm{cbexp}(b_2,d_1',d_0')|+\mathrm{sel}(B(b_2,\sigma),d_1',d_0'),\,S,\,\sigma\rangle.
\end{aligned}`

1. $`\mathrm{at}(C,\mathit{pc},K_1\mathbin{+\!\!+}K_2)`를 가정한다. 보일 것은 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K_1|+|K_2|+\mathrm{sel}(B(b,\sigma),d_1,d_0),S,\sigma\rangle`다. B.2의 사실 2에 의해 $`\mathrm{at}(C,\mathit{pc},K_1)`과 $`\mathrm{at}(C,\mathit{pc}+|K_1|,K_2)`를 얻는다.
2. $`d_1'=0`, $`d_0'=|K_2|+d_0`, $`\mathit{pc}'=\mathit{pc}`로 $`P(b_1)`을 적용한다. 그 블록 $`K_1`은 1단계에 의해 $`\mathit{pc}`에 있다. 이로부터 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K_1|+\mathrm{sel}(B(b_1,\sigma),0,|K_2|+d_0),S,\sigma\rangle`를 얻는다.
3. $`B(b_1,\sigma)=\mathsf{false}`이라 하자. 2단계에서 선택한 거리는 $`|K_2|+d_0`이므로 경로는 $`\mathit{pc}+|K_1|+|K_2|+d_0`에서 끝난다. A.4에 의해 $`B(b,\sigma)=\mathsf{false}`이므로 $`\mathrm{sel}(B(b,\sigma),d_1,d_0)=d_0`이다. 2단계의 경로가 필요한 경로다. 블록 $`K_2`를 건너뛰므로 $`P(b_2)`는 필요 없다.
4. $`B(b_1,\sigma)=\mathsf{true}`라 하자. 2단계에서 선택한 거리는 $`0`이므로 경로는 $`K_2`의 시작인 $`\langle\mathit{pc}+|K_1|,S,\sigma\rangle`에서 끝난다.
5. $`d_1'=d_1`, $`d_0'=d_0`, $`\mathit{pc}'=\mathit{pc}+|K_1|`로 $`P(b_2)`를 적용한다. 그 블록 $`K_2`는 1단계에 의해 $`\mathit{pc}+|K_1|`에 있다. 이로부터 $`C\vdash\langle\mathit{pc}+|K_1|,S,\sigma\rangle\to^*\langle\mathit{pc}+|K_1|+|K_2|+\mathrm{sel}(B(b_2,\sigma),d_1,d_0),S,\sigma\rangle`를 얻는다.
6. A.4에 의해 $`B(b_1,\sigma)=\mathsf{true}`일 때 $`B(b,\sigma)=B(b_2,\sigma)`이다. 따라서 5단계의 경로는 필요한 구성에서 끝난다. 2단계와 5단계의 경로를 잇는다(B.5).

2단계에서는 $`b_1`의 귀납가정을 거리 $`0`, $`|K_2|+d_0`으로 적용한다. 5단계에서는 $`b_2`의 귀납가정을 위치 $`\mathit{pc}+|K_1|`에서 적용한다. 두 적용 모두 이 경우의 $`d_1,d_0,\mathit{pc}`를 그대로 쓸 수 없다. 또 3단계에서 컴파일러가 $`b_1`의 거짓 거리에 $`|K_2|`를 더하는 이유를 볼 수 있다. $`K_1`의 거짓 출구 $`(\mathit{pc}+|K_1|)+(|K_2|+d_0)=\mathit{pc}+|K|+d_0`이 $`K`의 거짓 출구와 같아진다.

이로써 모든 조건식 $`b`에 대해 $`P(b)`를 증명했다. 주어진 $`d_1,d_0,\mathit{pc}`에서 $`P(b)`를 적용하면 정리 A.2.2를 얻는다. $`\square`

# 연습문제
%%%
tag := "app-a2-s4"
number := false
%%%

*A.2.1.* 가드 $`x=0\lor y=0`은 $`\neg(\neg(x=0)\land\neg(y=0))`의 줄임 표기다(A.4). 거리 $`0`과 $`4`로 이 가드의 $`\mathrm{cbexp}`를 계산하라. 코드를 위치 $`0`에 놓고 $`(\sigma(x),\sigma(y))`가 각각 $`(0,5)`, $`(3,0)`, $`(3,5)`인 상태에서 실행하라. 각 실행의 결과를 결정하는 조건 분기 명령어는 무엇이며 어느 출구에 도달하는가?

*A.2.2.* $`\mathrm{cbexp}(\mathsf{false}\land\mathsf{true},3,0)`을 계산하라. 상태와 무관하게 실행되지 않는 기계 명령어는 무엇인가? 이것이 정리 A.2.2에 모순되는가?

*A.2.3.* 귀납법을 쓰기 전에 $`d_1`과 $`d_0`을 고정하고 귀납 성질에서 $`\mathit{pc}`만 양화한다고 하자. 증명의 어느 경우가 성립하지 않는가? 각각 귀납가정이 다루는 블록과 $`C`에 실제로 놓인 블록을 밝혀라.

*심화 문제.* $`B(b_1,\sigma)=\mathsf{true}` 또는 $`B(b_2,\sigma)=\mathsf{true}`일 때 그리고 그때에만 $`B(b_1\lor b_2,\sigma)=\mathsf{true}`가 성립하는 조건식 $`b_1\lor b_2`를 추가하라. $`K_2=\mathrm{cbexp}(b_2,d_1,d_0)`으로 놓고 $`\mathrm{cbexp}(b_1\lor b_2,d_1,d_0)=\mathrm{cbexp}(b_1,|K_2|+d_1,0)\mathbin{+\!\!+}K_2`로 컴파일하라. 논리곱의 경우와 같은 방식으로 정리 A.2.2의 새 경우를 증명하라. $`x=0\lor y=0`의 코드를 연습문제 A.2.1의 코드와 비교하라.

::::proofExercise
$`b_1\land b_2`에 대한 컴파일러 계약을 증명하라. $`b_1`에 대한 두 상대 거리를 구한 뒤, 그 값이 거짓일 때와 참일 때의 출구 위치와 스택을 각각 추적하라.

:::disclosure
증명 개요

$`C`, $`\sigma`, $`S`를 고정한다. $`b`에 대한 구조적 귀납법으로 $`P(b)\coloneqq\forall d_1,d_0,\mathit{pc},\ \mathrm{at}(C,\mathit{pc},\mathrm{cbexp}(b,d_1,d_0))\Rightarrow C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{cbexp}(b,d_1,d_0)|+\mathrm{sel}(B(b,\sigma),d_1,d_0),S,\sigma\rangle`를 증명한다. 3장에서 최종 상태를 양화했듯 $`P(b)` 안에서 거리와 위치를 양화한다. 부정은 두 거리를 맞바꿔 귀납가정을 적용한다. 논리곱은 $`b_1`에 새 거리를, $`b_2`에 새 위치를 주어 적용한다. 상수에는 많아야 분기 하나가 필요하다. 비교에는 귀납가정 없이 따름정리 A.1.4를 두 번 적용한다.
:::
::::

# 세미나 읽기
%%%
tag := "app-a2-s5"
number := false
%%%

*정의 · 10분.* $`\mathsf{branch}`와 $`\mathsf{ble}`의 규칙을 써 보라(B.4). 도입부 반복문의 코드 배치를 그리고 검사 코드의 두 출구를 표시하라. $`\mathrm{cbexp}((x\le1)\land\neg(y=0),0,5)`를 계산하고 $`\sigma(x)=0`이며 $`\sigma(y)=7`인 상태에서 실행하라.

*함께 증명 · 30분.* 세 양화사를 포함한 $`P(b)`를 써 보라. 준비 연습으로 따름정리 A.1.4의 두 적용과 조건 분기 명령어 하나를 써서 비교의 경우를 증명하라. 이어서 $`P(b_1)`과 $`P(b_2)`를 쓰고 논리곱의 여섯 단계를 써라.

*증명 검토 · 20분.* 상수와 부정의 경우를 증명하라. 연습문제 A.2.3으로 각 경우에 필요한 양화사를 찾아라. 연습문제 A.2.2의 코드를 실행하고 그 실행에서 정리가 보장하지 않는 것이 무엇인지 말하라.

*진행자 힌트.* 논리곱 경우의 2단계에서는 $`b_1`의 코드를 어떤 거리로 컴파일했는지 묻는다. 5단계에서는 $`b_2`의 코드가 어느 위치에서 시작하는지 묻는다.

# 해답과 더 읽을거리
%%%
tag := "app-a2-s6"
number := false
%%%

*A.2.1.* 부정은 거리를 맞바꾸므로 코드는 $`\mathrm{cbexp}(\neg(x=0)\land\neg(y=0),4,0)`이다. 그러면 $`K_2=\mathrm{cbexp}(\neg(y=0),4,0)=\mathrm{cbexp}(y=0,0,4)=[\mathsf{load}(y),\mathsf{push}(0),\mathsf{beq}(0,4)]`이고 $`K_1=\mathrm{cbexp}(\neg(x=0),0,3)=\mathrm{cbexp}(x=0,3,0)=[\mathsf{load}(x),\mathsf{push}(0),\mathsf{beq}(3,0)]`이다. 위치 $`0`에 놓으면 블록 끝은 $`6`이다. 참 출구는 $`6`이고 거짓 출구는 $`10`이다. $`(0,5)`일 때 위치 2의 $`\mathsf{beq}`는 $`0=0`을 보고 $`2+1+3=6`으로 간다. $`(3,0)`일 때는 첫 검사가 성립하지 않아 $`3`으로 가고, 위치 5의 $`\mathsf{beq}`가 $`0=0`을 보고 $`5+1+0=6`으로 간다. $`(3,5)`일 때는 두 검사 모두 성립하지 않아 위치 5의 $`\mathsf{beq}`가 $`5+1+4=10`으로 간다. 첫 두 실행은 참 출구에, 세 번째 실행은 거짓 출구에 도달한다.

*A.2.2.* 이 경우 $`K_2=\mathrm{cbexp}(\mathsf{true},3,0)=[\mathsf{branch}(3)]`이고 $`K_1=\mathrm{cbexp}(\mathsf{false},0,1+0)=[\mathsf{branch}(1)]`이다. 블록은 $`[\mathsf{branch}(1),\mathsf{branch}(3)]`이다. $`\mathit{pc}`에서 시작하면 첫 분기는 거짓 출구 $`\mathit{pc}+2=\mathit{pc}+|K|+0`으로 간다. $`B(\mathsf{false}\land\mathsf{true},\sigma)=\mathsf{false}`이므로 계약과 일치한다. $`\mathit{pc}+1`에 있는 $`\mathsf{branch}(3)`은 실행되지 않는다. 정리가 보장하는 것은 도달하는 출구이므로 실행되지 않는 기계 명령어가 있어도 정리에 모순되지 않는다. Nipkow와 Klein의 예 8.7도 같은 현상을 설명한다.

*A.2.3.* 상수와 비교는 귀납가정을 쓰지 않아 여전히 성립한다. 부정의 경우 귀납가정은 $`\mathrm{cbexp}(b_1,d_1,d_0)`을 다루지만 $`C`에는 $`\mathrm{cbexp}(b_1,d_0,d_1)`이 놓인다. 논리곱의 경우 $`b_1`의 귀납가정은 $`\mathrm{cbexp}(b_1,d_1,d_0)`을 다루지만 $`C`에는 $`K_1=\mathrm{cbexp}(b_1,0,|K_2|+d_0)`이 놓인다. $`b_2`에 대한 귀납가정은 거리가 맞고 위치도 여전히 양화하므로 5단계는 성립한다. 위치까지 고정하면 $`K_2`가 $`\mathit{pc}+|K_1|`에서 시작하므로 5단계도 성립하지 않는다.

*심화 문제.* B.2의 사실 2에 의해 $`K_1=\mathrm{cbexp}(b_1,|K_2|+d_1,0)`은 $`\mathit{pc}`에, $`K_2`는 $`\mathit{pc}+|K_1|`에 놓인다. 거리 $`|K_2|+d_1`과 $`0`으로 $`\mathit{pc}`에서 $`P(b_1)`을 적용한다. $`B(b_1,\sigma)=\mathsf{true}`이면 경로는 참 출구 $`\mathit{pc}+|K_1|+|K_2|+d_1`에서 끝나고 $`B(b_1\lor b_2,\sigma)=\mathsf{true}`이다. $`B(b_1,\sigma)=\mathsf{false}`이면 $`\mathit{pc}+|K_1|`에서 끝난다. $`\mathit{pc}+|K_1|`에서 $`d_1,d_0`으로 $`P(b_2)`를 적용하고 $`B(b_1\lor b_2,\sigma)=B(b_2,\sigma)`임을 확인한 뒤 두 경로를 잇는다. $`x=0\lor y=0`을 거리 $`0`, $`4`로 컴파일하면 새 등식에 의해 $`\mathrm{cbexp}(y=0,0,4)`는 $`K_2`, $`\mathrm{cbexp}(x=0,3,0)`은 $`K_1`이 된다. 이는 연습문제 A.2.1과 정확히 같은 코드다.

*더 읽을거리 · 출처.* Nipkow와 Klein은 _Concrete Semantics_ §8.3에서 오프셋 $`n` 하나와 플래그 $`f`로 조건식을 컴파일한다. 그 코드는 식의 값이 $`f`와 같을 때 블록 끝에서 기계 명령어 $`n`개만큼 건너뛰고, 그 밖의 경우에는 블록 끝에서 실행을 마친다. 이 책의 거리 $`0`과 $`n`은 그 방식에서 플래그가 거짓인 경우에 해당한다. 그 책의 보조정리 8.8은 $`0\le n`을 전제로 위치 $`0`에서 코드를 단독 실행한다. 코드를 더 큰 프로그램에 놓는 데는 별도의 합성 보조정리(보조정리 8.5)를 쓴다. 같은 반복문 배치로 이 방식을 설명하고(그림 8.1), 보조정리 8.13에서 코드의 출구 범위를 정한다. Leroy의 _Compiler Verification_ 강의에서는 $`1`이나 $`0`을 스택에 넣고 조건문과 반복문에서 그 값을 $`0`과 비교하는 방법도 언급한다. 강의에서는 분기 코드가 값을 정수로 계산할 필요가 없고 스택도 보존하므로 더 단순하고 효율적이라고 설명한다. 이 코드는 논리곱의 첫 피연산자가 거짓이면 두 번째 피연산자도 건너뛴다(§A.2.1). [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf#page=110) · [출처와 Lean 이름](machine-card/index.html#machine-sources)

# 출처와 형식화
%%%
tag := "app-a2-notes"
number := false
%%%

기계 명령어, 전이, 컴파일러 $`\mathrm{cbexp}`는 스택 기계 카드에 기록한 Leroy 강의의 것이다. 정리 A.2.2는 그 강의의 컴파일된 조건식에 대한 정확성 정리다. Nipkow와 Klein도 자기 컴파일러에 대해 같은 계약을 증명한다. 그 컴파일러는 거리 두 개 대신 오프셋 하나와 플래그를 받고, 위치 $`0`에서 코드를 단독 실행하며, 오프셋이 음이 아니어야 한다. [출처와 Lean 이름](machine-card/index.html#machine-sources) · [Concrete Semantics, §8.3, p. 101](https://concrete-semantics.org/concrete-semantics.pdf#page=111)

* *정의 A.2.1.* 이 책에서 정식화했다.
* *정리 A.2.2.* CS 보조정리 8.8에 대응한다. 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`compile_bexp_correct`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L404) · [스택 기계 카드의 참고 문헌](machine-card/index.html#machine-sources)).
