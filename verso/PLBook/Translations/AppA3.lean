-- English SHA-256: e51ef20242f41e6e3e4b2c4174569066b7a88efa2f58cc81f59e477c710c327b
-- Terminology SHA-256: d4f8f8cf4aba0725d7e5b49322a9e2e4fc6192e31fc4431858ce44b878edbaf2

import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "명령 컴파일하기" =>
%%%
tag := "app-a3"
file := "appendix-a3"
number := false
%%%

:::chapterGuide
*이 부록에서.* 부록 A · IMP 스택 기계 컴파일러 보존 트랙(A.1–A.3)이다. [13장 §13.5](chapter-13/index.html#ch13-s5)에 요약되어 있다.

*선수 지식.* [2–5장](chapter-02/index.html), [부록 A.1](appendix-a1/index.html), [부록 A.2](appendix-a2/index.html), [스택 기계 카드 B.8–B.9](machine-card/index.html#machine-b8).

*이어지는 내용.* [부록 A.4–A.7](appendix-a4/index.html)에서는 IMP의 정적 분석과 최적화를 전개한다. 기계로 검사하는 컴파일러 검증은 `lean4-compiler-verification`에서 더 다룬다.
:::

$`x:=0;\ \mathsf{while}\ x\le1\ \mathsf{do}\ x:=x+1`을 컴파일하고 임의의 상태에서 실행하자. 반복문 코드는 위치 2에서 시작한다. 기계는 위치 2를 세 번 지나며, 그때 $`x`의 값은 차례로 $`0`, $`1`, $`2`다. 위치 2를 지날 때마다 반복문 코드를 실행해 프로그램 끝인 위치 10에 도달한다. 뒤에 시작한 실행은 앞선 실행의 마지막 부분이다. 첫 번째 실행의 정확성을 증명하려면 두 번째 실행에 대해서도 같은 주장이 필요하다. 이 주장은 반복문 전체의 코드를 같은 위치에서 다른 상태로 시작하는 경우를 다룬다. 본체에 대한 주장만으로는 부족하다. 반복문 실행의 유도에는 이에 대응하는 전제가 있다. 반복 규칙의 마지막 전제는 같은 반복문의 실행이다. 이 부록은 그 유도에 대한 귀납법으로, 종료하는 모든 명령의 코드가 소스 명령과 같은 방식으로 상태를 바꿈을 증명한다.

# A.3.1 컴파일된 명령과 그 배치
%%%
tag := "app-a3-s1"
number := false
%%%

명령 컴파일러([B.8](machine-card/index.html#machine-b8))는 A.4의 다섯 형태마다 하나의 절을 갖는다.

$$`\begin{aligned}
\mathrm{ccom}(\mathsf{skip})&=[\,]\\
\mathrm{ccom}(x:=e)&=\mathrm{cexp}(e)\mathbin{+\!\!+}[\mathsf{setvar}(x)]\\
\mathrm{ccom}(c_1;c_2)&=\mathrm{ccom}(c_1)\mathbin{+\!\!+}\mathrm{ccom}(c_2)\\
\mathrm{ccom}(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2)&=\mathrm{cbexp}(b,0,|K_1|+1)\mathbin{+\!\!+}K_1\mathbin{+\!\!+}[\mathsf{branch}(|K_2|)]\mathbin{+\!\!+}K_2\\
\mathrm{ccom}(\mathsf{while}\ b\ \mathsf{do}\ c)&=K_b\mathbin{+\!\!+}K_c\mathbin{+\!\!+}[\mathsf{branch}(-(|K_b|+|K_c|+1))]
\end{aligned}`

조건문에서는 $`K_1=\mathrm{ccom}(c_1)`이고 $`K_2=\mathrm{ccom}(c_2)`이다. 반복문에서는 $`K_c=\mathrm{ccom}(c)`이고 $`K_b=\mathrm{cbexp}(b,0,|K_c|+1)`이다. 아래 예와 증명에서는 반복문 본체를 $`c_1`로 쓰므로 본체의 코드는 $`K_1`이다. skip 명령은 기계 명령어를 생성하지 않는다. 대입은 $`e`의 값을 스택에 계산하고 $`\mathsf{setvar}(x)`가 그 값을 꺼내 $`x`에 저장한다. 순차 명령은 두 블록을 차례로 놓는다. 조건문과 반복문은 가드의 코드인 *검사 코드*로 시작한다. 음의 상대 거리를 가진 분기 명령어는 *뒤로 가는 분기*다. 반복문 코드는 이 분기로 끝난다.

부록 A.2에서는 검사 코드가 계약을 만족함을 증명했다([정의 A.2.1과 정리 A.2.2](appendix-a2/index.html#app-a2-s2)). $`K=\mathrm{cbexp}(b,d_1,d_0)`이고 $`\mathrm{at}(C,\mathit{pc},K)`이면 모든 스택 $`S`와 상태 $`\sigma`에 대해 다음이 성립한다.

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0),\,S,\,\sigma\rangle,`

여기서 $`\mathrm{sel}(\beta,d_1,d_0)`은 $`\beta=\mathsf{true}`일 때 $`d_1`, $`\beta=\mathsf{false}`일 때 $`d_0`이다. 명령 컴파일러는 항상 $`d_1=0`과 $`d_0=|K_1|+1`을 쓴다. 가드가 참이면 검사 코드 끝에 도달한다. 거짓이면 이어지는 기계 명령어 $`|K_1|+1`개를 건너뛴다. 이 명령어들은 코드 $`K_1`과 그 뒤의 분기 명령어 하나다.

*명령 컴파일의 배치*는 블록의 위치 $`\mathit{pc}`를 기준으로 각 코드 부분이 어디서 시작하는지 나타낸다. $`\mathit{pc}`에 놓인 반복문 $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`의 배치는 다음과 같다.

$$`\begin{aligned}
&\mathit{pc} &&\text{start of the test } K_b\\
&\mathit{pc}+|K_b| &&\text{start of the body } K_1\text{, the true exit of } K_b\\
&\mathit{pc}+|K_b|+|K_1| &&\mathsf{branch}(-(|K_b|+|K_1|+1))\\
&\mathit{pc}+|K_b|+|K_1|+1 &&\text{end of the block, the false exit of } K_b.
\end{aligned}`

검사 코드의 끝은 $`\mathit{pc}+|K_b|`이다. 참 출구 $`\mathit{pc}+|K_b|+0`은 본체의 시작이고, 거짓 출구 $`\mathit{pc}+|K_b|+(|K_1|+1)`은 블록의 끝이다. 뒤로 가는 분기는 $`\mathit{pc}+|K_b|+|K_1|`에 있다. [B.4](machine-card/index.html#machine-b4)의 규칙에 따라 분기의 목적지는 다음과 같다.

$$`(\mathit{pc}+|K_b|+|K_1|)+1-(|K_b|+|K_1|+1)=\mathit{pc},`

이 위치는 검사 코드의 시작이다. $`\mathit{pc}`에 놓인 조건문의 검사 코드를 $`K_t=\mathrm{cbexp}(b,0,|K_1|+1)`로 쓰자. 그러면 $`K_1`은 $`\mathit{pc}+|K_t|`에서 시작하고, 기계 명령어 $`\mathsf{branch}(|K_2|)`는 $`\mathit{pc}+|K_t|+|K_1|`에, $`K_2`는 $`\mathit{pc}+|K_t|+|K_1|+1`에서 시작한다. 검사 코드의 거짓 출구는 $`K_2`의 시작이다. $`K_1` 뒤의 분기는 블록 끝 $`(\mathit{pc}+|K_t|+|K_1|)+1+|K_2|`로 간다.

이제 $`W=\mathsf{while}\ x\le1\ \mathsf{do}\ x:=x+1`인 $`c=(x:=0;W)`를 보자. 본체의 코드는 $`K_1=[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus},\mathsf{setvar}(x)]`이다. 검사 코드는 $`K_b=\mathrm{cbexp}(x\le1,0,5)=[\mathsf{load}(x),\mathsf{push}(1),\mathsf{ble}(0,5)]`다. 따라서 $`\mathrm{ccom}(W)`는 기계 명령어 $`3+4+1=8`개로 이루어지고 $`\mathsf{branch}(-8)`로 끝난다. $`\mathrm{ccom}(c)`에서 $`x:=0`의 코드 $`[\mathsf{push}(0),\mathsf{setvar}(x)]`는 위치 0–1을 차지한다. 반복문 코드는 $`\mathit{pc}=2`에서 시작한다. 검사 코드는 2–4, 본체는 5–8, 뒤로 가는 분기는 9에 있고 블록은 10에서 끝난다. 위치 4의 $`\mathsf{ble}(0,5)`는 $`4+1+0=5` 또는 $`4+1+5=10`으로 간다. 위치 9의 분기는 $`9+1-8=2`로 간다.

# A.3.2 명령 코드의 계약
%%%
tag := "app-a3-s2"
number := false
%%%

예의 코드 $`C=\mathrm{ccom}(c)`를 스택 $`S`와 상태 $`\sigma`에서 실행하자. $`\sigma_0=\sigma[x\mapsto0]`, $`\sigma_1=\sigma[x\mapsto1]`, $`\sigma_2=\sigma[x\mapsto2]`로 놓는다. 실행은 $`C`에서 차례로 이어지는 여덟 경로로 나뉜다. 각 줄에서 [B.4](machine-card/index.html#machine-b4)의 접두부 $`C\vdash`는 생략한다.

$$`\begin{aligned}
&\text{(1)}\quad\langle0,S,\sigma\rangle\to^*\langle2,S,\sigma_0\rangle &&\text{code of } x:=0\\
&\text{(2)}\quad\langle2,S,\sigma_0\rangle\to^*\langle5,S,\sigma_0\rangle &&\text{test: } 0\le1 \text{ holds}\\
&\text{(3)}\quad\langle5,S,\sigma_0\rangle\to^*\langle9,S,\sigma_1\rangle &&\text{body}\\
&\text{(4)}\quad\langle9,S,\sigma_1\rangle\to\langle2,S,\sigma_1\rangle &&\mathsf{branch}(-8)\\
&\text{(5)}\quad\langle2,S,\sigma_1\rangle\to^*\langle5,S,\sigma_1\rangle &&\text{test: } 1\le1 \text{ holds}\\
&\text{(6)}\quad\langle5,S,\sigma_1\rangle\to^*\langle9,S,\sigma_2\rangle &&\text{body}\\
&\text{(7)}\quad\langle9,S,\sigma_2\rangle\to\langle2,S,\sigma_2\rangle &&\mathsf{branch}(-8)\\
&\text{(8)}\quad\langle2,S,\sigma_2\rangle\to^*\langle10,S,\sigma_2\rangle &&\text{test: } 2\le1 \text{ fails}
\end{aligned}`

각 경로 안에서 검사 코드와 본체는 $`S` 위에 정수를 넣고 다시 꺼낸다. 모든 경로 끝에서 스택은 다시 $`S`다.

$`\sigma\vdash c\Downarrow\sigma_2`의 유도에도 같은 포함 관계가 있다. 그 뿌리는 전제 $`\sigma\vdash x:=0\Downarrow\sigma_0`과 $`E_0:\sigma_0\vdash W\Downarrow\sigma_2`에 순차 규칙을 적용한다. 유도 $`E_0`은 전제 $`\sigma_0\vdash x:=x+1\Downarrow\sigma_1`과 $`E_1:\sigma_1\vdash W\Downarrow\sigma_2`에 반복 규칙을 적용한다. 유도 $`E_1`도 전제 $`\sigma_1\vdash x:=x+1\Downarrow\sigma_2`와 $`E_2:\sigma_2\vdash W\Downarrow\sigma_2`에 그 규칙을 적용한다. 유도 $`E_2`는 반복문 종료 규칙을 쓴다. 각 유도는 실행의 한 부분에 대응한다. 전제 $`\sigma\vdash x:=0\Downarrow\sigma_0`은 경로 (1)에, $`E_0`은 경로 (2)–(8)에, $`E_1`은 (5)–(8)에, $`E_2`는 (8)에 대응한다. 반복문 유도 셋은 모두 같은 명령 $`W`를 다룬다. 그에 대응하는 실행은 각각 다른 상태로 같은 위치 $`2`에서 시작하며 모두 위치 $`10`에서 끝난다.

*정의 A.3.1 (명령 코드의 계약).* $`K`를 코드, $`c`를 명령이라 하자. 컴파일된 블록은 블록 끝까지 실행되고, 처음 받은 스택을 복원하며, 소스 명령의 최종 상태를 만들어야 한다. 블록이 더 큰 프로그램의 어디에 놓이든 성립해야 한다. $`\sigma\vdash c\Downarrow\sigma'`인 모든 상태 $`\sigma,\sigma'`과 $`\mathrm{at}(C,\mathit{pc},K)`인 모든 코드 $`C`, 위치 $`\mathit{pc}`, 스택 $`S`에 대해 다음이 성립하면, 코드 $`K`가 $`c`에 대한 *계약을 만족한다*고 한다.

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|,\,S,\,\sigma'\rangle.`

계약에는 네 부분이 있다. 실행은 $`K`의 첫 위치에서 시작해 마지막 기계 명령어 바로 다음 위치에 도달한다. 상태는 $`c`의 소스 실행에서처럼 $`\sigma`에서 $`\sigma'`으로 바뀐다. 스택은 다시 $`S`다. $`K`를 둘러싼 코드는 임의이므로 $`K`는 어느 프로그램의 어느 위치에나 놓일 수 있다. 예에서 $`\mathrm{ccom}(W)`는 위치 $`2`에 있고, 경로 (2)–(8)은 $`\langle2,S,\sigma_0\rangle`에서 $`\langle2+8,S,\sigma_2\rangle`로 이어진다.

반복문은 상태가 달라진 채 같은 코드 위치로 돌아올 수 있다. 머리로 돌아올 때마다 원시 실행 유도의 남은 부분을 보면 기계가 이어서 무엇을 해야 하는지 알 수 있다. 정리의 결론에서 탈출 위치, 처음과 같은 스택, 새 상태를 찾아보자.

*정리 A.3.2 (컴파일된 명령은 계약을 만족한다).* 모든 명령 $`c`와 상태 $`\sigma,\sigma'`에 대해 $`\sigma\vdash c\Downarrow\sigma'`이면, $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))`인 모든 코드 $`C`, 위치 $`\mathit{pc}`, 스택 $`S`에서 다음이 성립한다.

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{ccom}(c)|,\,S,\,\sigma'\rangle.`

즉 $`\mathrm{ccom}(c)`는 $`c`에 대한 계약을 만족한다. $`C`, $`\mathit{pc}`, $`S`에 대한 양화사는 전제 $`\sigma\vdash c\Downarrow\sigma'` 뒤에 온다. 따라서 그 전제의 유도에 대해 귀납할 때 세 양화사를 귀납 성질에 포함한다.

# A.3.3 유도에 대한 귀납법을 이용한 증명
%%%
tag := "app-a3-s3"
number := false
%%%

왜 유도에 대해 귀납하는가? 예의 $`E_0`을 보자. 여기에 대응하는 경로 (2)–(8)은 $`W`의 코드를 $`\langle2,S,\sigma_1\rangle`에서 실행하는 경로 (5)–(8)을 포함한다. 명령에 대한 구조적 귀납법에서 $`W`의 경우 귀납가정은 본체 $`x:=x+1`에 대해서만 주어진다. 그 가정은 본체의 경로 (3)과 (6)을 다루므로 반복문 전체의 실행 (5)–(8)에는 쓸 수 없다. 정리에서 기계 경로를 구성해야 하므로 경로 길이에 대한 귀납법도 쓸 수 없다. 유도 $`E_0`의 전제 $`E_1:\sigma_1\vdash W\Downarrow\sigma_2`는 반복문 $`W` 자체를 다룬다. $`E_1`의 높이는 $`E_0`보다 작다(A.5). 따라서 유도에 대한 귀납법([3장 §3.3](chapter-03/index.html#ch03-s1))에서는 $`E_1`에 대한 귀납가정을 얻으며, 이는 경로 (5)–(8)을 다룬다.

*정리 A.3.2의 증명.* $`D`에 대한 귀납법으로 모든 실행 유도 $`D`에 대해 $`P(D)`를 증명한다. $`D:\sigma\vdash c\Downarrow\sigma'`의 경우 $`D`의 결론에서 $`\sigma,c,\sigma'`을 읽는다. 귀납 성질은 다음과 같다.

$$`P(D)\ \coloneqq\ \forall C,\mathit{pc},S,\quad\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))\ \Longrightarrow\ C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{ccom}(c)|,\,S,\,\sigma'\rangle.`

[3장 §3.4](chapter-03/index.html#ch03-s2)에서 최종 상태를 양화했듯 여기서는 $`P(D)` 안에서 위치를 양화한다. 증명에서는 블록의 각 부분이 시작하는 곳에서 귀납가정을 적용한다. 순차 명령의 $`c_2` 코드는 $`\mathit{pc}`가 아닌 $`\mathit{pc}+|K_1|`에서 시작한다. 정리 A.3.2의 진술과 같이 코드 $`C`와 스택 $`S`도 $`P(D)` 안에서 양화한다. 다만 명령 코드는 주어진 스택으로 시작하고 같은 스택으로 끝나므로 모든 귀납가정은 해당 경우의 $`C`와 $`S`에 적용한다. 따라서 부록 A.2에서 코드와 스택을 고정했듯 $`C`와 $`S`는 귀납법을 시작하기 전에 고정해도 된다(연습문제 A.3.2).

*skip와 대입.* $`D`가 skip 규칙으로 끝나면 $`c=\mathsf{skip}`이고 $`\sigma'=\sigma`이다. 블록이 비므로 전이 0번인 경로가 $`\langle\mathit{pc}+0,S,\sigma'\rangle`에서 끝난다. $`D`가 대입 규칙으로 끝나면 $`c`는 $`x:=e`이고 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다. $`\mathrm{at}(C,\mathit{pc},\mathrm{cexp}(e)\mathbin{+\!\!+}[\mathsf{setvar}(x)])`를 가정하고 $`\ell=|\mathrm{cexp}(e)|`로 놓는다. B.2의 사실 2에 의해 $`\mathrm{cexp}(e)`는 $`\mathit{pc}`에 있고, 사실 2와 1에 의해 $`C(\mathit{pc}+\ell)=\mathsf{setvar}(x)`이다. 따름정리 A.1.4로 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+\ell,\mathrm{eval}(e,\sigma)::S,\sigma\rangle`를 얻는다. $`\mathsf{setvar}` 규칙(B.4)이 $`\langle\mathit{pc}+\ell+1,S,\sigma'\rangle`으로 가는 전이 하나를 더한다. 두 경로를 잇는다(B.5). 귀납가정은 쓰지 않는다.

*순차 명령(준비 연습).* $`D`가 순차 규칙으로 끝난다고 하자. 그러면 $`c=c_1;c_2`이고, 어떤 상태 $`\sigma_1`에 대해 $`D`의 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`이다. $`C,\mathit{pc},S`를 고정하고 $`\mathrm{at}(C,\mathit{pc},K_1\mathbin{+\!\!+}K_2)`를 가정한다.

1. B.2의 사실 2에 의해 $`\mathrm{at}(C,\mathit{pc},K_1)`과 $`\mathrm{at}(C,\mathit{pc}+|K_1|,K_2)`를 얻는다.
2. $`C,\mathit{pc},S`에서 $`P(D_1)`을 적용하면 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K_1|,S,\sigma_1\rangle`을 얻는다.
3. $`C,\mathit{pc}+|K_1|,S`에서 $`P(D_2)`를 적용하면 $`C\vdash\langle\mathit{pc}+|K_1|,S,\sigma_1\rangle\to^*\langle\mathit{pc}+|K_1|+|K_2|,S,\sigma'\rangle`을 얻는다.
4. 두 경로를 잇는다(B.5). $`|\mathrm{ccom}(c)|=|K_1|+|K_2|`이므로(B.2) 이것이 필요한 경로다.

*조건문.* $`D`가 조건문 규칙으로 끝난다고 하자. 그러면 $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`이고 전제는 $`D_1:\sigma\vdash k\Downarrow\sigma'`이다. $`k`는 $`B(b,\sigma)=\mathsf{true}`일 때 $`c_1`, 그 밖의 경우 $`c_2`다(A.5). $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))`를 가정한다. B.2의 사실 2에 의해 각 부분은 §A.3.1의 배치대로 놓이고, 사실 1에 의해 $`C(\mathit{pc}+|K_t|+|K_1|)=\mathsf{branch}(|K_2|)`다. $`\mathit{pc}`에 정리 A.2.2를 적용하면 $`\langle\mathit{pc}+|K_t|+\mathrm{sel}(B(b,\sigma),0,|K_1|+1),S,\sigma\rangle`에 이르는 경로를 얻는다. $`B(b,\sigma)=\mathsf{true}`이면 이 위치는 $`K_1`의 시작이고 $`k=c_1`이다. 그러면 $`\mathit{pc}+|K_t|`에서 $`P(D_1)`을 적용해 $`\langle\mathit{pc}+|K_t|+|K_1|,S,\sigma'\rangle`에 도달하고, 분기 규칙으로 블록 끝 $`\langle\mathit{pc}+|K_t|+|K_1|+1+|K_2|,S,\sigma'\rangle`으로 이동한다. $`B(b,\sigma)=\mathsf{false}`이면 경로는 $`K_2`의 시작인 $`\mathit{pc}+|K_t|+|K_1|+1`에서 끝나고 $`k=c_2`다. 그러면 그 위치에서 $`P(D_1)`을 적용해 상태 $`\sigma'`으로 블록 끝에 도달한다. 두 경우 모두 경로를 잇는다.

*반복문 종료.* $`D`가 반복문 종료 규칙으로 끝난다고 하자. 그러면 $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`, $`B(b,\sigma)=\mathsf{false}`, $`\sigma'=\sigma`다. $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(W))`를 가정한다. B.2의 사실 2에 의해 $`K_b`는 $`\mathit{pc}`에 있다. $`\mathrm{sel}(\mathsf{false},0,|K_1|+1)=|K_1|+1`로 정리 A.2.2를 적용하면 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K_b|+|K_1|+1,S,\sigma\rangle`를 얻으며, 그 종점은 $`\langle\mathit{pc}+|\mathrm{ccom}(W)|,S,\sigma'\rangle`이다. 귀납가정은 쓰지 않는다.

*반복.* $`D`가 반복 규칙으로 끝난다고 하자. 그러면 $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이다. 전체 명령을 $`c`로 쓰므로 본체는 $`c_1`로 쓴다. $`D`에서 어떤 상태 $`\sigma_1`에 대해 $`B(b,\sigma)=\mathsf{true}`, $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash W\Downarrow\sigma'`을 얻는다. 다음과 같이 놓자.

$$`K_1=\mathrm{ccom}(c_1),\qquad K_b=\mathrm{cbexp}(b,0,|K_1|+1),\qquad d=-(|K_b|+|K_1|+1).`

B.8에 의해 $`\mathrm{ccom}(W)=K_b\mathbin{+\!\!+}K_1\mathbin{+\!\!+}[\mathsf{branch}(d)]`이고 B.2에 의해 $`|\mathrm{ccom}(W)|=|K_b|+|K_1|+1`이다. 귀납가정은 다음과 같다. 속박 변수 $`C',\mathit{pc}',S'`을 이 경우에 고정한 값과 구별하여 쓴다.

$$`\begin{aligned}
P(D_1):\quad&\forall C',\mathit{pc}',S',\ \ \mathrm{at}(C',\mathit{pc}',K_1)\Longrightarrow C'\vdash\langle\mathit{pc}',S',\sigma\rangle\to^*\langle\mathit{pc}'+|K_1|,\,S',\,\sigma_1\rangle,\\
P(D_2):\quad&\forall C',\mathit{pc}',S',\ \ \mathrm{at}(C',\mathit{pc}',\mathrm{ccom}(W))\Longrightarrow C'\vdash\langle\mathit{pc}',S',\sigma_1\rangle\to^*\langle\mathit{pc}'+|\mathrm{ccom}(W)|,\,S',\,\sigma'\rangle.
\end{aligned}`

1. $`C,\mathit{pc},S`를 고정하고 $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(W))`를 가정한다. 보일 것은 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K_b|+|K_1|+1,S,\sigma'\rangle`이다.
2. B.2의 사실 2를 두 번 적용하면 $`\mathrm{at}(C,\mathit{pc},K_b)`, $`\mathrm{at}(C,\mathit{pc}+|K_b|,K_1)`, $`\mathrm{at}(C,\mathit{pc}+|K_b|+|K_1|,[\mathsf{branch}(d)])`를 얻는다. 사실 1에 의해 $`C(\mathit{pc}+|K_b|+|K_1|)=\mathsf{branch}(d)`다.
3. $`\mathit{pc}`의 $`K_b`에 스택 $`S`와 상태 $`\sigma`로 정리 A.2.2를 적용한다. $`B(b,\sigma)=\mathsf{true}`이므로 $`\mathrm{sel}(B(b,\sigma),0,|K_1|+1)=0`이다. 그 결과 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K_b|,S,\sigma\rangle`를 얻으며, 본체 시작 위치에서 끝난다.
4. $`C'=C`, $`\mathit{pc}'=\mathit{pc}+|K_b|`, $`S'=S`로 $`P(D_1)`을 적용한다. 그 전제는 2단계에 의해 성립한다. 이로부터 $`C\vdash\langle\mathit{pc}+|K_b|,S,\sigma\rangle\to^*\langle\mathit{pc}+|K_b|+|K_1|,S,\sigma_1\rangle`을 얻는다.
5. 2단계와 분기 규칙(B.4)에 의해 $`C\vdash\langle\mathit{pc}+|K_b|+|K_1|,S,\sigma_1\rangle\to\langle\mathit{pc}+|K_b|+|K_1|+1+d,S,\sigma_1\rangle`이다. 목적지는 반복문 코드의 시작이다. 즉 $`(\mathit{pc}+|K_b|+|K_1|)+1-(|K_b|+|K_1|+1)=\mathit{pc}`다. 따라서 전이는 $`\langle\mathit{pc},S,\sigma_1\rangle`에서 끝난다. 전이 하나도 경로다(B.5).
6. $`C'=C`, $`\mathit{pc}'=\mathit{pc}`, $`S'=S`로 $`P(D_2)`를 적용한다. 전제 $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(W))`는 1단계의 가정이다. 이로부터 $`C\vdash\langle\mathit{pc},S,\sigma_1\rangle\to^*\langle\mathit{pc}+|\mathrm{ccom}(W)|,S,\sigma'\rangle`을 얻으며 $`\mathit{pc}+|\mathrm{ccom}(W)|=\mathit{pc}+|K_b|+|K_1|+1`이다.
7. 3–6단계의 경로를 잇는다(B.5). 그 결과는 1단계에서 요구한 대로 $`\langle\mathit{pc},S,\sigma\rangle`에서 $`\langle\mathit{pc}+|K_b|+|K_1|+1,S,\sigma'\rangle`으로 이어진다.

6단계에서는 반복문 $`W` 자체에 대한 귀납가정을 적용한다. $`D_2`는 $`D`의 직계 부분 실행 유도이므로 높이가 더 작고(A.5), $`P(D_2)`는 귀납가정이다. $`c`에 대한 구조적 귀납법에서는 이 가정을 얻을 수 없다. 4단계는 $`\mathit{pc}`에서가 아니라 위치 $`\mathit{pc}+|K_b|`에서 $`P(D_1)`을 적용한다. 5단계에서 코드 배치가 쓰인다. 그 등식은 6단계에서 $`W`의 코드가 있어야 하는 위치로 기계를 되돌린다. 예에서 $`D=E_0`과 $`\mathit{pc}=2`로 놓자. 3, 4, 5단계는 각각 경로 (2), (3), (4)이며, 예의 중간 상태 $`\sigma_1`을 거친다. 6단계에서는 $`P(E_1)`을 적용해 경로 (5)–(8)을 얻는다.

이로써 모든 유도 $`D`에 대해 $`P(D)`를 증명했다. 주어진 유도와 $`C,\mathit{pc},S`에서 $`P(D)`를 적용하면 정리 A.3.2를 얻는다. $`\square`

# A.3.4 정리의 적용 범위
%%%
tag := "app-a3-s4"
number := false
%%%

전체 프로그램 $`c`는 $`\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`로 컴파일하고 $`\langle0,[\,],\sigma\rangle`에서 시작한다([B.9](machine-card/index.html#machine-b9)).

*따름정리 A.3.3 (전체 프로그램).* 모든 명령 $`c`와 상태 $`\sigma,\sigma'`에 대해 $`\sigma\vdash c\Downarrow\sigma'`이면, $`\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`를 실행하는 기계는 $`\sigma`에서 시작하여 최종 상태 $`\sigma'`으로 정상 종료한다.

*증명.* $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`로 놓는다. $`C`의 양쪽에 빈 목록을 두면 $`\mathrm{at}(C,0,C)`가 성립한다. B.2의 사실 2에 의해 $`\mathrm{at}(C,0,\mathrm{ccom}(c))`와 $`\mathrm{at}(C,|\mathrm{ccom}(c)|,[\mathsf{halt}])`를 얻고, 사실 1에 의해 $`C(|\mathrm{ccom}(c)|)=\mathsf{halt}`이다. $`\mathit{pc}=0`, $`S=[\,]`으로 정리 A.3.2를 적용하면 $`C\vdash\langle0,[\,],\sigma\rangle\to^*\langle|\mathrm{ccom}(c)|,[\,],\sigma'\rangle`을 얻는다. 이는 B.9의 의미에서 최종 상태 $`\sigma'`으로 정상 종료하는 것이다. $`\square`

전제 $`\sigma\vdash c\Downarrow\sigma'`에 의해 정리 A.3.2와 따름정리 A.3.3은 종료하는 소스 프로그램에 적용된다. B.9에는 기계 동작 세 가지가 있다. 따름정리 A.3.3은 종료하는 소스 프로그램을 컴파일하면 기계가 첫 번째 동작인 정상 종료를 하며 최종 상태도 같다고 말한다. 정리의 범위 밖인 경우를 살펴보자.

이 결과를 정제([§6.1](chapter-06/index.html#ch06-s1))와 비교할 때는 정리의 방향이 중요하다. 여기서 주어진 증거는 종료하는 소스 실행이다. 결론은 정해진 출구 위치, 스택, 상태에 도달하는 컴파일 코드의 경로를 준다. 모든 타깃 동작을 소스가 허용함을 보이려면 주어진 타깃 동작에서 출발해야 한다.

*발산하는 소스 프로그램.* 명령 $`c`가 상태 $`\sigma`에서 종료하지 않는 경우를 보자. 이때 종료 유도가 없어서 정리를 적용할 수 없다. $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`을 보자. 종료하는 실행은 없고([2장 §2.4](chapter-02/index.html#ch02-s4)), 모든 상태에서 무한 경로가 있다([4장 예 4.16](chapter-04/index.html#ch04-s3)). 본체 코드는 비어 있고 $`\mathrm{cbexp}(\mathsf{true},0,1)=[\,]`이므로 반복문은 $`[\mathsf{branch}(-1)]`로 컴파일된다. 전체 프로그램 $`[\mathsf{branch}(-1),\mathsf{halt}]`에서 위치 $`0`의 분기는 $`0+1-1=0`으로 돌아간다. 소스 프로그램과 마찬가지로 기계도 발산한다. 이 부록에서 증명한 결과만으로는 모든 발산 프로그램이 이와 같다고 결론 내릴 수 없다. 일반적으로 발산 보존을 증명하려면 소스 프로그램을 한 걸음씩 따라가는 다른 방법이 필요하다(더 읽을거리 참조).

*관찰할 수 있는 출력.* 정수 1을 출력하고 상태는 그대로 두는 명령 `print(1)`로 IMP를 확장하자. `L`을 앞서 본 출력 없는 반복문이라 하자. `L`과 `print(1); L`은 모두 영원히 실행된다. 출력을 보는 독자는 두 실행을 구별할 수 있다. 두 번째 실행만 1을 출력하기 때문이다. *트레이스*는 관찰 가능한 사건을 실행 순서대로 기록하며, 관찰할 사건이 없는 걸음은 생략한다. 이 예에서 두 무한 실행의 출력 트레이스는 각각 빈 목록과 1 하나를 담은 목록이므로 둘 다 유한하다. 출력 명령을 지우면 최종 상태가 없다는 점은 같지만 트레이스가 바뀐다. 확장된 언어의 컴파일러 정리에서는 타깃 실행이 어떤 사건을 재현해야 하는지, 발산을 보존한다는 말이 무엇인지 명시해야 한다. 정리 A.3.2는 원래 IMP의 명령을 다룬다.

*실패하는 소스 프로그램.* 소스 프로그램이 skip 명령과 다른 명령을 가지면서 전이가 없는 구성에 도달하면 실패한다. IMP에는 그런 프로그램이 없다. [4장 보조정리 4.12](chapter-04/index.html#ch04-progress)에 따라 skip 이외의 명령을 가진 모든 구성에는 전이가 있다. 0으로 나누기처럼 실패할 수 있는 연산이 있는 언어에서는 실패하는 실행에도 유도가 없다. 이때 실패하는 프로그램을 컴파일한 코드는 정리의 범위 밖이다. 기계가 오류로 멈추거나(B.9) 임의의 상태에서 끝날 수 있다.

*역방향.* 정리는 주어진 소스 실행에서 기계 실행을 얻는다. 이 정리로는 기계 실행에서 소스 실행을 얻을 수 없다. 이 역방향은 Nipkow와 Klein이 자기 컴파일러에 대해 보조정리 8.18로 증명한다. [13장](chapter-13/index.html)에서는 이 정리와 1부의 다른 정확성 정리의 전제들을 함께 정리한다.

# 연습문제
%%%
tag := "app-a3-s5"
number := false
%%%

*A.3.1.* $`\mathsf{if}\ x=0\ \mathsf{then}\ y:=1\ \mathsf{else}\ y:=2`를 컴파일하고 더 큰 프로그램의 위치 $`3`에 놓아라. 각 부분의 시작, 블록의 끝, 각 분기 명령어의 목적지를 구하라. $`\sigma(x)=0`인 상태와 $`\sigma(x)=5`인 상태에서 각각 실행하라. 각 실행에서 조건문 경우의 귀납가정은 어느 위치에 적용되는가?

*A.3.2.* 귀납을 시작하기 전에 위치를 고정한 귀납 성질 $`P_{\mathit{pc}}(D)\coloneqq\forall C,S,\ \mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))\Rightarrow C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{ccom}(c)|,S,\sigma'\rangle`을 생각하자. 증명의 어느 경우가 성립하지 않으며, 그 경우마다 어느 위치에 귀납가정이 필요한가? 반복의 경우 어느 단계가 여전히 성립하는가? 위치를 양화하고 대신 $`C`와 $`S`를 고정하면 무엇이 성립하지 않는가?

*A.3.3.* 컴파일러가 모든 반복문을 $`\mathsf{branch}(-(|K_b|+|K_1|))`로 끝낸다고 하자. 이 변경을 적용해 $`x:=0;\ \mathsf{while}\ x\le1\ \mathsf{do}\ x:=x+1`을 컴파일하고 스택 $`[7]`에서 실행하라. 어디서 실행이 끝나며, 그때 스택과 $`x`의 값은 무엇인가? 빈 스택에서 시작하면 어떻게 되는가? 반복 경우의 어느 단계가 성립하지 않는가?

*심화 문제.* 규칙 두 개로 명령 $`\mathsf{if}\ b\ \mathsf{then}\ c_1`을 추가하라. $`B(b,\sigma)=\mathsf{true}`이고 $`\sigma\vdash c_1\Downarrow\sigma'`이면 $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c_1\Downarrow\sigma'`이다. $`B(b,\sigma)=\mathsf{false}`이면 $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c_1\Downarrow\sigma`다. $`K_1=\mathrm{ccom}(c_1)`로 놓고 $`\mathrm{cbexp}(b,0,|K_1|)\mathbin{+\!\!+}K_1`로 컴파일하라. 코드 배치를 그리고 정리 A.3.2의 새 두 경우를 증명하라. 이 코드에 별도의 분기 명령어가 필요 없는 이유는 무엇인가?

::::proofExercise
가드가 참인 반복의 경우에 정리 A.3.2를 증명하라. 검사 코드, 본체, 뒤로 가는 분기를 지나는 동안 프로그램 카운터, 상태, 스택을 추적하라. 반복문의 남은 실행에 대한 귀납가정을 어디서 적용할 수 있는가?

:::disclosure
증명 개요

유도 $`D:\sigma\vdash c\Downarrow\sigma'`에 대해 귀납 성질 $`P(D)\coloneqq\forall C,\mathit{pc},S,\ \mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))\Rightarrow C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{ccom}(c)|,S,\sigma'\rangle`을 증명한다. 각 경우에서 B.2로 블록을 나누고 경로를 잇는다. 대입에는 따름정리 A.1.4, 가드에는 정리 A.2.2, 분기 명령어마다 전이 한 번을 사용하고 각 부분에는 귀납가정을 적용한다. 귀납가정을 각 부분의 시작에서 적용하므로 $`P(D)` 안에서 위치를 양화한다.
:::
::::

# 세미나 읽기
%%%
tag := "app-a3-s6"
number := false
%%%

*정의 · 10분.* $`\mathrm{ccom}`의 다섯 절을 써 보라. $`x:=0;\ \mathsf{while}\ x\le1\ \mathsf{do}\ x:=x+1`을 컴파일하고 반복문 코드의 배치를 표시한 뒤 $`\mathsf{ble}(0,5)`와 $`\mathsf{branch}(-8)`의 목적지를 구하라.

*함께 증명 · 30분.* 세 양화사를 포함한 $`P(D)`를 써 보라. 준비 연습으로 순차 명령의 경우를 증명하라. 이어서 반복 규칙의 $`P(D_1)`과 $`P(D_2)`를 쓰고 반복 경우의 일곱 단계를 써라. 앞의 예에서 5단계를 확인하라.

*증명 검토 · 20분.* 조건문과 반복문 종료의 경우를 증명하라. 연습문제 A.3.2로 각 경우에 필요한 양화사를 찾아라. $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`을 컴파일하고 정리 A.3.2가 이 명령에 대해 무엇을 말하는지 설명하라.

*진행자 힌트.* 5단계에서는 뒤로 가는 분기가 어디에 도달하는지 묻는다. 6단계에서는 귀납가정이 어느 유도에 관한 것인지, 명령이 같은데도 그 유도가 $`D`보다 작은 이유가 무엇인지 묻는다.

# 해답과 더 읽을거리
%%%
tag := "app-a3-s7"
number := false
%%%

*A.3.1.* 이 경우 $`K_1=[\mathsf{push}(1),\mathsf{setvar}(y)]`, $`K_2=[\mathsf{push}(2),\mathsf{setvar}(y)]`, $`K_t=\mathrm{cbexp}(x=0,0,3)=[\mathsf{load}(x),\mathsf{push}(0),\mathsf{beq}(0,3)]`이다. 위치 $`3`에 놓으면 검사 코드는 3–5, $`K_1`은 6–7, $`\mathsf{branch}(2)`는 8, $`K_2`는 9–10에 있으며 블록은 11에서 끝난다. 위치 5의 $`\mathsf{beq}(0,3)`은 $`5+1+0=6` 또는 $`5+1+3=9`로 간다. 위치 8의 분기는 $`8+1+2=11`로 간다. $`\sigma(x)=0`일 때 검사 코드는 6에 도달하고, $`y:=1`의 코드는 $`y=1`로 8에 도달하며, 분기는 11에 도달한다. 귀납가정은 전제 $`\sigma\vdash y:=1\Downarrow\sigma[y\mapsto1]`에 대해 위치 6에서 적용한다. $`\sigma(x)=5`일 때 검사 코드는 9에 도달하고, $`y:=2`의 코드는 $`y=2`로 11에 도달한다. 귀납가정은 위치 9에서 적용한다.

*A.3.2.* skip, 대입, 반복문 종료는 귀납가정을 쓰지 않아 여전히 성립한다. 순차 명령의 경우 $`c_2`의 귀납가정을 $`\mathit{pc}+|K_1|`에서 적용해야 한다. 조건문의 경우 $`\mathit{pc}+|K_t|` 또는 $`\mathit{pc}+|K_t|+|K_1|+1`에서 귀납가정을 적용해야 한다. 반복의 경우 4단계에서 $`\mathit{pc}+|K_b|`에 $`P(D_1)`을 적용해야 하므로 4단계는 성립하지 않는다. 6단계는 뒤로 가는 분기가 $`\mathit{pc}` 자체로 돌아오므로 성립한다. 대신 $`C`와 $`S`를 고정해도 증명은 성립한다. 모든 귀납가정은 해당 경우의 코드와 스택에서 적용하기 때문이다.

*A.3.3.* 위치 9의 분기는 이제 $`\mathsf{branch}(-7)`이므로 검사 코드의 첫 기계 명령어보다 한 칸 뒤인 $`9+1-7=3`으로 간다. 첫 반복은 이전과 같이 실행되고 $`x=1`이고 스택이 $`[7]`인 채로 위치 9에 도달한다. 분기가 위치 3으로 이동하면 $`\mathsf{push}(1)`이 $`[1,7]`을 만든다. 위치 4의 $`\mathsf{ble}(0,5)`는 $`n_2=1`과 $`n_1=7`을 꺼낸다. $`7\le1`이 성립하지 않으므로 빈 스택으로 $`4+1+5=10`에 도달한다. 실행은 코드 끝에서 $`x=1`로 마치고 스택 $`[7]`을 잃는다. 소스 프로그램의 최종 값은 $`x=2`이다. 빈 스택에서 시작하면 위치 4의 $`\mathsf{ble}`가 정수 하나만 만나므로 그 구성에서는 전이가 없다. 전체 프로그램에서는 오류로 멈춘다(B.9). 반복 경우의 5단계 등식은 $`(\mathit{pc}+|K_b|+|K_1|)+1-(|K_b|+|K_1|)=\mathit{pc}+1`이 된다. $`W`의 코드가 $`\mathit{pc}+1`에 놓이지 않으므로 6단계에서 $`P(D_2)`를 적용할 수 없다.

*심화 문제.* 블록을 $`\mathit{pc}`에 놓으면 검사 코드 $`K_t=\mathrm{cbexp}(b,0,|K_1|)`은 $`\mathit{pc}`에서, $`K_1`은 $`\mathit{pc}+|K_t|`에서 시작하며 블록은 $`\mathit{pc}+|K_t|+|K_1|`에서 끝난다. 검사 코드의 거짓 출구는 블록 끝이다. $`B(b,\sigma)=\mathsf{true}`이면 정리 A.2.2는 $`\langle\mathit{pc}+|K_t|,S,\sigma\rangle`에 도달한다. 위치 $`\mathit{pc}+|K_t|`에서 전제 $`\sigma\vdash c_1\Downarrow\sigma'`의 귀납가정을 적용하면 $`\langle\mathit{pc}+|K_t|+|K_1|,S,\sigma'\rangle`에 도달한다. 두 경로를 잇는다. $`B(b,\sigma)=\mathsf{false}`이면 정리 A.2.2로 곧바로 $`\langle\mathit{pc}+|K_t|+|K_1|,S,\sigma\rangle`에 도달하고 $`\sigma'=\sigma`다. 두 갈래가 있는 조건문에서는 $`K_1` 뒤에 $`K_2`를 건너뛰는 $`\mathsf{branch}(|K_2|)`가 필요하다. 여기서는 블록 안에서 $`K_1` 뒤에 코드가 없으므로 $`K_1`의 끝이 이미 블록 끝이다.

*더 읽을거리 · 발산하는 프로그램.* Leroy의 _Compiler Verification_ 강의에서 컴파일러 장의 마지막 부분은 발산하는 프로그램의 코드가 발산함을 증명한다. 큰걸음 유도로는 끝나지 않는 실행을 기술할 수 없으므로 강의는 작은걸음 의미론을 쓴다. 구성은 현재 다루는 명령, 남은 작업을 기록한 연속, 그리고 상태로 이루어진다. 강의에서는 소스의 각 걸음에 기계 전이의 유한 경로가 대응하고, 빈 경로에 대응하는 소스 걸음은 소스 구성의 자연수 척도를 감소시킴을 증명한다. 예를 들어 순차 명령의 첫 명령으로 초점을 옮기고 두 번째 명령을 연속에 기록하는 걸음에서는 기계 명령어를 실행하지 않는다. 척도가 무한히 감소할 수는 없으므로 소스의 무한 실행으로부터 기계의 무한 실행을 얻는다. 같은 모의로 전체 프로그램의 종료 경우도 얻는다. 이때는 큰걸음 대신 이 작은걸음 의미론으로 진술한다. [Leroy 강의의 컴파일러 장](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean)

*더 읽을거리 · 출처.* Nipkow와 Klein은 _Concrete Semantics_ §8.4에서 큰걸음 의미론의 규칙에 대한 귀납법으로 보조정리 8.9를 증명한다. 그 코드는 위치 $`0`에서 단독으로 실행되며, 보조정리 8.5로 그런 실행을 합성한다. 역방향인 보조정리 8.18은 명령에 대한 구조적 귀납법으로 증명하며, 반복문의 경우에는 기계 실행의 길이에 대한 중첩 귀납법을 쓴다. 정리 8.19는 두 방향을 결합한다. IMP와 같은 결정적 언어에서 역방향은 종료 보존으로 환원된다고 설명한다. 우리 기계도 결정적이다. 각 구성에 전이가 많아야 하나다(B.4). 따라서 $`\sigma\vdash c\Downarrow\sigma'`이면 따름정리 A.3.3의 실행이 $`\langle0,[\,],\sigma\rangle`에서 시작하는 유일한 실행이고, 컴파일된 프로그램은 $`\sigma`에서 발산하거나 오류로 멈출 수 없다. 이 결론에는 정리 A.3.2와 함께 기계의 결정성을 쓴다. [Concrete Semantics, §8.4](https://concrete-semantics.org/concrete-semantics.pdf#page=112) · [출처와 Lean 이름](machine-card/index.html#machine-sources)

# 출처와 형식화
%%%
tag := "app-a3-notes"
number := false
%%%

컴파일러 $`\mathrm{ccom}`은 스택 기계 카드에 기록한 Leroy 강의의 것이다. 정리 A.3.2는 그 강의에서 컴파일한 명령에 대한 정확성 정리의 종료 경우다. Nipkow와 Klein도 자기 컴파일러에 대해 같은 명제를 증명한다. 그들은 위치 $`0`에서 컴파일한 코드를 단독으로 실행하고 별도의 합성 보조정리를 써서 더 큰 프로그램에 놓는다. [출처와 Lean 이름](machine-card/index.html#machine-sources) · [Concrete Semantics, §8.4, p. 103](https://concrete-semantics.org/concrete-semantics.pdf#page=113)

* *정의 A.3.1.* 이 책에서 정식화했다.
* *정리 A.3.2.* CS 보조정리 8.9에 대응한다. 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`compile_com_correct_terminating`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L475) · [스택 기계 카드의 참고 문헌](machine-card/index.html#machine-sources)).
* *따름정리 A.3.3.* 이 책에서 정식화했다. 종이 증명만 ([§A.3.4](appendix-a3/index.html#app-a3-s4)).
