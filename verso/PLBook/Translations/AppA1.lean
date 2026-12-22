-- English SHA-256: 6f43591a289e9eefffa7e1f8c5febaeace50c90734a2537b575efe5586f94867
-- Terminology SHA-256: bd1d5e9c361784ea077d31fa063ec24dfc5963049445e8c5036c73b560c9ca00

import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "스택 기계로 식 컴파일하기" =>
%%%
tag := "app-a1"
file := "appendix-a1"
number := false
%%%

:::chapterGuide
*이 부록에서.* 부록 A · IMP 스택 기계 컴파일러 보존 트랙(A.1–A.3)이다. [13장 §13.5](chapter-13/index.html#ch13-s5)에 요약되어 있다.

*선수 지식.* [1–5장](chapter-01/index.html), 접기의 유일성 정리([32장 정리 32.4](chapter-32/index.html#ch32-s2)), [스택 기계 카드](machine-card/index.html).

*이어지는 내용.* [부록 A.2](appendix-a2/index.html)에서는 불리언 가드를, [부록 A.3](appendix-a3/index.html)에서는 명령을 컴파일한다. 기계로 검증한 컴파일러 패스와 최적화는 자매 교재 `lean4-compiler-verification`에서 더 깊이 다룬다.
:::

$`x+1`을 기계 명령어 세 개 $`\mathsf{load}(x)`, $`\mathsf{push}(1)`, $`\mathsf{plus}`로 컴파일하자. $`\sigma(x)=8`인 상태와 스택 $`[11]`로 실행을 시작하자. 스택은 차례로 $`[8,11]`, $`[1,8,11]`, $`[9,11]`이 된다. 기계는 스택 맨 위에 값 $`9`를 놓는다. 그 아래 값 $`11`은 그대로 남는다. $`(x+1)+y`의 코드에서 $`y`의 코드는 이렇게 중간 결과가 들어 있는 스택 $`[9,11]`에서 시작한다. 초기 스택이 비어 있을 때만 성립하는 정리로는 이 두 번째 실행을 설명할 수 없다. 완전한 프로그램은 항상 빈 스택에서 시작하지만, 정리의 명제는 모든 초기 스택에서 성립해야 한다.

# A.1.1 스택에 대한 함수로서의 코드
%%%
tag := "app-a1-s1"
number := false
%%%

[스택 기계 카드](machine-card/index.html#machine-b1)에서 사용할 기계를 정한다. 코드는 기계 명령어의 목록이다. 기계 구성 $`\langle\mathit{pc},S,\sigma\rangle`에는 다음 기계 명령어의 위치인 프로그램 카운터, 맨 위가 왼쪽에 오는 임시 값의 스택, 그리고 현재 변수 상태가 들어 있다. 식 컴파일러([B.6](machine-card/index.html#machine-b6))는 다음과 같다.

$$`\begin{aligned}
\mathrm{cexp}(n)&=[\mathsf{push}(n)] \qquad \mathrm{cexp}(x)=[\mathsf{load}(x)]\\
\mathrm{cexp}(e_1+e_2)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]\\
\mathrm{cexp}(e_1-e_2)&=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{opp},\mathsf{plus}].
\end{aligned}`

컴파일러가 내놓는 기계 명령어는 아홉 가지 중 네 가지뿐이다. 넷 모두 상태를 보존하고 프로그램 카운터를 1만큼 전진시킨다. [B.4](machine-card/index.html#machine-b4)의 $`\mathsf{plus}` 규칙은 $`n_2::n_1::S`를 $`(n_1+n_2)::S`로 바꾼다. 먼저 넣은 정수가 왼쪽 피연산자다.

여기서 정수는 세 가지 역할을 한다. 프로그램 카운터는 기계 명령어의 위치를 가리킨다. 스택 위의 정수는 계산 중인 값이다. 상태는 소스 변수의 값을 제공하며 $`\mathsf{load}`는 그 값을 스택에 복사한다. 음의 리터럴을 스택에 넣어도 실행이 뒤로 가지는 않는다. 식 컴파일러의 계약은 이 셋을 모두 다룬다. 코드는 자기 길이만큼 카운터를 전진시키고 스택에 값 하나를 넣으며 상태를 보존한다.

이 네 기계 명령어는 점프하지 않으므로 실행 동작을 설명할 때 프로그램 카운터를 생략할 수 있다. 도입부의 실행이 그 예다. $`\sigma(x)=8`인 상태에서 목록 $`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus}]`는 기계 명령어를 하나씩 실행하여 스택 $`[11]`을 $`[9,11]`로 바꾼다.

*정의 A.1.1 (분기 없는 코드와 목록 실행).* 코드의 모든 기계 명령어가 $`\mathsf{push}(n)`, $`\mathsf{load}(x)`, $`\mathsf{plus}`, $`\mathsf{opp}` 중 하나이면 *분기 없는 코드*라고 한다. 상태 $`\sigma`와 분기 없는 코드 $`K`에 대해 *목록 실행* $`\mathrm{run}_\sigma(K)`는 스택에서 스택으로 가는 부분 함수로, $`K`에 대한 재귀로 다음과 같이 정의한다.

$$`\begin{aligned}
\mathrm{run}_\sigma([\,])(S)&=S\\
\mathrm{run}_\sigma(\mathsf{push}(n)::K)(S)&=\mathrm{run}_\sigma(K)(n::S)\\
\mathrm{run}_\sigma(\mathsf{load}(x)::K)(S)&=\mathrm{run}_\sigma(K)(\sigma(x)::S)\\
\mathrm{run}_\sigma(\mathsf{plus}::K)(n_2::n_1::S)&=\mathrm{run}_\sigma(K)((n_1+n_2)::S)\\
\mathrm{run}_\sigma(\mathsf{opp}::K)(n::S)&=\mathrm{run}_\sigma(K)((-n)::S).
\end{aligned}`

정수가 두 개 미만인 스택에서 $`\mathrm{run}_\sigma(\mathsf{plus}::K)`는 정의되지 않는다. 빈 스택에서 $`\mathrm{run}_\sigma(\mathsf{opp}::K)`도 정의되지 않는다. 등식의 우변이 정의되지 않으면 좌변도 정의되지 않는다.

각 등식은 B.4의 규칙 하나가 스택에 미치는 효과를 옮긴 것이다. 네 경우 모두 $`\mathrm{run}_\sigma(i::K)(S)=\mathrm{run}_\sigma(K)\bigl(\mathrm{run}_\sigma([i])(S)\bigr)`이다. 부분 함수는 [3장 §3.1](chapter-03/index.html#ch03-bridge)의 정의 3.1에서 정의했다. 스택에서 스택으로 가는 부분 함수를 $`f:\mathrm{Stack}\rightharpoonup\mathrm{Stack}`으로 쓴다. 두 부분 함수는 모든 스택에서 둘 다 정의되지 않거나 둘 다 정의되면서 값이 같을 때 서로 같다. 합성 $`f_2\circ f_1`은 $`f_1`을 먼저 적용한 뒤 $`f_2`를 적용한다. $`S`에서 합성이 정의될 필요충분조건은 $`f_1(S)`가 정의되고 $`f_2`가 $`f_1(S)`에서 정의되는 것이다. 합성은 오른쪽에서 왼쪽으로 적용하고, 코드는 왼쪽에서 오른쪽으로 읽는다.

$`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus}]`를 첫 기계 명령어 뒤에서 나누자. $`\sigma(x)=8`이면 첫 부분은 $`[11]`을 $`[8,11]`로 바꾸고 둘째 부분은 $`[8,11]`을 $`[9,11]`로 바꾼다. 전체 목록을 실행해도 같은 결과를 얻는다.

*보조정리 A.1.1 (이어 붙이기).* 모든 상태 $`\sigma`와 분기 없는 모든 $`K_1,K_2`에 대해 $`\mathrm{run}_\sigma(K_1\mathbin{+\!\!+}K_2)=\mathrm{run}_\sigma(K_2)\circ\mathrm{run}_\sigma(K_1)`이다.

*증명.* $`\sigma`와 $`K_2`를 고정한다. 목록 $`K_1`에 대해 다음 성질을 구조적 귀납법으로 증명한다.

$$`Q(K_1)\ \coloneqq\ \forall S,\quad\mathrm{run}_\sigma(K_1\mathbin{+\!\!+}K_2)(S)=\mathrm{run}_\sigma(K_2)\bigl(\mathrm{run}_\sigma(K_1)(S)\bigr),`

양변의 정의 여부는 언제나 같다. $`K_1=[\,]`이면 양변은 모두 $`\mathrm{run}_\sigma(K_2)(S)`이다. $`K_1=i::K'`인 경우 $`Q(K')`을 가정한다. $`S`를 고정하고 $`S_1=\mathrm{run}_\sigma([i])(S)`로 놓는다. $`S_1`이 정의되지 않으면 양변 모두 정의되지 않는다. 정의된다면 $`(i::K')\mathbin{+\!\!+}K_2=i::(K'\mathbin{+\!\!+}K_2)`이므로 좌변은 $`\mathrm{run}_\sigma(i::(K'\mathbin{+\!\!+}K_2))(S)=\mathrm{run}_\sigma(K'\mathbin{+\!\!+}K_2)(S_1)`이다. 스택 $`S_1`에 $`Q(K')`을 적용하면 $`\mathrm{run}_\sigma(K_2)(\mathrm{run}_\sigma(K')(S_1))`이 된다. 마지막으로 $`\mathrm{run}_\sigma(K')(S_1)=\mathrm{run}_\sigma(i::K')(S)`이다. $`\square`

귀납가정을 적용하는 스택은 $`S_1`이다. $`S`에만 적용할 수 있으면 이 증명이 성립하지 않으므로 $`Q`에서 스택을 양화한다. Nipkow와 Klein도 자기 실행 함수에 같은 보조정리를 쓴다(CS §3.3). 분기 없는 목록들을 이어 붙여도 분기 없는 목록이며, B.6의 각 등식은 위의 네 기계 명령어만 생성한다. $`e`에 대한 구조적 귀납법으로 모든 $`\mathrm{cexp}(e)`가 분기 없는 코드임을 알 수 있다.

# A.1.2 같은 등식을 만족하는 두 함수
%%%
tag := "app-a1-s2"
number := false
%%%

$`\sigma(x)=8`인 상태를 고정하고 $`e=x+1`로 놓자. 도입부에서처럼 컴파일한 코드를 실행하면 $`[11]`이 $`[9,11]`로 바뀐다. 값 $`\mathrm{eval}(x+1,\sigma)=9`를 스택에 넣어도 $`[11]`이 $`[9,11]`로 바뀐다. 모든 식과 모든 스택에서 두 결과가 일치함을 보이려 한다.

상태 $`\sigma`를 고정한다. $`A`를 부분 함수 $`\mathrm{Stack}\rightharpoonup\mathrm{Stack}`의 집합이라 하자. 컴파일러에서 다음 네 연산을 얻는다.

$$`\begin{aligned}
L(n)&=(S\mapsto n::S) & V_A(x)&=(S\mapsto\sigma(x)::S)\\
P(f_1,f_2)&=\mathrm{run}_\sigma([\mathsf{plus}])\circ f_2\circ f_1 & M(f_1,f_2)&=\mathrm{run}_\sigma([\mathsf{opp},\mathsf{plus}])\circ f_2\circ f_1.
\end{aligned}`

[32장 §32.2](chapter-32/index.html#ch32-s1)에서처럼 $`L:\mathbb Z\to A`, $`V_A:V\to A`, $`P,M:A\times A\to A`는 연산이며, $`V`는 변수 이름의 집합이고 $`E`는 식의 집합이다. $`P(f_1,f_2)`에서는 왼쪽 피연산자의 함수 $`f_1`을 먼저 적용하고, 이어서 $`f_2`와 기계 명령어 $`\mathsf{plus}`를 적용한다. 식에서 $`A`로 가는 두 함수를 정의한다.

$$`g(e)=\mathrm{run}_\sigma(\mathrm{cexp}(e)),\qquad h(e)=\bigl(S\mapsto\mathrm{eval}(e,\sigma)::S\bigr).`

함수 $`g`는 컴파일한 코드를 실행한다. 함수 $`h`는 값을 스택에 넣는다.

[§32.3 정리 32.4](chapter-32/index.html#ch32-s2)를 식 트리에서 스택 함수로 가는 두 변환을 비교하는 데 써 보자. 하나는 트리를 컴파일한 뒤 코드를 실행한다. 다른 하나는 원시 언어에서 식을 평가하고 답을 스택에 넣는다. 두 변환이 각 생성자에서 같은 연산을 쓰는지 확인한다. 그러면 초기 대수에서 나오는 준동형의 유일성에 따라 두 변환은 모든 식 트리에서 일치한다.

*정리 A.1.2 (컴파일한 코드는 값을 스택에 넣는다).* 모든 식 $`e`, 상태 $`\sigma`, 스택 $`S`에 대해 $`\mathrm{run}_\sigma(\mathrm{cexp}(e))(S)`가 정의되며 다음 등식이 성립한다.

$$`\mathrm{run}_\sigma(\mathrm{cexp}(e))(S)=\mathrm{eval}(e,\sigma)::S.`

*증명.* $`\sigma`를 고정한다. 정리 32.4에 따르면 다음 네 생성자 등식을 만족하는 함수 $`k:E\to A`가 정확히 하나 있다.

$$`k(n)=L(n),\quad k(x)=V_A(x),\quad k(e_1+e_2)=P(k(e_1),k(e_2)),\quad k(e_1-e_2)=M(k(e_1),k(e_2)).`

$`g`와 $`h`가 모두 이 등식을 만족함을 보인다. 유일성에 의해 $`g=h`이다.

*리터럴과 변수.* B.6과 정의 A.1.1에 의해 $`g(n)(S)=\mathrm{run}_\sigma([\mathsf{push}(n)])(S)=n::S=L(n)(S)`이다. A.3에 의해 $`h(n)(S)=\mathrm{eval}(n,\sigma)::S=n::S`이다. 같은 방법으로 $`g(x)(S)=\sigma(x)::S=h(x)(S)=V_A(x)(S)`이다.

*합.* 모든 식 $`e_1,e_2`에 대해 다음 두 등식을 보인다.

$$`g(e_1+e_2)=P\bigl(g(e_1),g(e_2)\bigr)\qquad\text{and}\qquad h(e_1+e_2)=P\bigl(h(e_1),h(e_2)\bigr).`

각 등식의 양변은 스택에 대한 부분 함수다. $`e_1`과 $`e_2`를 고정한다.

1. B.6에 의해 $`\mathrm{cexp}(e_1+e_2)=\mathrm{cexp}(e_1)\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]`이다.
2. $`K_1=\mathrm{cexp}(e_1)`, $`K_2=\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]`로 보조정리 A.1.1을 적용한다. $`K_1=\mathrm{cexp}(e_2)`, $`K_2=[\mathsf{plus}]`로 다시 적용하면 $`\mathrm{run}_\sigma(\mathrm{cexp}(e_1+e_2))=\mathrm{run}_\sigma([\mathsf{plus}])\circ\mathrm{run}_\sigma(\mathrm{cexp}(e_2))\circ\mathrm{run}_\sigma(\mathrm{cexp}(e_1))`을 얻는다.
3. 좌변은 $`g(e_1+e_2)`이고 우변은 $`\mathrm{run}_\sigma([\mathsf{plus}])\circ g(e_2)\circ g(e_1)`이다. $`P`의 정의에 따라 우변은 $`P(g(e_1),g(e_2))`이다. 이로써 $`g`의 등식이 성립한다.
4. $`h`의 경우 스택 $`S`를 고정하고 $`n_1=\mathrm{eval}(e_1,\sigma)`, $`n_2=\mathrm{eval}(e_2,\sigma)`로 놓는다. $`h`의 정의에 따라 $`h(e_1)(S)=n_1::S`이다.
5. 그 스택에 $`h(e_2)`를 적용하면 $`h(e_2)(n_1::S)=n_2::n_1::S`를 얻는다.
6. 정의 A.1.1에 의해 $`\mathrm{run}_\sigma([\mathsf{plus}])(n_2::n_1::S)=(n_1+n_2)::S`이다. 4–6단계를 거쳐 $`P(h(e_1),h(e_2))(S)=(n_1+n_2)::S`를 얻는다.
7. A.3에 의해 $`n_1+n_2=\mathrm{eval}(e_1+e_2,\sigma)`이다. 따라서 6단계의 스택은 $`h(e_1+e_2)(S)`다. $`S`는 임의였으므로 $`h(e_1+e_2)=P(h(e_1),h(e_2))`다.

이 단계들에서는 귀납가정을 쓰지 않는다. 귀납법은 정리 32.4의 증명에서 한 번 썼다. 5단계에서 $`h(e_2)`를 적용하는 스택 $`n_1::S`는 결코 비어 있지 않다. 여기서 임의의 스택에 대해 성립하는 성질이 필요하다. $`e_2`의 코드가 빈 스택에서 어떻게 동작하는지만 알아서는 $`n_1::S`에서 어떻게 동작하는지 결정할 수 없다.

*차.* 1–3단계에서 $`[\mathsf{plus}]` 대신 $`[\mathsf{opp},\mathsf{plus}]`를 쓰면 $`g(e_1-e_2)=M(g(e_1),g(e_2))`를 얻는다. $`h`의 경우 4단계와 5단계에서 $`n_2::n_1::S`를 얻는다. 이어서 $`\mathrm{run}_\sigma([\mathsf{opp},\mathsf{plus}])`가 이 스택을 $`(-n_2)::n_1::S`로, 다시 $`(n_1+(-n_2))::S=(n_1-n_2)::S`로 바꾼다. A.3에 의해 이는 $`h(e_1-e_2)(S)`다.

$`g`와 $`h`가 모두 네 등식을 만족하므로 $`g=h`이다. 양변을 $`S`에 적용한다. $`h(e)(S)`가 정의되므로 $`g(e)(S)`도 정의되며 두 스택은 같다. $`\square`

이 정리는 어느 스택에서 시작하든 컴파일한 코드에 필요한 피연산자가 부족해지지 않음도 보인다. 최종 스택의 맨 위 값뿐 아니라 그 아래도 제약한다. 빈 스택에서 실행하고 맨 위 값만 읽어 코드를 검사한다고 하자. 합을 계산하기 전에 스택 전체를 버리고 올바른 답을 넣는 잘못된 컴파일러도 그런 검사는 모두 통과할 것이다. 그러면 ‘현재 결과와 앞서 구한 결과의 합’을 계산하는 호출자는 다음 $`\mathsf{plus}`에서 실패한다. 정리 A.1.2에 따라 모든 스택에서 $`g(e)`와 $`h(e)`가 같아야 하므로 값 아래에 원래 스택 $`S`가 남는다. 또 정수 덧셈은 교환법칙을 만족하므로 두 피연산자 코드 블록의 순서를 바꿔도 덧셈만 쓰는 검사 중 상당수를 통과한다. 뺄셈과 피연산자 아래의 비어 있지 않은 스택으로 이 두 오류를 드러낼 수 있다.

# A.1.3 목록 실행에서 위치를 다루는 실행으로
%%%
tag := "app-a1-s3"
number := false
%%%

부록 A.2와 A.3에서는 분기가 있는 더 큰 프로그램에 식 코드를 넣는다. B.4의 기계는 프로그램 카운터를 두고 실행하며, 코드는 더 큰 목록의 한 위치에 놓인다([B.2](machine-card/index.html#machine-b2)). 보조정리 A.1.3은 이 두 실행 방식을 연결한다.

$`C`의 위치 $`4`에 $`\mathrm{cexp}(x-(2+1))=[\mathsf{load}(x),\mathsf{push}(2),\mathsf{push}(1),\mathsf{plus},\mathsf{opp},\mathsf{plus}]`가 있고 $`\sigma(x)=8`이라 하자. $`\langle4,[11],\sigma\rangle`에서 기계의 카운터는 $`5`부터 $`10`까지 전진하고, 스택은 차례로 $`[8,11]`, $`[2,8,11]`, $`[1,2,8,11]`, $`[3,8,11]`, $`[-3,8,11]`, $`[5,11]`이 된다. 목록 실행에서와 같은 스택이며, 최종 카운터는 $`4`에 코드 길이 6을 더한 값이다. 호출자가 남긴 $`11`은 피연산자로 쓰이지 않는다. 안쪽 $`\mathsf{plus}` 직전 스택에는 $`11` 위에 값이 세 개 있다. 맨 위 두 값은 안쪽 합의 피연산자이고, $`8`은 바깥쪽 뺄셈에 쓰일 때까지 남는다.

블록이 어떤 위치에 놓였다는 사실은 그 첫 기계 명령어보다 더 많은 정보를 준다. 같은 푸시 명령어가 $`C`의 여러 위치에 나타날 수 있다. ‘$`\mathit{pc}`의 기계 명령어가 첫 푸시 명령어다’라는 전제만으로는 두 번째 푸시 명령어나 마지막 $`\mathsf{plus}`의 실행을 정당화할 수 없다. 관계 $`\mathrm{at}(C,\mathit{pc},K)`는 $`C`를 길이 $`\mathit{pc}`인 접두부, 블록 $`K`, 접미부로 나눈다. 기계 명령어 하나를 실행하면 접두부 길이가 1 늘고 블록의 나머지는 그대로다(B.2의 사실 1). 블록 뒤의 코드에 관한 가정은 필요 없다.

*보조정리 A.1.3 (다리 보조정리).* $`K`를 분기 없는 코드라 하자. 모든 코드 $`C`, 상태 $`\sigma`, 위치 $`\mathit{pc}`, 스택 $`S,S'`에 대해 $`\mathrm{at}(C,\mathit{pc},K)`이고 $`\mathrm{run}_\sigma(K)(S)=S'`이면 다음이 성립한다.

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|,S',\sigma\rangle.`

*증명.* $`C`와 $`\sigma`를 고정한다. 목록 $`K`에 대해 다음 성질을 구조적 귀납법으로 증명한다.

$$`R(K)\ \coloneqq\ \forall\mathit{pc},S,S',\quad\mathrm{at}(C,\mathit{pc},K)\land\mathrm{run}_\sigma(K)(S)=S'\ \Longrightarrow\ C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|,S',\sigma\rangle.`

$`K=[\,]`이면 $`S'=S`이고, 전이가 0번인 경로는 $`\mathit{pc}+0`에서 끝난다. $`K=i::K'`이면 $`R(K')`을 가정한다. $`S_1=\mathrm{run}_\sigma([i])(S)`로 놓는다. 이 값은 정의되며 $`\mathrm{run}_\sigma(K')(S_1)=S'`이다. B.2의 사실 1에 의해 $`C(\mathit{pc})=i`이고 $`\mathrm{at}(C,\mathit{pc}+1,K')`이다. 네 기계 명령어에는 각각 스택에 같은 효과를 주는 B.4의 규칙이 있으므로 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to\langle\mathit{pc}+1,S_1,\sigma\rangle`이다. 예를 들어 $`i=\mathsf{plus}`이면 어떤 $`n_1,n_2,S_0`에 대해 $`S=n_2::n_1::S_0`이고 $`S_1=(n_1+n_2)::S_0`이다. 카운터 $`\mathit{pc}+1`과 스택 $`S_1`에 $`R(K')`을 적용하면 $`C\vdash\langle\mathit{pc}+1,S_1,\sigma\rangle\to^*\langle\mathit{pc}+1+|K'|,S',\sigma\rangle`를 얻는다. 이 경로 앞에 전이 하나를 붙이고(B.5) $`|K|=1+|K'|`임을 이용한다. $`\square`

귀납가정은 카운터 $`\mathit{pc}+1`과 스택 $`S_1`에서 적용한다. $`R`에서 카운터와 스택을 양화사 밖에서 고정하면 가정은 필요한 위치와 스택에 적용할 수 없다. 보조정리 A.1.3에는 분기 없는 코드가 필요하다. 분기는 목록 실행이 기록하지 않는 위치로 카운터를 옮긴다. 기계 명령어 $`\mathsf{setvar}`는 상태를 바꾸므로 상태 하나를 고정한 스택 함수로 표현할 수 없다. 부록 A.3에서는 식 코드 뒤의 전이 하나로 이를 처리한다.

이제 $`(1+2)+(4-3)`을 컴파일하고 그 코드를 위치 $`10`에 놓아 스택 $`[99]`에서 시작하자. 왼쪽 피연산자의 코드는 기계 명령어 세 개로 이루어진다. 카운터 $`10`에서 시작하여 $`13`에서 $`[3,99]`로 끝난다. 오른쪽 피연산자의 코드는 푸시 명령어 두 개, $`\mathsf{opp}`, $`\mathsf{plus}`까지 기계 명령어 네 개로 이루어진다. 새 스택으로 $`13`에서 시작하여 $`17`에서 $`[1,3,99]`로 끝난다. 마지막으로 $`17`의 $`\mathsf{plus}`는 $`18`에서 $`[4,99]`를 남긴다. 카운터는 코드 길이인 8만큼 전진했고 $`4=\mathrm{eval}((1+2)+(4-3),\sigma)`이다.

*따름정리 A.1.4 (기계에서 실행하는 컴파일된 식).* 모든 코드 $`C`, 상태 $`\sigma`, 식 $`e`, 위치 $`\mathit{pc}`, 스택 $`S`에 대해 $`\mathrm{at}(C,\mathit{pc},\mathrm{cexp}(e))`이면 다음이 성립한다.

$$`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{cexp}(e)|,\ \mathrm{eval}(e,\sigma)::S,\ \sigma\rangle.`

*증명.* $`\mathrm{cexp}(e)`는 분기 없는 코드다(§A.1.1). 정리 A.1.2에 의해 $`\mathrm{run}_\sigma(\mathrm{cexp}(e))(S)=\mathrm{eval}(e,\sigma)::S`이다. $`K=\mathrm{cexp}(e)`, $`S'=\mathrm{eval}(e,\sigma)::S`로 보조정리 A.1.3을 적용한다. $`\square`

이는 Leroy 강의의 식 컴파일 정확성 정리이며, 부록 A.2와 A.3에서는 이 형태를 사용한다. 뒤에 다른 기계 명령어가 이어져도 정리의 경로는 블록 끝까지다.

# 연습문제
%%%
tag := "app-a1-s4"
number := false
%%%

*A.1.1.* $`(x-2)+1`을 컴파일하고 $`\sigma(x)=8`인 상태에서 스택 $`[11]`로 코드를 실행하라. §A.1.3의 $`x-(2+1)` 실행과 비교하여 어떤 중간 스택에서 차이가 나는가?

*A.1.2.* 모든 $`e`에 대해 $`\mathrm{run}_\sigma(\mathrm{cexp}(e))([\,])=[\mathrm{eval}(e,\sigma)]`임만 안다고 하자. $`\mathrm{cexp}(e_1+e_2)`를 $`[\,]`에서 실행할 때 $`e_2`의 코드는 어느 스택에서 시작하는가? 주어진 사실만으로 $`e_1+e_2`의 결과를 결정할 수 없는 이유를 설명하라. 보조정리 A.1.3의 증명에서는 어느 카운터와 스택에 귀납가정을 적용하는가?

*A.1.3.* 컴파일러가 차에 대해 $`\mathrm{cexp}(e_1)\mathbin{+\!\!+}[\mathsf{opp}]\mathbin{+\!\!+}\mathrm{cexp}(e_2)\mathbin{+\!\!+}[\mathsf{plus}]`를 생성한다고 하자. 이 코드가 틀린 결과를 내는 값을 찾아라. 정리 A.1.2의 증명에서 어느 단계가 성립하지 않는가?

*심화 문제.* 완전한 타깃 프로그램이 $`e`의 컴파일된 블록을 실행하고 고정된 기계 명령어열 $`J`를 실행한다고 하자. 스택 $`S`의 맨 위에 $`e`의 값을 올리고 상태 $`\sigma`에서 $`J`를 실행하면 기계 구성 $`q`에 도달한다고 하자. 결합한 프로그램이 $`q`에 도달함을 증명하라. 코드와 카운터에 필요한 가정을 정확히 밝혀라.

::::proofExercise
정리 A.1.2의 덧셈 경우를 증명하라. $`e_1+e_2`에 대해 컴파일한 코드를 실행하는 함수와 값을 스택에 넣는 함수가 같은 등식을 만족함을 보여라.

:::disclosure
증명 개요

상태를 고정한다. $`A`는 스택에서 스택으로 가는 부분 함수의 집합이며, 컴파일러에서 얻은 네 연산을 갖는다. 컴파일한 코드에는 보조정리 A.1.1을 써서 두 함수가 각각 네 생성자 등식을 만족함을 확인한다. 정리 32.4로 두 함수가 같음을 얻는다. 보조정리 A.1.3은 프로그램 카운터와 스택을 양화한 뒤 기계 명령어 목록에 대해 귀납하여 이 결과를 위치를 다루는 기계 실행으로 옮긴다.
:::
::::

# 세미나 읽기
%%%
tag := "app-a1-s5"
number := false
%%%

*정의 · 10분.* 피연산자 아래에 비어 있지 않은 스택을 두고 $`\mathsf{push}`, $`\mathsf{load}`, $`\mathsf{plus}`, $`\mathsf{opp}`의 규칙을 각각 써 보라. $`[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus}]`를 $`[11]`에서 실행하라.

*함께 증명 · 30분.* $`A`의 네 연산을 써 보라. $`g`의 합 등식은 보조정리 A.1.1로, $`h`의 합 등식은 스택을 세 번 갱신하여 확인하라. 정리 32.4로 결론을 내려라.

*증명 검토 · 20분.* 위치 $`4`에 놓인 뺄셈 예로 보조정리 A.1.3과 따름정리 A.1.4를 확인하라. 연습문제 A.1.3에서 성립하지 않는 등식을 찾아라.

*진행자 힌트.* 합성은 오른쪽에서 왼쪽으로, 코드는 왼쪽에서 오른쪽으로 쓴다. 덧셈 경우의 5단계에서 $`h(e_2)`가 어떤 스택을 받는지 물어라.

# 해답과 더 읽을거리
%%%
tag := "app-a1-s6"
number := false
%%%

*A.1.1.* 코드는 $`[\mathsf{load}(x),\mathsf{push}(2),\mathsf{opp},\mathsf{plus},\mathsf{push}(1),\mathsf{plus}]`이다. 스택은 차례로 $`[8,11]`, $`[2,8,11]`, $`[-2,8,11]`, $`[6,11]`, $`[1,6,11]`, $`[7,11]`이 된다. 세 번째 기계 명령어 뒤의 스택은 $`[-2,8,11]`이고, $`x-(2+1)`의 실행에서는 같은 단계에서 $`[1,2,8,11]`이다. $`11` 위에 남는 최종 값은 각각 $`7`과 $`5`이다.

*A.1.2.* $`e_2`의 코드는 $`[\mathrm{eval}(e_1,\sigma)]`에서 시작한다. 주어진 사실이 다루는 스택은 $`[\,]`뿐이므로 이 실행에 대해서는 알 수 없다. 연산 $`P`는 $`e_1`의 함수가 만들어 낸 스택에 $`e_2`의 함수를 적용하므로 $`A`의 원소는 모든 스택에서 정의되어야 한다. 보조정리 A.1.3에서 귀납가정을 적용하는 곳은 카운터 $`\mathit{pc}+1`과 첫 기계 명령어를 실행한 뒤의 스택이다. 귀납 성질에서 카운터를 $`0`으로, 스택을 $`[\,]`으로 고정하면 필요한 위치와 스택에 가정을 적용할 수 없다.

*A.1.3.* 리터럴 $`8`과 $`3`을 택하자. 잘못된 코드는 $`8`의 부호를 바꾸고 $`3`을 넣어 더하므로 $`[5]` 대신 $`[-5]`를 얻는다. 이 코드는 연산 $`M'(f_1,f_2)=\mathrm{run}_\sigma([\mathsf{plus}])\circ f_2\circ\mathrm{run}_\sigma([\mathsf{opp}])\circ f_1`에 대한 차 등식을 만족한다. 그러나 $`M'(h(e_1),h(e_2))(S)=(n_2-n_1)::S`이므로 $`h`는 그 등식을 만족하지 않는다. $`h`의 차 경우가 성립하지 않아 정리 32.4로 두 함수가 같음을 얻을 수 없다.

*심화 문제.* 두 경로에 같은 코드 $`C`를 고정한다. $`K=\mathrm{cexp}(e)`로 놓고 $`\mathrm{at}(C,\mathit{pc},K)`를 가정한다. $`J`가 $`C`의 위치 $`\mathit{pc}+|K|`에 놓였다고 가정하고, $`J`에 대한 가정을 $`C` 자체의 유한 경로로 써야 한다. 즉 $`C\vdash\langle\mathit{pc}+|K|,\mathrm{eval}(e,\sigma)::S,\sigma\rangle\to^*q`이다. 따름정리 A.1.4의 첫 경로는 바로 이 구성에서 끝난다. 두 경로를 이으면(B.5) $`q`에 도달한다. $`J`를 별도의 목록으로 카운터 $`0`에서 시작한 경로는 여기에 이어 붙일 수 없다. 그 기계 명령어와 분기 목적지는 공통 코드 $`C`의 위치를 참조해야 한다. 이 간단한 적용 예에서 컴파일러 정리의 양화된 매개변수가 각각 왜 필요한지 알 수 있다.

*더 읽을거리 · 직접 증명.* Leroy 강의에서는 귀납 성질 안에서 카운터와 스택을 양화하고 $`e`에 대한 구조적 귀납법으로 따름정리 A.1.4를 직접 증명한다. 합의 경우 $`\ell_1=|\mathrm{cexp}(e_1)|`, $`\ell_2=|\mathrm{cexp}(e_2)|`로 놓는다. B.2에 의해 $`e_1`의 코드는 $`\mathit{pc}`에, $`e_2`의 코드는 $`\mathit{pc}+\ell_1`에, $`\mathsf{plus}`는 $`\mathit{pc}+\ell_1+\ell_2`에 놓인다. 첫 번째 귀납가정은 카운터 $`\mathit{pc}+\ell_1`과 스택 $`n_1::S`에 도달한다. 두 번째 귀납가정을 이 새 카운터와 스택에 적용하면 $`\mathit{pc}+\ell_1+\ell_2`와 $`n_2::n_1::S`에 도달한다. 전이 한 번으로 $`\mathit{pc}+\ell_1+\ell_2+1`과 $`(n_1+n_2)::S`에 도달한다. 세 경로를 이으면 합의 경우가 증명된다. 이 부록에서는 두 문제를 나누었다. 정리 32.4가 스택을 다루고, 보조정리 A.1.3이 모든 분기 없는 코드의 위치를 한 번에 다룬다.

*더 읽을거리 · 출처.* Nipkow와 Klein의 _Concrete Semantics_ §3.3은 목록 실행을 전체 함수로 정의하고 정수가 부족한 스택에서 덧셈한 결과는 명시하지 않는다. 그 책의 연습문제 3.10에서는 여기서 쓴 부분 함수 버전을 만들도록 한다. §8.3의 보조정리 8.6은 확장된 기계에 대해 프로그램 카운터를 사용하는 형태를 제시한다. Leroy의 _Compiler Verification_ 강의는 같은 식을 스택 기계 카드의 기계로 컴파일한다. [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf) · [출처와 Lean 이름](machine-card/index.html#machine-sources)

# 출처와 형식화
%%%
tag := "app-a1-notes"
number := false
%%%

기계 명령어, 전이, 컴파일러는 스택 기계 카드에 기록한 Leroy 강의의 것이다. 목록 실행, 정리 A.1.2, 보조정리 A.1.3은 이 책에서 정식화했다. Nipkow와 Klein은 뺄셈이 없는 식을 컴파일하는 자기 컴파일러에 대해 목록 실행의 같은 등식을 증명한다. 따름정리 A.1.4는 Leroy 강의에서 컴파일한 식에 대한 정확성 정리다. [출처와 Lean 이름](machine-card/index.html#machine-sources) · [Concrete Semantics, §3.3, p. 35](https://concrete-semantics.org/concrete-semantics.pdf)

* *정의 A.1.1.* 이 책에서 정식화했다.
* *보조정리 A.1.1.* 이 책에서 정식화했다. 종이 증명만 ([§A.1.1](appendix-a1/index.html#app-a1-s1)).
* *정리 A.1.2.* 이 책에서 정식화했다. CS §3.3에 대응한다. 종이 증명만 ([§A.1.2](appendix-a1/index.html#app-a1-s2)).
* *보조정리 A.1.3.* 이 책에서 정식화했다. 종이 증명만 ([§A.1.3](appendix-a1/index.html#app-a1-s3)).
* *따름정리 A.1.4.* 외부에서 검사됨. 명제가 Leroy 강의의 선언과 일치한다 ([`compile_aexp_correct`](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean#L351) · [스택 기계 카드의 참고 문헌](machine-card/index.html#machine-sources)).
