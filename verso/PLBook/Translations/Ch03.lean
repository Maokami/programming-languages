-- English SHA-256: 2278a25753fc6a1eadae670fef47217e592590c5661a90f412af3d948d2455c0
-- Terminology SHA-256: 580e4e50a57b4eb2178b5e87f3a10d11605a7876ca1e99c13206ffb472ebbec2
import PLBook.Disclosure
import PLBook.IMP.Determinacy

open Verso.Genre Manual

#doc (Manual) "역전과 결정성" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

같은 명령과 같은 입력에 대한 두 트리가 서로 다른 최종 상태를 줄 수 있을까? 식에 대해서는 [1장 정리 1.1](chapter-01/index.html#ch01-s5)이 모든 유도를 함수 $`\mathrm{eval}`의 값과 연결했다. 이어서 따름정리 1.2는 각 식과 상태에 대해 결과가 정확히 하나임을 주었다. 명령에 대해서는 실행 트리를 만드는 규칙이 있을 뿐이고, 어떤 입력에는 최종 상태가 아예 없다. 규칙 자체가 두 트리의 일치를 강제하는지는 규칙을 직접 살펴보아야 알 수 있다.

`x := 1; x := 2`를 두 번 실행하되, 실행 사이마다 모든 변수를 처음 값으로 되돌린다고 하자. 한 번은 `x`가 2로 끝나고 다른 한 번은 1로 끝날 수 있을까? 대입문들을 보면 답은 하나일 듯하다. 그렇다면 IMP에 더할 수 있는 모든 명령에 대해서도 그렇게 기대해야 할까?

IMP를 `choose c or d`로 확장한다고 상상하자. 한 규칙은 `c`의 트리가 결과를 제공하게 하고, 다른 규칙은 `d`의 트리가 결과를 제공하게 한다. 두 가지는 같은 상태에서 시작한다. 서로 다른 상태로 끝나면, 그 상태 각각은 바로 그 명령에 대해 규칙이 허용하는 답이다. 연습문제 3.2는 이런 일이 일어나는 가지를 찾아 보라고 한다.

IMP 자체에 대해서는 *결정성*을 확립하고 싶다. 같은 명령의 두 실행이 같은 상태에서 시작해 둘 다 끝나면 모든 최종 값에서 일치한다. 이 주장은 순차 합성의 두 트리를 나란히 놓고 시험해 볼 수 있다. 각 트리에는 첫 번째 명령이 두 번째 명령에 상태를 넘겨주는 중간 지점이 있다. 두 넘겨줌이 일치함을 어떻게 알까?

이번 세션은 두 트리를 비교하여 결정성을 증명한다. 둘째 트리는 거꾸로 읽어 그 전제를 복원하고, 첫째 트리의 높이를 이용해 명령이 반복문일 때에도 귀납을 정당화한다. 둘째 트리의 최종 상태를 고정하지 않고 변할 수 있게 두면, 중간 상태를 먼저 비교하고 이어서 최종 상태를 비교할 수 있다. 끝으로, 끝없이 실행될 수도 있는 명령에 대해 유일성이 말해 주는 바를 묻는다.

# 역전과 유도에 대한 귀납법
%%%
tag := "ch03-s1"
%%%

같은 상태 $`\sigma`에서 시작하는 `x := 1; x := 2`의 두 유도를 생각하자. $`D`에서는 중간 상태를 $`\sigma_1`, 최종 상태를 $`\sigma'`이라 부른다. 두 번째 유도 $`E`에서는 $`\sigma_2`와 $`\sigma''`을 쓴다. 아래의 각 잎은 대입 규칙의 인스턴스다.

$$`D:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_1}\qquad\dfrac{}{\sigma_1\vdash x:=2\Downarrow\sigma'}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma'}`

$$`E:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_2}\qquad\dfrac{}{\sigma_2\vdash x:=2\Downarrow\sigma''}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma''}`

`x := 1; x := 2`의 두 번째 트리의 윗부분을 가리고 결론만 보자. 세미콜론을 가장 바깥 연산으로 놓을 수 있는 규칙은 무엇일까? skip, 대입, 조건 규칙은 각각 자기 꼴의 명령을 결론으로 삼는다. 두 반복 규칙은 모두 while 명령을 결론으로 삼는다. 세미콜론에 맞는 것은 순차 규칙뿐이다. 윗부분을 가려도, 그 안에 어떤 상태에서 이어 붙은 `x := 1`의 트리와 `x := 2`의 트리가 있다는 것은 말할 수 있다. 이제 그 왼쪽 부분 트리의 결론만 드러내자. 그 모양에 맞는 것은 대입뿐이므로 그 출력은 $`\sigma[x\mapsto1]`이어야 한다. 1장에서 우리는 역전으로 식의 각 부분이 어떻게 평가되었는지 복원했다. 여기서는 역전이 한 명령에서 다음 명령으로 넘어가는 상태를 복원한다.

역전([1장 §1.3](chapter-01/index.html#ch01-s4))은 규칙을 적용하는 것과 반대 방향으로 작동한다. $`\sigma\vdash c_1;c_2\Downarrow\sigma'`이 유도 가능하면 그 마지막 규칙은 순차 규칙이어야 하므로, $`\sigma\vdash c_1\Downarrow\sigma_1`과 $`\sigma_1\vdash c_2\Downarrow\sigma'`의 유도를 갖는 상태 $`\sigma_1`이 존재한다. [2장 명제 2.2](chapter-02/index.html#ch02-s3)가 보이듯, 각 역전은 하나의 특정한 유도에서 중간 상태를 복원한다. 조건문에서는 [가드가 선택한 가지의 실행을 역전이 복원한다](chapter-02/index.html#ch02-s2).

두 왼쪽 잎은 모두 $`\sigma_1=\sigma_2=\sigma[x\mapsto1]`을 준다. 오른쪽 잎들은 그 같은 상태를 $`x`에서 갱신하므로 $`\sigma'=\sigma_1[x\mapsto2]=\sigma_2[x\mapsto2]=\sigma''`이다.

첫 번째 명령이 본문을 실행하는 반복문이라면, 그 유도에는 자체의 전제들이 있을 것이다. 무엇이 그 두 실행을 비교하게 해 줄까? [2장 §2.4](chapter-02/index.html#ch02-s4)에서 정의한 트리의 높이를 보자. 위의 각 대입 잎은 높이가 0이고, 각 순차 뿌리는 높이가 1이다. 모든 순차 유도에서 두 전제 트리는 전체 트리보다 낮다.

[1장 §1.4](chapter-01/index.html#ch01-s5)의 유도에 대한 귀납법은 실행 트리에 적용된다. $`\forall D,\ P(D)`를 증명하려면, $`D`의 직접 실행 하위 유도에 대해 $`P`를 가정한다. 아래의 반복 진행의 경우에는 한 전제가 결론과 같은 반복문을 실행하지만, 그 트리의 높이는 더 작다. 구문만으로 귀납하면 본문에 대한 가정은 얻지만 반복문의 그 실행에 대한 가정은 얻지 못한다.

여섯 규칙마다 귀납의 경우가 하나씩 있다. skip, 대입, 반복 종료는 실행 전제가 없으므로 귀납가정을 주지 않는다. 조건 규칙은 선택된 가지에 대해 가정을 하나 준다. 순차 규칙과 반복 진행 규칙은 각각 둘을 준다.

순차 규칙에서, $`D`를 아래에 보인 두 전제로 만들어진 유도라 하자. 막대 위의 첫째 줄은 전제 트리를 나타낸다. 둘째 줄은 귀납가정 $`P(D_1)`과 $`P(D_2)`다. 이들을 써서 막대 아래의 목표 $`P(D)`를 증명한다.

$$`\frac{\begin{gathered}D_1:\sigma\vdash c_1\Downarrow\sigma_1\qquad D_2:\sigma_1\vdash c_2\Downarrow\sigma'\\P(D_1)\qquad P(D_2)\end{gathered}}{P(D)}\qquad(D:\sigma\vdash(c_1;c_2)\Downarrow\sigma')`

$`B(b,\sigma)=\mathsf{true}`인 $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`에 대해, $`D`가 반복 진행 규칙으로 끝난다고 하자. 막대는 순차의 경우와 같이 읽는다. 여기서 $`P(D_2)`는 $`\sigma_1`에서 시작하는 $`W`의 다음 실행에 대해 쓸 수 있다.

$$`\frac{\begin{gathered}D_1:\sigma\vdash c_1\Downarrow\sigma_1\qquad D_2:\sigma_1\vdash W\Downarrow\sigma'\\P(D_1)\qquad P(D_2)\end{gathered}}{P(D)}\qquad(D:\sigma\vdash W\Downarrow\sigma')`

1장 §1.4의 구조적 귀납법 원리는 높이에 대한 귀납으로 정당화할 수 있다. 각 자연수 $`h`에 대해, 높이가 $`h`인 모든 유도 $`D`에 대해 $`P(D)`를 증명한다. 이때 높이가 더 작은 모든 유도에 대해서는 $`P`가 이미 성립한다고 가정한다. 높이의 정의에 따라 $`D`의 각 직접 실행 하위 유도는 높이가 $`h-1` 이하이므로, 이 가정은 마지막 규칙이 요구하는 귀납가정을 정확히 제공한다.

# 두 유도의 비교
%%%
tag := "ch03-s2"
%%%

*보조정리 3.1 (대입의 결과).* 모든 $`\sigma,x,e,\sigma'`에 대해, $`\sigma\vdash x:=e\Downarrow\sigma'`이면 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다.

*증명.* A.5의 규칙 가운데 결론이 대입인 것은 대입 규칙뿐이다. 따라서 $`\sigma\vdash x:=e\Downarrow\sigma'`의 유도는 그 규칙 하나로 이루어지며, 그 결론이 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`을 강제한다. $`\square`

*정리 3.2 (결정성).* 모든 $`c,\sigma,\sigma',\sigma''`에 대해, $`\sigma \vdash c \Downarrow \sigma'`이고 $`\sigma \vdash c \Downarrow \sigma''`이면 $`\sigma' = \sigma''`이다.

§3.1의 두 순차 트리로 돌아가자. $`D_1`과 $`E_1`을 두 트리의 왼쪽 잎이라 하자. 둘 다 첫 번째 명령 $`c_1`에 대한 것이다. $`E`의 오른쪽 부분 트리는 최종 상태 $`\sigma''`에서 끝난다. 왼쪽 잎들을 먼저 비교하려면, 중간 상태 $`\sigma_2`에서 끝나는 $`E_1`을 받아들이는 $`D_1`에 관한 가정이 필요하다.

귀납 전에 $`\sigma''`을 고정하면 어떻게 될까? $`D:\sigma\vdash c\Downarrow\sigma'`에 대해 그 상태를 고정하면 더 약한 귀납 성질

$$`P_{\sigma''}(D)\coloneqq (\sigma\vdash c\Downarrow\sigma'')\Rightarrow \sigma'=\sigma''.`

을 얻는다. §3.1의 순차 합성의 첫 번째 명령에 대해서는 $`P_{\sigma''}(D_1):(\sigma\vdash c_1\Downarrow\sigma'')\Rightarrow \sigma_1=\sigma''`이 된다. 그러나 $`E_1`은 $`\sigma_2`에서 끝난다. 처음 예에서 $`c_1`은 $`x`에 1을 대입하므로 $`\sigma_2=\sigma[x\mapsto1]`인 반면 $`\sigma''=\sigma_2[x\mapsto2]`이다. $`\sigma_2(x)=1`이고 $`\sigma''(x)=2`이므로 $`E_1`은 전제를 제공할 수 없다. $`P` 안에서 최종 상태에 대해 한정하면 여기서 $`\sigma_2`를 쓸 수 있다.

모든 유도 $`D`에 대한 $`P(D)`를 $`D`에 대한 귀납으로 증명한다. 귀납 성질은 다음과 같다.

$$`P(D)\coloneqq\forall \sigma'',\ (\sigma\vdash c\Downarrow\sigma'')\Rightarrow \sigma'=\sigma''.`

$`D`의 결론 $`\sigma\vdash c\Downarrow\sigma'`에서 $`\sigma,c,\sigma'`을 읽는다. 1장에서는 식의 유도 내내 상태가 고정되어 있었다. 여기서는 전제가 중간 상태에서 시작할 수 있으므로, 시작 상태를 그 전제 자신의 결론에서 읽는다. $`\sigma''`에 대한 한정사는 $`P(D)` 안에 있다. 따라서 각 전제의 가정은 모든 최종 상태에 대해 성립한다. 이를 두 번째 유도의 대응하는 전제의 최종 상태에서 구체화할 수 있다.

*순차.* $`D`가 순차 규칙으로 끝난다고 하자. 그러면 $`c=c_1;c_2`이고, 어떤 상태 $`\sigma_1`에 대해 $`D`의 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`이다. 이들의 귀납가정은 다음과 같다. 1단계의 $`\sigma''`과 구별하기 위해 속박된 상태를 $`\sigma'''`이라 부른다.

$$`\begin{aligned}
P(D_1)&:\quad\forall \sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow \sigma_1=\sigma''',\\
P(D_2)&:\quad\forall \sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''.
\end{aligned}`

1. $`P(D)`를 증명하기 위해 $`\sigma''`을 고정하고 두 번째 유도 $`E:\sigma\vdash(c_1;c_2)\Downarrow\sigma''`이 있다고 가정한다. $`\sigma'=\sigma''`을 보여야 한다. $`E`의 마지막 규칙은 순차 규칙이어야 한다. 역전하면 상태 $`\sigma_2`와 전제 $`E_1:\sigma\vdash c_1\Downarrow\sigma_2`, $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`을 얻는다.
2. $`P(D_1)`을 $`\sigma'''=\sigma_2`로 $`E_1`에 적용한다. 그러면 $`\sigma_1=\sigma_2`를 얻는다.
3. 이 등식으로 $`E_2`를 고쳐 쓴다. 이제 그것은 $`\sigma_1\vdash c_2\Downarrow\sigma''`을 증명한다.
4. $`P(D_2)`를 $`\sigma'''=\sigma''`으로 고쳐 쓴 $`E_2`에 적용한다. 그러면 $`\sigma'=\sigma''`을 얻는다.

*skip, 대입, 조건.* skip에서는 skip 규칙이 $`D`로부터 $`\sigma'=\sigma`를, $`E`로부터 $`\sigma''=\sigma`를 준다. 대입에서는 $`D`와 $`E`에 보조정리 3.1을 적용하면 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]=\sigma''`을 얻는다. 조건문에서는 $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`라 쓰자. $`k`는 $`B(b,\sigma)`가 참이면 $`c_1`, 그렇지 않으면 $`c_2`라 하자. $`D`의 전제는 $`D_1:\sigma\vdash k\Downarrow\sigma'`이고, $`P(D_1):\forall \sigma''',\ (\sigma\vdash k\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''`이다. 두 번째 유도 $`E`를 역전하면 같은 $`k`에 대해 $`E_1:\sigma\vdash k\Downarrow\sigma''`을 얻는다. $`B`는 가드와 공통 초기 상태의 함수이기 때문이다. $`P(D_1)`을 $`\sigma''`과 $`E_1`에 적용한다.

*반복 종료.* $`D`가 반복 종료 규칙으로 끝나면 $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이다. 반복 진행 규칙은 $`B(b,\sigma)=\mathsf{true}`를 요구할 것이다. 따라서 두 번째 유도 $`E`도 반복 종료 규칙을 쓰고, $`\sigma''=\sigma=\sigma'`이다.

*반복 진행.* $`D`가 반복 진행 규칙으로 끝난다고 하자. 그러면 $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이고($`c`가 명령 전체를 가리키므로 본문은 $`c_1`이라 쓴다), $`D`는 $`B(b,\sigma)=\mathsf{true}`, 그리고 어떤 상태 $`\sigma_1`에 대해 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`을 준다. 그 귀납가정은 다음과 같다.

$$`\begin{aligned}
P(D_1)&:\quad\forall \sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow \sigma_1=\sigma''',\\
P(D_2)&:\quad\forall \sigma''',\ (\sigma_1\vdash W\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''.
\end{aligned}`

1. $`\sigma''`을 고정하고 $`E:\sigma\vdash W\Downarrow\sigma''`이 있다고 가정한다. $`\sigma'=\sigma''`을 보여야 한다. $`B(b,\sigma)=\mathsf{true}`이므로 $`E`는 $`B(b,\sigma)=\mathsf{false}`를 요구하는 반복 종료 규칙으로 끝날 수 없다. 따라서 $`E`는 반복 진행 규칙으로 끝나고, 역전하면 어떤 상태 $`\sigma_2`에 대해 $`E_1:\sigma\vdash c_1\Downarrow\sigma_2`와 $`E_2:\sigma_2\vdash W\Downarrow\sigma''`을 얻는다.
2. $`P(D_1)`을 $`\sigma'''=\sigma_2`에서 $`E_1`에 적용한다. 그러면 $`\sigma_1=\sigma_2`를 얻는다.
3. 이 등식으로 $`E_2`를 고쳐 써서 $`\sigma_1\vdash W\Downarrow\sigma''`을 얻는다.
4. $`P(D_2)`를 $`\sigma'''=\sigma''`에서 고쳐 쓴 $`E_2`에 적용한다. 그러면 $`\sigma'=\sigma''`을 얻는다.

$`D_2`에 대한 가정은 바로 같은 명령 $`W`에 관한 것이다. 명령 구문에 대한 귀납으로는 그런 가정을 얻을 수 없다.

이로써 모든 유도 $`D`에 대해 $`P(D)`가 증명된다. 정리 3.2의 두 유도가 주어지면, 최종 상태 $`\sigma''`과 두 번째 유도 $`E`에 $`P(D)`를 적용하여 $`\sigma'=\sigma''`을 결론짓는다. $`\square`

# 정리의 범위
%%%
tag := "ch03-s3"
%%%

$`x\neq y`이고 명령 `x := y; y := x + 1`을 생각하자. $`\sigma(y)=\tau(y)=5`인 두 초기 상태 $`\sigma`와 $`\tau`를 잡는다. 두 실행 모두 $`x`에 5, $`y`에 6을 갖고 끝난다. 초기 상태가 세 번째 변수 $`z`에서 다르면 최종 상태도 $`z`에서 다르다. 정리 3.2는 상태 전체가, 곧 함수로서(A.2) 같을 것을 요구한다. 순차 증명의 3단계는 바로 이런 등식을 써서 한 중간 상태를 다른 것으로 바꿔 쓴다.

결정성은 최종 상태가 *많아야 하나*라고 말한다. [1장 따름정리 1.2](chapter-01/index.html#ch01-s5)가 평가 판단을 결정적이라 불렀듯이, 각 초기 상태에서 최종 상태가 많아야 하나인 명령을 *결정적*이라 한다. 정리 3.2는 모든 IMP 명령이 결정적이라고 말한다. 예를 들어 $`\Omega=\mathsf{while\ true\ do\ skip}`이라 하자. [2장 §2.4](chapter-02/index.html#ch02-s4)의 최소 높이 논증은 이 반복문에 종료하는 유도가 없음을 증명한다. 각 초기 상태에서 그 최종 상태의 집합은 공집합이므로 최종 상태는 많아야 하나다. 이것이 따름정리 1.2가 예견한 구분이다. 명령 실행은 결정적이지만 전체적이지는 않다.

상태에서 상태로 가는 *부분 함수*는 각 입력에 대해 출력을 많아야 하나 준다. 어떤 입력에서는 출력이 없을 수도 있다. 그 *그래프*는 입출력 쌍의 집합이다. 명령 $`c`를 고정하자. 정리 3.2에 의해, 각 상태 $`\sigma`에 대해 $`\sigma\vdash c\Downarrow\sigma'`인 상태 $`\sigma'`의 집합은 공집합이거나 원소가 하나다. 따라서 $`\sigma\vdash c\Downarrow\sigma'`인 쌍 $`(\sigma,\sigma')`은 어떤 부분 함수의 그래프를 이룬다. $`\sigma`에서는 유일한 $`\sigma'`이 있으면 그것을 취하고, 없으면 함수를 정의하지 않은 채로 둔다.

정리 3.2는 종료하는 두 실행을 비교한다. 연습문제 3.2의 선택 규칙을 쓰면 `choose skip or (while true do skip)`의 가능한 최종 상태는 초기 상태 하나뿐이다. 반복문을 고르면 이 명령은 영원히 실행된다. 종료하는 실행이 같은 입력에서의 무한 실행을 배제하는지는 정리 3.2가 열어 둔 채로 남는다. [5장의 무한 경로 절](chapter-05/index.html#ch05-s3)은 한 단계씩의 무한 경로로 “영원히 실행된다”를 정밀하게 만든다. 각 단계는 남은 명령과 현재 상태를 기록하는 구성을 다음 구성으로 옮긴다. IMP에서는 [5장 보조정리 5.6](chapter-05/index.html#ch05-progress)이 각 구성의 후속이 많아야 하나임을 증명한다.

증명을 재구성하려면 세 가지를 물어보라. 역전은 둘째 트리에서 어떤 전제를 복원하는가? 첫째 트리의 어떤 작은 트리들이 귀납가정을 주는가? 그 가정들은 어떤 상태를 우리가 고를 수 있게 해야 하는가? 마지막 질문은 컴파일된 코드가 의도대로 동작함을 증명할 때 다시 나온다. 15장에서는 귀납 성질 안에서 점프 거리와 코드 위치에 대해 한정한다. 16장에서도 위치에 대해 다시 한정하여, 각 가정이 코드의 해당 부분이 시작하는 곳에 적용되게 한다.

# 연습문제
%%%
tag := "ch03-s4"
number := false
%%%

*3.1.* $`c_1;c_2`에 대한 증명에서, $`c_2`의 실행에 대한 귀납가정을 한정사까지 포함해 적어라. 그것을 쓸 수 있게 해 주는 등식의 위치를 찾아라.

*3.2.* 초기 상태에서 $`c`의 모든 결과를 허용하는 규칙 하나와 $`d`의 모든 결과를 허용하는 규칙 하나를 갖는 명령 `choose c or d`를 더하라. 변수 하나짜리 반례를 들어라. 선택의 경우를 조건문의 경우와 같은 방식으로 쓰고, 조건문의 경우에서 대응하는 문장이 없는 문장을 찾아라.

*3.3.* 두 가지가 모두 결정적일 때, 같은 가드, 가지, 초기 상태를 가진 조건문의 유한한 두 실행이 항상 일치함을 증명하라.

*심화 문제.* 제안된 명령 `if b then c else d`에 규칙을 하나 더한다. $`B(b,\sigma)=\mathsf{false}`이면 그 규칙은 $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d\Downarrow\sigma`을 결론으로 삼는다. 가지를 어떻게 고르든 결정성이 보존되는가? 두 가지가 모두 결정적이라고 가정할 때, 확장된 조건문의 종료 결과가 많아야 하나이기 위한 거짓 가지에 대한 정확한 조건을 제시하라.

::::proofExercise
순차 규칙의 경우에 대한 정리 3.2에서, $`D`와 $`E`를 $`\sigma`에서 시작하는 $`c_1;c_2`의 두 실행의 유도라 하고 각각 $`\sigma'`과 $`\sigma''`에서 끝난다고 하자. $`D`의 두 전제 트리에 대한 귀납가정을 가정한다. 이를 써서 $`\sigma'=\sigma''`임을 증명하라.

:::disclosure
힌트

$`D`의 중간 상태를 $`\sigma_1`이라 부르자. $`E`를 역전하고 그 중간 상태를 $`\sigma_2`라 부르자.
:::

:::disclosure
전제

첫 번째 귀납가정을 $`\sigma_2`에서 구체화하여 $`E`의 왼쪽 전제에 적용하라. $`\sigma_1=\sigma_2`를 얻는다.
:::

:::disclosure
결론

이 등식으로 $`E`의 오른쪽 전제를 $`\sigma_1`에서 시작하는 $`c_2`의 실행으로 고쳐 써라. 두 번째 귀납가정을 $`\sigma''`에서 적용하면 $`\sigma'=\sigma''`을 얻는다.
:::

:::disclosure
증명 개요

$`D:\sigma\vdash c\Downarrow\sigma'`에 대해 $`P(D)\coloneqq\forall \sigma'',\ (\sigma\vdash c\Downarrow\sigma'')\Rightarrow \sigma'=\sigma''`을 취한다. $`\sigma''`을 귀납 성질 안에서 한정하면, 첫 번째 귀납가정을 중간 상태에, 두 번째를 최종 상태에 적용할 수 있다.
:::
::::

# 세미나 읽기
%%%
tag := "ch03-s5"
number := false
%%%

*정의 · 10분.* 중간 상태에 서로 독립적으로 이름을 붙여 순차 유도 두 개를 그려 보자. 정리의 바깥쪽 전칭 한정사를 소리 내어 읽어 보자.

*공동 증명 · 30분.* 첫 번째 트리에 대한 귀납 성질을 적어 보자. 한 사람은 두 번째 트리를 역전하고, 다른 한 사람은 첫 번째 가정을 적용하고, 세 번째 사람은 등식으로 다시 써서 두 번째 가정을 적용하게 하자.

*증명 검토 · 20분.* 참인 반복문에 대해 같은 논증을 반복하자. 명령 구문에 대한 귀납에서는 정확히 어느 가정이 빠지는지 찾아보자. 연습문제 3.2로 증명을 시험해 보자.

*진행자 힌트.* 두 번째 명령의 각 전제에서 시작 상태를 표시하자. 두 번째 귀납가정을 고정해 두고, 그 인수가 무엇을 증명해야 하는지 물어보자.

# 해답과 더 읽을거리
%%%
tag := "ch03-s6"
number := false
%%%

*3.1.* 가정은 $`\forall \sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow \sigma'=\sigma'''`이다. 역전은 $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`을 준다. 첫 번째 가정이 $`\sigma_1=\sigma_2`를 주므로, 등식으로 다시 쓰면 $`\sigma'''=\sigma''`에서의 전제가 마련된다.

*3.2.* $`x`에 0을 대입하는 것과 1을 대입하는 것 가운데 하나를 고른다. 두 선택 규칙은 같은 상태에서 모두 적용되고 두 가지의 결과는 $`x`에서 다르다. 역전은 두 규칙을 모두 올바르게 나열한다. 실패하는 것은 두 번째 유도 $`E`가 $`D`와 같은 선택 규칙을 썼다는 추론이다. 한 가지에 대한 귀납가정을 다른 가지의 실행에 적용할 수 없다. 조건문의 경우에서 이는 선택된 명령을 식별하는 문장, 곧 “$`B`는 가드와 공통 초기 상태의 함수이기 때문에 같은 $`k`로”에 해당한다.

*3.3.* 단일 규칙(A.5)으로 각 조건문 유도를 역전하라. 각각은 선택된 명령 $`k`의 실행을 준다. $`B(b,\sigma)`는 $`b`와 $`\sigma`의 함수이므로 둘 다 같은 $`k`를 선택한다. 그 가지의 결정성이 두 최종 상태가 같음을 준다.

*심화 문제.* 가드가 항상 거짓이고, 거짓 가지가 `x := 1`이며, 초기 상태가 $`\sigma(x)=0`이라 하자. 조건 규칙은 거짓 가지를 선택하여 $`\sigma[x\mapsto1]`을 주지만, 추가된 규칙은 $`\sigma`를 줄 수 있다. 따라서 각 가지가 그 자체로 결정적이라는 증명만으로는 적용 가능한 두 규칙 사이의 충돌이 해결되지 않는다.

정확한 조건은 다음과 같다. 가드가 거짓인 모든 상태 $`\sigma`와 모든 $`\sigma'`에 대해, 거짓 가지가 $`\sigma`에서 $`\sigma'`으로 실행되면 $`\sigma' = \sigma`이다. 필요성은 두 조건문 결과를 모두 유도하고 확장된 조건문의 결정성을 이용하면 나온다. 충분성을 위해 한 상태에서 시작하는 두 유도의 쌍을 생각하자. 가드가 참이면 두 유도 모두 참 가지를 쓰게 되고, 거기서는 가정한 가지의 결정성이 적용된다. 가드가 거짓이면 추가 규칙은 곧바로 $`\sigma`를 돌려주고, 조건에 의해 일반 거짓 가지의 결과도 $`\sigma`여야 한다. 거짓 가지가 발산하면 그 입력에서 추가로 지는 의무는 없다. 새 규칙이 유일하게 가능한 종료 결과를 준다.

_The Hitchhiker’s Guide to Logical Verification_ §9.4의 귀납적 술어의 도입과 제거를 비교해 보라. 기계화된 증명을 읽을 때는 귀납 뒤에 어느 변수가 여전히 전칭 한정된 채 남는지 확인하라. [Lean 강의 자료.](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709)

*더 읽을거리 · 유계 실행.* 연료 한계를 받는 인터프리터는 유도를 찾는 탐색을 제한한다. 이 인터프리터가 지정된 유도 높이까지만 탐색하고 완전한 트리를 구성했을 때만 결과를 내놓는다고 하자. 한계를 늘리면 전에는 얻을 수 없던 결과가 드러날 수 있다. 어떤 결과가 트리로 보증되고 나면, 같은 입력에서 더 큰 성공적 실행이 다른 상태를 보증할 수는 없다. 두 트리에 정리 3.2를 적용하면 보고된 두 상태가 같음을 얻는다. 한계가 있는 탐색이 실패했다는 사실로부터 최종 상태가 없다고 추론하려면, 가능한 모든 성공 트리가 주어진 한계 안에 들어간다는 것도 알아야 한다. 원래 명령의 크기만으로 정당화한 한계는, 반복 횟수가 입력에 달린 반복문에 대해서는 이 사실을 줄 수 없다.

# 출처와 형식화
%%%
tag := "ch03-notes"
number := false
%%%

실행 관계는 Xavier Leroy의 컴파일러 검증 강의에 나오는 명령의 큰걸음 규칙 여섯 개로 정의된다(A.5에서 제시한 IMP). Nipkow와 Klein은 자신들의 IMP에 대해 대응하는 정리를 _Concrete Semantics_ §7.2.5에서 증명한다. [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 3.1.* 이 책에서 정식화했다. Lean으로 검사됨 ([`assignmentResult`](lean/Determinacy.html#assignmentResult) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *정리 3.2.* 이 책에서 정식화했다. CS 보조정리 7.9에 대응한다. Lean으로 검사됨 ([`deterministic`](lean/Determinacy.html#deterministic) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
