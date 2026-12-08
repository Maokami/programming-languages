-- English SHA-256: 78f28685ac8088aa93e14f3b3a919e8457f52c993f4181c226237cb8e7765478
-- Terminology SHA-256: 4a1e334c8a0ceb073bf005d356a9a1edb3f8ea6e7f9d2cf8d37e05e97ac33bb6
import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual

#doc (Manual) "전이와 무한 경로" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

[2세션 §2.4](chapter-02/index.html#ch02-s4)에서 반복문 `while true do skip`인 $`\Omega`에는 큰걸음 실행 트리가 없음을 보았다. 이것을 한 걸음씩 따라가면 무엇이 보일까? 첫 가드 검사는 상태를 그대로 두고 반복문 앞에 `skip`을 놓는다. 그 `skip`을 버리면 출발점으로 되돌아온다. 같은 출발점에서 끝나는 실행이 따로 있을 수도 있을까? [3세션](chapter-03/index.html#ch03-s3)는 이 질문을 열어 두었다. 그 결정성 정리는 끝나는 두 실행만 비교하기 때문이다.

*작은걸음 운영적 의미론*에서는 각 규칙이 주어진 상태에서 명령이 취할 수 있는 한 걸음을 기술한다. 이번 세션에서는 규칙으로부터 한 걸음을 유도하고, 걸음들을 이어 경로로 만들며, 종료를 끝점의 명령으로 알아본다. 이어서 끝나지 않은 모든 IMP 명령에는 다음 걸음이 정확히 하나 있음을 증명한다. 마지막으로 모든 자연수 인덱스에서 구성을 주어 $`\Omega`의 실행 전체를 기술한다.

# 단계 관계
%%%
tag := "ch05-s1"
%%%

*정의 5.1 (단계 관계).* *구성* $`\langle c,\sigma\rangle`은 잔여 명령 $`c`(아직 해야 할 일)와 현재 상태 $`\sigma`로 이루어진다. 구성 $`p`에서 구성 $`q`로의 한 *걸음*(또는 전이)을 $`p\to q`로 쓴다. 이때 $`q`를 $`p`의 *후속자*라 한다. 대입은 우변을 현재 상태에서 평가하고, 갱신된 상태와 함께 skip으로 한 걸음 나아간다.

$$`\frac{}{\langle x:=e,\sigma\rangle\to\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle}`

왼쪽이 skip인 순차 합성은 오른쪽 명령으로 한 걸음 나아간다. 왼쪽 명령의 한 걸음은 순차 합성을 통해 올려지며, 그 결과 상태가 함께 전달된다.

$$`\frac{}{\langle \mathsf{skip};d,\sigma\rangle\to\langle d,\sigma\rangle}
\qquad\frac{\langle c,\sigma\rangle\to\langle c',\sigma'\rangle}{\langle c;d,\sigma\rangle\to\langle c';d,\sigma'\rangle}`

$`I=\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d`에 대해, $`k`는 2세션 정의 2.1에서처럼 $`B(b,\sigma)`가 선택하는 가지라 하자. $`W=\mathsf{while}\ b\ \mathsf{do}\ c`에 대해서는, 가드가 거짓이면 빠져나가고 참이면 본체가 드러난다.

$$`\frac{}{\langle I,\sigma\rangle\to\langle k,\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{false}}{\langle W,\sigma\rangle\to\langle\mathsf{skip},\sigma\rangle}\qquad
\frac{B(b,\sigma)=\mathsf{true}}{\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle}`

skip 자체에는 나가는 걸음이 없다. 이 여섯 규칙을 각각 작은걸음 대입 규칙, skip 버리기 규칙, 올리기 규칙, 그리고 작은걸음 조건문 규칙, 반복문 탈출 규칙, 반복문 반복 규칙이라 부른다.

올리기 규칙은 전제인 위쪽에서 결론인 아래쪽으로 읽는다. $`a`는 `x := 1`, $`c`는 `y := x`, $`d`는 `z := 0`이라 하고 $`\tau=\sigma[x\mapsto1]`로 쓰자. $`(a;c);d`의 첫 걸음을 찾으려면 왼쪽 자식을 따라 $`a`까지 내려간다. 이제 대입 공리에서 전체 명령까지 트리를 아래로 읽는다.

$$`\frac{\frac{\frac{}{\langle a,\sigma\rangle\to\langle\mathsf{skip},\tau\rangle}}{\langle a;c,\sigma\rangle\to\langle\mathsf{skip};c,\tau\rangle}}{\langle(a;c);d,\sigma\rangle\to\langle(\mathsf{skip};c);d,\tau\rangle}`

대입 규칙 한 번과 올리기 규칙 두 번이 전체 명령의 한 걸음을 정당화한다. 다음 걸음은 안쪽 skip을 버리고 그 걸음을 바깥 순차 합성으로 올려야 한다. skip은 걸음을 취할 수 없으므로 `skip; c` 안에서 올리기는 불가능하다. 어느 유도도 $`d`를 살펴보지 않는다.

# 유한 경로와 종료
%%%
tag := "ch05-s2"
%%%

*예 5.2.* $`a`를 `x := 2`의, $`d`를 `y := x`의 약어라 하고 $`x \neq y`이며 $`\sigma_1 = \sigma\left\lbrack {x\mapsto 2} \right\rbrack`, $`\sigma' = \sigma_1\left\lbrack {y\mapsto 2} \right\rbrack`라 두자. 완전한 경로는

$$`\left\langle {a\ \text{;}\ d,\sigma} \right\rangle\rightarrow\left\langle {\mathsf{skip}\text{;}\ d,\sigma_1} \right\rangle\rightarrow\left\langle {d,\sigma_1} \right\rangle\rightarrow\left\langle {\mathsf{skip},\sigma'} \right\rangle.`

이다. 첫 간선은 $`a`의 대입 걸음을 올린다. 둘째 간선은 상태를 바꾸지 않고 skip을 버린다. 셋째 간선은 $`d`를 실행하며, $`x`에서 2를 읽는다. 같은 명령의 큰걸음 트리는 대입 잎 둘과 순차 합성 뿌리 하나를 가진다.

예의 각 화살표는 경로의 *간선*이다. 유한 경로는 구성 방식으로도, 간선의 수를 세는 방식으로도 기술할 수 있다. 다음 규칙은 $`p\to^*q`를 정의한다. $`p`에 머무르거나, 첫 걸음을 취한 뒤 그 후속자에서 유한 경로를 따라간다.

$$`\frac{}{p\to^*p}\qquad\frac{p\to r\quad r\to^*q}{p\to^*q}`

$`p_0=p`, $`p_n=q`이고 모든 $`0\le i<n`에 대해 $`p_i\to p_{i+1}`인 구성 $`p_0,\ldots,p_n`이 있을 때 $`p\to^n q`라 쓴다. 따라서 $`n`은 간선의 수를 세고, 목록에는 구성이 $`n+1`개 있다.

*보조정리 5.3 (유한 경로의 길이).* 모든 구성 $`p,q`에 대해 $`p\to^*q\iff\exists n\in\mathbb N,\ p\to^n q`.

*증명.* 두 방향은 서로 다른 귀납가정을 쓴다.

1. 유도 $`D:p\to^*q`가 주어졌을 때, $`D`에 대한 귀납법으로 $`\exists n,\ p\to^n q`를 증명한다. 0걸음 규칙은 간선 수로 길이가 0인, 항목이 하나뿐인 목록 $`p`를 준다. 다른 규칙에서는 꼬리에 대한 귀납가정이 간선 $`j`개로 $`r`에서 $`q`까지 가는 목록을 준다. 여기에 $`p\to r`를 앞에 붙이면 간선이 $`j+1`개가 된다.
2. 길이가 주어졌을 때는 성질 $`\forall p,q,\ p\to^n q\Rightarrow p\to^*q`로 $`n`에 대한 귀납법을 쓴다. 0에서는 두 끝점이 같으므로 0걸음 규칙을 쓴다. $`j+1`에서는 $`p\to r`를 제거한다. 귀납가정이 시작점에 대해 한정되어 있는 것은 바로 $`r`에서 그것을 적용할 수 있게 하기 위해서다. 남은 $`j`개의 간선으로부터 $`r\to^*q`를 얻는다. 둘째 규칙으로 첫 걸음을 다시 붙인다. $`\square`

*정의 5.4 (종료).* $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`일 때 명령 $`c`는 $`\sigma`에서 결과 $`\sigma'`로 종료한다. 예 5.2는 세 걸음 뒤에 skip에 도달한다. 두 걸음에서 멈추면 유한 경로가 되지만, 그 잔여 명령 $`d`에는 아직 해야 할 일이 남아 있다.

0걸음 규칙은 $`\to^*`를 반사적으로 만든다. 공통 구성에서 경로들을 이으면 추이성이 생기고 길이가 더해진다. 예를 들어 `if true then (x := 2; y := x) else skip`은 한 걸음에 then 가지를 선택한다. 그 시점에서 명령과 상태는 모두 예 5.2의 시작과 일치한다. 두 경로를 이으면 간선 네 개와 구성 다섯 개가 된다. 대신 둘째 간선 뒤에서 자르면 절단 지점에는 $`\langle\mathsf{skip};d,\sigma_1\rangle`이 남는다.

# 걸음의 진행과 결정성
%%%
tag := "ch05-progress"
%%%

후속자가 없는 구성은 *환원 불가능*하다. 환원 불가능하면서 명령이 skip이 아니면 *막힌* 구성이다. 끝나지 않은 IMP 명령이 막힐 수 있을까?

*보조정리 5.5 (명령의 진행).* 모든 명령과 상태에 대해, 명령이 skip이거나 구성이 한 걸음 나아갈 수 있다. 특히 skip이 아닌 명령은 항상 후속자를 갖는다.

*증명.* 걸음에 대한 전제를 요구하는 것은 올리기 규칙뿐이고, 그 전제는 왼쪽 자식에 관한 것이다. 다음 성질로 명령에 대한 구조적 귀납법을 쓴다.

$$`P(c)\coloneqq\forall \sigma,\quad c=\mathsf{skip}\ \lor\ \exists d,\sigma',\ \langle c,\sigma\rangle\to\langle d,\sigma'\rangle.`

1. $`c=c_1;c_2`라 하고 $`\sigma`를 고정하자. $`c_1;c_2\neq\mathsf{skip}`이므로 둘째 선택지, 곧 $`\exists d,\sigma',\ \langle c_1;c_2,\sigma\rangle\to\langle d,\sigma'\rangle`을 보여야 한다. 두 자식의 귀납가정은 $`P(c_1)`과 $`P(c_2)`이다. $`\sigma`에서 $`P(c_1)`을 쓴다.
2. $`c_1=\mathsf{skip}`이면 skip 버리기 규칙이 $`\langle\mathsf{skip};c_2,\sigma\rangle\to\langle c_2,\sigma\rangle`을 준다. $`c_2,\sigma`를 증인으로 잡는다.
3. 그렇지 않으면 $`\sigma`에서의 $`P(c_1)`이 $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma'\rangle`인 $`c_1',\sigma'`을 제공한다. 올리기 규칙이 $`\langle c_1;c_2,\sigma\rangle\to\langle c_1';c_2,\sigma'\rangle`을 준다. $`c_1';c_2,\sigma'`을 증인으로 잡는다. 어느 경우도 $`c_2`의 한 걸음을 필요로 하지 않는다.

skip에서는 첫째 선택지의 등식이 성립한다. 대입은 첫째 규칙으로 한 걸음 나아갈 수 있다. 조건문은 단 하나의 규칙이 선택된 가지로 한 걸음 나아간다. 반복문은 가드를 평가하면 탈출 걸음이나 본체를 드러내는 걸음 중 하나가 생긴다. 이로써 모든 경우가 끝난다. $`\square`

*보조정리 5.6 (걸음의 결정성).* $`p\to q`이고 $`p\to r`이면 $`q=r`이다.

*증명.* $`p`의 명령에 대한 귀납법을 쓰되, 시작 상태와 두 후속자는 임의로 허용한다. skip에는 비교할 걸음이 없다. 대입에서는 두 걸음이 같은 갱신을 쓴다. 조건문에서는 가드가 같은 가지를 선택하고, 반복문에서는 같은 불리언 값이 탈출 또는 반복 중 하나를 강제한다. 왼쪽 피연산자가 skip인 순차 합성에서는 올릴 왼쪽 걸음이 없으므로 두 걸음 모두 skip을 버리고 원래 상태에서 오른쪽 피연산자에 이른다. 왼쪽 피연산자가 다른 명령이면 버리기 규칙이 적용되지 않으므로 두 걸음 모두 올리기여야 한다. 그 전제들에 귀납가정을 적용한다. 왼쪽 피연산자의 두 걸음은 같은 잔여 명령과 상태를 준다. 변하지 않은 오른쪽 피연산자를 덧붙이면 순차 합성의 후속자들이 같아진다. $`\square`

진행은 skip이 아닌 모든 명령에 후속자를 준다. 보조정리 5.6은 그 후속자를 유일하게 만든다. 반면 [정리 3.2](chapter-03/index.html#ch03-s2)는 최종 상태를 비교한다. 이는 완전한 실행 두 개가 있을 때만 적용된다.

# 무한 경로
%%%
tag := "ch05-s3"
%%%

$`p`에서 시작하는 *무한 경로*는, $`f(0)=p`이고 모든 $`i`에 대해 $`f(i)\to f(i+1)`인, 자연수에서 구성으로 가는 함수 $`f`로 증명된다. 무한 경로가 거기서 시작하는 구성은 *발산한다*.

*예 5.7 (자연수로 번호 매긴 무한 경로).* 임의의 상태 $`\sigma`를 고정하고 $`\Omega`를 `while true do skip`이라 하자. 2세션에서 이 반복문에 큰걸음 트리가 없음을 증명했다. 이제 그 실행을 따라갈 수 있다. $`p=\langle \Omega,\sigma\rangle`, $`p'=\langle\mathsf{skip};\Omega,\sigma\rangle`로 둔다. 작은걸음 반복문 반복 규칙이 $`p\to p'`를 준다. skip 버리기 규칙이 $`p'\to p`를 준다. $`f(2i)=p`, $`f(2i+1)=p'`로 정한다. 짝수 인덱스에서 필요한 간선은 $`p\to p'`이고, 홀수 인덱스에서는 다음 인덱스가 $`2(i+1)`이므로 $`p'\to p`이다. 따라서 이 함수는 $`p`에서 시작하여 필요한 모든 간선을 제공한다. 보조정리 5.6에 의해 $`p`나 $`p'`에서의 각 걸음은 강제되므로, $`p`에서 출발하는 모든 실행은 이 쌍 안에 머문다. 두 잔여 명령 모두 skip이 아니므로 $`p`에서 출발하는 어떤 실행도 종료하지 않는다.

이 함수가 방문하는 구성의 집합 $`\{p,p'\}`을 보자. 각 원소는 그 집합의 원소로 한 걸음 나아갈 수 있다. 무한 경로 $`f`의 치역도 마찬가지다. $`f(i)`에서 $`f(i+1)`로 가는 걸음을 취하면 된다. 후속자가 같은 구성일 수도 있다.

이 관찰이 *공귀납법*이라는 증명 방법을 준다. 구성이 $`X(r)\iff\exists q,\ r\to q\land X(q)`를 만족하는, 포함 관계에 대해 가장 큰 술어 $`X`에 속함을 보이려면, 그 구성을 포함하고 모든 원소가 그 집합 안에 후속자를 가지는 집합을 하나 제시하면 된다. 왜 되는지 보기 위해, 그런 모든 집합의 합집합 $`U`를 취하자. $`U`의 각 원소는 그런 집합 중 하나에 속하므로 $`U` 안에 후속자를 가진다. 거꾸로 $`r`가 $`U` 안에 후속자를 가지면 $`r`를 덧붙여도 성질이 유지되므로, $`r`는 이미 $`U`에 속한다. 이로써 $`U`에 대해 위의 등식이 증명된다. 모든 해는 합집합을 이루는 집합 중 하나이므로 $`U`가 가장 크다.

구성이 반복되지 않으면서 실행이 무한할 수도 있다. `while true do x := x + 1`에서 $`\sigma(x)=0`으로 시작하자. 반복문으로 돌아올 때마다 $`x`의 값이 커진다.

# 연습문제
%%%
tag := "ch05-s4"
number := false
%%%

*5.1.* `if true then skip else x := 1`이 종료하는 데 몇 걸음이 걸리는가? 우리의 종료 정의에 따라 skip과 비교하라.

*5.2.* $`\left\langle {\mathsf{skip},\sigma} \right\rangle`에서 시작하는 양의 길이의 경로가 불가능함을 보여라. 그럼에도 유한 경로 관계 $`\to^*`가 그 구성을 자기 자신과 관련짓는지 판정하라.

*5.3.* $`\sigma(x)=0`에서 시작하는 항상 증가하는 반복문에 대해, 시각 $`3i`, $`3i + 1`, $`3i + 2`에서의 구성을 써서 무한 경로를 구성하라.

*5.4.* §5.1의 $`(a;c);d`의 둘째 걸음을 유도하라. 올리기 규칙의 전제와 결론을 쓰라. 이 유도에서 규칙을 몇 번 적용하며, 이것은 전체 명령의 몇 걸음을 정당화하는가?

*5.5.* 예 5.2의 네 구성을 $`p_0,p_1,p_2,p_3`라 하자. 세 간선으로부터 $`p_0\to^*p_3`의 유도를 구성하라. 보조정리 5.3의 정방향 증명을 0걸음 경우에서 거슬러 올라가며 따라가라. 어떤 길이들이 나오는가?

*5.6.* $`\langle c;d,\sigma\rangle`에서 시작하는 두 걸음이 있다고 하자. 하나는 skip을 버리고 다른 하나는 올리기를 할 수 있는가? 그 답과 $`c`에 대한 결정성을 이용하여 두 후속자가 같음을 증명하라.

*추가 문제.* 명령 문법에 나가는 걸음이 없는 명령 `abort`를 추가하되, skip을 유일한 성공적 결과로 유지한다. `(x := 1); abort`에서 시작하여 극대 유한 경로를 제시하라. 이 장의 어느 보조정리가 성립하지 않는가? 실행이 skip에 도달하지 못한다는 이유만으로 그 실행이 무한하다고 결론 내릴 수 있는가?

::::proofExercise
$`c_1;c_2`에 대한 진행을 증명하라. $`c_1`이 skip이면 어떤 후속자를 제시할 수 있는가? $`c_1`이 한 걸음 나아갈 수 있으면 어떤가?

:::disclosure
힌트

주어진 상태에서 왼쪽 피연산자에 진행의 귀납가정을 적용한다.
:::

:::disclosure
전제

$`c_1=\mathsf{skip}`이거나, 어떤 $`d,\tau`에 대해 $`\langle c_1,\sigma\rangle\to\langle d,\tau\rangle`이다.
:::

:::disclosure
결론

첫째 경우에는 skip을 버려 $`\langle c_2,\sigma\rangle`에 이른다. 둘째 경우에는 전제를 올려 $`\langle d;c_2,\tau\rangle`에 이른다. 각 경우가 전체 순차 합성의 후속자를 준다.
:::

:::disclosure
증명 개요

보조정리 5.5의 성질 $`P(c)`로 명령에 대한 구조적 귀납법을 쓴다. 순차 합성의 입력 상태 $`\sigma`를 고정한다. $`\sigma`에서 $`P(c_1)`을 적용하면 위의 두 경우가 정확히 나온다. 각 경우에 규칙이 이미 후속자를 주므로, 증명에는 왼쪽의 귀납가정만 필요하다.
:::
::::

# 세미나 읽기
%%%
tag := "ch05-s5"
number := false
%%%

*정의 · 10분.* §5.2의 세 걸음 순차 합성에서 명령, 상태, 한 걸음 화살표를 표시한다.

*공동 증명 · 30분.* 진행의 순차 합성 경우를 증명한 다음 §5.4의 무한 경로를 구성한다. 참가자들이 증인 함수의 정의역을 말하고 모든 짝수·홀수 간선을 정당화하게 한다.

*증명 검토 · 20분.* 증가 반복문에 같은 구성을 시도한다. 확장된 언어에서 막힌 구성과 무한 경로가 서로 다른 현상을 나타내는 이유를 진행을 이용해 설명한다.

*진행자 힌트.* 참인 반복문 걸음을 한 번 취하면 잔여 명령은 순차 합성이 된다. 다음 규칙을 고르기 전에 가장 왼쪽 명령을 살핀다.

# 해답과 더 읽을거리
%%%
tag := "ch05-s6"
number := false
%%%

*5.1.* 조건문은 $`\left\langle {\mathsf{skip},\sigma} \right\rangle`로 한 걸음 나아가는 반면, skip은 이미 길이 0의 경로로 종료한다. 두 경우의 최종 상태는 모두 $`\sigma`이다.

*5.2.* 양의 길이의 경로에는 첫 간선이 있다. 정의 5.1의 어떤 결론도 skip으로 시작하지 않는다. 0 간선 경로는 여전히 반사성을 증명한다.

*5.3.* $`\sigma_i`를 $`\sigma_i(x) = i`이고 그 밖에서는 초기 상태와 일치하는 상태로 정의한다. 본체를 $`a`, 반복문을 $`W`라 하면 세 구성은 $`\left\langle {W,\sigma_i} \right\rangle`, $`\left\langle {a\ \text{;}\ W,\sigma_i} \right\rangle`, $`\left\langle {\mathsf{skip}\text{;}\ W,\sigma_{i + 1}} \right\rangle`이다. skip을 버리면 $`\left\langle {W,\sigma_{i + 1}} \right\rangle`로 돌아간다. 이 간선들이 모든 인덱스에서 증인을 정당화한다.

*5.4.* skip 버리기 공리가 $`\langle\mathsf{skip};c,\tau\rangle\to\langle c,\tau\rangle`을 준다. 이것을 올리기 선 위에 놓는다. 그 아래에 $`\langle(\mathsf{skip};c);d,\tau\rangle\to\langle c;d,\tau\rangle`을 쓴다. 이 두 번의 규칙 적용이 전체 명령의 한 걸음을 정당화한다. 상태는 $`\tau`로 그대로이다.

*5.5.* 0걸음 규칙으로 $`p_3\to^*p_3`에서 시작한다. $`p_2`, $`p_1`, $`p_0`에서 시작하는 간선을 이 순서로 앞에 붙인다. 보조정리 5.3은 $`p_3`의 꼬리에 대해 길이 0에서 시작하여 걸음 규칙을 적용할 때마다 1을 더하므로, 길이 1, 2, 마지막으로 3이 나온다.

*5.6.* 버리기는 $`c=\mathsf{skip}`을 요구하고 올리기는 $`c`의 한 걸음을 요구한다. skip에서 시작하는 걸음은 없으므로 두 규칙은 경쟁할 수 없다. 둘 다 버리면 각각 $`\langle d,\sigma\rangle`에 이른다. 둘 다 올리면 귀납가정이 두 왼쪽 잔여 명령과 그 상태를 식별한다. 두 결론이 같은 접미 $`d`를 붙이므로 전체 구성이 일치한다.

*추가 문제.* 임의의 초기 상태 `σ`에서 첫 간선은 대입의 걸음을 올려 `⟨skip; abort, σ[x ↦ 1]⟩`에 이른다. 다음 간선은 맨 앞의 skip을 버려 `⟨abort, σ[x ↦ 1]⟩`에 이른다. 이 경로는 극대이며, 더 이상 간선으로 연장할 수 없다는 뜻이다. 특히 마지막 상태는 잘 정의되지만 잔여 명령은 지정된 성공적 최종 명령과 다르다. 극대 유한 경로의 마지막 상태만 기록하면 이 결과를 성공적 반환으로 착각하게 된다.

진행 보조정리는 이미 `⟨abort,σ⟩`에서 성립하지 않는다. 그것은 skip도 아니고 한 걸음 나아갈 수도 없다. 제시한 시작 구성에서 시작하는 무한 경로는 없다. 처음 두 간선은 강제되고 셋째 간선은 불가능하다. 따라서 확장된 전이 체계에서 skip에 도달하지 못하는 것은 유한한 막힌 실행과 양립한다. 한 가지 대안 설계는 abort를 지정된 예외적 결과로 삼는 것이다. 그 설계는 성공적 종료와 예외적 종료의 별도 정의와, 이에 대응하는 진행의 재정식화를 요구한다.


*더 읽을거리 · 종료와 발산.* [보조정리 5.6](chapter-05/index.html#ch05-progress)에 의해 각 IMP 구성은 후속자가 많아야 하나이다.

결정적 IMP에서는 두 관찰 사이의 연결을 강화할 수 있다. 주어진 구성에서 skip으로 가는 유한 경로가 없다고 하자. 그 명령은 skip일 수 없다. 길이 0의 경로로 충분할 것이기 때문이다. 진행은 그 다음 구성을 제공한다. 후속자에서 skip으로 가는 유한 경로가 있다면 선택한 간선을 거슬러 확장하여 처음 구성에서의 경로를 얻을 것이다. 따라서 같은 부재 성질이 후속자에서도 성립한다. 이 논증을 반복하면 각 자연수 인덱스의 구성이 정의된다. 후속자의 유일성은 결과 무한 열이 대안들 사이의 어떤 선택에도 의존하지 않게 한다.

반대 방향에서는 무한 열과 skip으로 가는 유한 경로가 같은 구성에서 시작한다고 가정한다. 유한 길이에 대한 귀납법으로, 두 실행이 끝점까지 모든 위치에서 일치함을 보인다. 시작이 일치하고 결정성이 다음 구성들을 식별한다. 그러면 무한 열은 그 다음 인덱스에서 skip의 한 걸음을 취해야 하며, 이는 규칙에 어긋난다. 이 특정한 배제는 결정성을 쓴다. 비결정적 언어에서는 무한 경로의 존재가 같은 입력에서의 다른 종료하는 실행과 공존할 수 있다.

예 5.7의 두 걸음 순환은 끝점이 같다고 해서 경로의 길이를 알 수 없음도 보여 준다. 0걸음 경로와 간선이 두 개인 경로는 모두 $`p`에서 $`p`로 간다. 비어 있지 않은 경로를 요구하려면 첫 간선을 요구한다. 어떤 의미론은 가드를 검사하기 전에 반복문을 조건문으로 펼친다. 그 규약은 간선의 수를 바꾼다. 여기서의 계산은 정의 5.1을 쓴다.

전이 규칙의 비교는 Reynolds, §6.2를 보라. [Reynolds, chapter 6](https://www.cs.cmu.edu/~jcr/tpl-toc.html)

# 출처와 형식화
%%%
tag := "ch05-notes"
number := false
%%%

여섯 전이 규칙과 진행 명제는 Leroy의 IMP에서 가져왔다. _Concrete Semantics_에서 구성이 후속자를 갖지 않는 것은 그 명령이 skip일 때뿐이다. [출처와 증명 참고문헌](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 5.3.* 이 책에서 정식화했다. Lean으로 검사됨 ([`finiteIffLength`](lean/Paths.html#finiteIffLength) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
* *보조정리 5.5.* 출처: Leroy의 IMP, 명령의 진행. CS 보조정리 7.17에 대응한다. Lean으로 검사됨 ([`progress`](lean/Paths.html#progress) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
* *보조정리 5.6.* 이 책에서 정식화했다. 종이 증명만 있음 ([§5.3](chapter-05/index.html#ch05-progress)).
* *예 5.7.* 이 책에서 정식화했다. Lean으로 검사됨 ([`skipLoopInfinite`](lean/Paths.html#skipLoopInfinite) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
