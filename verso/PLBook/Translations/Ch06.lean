-- English SHA-256: 3eed0b89ef7608d406b5a198ccdc19c658673b03204874c19a96e1d7e1539b9e
-- Terminology SHA-256: e533eb1927614136fae6514e163f239efd82cf7deba266abaa2749000567cdb9
import PLBook.Disclosure
import PLBook.IMP.Equivalence

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "프로그램 동치와 합동성" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

:::chapterGuide
*이 장에서.* 1부 · 운영적 의미론(큰걸음). 표시적 의미론을 다루는 장들([7–9장](chapter-07/index.html)) 직전의 마지막 운영적 의미론 장이다.

*5장의 한계.* [5장](chapter-05/index.html)에서는 큰걸음 트리와 작은걸음 경로가 _한 명령_의 종료하는 실행을 똑같이 기술함을 보였다. 하지만 서로 _다른_ 두 명령을 비교하지는 않았다.

*이어지는 내용.* 루프 펼침(§6.2)은 모든 루프가 만족하는 등식이다. [7장](chapter-07/index.html)은 이런 등식의 해로 명령의 의미를 _정의_할 수 있는지 묻는다.
:::

*Lean 4* · [Equivalence.lean](lean/Equivalence.html) (8개 정리; 보조정리 6.12, 정리 6.18, 따름정리 6.19는 종이 증명)

:::keyTerms
*
  * 용어
  * 기호
  * 뜻
  * 처음 나오는 곳
*
  * [프로그램 동치](glossary/index.html#term-program-equivalence)
  * $`c\equiv d`
  * 종료 실행을 허용하는 초기·최종 상태 쌍이 같다.
  * [6장](chapter-06/index.html#ch06-s1)
*
  * [루프 펼침](glossary/index.html#term-loop-unfolding)
  * $`W, U`
  * 가드 검사 하나를 드러내고 본체 뒤에 원래 루프를 둔다.
  * [6장](chapter-06/index.html#ch06-s2)
*
  * [명령 문맥](glossary/index.html#term-command-context)
  * $`C[\ ]`
  * 명령 자리에 구멍 하나가 있는 구문이다.
  * [6장](chapter-06/index.html#ch06-s4)
*
  * [합동](glossary/index.html#term-congruence)
  * —
  * 문맥에서 동치인 명령으로 바꾸어도 동치가 유지된다.
  * [6장](chapter-06/index.html#ch06-s4)
*
  * [관찰](glossary/index.html#term-observation)
  * —
  * 프로그램을 비교할 때 살펴보는 실행의 성질이다.
  * [6장](chapter-06/index.html#ch06-s1)
:::

# 두 프로그램은 언제 같은가?
%%%
tag := "ch06-s1"
%%%

컴파일러는 `while b do c`를 `if b then (c; while b do c) else skip`으로 바꿀 수 있다. 새 명령은 먼저 가드를 검사한다. 가드가 참이면 본체를 한 번 실행한 뒤 원래 루프를 실행하고, 거짓이면 `skip`을 실행한다. 구문 트리는 더 커지고 유도에 쓰이는 규칙도 달라진다. 이렇게 바꾸어도 될까?

최적화 패스, 리팩터링 도구, 컴파일러 정확성 정리는 모두 _두 프로그램은 언제 같은가?_라는 물음에 대한 답에 기대고 있다. 이 물음은 책 전체에 걸쳐 되풀이된다. 답은 언제나 두 요소로 이루어진다. 하나는 실행에서 무엇을 보는지 정하는 *관찰*이고, 다른 하나는 어떤 초기 상태에서 그리고 어떤 주변 프로그램 안에서 보는지 정하는 _양화_이다.

*표 6.A (책 전체에 걸친 이 물음).*

:::table +header
*
  * 위치
  * 비교하는 프로그램
  * 관찰
  * 양화 범위
*
  * 이 장 (정의 6.2)
  * IMP 명령 두 개
  * 종료하는 각 실행의 최종 상태 전체
  * 모든 초기 상태
*
  * 죽은 대입 제거 ([부록 A.7](appendix-a7/index.html))
  * 명령과 그 최적화 결과
  * 지정한 이름 집합의 값
  * 계산된 이름 집합 위에서 일치하는 초기 상태
*
  * 표현 독립성 ([31장](chapter-31/index.html))
  * 추상 타입의 두 구현
  * 클라이언트가 돌려주는 수
  * 타입이 맞는 모든 클라이언트
*
  * 문맥 동치 ([37장](chapter-37/index.html))
  * PCF 항 두 개
  * 수 또는 진릿값
  * 기저 타입의 모든 닫는 문맥
:::

[5장](chapter-05/index.html)은 한 명령의 실행을 두 방식, 곧 트리와 경로로 기술하여 비교했고 둘이 같은 초기–최종 상태 쌍을 준다는 것을 확인했다. 이제 이 쌍들을 이용해 서로 다른 명령을 비교한다.

*예 6.1 (덮어쓰이는 대입).* $`x`와 $`y`를 서로 다른 이름이라 하고 `x := 0; x := y + 1`과 `x := y + 1`을 비교하자. 상태 $`\sigma`를 하나 고정한다. 첫 명령에서는 순차 합성 규칙이 중간 상태 $`\sigma_1=\sigma[x\mapsto 0]`을 거친다. $`x\neq y`이므로 $`\sigma_1(y)=\sigma(y)`이고 따라서 두 번째 대입은 $`\sigma(y)+1`을 쓴다. 첫 명령은 $`\sigma_1[x\mapsto\sigma(y)+1]`에서, 둘째 명령은 $`\sigma[x\mapsto\sigma(y)+1]`에서 끝난다. 두 상태 모두 $`x`에서 $`\sigma(y)+1`, 다른 모든 이름 $`z`에서 $`\sigma(z)`를 가지므로 서로 같다. 다만 $`\sigma_1`을 거치는 것은 첫 명령뿐이다.

`y + 1`을 `x + 1`로 바꾸면 이 일치는 깨진다. $`\sigma(x)=4`인 상태에서 시작하면 `x := 0; x := x + 1`은 $`x`에 1을 남기고 끝나지만 `x := x + 1`은 5를 남긴다. 이번에는 두 번째 대입이 첫 대입이 쓴 값을 읽기 때문이다.

*정의 6.2 (프로그램 동치).* 명령 $`c`에 대하여

$$`\mathrm{Exec}(c)=\{(\sigma,\sigma')\in\Sigma\times\Sigma\mid\sigma\vdash c\Downarrow\sigma'\}.`

로 둔다. $`\mathrm{Exec}(c)=\mathrm{Exec}(d)`이면 명령 $`c`와 $`d`는 _동치_라 하고 $`c\equiv d`로 쓴다. 풀어 쓰면 다음과 같다.

$$`c\equiv d\iff\forall\sigma,\sigma'\in\Sigma,\ \bigl(\sigma\vdash c\Downarrow\sigma'\iff\sigma\vdash d\Downarrow\sigma'\bigr).`

관계 $`\equiv`가 *프로그램 동치*이다. 집합의 상등이 반사적·대칭적·추이적이므로 이 관계도 그렇다. [3장 따름정리 3.9](chapter-03/index.html#ch03-s3)에 따르면 $`\mathrm{Exec}(c)`는 어떤 부분 함수의 그래프이다.

*관찰.* *관찰*이란 동치 개념이 실행에서 비교하는 대상을 말한다. 정의 6.2는 종료하는 각 실행의 최종 상태 전체를 관찰한다. 위의 $`\sigma_1` 같은 중간 상태, 유도의 모양, 걸음 수는 관찰하지 않는다. 종료하는 실행이 없는 초기 상태는 쌍을 하나도 내놓지 않는다. [3장 정리 3.7](chapter-03/index.html#ch03-s2)에 의해 각 $`\sigma`는 $`\mathrm{Exec}(c)`에서 많아야 한 쌍의 첫 성분이다. 그러므로 $`c\equiv d`의 뜻은 각 $`\sigma`에서 두 명령이 모두 종료하지 않거나 모두 종료하면서 같은 최종 상태에 이른다는 것이다.

*예 6.3 ($`x := x + 0\equiv\mathsf{skip}`).* 결론의 뿌리에 대입이 오는 규칙은 대입 규칙 하나뿐이므로 $`\sigma`에서 시작한 `x := x + 0`의 실행은 모두 $`\sigma[x\mapsto\sigma(x)+0]=\sigma`에서 끝난다. skip의 유일한 규칙도 $`\sigma`에서 끝난다. 두 쌍의 집합은 모두 $`\{(\sigma,\sigma)\mid\sigma\in\Sigma\}`이다. [A.6](imp-card/index.html#imp-a6)의 전이에서는 대입이 한 걸음, skip이 0걸음을 쓰지만 정의 6.2는 이 차이를 관찰하지 않는다.

*동치와 정제.* 정의 6.2의 상등은 양쪽 포함을 모두 요구한다. *정제*는 한쪽만 요구한다. 구현의 모든 행동이 명세에서 허용되어야 한다는 것이다. 이때는 무엇을 행동으로 칠지, 그리고 어느 프로그램이 그 행동을 내놓는지를 밝혀야 한다. 예를 들어 컴파일된 명령의 정확성 정리([부록 A.3 정리 A.3.2](appendix-a3/index.html#app-a3-s2))는 원시 프로그램의 종료하는 실행에서 출발해 목적 코드의 실행을 구성하며 그 방향과 관찰이 정리 진술의 일부이다.

# 루프 펼침
%%%
tag := "ch06-s2"
%%%

*정의 6.4 (루프 펼침).* 가드 $`b`와 명령 $`c`를 고정하고

$$`W=\mathsf{while}\ b\ \mathsf{do}\ c,\qquad U=\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}.`

로 쓴다. $`U`를 $`W`의 _펼침_이라 하고 $`W`를 $`U`로 고쳐 쓰는 것을 *루프 펼침*이라 한다. $`U` 안의 $`W`는 고정된 바로 그 루프이며 $`U`는 재귀적으로 정의된 것이 아니다.

직관은 두 루프 규칙을 그대로 따른다. $`B(b,\sigma)=\mathsf{true}`이면 $`U`는 반복 규칙처럼 $`c`를 실행한 뒤 $`W`를 실행한다. $`B(b,\sigma)=\mathsf{false}`이면 $`U`는 탈출 규칙처럼 skip을 실행하여 $`\sigma`에 머문다.

*예 6.5 (한 번의 반복, 두 개의 트리).* [2장(§2.4)](chapter-02/index.html#ch02-s4)의 루프를 쓰자. $`b`는 `x < 1`, $`c`는 `x := x + 1`, $`\sigma(x)=0`이다. $`\sigma_1=\sigma[x\mapsto1]`로 두면 가드는 $`\sigma`에서 참, $`\sigma_1`에서 거짓이다. $`W`에 대한 유도는 반복 규칙으로 끝난다.

$$`\frac{B(x<1,\sigma)=\mathsf{true}\qquad\dfrac{}{\sigma\vdash x:=x+1\Downarrow\sigma_1}\qquad\dfrac{B(x<1,\sigma_1)=\mathsf{false}}{\sigma_1\vdash W\Downarrow\sigma_1}}{\sigma\vdash W\Downarrow\sigma_1}`

같은 두 부분 유도를 순차 합성 규칙으로 잇는다. 이어서 참인 가드에 대한 파생 규칙을 적용하면 $`U`의 유도를 얻는다.

$$`\frac{B(x<1,\sigma)=\mathsf{true}\qquad\dfrac{\dfrac{}{\sigma\vdash x:=x+1\Downarrow\sigma_1}\qquad\dfrac{B(x<1,\sigma_1)=\mathsf{false}}{\sigma_1\vdash W\Downarrow\sigma_1}}{\sigma\vdash(x:=x+1;W)\Downarrow\sigma_1}}{\sigma\vdash U\Downarrow\sigma_1}`

잎은 같고 잇는 규칙만 다르다. $`\sigma_1\vdash W\Downarrow\sigma_1`의 부분 유도는 두 트리에 그대로 들어 있다. 일반적인 증명도 이와 같은 재배열을 한다.

거짓 분기도 확인하자. 예 6.5에서 $`x=1`로 시작하면 $`W`는 바로 끝나고 $`U`는 skip 분기를 택한다. 가드가 항상 참이고 본체가 skip이면 펼친 명령의 참 분기에도 원래의 발산 루프가 남는다. 그 분기를 skip 한 번으로 바꾸면 종료 실행이 새로 생긴다.

$`U`에 대해 [2장 보조정리 2.4](chapter-02/index.html#ch02-s2)의 조건문 파생 규칙은 다음과 같다.

$$`\frac{B(b,\sigma)=\mathsf{true}\quad\sigma\vdash(c;W)\Downarrow\sigma'}{\sigma\vdash U\Downarrow\sigma'}\qquad\frac{B(b,\sigma)=\mathsf{false}\quad\sigma\vdash\mathsf{skip}\Downarrow\sigma'}{\sigma\vdash U\Downarrow\sigma'}`

*보조정리 6.6 (역전 사실).* 모든 $`\sigma,\sigma'`에 대하여 다음이 성립한다.

1. $`\sigma\vdash W\Downarrow\sigma'`의 유도는 탈출 규칙 또는 반복 규칙으로 끝난다.
2. $`\sigma\vdash U\Downarrow\sigma'`의 유도는 조건문 규칙으로 끝나며 그 전제는 $`\sigma\vdash k\Downarrow\sigma'`를 유도한다. 여기서 $`B(b,\sigma)=\mathsf{true}`이면 $`k`는 $`c;W`이고 그렇지 않으면 skip이다.
3. $`\sigma\vdash(c;W)\Downarrow\sigma'`이면 $`\sigma\vdash c\Downarrow\sigma_1`이고 $`\sigma_1\vdash W\Downarrow\sigma'`인 $`\sigma_1`이 있다.
4. $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`이면 $`\sigma'=\sigma`이다.

*증명.* 1, 2, 4는 역전([3장 보조정리 3.3](chapter-03/index.html#ch03-inversion))이다. 결론의 뿌리에 루프, 조건문, skip이 오는 규칙은 나열한 것뿐이다. 3은 [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)이다. $`\square`

*정리 6.7 (루프 펼침).* 모든 가드 $`b`, 명령 $`c`, 상태 $`\sigma,\sigma'`에 대하여

$$`\sigma\vdash W\Downarrow\sigma'\iff\sigma\vdash U\Downarrow\sigma'.`

따라서 $`W\equiv U`이다.

*증명 전략.* 각 방향에서 주어진 유도의 마지막 규칙을 역전하고 그 전제들을 다른 규칙 아래에 다시 놓는다. 귀납법은 필요 없다. 루프 전제는 새 트리로 _옮겨질_ 뿐 _변환되지_ 않기 때문이다. 변환이 필요할 때 무엇이 달라지는지는 §6.4에서 본다.

*증명.* “$`D`가 $`J`의 유도이다”를 $`D:J`로 쓴다.

*정방향, 반복 경우.* $`D:\sigma\vdash W\Downarrow\sigma'`가 반복 규칙으로 끝난다고 하자.

1. 그 전제에서 $`B(b,\sigma)=\mathsf{true}`, 상태 $`\sigma_1`, $`D_1:\sigma\vdash c\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash W\Downarrow\sigma'`를 얻는다.
2. $`D_1`과 $`D_2`에 순차 합성 규칙을 적용하면 $`\sigma\vdash(c;W)\Downarrow\sigma'`이다.
3. 참인 가드에 대한 파생 규칙으로 $`\sigma\vdash U\Downarrow\sigma'`를 얻는다.

*정방향, 탈출 경우.* $`D`가 탈출 규칙으로 끝난다고 하자.

1. 그 측면 조건과 결론에서 $`B(b,\sigma)=\mathsf{false}`와 $`\sigma'=\sigma`를 얻는다.
2. skip 규칙으로 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`를 얻는다.
3. 거짓인 가드에 대한 파생 규칙으로 $`\sigma\vdash U\Downarrow\sigma'`를 얻는다.

보조정리 6.6(1)에 의해 다른 경우는 없다.

*역방향.* $`E:\sigma\vdash U\Downarrow\sigma'`라 하자.

1. 보조정리 6.6(2)에 의해 $`E`에는 전제 $`\sigma\vdash k\Downarrow\sigma'`가 있고 $`k`는 $`B(b,\sigma)`로 선택된다.
2. $`B(b,\sigma)=\mathsf{true}`이면 $`k=c;W`이고, 보조정리 6.6(3)에 의해 $`\sigma\vdash c\Downarrow\sigma_1`이고 $`\sigma_1\vdash W\Downarrow\sigma'`인 $`\sigma_1`이 있다.
3. 이 두 판단과 $`B(b,\sigma)=\mathsf{true}`는 반복 규칙의 전제이므로 $`\sigma\vdash W\Downarrow\sigma'`이다.
4. $`B(b,\sigma)=\mathsf{false}`이면 $`k=\mathsf{skip}`이고, 보조정리 6.6(4)에 의해 $`\sigma'=\sigma`이며 탈출 규칙으로 $`\sigma\vdash W\Downarrow\sigma'`를 얻는다.

두 방향이 모든 $`\sigma,\sigma'`에서 성립하므로 $`\mathrm{Exec}(W)=\mathrm{Exec}(U)`이다. $`\square`

:::disclosure
Lean 4 형식화 · loopUnfolding

```signature
theorem PLBook.IMP.loopUnfolding (b : PLBook.IMP.bexp) (c : PLBook.IMP.com)
    (s t : PLBook.IMP.store) :
    PLBook.IMP.cexec s (.WHILE b c) t ↔
      PLBook.IMP.cexec s (.IFTHENELSE b (.SEQ c (.WHILE b c)) .SKIP) t
```

정방향은 `cases run`으로 분기해 `ifFalse`와 `ifTrue`를 적용하고, 역방향은 조건문을 역전한 뒤 `beval s b`에 대한 경우 나누기와 `sequenceExecution`으로 닫는다. [Equivalence.lean에서 전체 증명 보기](lean/Equivalence.html#loopUnfolding)
:::

*범위.* 이 정리에는 종료 가정이 없다. $`b`를 참, $`c`를 skip으로 잡아 보자. [2장(§2.4)](chapter-02/index.html#ch02-s4)에 따르면 $`W`에는 종료하는 실행이 없고 역방향에 의해 $`U`에도 없다. 두 쌍의 집합이 모두 공집합이므로 같다. 펼침에서 루프를 빠뜨려서는 안 된다. $`c;W`를 $`c`로만 바꾸면 $`W`와 동치가 아닌 명령이 된다(연습문제 6.2). [3장](chapter-03/index.html#ch03-s2)의 결정성 증명에서 반복 경우와 비교해 보라. 거기서는 루프 전제를 두 번째 유도와 비교해야 했으므로 귀납가정이 필요했다.

*예 6.8 (작은걸음 관점).* [A.6](imp-card/index.html#imp-a6)의 전이에서 $`B(b,\sigma)=\mathsf{true}`이면 $`\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle`이고 조건문 걸음에 의해 $`\langle U,\sigma\rangle\to\langle c;W,\sigma\rangle`이다. 가드가 거짓이면 둘 다 $`\langle\mathsf{skip},\sigma\rangle`로 간다. 역전에 의해 각 구성에는 바로 이 전이 하나만 있고 $`W`도 $`U`도 skip이 아니다. 그러므로 둘 중 어느 쪽에서든 $`\langle\mathsf{skip},\sigma'\rangle`로 가는 유한 경로는 그 전이로 시작해 같은 구성에서 이어진다. 따라서 $`\langle W,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`와 $`\langle U,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`는 정확히 동시에 성립하고 경로의 길이도 같다. [5장 정리 5.8](chapter-05/index.html#ch05-s3)을 쓰면 이것이 정리 6.7의 두 번째 증명이 된다. 작은걸음 루프 규칙 자체가 한 번의 루프 펼침이다. 반면 예 6.3은 경로 길이가 다른 두 명령을 잇는다. 경로 길이는 관찰되지 않는다.

# 뒤에 오는 명령 앞에서의 교체
%%%
tag := "ch06-s3"
%%%

펼친 루프는 대개 더 큰 프로그램 안에 놓인다. 예 6.5의 루프 뒤에 $`y\neq x`인 `y := x`가 온다고 하자. $`\sigma(x)=0`에서 루프는 $`\sigma_1`에서 끝나고 뒤의 명령은 $`\sigma_1[y\mapsto1]`에서 끝난다. 정리 6.7에 의해 $`U`도 $`\sigma_1`에서 끝나므로 같은 뒷부분 유도가 `U; y := x`의 실행을 완성한다.

*보조정리 6.9 (뒤에 오는 명령 앞에서의 교체).* 모든 명령 $`c,d,a`에 대하여 $`c\equiv d`이면 $`(c;a)\equiv(d;a)`이다.

*증명.*

1. $`\sigma\vdash(c;a)\Downarrow\sigma'`인 $`\sigma,\sigma'`를 고정한다.
2. [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)에 의해 $`\sigma\vdash c\Downarrow\sigma_1`이고 $`\sigma_1\vdash a\Downarrow\sigma'`인 $`\sigma_1`이 있다.
3. $`c\equiv d`이므로 $`\sigma\vdash d\Downarrow\sigma_1`이다.
4. 순차 합성 규칙으로 $`\sigma\vdash(d;a)\Downarrow\sigma'`를 얻는다.
5. 역방향은 $`c,d`를 바꾸어 같은 논증을 하면 된다($`\equiv`는 대칭적이다). $`\square`

:::disclosure
Lean 4 형식화 · equivalentBeforeSuffix

```signature
theorem PLBook.IMP.equivalentBeforeSuffix (c d a : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c d) :
    PLBook.IMP.Equivalent (.SEQ c a) (.SEQ d a)
```

`sequenceExecution`으로 순차 합성의 실행을 풀어낸 뒤 `eq`로 왼쪽 명령의 실행 관계를 고쳐 쓴다. [Equivalence.lean에서 전체 증명 보기](lean/Equivalence.html#equivalentBeforeSuffix)
:::

정리 6.7과 합치면 모든 $`a`에 대해 $`(W;a)\equiv(U;a)`이다.

*왜 상태 전체를 관찰하는가.* 3단계는 중간 상태 $`\sigma_1` 전체를 뒤의 명령에 넘긴다. 만약 한 이름 $`x`의 최종값만 관찰한다고 하자. $`y\neq x`일 때 `y := 1`과 `y := 2`는 둘 다 $`x`를 바꾸지 않으므로 동치로 취급된다. 그러나 뒤에 `x := y`를 붙이면 둘이 구별된다. 이런 약한 관찰 아래에서는 보조정리 6.9가 성립하지 않는다. 죽은 대입 제거([부록 A.7](appendix-a7/index.html))는 지정한 이름 집합만 관찰하는 대신, 계산된 이름 집합 위에서 일치하는 상태들로부터의 실행을 비교하여 이를 보완한다.

# 합동성: 어느 위치에서든 교체하기
%%%
tag := "ch06-s4"
%%%

보조정리 6.9는 한 위치, 곧 세미콜론 왼쪽에서만 명령을 교체한다. 최적화기는 어디서든, 예컨대 루프 본체 안에서도 고쳐 쓴다. 다음 명령을 보자.

$$`\mathsf{while}\ x<10\ \mathsf{do}\ (y:=y+0;\ x:=x+1).`

예 6.3에 따르면 $`y:=y+0\equiv\mathsf{skip}`이다. 이것을 루프 본체 안에서 바꾸어도 될까? 일반 원리가 필요하다. _부분 명령을 동치인 명령으로 바꾸면 전체도 동치인 명령이 된다._

:::annotatedFormula
*명령 구멍 채우기*

$$`C=\square;\,d\qquad C[c]=c;\,d`

* $`\square`는 명령을 넣을 자리 하나를 표시한다.
* $`d`는 문맥이 정한다. 구멍을 채운 뒤에도 세미콜론 오른쪽에 남는다.
* $`C[c]`는 완성된 명령이다. 동치인 명령 $`c'`을 넣으면 합동에 의해 $`C[c]\equiv C[c']`이 성립한다.
:::

*정의 6.10 (명령 문맥).* *명령 문맥*은 다음 문법으로 주어진다.

$$`C::=\square\mid C;d\mid d;C\mid\mathsf{if}\ b\ \mathsf{then}\ C\ \mathsf{else}\ d\mid\mathsf{if}\ b\ \mathsf{then}\ d\ \mathsf{else}\ C\mid\mathsf{while}\ b\ \mathsf{do}\ C`

여기서 $`d`는 명령, $`b`는 가드를 나타낸다. 각 문맥에는 구멍 $`\square`이 정확히 하나 있다. $`C[c]`는 구멍에 $`c`를 넣어 얻은 명령이다. 위의 예에서는 $`C=\mathsf{while}\ x<10\ \mathsf{do}\ (\square;\ x:=x+1)`이고 $`C[y:=y+0]`과 $`C[\mathsf{skip}]`을 비교한다.

*정의 6.11 (합동).* 명령 위의 동치 관계 $`R`가 다음 조건을 만족하면 *합동*이라 한다. $`c\mathrel{R}c'`이면 모든 명령 $`d`와 가드 $`b`에 대하여

$$`(c;d)\mathrel{R}(c';d),\quad(d;c)\mathrel{R}(d;c'),\quad(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)\mathrel{R}(\mathsf{if}\ b\ \mathsf{then}\ c'\ \mathsf{else}\ d),`

$$`(\mathsf{if}\ b\ \mathsf{then}\ d\ \mathsf{else}\ c)\mathrel{R}(\mathsf{if}\ b\ \mathsf{then}\ d\ \mathsf{else}\ c'),\quad(\mathsf{while}\ b\ \mathsf{do}\ c)\mathrel{R}(\mathsf{while}\ b\ \mathsf{do}\ c').`

*보조정리 6.12 (한 겹이면 충분하다).* $`R`가 합동이고 $`c\mathrel{R}c'`이면 모든 문맥 $`C`에 대하여 $`C[c]\mathrel{R}C[c']`이다.

*증명 전략.* 문맥은 유한한 구문 트리이고 정의 6.10의 각 생성 규칙은 한 겹을 덧붙이며 그 한 겹은 정의 6.11이 처리한다. 그래서 $`C`에 대한 구조적 귀납법을 쓴다.

*증명.*

1. $`C=\square`이면 $`C[c]=c\mathrel{R}c'=C[c']`이다.
2. $`C=C_1;d`이면 귀납가정에서 $`C_1[c]\mathrel{R}C_1[c']`이고 정의 6.11의 첫 조항으로 $`(C_1[c];d)\mathrel{R}(C_1[c'];d)`를 얻는다.
3. 나머지 네 생성 규칙도 각각 해당 조항으로 같은 방식으로 처리한다. $`\square`

따라서 $`\equiv`가 합동임을 보이려면 한 겹짜리 사실 다섯 개가 필요하다. 보조정리 6.9가 첫째이고 두 개는 금방 증명된다.

*보조정리 6.13 (앞에 오는 명령 뒤에서의 교체).* $`c\equiv d`이면 $`(a;c)\equiv(a;d)`이다.

*증명.*

1. $`\sigma\vdash(a;c)\Downarrow\sigma'`라 하자. [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)에 의해 $`\sigma\vdash a\Downarrow\sigma_1`이고 $`\sigma_1\vdash c\Downarrow\sigma'`인 $`\sigma_1`이 있다.
2. $`c\equiv d`이므로 $`\sigma_1\vdash d\Downarrow\sigma'`이다.
3. 순차 합성 규칙으로 $`\sigma\vdash(a;d)\Downarrow\sigma'`를 얻는다. 역방향은 $`c,d`를 바꾸면 된다. $`\square`

:::disclosure
Lean 4 형식화 · equivalentAfterPrefix

```signature
theorem PLBook.IMP.equivalentAfterPrefix (a c d : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c d) :
    PLBook.IMP.Equivalent (.SEQ a c) (.SEQ a d)
```

`sequenceExecution`으로 순차 합성의 실행을 역전한 뒤 중간 저장소에서 `eq`로 두 번째 부분 유도를 옮긴다. [Equivalence.lean에서 전체 증명 보기](lean/Equivalence.html#equivalentAfterPrefix)
:::

*보조정리 6.14 (가지 안에서의 교체).* $`c\equiv c'`이면 $`(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)\equiv(\mathsf{if}\ b\ \mathsf{then}\ c'\ \mathsf{else}\ d)`이고, else 가지에 대해서도 마찬가지이다.

*증명.*

1. 조건문 규칙을 역전하면 $`\sigma\vdash(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)\Downarrow\sigma'`는 $`\sigma\vdash k\Downarrow\sigma'`와 정확히 동치이다. 여기서 $`B(b,\sigma)=\mathsf{true}`이면 $`k`는 $`c`, 그렇지 않으면 $`d`이다.
2. 가드가 참이면 $`c\equiv c'`에 의해 $`\sigma\vdash c\Downarrow\sigma'\iff\sigma\vdash c'\Downarrow\sigma'`이다. 거짓이면 양쪽 모두 같은 $`d`를 선택한다.
3. 어느 경우든 조건문 규칙으로 다른 쪽 명령의 판단을 얻는다. else 가지도 대칭적이다. $`\square`

:::disclosure
Lean 4 형식화 · equivalentInThen, equivalentInElse

```signature
theorem PLBook.IMP.equivalentInThen (b : PLBook.IMP.bexp) (c c' d : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c c') :
    PLBook.IMP.Equivalent (.IFTHENELSE b c d) (.IFTHENELSE b c' d)
```

```signature
theorem PLBook.IMP.equivalentInElse (b : PLBook.IMP.bexp) (c d d' : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent d d') :
    PLBook.IMP.Equivalent (.IFTHENELSE b c d) (.IFTHENELSE b c d')
```

각 보조정리는 `cexec_ifthenelse`를 역전한 뒤 `beval s b`의 값으로 경우를 나눈다. 해당하는 가지만 `eq`로 옮기고 다른 가지는 그대로 둔다. [equivalentInThen](lean/Equivalence.html#equivalentInThen) · [equivalentInElse](lean/Equivalence.html#equivalentInElse)
:::

*정리 6.15 (루프 본체 안에서의 교체).* $`c\equiv c'`, $`W=\mathsf{while}\ b\ \mathsf{do}\ c`, $`W'=\mathsf{while}\ b\ \mathsf{do}\ c'`이라 하자. 그러면 $`W\equiv W'`이다.

*경우 나누기만으로는 부족한 이유.* 정리 6.7의 전략대로 $`D:\sigma\vdash W\Downarrow\sigma'`의 마지막 규칙을 역전해 보자. 반복 경우의 전제는 $`D_1:\sigma\vdash c\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`이다. 가정 $`c\equiv c'`으로 $`D_1`은 변환할 수 있다. 그러나 $`D_2`는 다시 $`W`에 대한 판단인데 우리에게 필요한 것은 $`W'`에 대한 판단이다. 곧 $`D_2`를 변환하는 일은 처음의 문제 그 자체이다. 루프는 본체를 몇 번이든 실행할 수 있으므로 정해진 횟수의 경우 나누기로는 끝나지 않는다. 명령에 대한 구조적 귀납법도 소용없다. 결론과 전제 $`D_2`가 _같은_ 명령 $`W`를 언급하기 때문이다. 줄어드는 것은 유도이다. $`D_2`의 높이는 $`D`보다 작다. 그래서 유도에 대한 귀납법([3장 보조정리 3.5](chapter-03/index.html#ch03-s1))을 다음 귀납 성질로 사용한다.

$$`P(D)\ :=\ \sigma\vdash W'\Downarrow\sigma'\qquad\text{for }D:\sigma\vdash W\Downarrow\sigma'.`

*증명.* $`D`의 높이에 대한 귀납법으로 증명한다.

*탈출 경우.* $`D`가 탈출 규칙으로 끝난다고 하자.

1. 그러면 $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이다.
2. $`W'`의 탈출 규칙은 같은 가드 $`b`를 쓰므로 $`\sigma\vdash W'\Downarrow\sigma`를 준다.

*반복 경우.* $`D`가 반복 규칙으로 끝난다고 하자.

1. 그 전제는 $`B(b,\sigma)=\mathsf{true}`, $`D_1:\sigma\vdash c\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash W\Downarrow\sigma'`이다.
2. $`D_1`과 $`c\equiv c'`에서 $`\sigma\vdash c'\Downarrow\sigma_1`을 얻는다.
3. $`D_2`의 높이가 $`D`보다 작으므로 귀납가정 $`P(D_2)`에서 $`\sigma_1\vdash W'\Downarrow\sigma'`를 얻는다.
4. $`B(b,\sigma)=\mathsf{true}`와 2–3단계에 $`W'`의 반복 규칙을 적용하면 $`\sigma\vdash W'\Downarrow\sigma'`이다.

이로써 $`\mathrm{Exec}(W)\subseteq\mathrm{Exec}(W')`이다. 대칭성에 의해 $`c'\equiv c`이므로 $`c,c'`을 바꾸어 같은 증명을 하면 역방향 포함도 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · whileBodySubset, equivalentWhileBody

```signature
theorem PLBook.IMP.whileBodySubset {b : PLBook.IMP.bexp} {c c' : PLBook.IMP.com}
    (eq : PLBook.IMP.Equivalent c c') :
    ∀ {s t : PLBook.IMP.store} {w : PLBook.IMP.com},
      PLBook.IMP.cexec s w t → w = .WHILE b c → PLBook.IMP.cexec s (.WHILE b c') t
```

```signature
theorem PLBook.IMP.equivalentWhileBody (b : PLBook.IMP.bexp) (c c' : PLBook.IMP.com)
    (eq : PLBook.IMP.Equivalent c c') :
    PLBook.IMP.Equivalent (.WHILE b c) (.WHILE b c')
```

`whileBodySubset`은 루프 명령을 `w`로 일반화한 뒤 `cexec s w t`에 대해 귀납하여 본체 전제는 `eq`로, 재귀 루프 전제는 `ih2`로 변환하며, `equivalentWhileBody`가 이를 양방향에 적용한다. [whileBodySubset](lean/Equivalence.html#whileBodySubset) · [equivalentWhileBody](lean/Equivalence.html#equivalentWhileBody)
:::

가드 검사는 양쪽에서 매번 같은 상태를 읽고 다른 것은 본체의 유도뿐이다. 정리 6.7과 달리 여기서는 루프 전제 $`D_2`가 변환되며 그 변환을 귀납가정이 맡는다.

*표 6.B (이 장의 세 가지 증명 방법).*

:::table +header
*
  * 관점
  * 정리 6.7 (펼침)
  * 보조정리 6.12 (문맥)
  * 정리 6.15 (루프 본체)
*
  * 방법
  * 마지막 규칙에 대한 경우 나누기
  * $`C`에 대한 구조적 귀납법
  * 유도에 대한 귀납법 (높이)
*
  * 줄어드는 것
  * 줄어들 필요가 없음
  * 문맥(구문)
  * 유도(실행)
*
  * 루프 전제 $`D_2`
  * 그대로 옮김
  * —
  * 귀납가정으로 $`W`에서 $`W'`로 변환
*
  * 이 방법을 쓰는 이유
  * 새 트리가 모든 전제를 재사용함
  * 문맥은 유한 트리임
  * 본체가 횟수 제한 없이 실행되고 명령은 줄어들지 않음
:::

*정리 6.16 (프로그램 동치는 합동이다).* $`\equiv`는 합동이다. 따라서 $`c\equiv c'`이면 모든 문맥 $`C`에 대하여 $`C[c]\equiv C[c']`이다.

*증명.* $`\equiv`는 동치 관계이다(§6.1). 정의 6.11의 다섯 조항은 보조정리 6.9, 보조정리 6.13, 보조정리 6.14(두 가지 모두), 정리 6.15이다. 뒤의 결론은 보조정리 6.12이다. $`\square`

:::disclosure
Lean 4 형식화 · ccontext, ccontext.plug, equivalentCongruence

```signature
theorem PLBook.IMP.equivalentCongruence (C : PLBook.IMP.ccontext) {c c' : PLBook.IMP.com}
    (eq : PLBook.IMP.Equivalent c c') :
    PLBook.IMP.Equivalent (C.plug c) (C.plug c')
```

`ccontext`가 정의 6.10의 여섯 생성 규칙 문법을 부호화하며, `C`에 대한 구조적 귀납법이 각 생성자를 `equivalentBeforeSuffix`, `equivalentAfterPrefix`, `equivalentInThen`, `equivalentInElse`, `equivalentWhileBody`로 넘겨 닫는다. [Equivalence.lean에서 전체 증명 보기](lean/Equivalence.html#equivalentCongruence)
:::

앞의 예에서는 예 6.3과 정리 6.16으로 $`C[y:=y+0]\equiv C[\mathsf{skip}]`을 얻는다.

*예 6.17 (반복된 펼침).* 정리 6.7을 $`U` 안에 있는 $`W`의 사본에 다시 적용하면 $`W\equiv U`이다. 문맥 $`\mathsf{if}\ b\ \mathsf{then}\ (c;\square)\ \mathsf{else}\ \mathsf{skip}`과 정리 6.16에서 $`U\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;U)\ \mathsf{else}\ \mathsf{skip}`이고 따라서 $`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;U)\ \mathsf{else}\ \mathsf{skip}`이다. 가드의 각 사본은 저마다의 상태에서 검사된다. 예 6.5의 루프를 $`\sigma(x)=0`에서 실행하면 첫 검사는 `x < 1`이 성립하는 $`\sigma`를 읽고 둘째 검사는 그것이 성립하지 않는 $`\sigma_1`을 읽어서 결과는 $`\sigma_1`이다. 두 검사를 모두 $`\sigma`에서 평가한다면 본체가 두 번 실행되어 $`x`에 2가 남을 것이다.

# 같음에 관한 세 가지 개념
%%%
tag := "ch06-s5"
%%%

재작성은 구문을 바꾸면서 관찰 결과를 보존할 수 있다. 관찰할 이름 $`r`을 고정하자. 각 명령 문맥의 구멍에 후보를 하나씩 넣고, 각 초기 상태에서 $`r`에 남을 수 있는 최종값의 집합을 비교한다. 큰걸음 동치는 최종 상태 전체를 비교한다. 정리 6.16에 따라 큰걸음 동치는 어느 문맥에 넣어도 유지되므로 관찰값의 집합도 같다. 역으로 $`\square;(r:=y)` 문맥들에서 관찰값이 같으면, 정리 6.18에 따라 각 이름 $`y`의 값을 $`r`을 통해 읽어 큰걸음 동치를 얻는다.

*표 6.1 (루프를 펼쳐도 유지되는 성질).*

:::table +header
*
  * 비교
  * 판정 기준
  * 루프를 한 번 펼친 결과
*
  * 구문 동일성
  * 생성자 트리가 같다.
  * 루프와 조건문의 가장 바깥 생성자가 다르다.
*
  * 큰걸음 동치
  * 모든 입력에서 종료 실행이 잇는 상태 쌍이 같다.
  * 참 분기는 본체와 원래 루프를 실행한다. 거짓 분기는 상태를 그대로 둔다.
*
  * 문맥 동치
  * 모든 문맥과 초기 상태에서 고정한 이름 $`r`의 최종값 집합이 같다.
  * 정리 6.16에 따라 루프를 펼쳐도 어느 문맥에서든 최종 상태 전체가 보존되므로 관찰값도 보존된다. 정리 6.18은 뒤에 대입을 붙인 문맥을 통해 역방향을 보인다.
:::

*표 6.C (동치, 합동, 관찰 동치).*

:::table +header
*
  * 개념
  * 무엇인가
  * 관찰 대상
  * 양화 범위
  * 이 책에서
*
  * 프로그램 동치 $`\equiv`
  * 두 명령 사이의 관계
  * 종료하는 실행의 최종 상태 전체
  * 초기 상태
  * 정의 6.2
*
  * 합동
  * 관계가 가지는 _성질_
  * —
  * 모든 문맥 $`C`
  * 정의 6.11; $`\equiv`에 대해서는 정리 6.16
*
  * 관찰(문맥) 동치
  * 문맥을 통해 정의한 관계
  * 작은 관찰 하나(이름 하나, 기저 값)
  * 모든 문맥과 초기 상태
  * IMP는 정리 6.18; 31장, 37장
:::

프로그램 동치는 우리가 고른 것이므로 합동성은 따로 증명해야 한다(정리 6.16). 문맥 동치는 문맥에 의해 자동으로 보존되도록 정의되지만 직접 확인하려면 모든 문맥에 대해 양화해야 한다. IMP에서는 두 개념이 일치한다.

*정리 6.18 (이름 하나와 뒷명령 하나로 충분하다).* 이름 $`r`를 하나 고정한다. 명령 $`c`, 상태 $`\sigma`, 이름 $`y`에 대하여 $`\sigma\vdash c;(r:=y)\Downarrow\sigma''`을 만족하는 최종 상태에서의 값 $`\sigma''(r)`들을 모은 집합을 $`O(c,\sigma,y)`라 하자. 그러면 $`c\equiv d`일 필요충분조건은 모든 $`\sigma`와 $`y`에 대하여 $`O(c,\sigma,y)=O(d,\sigma,y)`인 것이다.

*증명.*

1. [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)과 대입 규칙에 의해 $`O(c,\sigma,y)=\{\sigma'(y)\mid\sigma\vdash c\Downarrow\sigma'\}`이다.
2. $`c\equiv d`이면 1단계의 우변은 $`c`와 $`d`에 대해 같다.
3. 역으로 관찰이 같다고 가정하고 $`\sigma\vdash c\Downarrow\sigma'`라 하자. 그러면 $`O(c,\sigma,y)\neq\emptyset`이므로 $`O(d,\sigma,y)\neq\emptyset`이고, $`d`는 $`\sigma`에서 종료하는 실행을 가진다. 그 최종 상태를 $`\sigma''`라 하자.
4. 결정성([3장 정리 3.7](chapter-03/index.html#ch03-s2))에 의해 모든 $`y`에 대해 $`O(c,\sigma,y)=\{\sigma'(y)\}`, $`O(d,\sigma,y)=\{\sigma''(y)\}`이다. 따라서 모든 $`y`에서 $`\sigma'(y)=\sigma''(y)`이므로 $`\sigma'=\sigma''`이고 $`\sigma\vdash d\Downarrow\sigma'`이다.
5. $`c`와 $`d`를 바꾸면 다른 쪽 포함을 얻는다. $`\square`

이제 모든 문맥 $`C`와 상태 $`\sigma`에 대하여 $`C[c]`와 $`C[d]`가 $`\sigma`에서 출발해 $`r`에 남길 수 있는 최종값의 집합이 같을 때 $`c`와 $`d`를 _문맥 동치_라 하자. $`c\equiv d`이면 정리 6.16에 의해 $`C[c]\equiv C[d]`이므로 최종값이 일치한다. 역으로 문맥 $`\square;(r:=y)`와 정리 6.18에서 $`c\equiv d`를 얻는다. 그러므로 IMP에서 $`\equiv`는 이 관찰에 대한 문맥 동치와 정확히 같다.

*범위.* 4단계에서는 모든 이름에 대해 하나의 최종 상태 $`\sigma''`를 고정하는데 이것은 결정성이 있어야 가능하다. [3장 예 3.11](chapter-03/index.html#ch03-s3)의 선택 명령을 추가해 보자. 한 명령은 $`x,y`의 값을 $`(0,0)` 또는 $`(1,1)`로 정하고 다른 명령은 $`(0,1)` 또는 $`(1,0)`으로 정한다. 어느 명령 뒤에도 이름 하나만 보면 0과 1이 모두 나타나지만 $`x`와 $`y`에 같은 값을 남기며 끝날 수 있는 것은 첫 명령뿐이다. [31장](chapter-31/index.html)과 [37장](chapter-37/index.html)에서는 문맥에 함수와 타입이 들어오고 관계적 기준이나 표시적 기준이 문맥 동치를 함의함을 보이는 일이 중요한 정리가 된다.

# 다리: 등식으로서의 루프
%%%
tag := "ch06-s6"
%%%

정리 6.7은 두 명령이 일치한다는 것 이상을 말한다. $`W`가 양변 모두에 $`W`가 나타나는 _등식을 만족한다_는 것이다.

*따름정리 6.19 (루프 등식).* 관계 $`X\subseteq\Sigma\times\Sigma`에 대하여

$$`\Phi(X)=\{(\sigma,\sigma)\mid B(b,\sigma)=\mathsf{false}\}\cup\{(\sigma,\sigma')\mid B(b,\sigma)=\mathsf{true},\ \exists\sigma_1.\ (\sigma,\sigma_1)\in\mathrm{Exec}(c),\ (\sigma_1,\sigma')\in X\}.`

로 두자. 그러면 $`\mathrm{Exec}(W)=\Phi(\mathrm{Exec}(W))`이다.

*증명.*

1. 정리 6.7에 의해 $`(\sigma,\sigma')\in\mathrm{Exec}(W)`일 필요충분조건은 $`\sigma\vdash U\Downarrow\sigma'`이다.
2. 보조정리 6.6(2),(4)와 조건문 규칙·skip 규칙에 의해 $`\sigma\vdash U\Downarrow\sigma'`일 필요충분조건은 $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이거나, $`B(b,\sigma)=\mathsf{true}`이고 $`\sigma\vdash(c;W)\Downarrow\sigma'`인 것이다.
3. 보조정리 6.6(3)과 순차 합성 규칙에 의해 $`\sigma\vdash(c;W)\Downarrow\sigma'`일 필요충분조건은 $`(\sigma,\sigma_1)\in\mathrm{Exec}(c)`이고 $`(\sigma_1,\sigma')\in\mathrm{Exec}(W)`인 $`\sigma_1`이 존재하는 것이다. $`\square`

*예 6.20 (해가 너무 많다).* $`b`를 참, $`c`를 skip으로 두자. 그러면 $`\mathrm{Exec}(c)`는 항등 관계이고 _모든_ 관계 $`X`에 대해 $`\Phi(X)=X`이다. 모든 관계가 이 등식의 해이지만 $`\mathrm{Exec}(W)=\emptyset`은 그중 가장 작은 해이다. 등식만으로는 루프가 결정되지 않으며 실행은 최소 해를 고른다.

여기서 다음 세 장의 물음이 생긴다. 유도를 전혀 쓰지 않고 $`b`와 $`c`의 의미만으로 계산하여 `while b do c`의 의미를 펼침 등식의 특별한 해로 직접 _정의_할 수 있을까? [7장](chapter-07/index.html)은 관계를 상태 변환기 $`\Sigma\to\Sigma_\bot`로 바꾸고 이를 정보 순서로 정렬한다. [8장](chapter-08/index.html)은 루프의 의미를 펼침 연산자의 최소 고정점으로 얻고, [9장](chapter-09/index.html)은 이 의미가 실행과 일치함을 증명한다.

# 연습문제
%%%
tag := "ch06-s7"
number := false
%%%

*6.1.* $`((c_1;c_2);c_3)\equiv(c_1;(c_2;c_3))`를 증명하라. 두 중간 상태를 $`\sigma_1,\sigma_2`로 이름 붙여라.

*6.2.* $`(\mathsf{while}\ b\ \mathsf{do}\ c)\equiv(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ \mathsf{skip})`를 반박하라. 두 명령이 모두 종료하는 가드, 본체, 초기 상태를 제시하고 두 최종 상태를 계산하라. _선택 힌트:_ 본체를 `x := x + 1` 꼴로 두고 본체를 한 번 실행한 뒤에도 가드가 여전히 참이 되는 가드와 초기 상태를 찾아보라.

*6.3.* IMP에 출력 명령이 있다고 하자. 한 루프는 출력을 한 번 내보낸 뒤 영원히 돌고 다른 루프는 아무 출력 없이 영원히 돈다. 정의 6.2는 둘을 구별하는가? 어떤 관찰을 더하면 구별되는가?

*6.4.* $`(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ c)\equiv c`를 증명하라. 여기서 _한 단계_란 작은걸음 전이가 아니라 유도의 마지막 규칙을 적용하거나 역전하는 것을 뜻한다. 조건문 규칙이 하나뿐이라는 점의 어떤 성질 덕분에 각 방향이 그런 한 단계로 끝나는가?

*6.5.* $`c`와 $`d`가 정확히 같은 초기 상태들에서 종료할 때 $`c\sim d`라 하자. $`\sim`는 동치 관계이지만 합동은 아님을 보여라.

*6.6.* $`(\mathsf{while}\ b\ \mathsf{do}\ c)\equiv(\mathsf{while}\ b\ \mathsf{do}\ (\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ \mathsf{skip}))`를 증명하라. 두 본체는 동치가 _아니다_. 정리 6.15를 적용할 수 없는 이유는 무엇이며 그 증명의 어느 단계는 여전히 통하는가?

*6.7.* $`b`가 `x <= 0`이고 $`c`가 `skip`일 때 따름정리 6.19의 $`\Phi`를 계산하고 모든 해를 기술하라. 그중 어느 것이 $`\mathrm{Exec}(W)`인가?

*심화 문제.* 모든 명령에 대해 $`\mathsf{if}\ b\ \mathsf{then}\ (c;a)\ \mathsf{else}\ (d;a)`와 $`(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d);a`가 동치인지 판정하라. 이어서 $`\mathsf{if}\ b\ \mathsf{then}\ (a;c)\ \mathsf{else}\ (a;d)`와 $`a;(\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d)`를 비교하라. 먼저 각 명령이 어느 상태에서 가드를 평가하는지 표시하라. $`a`와 $`b`에 대한 충분조건 하나(필요조건은 요구하지 않는다)와 그 조건이 깨질 때의 반례를 제시하라.

::::proofExercise
§6.2를 보지 말고, 가능한 두 마지막 규칙 경우 모두에서 $`W`에 대한 유도로부터 $`U`에 대한 유도를 구성하라(정리 6.7).

:::disclosure
힌트

보조정리 6.6(1)으로 $`D:\sigma\vdash W\Downarrow\sigma'`의 마지막 규칙을 역전하라. 반복 규칙이나 탈출 규칙 중 하나로 끝난다.
:::

:::disclosure
전제

반복 경우에서는 $`B(b,\sigma)=\mathsf{true}`, $`D_1:\sigma\vdash c\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash W\Downarrow\sigma'`를 얻는다. 탈출 경우에서는 $`B(b,\sigma)=\mathsf{false}`와 $`\sigma'=\sigma`를 얻는다.
:::

:::disclosure
결론

반복 경우에서는 $`D_1`과 $`D_2`를 순차 합성 규칙으로 잇고 참인 가드의 파생 조건문 규칙을 적용한다. 탈출 경우에서는 skip 규칙과 거짓인 가드의 파생 조건문 규칙을 적용한다.
:::

:::disclosure
증명 개요

귀납 없이 마지막 규칙에 대한 경우 나누기만으로 증명한다. 재귀 루프 유도 $`D_2`는 변환하지 않고 새 트리로 그대로 옮긴다. 반면 정리 6.15는 $`D_2`를 $`W'`의 유도로 변환해야 하므로 유도에 대한 귀납법이 필요하다.
:::
::::

# 세미나 읽기
%%%
tag := "ch06-s8"
number := false
%%%

*정의 · 10분.* $`W`와 $`U`를 적고 두 상태 양화사를 모두 밝혀 정리 6.7을 진술하며, 표 6.A로 정의 6.2가 관찰하는 대상을 짚는다.

*공동 증명 · 30분.* 정리 6.7(양방향)과 보조정리 6.9를 증명한 뒤 표 6.B를 보며 정리 6.15(루프 본체 합동성)를 대조하고, 왜 정리 6.15에는 유도에 대한 귀납법이 필요한지 짚는다.

*증명 검토 · 20분.* 연습문제 6.2와 연습문제 6.5(합동이 아닌 동치)를 시험하고, 정리 6.16과 예 6.20을 통해 [7장](chapter-07/index.html)으로 다리를 놓는다.

*진행자 힌트.* 칠판에 루프 전제 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`를 두 번 적어 둔다—정리 6.7에서는 그대로 옮기고, 정리 6.15에서는 귀납가정으로 $`W'`로 변환한다는 점을 비교하게 한다.

# 해답과 더 읽을거리
%%%
tag := "ch06-s9"
number := false
%%%

*6.1.* [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)을 두 번 적용하면 $`\sigma\vdash c_1\Downarrow\sigma_1`, $`\sigma_1\vdash c_2\Downarrow\sigma_2`, $`\sigma_2\vdash c_3\Downarrow\sigma'`를 얻는다. 순차 합성 규칙을 두 번 써서 다시 묶는다. 역방향도 같은 세 유도를 다시 묶으면 된다.

*6.2.* 가드 `x < 2`, 본체 `x := x + 1`, $`\sigma(x)=0`. 조건문은 $`x`에 1을, 루프는 2를 남기고 끝난다. 다른 이름은 바뀌지 않는다.

*6.3.* 구별하지 못한다. 두 쌍의 집합이 모두 공집합이다. 종료하지 않는 실행에서도 지금까지 내보낸 출력을 기록하는 관찰을 쓰면 구별된다.

*6.4.* 조건문 규칙의 전제는 선택된 가지 $`k`에 대한 $`\sigma\vdash k\Downarrow\sigma'`이다. 두 가지가 모두 $`c`이므로 가드와 상관없이 $`k=c`이다. 역전 한 번, 또는 규칙 적용 한 번으로 충분하다.

*6.5.* $`\sim`는 집합을 비교하므로 동치 관계이다. `x := 0` $`\sim` `x := 1`이지만(둘 다 언제나 종료한다), 문맥 $`\square;\ \mathsf{while}\ x=1\ \mathsf{do}\ \mathsf{skip}` 안에서는 앞의 것은 어디서나 종료하고 뒤의 것은 어디서도 종료하지 않는다.

*6.6.* 정리 6.15처럼 $`D:\sigma\vdash W\Downarrow\sigma'`의 높이에 대한 귀납법을 쓴다. 반복 경우에는 $`B(b,\sigma)=\mathsf{true}`이므로 조건문이 $`c`를 선택하고 $`\sigma\vdash c\Downarrow\sigma_1`은 조건문 규칙으로 변환된다(돌아올 때는 역전). 사용하는 것은 _가드가 참인 상태에서의_ 동치뿐이다.

*6.7.* $`\Phi(X)=\{(\sigma,\sigma)\mid\sigma(x)>0\}\cup\{(\sigma,\sigma')\in X\mid\sigma(x)\le0\}`. 해는 정확히 $`\sigma(x)>0`에서 시작하는 쌍이 항등 쌍뿐이고 $`\sigma(x)\le0`에서 시작하는 쌍은 임의인 관계들이다. $`\mathrm{Exec}(W)`는 그중 최소인 것, 곧 $`\sigma(x)>0` 위의 항등 관계이다.

*심화 문제.* 뒤에 붙는 형태는 동치이다. 각 가지에서 조건문과 [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)을 역전한 뒤 다시 묶으면 된다. 앞에 붙는 형태에서는 첫 명령이 $`b`를 $`\sigma`에서, 둘째 명령이 $`a` 뒤의 상태 $`\sigma_1`에서 검사한다. $`a`가 가드를 보존하는 것, 곧 $`\sigma\vdash a\Downarrow\sigma_1`이면 $`B(b,\sigma_1)=B(b,\sigma)`인 것으로 충분하다. 반례: 가드 `x = 0`, 앞 명령 `x := 1`, 가지 `y := 1`과 `y := 2`, $`x\neq y`, $`\sigma(x)=0`.

*더 읽을거리.* T. Nipkow, G. Klein, [_Concrete Semantics_](https://concrete-semantics.org/concrete-semantics.pdf#page=92) §7.2.4: 같은 명령 동치와 보조정리 7.3–7.6, 7.8(루프 펼침, 루프 안에서의 교체, 합동성). 조건문과 루프의 추가 동치는 연습문제 7.5–7.6. B. C. Pierce 외, _Software Foundations_ 2권(_Programming Language Foundations_), _Equiv_ 장: Imp의 행동 동치와 합동성을 Coq/Rocq로 기계화했다. G. Winskel, _The Formal Semantics of Programming Languages_ (MIT Press, 1993): IMP 명령의 동치를 운영적·표시적 형태로 다룬다.

# 출처와 형식화
%%%
tag := "ch06-notes"
number := false
%%%

실행 규칙은 [A.5](imp-card/index.html#imp-a5)에 제시한 Leroy의 IMP를 따른다. 정의 6.2는 `PLBook/IMP/Equivalence.lean`의 [`Equivalent`](lean/Equivalence.html#Equivalent), 정의 6.10은 [`ccontext`](lean/Equivalence.html#ccontext)와 [`ccontext.plug`](lean/Equivalence.html#ccontext.plug)이다. [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.2.4](https://concrete-semantics.org/concrete-semantics.pdf#page=92)

* *정리 6.7.* 자체 진술; CS 보조정리 7.3에 대응한다. Lean: [`loopUnfolding`](lean/Equivalence.html#loopUnfolding) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 6.9.* 자체 진술. Lean: [`equivalentBeforeSuffix`](lean/Equivalence.html#equivalentBeforeSuffix) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 6.12.* 자체 진술. 종이 증명만([§6.4](chapter-06/index.html#ch06-s4); [`Equivalent`](lean/Equivalence.html#Equivalent)에 대해서는 [`equivalentCongruence`](lean/Equivalence.html#equivalentCongruence)로 구체화됨).
* *보조정리 6.13.* 자체 진술. Lean: [`equivalentAfterPrefix`](lean/Equivalence.html#equivalentAfterPrefix) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 6.14.* 자체 진술. Lean: [`equivalentInThen`](lean/Equivalence.html#equivalentInThen), [`equivalentInElse`](lean/Equivalence.html#equivalentInElse) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 6.15.* 자체 진술; CS 보조정리 7.5에 대응한다. Lean: [`whileBodySubset`](lean/Equivalence.html#whileBodySubset), [`equivalentWhileBody`](lean/Equivalence.html#equivalentWhileBody) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 6.16.* 자체 진술; CS §7.2.4의 합동성 언급에 대응한다. Lean: [`equivalentCongruence`](lean/Equivalence.html#equivalentCongruence) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 6.18.* 자체 진술. 종이 증명만([§6.5](chapter-06/index.html#ch06-s5)).
* *따름정리 6.19.* 자체 진술. 종이 증명만([§6.6](chapter-06/index.html#ch06-s6)).
