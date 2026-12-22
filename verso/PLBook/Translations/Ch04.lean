-- English SHA-256: 882797c525a377a937c1abdaf7b5c4a9fb92f74e02b4c355ca86d8d335601c5a
-- Terminology SHA-256: 280bc23099543b8a746c315e27d967ebebb612ce52965056365de2b047c0d06e
import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "작은걸음 의미론과 무한 경로" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

:::chapterGuide
*이 장에서.* 1부 · 운영적 의미론 · 작은걸음 갈래. [2–3장](chapter-02/index.html)에서 큰걸음 방식을 다루었고, [5장](chapter-05/index.html)에서는 종료하는 실행에 대해 두 방식이 일치함을 증명한다.

*3장의 한계.* 큰걸음 판단 $`\sigma\vdash c\Downarrow\sigma'`은 끝난 실행만 기록한다. [3장의 결정성 정리](chapter-03/index.html#ch03-s2)는 _끝난_ 두 실행을 비교할 뿐이며, $`\Omega=\mathsf{while\ true\ do\ skip}` 같은 루프에 대해서는 아무것도 말하지 않는다.

*이어지는 내용.* 이 장에서는 한 걸음, 유한 경로, 진행, 한 걸음의 결정성, 무한 경로를 다룬다. [5장](chapter-05/index.html)에서는 $`\sigma\vdash c\Downarrow\sigma'`과 $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이 동치임을 보이고, [6장](chapter-06/index.html)에서는 프로그램을 비교한다.
:::

*Lean 4* · [Paths.lean](lean/Paths.html) (5개 선언; 정리 4.19와 4.21은 종이 증명)

*동기: 실행을 한 걸음씩 따라가기.* [2장(§2.4)](chapter-02/index.html#ch02-s4)에서 $`\Omega`에는 큰걸음 실행 트리가 없음을 보였다. 큰걸음 의미론이 이 루프에 대해 말할 수 있는 것은 유도가 _없다_는 사실이 전부다. 디버거처럼 $`\Omega`를 하나씩 따라가면 무엇이 보일까? 첫 가드 검사는 상태를 그대로 두고 본체 `skip`을 루프 앞에 놓는다. 그 `skip`을 버리면 처음 자리로 돌아온다. 이 실행은 두 구성 사이를 끝없이 오가는 순환이다.

[3장](chapter-03/index.html#ch03-s3)에도 풀리지 않은 질문이 남아 있다. 결정성 정리([정리 3.7](chapter-03/index.html#ch03-s2))는 같은 명령을 같은 상태에서 _종료할 때까지_ 두 번 실행하면 결과가 일치한다고 말한다. 그렇다면 같은 시작점에서 한 실행은 종료하고 다른 실행은 발산할 수도 있는가? 큰걸음 의미론에는 종료하지 않는 실행을 나타내는 대상이 없으므로 이 질문을 진술하는 것조차 불가능하다.

*작은걸음 의미론*(개별 걸음의 *운영적 의미론*)은 두 빈틈을 모두 메운다. 각 규칙은 명령이 어떤 상태에서 내딛을 수 있는 한 걸음을 기술한다. 대입의 우변은 [1장](chapter-01/index.html#ch01-s2)의 식 평가 함수 $`\mathrm{eval}`로 그대로 계산한다. 새로운 것은 상태와 _남은_ 명령이 한 걸음마다 어떻게 바뀌는지를 기록한다는 점이다.

*표 4.A (큰걸음과 작은걸음).*

:::table +header
*
  * 측면
  * 큰걸음 (2–3장)
  * 작은걸음 (이 장)
*
  * 판단의 꼴
  * $`\sigma\vdash c\Downarrow\sigma'`
  * $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`
*
  * 유도 하나가 기록하는 것
  * 종료하는 실행 전체
  * 실행의 한 걸음
*
  * 종료
  * 유도가 존재한다
  * $`\langle\mathsf{skip},\sigma'\rangle`에 이르는 유한 경로가 존재한다
*
  * 비종료
  * 유도의 _부재_로만 드러난다
  * 무한 경로의 _존재_로 드러난다
*
  * 중간 상태
  * 보이지 않는다
  * 경로 위의 모든 구성이 보인다
*
  * 막힘(오류)과 루프
  * 구별되지 않는다: 둘 다 유도가 없다
  * 구별된다: 막힌 구성에는 후속자가 없고, 발산하는 구성에는 무한 경로가 있다
*
  * 대표적인 증명 기법
  * 유도에 대한 귀납법, 역전
  * 명령에 대한 구조적 귀납법, 경로 길이에 대한 귀납법, 무한 경로를 위한 닫힌 집합
:::

이 장의 핵심은 마지막 두 행이다. 2부에서는 _막힘_과 _발산_의 구별이 바로 타입 안전성의 내용이 된다([17장](chapter-17/index.html)).

*길잡이.* §4.1에서는 구성과 단계 관계를 정의한다. §4.2에서는 걸음을 이어 유한 경로를 만들고 종료를 정의한다. §4.3에서는 끝나지 않은 IMP 명령마다 다음 걸음이 정확히 하나 있음을 증명한다. §4.4에서는 무한 실행을 먼저 자연수 인덱스로, 이어서 걸음에 닫힌 집합으로 기술하고, 모든 IMP 구성이 종료하거나 발산하되 둘 다는 아님을 증명한다.

# 구성과 단계 관계
%%%
tag := "ch04-s1"
%%%

*정의 4.1 (잔여 명령).* *잔여 명령*은 아직 해야 할 일로 읽는 IMP 명령([2장 정의 2.2](chapter-02/index.html#ch02-s1))이다. 잔여 명령 $`\mathsf{skip}`은 남은 일이 없음을 뜻한다.

*정의 4.2 (구성).* *구성*은 잔여 명령 $`c`와 상태 $`\sigma`의 쌍 $`\langle c,\sigma\rangle`이다. 구성은 $`p,q,r`로 나타낸다.

*정의 4.3 (단계 관계).* _단계 관계_(또는 *전이* 관계) $`p\to q`는 아래 여섯 규칙에 대해 닫힌 가장 작은 관계다([A.6](imp-card/index.html#imp-a6)). $`p\to q`일 때 $`q`를 $`p`의 _후속자_라 한다. $`W`는 $`\mathsf{while}\ b\ \mathsf{do}\ c`를 줄여 쓴 것이다.

$$`\frac{}{\langle x:=e,\sigma\rangle\to\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle}\ (\text{assign})`

$$`\frac{}{\langle \mathsf{skip};d,\sigma\rangle\to\langle d,\sigma\rangle}\ (\text{skip-discard})\qquad\frac{\langle c,\sigma\rangle\to\langle c',\sigma'\rangle}{\langle c;d,\sigma\rangle\to\langle c';d,\sigma'\rangle}\ (\text{lift})`

$$`\frac{}{\langle \mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,\sigma\rangle\to\langle k,\sigma\rangle}\ (\text{if}),\quad k=\begin{cases}c_1 & B(b,\sigma)=\mathsf{true}\\ c_2 & B(b,\sigma)=\mathsf{false}\end{cases}`

$$`\frac{B(b,\sigma)=\mathsf{false}}{\langle W,\sigma\rangle\to\langle\mathsf{skip},\sigma\rangle}\ (\text{loop exit})\qquad\frac{B(b,\sigma)=\mathsf{true}}{\langle W,\sigma\rangle\to\langle c;W,\sigma\rangle}\ (\text{loop iteration})`

결론이 $`\langle\mathsf{skip},\sigma\rangle`에서 시작하는 규칙은 하나도 없다. 여섯 규칙을 차례로 작은걸음 대입 규칙, skip 버리기 규칙, 올리기 규칙, 그리고 작은걸음 조건문·루프 탈출·루프 반복 규칙이라 부른다.

두 가지 설계 선택에 주의하자. 첫째, 순차 합성에서 한 걸음 나아갈 수 있는 것은 _왼쪽_ 피연산자뿐이다. 왼쪽이 기다리는 동안 오른쪽 피연산자가 먼저 나아가는 규칙은 없다. 둘째, 루프 반복 규칙은 다음 가드 검사 전에 본체의 새 복사본을 놓는다. 어떤 교재는 루프를 무조건적인 한 걸음으로 `if b then (c; W) else skip`으로 _펼친다_. 그 규약을 쓰면 걸음 수가 달라진다. 이 책은 처음부터 끝까지 정의 4.3을 쓴다(예 4.14도 보라).

*예 4.4 (한 걸음, 세 번의 규칙 적용).* $`a`를 `x := 1`, $`c`를 `y := x`, $`d`를 `z := 0`이라 하고 $`\tau=\sigma[x\mapsto1]`로 두자. $`(a;c);d`의 첫 걸음을 찾으려면 왼쪽 자식을 따라 $`a`까지 내려간 뒤 대입 공리부터 아래로 트리를 읽는다.

$$`\dfrac{\dfrac{\dfrac{}{\langle a,\sigma\rangle\to\langle\mathsf{skip},\tau\rangle}}{\langle a;c,\sigma\rangle\to\langle\mathsf{skip};c,\tau\rangle}}{\langle(a;c);d,\sigma\rangle\to\langle(\mathsf{skip};c);d,\tau\rangle}`

규칙을 세 번(대입 한 번, 올리기 두 번) 적용해 전체 명령의 _한_ 걸음을 정당화한다. 이 유도는 $`d`를 한 번도 살펴보지 않는다. _다음_ 걸음을 정당화하는 규칙이 무엇인지는 연습문제 4.4에서 다룬다.

# 유한 경로와 종료
%%%
tag := "ch04-s2"
%%%

*정의 4.5 (유한 경로).* *유한 경로* 관계 $`p\to^*q`는 두 규칙으로 귀납적으로 정의한다. $`p`에 머무르거나, 첫 걸음을 내딛고 계속 나아간다.

$$`\frac{}{p\to^*p}\ (\text{zero})\qquad\frac{p\to r\quad r\to^*q}{p\to^*q}\ (\text{step})`

$`p_0=p`, $`p_n=q`이고 모든 $`0\le i<n`에 대해 $`p_i\to p_{i+1}`인 구성 $`p_0,\ldots,p_n`이 있으면 $`p\to^n q`라 쓴다. 각 $`p_i\to p_{i+1}`을 _간선_이라 한다. $`n`은 간선의 수이고, 이 목록에는 구성이 $`n+1`개 있다.

*예 4.6 (세 걸음짜리 완전한 경로).* $`a`를 `x := 2`, $`d`를 `y := x`라 하고 $`x\ne y`, $`\sigma_1=\sigma[x\mapsto2]`, $`\sigma'=\sigma_1[y\mapsto2]`로 두자. 그러면 다음과 같다.

$$`\langle a;d,\sigma\rangle\to\langle\mathsf{skip};d,\sigma_1\rangle\to\langle d,\sigma_1\rangle\to\langle\mathsf{skip},\sigma'\rangle.`

첫 간선은 $`a`의 대입 걸음을 올린 것이다. 둘째 간선은 상태를 바꾸지 않고 skip을 버린다. 셋째 간선은 $`d`를 실행하며 $`x`에서 2를 읽는다. 같은 명령의 큰걸음 트리는 대입 잎 둘과 순차 합성 뿌리 하나로 이루어진다. 트리 하나가 간선 셋에 대응한다.

*보조정리 4.7 (유한 경로의 길이).* 모든 구성 $`p,q`에 대해 $`p\to^*q\iff\exists n\in\mathbb N,\ p\to^n q`이다.

*증명 전략.* 양변은 만들어지는 방식이 다르므로 각 방향마다 가정에 맞는 귀납법을 쓴다. ($`\Rightarrow`)는 $`p\to^*q`의 유도에 대한 귀납법으로, ($`\Leftarrow`)는 $`n`에 대한 귀납법으로 보인다. 둘째 방향에서는 귀납 성질이 시작점 $`p`를 양화해야 한다. 귀납가정을 $`p`가 아니라 _후속자_ $`r`에 적용하기 때문이다.

*증명.*

1. ($`\Rightarrow`) $`p\to^*q`의 유도 $`D`에 대해, 성질 $`\exists n,\ p\to^n q`로 귀납한다.
2. $`D`가 (zero)로 끝나면 $`q=p`이다. $`n=0`과 항목이 하나뿐인 목록 $`p`를 잡는다.
3. $`D`가 $`p\to r`과 $`r\to^*q`로부터 (step)으로 끝나면, 꼬리에 대한 귀납가정이 $`r\to^j q`를 준다. 앞에 $`p\to r`을 붙이면 $`p\to^{j+1}q`를 얻는다.
4. ($`\Leftarrow`) $`Q(n)\coloneqq\forall p,q,\ p\to^n q\Rightarrow p\to^*q`로 두고 $`n`에 대해 귀납한다.
5. $`n=0`이면 두 끝점이 같으므로 (zero)를 쓴다.
6. $`n=j+1`이면 첫 간선 $`p\to r`을 떼어 낸다. 남은 간선 $`j`개가 $`r\to^j q`를 이루므로 시작점 $`r`에서 $`Q(j)`를 쓰면 $`r\to^*q`이다. 규칙 (step)으로 $`p\to r`을 다시 붙인다. $`\square`

:::disclosure
Lean 4 형식화 · finiteIffLength

```signature
theorem PLBook.IMP.finiteIffLength
    {α : Sort u} {R : α → α → Prop} {p q : α} :
    PLBook.IMP.star R p q ↔ ∃ n, PLBook.IMP.PathOfLength R n p q
```

정방향은 `star R p q`에 대한 귀납으로 `PathOfLength`에 간선 수를 쌓고, 역방향은 `PathOfLength`에 대한 귀납으로 `star`를 다시 세운다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#finiteIffLength)
:::

*정의 4.8 (종료).* $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이면 명령 $`c`가 $`\sigma`에서 _종료_하며 그 결과는 $`\sigma'`이라 한다. 어떤 $`\sigma'`에 대해 $`p\to^*\langle\mathsf{skip},\sigma'\rangle`이면 구성 $`p`가 _종료_한다고 한다.

예 4.6은 세 걸음 뒤에 종료한다. 두 간선 뒤에서 멈추어도 유한 경로이긴 하지만 그 잔여 명령 $`d`에는 아직 할 일이 남아 있다. 규칙 (zero) 덕분에 $`\to^*`는 반사적이다(그래서 $`\mathsf{skip}`은 0걸음에 종료한다). 공통 구성에서 두 경로를 이으면 길이가 더해지므로 이 관계는 추이적이다. 예를 들어 `if true then (x := 2; y := x) else skip`은 한 걸음에 $`\langle a;d,\sigma\rangle`에 이르고, 이를 예 4.6과 이으면 간선 넷과 구성 다섯을 얻는다.

# 진행과 한 걸음의 결정성
%%%
tag := "ch04-progress"
%%%

*정의 4.9 (환원 불가능한 구성).* 후속자가 없는 구성, 곧 $`p\to q`인 $`q`가 없는 구성 $`p`를 _환원 불가능하다_고 한다.

*정의 4.10 (막힌 구성).* 환원 불가능하면서 잔여 명령이 $`\mathsf{skip}`이 아닌 구성을 _막힌_ 구성이라 한다.

*정의 4.11 (극대 유한 경로).* 유한 경로 $`p\to^n q`에서 $`q`가 환원 불가능하면, 곧 간선을 하나도 더 붙일 수 없으면 이 경로를 _극대_라 한다. 극대 유한 경로는 skip에서 끝나거나(실행이 종료함) 막힌 구성에서 끝난다.

끝나지 않은 IMP 명령이 막힐 수 있는가? 다음 걸음이 서로 다른 둘일 수 있는가? 두 질문은 별개이며 표 4.B에서 대조한다.

*표 4.B (진행과 한 걸음의 결정성).*

:::table +header
*
  * 관점
  * 진행 (보조정리 4.12)
  * 결정성 (보조정리 4.13)
*
  * 내용
  * 명령이 skip이 아니면 후속자가 _존재한다_
  * 후속자는 _많아야 하나_다
*
  * 배제하는 것
  * 막힌 구성
  * 갈라지는 실행
*
  * 증명
  * $`c`에 대한 구조적 귀납법
  * $`c`에 대한 구조적 귀납법, 두 걸음을 일반화
*
  * 순차 합성 경우에 쓰는 것
  * 왼쪽 피연산자에 대한 귀납가정
  * 왼쪽 피연산자에 대한 귀납가정; skip 버리기와 올리기는 서로 겹치지 않음
*
  * 깨지는 경우
  * `abort`(규칙 없음)를 추가할 때
  * 둘째 루프 규칙을 추가할 때 (예 4.14)
:::

*보조정리 4.12 (명령의 진행).* 모든 명령 $`c`와 상태 $`\sigma`에 대해, $`c=\mathsf{skip}`이거나 $`\langle c,\sigma\rangle\to\langle d,\sigma'\rangle`인 $`d,\sigma'`이 존재한다. 따라서 막힌 IMP 구성은 없다.

*증명 전략.* 걸음을 전제로 갖는 규칙은 올리기뿐이고, 그 전제는 왼쪽 자식에 관한 것이다. 따라서 상태를 귀납 성질 안에서 전칭 양화한 채 $`c`에 대한 구조적 귀납법을 쓰면 충분하다.

$$`P(c)\coloneqq\forall\sigma,\ c=\mathsf{skip}\ \lor\ \exists d,\sigma',\ \langle c,\sigma\rangle\to\langle d,\sigma'\rangle.`

*증명.*

1. $`c=\mathsf{skip}`: 첫째 선택지가 성립한다.
2. $`c=(x:=e)`: 규칙 (assign)이 후속자를 준다.
3. $`c`가 조건문: 규칙 (if)가 $`B(b,\sigma)`가 고르는 가지로 한 걸음 나아간다.
4. $`c=W`: $`B(b,\sigma)=\mathsf{false}`이면 (loop exit)을, 그렇지 않으면 (loop iteration)을 쓴다.
5. $`c=c_1;c_2`: 둘째 선택지를 보여야 한다. $`\sigma`에서 $`P(c_1)`을 쓴다.
6. $`c_1=\mathsf{skip}`이면 (skip-discard)가 $`\langle\mathsf{skip};c_2,\sigma\rangle\to\langle c_2,\sigma\rangle`을 준다.
7. 그렇지 않으면 $`P(c_1)`이 $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma'\rangle`을 주고, (lift)가 $`\langle c_1;c_2,\sigma\rangle\to\langle c_1';c_2,\sigma'\rangle`을 준다. 어느 경우에도 $`c_2`의 걸음은 필요 없다. $`\square`

:::disclosure
Lean 4 형식화 · progress

```signature
theorem PLBook.IMP.progress (c : PLBook.IMP.com) (s : PLBook.IMP.store) :
    c = .SKIP ∨ ∃ d t, PLBook.IMP.red (c, s) (d, t)
```

`c`에 대한 구조적 귀납법으로 기본 명령을 직접 처리하고, `SEQ` 경우에서는 왼쪽 귀납가정을 분기해 `red_seq_done` 또는 `red_seq_step`을 선택한다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#progress)
:::

*보조정리 4.13 (한 걸음의 결정성).* $`p\to q`이고 $`p\to r`이면 $`q=r`이다.

*증명 전략.* $`p=\langle c,\sigma\rangle`로 쓰고 다음 귀납 성질로 $`c`에 대한 구조적 귀납법을 쓴다.

$$`D(c)\coloneqq\forall\sigma,q,r,\ (\langle c,\sigma\rangle\to q)\land(\langle c,\sigma\rangle\to r)\Rightarrow q=r.`

상태와 두 후속자를 $`D(c)` _안에서_ 양화하는 이유는, 순차 합성 경우에 $`c_1`에 대한 귀납가정을 후속자가 같은지 아직 모르는 두 걸음에 적용해야 하기 때문이다. 각 경우마다 결론이 주어진 명령으로 시작할 수 있는 규칙을 모두 나열하고(역전) 비교한다.

*증명.*

1. $`c=\mathsf{skip}`: skip에서 시작하는 걸음을 결론으로 갖는 규칙이 없으므로 비교할 것이 없다.
2. $`c=(x:=e)`: (assign)만 적용된다. $`\mathrm{eval}`은 함수이므로 두 후속자 모두 $`\langle\mathsf{skip},\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\rangle`이다.
3. $`c`가 조건문: (if)만 적용되고 같은 값 $`B(b,\sigma)`가 같은 가지를 고른다.
4. $`c=W`: 두 루프 규칙의 측면 조건은 서로 모순이다. 하나뿐인 값 $`B(b,\sigma)`가 둘 중 정확히 하나만 허용하므로 두 걸음은 같은 규칙을 썼고 후속자도 같다.
5. $`c=\mathsf{skip};c_2`: (lift)를 쓰려면 전제 $`\langle\mathsf{skip},\sigma\rangle\to\ldots`가 필요한데 이를 주는 규칙은 없다(1번 경우). 따라서 두 걸음 모두 (skip-discard)이고 둘 다 $`\langle c_2,\sigma\rangle`에 이른다. 특히 skip 버리기와 올리기는 결코 겹치지 않는다.
6. $`c=c_1;c_2`이고 $`c_1\neq\mathsf{skip}`: (skip-discard)가 맞지 않으므로 두 걸음 모두 (lift)이며, 전제는 $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma'\rangle`과 $`\langle c_1,\sigma\rangle\to\langle c_1'',\sigma''\rangle`이다. $`D(c_1)`에 의해 $`c_1'=c_1''`이고 $`\sigma'=\sigma''`이다. 바뀌지 않은 $`c_2`를 뒤에 붙이면 두 후속자가 같다. $`\square`

:::disclosure
Lean 4 형식화 · stepDeterminacy

```signature
theorem PLBook.IMP.stepDeterminacy
    {p q r : PLBook.IMP.com × PLBook.IMP.store}
    (h₁ : PLBook.IMP.red p q) (h₂ : PLBook.IMP.red p r) : q = r
```

`r`을 일반화한 `h₁`에 대한 귀납이 위 여섯 경우를 그대로 따른다. `cases h₂`로 불가능한 조합(`.SKIP`에서의 걸음 등)을 제거하고 `red_seq_step`에서 귀납가정을 적용한다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#stepDeterminacy)
:::

진행은 skip이 아닌 모든 구성에 후속자를 주고, 보조정리 4.13은 그 후속자를 유일하게 만든다. _완료된_ 두 실행이 있어야 쓸 수 있는 [3장의 결정성 정리](chapter-03/index.html#ch03-s2)와 달리, 보조정리 4.13은 끝났든 끝나지 않았든 모든 실행의 모든 걸음에 적용된다.

*예 4.14 (결정성을 깨는 규약).* 우리의 루프 반복 규칙을 그대로 두고 펼침 규칙 $`\langle W,\sigma\rangle\to\langle\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip},\sigma\rangle`을 _함께_ 추가했다고 하자. 그러면 $`\langle\Omega,\sigma\rangle`은 구문이 서로 다른 두 후속자 $`\langle\mathsf{skip};\Omega,\sigma\rangle`과 $`\langle\mathsf{if\ true\ then}\ (\mathsf{skip};\Omega)\ \mathsf{else\ skip},\sigma\rangle`을 갖는다. 증명의 4번 경우가 무너진다. 두 규약은 각각 따로는 결정적이지만 섞으면 그렇지 않다.

# 무한 경로
%%%
tag := "ch04-s3"
%%%

*정의 4.15 (무한 경로, 발산).* $`p`에서 시작하는 *무한 경로*는 $`f(0)=p`이고 모든 $`i`에 대해 $`f(i)\to f(i+1)`인 함수 $`f:\mathbb N\to\mathrm{Config}`이다. 어떤 구성에서 무한 경로가 시작하면 그 구성은 *발산한다*.

*예 4.16 (자연수로 번호 매긴 무한 경로).* $`\sigma`를 고정하고 $`p=\langle\Omega,\sigma\rangle`, $`p'=\langle\mathsf{skip};\Omega,\sigma\rangle`로 두자. $`B(\mathsf{true},\sigma)=\mathsf{true}`이므로 (loop iteration)이 $`p\to p'`을 주고 (skip-discard)가 $`p'\to p`를 준다. $`f(2i)=p`, $`f(2i+1)=p'`으로 정한다. 짝수 인덱스에서 필요한 간선은 $`p\to p'`이다. 홀수 인덱스 $`2i+1`의 다음 인덱스는 $`2(i+1)`이므로 필요한 간선은 $`p'\to p`이다. $`f(0)=p`이므로 $`f`는 무한 경로이고 $`p`는 발산한다.

:::disclosure
Lean 4 형식화 · skipLoopInfinite

```signature
theorem PLBook.IMP.skipLoopInfinite (s : PLBook.IMP.store) :
    PLBook.IMP.infseq_with_function PLBook.IMP.red (.WHILE .TRUE .SKIP, s)
```

교대 함수 `fun i => if i % 2 = 0 then head else body`를 제시하고, 짝수·홀수별로 `red_while_loop`과 `red_seq_done`을 써서 각 걸음을 검증한다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#skipLoopInfinite)
:::

이 함수는 무한 실행이 _하나_ 존재함을 보일 뿐이다. $`\Omega`에 종료하는 실행이 없다는 것은 별개의 주장이다.

*따름정리 4.17 ($`\Omega`는 종료하지 않는다).* 모든 $`\sigma`에 대해 $`\langle\Omega,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`인 $`\sigma'`은 없다.

*증명.*

1. $`n`에 대한 귀납법으로 다음을 보인다: $`p\to^n q`이면 $`q\in\{p,p'\}`이다. $`n=0`이면 $`q=p`이다.
2. $`n=j+1`이면 마지막 간선 바로 앞의 구성은 귀납가정에 의해 $`\{p,p'\}`에 속한다(경로를 접두 경로와 마지막 간선으로 나누어 귀납한다. 정의 4.5의 목록 꼴이 이를 허용한다). 보조정리 4.13에 의해 $`p`의 유일한 후속자는 $`p'`이고 $`p'`의 유일한 후속자는 $`p`이다.
3. 보조정리 4.7에 의해 모든 $`p\to^*q`는 어떤 길이 $`n`을 가지므로 $`q\in\{p,p'\}`이다.
4. $`p`와 $`p'` 어느 쪽도 잔여 명령이 skip이 아니다. $`\square`

:::disclosure
Lean 4 형식화 · omegaNoTerminate

```signature
theorem PLBook.IMP.omegaNoTerminate (s t : PLBook.IMP.store) :
    ¬ PLBook.IMP.star PLBook.IMP.red (.WHILE .TRUE .SKIP, s) (.SKIP, t)
```

`star`에 대한 보조 귀납과 `stepDeterminacy`로 `(.WHILE .TRUE .SKIP, s)`에서 도달 가능한 모든 구성이 두 원소 순환 안에 머무름을 보여 `(.SKIP, t)`와 같을 수 없음을 증명한다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#omegaNoTerminate)
:::

집합 $`\{p,p'\}`에는 이름을 붙일 만하다. 각 원소가 그 집합 안에 후속자를 가진다. 이 성질을 쓰면 인덱스를 고르지 않고도 무한 실행을 기술할 수 있다.

*정의 4.18 (걸음에 닫힌 집합).* 구성의 집합 $`S`의 모든 원소 $`r\in S`가 $`q\in S`인 후속자 $`q`를 하나라도 가지면 이 집합을 *걸음에 닫힌 집합*이라 한다. 후속자는 $`r` 자신을 포함해 $`S`의 _어떤_ 원소여도 좋다.

마지막 문장이 중요하다. 간선이 $`r\to r` 하나뿐인 전이 체계에서는 한 원소 집합 $`\{r\}`이 걸음에 닫혀 있으며(후속자가 자기 자신이다), $`r`은 상수 함수 $`f(i)=r`을 통해 발산한다. (IMP 구성 가운데 자기 자신으로 한 걸음 나아가는 것은 없지만(연습문제 4.9), 정의가 이런 경우를 배제해서는 안 된다.)

*정리 4.19 (닫힌 집합과 무한 경로).* IMP 구성 $`p`가 발산할 필요충분조건은 $`p`가 걸음에 닫힌 어떤 집합에 속하는 것이다.

*증명 전략.* ($`\Rightarrow`)는 바로 나온다. 경로의 치역을 잡으면 된다. ($`\Leftarrow`)에서는 불변식 $`f(n)\in S`를 유지하며 $`\mathbb N`에 대한 재귀로 $`f`를 만든다. 결정성(보조정리 4.13) 덕분에 다음 값이 각 단계에서 _강제되므로_ 후속자들 사이에서 고를 필요가 없다.

*증명.*

1. ($`\Rightarrow`) $`p`에서 시작하는 무한 경로 $`f`가 주어지면 $`S=\{f(i)\mid i\in\mathbb N\}`로 둔다. 그러면 $`p=f(0)\in S`이고 $`f(i)\in S`는 후속자 $`f(i+1)\in S`를 가진다.
2. ($`\Leftarrow`) $`S`가 걸음에 닫혀 있고 $`p\in S`라 하자. $`f(0)=p`, $`f(n+1)=` $`f(n)`의 유일한 후속자로 정의한다.
3. $`f(n)\in S`인 한 이 정의는 잘 정의된다. 닫힘성이 $`S` 안의 후속자를 주고, 보조정리 4.13이 그것이 유일한 후속자라고 말한다. 따라서 $`f(n+1)`이 존재하고 $`S`에 속한다. $`n`에 대한 귀납법으로 모든 $`n`에 대해 $`f(n)\in S`이다.
4. 구성 방식에 의해 $`f(0)=p`이고 $`f(n)\to f(n+1)`이다. $`\square`

$`S=\{p,p'\}`에 대해 이 재귀를 펼치면 예 4.16의 짝수·홀수 함수가 정확히 나온다. 비결정적 체계에서는 2단계에서 매 단계마다 $`S` 안의 후속자 하나를 _골라야_ 한다(연습문제 4.8을 보라).

*예 4.20 (반복 없는 발산).* $`W`를 `while true do x := x + 1`, 그 본체를 $`a`라 하고, $`\sigma_i`는 $`\sigma_i(x)=i`라는 점만 빼면 $`\sigma`와 같은 상태라 하자. 무한 집합 $`S=\{\langle W,\sigma_i\rangle,\langle a;W,\sigma_i\rangle,\langle\mathsf{skip};W,\sigma_{i+1}\rangle\mid i\in\mathbb N\}`은 걸음에 닫혀 있다. 따라서 어떤 구성도 반복되지 않지만 $`\langle W,\sigma_0\rangle`은 발산한다.

*정리 4.21 (종료–발산 이분법).* 모든 IMP 구성 $`p`는 종료하거나 발산하며, 둘 다인 경우는 없다.

*증명.*

1. (적어도 하나.) $`\langle\mathsf{skip},\sigma'\rangle` 꼴의 어떤 구성으로도 유한 경로가 없는 구성들의 집합을 $`N`이라 하자. $`p`가 종료하지 않는다고, 곧 $`p\in N`이라 가정한다.
2. $`N`은 걸음에 닫혀 있다. $`r\in N`이면 그 명령은 skip이 아니다(skip이라면 길이 0의 경로로 종료한다). 따라서 보조정리 4.12가 후속자 $`q`를 준다. $`q`에서 skip으로 가는 경로가 있다면 규칙 (step)으로 $`r`에서 가는 경로도 생긴다. 그러므로 $`q\in N`이다.
3. 정리 4.19에 의해 $`p`는 발산한다.
4. (둘 다는 아님.) $`f`가 $`p`에서 시작하는 무한 경로이고 $`p=p_0\to\cdots\to p_n=\langle\mathsf{skip},\sigma'\rangle`이라 하자. $`i\le n`에 대한 귀납법으로 $`f(i)=p_i`이다. $`f(0)=p_0`이고 보조정리 4.13이 $`f(i+1)`과 $`p_{i+1}`을 같게 만든다.
5. 그러면 $`f(n)=\langle\mathsf{skip},\sigma'\rangle\to f(n+1)`인데 이를 허용하는 규칙은 없다. $`\square`

*범위와 다리.* 4단계는 결정성을 본질적으로 쓴다. 비결정적 언어에서는 같은 입력에서 무한 경로와 종료하는 실행이 공존할 수 있다. 2단계는 진행을 본질적으로 쓴다. `abort` 명령이 있으면 skip에 이르지 못한다는 것이 유한한 막힌 실행을 뜻할 수도 있다(심화 문제). [5장](chapter-05/index.html)에서는 정의 4.8을 큰걸음 의미론과 연결한다. 그러면 정리 4.21에 의해 IMP에서 큰걸음 유도가 없다는 것은 정확히 발산을 뜻하게 된다.

## 비결정성과 동시 교차 실행
%%%
tag := "ch04-interleaving"
%%%

`(x := 1) ∥ (x := 2)`에서 어느 대입이 마지막 값을 정할까? 이 소절에서만 IMP에 $`c_1\parallel c_2`를 추가한다. 두 명령은 상태 하나를 공유한다. 매번 움직일 수 있는 쪽을 하나 골라 한 걸음 실행한다. 다른 쪽 명령은 그대로 남아 다음 차례에 갱신된 상태를 읽는다.

$$`\frac{\langle c_1,\sigma\rangle\to\langle c'_1,\sigma'\rangle}{\langle c_1\parallel c_2,\sigma\rangle\to\langle c'_1\parallel c_2,\sigma'\rangle}`

$$`\frac{\langle c_2,\sigma\rangle\to\langle c'_2,\sigma'\rangle}{\langle c_1\parallel c_2,\sigma\rangle\to\langle c_1\parallel c'_2,\sigma'\rangle}`

$`s=\mathsf{skip}`으로 쓰자. 양쪽이 모두 끝나면 마지막으로 $`\langle s\parallel s,\sigma\rangle\to\langle s,\sigma\rangle` 한 걸음을 밟는다. $`a`는 `x := 1`, $`b`는 `x := 2`로 두고 $`\sigma_i=\sigma[x\mapsto i]`라 하자. $`x=0`에서 시작해 왼쪽부터 실행한 경로와 오른쪽부터 실행한 경로를 비교해 보자.

$$`\begin{aligned}
\langle a\parallel b,\sigma_0\rangle &\to\langle s\parallel b,\sigma_1\rangle\to\langle s\parallel s,\sigma_2\rangle\to\langle s,\sigma_2\rangle,\\
\langle a\parallel b,\sigma_0\rangle &\to\langle a\parallel s,\sigma_2\rangle\to\langle s\parallel s,\sigma_1\rangle\to\langle s,\sigma_1\rangle.
\end{aligned}`

첫걸음부터 후속자가 둘이다. 따라서 이 확장에서는 보조정리 4.13의 결정성이 깨진다. 최종 값도 다르다. 마지막 대입에 따라 첫 경로에서는 $`x=2`, 둘째 경로에서는 $`x=1`이 된다.

`(x := x + 1) ∥ (x := x + 1)`에서도 갱신 하나가 사라질까? 정의 4.3에서 대입은 읽기와 쓰기를 원자적으로 한 걸음에 끝낸다. 어느 쪽이 먼저든 $`x`의 값은 $`0\to1\to2`로 바뀐다. 스레드가 읽기와 쓰기를 따로 수행하는 경우를 모형화해 보자. 서로 다른 임시 변수를 써서 `(u := x; x := u + 1) ∥ (v := x; x := v + 1)`로 나누고 대입만 추적한다.

1. 어느 쪽도 쓰기 전에 양쪽이 먼저 읽는다. `u := x`와 `v := x`를 실행하면 $`u=v=0`이다.
2. 왼쪽이 `x := u + 1`을 실행해 $`x=1`을 쓴다.
3. 오른쪽이 저장해 둔 0으로 `x := v + 1`을 실행해 다시 $`x=1`을 쓴다.

한쪽을 끝까지 실행한 뒤 다른 쪽을 시작하면 어느 순서로도 $`x=2`가 된다. 2장의 문법에는 `∥`가 없다. 큰걸음 판단은 스레드 하나를 따로 실행하거나 대입을 미리 정한 순서대로 실행했을 때의 최종 상태를 알려 준다. 위의 작은걸음 규칙으로는 매 단계에서 실행할 스레드를 골라 병렬 명령의 교차 실행을 구성한다.

# 연습문제
%%%
tag := "ch04-s4"
number := false
%%%

*4.1.* `if true then skip else x := 1`은 종료하기까지 몇 걸음이 걸리는가? 정의 4.8에 따라 `skip`과 비교하라.

*4.2.* $`\langle\mathsf{skip},\sigma\rangle`에서 시작하는 양의 길이의 경로가 없음을 보여라. 그럼에도 $`\to^*`는 이 구성을 자기 자신과 관련짓는가? 이 구성에서 시작하는 길이 0의 경로는 극대인가(정의 4.11)?

*4.3.* 예 4.20의 루프에 대해 $`f(3i)`, $`f(3i+1)`, $`f(3i+2)`를 명시적으로 쓰고 모든 간선을 정당화하라.

*4.4.* 예 4.4에서 $`(a;c);d`의 _둘째_ 걸음을 $`\langle(\mathsf{skip};c);d,\tau\rangle`에서 유도하라. 각 노드의 규칙 이름을 적어라. 규칙을 몇 번 적용했으며 전체 명령은 몇 걸음 나아갔는가?

*4.5.* 예 4.6의 구성을 차례로 $`p_0,\ldots,p_3`이라 하자. (a) $`p_3\to^*p_3`에서 시작해 끝쪽 간선부터 세 간선을 차례로 앞에 붙여 $`p_0\to^*p_3`의 유도를 만들어라. (b) 그 유도에 보조정리 4.7의 ($`\Rightarrow`) 증명을 적용하고, 네 부분 유도 _각각_에 배정되는 길이를 0걸음짜리부터 차례로 기록하라.

*4.6.* $`\langle c;d,\sigma\rangle`에서 두 걸음이 시작한다고 하자. 하나는 skip 버리기이고 다른 하나는 올리기일 수 있는가? $`c`에 대한 보조정리 4.13을 써서 두 후속자가 같음을 증명하라.

*4.7.* $`\Omega`는 앞에서와 같고 $`p=\langle(\mathsf{skip};\Omega);x:=1,\sigma\rangle`이라 하자. (a) 이 구성의 걸음을 유도하라. 규칙 적용 횟수와 걸음 수를 따로 세어라. (b) 모든 규칙을 검토하여 이것이 유일한 걸음임을 보여라. (c) $`p`가 발산함을 보이고 `x := 1`이 언젠가 실행되는지 판정하라.

*4.8.* 어떤 전이 체계의 구성은 $`r,s,t`이고 간선은 $`r\to r`, $`r\to s`, $`s\to t`이다. (a) 걸음에 닫힌 어떤 집합에 속하는 구성은 어느 것인가? 속함과 속하지 않음을 증명하라. (b) 보조정리 4.13의 결론이 성립하는가? (c) 정리 4.19의 재귀를 $`r`에서 진술된 그대로 쓸 수 있는가? 무엇을 덧붙여야 하는가?

*4.9.* 자기 자신으로 한 걸음 나아가는 IMP 구성이 없음을 증명하라: $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`이면 $`c'\neq c`이다.

*심화 문제.* 규칙이 하나도 없는 명령 `abort`를 추가하되 skip을 유일한 성공적 결과로 유지하라. `(x := 1); abort`에서 시작하는 극대 유한 경로(정의 4.11)를 제시하라. 이 장의 어느 보조정리가 성립하지 않는가? 정리 4.21의 어느 단계가 무너지는가? 실행이 skip에 이를 수 없다는 이유만으로 그 실행이 무한하다고 결론 내려도 되는가?

::::proofExercise
$`c_1;c_2`에 대해 진행(보조정리 4.12)을 증명하라. $`c_1`이 skip이면 어떤 후속자를 제시할 수 있는가? $`c_1`이 한 걸음 나아갈 수 있으면 어떠한가?

:::disclosure
힌트

주어진 상태 $`\sigma`에서 왼쪽 피연산자 $`c_1`에 진행 귀납가정을 적용하라.
:::

:::disclosure
전제

$`c_1=\mathsf{skip}`이거나, 어떤 $`d,\tau`에 대해 $`\langle c_1,\sigma\rangle\to\langle d,\tau\rangle`이다.
:::

:::disclosure
결론

첫째 경우 (skip-discard)로 $`\langle c_2,\sigma\rangle`에 이르고, 둘째 경우 (lift)로 $`\langle d;c_2,\tau\rangle`에 이른다. 두 경우 모두 전체 순차 합성의 후속자를 준다.
:::

:::disclosure
증명 개요

보조정리 4.12의 성질 $`P(c)`로 명령에 대한 구조적 귀납법을 쓴다. 순차 합성의 입력 상태 $`\sigma`를 고정하고 $`\sigma`에서 $`P(c_1)`을 적용하면 정확히 위 두 경우가 나오므로 왼쪽 귀납가정만으로 충분하다.
:::
::::

# 세미나 읽기
%%%
tag := "ch04-s5"
number := false
%%%

*정의 · 10분.* 예 4.6에서 명령, 상태, 화살표를 표시하고 표 4.A를 훑어본다.

*공동 증명 · 30분.* 보조정리 4.12와 4.13의 순차 합성 경우를 증명한 다음 예 4.16과 따름정리 4.17을 다룬다([§4.4](chapter-04/index.html#ch04-s3)).

*증명 검토 · 20분.* 연습문제 4.8과 심화 문제로 막힌 구성과 발산하는 실행을 대조한다.

*진행자 힌트.* 가드가 참인 루프 걸음 다음의 잔여 명령은 순차 합성이다. 다음 규칙을 고르기 전에 가장 왼쪽 명령부터 확인하게 한다.

# 해답과 더 읽을거리
%%%
tag := "ch04-s6"
number := false
%%%

*4.1.* 한 걸음에 $`\langle\mathsf{skip},\sigma\rangle`에 이른다. skip은 길이 0의 경로로 종료한다. 두 경우 모두 결과는 $`\sigma`이다.

*4.2.* 양의 길이의 경로에는 첫 간선이 있어야 하는데 정의 4.3의 어떤 결론도 skip에서 시작하지 않는다. 그래도 규칙 (zero)가 $`\to^*`를 준다. skip은 환원 불가능하므로 길이 0의 경로는 극대다.

*4.3.* $`f(3i)=\langle W,\sigma_i\rangle`, $`f(3i+1)=\langle a;W,\sigma_i\rangle`, $`f(3i+2)=\langle\mathsf{skip};W,\sigma_{i+1}\rangle`. 간선은 차례로 루프 반복, 대입의 올리기, skip 버리기로 정당화된다.

*4.4.* 힌트: 바깥 왼쪽 자식은 skip이 아니므로 뿌리에 맞는 규칙은 하나뿐이다. 그 전제를 보라. 답: skip 버리기가 $`\langle\mathsf{skip};c,\tau\rangle\to\langle c,\tau\rangle`을 주고 올리기가 $`\langle(\mathsf{skip};c);d,\tau\rangle\to\langle c;d,\tau\rangle`을 준다. 규칙 적용 두 번, 한 걸음이다.

*4.5.* (zero)로 $`p_3\to^*p_3`에서 시작해 $`p_2`, $`p_1`, $`p_0`에서 나오는 간선을 차례로 앞에 붙인다. 보조정리 4.7은 길이 0($`p_3`에서), 1, 2, 3($`p_0`에서)을 배정한다.

*4.6.* 아니다. skip 버리기에는 $`c=\mathsf{skip}`이 필요하고 올리기에는 $`c`의 걸음이 필요한데 skip에는 걸음이 없다. 그다음은 보조정리 4.13의 5–6번 경우처럼 논증한다.

*4.7.* (a) skip 버리기 위에 올리기를 쓴다: $`p\to\langle\Omega;x:=1,\sigma\rangle`. 규칙 적용 두 번, 한 걸음이다. (b) 왼쪽 자식 $`\mathsf{skip};\Omega`은 skip이 아니므로 올리기만 적용되고, 그 안쪽에서는 skip 버리기만 적용된다. (c) 길이에 대한 불변식: 도달 가능한 모든 구성은 $`u\in\{\Omega,\mathsf{skip};\Omega\}`인 $`\langle u;x:=1,\sigma\rangle` 꼴이며 이 집합은 걸음에 닫혀 있다. $`u`는 결코 skip이 아니므로 `x := 1`은 실행되지 않는다.

*4.8.* (a) $`r`뿐이다. $`\{r\}`은 걸음에 닫혀 있다(후속자가 $`r` 자신이다). $`t`는 환원 불가능하므로 걸음에 닫힌 어떤 집합에도 속하지 않는다. $`s`의 유일한 후속자는 $`t`이므로 $`s`도 마찬가지다. (b) 성립하지 않는다: $`r\to r`이고 $`r\to s`이다. (c) “유일한 후속자”가 $`r`에서 정의되지 않는다. 매 단계마다 $`S` _안의_ 후속자를 골라야 한다.

*4.9.* 힌트: 걸음의 유도에 대해 귀납하라. skip 버리기는 $`\mathsf{skip};d`의 진부분항 $`d`를 내놓는다. (if)도 진부분항을 내놓는다. 대입과 루프 규칙은 가장 바깥 생성자를 바꾼다. 올리기에서는 귀납가정에 의해 $`c_1'\ne c_1`이다.

*심화 문제.* `(x := 1); abort`에서 시작하면 강제되는 간선은 $`\langle(x:=1);\mathsf{abort},\sigma\rangle\to\langle\mathsf{skip};\mathsf{abort},\sigma[x\mapsto1]\rangle\to\langle\mathsf{abort},\sigma[x\mapsto1]\rangle`이며 여기서 적용할 규칙이 없다. 보조정리 4.12가 $`\langle\mathsf{abort},\sigma[x\mapsto1]\rangle`에서 성립하지 않으므로 정리 4.21의 2단계가 무너진다. skip에 이르지 못한다는 것은 유한한 막힌 실행과 양립한다.

*더 읽을거리 · 일반적인 공귀납법.* $`X(r)\iff\exists q,\ r\to q\land X(q)`의 해 가운데 (포함 관계에 대해) 가장 큰 술어 $`X`는 걸음에 닫힌 모든 집합의 합집합 $`U`이다. $`U`의 모든 원소는 $`U` 안에 후속자를 가진다. $`r`이 $`U` 안에 후속자를 가지면 $`r`을 덧붙여도 닫힘성이 유지되므로 $`r\in U`이다. 모든 해는 걸음에 닫혀 있으므로 $`U`에 포함된다. 이 증명 방법이 *공귀납법*이며, `PLBook/IMP/Language.lean`의 Lean 선언 [`infseq`](lean/Language.html#infseq)가 바로 이런 방식(`coinductive_fixpoint`)으로 선언되어 있다. 일반적인 최대 고정점 추론은 이 책의 뒷부분에서 다시 등장한다.

*더 읽을거리 · 교재.* Reynolds, [_Theories of Programming Languages_](https://www.cs.cmu.edu/~jcr/tpl-toc.html) 6장은 전이 규칙들을 비교한다. Nipkow와 Klein, [_Concrete Semantics_](https://concrete-semantics.org/concrete-semantics.pdf) §7.3은 IMP의 작은걸음 의미론을 다룬다.

# 출처와 형식화
%%%
tag := "ch04-notes"
number := false
%%%

여섯 전이 규칙과 진행은 Leroy의 IMP를 따르며 `PLBook/IMP/Language.lean`에 Lean으로 옮겨져 있다([`red`](lean/Language.html#red), [`star`](lean/Language.html#star), [`infseq_with_function`](lean/Language.html#infseq_with_function), [`infseq`](lean/Language.html#infseq)). [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 4.7.* 자체 진술. Lean: [`finiteIffLength`](lean/Paths.html#finiteIffLength) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 4.12.* 원전: Leroy의 IMP; CS 보조정리 7.17에 대응한다. Lean: [`progress`](lean/Paths.html#progress) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 4.13.* 자체 진술. Lean: [`stepDeterminacy`](lean/Paths.html#stepDeterminacy) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *예 4.16.* 자체 진술. Lean: [`skipLoopInfinite`](lean/Paths.html#skipLoopInfinite) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 4.17.* 자체 진술. Lean: [`omegaNoTerminate`](lean/Paths.html#omegaNoTerminate) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 4.19.* 자체 진술. 종이 증명만([§4.4](chapter-04/index.html#ch04-s3)).
* *정리 4.21.* 자체 진술. 종이 증명만([§4.4](chapter-04/index.html#ch04-s3)).
