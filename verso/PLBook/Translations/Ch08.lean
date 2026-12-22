-- English SHA-256: dc5f499490ac7b3d35de00f8e753eebc79565c16a4974ae8c1a5a40ce575f5d2
-- Terminology SHA-256: 75a39f6d23188c348b56b906e3a6a1c744168719b9318b2ad5fdd63e77bfad01
import PLBook.Disclosure
import PLBook.IMP.Denotation

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "반복문의 유한 근사와 최소 고정점" =>
%%%
tag := "ch08"
file := "chapter-08"
%%%

:::chapterGuide
*이 장에서.* 1부 · 표시적 의미론 갈래를 이루는 세 장([7–9장](chapter-07/index.html)) 가운데 두 번째 장이다. 운영적 의미론([2–6장](chapter-02/index.html))은 이미 다루었고, 공리적 의미론([10–12장](chapter-10/index.html))은 이 장 뒤에 나온다.

*7장의 한계.* [7장 정의 7.6](chapter-07/index.html#ch07-s2)은 `while`을 뺀 모든 명령에 상태 변환기 $`f_c`를 주지만, [6장](chapter-06/index.html#ch06-s6)의 루프 펼침 등식은 해를 여럿 가진다([예 7.20](chapter-07/index.html#ch07-s6)).

*이어지는 내용.* [9장](chapter-09/index.html)은 이 장에서 만든 최소 고정점 $`f_W`를 큰걸음 실행과 비교하여, 표시적 의미와 운영적 의미가 일치함을 증명한다.
:::

*Lean 4* · [Denotation.lean](lean/Denotation.html) (10개 선언)

# 동기: 루프 등식만으로는 의미가 정해지지 않는다
%%%
tag := "ch08-s1"
%%%

[7장](chapter-07/index.html)은 루프가 없는 각 명령에 구조적 재귀로 의미 $`f_c:\Sigma\to\Sigma_\bot`를 주었다([정의 7.6](chapter-07/index.html#ch07-s2)). 순차 합성 절에는 $`\bot`을 $`\bot`으로 보내는 엄격 확장 $`g^\dagger`([정의 7.5](chapter-07/index.html#ch07-s2))를 썼다. 남은 절은 하나, 루프 $`W=\mathsf{while}\ b\ \mathsf{do}\ c`의 절이다.

[6장](chapter-06/index.html#ch06-s2)에서 $`W`와 $`\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}`의 실행이 같음을 증명했다([정리 6.7](chapter-06/index.html#ch06-s2)). $`W`의 의미도 이 사실과 어긋나지 않아야 한다면, 정의 7.6의 절들에 따라 다음 *루프 등식*을 만족해야 한다.

$$`f_W(\sigma)=\begin{cases} f_W^\dagger\bigl(f_c(\sigma)\bigr) & \text{if } B(b,\sigma)=\mathsf{true},\\ \sigma & \text{if } B(b,\sigma)=\mathsf{false}.\end{cases}\qquad(\star)`

이 등식에는 곧바로 두 가지 문제가 생긴다.

1. *정의가 아니다.* 미지의 $`f_W`가 양변에 모두 나타난다. $`W`는 자기 자신의 직접 부분이 아니므로 $`(\star)`는 구조적 재귀가 아니다.
2. *해가 너무 많다.* $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`에서는 본체가 항등 함수이므로 $`(\star)`는 $`f_W(\sigma)=f_W(\sigma)`가 된다. 따라서 모든 상태 변환기가 해다([7장 예 7.20](chapter-07/index.html#ch07-s6)). 루프가 즉시 끝난다고 주장하는 항등 함수도 해에 포함된다. 그런데 [2장 §2.4](chapter-02/index.html#ch02-s4)의 최소 높이 논증에 따르면 이 루프에는 종료하는 실행이 하나도 없다.

이 장에서는 해 가운데 하나를 원칙에 따라 고른다. 아무 결과도 모르는 상태 변환기에서 출발하여 루프를 유한 번 펼치고, 그 극한을 취한다. 이때 7장의 세 가지 도구를 쓴다. 결과의 집합 $`\Sigma_\bot=\Sigma\cup\{\bot\}`, 정보 순서 $`\sqsubseteq`([정의 7.10](chapter-07/index.html#ch07-s4)), 증가하는 열의 최소 상계([보조정리 7.17](chapter-07/index.html#ch07-s5), [정리 7.19](chapter-07/index.html#ch07-s5))이다.

# 펼침 연산자와 근사
%%%
tag := "ch08-s2"
%%%

*직관.* $`W=\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1`을 생각하자. [A.4](imp-card/index.html#imp-a4)에 따라 가드 $`x<2`는 $`\neg(2\le x)`의 약기이므로 $`\sigma(x)<2`일 때만 참이다. 본체는 언제나 상태를 내놓으므로 $`(\star)`는 다음과 같아진다.

$$`f_W(\sigma)=\begin{cases} \sigma & \text{if } \sigma(x)\ge2,\\ f_W\bigl(\sigma[x\mapsto \sigma(x)+1]\bigr) & \text{if } \sigma(x)<2.\end{cases}`

우변의 $`f_W` 자리에 나머지 반복의 의미로 _제안된_ 함수 $`h`를 넣어 보자. 그러면 우변은 $`h`를 받아 새 상태 변환기를 만드는 연산이 된다.

*정의 8.1 (펼침 연산자).* $`W=\mathsf{while}\ b\ \mathsf{do}\ c`와 본체의 의미 $`f_c`를 고정한다. 상태 변환기 $`h`에 대하여 상태 변환기 $`F(h)`를 다음과 같이 정의한다.

$$`F(h)(\sigma)=\begin{cases} h^\dagger\bigl(f_c(\sigma)\bigr) & \text{if } B(b,\sigma)=\mathsf{true},\\ \sigma & \text{if } B(b,\sigma)=\mathsf{false}.\end{cases}`

$`F`를 $`W`의 *펼침 연산자*라 한다. 이 연산자는 $`b`와 $`f_c`에만 의존한다. $`c`는 $`W`의 직접 부분이므로 $`f_c`는 구조적 재귀로 이미 주어져 있다. 말로 풀면, $`F(h)`는 $`h`를 $`W`의 의미로 삼았을 때 [정의 7.6](chapter-07/index.html#ch07-s2)이 $`\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}`에 주는 의미이다.

*보조정리 8.2 ($`F`의 세 경우).* 모든 상태 변환기 $`h`와 상태 $`\sigma`에 대하여 다음 가운데 정확히 하나가 성립한다.

1. $`B(b,\sigma)=\mathsf{false}`이고 $`F(h)(\sigma)=\sigma`이다.
2. $`B(b,\sigma)=\mathsf{true}`, $`f_c(\sigma)=\bot`이고 $`F(h)(\sigma)=\bot`이다.
3. $`B(b,\sigma)=\mathsf{true}`, $`f_c(\sigma)=\sigma_1\in\Sigma`이고 $`F(h)(\sigma)=h(\sigma_1)`이다.

*증명.* $`B(b,\sigma)`로 경우를 나누고, 참이면 다시 $`f_c(\sigma)`로 경우를 나눈다. 그다음 [정의 7.5](chapter-07/index.html#ch07-s2)의 두 등식 $`h^\dagger(\bot)=\bot`, $`h^\dagger(\sigma_1)=h(\sigma_1)`을 적용한다. $`\square`

:::disclosure
Lean 4 형식화 · `unfoldLoop_case1`, `unfoldLoop_case2`, `unfoldLoop_case3`

```signature
theorem PLBook.IMP.unfoldLoop_case1
    (b : PLBook.IMP.bexp) (body h : PLBook.IMP.Meaning) (s : PLBook.IMP.store)
    (hg : PLBook.IMP.beval s b = false) :
    PLBook.IMP.unfoldLoop b body h s = some s
```

```signature
theorem PLBook.IMP.unfoldLoop_case2
    (b : PLBook.IMP.bexp) (body h : PLBook.IMP.Meaning) (s : PLBook.IMP.store)
    (hg : PLBook.IMP.beval s b = true) (hb : body s = none) :
    PLBook.IMP.unfoldLoop b body h s = none
```

```signature
theorem PLBook.IMP.unfoldLoop_case3
    (b : PLBook.IMP.bexp) (body h : PLBook.IMP.Meaning) (s m : PLBook.IMP.store)
    (hg : PLBook.IMP.beval s b = true) (hb : body s = some m) :
    PLBook.IMP.unfoldLoop b body h s = h m
```

각 가지는 주어진 가드와 본체 결과 등식 아래에서 `unfoldLoop`와 `extend`를 `simp`로 전개한다. [`unfoldLoop_case1`](lean/Denotation.html#unfoldLoop_case1) · [`unfoldLoop_case2`](lean/Denotation.html#unfoldLoop_case2) · [`unfoldLoop_case3`](lean/Denotation.html#unfoldLoop_case3)
:::

$`h`를 참조하는 경우는 경우 3뿐이고, 그때도 단 하나의 상태 $`\sigma_1`에서만 참조한다. 아래의 모든 증명은 이 사실 하나에 기댄다.

*정의 8.3 (근사와 단계).* $`W`의 *근사*는 다음과 같이 정의한 상태 변환기 $`w_n`이다.

$$`w_0(\sigma)=\bot\quad\text{for every }\sigma,\qquad w_{n+1}=F(w_n).`

첨자 $`n`을 $`w_n`의 *단계*라 한다. 즉 $`w_n=F^n(w_0)`은 루프를 $`n`번 펼치고 그 너머는 아무것도 모르는 의미이다.

*예 8.4 (세는 루프의 근사).* $`W=\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1`에서 $`\sigma(x)=1`, $`\sigma_1=\sigma[x\mapsto2]`라 하자. 경우 3에 의해 $`w_2(\sigma)=w_1(\sigma_1)`이다. $`\sigma_1`에서 가드가 거짓이므로 경우 1에 의해 $`w_1(\sigma_1)=\sigma_1`이다. 따라서 $`w_2(\sigma)=\sigma[x\mapsto2]`이다. 같은 계산을 세 입력에서 하면 다음 표를 얻는다.

$$`\begin{array}{c|cccc} \sigma(x) & w_0(\sigma) & w_1(\sigma) & w_2(\sigma) & w_3(\sigma)\\ \hline 2 & \bot & \sigma & \sigma & \sigma\\ 1 & \bot & \bot & \sigma[x\mapsto2] & \sigma[x\mapsto2]\\ 0 & \bot & \bot & \bot & \sigma[x\mapsto2] \end{array}`

_이 표에서_ $`\bot`은 단계가 작아서 아직 출구에 닿지 못했다는 뜻이다. 일반적으로 $`w_n(\sigma)=\bot`은 단계 $`n`에서 최종 상태가 나오지 않는다는 것만 말해 준다. 본체가 발산하거나 루프가 끝내 빠져나오지 못하면 그 칸은 모든 단계에서 $`\bot`이다(연습문제 8.6).

# 단계가 세는 것
%%%
tag := "ch08-s3"
%%%

예 8.4에서 결과는 $`\sigma(x)=2`에서는 단계 1(본체 0번), $`\sigma(x)=1`에서는 단계 2(본체 1번), $`\sigma(x)=0`에서는 단계 3(본체 2번)에서 처음 나타난다. 이 일반 규칙이 근사와 실행을 잇는 핵심 고리이므로 여기서 진술하고 증명한다.

*정의 8.5 (본체 $`k`번을 마친 실행).* 상태의 목록 $`\sigma_0,\ldots,\sigma_k`가 다음을 만족하면 _$`\sigma`에서 출발하여 본체 $`k`번을 마친 실행_이라 한다. $`\sigma_0=\sigma`이고, 모든 $`i<k`에 대해 $`B(b,\sigma_i)=\mathsf{true}`이며 $`f_c(\sigma_i)=\sigma_{i+1}`이고, $`B(b,\sigma_k)=\mathsf{false}`이다.

*보조정리 8.6 (단계 수).* (a) $`\sigma_0,\ldots,\sigma_k`가 $`\sigma`에서 출발하여 본체 $`k`번을 마친 실행이면, $`n\le k`일 때 $`w_n(\sigma)=\bot`이고 $`n\ge k+1`일 때 $`w_n(\sigma)=\sigma_k`이다. (b) $`w_n(\sigma)=\sigma'`이 상태이면, $`\sigma`에서 출발하여 $`\sigma'`에서 끝나고 본체를 $`n`번보다 적게 마친 실행이 있다.

왜 $`k`가 아니라 $`k+1`일까? 본체를 $`k`번 실행하는 동안 가드는 $`k+1`번 검사되고, 마지막 거짓 검사도 $`F`를 한 번 적용하는 일(경우 1)이기 때문이다. 단계는 본체 횟수가 아니라 가드 검사 횟수를 센다. 표 8.A는 본체를 한 번 마쳐 $`\sigma`에서 $`\sigma_1=f_c(\sigma)`로 옮겨 갈 때 헷갈리기 쉬운 세 수를 구별한다.

*표 8.A (본체를 한 번 마친 뒤의 세 수).*

:::table +header
*
  * 양
  * 본체를 한 번 마친 뒤의 변화
*
  * 결과를 보는 데 필요한 단계 첨자
  * 1 줄어든다: $`w_{n+1}(\sigma)=w_n(\sigma_1)`
*
  * 출구까지 남은 본체 횟수(종료하는 실행)
  * 1 줄어든다
*
  * 지금까지 마친 본체 횟수
  * 1 늘어난다
:::

*증명 전략.* (a)에서는 본체 한 번이 출발 상태를 $`\sigma`에서 $`\sigma_1`로 옮긴다. 그래서 [3장](chapter-03/index.html#ch03-s2)의 내부 양화와 똑같이, 귀납 성질이 출발 상태와 실행을 양화해야 한다. 귀납은 $`k`에 대해 한다. (b)에서는 경우 3에서 단계가 하나 줄어들므로, 역시 모든 $`\sigma`에 대한 진술로 $`n`에 대해 귀납한다.

*(a)의 증명.* $`R(k)`를 다음 진술로 둔다. 모든 $`\sigma`와 $`\sigma`에서 출발하는 모든 실행 $`\sigma_0,\ldots,\sigma_k`에 대하여, $`n\le k`이면 $`w_n(\sigma)=\bot`이고 $`n\ge k+1`이면 $`w_n(\sigma)=\sigma_k`이다.

1. *기저 $`R(0)`.* 이때 $`\sigma_0=\sigma`이고 $`B(b,\sigma)=\mathsf{false}`이다. 단계 0은 $`\bot`이다. $`n\ge1`이면 보조정리 8.2의 경우 1에 의해 $`w_n(\sigma)=F(w_{n-1})(\sigma)=\sigma`이다.
2. *귀납 단계.* $`R(k)`를 가정하고 $`\sigma`에서 출발하는 실행 $`\sigma_0,\ldots,\sigma_{k+1}`을 잡는다. 그러면 $`B(b,\sigma)=\mathsf{true}`, $`f_c(\sigma)=\sigma_1`이고, $`\sigma_1,\ldots,\sigma_{k+1}`은 $`\sigma_1`에서 출발하여 본체 $`k`번을 마친 실행이다.
3. 단계 0에서 $`w_0(\sigma)=\bot`이다. 경우 3에 의해 모든 $`n`에 대해 $`w_{n+1}(\sigma)=w_n(\sigma_1)`이다.
4. $`\sigma_1`에서 $`R(k)`를 쓰면 $`w_n(\sigma_1)`은 $`n\le k`일 때 $`\bot`, $`n\ge k+1`일 때 $`\sigma_{k+1}`이다. 첨자를 하나 밀면 $`w_m(\sigma)`는 $`m\le k+1`일 때 $`\bot`, $`m\ge k+2`일 때 $`\sigma_{k+1}`이다. 이것이 $`R(k+1)`이다. $`\square`

*(b)의 증명.* $`S(n)`을 다음 진술로 둔다. 모든 $`\sigma,\sigma'`에 대하여 $`w_n(\sigma)=\sigma'`이면, $`\sigma`에서 출발하여 $`\sigma'`에서 끝나고 본체를 $`n`번보다 적게 마친 실행이 있다.

1. *기저 $`S(0)`.* $`w_0(\sigma)=\bot`은 결코 상태가 아니다.
2. *귀납 단계.* $`S(n)`과 $`w_{n+1}(\sigma)=F(w_n)(\sigma)=\sigma'`을 가정하고 보조정리 8.2로 경우를 나눈다.
3. 경우 1: $`\sigma'=\sigma`이고, 원소 하나짜리 목록 $`\sigma`가 본체 $`0<n+1`번을 마친 실행이다.
4. 경우 2: 결과가 $`\bot`이므로 $`w_{n+1}(\sigma)=\sigma'`에 모순이다.
5. 경우 3: $`w_n(\sigma_1)=\sigma'`이다. $`S(n)`에 의해 $`\sigma_1`에서 출발하여 $`\sigma'`에서 끝나고 본체 $`k<n`번을 마친 실행이 있다. $`B(b,\sigma)=\mathsf{true}`이고 $`f_c(\sigma)=\sigma_1`이므로, 그 앞에 $`\sigma`를 붙이면 $`\sigma`에서 출발하고 본체 $`k+1<n+1`번을 마친 실행이 된다. $`\square`

:::disclosure
Lean 4 형식화 · `stageCount_run`, `stageCount_inv`

```signature
theorem PLBook.IMP.stageCount_run
    {b : PLBook.IMP.bexp} {body : PLBook.IMP.Meaning} {k : Nat}
    {s t : PLBook.IMP.store} (run : PLBook.IMP.CompletedRun b body k s t) :
    (∀ n, n ≤ k → PLBook.IMP.approx b body n s = none) ∧
    (∀ n, k + 1 ≤ n → PLBook.IMP.approx b body n s = some t)
```

```signature
theorem PLBook.IMP.stageCount_inv
    {b : PLBook.IMP.bexp} {body : PLBook.IMP.Meaning} {n : Nat}
    {s t : PLBook.IMP.store} (h : PLBook.IMP.approx b body n s = some t) :
    ∃ k, k < n ∧ PLBook.IMP.CompletedRun b body k s t
```

`stageCount_run`은 귀납 관계 `CompletedRun`(정의 8.5)에 대해 귀납하며 `unfoldLoop_case1`과 `unfoldLoop_case3`으로 `approx`를 고쳐 쓴다. `stageCount_inv`는 `s`와 `t`를 일반화해 `n`에 대해 귀납하며 경우 3에서 `.step` 하나를 앞에 붙인다. [`stageCount_run`](lean/Denotation.html#stageCount_run) · [`stageCount_inv`](lean/Denotation.html#stageCount_inv)
:::

(b)는 어떤 단계도 루프가 실제로 닿지 않는 결과를 지어내지 않는다는 뜻이다.

# 증가하는 근사와 루프의 의미
%%%
tag := "ch08-s4"
%%%

예 8.4의 각 행을 왼쪽에서 오른쪽으로 읽으면, 각 칸은 $`\bot`이거나 오른쪽 칸과 같다. 정보 순서로 쓰면 이 상태들에서 $`w_0\sqsubseteq w_1\sqsubseteq w_2\sqsubseteq w_3`이다. 뒤 단계는 앞 단계의 결과를 고치지 않고 결과를 보탤 수만 있다. 다음 두 보조정리가 이를 모든 루프에 대해 증명한다.

*보조정리 8.7 (펼침 연산자의 단조성).* $`h\sqsubseteq h'`이면 $`F(h)\sqsubseteq F(h')`이다.

*증명.* $`\sigma`를 고정하고 보조정리 8.2를 쓴다. 경우 1에서는 양변이 모두 $`\sigma`이고, 경우 2에서는 모두 $`\bot`이다. 경우 3에서 양변은 $`h(\sigma_1)`과 $`h'(\sigma_1)`이며, $`h(\sigma_1)\sqsubseteq h'(\sigma_1)`은 $`\sigma_1`에서의 가정 그 자체이다. $`\square`

:::disclosure
Lean 4 형식화 · unfoldMono

```signature
theorem PLBook.IMP.unfoldMono
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning)
    {f g : PLBook.IMP.Meaning} (le : PLBook.IMP.MeaningLe f g) :
    PLBook.IMP.MeaningLe (PLBook.IMP.unfoldLoop b body f) (PLBook.IMP.unfoldLoop b body g)
```

상태 `s`를 고정하고 `beval s b`와 `body s`로 경우를 나눈 뒤, 거짓과 `none` 경우는 `FlatLe`로 닫고 경우 3에서는 `le m`을 적용한다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#unfoldMono)
:::

*보조정리 8.8 (증가하는 근사).* 모든 자연수 $`n`에 대해 $`w_n\sqsubseteq w_{n+1}`이다.

*증명.* $`P(n)\coloneqq(w_n\sqsubseteq w_{n+1})`으로 두고 $`n`에 대한 귀납법을 쓴다.

1. $`P(0)`: 모든 $`\sigma`에서 $`w_0(\sigma)=\bot\sqsubseteq w_1(\sigma)`이다.
2. 귀납가정으로 $`P(n)`을 가정하자. 보조정리 8.7에서 $`F(w_n)\sqsubseteq F(w_{n+1})`을 얻는데, 정의 8.3에 따라 이는 $`w_{n+1}\sqsubseteq w_{n+2}`, 곧 $`P(n+1)`이다. $`\square`

:::disclosure
Lean 4 형식화 · approxIncreasing

```signature
theorem PLBook.IMP.approxIncreasing
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning) (n : Nat) :
    PLBook.IMP.MeaningLe (PLBook.IMP.approx b body n) (PLBook.IMP.approx b body (n + 1))
```

`n`에 대한 귀납법으로 증명한다. 기저 `0`은 `approx b body 0`이 어디서나 `none`이므로 성립하고, 귀납 단계는 귀납가정에 `unfoldMono`를 적용한다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#approxIncreasing)
:::

*정의 8.9 (루프의 의미).* 보조정리 8.8에 의해 각 상태에서 결과 $`w_0(\sigma)\sqsubseteq w_1(\sigma)\sqsubseteq\cdots`는 증가한다. 다음과 같이 정의한다.

$$`f_W(\sigma)=\bigsqcup_{n\ge0}w_n(\sigma).`

[7장 보조정리 7.17](chapter-07/index.html#ch07-s5)에 의해, 어떤 $`w_n(\sigma)`가 상태 $`\sigma'`이면 $`f_W(\sigma)=\sigma'`이고, 모든 $`w_n(\sigma)`가 $`\bot`이면 $`f_W(\sigma)=\bot`이다. [7장 정리 7.19](chapter-07/index.html#ch07-s5)에 의해 $`f_W`는 상태 변환기의 순서에서 $`w_n`들의 최소 상계이다. [정의 7.6](chapter-07/index.html#ch07-s2)에 절 $`f_{\mathsf{while}\ b\ \mathsf{do}\ c}=f_W`를 덧붙이면 구조적 재귀로 모든 명령에 의미가 주어진다.

*예 8.10 (어느 한 단계로도 충분하지 않다).* 세는 루프에서 $`f_W(\sigma)=\sigma[x\mapsto\max(\sigma(x),2)]`이다. $`\sigma(x)=j\le2`에서 결과는 단계 $`3-j`에서 처음 나타난다($`k=2-j`로 둔 보조정리 8.6). 따라서 $`n\ge1`마다 $`\sigma(x)=2-n`인 상태에서는 $`w_n(\sigma)=\bot`이지만 $`f_W(\sigma)`는 상태이다. 어떤 근사도 $`f_W`와 같지 않으므로 극한이 정말로 필요하다.

# 최소 고정점
%%%
tag := "ch08-s5"
%%%

*정의 8.11 (고정점, 최소 고정점).* $`F`의 *고정점*은 $`F(g)=g`인 상태 변환기 $`g`이다. *최소 고정점*은 모든 고정점 $`g`에 대해 $`g_0\sqsubseteq g`인 고정점 $`g_0`이다. 최소 고정점이 둘이면 서로가 서로의 아래에 있고 $`\sqsubseteq`는 반대칭이므로([7장 보조정리 7.11](chapter-07/index.html#ch07-s4)), 최소 고정점은 많아야 하나이다.

정의 8.1에 따라, $`g`가 $`F`의 고정점인 것과 $`g`가 루프 등식 $`(\star)`의 해인 것은 같다.

*예 8.12 (고정점이 많다).* $`W=\mathsf{while}\ 0<x\ \mathsf{do}\ \mathsf{skip}`이라 하자. 가드는 $`\neg(x\le0)`의 약기이고 본체는 입력을 그대로 돌려주므로, 경우 3에서 $`\sigma_1=\sigma`이다.

$$`F(h)(\sigma)=\begin{cases} \sigma & \text{if } \sigma(x)\le0,\\ h(\sigma) & \text{if } \sigma(x)>0.\end{cases}`

$`F(g)=g`가 요구하는 것은 $`\sigma(x)\le0`일 때 $`g(\sigma)=\sigma`라는 것뿐이다. 항등 함수도 고정점이고, [7장 예 7.3](chapter-07/index.html#ch07-s1)의 $`\ell`도 고정점이다. 즉 $`\sigma(x)\le0`이면 $`\ell(\sigma)=\sigma`, 그렇지 않으면 $`\ell(\sigma)=\bot`이다. 항등 함수는 $`\sigma(x)=1`에서 종료한다고 잘못 주장한다. 근사는 $`\ell`을 고른다. $`w_1=F(w_0)=\ell`이고 $`F(\ell)=\ell`이므로 $`n\ge1`이면 $`w_n=\ell`이고 $`f_W=\ell`이다. 더욱이 모든 고정점 $`g`에 대해 $`\ell\sqsubseteq g`이다. 둘 다 $`\sigma(x)\le0`이면 $`\sigma`를 돌려주고, 그 밖에서는 $`\ell(\sigma)=\bot`이기 때문이다. 따라서 $`\ell`이 최소 고정점이다. $`\sqsubseteq`로 비교하는 대상은 같은 입력에서 얻은 두 결과다. $`x`의 크기로 상태끼리 비교하지 않는다.

*정리 8.13 (최소 고정점).* $`W=\mathsf{while}\ b\ \mathsf{do}\ c`의 펼침 연산자를 $`F`, 근사를 $`w_n`이라 하고 $`f_W=\bigsqcup_n w_n`(정의 8.9)이라 하자. 그러면 (a) $`F(f_W)=f_W`이고, (b) $`F(g)=g`인 모든 상태 변환기 $`g`에 대해 $`f_W\sqsubseteq g`이다.

(a)는 $`f_W`가 루프 등식의 해라는 뜻이고, (b)는 그것이 최소 해, 곧 정당화할 수 없는 결과는 하나도 주장하지 않는 해라는 뜻이다.

*증명 전략.* (a)는 함수의 등식이므로 상태 $`\sigma`를 고정하고 두 결과를 비교한다. 보조정리 8.2로 $`\sigma`에서 경우를 나누면, 경우 1과 2는 $`h`와 무관한 상수이다. 경우 3에서 증명의 핵심은 _밀기_ $`w_{n+1}(\sigma)=w_n(\sigma_1)`이다. $`\sigma`에서의 열은 $`\sigma_1`에서의 열을 한 단계 늦춘 것이다. (b)에서 $`g`에 대해 아는 것은 $`F(g)=g`뿐이다. 이 등식을 $`w_{n+1}=F(w_n)`과 함께 쓰자. $`n`에 대한 귀납법으로 모든 단계가 $`g` 아래에 있음을 보인다. 마지막으로 최소 상계가 모든 상계 아래에 있다는 사실을 쓴다.

*(a)의 증명.* $`\sigma`를 고정하고 $`\sigma`에서 보조정리 8.2로 경우를 나눈다.

*경우 1:* $`B(b,\sigma)=\mathsf{false}`.

1. $`F(f_W)(\sigma)=\sigma`이고, 모든 $`n`에 대해 $`w_{n+1}(\sigma)=F(w_n)(\sigma)=\sigma`이다.
2. $`\sigma`에서의 결과는 $`\bot,\sigma,\sigma,\ldots`이므로 [보조정리 7.17](chapter-07/index.html#ch07-s5)에 의해 $`f_W(\sigma)=\sigma`이다.

*경우 2:* $`B(b,\sigma)=\mathsf{true}`이고 $`f_c(\sigma)=\bot`.

1. $`F(f_W)(\sigma)=\bot`이고, 모든 $`n`에 대해 $`w_{n+1}(\sigma)=\bot`이다.
2. $`\sigma`에서의 결과가 모두 $`\bot`이므로 $`f_W(\sigma)=\bot`이다.

*경우 3:* $`B(b,\sigma)=\mathsf{true}`이고 $`f_c(\sigma)=\sigma_1\in\Sigma`. 밀기에 의해 다음을 얻는다.

$$`\begin{array}{c|ccccc} n & 0 & 1 & 2 & 3 & \cdots\\ \hline w_n(\sigma) & \bot & w_0(\sigma_1) & w_1(\sigma_1) & w_2(\sigma_1) & \cdots \end{array}`

1. $`F(f_W)(\sigma)=f_W(\sigma_1)`이므로 $`f_W(\sigma)=f_W(\sigma_1)`을 보이면 된다.
2. 결과 $`w_n(\sigma_1)`은 증가하므로(보조정리 8.8), [보조정리 7.17](chapter-07/index.html#ch07-s5)에 의해 모두 $`\bot`이거나, 어떤 $`k`와 상태 $`\sigma'`에 대해 $`w_k(\sigma_1)=\sigma'`이다.
3. 모두 $`\bot`이면 $`f_W(\sigma_1)=\bot`이고, 밀기에 의해 $`\sigma`에서의 결과도 모두 $`\bot`이므로 $`f_W(\sigma)=\bot`이다.
4. $`w_k(\sigma_1)=\sigma'`이면 $`f_W(\sigma_1)=\sigma'`이고, 밀기에 의해 $`w_{k+1}(\sigma)=\sigma'`이다. $`\sigma`에서의 결과는 증가하고 $`\sigma'`을 포함하므로 [보조정리 7.17](chapter-07/index.html#ch07-s5)에 의해 $`f_W(\sigma)=\sigma'`이다.

모든 경우에 $`F(f_W)(\sigma)=f_W(\sigma)`이고 $`\sigma`는 임의였으므로 $`F(f_W)=f_W`이다. $`\square`

*(b)의 증명.* $`F(g)=g`라 하고 $`Q(n)\coloneqq(w_n\sqsubseteq g)`로 둔다.

1. $`Q(0)`: 모든 $`\sigma`에서 $`w_0(\sigma)=\bot\sqsubseteq g(\sigma)`이다.
2. 귀납가정으로 $`Q(n)`을 가정하자. 보조정리 8.7에서 $`F(w_n)\sqsubseteq F(g)`, 곧 $`w_{n+1}\sqsubseteq g`를 얻는다. 따라서 $`Q(n+1)`이다.
3. $`\sigma`를 고정한다. 모든 $`n`에 대한 $`Q(n)`에 의해 $`g(\sigma)`는 $`w_n(\sigma)`들의 상계이므로, 최소 상계는 $`f_W(\sigma)\sqsubseteq g(\sigma)`를 만족한다. 따라서 $`f_W\sqsubseteq g`이다. $`\square`

:::disclosure
Lean 4 형식화 · loopLeastFixed, whileDenotationLeastFixed

```signature
theorem PLBook.IMP.loopLeastFixed
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning) :
    PLBook.IMP.unfoldLoop b body (PLBook.IMP.loopMeaning b body) =
      PLBook.IMP.loopMeaning b body ∧
    ∀ g, PLBook.IMP.unfoldLoop b body g = g →
      PLBook.IMP.MeaningLe (PLBook.IMP.loopMeaning b body) g
```

```signature
theorem PLBook.IMP.whileDenotationLeastFixed
    (b : PLBook.IMP.bexp) (c : PLBook.IMP.com) :
    PLBook.IMP.unfoldLoop b (PLBook.IMP.denote c) (PLBook.IMP.denote (.WHILE b c)) =
      PLBook.IMP.denote (.WHILE b c) ∧
    ∀ g, PLBook.IMP.unfoldLoop b (PLBook.IMP.denote c) g = g →
      PLBook.IMP.MeaningLe (PLBook.IMP.denote (.WHILE b c)) g
```

`loopLeastFixed`에서 (a)는 `chainSup_some`으로 결과를 비교하며 `true` 가지에서 `intermediateStore`를 통해 단계 증인 `n`을 `n + 1`로 민다. (b)는 `chainSup_isLub`와 `unfoldMono`를 쓴 `n`에 대한 귀납법이다. `whileDenotationLeastFixed`는 `loopLeastFixed`를 `denote c`에 특수화한다. [loopLeastFixed](lean/Denotation.html#loopLeastFixed) · [whileDenotationLeastFixed](lean/Denotation.html#whileDenotationLeastFixed)
:::

처음 읽을 때는 여기서 멈추고 정리 8.13을 예 8.12에 적용해 보자. 항등 함수도 방정식의 해인데 왜 최소해는 $`x=1`에서 $`\bot`을 돌려줄까? 근사 단계 $`w_n`으로 답할 수 있으면 바로 [9장](chapter-09/index.html)으로 넘어가 근사와 실행을 비교해도 좋다.

두 번째로 읽을 때는 증명의 어느 부분을 다른 연산자에도 쓸 수 있는지 살펴보자. 단조성은 단계 사이의 순서를 지킨다. 연산자를 먼저 적용해도 최소 상계를 먼저 구해도 결과가 같다는 결론에는 연속성을 쓴다.

# 단조성, 연속성, Kleene 반복
%%%
tag := "ch08-s6"
%%%

(b)는 보조정리 8.7만으로 증명했다. (a)의 경우 3에서는 사실 하나를 더 썼다. $`F(h)(\sigma)`를 구할 때 $`h`에서 읽는 값은 $`h(\sigma_1)` 하나뿐이다. 이 성질 덕분에 연속성이 성립한다.

*정의 8.14 (단조 연산자와 연속 연산자).* 상태 변환기 위의 연산자 $`\Phi`가 $`h\sqsubseteq h'`일 때마다 $`\Phi(h)\sqsubseteq\Phi(h')`이면 _단조_라 한다. 단조인 $`\Phi`가 모든 증가하는 열 $`h_0\sqsubseteq h_1\sqsubseteq\cdots`에 대해 $`\Phi(\bigsqcup_n h_n)=\bigsqcup_n\Phi(h_n)`을 만족하면 *연속 연산자*라 한다. 여기서 두 최소 상계는 모두 상태별로 취한다([정리 7.19](chapter-07/index.html#ch07-s5)). 단조성 덕분에 $`\Phi(h_n)`이 증가하므로 우변이 존재한다.

비형식적으로 말하면, 근사들을 먼저 합친 뒤 $`\Phi`를 적용하든, 각 단계에 $`\Phi`를 적용한 뒤 합치든 결과가 같다는 것이 연속성이다.

*정리 8.15 (펼침 연산자는 연속이다).* 상태 변환기의 모든 증가하는 열 $`h_n`에 대해 $`F(\bigsqcup_n h_n)=\bigsqcup_n F(h_n)`이다.

입력 하나를 고정하면 처음 두 경우의 결과는 가드와 본체가 결정한다. 남은 경우에는 함수열에서 한 행만 읽으면 된다. 본체 실행 직후의 상태에 해당하는 행이다.

:::disclosure
심화 읽기 · 세 경우로 나누어 연속성 증명하기

*증명.* $`\sigma`를 고정하고 보조정리 8.2를 쓴다.

1. 경우 1: 양변이 모두 $`\sigma`이다(우변은 상수열 $`\sigma`의 최소 상계이다).
2. 경우 2: 양변이 모두 $`\bot`이다.
3. 경우 3: 상태 변환기의 최소 상계를 상태별로 취한다는 사실([정리 7.19](chapter-07/index.html#ch07-s5))을 쓰면 $`F(\bigsqcup_n h_n)(\sigma)=(\bigsqcup_n h_n)(\sigma_1)=\bigsqcup_n h_n(\sigma_1)=\bigsqcup_n F(h_n)(\sigma)`이다. $`\square`
:::

:::disclosure
Lean 4 형식화 · unfoldContinuous

```signature
theorem PLBook.IMP.unfoldContinuous
    (b : PLBook.IMP.bexp) (body : PLBook.IMP.Meaning) (h : Nat → PLBook.IMP.Meaning)
    (inc : ∀ n, PLBook.IMP.MeaningLe (h n) (h (n + 1))) :
    PLBook.IMP.unfoldLoop b body (PLBook.IMP.chainSup h) =
      PLBook.IMP.chainSup (fun n ↦ PLBook.IMP.unfoldLoop b body (h n))
```

`unfoldMono`로 `fun n ↦ unfoldLoop b body (h n)`의 단조성을 얻은 뒤, 모든 상태 `s`에서 `beval s b`와 `body s`의 세 경우에 걸쳐 `chainSup_some`으로 결과를 비교한다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#unfoldContinuous)
:::

이로써 정리 8.13(a)의 두 번째 증명을 얻는다. $`F(f_W)=\bigsqcup_n F(w_n)=\bigsqcup_n w_{n+1}`이다. 각 상태에서 $`w_0(\sigma)=\bot`은 모든 결과의 아래에 있으므로, 두 열 $`(w_{n+1}(\sigma))_n`과 $`(w_n(\sigma))_n`은 상계가 같고 따라서 최소 상계도 같다(연습문제 8.8). 이것이 모든 상태에서 성립하므로 두 상태별 최소 상계는 같은 상태 변환기이다. 즉 $`\bigsqcup_n w_{n+1}=f_W`이다.

*예 8.16 (단조이지만 연속이 아닌 연산자).* 모든 $`\sigma`에서 $`h(\sigma)\ne\bot`이면 $`h`를 _전체적_이라 하자. $`h`가 전체적이면 $`\Phi(h)=\mathrm{id}`, 그렇지 않으면 $`\Phi(h)`를 상수 $`\bot` 상태 변환기로 정의한다. $`\Phi`는 단조이다. $`h\sqsubseteq h'`이고 $`h`가 전체적이라고 하자. 정보 순서에서 각 상태 위에는 그 상태 자신밖에 없다. 따라서 $`h'=h`이다. $`h`가 전체적이 아니면 $`\Phi(h)`는 어디서나 바닥이다. 이제 $`|\sigma(x)|\le n`이면 $`h_n(\sigma)=\sigma`, 그렇지 않으면 $`\bot`으로 두자. 각 $`h_n`은 전체적이 아니지만 $`\bigsqcup_n h_n=\mathrm{id}`는 전체적이다. 따라서 $`\Phi(\bigsqcup_n h_n)=\mathrm{id}`인 반면 $`\bigsqcup_n\Phi(h_n)`은 어디서나 바닥이다. $`\Phi`는 어느 유한 단계에도 없는 극한의 성질을 알아차린다.

두 성질의 차이는 모든 입력을 처리하는 단계 하나를 찾아보면 드러난다. 단계 $`n`에서 $`\sigma(x)=n+1`인 입력을 골라 보자. 이 입력이 빠지므로 매 단계에서 $`\Phi(h_n)=\bot`이다. 여기서 $`\bot`은 어디서도 정의되지 않은 함수를 뜻한다. 반대로 입력을 먼저 고정하면 언젠가는 그 입력도 나타난다. 그래서 $`\Phi(\bigsqcup_n h_n)=\mathrm{id}`이다.

*표 8.B (단조 대 연속).*

:::table +header
*
  * 관점
  * 단조
  * 연속
*
  * 조건
  * $`h\sqsubseteq h'\Rightarrow\Phi(h)\sqsubseteq\Phi(h')`
  * 단조이고, 증가하는 열의 최소 상계를 보존한다
*
  * 직관
  * 입력 정보가 늘어도 출력 정보가 사라지지 않는다
  * 출력 정보 하나하나가 입력의 유한 개 단계에만 의존한다
*
  * $`\bot,\Phi(\bot),\Phi^2(\bot),\ldots`에 대해 주는 것
  * 열이 증가하고, 그 극한은 모든 고정점 아래에 있다(정리 8.13(b), 보조정리 8.8)
  * 더 나아가 극한이 고정점이다(정리 8.13(a))
*
  * $`F`의 경우
  * 보조정리 8.7
  * 정리 8.15
*
  * 실패하는 예
  * —
  * 예 8.16의 $`\Phi`
:::

*표 8.C (루프 의미를 보는 두 관점).*

:::table +header
*
  * 관점
  * Kleene 반복(아래에서부터)
  * $`(\star)`의 모든 해
*
  * 대상
  * 사슬 $`w_n=F^n(w_0)`과 그 극한
  * $`F`의 고정점들의 집합
*
  * 출발점
  * 아무것도 모르는 상태 변환기
  * 추측한 임의의 $`g`
*
  * 읽는 법
  * 단계마다 가드 검사를 한 번 더 허용한다
  * 각 해는 루프에 대한 무모순인 주장이다
*
  * 결과
  * $`f_W=\bigsqcup_n w_n`
  * 후보가 많다(예 8.12)
*
  * 연결
  * 정리 8.13: $`f_W`는 후보 가운데 최소이다
  * 모든 고정점은 $`f_W` 위에 있다
*
  * 유한 단계에서 끝나는가?
  * 일반적으로 아니다(예 8.10, 연습문제 8.5)
  * —
:::

정리 8.13의 일반형은 Kleene 고정점 정리이다. 영역(최소 원소가 있고 모든 증가하는 열이 최소 상계를 가지는 부분 순서) 위에서 모든 연속 함수 $`f`는 최소 고정점 $`\bigsqcup_n f^n(\bot)`을 가진다. 영역 일반론은 [33장](chapter-33/index.html)에서 전개하며, 여기서는 그 한 사례를 직접 증명했다.

# 범위, 반례, 9장으로 가는 다리
%%%
tag := "ch08-s7"
%%%

* *극한은 무한하다.* $`\mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-2`에서는 모든 입력에 유한한 첫 단계가 있지만, 모든 $`n`에 대해 $`w_n\ne w_{n+1}`이다(연습문제 8.5). [부록 A.4–A.7](appendix-a4/index.html) 정적 분석의 제한 반복처럼 유한 단계에서 멈추는 반복은 무한히 순증가하는 사슬이 없는 순서에 기댄다. $`\Sigma\to\Sigma_\bot`은 그런 순서가 아니다.
* *$`\bot`은 두 가지 발산을 하나로 합친다.* 본체가 발산하는 경우(경우 2)와 루프가 끝내 빠져나오지 못하는 경우(경우 3이 끝없이 반복됨)는 모두 $`\bot`을 준다(연습문제 8.6). 표시는 최종 상태가 없다는 _사실_만 기록하고, 그 _이유_는 기록하지 않는다.
* *단계는 루프마다 따로 있다.* 중첩 루프에서는 루프마다 자기 근사의 열이 있으며, 어느 첨자도 기계 걸음 수를 세지 않는다(연습문제 8.7).
* *9장으로 가는 다리.* 보조정리 8.6은 이미 단계와 본체 의미의 실행을 연결한다. [9장](chapter-09/index.html)에서는 정리 8.13과 유도에 대한 귀납법으로 $`f_c(\sigma)=\sigma'`일 필요충분조건이 $`\sigma\vdash c\Downarrow\sigma'`임을 증명한다. [33장](chapter-33/index.html)은 Scott 귀납으로 최소 고정점을 다시 다루고, [34장](chapter-34/index.html)은 PCF의 `fix`를 같은 방식으로 해석한다.

# 연습문제
%%%
tag := "ch08-s8"
number := false
%%%

*8.1.* 가드가 모든 상태에서 거짓이고 본체가 모든 상태에서 $`\bot`을 주는 루프에 대하여 $`w_0`, $`w_1`, $`w_2`, $`f_W`를 계산하라.

*8.2.* $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`에 대해 $`F`의 서로 다른 고정점 두 개를 제시하고, 최소 고정점을 찾아라. 그것을 $`f_W`와 비교하라.

*8.3.* $`f_W(\sigma)`가 상태 $`\sigma'`이면 어떤 $`n`에 대해 $`w_n(\sigma)=\sigma'`임을 보여라. 이 논증은 정보 순서의 어떤 성질을 쓰는가?

*8.4.* $`F(g)\sqsubseteq g`만 가정하자. $`f_W\sqsubseteq g`임을 보여라. 정리 8.13(b)의 증명에서 어느 단계가 바뀌는가?

*8.5.* $`W=\mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-2`라 하자. 보조정리 8.6을 써서 각 입력마다 $`w_n(\sigma)`가 처음으로 상태가 되는 단계와 그 상태를 구하라. 이 증가하는 근사의 열은 모든 입력에서 어느 한 유한 단계 이후로 변하지 않는가?

*8.6.* 본체가 $`\mathsf{while}\ y\ne0\ \mathsf{do}\ \mathsf{skip}`이고 바깥 가드가 $`0<x`라 하자. $`\sigma(x)=0`에서, $`\sigma(x)=1,\sigma(y)=1`에서, $`\sigma(x)=1,\sigma(y)=0`에서 각각 $`w_n(\sigma)`를 계산하라. 각 경우에 보조정리 8.2의 어느 경우가 적용되는가?

*8.7.* $`\sigma(x)=1`, $`\sigma(y)=100`에서 출발하는 $`\mathsf{while}\ 0<x\ \mathsf{do}\ \bigl((\mathsf{while}\ 0<y\ \mathsf{do}\ y:=y-1);\ x:=0\bigr)`을 생각하자. 결과는 바깥 루프의 몇 번째 단계에서 처음 나타나는가? 안쪽 루프의 몇 번째 단계에서인가?

*8.8.* $`h_0\sqsubseteq h_1\sqsubseteq\cdots`가 상태 변환기의 증가하는 열이라고 하자. 한 상태에서 따져서 $`\bigsqcup_n h_{n+1}=\bigsqcup_n h_n`을 증명하라.

::::proofExercise
정리 8.13(a)에서 $`f_W`에 대한 고정점 등식을 증명하라. 보조정리 8.2의 세 경우마다 잇따른 단계의 결과를 비교하라.

:::disclosure
증명 개요

(a) 각 상태에서 밀기 $`w_{n+1}(\sigma)=w_n(\sigma_1)`과 [7장 보조정리 7.17](chapter-07/index.html#ch07-s5)을 써서 열 $`w_n(\sigma)`와 열 $`w_n(\sigma_1)`을 비교한다. (b) 보조정리 8.7을 써서 $`n`에 대한 귀납법으로 $`Q(n)\coloneqq(w_n\sqsubseteq g)`를 증명한 뒤, 각 상태에서 최소 상계를 취한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch08-s9"
number := false
%%%

*정의 · 10분.* 펼침 연산자의 세 경우(보조정리 8.2)를 칠판에 적는다. $`\mathsf{while}\ x<2\ \mathsf{do}\ x:=x+1`(예 8.4)에 대해 $`\sigma(x)=0,1,2`에서 단계 0부터 3까지의 표를 채운다.

*공동 증명 · 30분.* 정리 8.13(a)를 증명한다. 세 사람에게 한 경우씩 맡긴다. 경우 3에서는 $`\sigma`와 $`\sigma_1`에서의 결과를 두 행에 적고 둘째 행을 오른쪽으로 한 단계 민다.

*증명 검토 · 20분.* $`Q(n)`과 그 귀납가정을 적으며 $`n`에 대한 귀납법으로 정리 8.13(b)를 증명한다. 예 8.12($`\mathsf{while}\ 0<x\ \mathsf{do}\ \mathsf{skip}`)를 써서 (a)만으로는 루프의 의미가 정해지지 않음을 보인다. 정리 8.15와 예 8.16을 비교해 연속성이 단조성보다 참으로 강한 조건임을 확인한다.

*진행자 힌트.* 두 상태 변환기를 비교하기 전에 먼저 상태 하나를 고정하라. 근사의 단계 $`n`과 실행에서 마친 본체 횟수를 구별해 두어라(표 8.A). 본체 한 번이 끝나면 필요한 단계와 남은 본체 횟수는 1씩 줄어드는 반면, 지금까지 마친 본체 횟수는 1 늘어난다.

# 해답과 더 읽을거리
%%%
tag := "ch08-s10"
number := false
%%%

*8.1.* 모든 곳에서 경우 1이 적용되므로 모든 $`h`에 대해 $`F(h)(\sigma)=\sigma`이다. 단계 0은 상수 $`\bot`이고, 단계 1과 2 및 $`f_W`는 모두 $`\mathrm{id}`와 같다. 본체는 한 번도 참조되지 않는다.

*8.2.* $`F(h)(\sigma)=h^\dagger(\sigma)=h(\sigma)`이므로 모든 상태 변환기가 고정점이다. 예를 들어 상수 $`\bot`과 $`\mathrm{id}`가 있다. 상수 $`\bot`은 모든 상태 변환기 아래에 있으므로 최소 고정점이다. 모든 $`w_n`이 상수 $`\bot`이므로 $`f_W`도 그것과 같으며, 이는 정리 8.13이 요구하는 바이다.

*8.3.* 보조정리 8.8과 [보조정리 7.17](chapter-07/index.html#ch07-s5)에 의해, 모든 $`w_n(\sigma)`가 $`\bot`이거나(그러면 $`f_W(\sigma)=\bot`), 어떤 $`w_n(\sigma)`가 $`f_W(\sigma)`와 같은 상태이다. 이 논증은 상태의 아래에는 자기 자신만 있다는 성질, 따라서 상태에 도달한 증가하는 열은 그 상태에 머문다는 성질을 쓴다.

*8.4.* 단계 2만 바뀐다. 보조정리 8.7과 추이성에 의해 $`w_{n+1}=F(w_n)\sqsubseteq F(g)\sqsubseteq g`이다. 단계 3은 그대로이다.

*8.5.* $`\sigma(x)\le0`이면 첫 단계는 1이고 결과는 $`\sigma`이다. $`\sigma(x)=2j`($`j\ge1`)이면 본체 $`j`번, 첫 단계 $`j+1`, 결과 $`\sigma[x\mapsto0]`이다. $`\sigma(x)=2j+1`($`j\ge0`)이면 본체 $`j+1`번, 첫 단계 $`j+2`, 결과 $`\sigma[x\mapsto-1]`이다. 어느 한 유한 단계에서 변하지 않게 되는 일은 없다. $`n\ge1`이면 $`\sigma(x)=2n`에서 $`w_n(\sigma)=\bot\ne w_{n+1}(\sigma)`이고, $`\sigma(x)\le0`에서 $`w_0\ne w_1`이다.

*8.6.* $`\sigma(x)=0`에서는 경우 1이며, $`n\ge1`이면 $`w_n(\sigma)=\sigma`이다. $`\sigma(x)=1,\sigma(y)=1`에서는 본체가 $`\bot`을 주므로 경우 2가 적용되어 $`h`를 참조하지 않고 모든 $`n`에서 $`w_n(\sigma)=\bot`이다. $`\sigma(x)=1,\sigma(y)=0`에서는 $`\sigma_1=\sigma`인 경우 3이 적용되므로 $`w_{n+1}(\sigma)=w_n(\sigma)`이고, 귀납법으로 모든 $`n`에서 $`\bot`이다.

*8.7.* 바깥 루프는 본체를 한 번 마치므로 결과가 바깥 단계 2에서 처음 나타난다. 안쪽 루프는 본체를 100번 마치므로 안쪽 단계 101에서 처음으로 결과를 돌려준다.

*8.8.* 각 $`\sigma`에서 $`h_0(\sigma)\sqsubseteq h_1(\sigma)`이므로, $`(h_{n+1}(\sigma))_n`의 모든 상계는 $`(h_n(\sigma))_n`의 상계이고 그 역도 성립한다. 상계의 집합이 같으면 최소 원소도 같다. [정리 7.19](chapter-07/index.html#ch07-s5)로 점별로 마무리한다.

*더 읽을거리 · 출처.* Reynolds, _Theories of Programming Languages_, §§2.3–2.4는 영역과 연속 함수를 정의하고 일반적인 최소 고정점 정리를 증명한다. Nipkow와 Klein, _Concrete Semantics_, §11.1은 루프 의미를 관계로 정의한다. 예제 11.2는 $`\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`을, 예제 11.14는 카운트다운 루프의 근사를, 보조정리 11.13은 연속성을, 정리 10.29는 집합 위 단조 함수의 최소 고정점을 교집합으로 다룬다. Leroy의 컴파일러 검증 강의 `Fixpoints.lean`은 무한히 순증가하는 사슬이 없는 순서에서 최소 원소로부터의 유한 반복으로 최소 고정점을 계산한다. [Reynolds, 목차](https://www.cs.cmu.edu/~jcr/tpl-toc.html) · [Concrete Semantics, §11.1](https://concrete-semantics.org/concrete-semantics.pdf#page=190) · [Leroy의 강의, 고정점](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Fixpoints.lean)

*더 읽을거리 · 특강 S2.* 스터디 진행자의 특강 [S2 (순서, 근사, 고정점)](static/slides/s2/index.html)은 연속 함수에 대한 최소 고정점 정리를 일반적으로 증명하고 이 장의 루프 의미를 그 한 사례로 얻는다.

# 출처와 형식화
%%%
tag := "ch08-notes"
number := false
%%%

Reynolds, _Theories of Programming Languages_, §2.4는 연속 함수에 대한 최소 고정점 정리를 증명하고 이를 써서 루프의 의미를 상태 변환기로 정의한다. 여기서는 루프의 펼침 연산자에 대한 사례를 직접 증명하고 연속성도 함께 검증한다. 정의 8.1, 8.3, 8.5, 8.9는 `PLBook/IMP/Denotation.lean`의 [`unfoldLoop`](lean/Denotation.html#unfoldLoop), [`approx`](lean/Denotation.html#approx), [`CompletedRun`](lean/Denotation.html#CompletedRun), [`loopMeaning`](lean/Denotation.html#loopMeaning)(명령 절 `denote (.WHILE b c) = loopMeaning b (denote c)`)에 대응한다. [Reynolds, 목차](https://www.cs.cmu.edu/~jcr/tpl-toc.html) · [Concrete Semantics, §11.1.2, 185쪽](https://concrete-semantics.org/concrete-semantics.pdf#page=195)

* *보조정리 8.2.* 자체 진술. Lean: [`unfoldLoop_case1`](lean/Denotation.html#unfoldLoop_case1), [`unfoldLoop_case2`](lean/Denotation.html#unfoldLoop_case2), [`unfoldLoop_case3`](lean/Denotation.html#unfoldLoop_case3) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 8.6.* 자체 진술. Lean: [`stageCount_run`](lean/Denotation.html#stageCount_run), [`stageCount_inv`](lean/Denotation.html#stageCount_inv) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 8.7.* 자체 진술; CS 보조정리 11.3에 대응한다. Lean: [`unfoldMono`](lean/Denotation.html#unfoldMono) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 8.8.* 자체 진술. Lean: [`approxIncreasing`](lean/Denotation.html#approxIncreasing) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 8.13.* 원전: Reynolds §2.4를 루프 펼침에 특수화; CS 정리 11.12에 대응한다. Lean: [`loopLeastFixed`](lean/Denotation.html#loopLeastFixed), [`whileDenotationLeastFixed`](lean/Denotation.html#whileDenotationLeastFixed) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 8.15.* 자체 진술; CS 보조정리 11.13에 대응한다. Lean: [`unfoldContinuous`](lean/Denotation.html#unfoldContinuous) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
