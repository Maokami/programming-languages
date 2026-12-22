-- English SHA-256: f237eb413186517c814234123ab301d0857ec6ae3d15843651f56cceb6ea3f70
-- Terminology SHA-256: 839fac1d990a661939d159f3f0e0d2a742ed042688298f28e4f5f926730000b0
import PLBook.Disclosure
import PLBook.IMP.Denotation

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "상태 변환기와 정보 순서" =>
%%%
tag := "ch07"
file := "chapter-07"
%%%

:::chapterGuide
*이 장에서.* 1부 · 표시적 의미론 갈래의 세 장 가운데 첫 장이다([7장](chapter-07/index.html) 상태 변환기 → [8장](chapter-08/index.html) 유한 근사와 최소 고정점 → [9장](chapter-09/index.html) 운영적 의미론과의 대응).

*6장의 한계.* [6장](chapter-06/index.html)은 프로그램 동치를 위해 실행 관계끼리 비교하고 모든 `while` 루프가 펼침 등식을 만족함을 보였지만, 명령의 의미를 부분들의 의미로부터 계산하는 방법은 아직 없었다.

*이어지는 내용.* [8장](chapter-08/index.html)은 이 장의 정보 순서와 최소 상계를 써서 루프 등식의 가장 작은 해를 루프의 의미로 고른다.
:::

*Lean 4* · [Denotation.lean](lean/Denotation.html) (14개 선언; 보조정리 7.4는 Lean에서 정의상 성립)

*동기: 등식에서 의미로.* [6장](chapter-06/index.html#ch06-s6)은 루프 펼침([정리 6.7](chapter-06/index.html#ch06-s2))으로 끝났다. $`W=\mathsf{while}\ b\ \mathsf{do}\ c`라 하면

$$`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}.`

이 식을 $`W`가 양변에 모두 나타나는 등식으로 읽어 보자. 모든 명령에 수학적 의미가 있고, 그 의미가 직접 부분들의 의미로부터 계산되는 대상이라고 하자. 그러면 $`W`의 의미는 이 등식의 _해_여야 한다. 여기서 언어의 의미론을 정의하는 다른 길이 보인다. 추론 규칙으로 실행을 유도하는 대신 각 구문에 수학적 대상, 곧 *표시*를 대응시키고, 루프에는 그 등식의 특별한 해 하나를 의미로 준다. 이것이 *표시적 의미론*이며, 서문의 지도에 있는 세 갈래(운영적·표시적·공리적) 가운데 두 번째다.

이 계획을 실행하려면 두 가지가 필요하다.

* *(R1) 명령마다 대상 하나.* $`c`의 의미는 하나의 수학적 대상이어야 한다. 그래야 의미 사이의 등식이 뜻을 가진다.
* *(R2) 합성성.* $`c;d`의 의미는 $`c`와 $`d`의 구문을 들여다보지 않고 두 의미만으로 계산되어야 한다.

[3장](chapter-03/index.html#ch03-s3)에 (R1)의 후보가 이미 있다. 명령의 결정성([정리 3.7](chapter-03/index.html#ch03-s2)과 [따름정리 3.9](chapter-03/index.html#ch03-s3))에 의해 $`\mathrm{Exec}(c)`는 상태 위의 부분 함수의 그래프다. 명령 `x := x + 1`은 어떤 초기 상태에서 출발해도 최종 상태를 낸다. 명령 `while 0 < x do skip`은 $`\sigma(x)\le0`이면 초기 상태를 그대로 돌려주고, $`\sigma(x)>0`이면 종료하는 실행이 없다. 남은 질문은 둘이다. 최종 상태가 없을 때 의미는 무엇을 돌려주는가? 순차 합성에서 첫 명령이 아무것도 돌려주지 않으면 둘째 명령은 무엇을 하는가? 7.1절과 7.2절이 이 질문에 답한다. 이어서 7.4절과 7.5절은 루프 등식의 해 가운데 _어느_ 것이 올바른지 말하기 위해 [8장](chapter-08/index.html)에 필요한 순서를 세운다.

*표 7.A (명령의 행동을 나타내는 세 가지 방식).*

:::table +header
*
  * 관점
  * 실행 관계 ([2장](chapter-02/index.html))
  * 부분 함수 ([3장](chapter-03/index.html))
  * 상태 변환기 (이 장)
*
  * 대상
  * $`\mathrm{Exec}(c)\subseteq\Sigma\times\Sigma`
  * $`\Sigma\rightharpoonup\Sigma`
  * 전체 함수 $`f_c:\Sigma\to\Sigma_\bot`
*
  * $`\sigma`에서 최종 상태가 없음
  * 첫 성분이 $`\sigma`인 쌍이 없음
  * $`\sigma`에서 정의되지 않음
  * $`f_c(\sigma)=\bot`
*
  * 순차 합성
  * 중간 상태를 거치는 순차 합성 규칙
  * 부분 함수의 합성
  * $`f_d^{\dagger}\circ f_c` (정의 7.5)
*
  * 정의 방식
  * 추론 규칙, 가장 작은 관계
  * 결정성 정리
  * $`c`에 대한 구조적 재귀 (정의 7.6)
*
  * 루프
  * 두 루프 규칙, 높이 제한 없는 유도
  * 관계에서 물려받음
  * 최소 상계 ([8장](chapter-08/index.html))
:::

# 결과와 상태 변환기
%%%
tag := "ch07-s1"
%%%

*직관.* $`W_0`를 `while 0 < x do skip`이라 하자. [A.4](imp-card/index.html#imp-a4)에 따르면 이 가드는 $`\neg(x\le0)`의 약어이므로 $`\sigma(x)>0`일 때에만 참이다. $`\sigma(x)\le0`이면 [A.5](imp-card/index.html#imp-a5)의 루프 탈출 규칙으로 $`\sigma\vdash W_0\Downarrow\sigma`가 성립한다. $`\sigma(x)>0`이면 최종 상태가 없다. 본체 `skip`은 같은 상태를 돌려주고 가드는 계속 참이므로, [2장 §2.4](chapter-02/index.html#ch02-s4)의 최소 높이 논증이 그대로 적용된다. 따라서 $`W_0`의 실행들은 $`\sigma(x)\le0`인 상태에서만 정의된 부분 함수의 그래프를 이룬다. 우리는 나머지 상태에서도 돌려줄 값이 있기를 원한다.

*정의 7.1 (결과).* 상태가 아닌 원소 $`\bot`을 하나 두고 *바닥*이라 읽는다. $`\Sigma_{\bot}=\Sigma\cup\{\bot\}`로 놓는다. *결과*란 $`\Sigma_{\bot}`의 원소, 곧 상태이거나 $`\bot`인 것이다. 명령의 결과로서 $`\bot`은 최종 상태가 없다는 것, 즉 종료하지 않음을 기록한다.

*정의 7.2 (상태 변환기).* *상태 변환기*는 전체 함수 $`f:\Sigma\to\Sigma_{\bot}`이다. 두 상태 변환기 $`f,g`는 모든 상태 $`\sigma`에 대해 $`f(\sigma)=g(\sigma)`일 때 같다. $`f`의 _그래프_는 $`\mathrm{graph}(f)=\{(\sigma,\sigma')\in\Sigma\times\Sigma\mid f(\sigma)=\sigma'\}`이다.

그래프에는 상태의 쌍만 들어간다. $`f`가 $`\bot`을 돌려주는 입력은 그래프에 아무것도 보태지 않는다.

*예 7.3 (부분 루프를 상태 변환기로 쓰기).* $`\sigma(x)\le0`이면 $`\ell(\sigma)=\sigma`, $`\sigma(x)>0`이면 $`\ell(\sigma)=\bot`으로 정의한다. 그러면 $`\mathrm{graph}(\ell)=\mathrm{Exec}(W_0)`이다. [8장](chapter-08/index.html#ch08-s5)은 $`W_0`에 정확히 이 $`\ell`을 의미로 준다.

상태 변환기가 “전체 함수로 적은 부분 함수”라는 말을 다음 보조정리가 정확히 한다.

*보조정리 7.4 (상태 변환기와 부분 함수).* 부분 함수 $`p:\Sigma\rightharpoonup\Sigma`에 대해, $`p`가 정의된 곳에서는 $`\hat p(\sigma)=p(\sigma)`, 그 밖에서는 $`\hat p(\sigma)=\bot`으로 둔다. 상태 변환기 $`f`에 대해 $`\check f`는 $`f(\sigma)\ne\bot`인 $`\sigma`에서만 정의되고 그곳의 값이 $`f(\sigma)`인 부분 함수로 둔다. 그러면 $`p\mapsto\hat p`와 $`f\mapsto\check f`는 서로 역인 전단사이고, $`\mathrm{graph}(\hat p)=\mathrm{graph}(p)`이다.

*증명 전략.* 두 사상이 서로 역이라는 것은 두 합성이 모두 항등 사상이라는 뜻이다. 양쪽이 모두 함수이므로 입력마다 비교하고, 그 입력에서 상태가 나오는지 $`\bot`이 나오는지로 경우를 나눈다. 귀납은 쓰지 않는다.

*증명.*

1. $`p`를 부분 함수라 하자. $`\check{\hat p}`가 $`\sigma`에서 정의될 필요충분조건은 $`\hat p(\sigma)\ne\bot`이고, 이는 다시 $`p`가 $`\sigma`에서 정의되는 것과 동치다. 이때 그 값은 $`\hat p(\sigma)=p(\sigma)`이다. 따라서 $`\check{\hat p}=p`이다.
2. $`f`를 상태 변환기라 하고 $`\sigma`를 고정한다. $`f(\sigma)=\bot`이면 $`\check f`는 $`\sigma`에서 정의되지 않으므로 $`\hat{\check f}(\sigma)=\bot=f(\sigma)`이다. $`f(\sigma)=\sigma_1`이 상태이면 $`\check f(\sigma)=\sigma_1`이고 $`\hat{\check f}(\sigma)=\sigma_1`이다. 따라서 $`\hat{\check f}=f`이다.
3. 그래프의 쌍에서 $`\sigma'`은 상태이므로, $`\hat p(\sigma)=\sigma'`은 $`p`가 $`\sigma`에서 정의되고 그 값이 $`\sigma'`인 것과 동치다. 그러므로 두 그래프는 같다. $`\square`

두 표현은 같은 정보를 담는다. 전체 함수 쪽의 장점은 실용적이다. 상태 변환기는 _모든_ 입력에서 값을 돌려주므로, 그 값을 다른 함수에 넘기고 경우를 나눌 수 있다.

# 루프 없는 명령의 의미
%%%
tag := "ch07-s2"
%%%

*직관.* 명령 $`c` 뒤에 `y := 7`이 온다고 하고, 그 상태 변환기를 $`f_c`라 쓰자. $`f_c(\sigma)`가 상태 $`\sigma_1`이면 순차 합성은 $`\sigma_1[y\mapsto7]`을 돌려주어야 한다. $`f_c(\sigma)=\bot`이면 어떤 상태도 대입에 이르지 못하므로 순차 합성은 $`\bot`을 돌려주어야 한다. 보통의 함수 적용으로는 이를 나타낼 수 없다. `y := 7`의 상태 변환기는 상태만 입력으로 받는데 $`\bot`은 상태가 아니기 때문이다.

*정의 7.5 (엄격 확장과 순차 합성).* 상태 변환기 $`g`의 *엄격 확장* $`g^{\dagger}:\Sigma_{\bot}\to\Sigma_{\bot}`은 다음 두 등식으로 정한다.

$$`g^{\dagger}(\bot)=\bot,\qquad g^{\dagger}(\sigma')=g(\sigma')\quad\text{for every state }\sigma'.`

_엄격_하다는 것은 $`\bot`을 $`\bot`으로 보낸다는 뜻이다. $`f` 다음에 $`g`를 실행하는 *순차 합성*은 상태 변환기 $`g^{\dagger}\circ f`이며, $`(g^{\dagger}\circ f)(\sigma)=g^{\dagger}(f(\sigma))`이다. 먼저 실행되는 상태 변환기를 오른쪽에 쓴다.

*정의 7.6 (루프 없는 명령의 의미).* [2장](chapter-02/index.html#ch02-s1) 문법([A.4](imp-card/index.html#imp-a4))의 명령 가운데 `while`을 포함하지 않는 각 명령 $`c`에 대해, *명령의 의미* $`f_c:\Sigma\to\Sigma_{\bot}`을 $`c`에 대한 *구조적 재귀*로 정의한다.

$$`\begin{aligned}
f_{\mathsf{skip}}(\sigma)&=\sigma, & f_{x:=e}(\sigma)&=\sigma[x\mapsto\mathrm{eval}(e,\sigma)],\\
f_{c;d}&=f_d^{\dagger}\circ f_c, & f_{\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d}(\sigma)&=\begin{cases}f_c(\sigma)&B(b,\sigma)=\mathsf{true}\\ f_d(\sigma)&B(b,\sigma)=\mathsf{false}.\end{cases}
\end{aligned}`

각 절은 직접 부분들의 의미만 쓴다. 이것이 합성성, 곧 요구 (R2)다. [8장](chapter-08/index.html#ch08-s4)은 루프에 대한 절을 하나 더하고 이 네 절은 그대로 둔다. 루프 없는 명령은 결코 $`\bot`을 돌려주지 않는다(연습문제 7.5). $`\bot`은 루프를 통해서만 들어오며, 그래서 이 장의 예들은 예 7.3의 $`\ell`을 빌려 쓴다.

*예 7.7 (두 대입을 잇는 경우와 앞 명령이 끝나지 않는 경우).* [2장 §2.3](chapter-02/index.html#ch02-s3)의 `x := 1; y := x + 3`을 $`x\ne y`로 두고 살펴보자. $`\sigma_1=\sigma[x\mapsto1]`로 놓으면

$$`f_{x:=1;\,y:=x+3}(\sigma)=f_{y:=x+3}^{\dagger}(\sigma_1)=f_{y:=x+3}(\sigma_1)=\sigma_1[y\mapsto4].`

가운데 단계에서는 $`\sigma_1`이 상태이므로 정의 7.5의 둘째 등식을 썼다. 결과는 2장 유도의 최종 상태와 같다. 이번에는 앞 명령의 의미를 $`\ell`로, $`g`를 `y := 7`의 의미로 두자(역시 $`x\ne y`). 순차 합성 $`g^{\dagger}\circ\ell`은 $`\sigma(x)\le0`이면 $`\sigma[y\mapsto7]`을 돌려준다. $`\sigma(x)>0`이면 $`g^{\dagger}(\bot)=\bot`을 돌려준다. 이때는 $`g`를 적용하지 않는다.

# 순차 합성의 결합법칙
%%%
tag := "ch07-s3"
%%%

*직관.* $`x\ne y`라 하고 $`f=\ell`, $`g`를 `y := 7`의 의미, $`h`를 `x := x - 1`의 의미로 두자. $`\sigma(x)=0`인 상태에서 묶음 $`h^{\dagger}\circ(g^{\dagger}\circ f)`는 먼저 $`g^{\dagger}(\sigma)=\sigma[y\mapsto7]`을 만들고 $`\sigma[y\mapsto7][x\mapsto-1]`을 돌려준다. 묶음 $`(h^{\dagger}\circ g)^{\dagger}\circ f`는 상태 $`\sigma`에 $`(h^{\dagger}\circ g)^{\dagger}`를 적용해 $`h^{\dagger}(g(\sigma))`, 곧 같은 상태를 돌려준다. $`\sigma(x)=1`인 상태에서는 $`f(\sigma)=\bot`이므로 두 묶음 모두 $`g`나 $`h`를 보지 않고 $`\bot`을 돌려준다.

*정리 7.8 (순차 합성의 결합법칙).* 모든 상태 변환기 $`f,g,h`에 대해

$$`h^{\dagger}\circ(g^{\dagger}\circ f)=(h^{\dagger}\circ g)^{\dagger}\circ f.`

우변의 $`h^{\dagger}\circ g`는 상태를 결과로 보내므로 상태 변환기이고, 따라서 엄격 확장을 가진다.

*증명 전략.* 정의 7.2에 따라 상태 변환기의 상등은 상태마다 확인한다. 한 상태를 고정하면 중요한 미지수는 결과 $`f(\sigma)` 하나뿐이고, 정의 7.1에 따라 그것은 $`\bot`이거나 상태다. 따라서 두 경우로 나누면 충분하다. 귀납할 재귀 구조는 없다.

*증명.* 모든 상태 $`\sigma`에 대해 $`h^{\dagger}(g^{\dagger}(f(\sigma)))=(h^{\dagger}\circ g)^{\dagger}(f(\sigma))`를 보이면 된다. $`\sigma`를 고정한다.

*경우 1 ($`f(\sigma)=\bot`: 앞부분이 종료하지 않는다).*

1. 좌변은 $`h^{\dagger}(g^{\dagger}(\bot))`이다. $`g`에 대한 정의 7.5의 첫째 등식으로 $`g^{\dagger}(\bot)=\bot`이다.
2. $`h`에 대한 첫째 등식으로 $`h^{\dagger}(\bot)=\bot`이므로 좌변은 $`\bot`이다.
3. 우변은 $`(h^{\dagger}\circ g)^{\dagger}(\bot)`이고, 상태 변환기 $`h^{\dagger}\circ g`에 대한 첫째 등식으로 $`\bot`이다.
4. 양변 모두 $`\bot`이다.

*경우 2 ($`f(\sigma)=\sigma_1`이 상태: 앞부분이 종료한다).*

1. $`\sigma_1`에서 $`g`에 대한 둘째 등식으로 $`g^{\dagger}(\sigma_1)=g(\sigma_1)`이므로 좌변은 $`h^{\dagger}(g(\sigma_1))`이다.
2. $`\sigma_1`에서 $`h^{\dagger}\circ g`에 대한 둘째 등식으로 우변은 $`(h^{\dagger}\circ g)(\sigma_1)`이다.
3. $`\circ`의 정의로 $`(h^{\dagger}\circ g)(\sigma_1)=h^{\dagger}(g(\sigma_1))`이다.
4. 양변 모두 $`h^{\dagger}(g(\sigma_1))`이다.

모든 상태에서 양변이 일치한다. $`\square`

:::disclosure
Lean 4 형식화 · sequencingAssoc

```signature
theorem PLBook.IMP.sequencingAssoc (f g h : PLBook.IMP.Meaning) :
    PLBook.IMP.extend h ∘ (PLBook.IMP.extend g ∘ f) =
      PLBook.IMP.extend (PLBook.IMP.extend h ∘ g) ∘ f
```

`funext s`로 상태를 고정하고 `cases f s`로 경우를 나누면, `none` 가지와 `some` 가지 모두 `rfl`로 정의상 계산된다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#sequencingAssoc)
:::

경우 2에서는 $`g(\sigma_1)`이 상태인지 $`\bot`인지 묻지 않는다. 그 값이 무엇이든 양변이 이미 같은 식 $`h^{\dagger}(g(\sigma_1))`이 되었기 때문이다. $`g(\sigma_1)`로도 경우를 나누면 옳기는 하지만 더 긴 증명이 된다. 또한 두 경우를 합치면 $`\Sigma_{\bot}` 위의 함수로서 $`(h^{\dagger}\circ g)^{\dagger}=h^{\dagger}\circ g^{\dagger}`임을 알 수 있다. 보통의 합성은 결합법칙을 만족하므로, 정리 7.8의 내용은 이 항등식이 전부다.

*따름정리 7.9 (명령 순차 합성의 결합법칙).* 모든 루프 없는 명령 $`c_1,c_2,c_3`에 대해 $`f_{(c_1;c_2);c_3}=f_{c_1;(c_2;c_3)}`이다.

*증명.*

1. 정의 7.6의 순차 합성 절을 두 번 적용하면 $`f_{(c_1;c_2);c_3}=f_{c_3}^{\dagger}\circ(f_{c_2}^{\dagger}\circ f_{c_1})`이다.
2. 마찬가지로 $`f_{c_1;(c_2;c_3)}=(f_{c_3}^{\dagger}\circ f_{c_2})^{\dagger}\circ f_{c_1}`이다.
3. $`f=f_{c_1}`, $`g=f_{c_2}`, $`h=f_{c_3}`으로 둔 정리 7.8이 둘을 같게 만든다. $`\square`

:::disclosure
Lean 4 형식화 · commandSequencingAssoc

```signature
theorem PLBook.IMP.commandSequencingAssoc
    (a b c : PLBook.IMP.com)
    (_ : PLBook.IMP.LoopFree a) (_ : PLBook.IMP.LoopFree b) (_ : PLBook.IMP.LoopFree c) :
    PLBook.IMP.denote (.SEQ (.SEQ a b) c) = PLBook.IMP.denote (.SEQ a (.SEQ b c))
```

`sequencingAssoc`에 `denote a`, `denote b`, `denote c`를 그대로 적용한다. 순차 합성 절은 모든 명령에서 동일하므로 `LoopFree` 가정은 증명 항에서 쓰이지 않는다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#commandSequencingAssoc)
:::

증명은 순차 합성 절만 쓰므로, [8장](chapter-08/index.html)에서 루프의 의미를 정의하고 나면 모든 명령에 그대로 적용된다. 두 명령은 구문 트리로서는 다르지만 의미는 같다.

*표 7.B (순차 합성의 재묶기: 운영적 증명과 표시적 증명).*

:::table +header
*
  * 관점
  * 운영적 ([2장](chapter-02/index.html#ch02-s7), 유도의 재묶기)
  * 표시적 (따름정리 7.9)
*
  * 비교하는 대상
  * $`(c_1;c_2);c_3`와 $`c_1;(c_2;c_3)`의 유도 트리
  * 함수 $`\Sigma\to\Sigma_\bot` 두 개
*
  * 핵심 단계
  * 순차 합성 규칙을 두 번 역전하고 두 중간 상태를 중심으로 다시 조립
  * 정의 7.6을 펼치고 정리 7.8 적용
*
  * 종료하지 않음
  * 유도가 없으므로 옮길 것이 없음
  * $`g^{\dagger}(\bot)=\bot`이 처리
*
  * 귀납 필요 여부
  * 불필요 (역전만 사용)
  * 불필요 ($`f(\sigma)`로 경우 나누기)
:::

예 7.3의 루프 `while 0 < x do skip`의 의미는 $`\ell`이다. 뒤에 `y := x + 3`을 붙이면 무엇이 달라질까? 대입의 의미를 $`g`라 하고 $`f=g^\dagger\circ\ell`로 놓자. $`x\ne y`라 하고 두 입력을 $`\sigma_i=\sigma[x\mapsto i]`로 나타내자.

:::table +header
*
  * $`\sigma_i(x)`
  * $`\ell(\sigma_i)`
  * $`f(\sigma_i)`
*
  * $`0`
  * $`\sigma_0`
  * $`\sigma_0[y\mapsto3]`
*
  * $`1`
  * $`\bot`
  * $`\bot`
:::

한 칸에는 결과 하나가 들어 있다. $`x=0`이면 루프를 바로 빠져나와 대입으로 $`y=3`을 얻는다. $`x=1`이면 루프가 끝나지 않는다. 마지막 열을 모든 입력에 걸쳐 읽으면 $`f`가 나타내는 부분 함수가 보인다. 그 그래프에는 $`(\sigma_0,\sigma_0[y\mapsto3])`이 들어간다. $`\sigma_1`으로 시작하는 쌍은 없다.

처음 읽을 때는 이 쌍을 따라 보조정리 7.12와 정리 7.19를 읽자. 근사를 개선해도 이미 찾은 쌍은 모두 남아야 한다. 증가하는 함수열의 최소 상계는 어느 한 단계에서라도 나타난 쌍을 모두 모아 얻는다. 두 번째로 읽을 때는 한 번 나타난 쌍이 왜 계속 남는지 보조정리 7.17로 설명해 보자.

# 정보 순서
%%%
tag := "ch07-s4"
%%%

*직관.* $`\sigma(x)=0`이면 $`f(\sigma)=\sigma`, 아니면 $`f(\sigma)=\bot`이라 하자. $`\sigma(x)\in\{0,1\}`이면 $`f'(\sigma)=\sigma`, 아니면 $`f'(\sigma)=\bot`이라 하자. $`f`가 상태를 돌려주는 곳에서는 $`f'`도 같은 상태를 돌려주고, $`f'`는 더 많은 입력에서 상태를 돌려준다. 이때 $`f'`가 $`f`보다 _더 정의되어 있다_고 한다. 반면 $`\sigma(x)=0`인 상태에서 $`\sigma[y\mapsto\sigma(y)+1]`을 돌려주는 상태 변환기는 $`f`가 이미 내놓은 결과를 바꾼다. 따라서 이 변환기와 $`f`는 비교할 수 없다.

*정의 7.10 (정보 순서).* 결과 $`r,r'`에 대해

$$`r\sqsubseteq r'\quad:\Longleftrightarrow\quad r=\bot\ \text{or}\ r=r'.`

$`r\sqsubseteq r'`은 “$`r`은 $`r'`보다 덜 정의되어 있거나 같다”로 읽는다. 상태 변환기에 대해서는 모든 상태 $`\sigma`에서 $`f(\sigma)\sqsubseteq f'(\sigma)`일 때 $`f\sqsubseteq f'`로 정한다(_점별_ 순서). 가장 작은 결과는 $`\bot`이다. 서로 다른 두 상태는 비교할 수 없다. 가장 작은 상태 변환기는 어디서나 $`\bot`을 돌려준다.

*보조정리 7.11 (부분 순서).* $`\sqsubseteq`은 결과 위에서 반사적·반대칭적·추이적이며, 따라서 상태 변환기 위에서도 그렇다.

*증명.* 왼쪽 결과가 $`\bot`인지로 경우를 나눈다.

1. 반사성: $`r=r`이다.
2. 반대칭성: $`r\sqsubseteq r'`이고 $`r'\sqsubseteq r`라 하자. $`r\ne\bot`이면 $`r=r'`이다. $`r=\bot`이면 $`r'\sqsubseteq\bot`에서 $`r'=\bot` 또는 $`r'=r`이므로 어느 쪽이든 $`r'=r`이다.
3. 추이성: $`r\sqsubseteq r'\sqsubseteq r''`이라 하자. $`r=\bot`이면 끝난다. 아니면 $`r=r'`이므로 $`r'\sqsubseteq r''`이 곧 원하는 결론이다.
4. 상태 변환기에 대해서는 각 성질이 모든 상태에서 성립하므로 점별로 성립한다. $`\square`

:::disclosure
Lean 4 형식화 · `flatLe_refl`, `flatLe_antisymm`, `flatLe_trans`, `meaningLe_refl`, `meaningLe_antisymm`, `meaningLe_trans`

```signature
theorem PLBook.IMP.flatLe_refl (a : PLBook.IMP.Outcome) : PLBook.IMP.FlatLe a a
```

```signature
theorem PLBook.IMP.flatLe_antisymm {a b : PLBook.IMP.Outcome}
    (h₁ : PLBook.IMP.FlatLe a b) (h₂ : PLBook.IMP.FlatLe b a) : a = b
```

```signature
theorem PLBook.IMP.flatLe_trans {a b c : PLBook.IMP.Outcome}
    (h₁ : PLBook.IMP.FlatLe a b) (h₂ : PLBook.IMP.FlatLe b c) : PLBook.IMP.FlatLe a c
```

```signature
theorem PLBook.IMP.meaningLe_refl (f : PLBook.IMP.Meaning) : PLBook.IMP.MeaningLe f f
```

```signature
theorem PLBook.IMP.meaningLe_antisymm {f g : PLBook.IMP.Meaning}
    (h₁ : PLBook.IMP.MeaningLe f g) (h₂ : PLBook.IMP.MeaningLe g f) : f = g
```

```signature
theorem PLBook.IMP.meaningLe_trans {f g h : PLBook.IMP.Meaning}
    (h₁ : PLBook.IMP.MeaningLe f g) (h₂ : PLBook.IMP.MeaningLe g h) : PLBook.IMP.MeaningLe f h
```

평탄 순서의 각 법칙은 `FlatLe`의 논리합을 경우 분석으로 처리하고, 점별 순서의 세 법칙은 이를 상태마다 들어 올린다(반대칭성은 `funext`를 사용한다). [`flatLe_refl`](lean/Denotation.html#flatLe_refl) · [`flatLe_antisymm`](lean/Denotation.html#flatLe_antisymm) · [`flatLe_trans`](lean/Denotation.html#flatLe_trans) · [`meaningLe_refl`](lean/Denotation.html#meaningLe_refl) · [`meaningLe_antisymm`](lean/Denotation.html#meaningLe_antisymm) · [`meaningLe_trans`](lean/Denotation.html#meaningLe_trans)
:::

다음 보조정리는 정보 순서와 부분 함수를 정확히 잇는다. 위로 올라간다는 것은 _그래프에 쌍을 더할 뿐 이미 있는 쌍을 바꾸지 않는다_는 뜻이다.

*보조정리 7.12 (정보 순서는 그래프 포함이다).* $`f\sqsubseteq f'`일 필요충분조건은 $`\mathrm{graph}(f)\subseteq\mathrm{graph}(f')`이다. 보조정리 7.4로 바꾸어 말하면, $`\check f`가 $`\check{f'}`의 제한이라는 것과 같다.

*증명.*

1. ($`\Rightarrow`) $`(\sigma,\sigma')\in\mathrm{graph}(f)`라 하자. 그러면 $`f(\sigma)=\sigma'\ne\bot`이므로, $`f(\sigma)\sqsubseteq f'(\sigma)`에서 $`f'(\sigma)=\sigma'`이 나온다.
2. ($`\Leftarrow`) $`\sigma`를 고정한다. $`f(\sigma)=\bot`이면 $`f(\sigma)\sqsubseteq f'(\sigma)`이다. 아니면 $`f(\sigma)=\sigma'`이고 쌍 $`(\sigma,\sigma')`이 $`\mathrm{graph}(f)\subseteq\mathrm{graph}(f')`에 속하므로 $`f'(\sigma)=\sigma'=f(\sigma)`이다. $`\square`

:::disclosure
Lean 4 형식화 · `meaningLe_iff_graph`

```signature
theorem PLBook.IMP.meaningLe_iff_graph (f f' : PLBook.IMP.Meaning) :
    PLBook.IMP.MeaningLe f f' ↔ ∀ s t, f s = some t → f' s = some t
```

정방향은 `f s = none`이 `f s = some t`와 모순됨을 배제하고, 역방향은 `cases f s`로 `none`(`Or.inl rfl`)과 `some t` 경우를 나눈다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#meaningLe_iff_graph)
:::

*보조정리 7.13 (중간 상태).* $`(\sigma,\sigma')\in\mathrm{graph}(g^{\dagger}\circ f)`일 필요충분조건은 $`(\sigma,\sigma_1)\in\mathrm{graph}(f)`이고 $`(\sigma_1,\sigma')\in\mathrm{graph}(g)`인 상태 $`\sigma_1`이 존재하는 것이다. 곧 순차 합성의 그래프는 두 그래프의 관계 합성이다.

*증명.* $`f(\sigma)`로 경우를 나눈다.

1. $`f(\sigma)=\bot`이면 $`g^{\dagger}(f(\sigma))=\bot`이므로 좌변이 성립하지 않는다. 또 $`f(\sigma)=\sigma_1`인 $`\sigma_1`이 없으므로 우변도 성립하지 않는다.
2. $`f(\sigma)=\sigma_1`이면 $`g^{\dagger}(f(\sigma))=g(\sigma_1)`이다. 양변 모두 $`g(\sigma_1)=\sigma'`을 말하며, 증인은 반드시 $`\sigma_1`이다. $`\square`

:::disclosure
Lean 4 형식화 · intermediateStore

```signature
theorem PLBook.IMP.intermediateStore
    (g h : PLBook.IMP.Meaning) (s t : PLBook.IMP.store) :
    PLBook.IMP.extend h (g s) = some t ↔ ∃ m, g s = some m ∧ h m = some t
```

한 줄의 경우 분석 `cases g s <;> simp [extend]`로 `none`과 `some m`을 모두 처리한다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#intermediateStore)
:::

이 보조정리는 [A.5](imp-card/index.html#imp-a5)의 순차 합성 규칙과 모양이 같다. 중간 상태 하나가 두 부분을 잇는다. [9장](chapter-09/index.html)은 이 보조정리로 $`f_c`와 $`\mathrm{Exec}(c)`를 비교한다.

*보조정리 7.14 (순차 합성은 순서를 보존한다).* $`f\sqsubseteq f'`이고 $`g\sqsubseteq g'`이면 $`g^{\dagger}\circ f\sqsubseteq {g'}^{\dagger}\circ f'`이다.

*증명 전략.* 보조정리 7.12에 따라 그래프의 쌍을 옮기는 것으로 충분하고, 보조정리 7.13은 순차 합성의 쌍 하나를 각 부분의 쌍 하나씩으로 줄인다.

:::disclosure
심화 읽기 · 순차 합성의 그래프에서 쌍 옮기기

*증명.*

1. $`(\sigma,\sigma')\in\mathrm{graph}(g^{\dagger}\circ f)`라 하자. 보조정리 7.13으로 $`f(\sigma)=\sigma_1`이고 $`g(\sigma_1)=\sigma'`인 $`\sigma_1`이 있다.
2. 보조정리 7.12와 $`f\sqsubseteq f'`로 $`f'(\sigma)=\sigma_1`이고, $`g\sqsubseteq g'`로 $`g'(\sigma_1)=\sigma'`이다.
3. 보조정리 7.13으로 $`(\sigma,\sigma')\in\mathrm{graph}({g'}^{\dagger}\circ f')`이다.
4. 보조정리 7.12로 포함 관계를 다시 $`\sqsubseteq`로 바꾼다. $`\square`
:::

:::disclosure
Lean 4 형식화 · sequencingMono

```signature
theorem PLBook.IMP.sequencingMono
    {f f' g g' : PLBook.IMP.Meaning}
    (hf : PLBook.IMP.MeaningLe f f') (hg : PLBook.IMP.MeaningLe g g') :
    PLBook.IMP.MeaningLe (PLBook.IMP.extend g ∘ f) (PLBook.IMP.extend g' ∘ f')
```

`intermediateStore`로 중간 상태를 꺼내고 `hf`와 `hg`로 두 성분을 옮긴 뒤 다시 `intermediateStore`로 묶는다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#sequencingMono)
:::

순차 합성이 이미 내놓은 상태 결과는 어느 부분이 더 정의되더라도 살아남는다. [8장](chapter-08/index.html)은 단계마다 더 정의되는 상태 변환기들로 루프의 의미를 세우는데, 그 열이 증가하는 열로 유지되는 것은 보조정리 7.14 덕분이다.

*표 7.C ($`\bot`의 두 가지 읽기).*

:::table +header
*
  * 관점
  * 의미 $`f_c(\sigma)` 안의 $`\bot` (이 장)
  * 근사 안의 $`\bot` ([8장](chapter-08/index.html))
*
  * 읽는 법
  * 최종 상태 없음: 종료하지 않음
  * 이 단계에서는 아직 최종 상태를 모름
*
  * 나중에 상태가 될 수 있는가?
  * 아니다. $`f_c`는 확정된 함수다
  * 그렇다. 뒤의 단계가 바꿀 수 있다
*
  * 순서에서의 역할
  * 고정된 함수의 바닥 결과
  * 증가하는 열의 잠정적 출발점
:::

*표 7.D (정보 순서와 정밀도 순서).*

:::table +header
*
  * 관점
  * 정보 순서 (정의 7.10)
  * 정밀도 순서 (추상 해석, [부록 A.4](appendix-a4/index.html))
*
  * 위로 올라가면
  * 정보가 늘어난다: $`\bot`이 상태가 된다
  * 정보를 잊는다: 알려진 정수가 “모름”이 된다
*
  * 최소 / 최대 원소
  * $`\bot`이 최소
  * 빈 추상 상태가 최대
*
  * 쓰임
  * 루프의 의미를 최소 상계로 정의
  * 모든 실행을 건전하게 과대 근사
:::

# 최소 상계
%%%
tag := "ch07-s5"
%%%

*정의 7.15 (증가하는 열, 상계, 최소 상계).* 결과의 열 $`r_0,r_1,\ldots`이 모든 $`n`에 대해 $`r_n\sqsubseteq r_{n+1}`이면 *증가하는 열*이라 한다. 모든 $`n`에 대해 $`r_n\sqsubseteq r'`인 결과 $`r'`을 *상계*라 한다. 모든 상계보다 아래에 있는 상계를 *최소 상계*라 한다. 반대칭성(보조정리 7.11)에 의해 최소 상계는 많아야 하나이며, $`\bigsqcup_n r_n`으로 쓴다. 상태 변환기의 열에 대해서도 점별 순서로 같은 용어를 쓴다.

*예 7.16 (증가하는 열과 증가하지 않는 열).* 상태 $`\sigma'`에 대해 열 $`\bot,\bot,\sigma',\sigma',\ldots`은 증가하며 최소 상계는 $`\sigma'`이다. 서로 다른 상태 $`\sigma',\sigma''`에 대해 열 $`\bot,\sigma',\sigma'',\ldots`은 $`\sigma'\not\sqsubseteq\sigma''`이므로 증가하지 않는다.

*보조정리 7.17 (결과의 증가하는 열).* $`r_0\sqsubseteq r_1\sqsubseteq\cdots`이 결과의 증가하는 열이라고 하자. 그러면 다음 둘 중 하나다. 모든 $`n`에 대해 $`r_n=\bot`이고 이때 $`\bigsqcup_n r_n=\bot`이다. 또는 첨자 $`k`와 상태 $`\sigma'`이 있어 $`n<k`이면 $`r_n=\bot`, $`n\ge k`이면 $`r_n=\sigma'`이고, 이때 $`\bigsqcup_n r_n=\sigma'`이다.

*증명 전략.* 이 순서에서 증가하는 열은 많아야 한 번, $`\bot`에서 상태로 바뀔 수 있다. 처음 나타나는 상태를 최소 첨자 논증으로 찾고, $`n\ge k`에 대한 귀납으로 그 상태가 유지됨을 보인다.

:::disclosure
심화 읽기 · 처음으로 상태를 돌려주는 단계 찾기

*증명.*

1. 모든 $`r_n`이 $`\bot`이면 $`\bot`은 상계이고 모든 결과보다 아래에 있으므로 최소 상계다.
2. 그렇지 않으면 $`r_k`가 상태인 가장 작은 첨자를 $`k`라 하고 $`\sigma'=r_k`로 둔다. 그러면 $`n<k`에 대해 $`r_n=\bot`이다.
3. $`n\ge k`에 대해 $`P(n)\coloneqq(r_n=\sigma')`을 $`k`부터의 귀납으로 증명한다. $`P(k)`는 선택에 의해 성립한다. $`P(n)`이면 $`\sigma'=r_n\sqsubseteq r_{n+1}`이고 $`\sigma'\ne\bot`이므로 $`r_{n+1}=\sigma'`이다.
4. 모든 $`r_n`은 $`\bot`이거나 $`\sigma'`이므로 $`\sigma'`은 상계다.
5. 임의의 상계 $`r'`은 $`\sigma'=r_k\sqsubseteq r'`을 만족한다. 따라서 $`\sigma'`이 최소다. $`\square`
:::

:::disclosure
Lean 4 형식화 · outcomeChainCases

```signature
theorem PLBook.IMP.outcomeChainCases
    (r : Nat → PLBook.IMP.Outcome)
    (inc : ∀ n, PLBook.IMP.FlatLe (r n) (r (n + 1))) :
    ((∀ n, r n = none) ∧ PLBook.IMP.IsLub r none) ∨
    ∃ k t, (∀ n, n < k → r n = none) ∧ (∀ n, k ≤ n → r n = some t) ∧
      PLBook.IMP.IsLub r (some t)
```

모든 `r n`이 `none`인지 고전 논리로 나누고, 정의된 항이 있는 경우 강귀납으로 최초 반환 첨자 `k`를 찾은 뒤 단조성으로 모든 `n ≥ k`에서 `r n = some t`가 유지됨을 보인다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#outcomeChainCases)
:::

*예 7.18 (상태에 따라 달라지는 첨자).* 상태 변환기에서는 첨자 $`k`가 상태에 따라 달라질 수 있다. $`\lvert\sigma(x)\rvert<n`이면 $`g_n(\sigma)=\sigma`, 아니면 $`g_n(\sigma)=\bot`으로 두자. 그러면 $`g_0`은 가장 작은 상태 변환기이고 $`g_n\sqsubseteq g_{n+1}`이다. 한 상태를 고정하자. $`n\le\lvert\sigma(x)\rvert`일 때 $`g_n(\sigma)=\bot`이고 $`n=\lvert\sigma(x)\rvert+1`부터는 $`g_n(\sigma)=\sigma`이다. 보조정리 7.17에 따르면 이 상태에서 최소 상계는 $`\sigma`이다. 따라서 함수열의 최소 상계는 항등 함수다. 하지만 어떤 $`g_n` 하나도 그것과 같지 않다. $`\sigma(x)=n`인 상태에서 $`g_n`은 여전히 $`\bot`을 돌려주기 때문이다.

*정리 7.19 (상태 변환기의 최소 상계).* 상태 변환기의 증가하는 열 $`g_0\sqsubseteq g_1\sqsubseteq\cdots`은 모두 최소 상계를 가지며, 그것은 상태마다 계산된다.

$$`\Bigl(\bigsqcup_n g_n\Bigr)(\sigma)=\bigsqcup_n g_n(\sigma).`

*증명.*

1. 각 $`\sigma`에서 점별 순서에 의해 $`g_0(\sigma)\sqsubseteq g_1(\sigma)\sqsubseteq\cdots`은 증가하는 열이다. 보조정리 7.17이 그 최소 상계를 주며, 이를 $`g(\sigma)`라 한다.
2. 그러면 모든 $`n,\sigma`에 대해 $`g_n(\sigma)\sqsubseteq g(\sigma)`이므로 $`g`는 상계다.
3. $`h`가 임의의 상계이면 $`h(\sigma)`는 결과 $`g_n(\sigma)`들의 상계이므로 모든 $`\sigma`에 대해 $`g(\sigma)\sqsubseteq h(\sigma)`, 곧 $`g\sqsubseteq h`이다. $`\square`

:::disclosure
Lean 4 형식화 · `chainSup_isLub`

```signature
theorem PLBook.IMP.chainSup_isLub
    (g : Nat → PLBook.IMP.Meaning)
    (inc : ∀ n, PLBook.IMP.MeaningLe (g n) (g (n + 1))) :
    (∀ n, PLBook.IMP.MeaningLe (g n) (PLBook.IMP.chainSup g)) ∧
    (∀ f, (∀ n, PLBook.IMP.MeaningLe (g n) f) → PLBook.IMP.MeaningLe (PLBook.IMP.chainSup g) f) ∧
    ∀ s, PLBook.IMP.chainSup g s = PLBook.IMP.outcomeSup (fun n ↦ g n s) ∧
      PLBook.IMP.IsLub (fun n ↦ g n s) (PLBook.IMP.chainSup g s)
```

각 상태 `s`에서 결과 수준의 최소 상계 `outcomeSup_isLub`를 적용하고, 상계·최소성·점별 특성화를 하나로 묶는다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#chainSup_isLub)
:::

# 범위, 반례, 그리고 8장으로 가는 다리
%%%
tag := "ch07-s6"
%%%

*범위.* 상태 변환기는 입력마다 결과를 하나 가진다. IMP가 결정적이기 때문에([3장](chapter-03/index.html#ch03-s2)) 이 방식이 통한다. 비결정적 선택이 있는 언어에서는 입력마다 결과의 집합이 필요하고, 순서와 최소 상계도 그에 맞게 바뀐다(해답과 더 읽을거리 참고).

*루프 등식.* 가드 $`b`와 본체의 의미 $`f_c`에 대해 상태 변환기 위의 *펼침 연산자*를 다음과 같이 정의한다.

$$`F(g)(\sigma)=\begin{cases}g^{\dagger}(f_c(\sigma))&B(b,\sigma)=\mathsf{true}\\ \sigma&B(b,\sigma)=\mathsf{false}.\end{cases}`

이는 $`\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}`에 대한 정의 7.6의 절에서, 아직 모르는 $`W`의 의미를 $`g`로 바꾼 것이다. [6장](chapter-06/index.html#ch06-s2)의 루프 펼침은 $`W`의 의미가 $`f_W=F(f_W)`를 만족해야 한다고 말한다.

*예 7.20 (등식만으로는 의미가 정해지지 않는다).* $`b=\mathsf{true}`, $`c=\mathsf{skip}`으로 두자. 모든 상태 변환기 $`g`와 모든 $`\sigma`에 대해 $`F(g)(\sigma)=g^{\dagger}(f_{\mathsf{skip}}(\sigma))=g^{\dagger}(\sigma)=g(\sigma)`이다. 따라서 _모든_ 상태 변환기가 이 등식의 해다. 운영적으로 보면 `while true do skip`은 어떤 상태에서 출발해도 종료하는 실행이 없으므로, 의도한 의미는 어디서나 $`\bot`인 상태 변환기, 곧 정보 순서에서 _가장 작은_ 해다.

:::disclosure
Lean 4 형식화 · `trueSkip_every_fixed`

```signature
theorem PLBook.IMP.trueSkip_every_fixed (g : PLBook.IMP.Meaning) :
    PLBook.IMP.unfoldLoop .TRUE (PLBook.IMP.denote .SKIP) g = g
```

`funext s`를 적용한 뒤 `unfoldLoop`, `beval`, `denote`, `extend`를 단순화하면 곧바로 `g s`로 줄어든다. [Denotation.lean에서 전체 증명 보기](lean/Denotation.html#trueSkip_every_fixed)
:::

[8장](chapter-08/index.html)은 이 관찰을 정의로 바꾼다. 가장 작은 상태 변환기에서 출발해 $`F`를 거듭 적용하고, 보조정리 7.14로 각 단계가 증가하는 열을 이룸을 보이고, 정리 7.19로 그 최소 상계를 취한 뒤, 이것이 $`F`의 최소 고정점임을 증명한다. 이어서 [9장](chapter-09/index.html)은 그 그래프가 $`\mathrm{Exec}(W)`임을 보인다.

# 연습문제
%%%
tag := "ch07-s7"
number := false
%%%

*7.1.* 결과 위의 _비교 관계_ $`\preceq`을 다음과 같이 제안한다. 모든 결과 $`r`에 대해 $`\bot\preceq r`이고, 상태끼리는 $`\sigma'(x)\le\sigma''(x)`일 때 $`\sigma'\preceq\sigma''`이며, 그 밖에는 성립하지 않는다. 이를 상태 변환기로 점별 확장한다. (a) $`\preceq`이 반사적이고 추이적이지만 반대칭적이지 않아 원순서에 그침을 보여라. (b) (a)와 별개로, $`f\preceq f'`이 $`f'`가 $`f`의 상태 결과를 바꾸는 것을 허용함을 보이고, 보조정리 7.14의 어느 단계가 실패하는지 찾아라.

*7.2.* skip의 의미가 순차 합성의 항등원임을 증명하라. 곧 모든 상태 변환기 $`f`에 대해 $`f^{\dagger}\circ f_{\mathsf{skip}}=f`이고 $`f_{\mathsf{skip}}^{\dagger}\circ f=f`임을 보여라. $`f`가 $`\bot`을 돌려주는 상태를 명시적으로 다루어라.

*7.3.* $`g\ne g'`이지만 $`g^{\dagger}\circ f={g'}^{\dagger}\circ f`인 상태 변환기 $`f`, $`g`, $`g'`을 찾아라. 그리고 $`g`와 $`g'`이 달라지는 상태들에 대한 필요충분조건을 진술하라.

*7.4.* §7.3의 직관에서 $`\sigma(x)=0`인 상태를 두고, $`g`를 어디서나 $`\bot`인 상태 변환기로 바꾸어라. 두 묶음을 계산하고 $`\bot`이 처음 나타나는 곳을 표시하라. 이것이 정리 7.8의 경우 2에서 $`g(\sigma_1)`로 경우를 나눌 필요가 없다는 언급과 어떻게 맞아떨어지는지 설명하라.

*7.5.* 모든 루프 없는 명령 $`c`와 모든 상태 $`\sigma`에 대해 $`f_c(\sigma)`가 상태임을 *구조적 귀납법*으로 증명하라.

*7.6.* 보조정리 7.4와 7.13을 써서, 부분 함수 $`p,q`에 대해 $`\widehat{q\circ p}=\hat q^{\dagger}\circ\hat p`임을 보여라. 여기서 $`q\circ p`는 부분 함수의 합성이다.

*심화 문제.* 두 상태 변환기 $`f,g`는 비교 가능하지 않을 수 있다. 두 변환기가 공통 상계를 가질 필요충분조건을 정확히 밝히고, 그 경우 최소 상계를 구성하라. 증가하는 열을 다루는 보조정리 7.17의 조건과 비교하라.

::::proofExercise
한 상태 $`\sigma`에서 정리 7.8의 결합법칙을 증명하라. $`f(\sigma)=\bot`일 때와 $`f(\sigma)=\sigma_1`일 때 두 묶음을 비교하라.

:::disclosure
증명 개요

두 상태 변환기는 모든 상태에서 값이 같을 때 같다. $`\sigma`를 고정하고 결과 $`f(\sigma)`로 경우를 나눈다. 각 경우에서 엄격 확장의 두 등식을 적용해 양변이 같은 식이 될 때까지 전개한다. 귀납은 필요 없다.
:::
::::

# 세미나 읽기
%%%
tag := "ch07-s8"
number := false
%%%

*정의 · 10분.* 타입 $`f:\Sigma\to\Sigma_{\bot}`과 $`g^{\dagger}:\Sigma_{\bot}\to\Sigma_{\bot}`을 칠판에 적는다. 종료하는 앞부분 뒤와 $`\ell`(예 7.3) 뒤에서 각각 `y := 7`을 계산하고, 정의 7.5의 두 등식을 읽어 낸다.

*공동 증명 · 30분.* 한 상태 $`\sigma`에서 정리 7.8의 목표를 적는다. 참가자 한 명이 경우 1, 다른 참가자가 경우 2를 맡아 각 단계에서 쓰는 등식의 이름을 말한다. 엄격 확장을 취하기 전에 $`h^{\dagger}\circ g`가 상태 변환기임을 확인한다. 정의 7.6을 펼쳐 따름정리 7.9를 유도한다.

*증명 검토 · 20분.* 보조정리 7.12–7.13을 칠판에 그래프 그림으로 그리고 보조정리 7.14를 확인한다. 예 7.18의 최소 상계를 계산하고, 예 7.20을 논의하며 [8장](chapter-08/index.html)의 동기를 이끈다.

*진행자 힌트.* 무엇을 적용하기 전에 먼저 상태 하나를 고정하고 $`f(\sigma)`로 경우를 나누어라. 각 식 아래에 그것이 상태인지, 결과인지, 함수인지를 적게 한다.

# 해답과 더 읽을거리
%%%
tag := "ch07-s9"
number := false
%%%

*7.1.* (a) 반사성과 추이성은 $`\mathbb Z` 위의 $`\le`와 $`\bot`이 최소라는 사실에서 따라온다. $`x`에서는 값이 같고 다른 이름 $`y`에서 값이 다른 두 상태는 $`\sigma'\preceq\sigma''`와 $`\sigma''\preceq\sigma'`을 모두 만족해 반대칭성을 어긴다. (b) $`\sigma`를 고정하고 $`\sigma_1(x)=2`에 대해 $`f(\sigma)=\sigma_1`, $`f'(\sigma)=\sigma_1[x\mapsto3]`이며 다른 곳에서는 $`f,f'`이 같다고 하자. $`g`는 $`x=2`이면 입력을 돌려주고 아니면 $`\bot`을 돌려준다고 하자. 그러면 $`g^{\dagger}(f(\sigma))`는 상태이지만 $`g^{\dagger}(f'(\sigma))=\bot`이고, 상태는 $`\preceq\bot`이 아니다. $`f\preceq f'`에서 $`f'(\sigma)=\sigma_1`이 더 이상 따라 나오지 않으므로 보조정리 7.14의 단계 2가 실패한다($`\preceq`에 대해서는 보조정리 7.12가 성립하지 않는다).

*7.2.* 상태 $`\sigma`에서 엄격 확장의 둘째 등식으로 $`f^{\dagger}(f_{\mathsf{skip}}(\sigma))=f^{\dagger}(\sigma)=f(\sigma)`이다. 반대 순서는 $`f(\sigma)`로 경우를 나눈다. $`f(\sigma)=\bot`이면 $`f_{\mathsf{skip}}^{\dagger}(\bot)=\bot=f(\sigma)`이고, $`f(\sigma)=\sigma_1`이 상태이면 $`f_{\mathsf{skip}}^{\dagger}(\sigma_1)=f_{\mathsf{skip}}(\sigma_1)=\sigma_1=f(\sigma)`이다.

*7.3.* $`f`를 `x := 0`의 의미, $`g`를 skip의 의미, 그리고 $`\sigma(x)=0`일 때 $`g'(\sigma)=\sigma`, 아니면 $`g'(\sigma)=\bot`으로 둔다. $`f`가 돌려주는 상태는 모두 $`x=0`이므로 그곳에서 $`g`와 $`g'`이 일치한다. 필요충분조건은 $`f`가 어떤 입력에서 돌려주는 모든 상태 $`\sigma_1`에 대해 $`g(\sigma_1)=g'(\sigma_1)`인 것이며, 양방향 모두 $`f(\sigma)`로 경우를 나누어 보인다.

*7.4.* 왼쪽 묶음: $`g^{\dagger}(\sigma)=\bot`, 이어서 $`h^{\dagger}(\bot)=\bot`이다. 오른쪽 묶음: $`(h^{\dagger}\circ g)^{\dagger}(\sigma)=(h^{\dagger}\circ g)(\sigma)=h^{\dagger}(g(\sigma))=h^{\dagger}(\bot)=\bot`이다. 두 묶음 모두에서 $`\bot`은 공통의 식 $`h^{\dagger}(g(\sigma_1))` 안에서 $`g(\sigma)`로 처음 나타난다.

*7.5.* $`c`에 대한 구조적 귀납법으로 증명한다. `skip`과 `x := e`에서는 정의 7.6이 바로 상태를 돌려준다. `c; d`에서는 $`c`에 대한 귀납가정으로 $`\sigma_1=f_c(\sigma)`가 상태가 되고, 이어서 $`\sigma_1`에서 $`d`에 대한 귀납가정을 적용하면 $`f_d(\sigma_1)=f_d^{\dagger}(\sigma_1)=f_{c;d}(\sigma)`가 상태이다. 조건문에서는 가드가 고르는 가지에 대해 $`\sigma`에서 귀납가정을 적용한다.

*7.6.* 보조정리 7.4에 의해 $`\mathrm{graph}(\widehat{q\circ p})=\mathrm{graph}(\hat q^{\dagger}\circ\hat p)`를 보이면 충분하다(보조정리 7.4로 $`f\mapsto\mathrm{graph}(f)`가 단사이기 때문이다). 보조정리 7.13에 의해 $`(\sigma,\sigma')\in\mathrm{graph}(\hat q^{\dagger}\circ\hat p)`일 필요충분조건은 어떤 상태 $`\sigma_1`에 대해 $`(\sigma,\sigma_1)\in\mathrm{graph}(\hat p)=\mathrm{graph}(p)`이고 $`(\sigma_1,\sigma')\in\mathrm{graph}(\hat q)=\mathrm{graph}(q)`인 것이며, 이는 정확히 $`(\sigma,\sigma')\in\mathrm{graph}(q\circ p)=\mathrm{graph}(\widehat{q\circ p})`의 정의다.

*심화 문제.* 입력 $`\sigma`를 고정하고 세 경우를 살핀다. 두 결과가 모두 $`\bot`인 경우, 정확히 하나만 상태인 경우, 둘 다 상태인 경우다. 공통 상계가 존재할 필요충분조건은 둘 다 상태를 돌려주는 모든 곳에서 $`f(\sigma)=g(\sigma)`인 것이다(서로 다른 두 상태에는 공통 상계가 없다). 이때 $`f(\sigma)`가 상태이면 $`h(\sigma)=f(\sigma)`, 아니면 $`h(\sigma)=g(\sigma)`로 두고 정리 7.19처럼 점별로 들어 올리면 $`h`가 최소 상계임을 얻는다. 증가하는 열에서는 이 일치가 저절로 성립하지만(보조정리 7.17), 임의의 쌍에서는 그렇지 않을 수 있다.

*더 읽을거리 · 출처와 확장.* J. C. Reynolds, _Theories of Programming Languages_, §§2.2–2.3이 여기서 쓴 결과, 엄격 확장, 평탄 순서의 원전이다. G. Winskel, [_The Formal Semantics of Programming Languages_](https://doi.org/10.7551/mitpress/3054.001.0001)(1993)은 IMP의 표시적 의미론을 부분 함수, 곧 포함 관계로 순서를 매긴 그래프로 제시한다(보조정리 7.12와 비교). 함수형 프로그래밍에서 엄격 확장은 옵션 타입의 “bind”이고, 정리 7.8은 그 표준 모나드 법칙 가운데 하나다. 계산 개념과 모나드에 관한 E. Moggi의 연구는 이 관점을 일반적인 효과로 확장한다. 비결정적 언어에서는 입력마다 결과 하나로 충분하지 않으며, Plotkin의 거듭영역(powerdomain) 구성이 표준적인 확장을 제공한다. [Reynolds, 목차](https://www.cs.cmu.edu/~jcr/tpl-toc.html)

# 출처와 형식화
%%%
tag := "ch07-notes"
number := false
%%%

결과, 엄격 확장, 명령의 의미, 정보 순서는 John C. Reynolds, _Theories of Programming Languages_, §§2.2–2.3을 따르며 이를 [A.4](imp-card/index.html#imp-a4)의 명령에 적용했다. 정의 7.1, 7.2, 7.5, 7.6, 7.10, 7.15는 `PLBook/IMP/Denotation.lean`의 [`Outcome`](lean/Denotation.html#Outcome), [`Meaning`](lean/Denotation.html#Meaning), [`extend`](lean/Denotation.html#extend), [`denote`](lean/Denotation.html#denote), [`FlatLe`](lean/Denotation.html#FlatLe), [`MeaningLe`](lean/Denotation.html#MeaningLe), [`IsLub`](lean/Denotation.html#IsLub)에 대응한다. [Reynolds, 목차](https://www.cs.cmu.edu/~jcr/tpl-toc.html)

* *보조정리 7.4.* 자체 진술. 종이 증명만([§7.1](chapter-07/index.html#ch07-s1); Lean에서는 [`Outcome`](lean/Denotation.html#Outcome)이 `Option store`이므로 정의상 성립한다).
* *정리 7.8.* 원전: Reynolds §§2.2–2.3, 엄격 확장. Lean: [`sequencingAssoc`](lean/Denotation.html#sequencingAssoc) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 7.9.* 원전: Reynolds §§2.2–2.3, 순차 합성 절. Lean: [`commandSequencingAssoc`](lean/Denotation.html#commandSequencingAssoc) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 7.11.* 자체 진술. Lean: [`flatLe_refl`](lean/Denotation.html#flatLe_refl), [`flatLe_antisymm`](lean/Denotation.html#flatLe_antisymm), [`flatLe_trans`](lean/Denotation.html#flatLe_trans), [`meaningLe_refl`](lean/Denotation.html#meaningLe_refl), [`meaningLe_antisymm`](lean/Denotation.html#meaningLe_antisymm), [`meaningLe_trans`](lean/Denotation.html#meaningLe_trans) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 7.12.* 자체 진술. Lean: [`meaningLe_iff_graph`](lean/Denotation.html#meaningLe_iff_graph) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 7.13.* 자체 진술. Lean: [`intermediateStore`](lean/Denotation.html#intermediateStore) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 7.14.* 자체 진술. Lean: [`sequencingMono`](lean/Denotation.html#sequencingMono) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 7.17.* 자체 진술. Lean: [`outcomeChainCases`](lean/Denotation.html#outcomeChainCases) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 7.19.* 자체 진술. Lean: [`chainSup_isLub`](lean/Denotation.html#chainSup_isLub) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *예 7.20.* 자체 진술. Lean: [`trueSkip_every_fixed`](lean/Denotation.html#trueSkip_every_fixed) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
