-- English SHA-256: 441a152e3d7555289230055df9b112ccde0be2b410404bf04bae1864d6d50890
-- Terminology SHA-256: 4db4d252d081c6706715a7f62a570f42ccdd5d81191e45e81df1d73d13570918
import PLBook.Disclosure
import PLBook.IMP.Hoare

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "전체 정확성, 종료, 최약 사전 조건" =>
%%%
tag := "ch12"
file := "chapter-12"
%%%

:::chapterGuide
*이 장에서.* 1부 · 공리적 의미론의 세 번째이자 마지막 Hoare 논리 장([10–12장](chapter-10/index.html))으로, 1부 결말에 앞서 공리적 갈래를 마무리한다.

*11장의 한계.* [11장](chapter-11/index.html)의 반복문 규칙은 부분 정확성만 증명한다. 따라서 끝나지 않는 루프는 어떤 사후 조건이든 공허하게 만족한다.

*이어지는 내용.* 반복문 규칙에 변량을 더해 전체 정확성의 건전성을 증명한다. $`\mathrm{wlp}`와 종료를 요구하는 최약 사전 조건 $`\mathrm{wp}`도 비교한다. [13장](chapter-13/index.html)에서는 여기서 다룬 건전성과 상대적 완전성을 1부 전체의 관점에서 정리한다.
:::

*Lean 4* · [Hoare.lean](lean/Hoare.html) (5개 선언; 따름정리 12.8과 정리 12.13–12.14는 종이 증명)

# 동기: 두 루프, 하나의 삼중항
%%%
tag := "ch12-s1"
%%%

두 루프를 $`x=3`인 상태에서 시작하자. 가드 $`0<x`는 $`\neg(x\le 0)`([A.4](imp-card/index.html#imp-a4))을 줄여 쓴 것이므로 $`0<\sigma(x)`일 때, 그리고 그때에만 $`\sigma`에서 참이다.

$$`W_{\mathrm{dec}}=\mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-1,\qquad W_{\mathrm{skip}}=\mathsf{while}\ 0<x\ \mathsf{do}\ \mathsf{skip}.`

* $`W_{\mathrm{dec}}`는 $`x=3,2,1,0`인 상태에서 차례로 가드를 검사하고 멈춘다.
* $`W_{\mathrm{skip}}`은 $`x=3`인 상태에서 가드를 계속 다시 검사하며 끝내 멈추지 않는다.

두 루프 모두에서 단언 $`0\le x`는 루프 불변식([11장 정의 11.2](chapter-11/index.html#ch11-s2))이다. 본체 $`x:=x-1`은 $`0<x`일 때만 실행되므로 실행 후 $`x`의 값은 $`0` 이상이다. 본체 $`\mathsf{skip}`은 아무것도 바꾸지 않는다. 가드가 거짓이면 $`0\le x`와 $`x\le 0`에서 $`x=0`을 얻는다. 따라서 [11장 정의 11.4](chapter-11/index.html#ch11-s3)의 규칙으로

$$`\vdash_{\mathrm H}\{0\le x\}\ W\ \{x=0\}\qquad\bigl(W=W_{\mathrm{dec}}\text{ or }W=W_{\mathrm{skip}}\bigr),`

을 유도할 수 있고, 건전성([11장 정리 11.6](chapter-11/index.html#ch11-s4))에 의해 두 삼중항은 모두 타당하다.

그런데 두 번째 삼중항이 성립하는 이유는 확인할 것이 아무것도 없기 때문이다. $`\sigma(x)=1`이라 하자. 루프 탈출 규칙을 쓰려면 $`B(0<x,\sigma)=\mathsf{false}`여야 하는데 이는 성립하지 않는다. 본체 $`\mathsf{skip}`은 $`\sigma`를 그대로 돌려주므로 루프 반복 규칙의 전제는 지금 유도하려는 판단 그 자체가 된다. [2장 §2.4](chapter-02/index.html#ch02-s4)의 최소 높이 논증을 쓰면 어떤 $`\sigma'`에 대해서도 $`\sigma\vdash W_{\mathrm{skip}}\Downarrow\sigma'`의 유도가 없음을 보일 수 있다. 부분 정확성 삼중항은 최종 상태들에 대한 전칭 진술인데, 여기에는 최종 상태가 하나도 없다.

이 장은 다음 세 질문에 답한다.

1. 종료까지 보장해야 하는 삼중항은 무엇을 뜻해야 하는가? (§12.2)
2. 어떤 증명 규칙이 종료를 확립하며, 그 규칙은 왜 건전한가? (§§12.3–12.5)
3. 명령과 사후 조건이 주어졌을 때 _가장 좋은_ 사전 조건은 무엇이며, 그 답은 완전성에 대해 무엇을 알려 주는가? (§§12.6–12.7)

# 전체 정확성
%%%
tag := "ch12-s2"
%%%

*정의 12.1 (전체 정확성).* 삼중항 $`\{P\}\,c\,\{Q\}`가 다음을 만족하면 *전체 정확성*의 의미에서 타당하다고 하고 $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`로 쓴다.

$$`\forall\sigma\in\Sigma,\quad P(\sigma)\Longrightarrow\exists\sigma'\in\Sigma,\ \bigl(\sigma\vdash c\Downarrow\sigma'\land Q(\sigma')\bigr).`

부분 타당성 $`\models\{P\}\,c\,\{Q\}`([10장 정의 10.5](chapter-10/index.html#ch10-s3))와 비교하자.

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

달라지는 것은 최종 상태에 붙은 양화사 하나뿐이다. 부분 타당성은 “_모든_ 최종 상태에 대하여”라고 말하고, 전체 타당성은 “최종 상태가 _존재하며_, 그 상태가 $`Q`를 만족한다”고 말한다.

*표 12.1 (부분 정확성과 전체 정확성).*

:::table +header
*
  * 관점
  * 부분: $`\models\{P\}\,c\,\{Q\}`
  * 전체: $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`
*
  * 최종 상태의 양화사
  * $`\forall\sigma'`, $`\Rightarrow`의 왼쪽에 놓임
  * $`\exists\sigma'`, 실제로 만들어 내야 함
*
  * $`\sigma`에서 끝나지 않는 경우
  * 공허하게 허용
  * 위반
*
  * $`\{0\le x\}\,W_{\mathrm{skip}}\,\{x=0\}`
  * 타당
  * 타당하지 않음
*
  * $`\{\mathsf{true}\}\ \mathsf{while\ true\ do\ skip}\ \{\mathsf{false}\}`
  * 타당
  * 타당하지 않음
*
  * 반복문 규칙
  * 불변식만 사용 ([정의 11.4](chapter-11/index.html#ch11-s3))
  * 불변식 + 변량 (정의 12.4)
*
  * 건전성 증명의 모양
  * 유도에 대한 귀납법; _주어진_ 실행을 역전
  * 유도에 대한 귀납법; 실행을 _만들어 냄_
*
  * 짝이 되는 최약 사전 조건
  * $`\mathrm{wlp}` (§12.6)
  * $`\mathrm{wp}` (§12.6)
:::

*예 12.2 (두 루프 비교).* $`W_{\mathrm{skip}}`과 $`\sigma(x)=1`을 생각하자. $`0\le\sigma(x)`는 성립하지만 해당하는 $`\sigma'`이 없으므로 $`\models_{\mathrm{tot}}\{0\le x\}\,W_{\mathrm{skip}}\,\{x=0\}`은 성립하지 않는다. 반면 $`W_{\mathrm{dec}}`를 $`\sigma(x)\ge0`인 상태에서 실행하면 본체를 $`\sigma(x)`번 실행한 뒤 $`x=0`인 상태에서 끝난다. 이런 상태 각각에서 그러한 실행이 존재한다는 사실은 12.5절에서 증명한다.

정의 12.1은 최종 상태가 $`Q`를 만족하는 종료 실행이 _하나_ 있기를 요구한다. IMP는 결정적이므로([3장 정리 3.7](chapter-03/index.html#ch03-s2)) 이 $`\sigma'`은 $`\sigma`에서 출발한 유일한 최종 상태이다. 따라서 전체 타당성은 부분 타당성을 함의한다(보조정리 12.11과 연습문제 12.1). 비결정적 언어라면 정의는 _모든_ 실행이 끝나고 _모든_ 최종 상태가 $`Q`를 만족한다고 말해야 한다. 존재 양화사 하나만 두면 어떤 실행은 $`Q`를 만족하고 다른 실행은 만족하지 않을 수 있기 때문이다.

# 변량과 전체 정확성 반복문 규칙
%%%
tag := "ch12-s3"
%%%

$`W_{\mathrm{dec}}`는 왜 멈추는가? 본체를 한 번 실행할 때마다 $`x`가 1씩 줄고, 불변식이 성립하는 동안 $`x`는 $`0` 아래로 내려갈 수 없다. 자연수는 끝없이 줄어들 수 없다. $`W_{\mathrm{skip}}`에서는 같은 양이 $`3`에 머문다.

*정의 12.3 (변량; 단언 $`\mu=j`와 $`\mu<j`).* *변량*은 함수 $`\mu:\Sigma\to\mathbb N`이다. 변량은 증명을 위한 장치이며, 프로그램이 이를 계산할 필요는 없다. $`j\in\mathbb N`에 대해 다음 단언을 정의한다.

$$`(\mu=j)(\sigma)\coloneqq\bigl(\mu(\sigma)=j\bigr),\qquad(\mu<j)(\sigma)\coloneqq\bigl(\mu(\sigma)<j\bigr).`

단언은 한 상태만 본다. 수 $`j`는 본체를 실행하기 _전_의 변량 값을 기록해 두므로, 사후 조건 $`(\mu<j)`가 나중 값과 처음 값을 비교할 수 있다. $`j`는 프로그램의 변수 이름이 아니므로 본체가 바꿀 수 없다.

*정수량을 변량으로 쓰기.* $`W_{\mathrm{dec}}`에는 $`\mu(\sigma)=\max(\sigma(x),0)`을 쓴다. 이는 음이 아닌 정수이므로 자연수로 읽으며, $`0\le\sigma(x)`이면 $`\sigma(x)`와 같다. 같은 방법으로, 불변식이 성립하는 상태에서 하한 $`\ell`을 갖는 정수량은 무엇이든 자연수 후보 $`\max(e-\ell,0)`으로 바꿀 수 있다. _주의:_ 이 변환은 후보가 자연수라는 것만 보장할 뿐, 후보가 감소한다는 것은 보여 주지 않는다. 불변식과 참인 가드 아래에서 후보가 엄격히 감소한다는 사실은 본체의 모든 경로마다 따로 증명해야 한다.

*정의 12.4 (전체 정확성 증명 체계).* 삼중항이 다음 규칙(*전체 정확성 증명 체계*)으로 유도되면 $`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}`로 쓴다.

* skip, 대입, 순차 합성, 조건문에 대한 Hoare 규칙과 귀결 규칙은 [11장 정의 11.4](chapter-11/index.html#ch11-s3)의 규칙에서 $`\vdash_{\mathrm H}`를 $`\vdash_{\mathrm{tot}}`로 바꾼 것이다.
* 반복문 규칙은 다음 *전체 정확성 반복문 규칙*으로 바꾼다. 여기서 $`\mu:\Sigma\to\mathbb N`은 변량이다.

$$`\frac{\forall j\in\mathbb N,\quad\vdash_{\mathrm{tot}}\{P\wedge\mathrm T_b\wedge(\mu=j)\}\ c\ \{P\wedge(\mu<j)\}}{\vdash_{\mathrm{tot}}\{P\}\ \mathsf{while}\ b\ \mathsf{do}\ c\ \{P\wedge\mathrm F_b\}}`

*전제는 무한히 많아도 경로는 유한하다.* 전체 정확성 반복문 규칙을 쓰는 노드 하나는 $`j\in\mathbb N`마다 자식을 하나씩 가지므로 자식이 무한히 많을 수 있다. 그래도 뿌리에서 출발해 자식을 따라 내려가는 경로는 모두 유한하다. 따라서 유도에 대한 귀납법은 여전히 유효하다. 모든 규칙이 성질을 전제에서 결론으로 옮겨 주는데 어떤 유도에서 성질이 성립하지 않는다고 하자. 그러면 그 유도의 전제 가운데 하나에서도 성질이 성립하지 않는다. 이를 되풀이하면 무한 경로가 생기는데, 유도에는 그런 경로가 없다. $`\mathbb N` 값 높이([2장 정의 2.8](chapter-02/index.html#ch02-s4), [3장 §3.3](chapter-03/index.html#ch03-s1))는 이제 쓸 수 없지만, 아래 증명들은 높이를 전혀 쓰지 않는다. 실제로는 임의로 고정한 $`j` 하나에 대해 전제를 한 번 유도하면 된다.

*표 12.2 (전체 정확성에 쓰이는 두 귀납법).*

:::table +header
*
  * 관점
  * 바깥 귀납법
  * 안쪽 귀납법
*
  * 귀납 대상
  * $`\vdash_{\mathrm{tot}}`의 유도 $`H`
  * 값 $`j=\mu(\sigma)\in\mathbb N` (*강한 귀납법*)
*
  * 쓰이는 곳
  * 모든 규칙
  * 전체 정확성 반복문 규칙의 경우에만
*
  * 정초성의 출처
  * 유도 안 경로의 유한성
  * 변량이 제공하는 $`\mathbb N` 위의 $`<`
:::

# 유도 예제
%%%
tag := "ch12-s4"
%%%

*예 12.5 ($`W_{\mathrm{dec}}`의 유도).* $`b=(0<x)`, $`P=(0\le x)`, $`\mu(\sigma)=\max(\sigma(x),0)`이라 하고 $`j\in\mathbb N`을 고정한다.

1. $`\vdash_{\mathrm{tot}}\{(P\wedge(\mu<j))[(x-1)/x]\}\ x:=x-1\ \{P\wedge(\mu<j)\}` — 대입 규칙.
2. $`\vdash_{\mathrm{tot}}\{P\wedge\mathrm T_b\wedge(\mu=j)\}\ x:=x-1\ \{P\wedge(\mu<j)\}` — 1행에 귀결 규칙 적용. $`0\le\sigma(x)`, $`0<\sigma(x)`, $`\max(\sigma(x),0)=j`라 가정하자. 그러면 $`j=\sigma(x)\ge1`이고 $`\sigma(x)>0`이므로 정수로 읽든 자연수로 읽든 값이 같다. 따라서 $`\sigma(x)-1=j-1\ge0`이고 $`\max(\sigma(x)-1,0)=j-1<j`이다. 사후 조건 쪽 함의는 항등 함의이다.
3. $`\vdash_{\mathrm{tot}}\{P\}\ W_{\mathrm{dec}}\ \{P\wedge\mathrm F_b\}` — 모든 $`j`에 대해 2행을 써서 전체 정확성 반복문 규칙 적용.
4. $`\vdash_{\mathrm{tot}}\{P\}\ W_{\mathrm{dec}}\ \{x=0\}` — 3행에 귀결 규칙 적용. $`(P\wedge\mathrm F_b)(\sigma')`는 $`0\le\sigma'(x)\le0`을 뜻하므로 $`\sigma'(x)=0`이다.

$`W_{\mathrm{skip}}`에는 2행에 해당하는 단계가 없다. 본체가 처음 상태를 그대로 돌려주므로, 본체 실행 전에 $`j`였던 변량은 실행 후에도 $`j`이다.

*예 12.6 (변량 고르기).* $`x,y`를 서로 다른 이름이라 하고 다음 루프를 생각하자.

$$`W_2=\mathsf{while}\ (0<x\lor0<y)\ \mathsf{do}\ \bigl(\mathsf{if}\ 0<x\ \mathsf{then}\ x:=x-1\ \mathsf{else}\ y:=y-1\bigr).`

$`(x,y)=(1,2)`에서 시작하면 가드를 검사하는 시점의 값은 $`(1,2),(0,2),(0,1),(0,0)`이다. $`P_2\coloneqq(0\le x\land0\le y)`, $`\mu_2(\sigma)=\max(\sigma(x),0)+\max(\sigma(y),0)`으로 두자. 네 검사 시점에서 이 변량의 값은 $`3,2,1,0`이다.

후보 $`\max(\sigma(x),0)`은 $`1,0,0,0`의 값을 갖는다. 이 후보는 본체의 두 번째와 세 번째 실행에서 $`0`에 머무르므로 전체 정확성 반복문 규칙의 전제를 어긴다. 변량은 본체를 실행할 _때마다_ 줄어야 한다.

$`\mu_2`에 대한 전제를 확인하려면 $`P_2(\sigma)`, 참인 가드, $`\mu_2(\sigma)=j`를 가정한다.

* $`0<\sigma(x)`이면 본체가 $`x`를 줄이고, 새 $`x` 값은 여전히 $`0` 이상이며, $`\mu_2`는 $`j-1`이 된다.
* 그렇지 않으면 $`P_2`에 의해 $`\sigma(x)=0`이므로 가드에서 $`0<\sigma(y)`를 얻는다. 본체가 $`y`를 줄이고, 이번에도 $`\mu_2`는 $`j-1`이 된다.

전제의 유도는 조건문 규칙을 쓰고, 각 가지마다 예 12.5의 1–2행을 알맞게 고쳐 쓴다.

# 전체 정확성에 대한 건전성
%%%
tag := "ch12-s5"
%%%

*정리 12.7 (전체 정확성에 대한 건전성).* 모든 단언 $`P,Q`와 모든 명령 $`c`에 대해, $`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}`이면 $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`이다.

*증명 전략.* [11장](chapter-11/index.html#ch11-s4)에서는 모든 경우가 실행을 _받아서_ 그것을 역전했다. 여기서는 모든 경우가 큰걸음 규칙([A.5](imp-card/index.html#imp-a5))을 적용해 실행을 _만들어 내야_ 한다. 유도 $`H`에 대한 귀납법을 쓰며, 귀납 성질은 다음과 같다.

$$`V_{\mathrm{tot}}(H)\coloneqq\forall\sigma\in\Sigma,\ P(\sigma)\Longrightarrow\exists\sigma'\in\Sigma,\ \bigl(\sigma\vdash c\Downarrow\sigma'\land Q(\sigma')\bigr).`

반복문의 경우에는 루프의 실행이 주어지지 않는다. 그런 실행을 만드는 것이 바로 목표이기 때문이다. 따라서 실행에 대한 귀납법은 쓸 수 없다. 대신 변량의 처음 값에 대한 *강한 귀납법*을 쓰고, $`\sigma`는 귀납 성질 _안쪽_에서 양화한다. 이유는 [3장 정리 3.7](chapter-03/index.html#ch03-s2)에서 내부 양화사를 둔 이유와 같다. 귀납가정을 _다른_ 상태에서 적용해야 하기 때문이다.

*증명.* 정의 12.4의 규칙을 차례로 살펴본다. 반복문의 경우를 제외하면 $`P(\sigma)`인 $`\sigma`를 고정한다.

1. *skip.* $`c=\mathsf{skip}`이고 $`Q=P`이다. $`\sigma'=\sigma`로 두면 skip 규칙이 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`를 준다.
2. *대입.* $`c`는 $`x:=e`이고 $`P=Q[e/x]`이다. $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`로 둔다. 대입 규칙이 실행을 주고, [10장 정의 10.8](chapter-10/index.html#ch10-s4)에 의해 $`P(\sigma)`는 곧 $`Q(\sigma')`이다.
3. *순차 합성* $`c_1;c_2`, 중간 단언 $`R`. $`\sigma`에서 $`V_{\mathrm{tot}}(H_1)`을 적용하면 $`\sigma\vdash c_1\Downarrow\sigma_1`이고 $`R(\sigma_1)`인 $`\sigma_1`을 얻는다. $`\sigma_1`에서 $`V_{\mathrm{tot}}(H_2)`를 적용하면 $`\sigma_1\vdash c_2\Downarrow\sigma'`이고 $`Q(\sigma')`인 $`\sigma'`을 얻는다. 순차 합성 규칙으로 두 실행을 잇는다.
4. *조건문.* $`B(b,\sigma)`의 값으로 경우를 나눈다. 참이면 $`(P\wedge\mathrm T_b)(\sigma)`가 성립하므로 $`V_{\mathrm{tot}}(H_1)`을 적용할 수 있고, 거짓이면 $`V_{\mathrm{tot}}(H_2)`를 적용할 수 있다. 선택된 가지와 조건문 규칙으로 $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\Downarrow\sigma'`을 얻는다.
5. *귀결.* 첫째 함의에서 $`P_1(\sigma)`를 얻는다. $`V_{\mathrm{tot}}(H_1)`에서 $`\sigma\vdash c\Downarrow\sigma'`이고 $`Q_1(\sigma')`인 $`\sigma'`을 얻는다. 둘째 함의에서 $`Q(\sigma')`를 얻는다.
6. *전체 정확성 반복문.* $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이라 하자. 각 $`j\in\mathbb N`에 대해 전제 가정은 $`V_{\mathrm{tot}}(H_j):\ \forall\sigma'',\ \bigl(P(\sigma'')\land B(b,\sigma'')=\mathsf{true}\land\mu(\sigma'')=j\bigr)\Rightarrow\exists\sigma''',\ \bigl(\sigma''\vdash c_1\Downarrow\sigma'''\land P(\sigma''')\land\mu(\sigma''')<j\bigr)`이다. $`L(j)\coloneqq\forall\sigma,\ \bigl(P(\sigma)\land\mu(\sigma)=j\bigr)\Rightarrow\exists\sigma',\ \bigl(\sigma\vdash W\Downarrow\sigma'\land P(\sigma')\land B(b,\sigma')=\mathsf{false}\bigr)`로 정의하고, 모든 $`j`에 대해 강한 귀납법으로 $`L(j)`를 증명한다. 모든 $`j'<j`에 대해 $`L(j')`을 가정하고 $`P(\sigma)`와 $`\mu(\sigma)=j`인 $`\sigma`를 고정하자.
   * *6a (가드가 거짓인 경우).* 루프 탈출 규칙이 $`\sigma\vdash W\Downarrow\sigma`를 준다. $`\sigma'=\sigma`로 둔다.
   * *6b (가드가 참인 경우).* 바로 이 $`j`에 대한 $`V_{\mathrm{tot}}(H_j)`에서 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`, $`P(\sigma_1)`, $`\mu(\sigma_1)<j`인 $`\sigma_1`을 얻는다.
   * *6c (안쪽 귀납가정).* $`j'=\mu(\sigma_1)<j`로 둔다. 귀납가정 $`L(j')`을 _$`\sigma_1`에서_ 적용하면 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`, $`P(\sigma')`, $`B(b,\sigma')=\mathsf{false}`인 $`\sigma'`을 얻는다.
   * *6d (루프 반복).* 측면 조건 $`B(b,\sigma)=\mathsf{true}`와 전제 $`D_1`, $`D_2`로 루프 반복 규칙을 적용하면 $`\sigma\vdash W\Downarrow\sigma'`을 얻는다.
   * *6e (결론).* $`P(\sigma)`인 임의의 $`\sigma`에 대해 $`L(\mu(\sigma))`를 적용한다.

모든 규칙이 $`V_{\mathrm{tot}}`를 보존하므로, 모든 유도 $`H`에 대해 $`V_{\mathrm{tot}}(H)`가 성립한다. $`\square`

:::disclosure
Lean 4 형식화 · totalHoareSound

```signature
theorem PLBook.IMP.totalHoareSound
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (derivation : PLBook.IMP.TotalHoare P c Q) :
    PLBook.IMP.TotalValid P c Q
```

`TotalHoare` 유도에 대한 귀납법으로 `.cexec_skip`, `.cexec_assign`, `.cexec_seq`, `ifTrue`/`ifFalse`를 써서 큰걸음 유도를 구성하고, `loop` 경우는 상태 `s`를 일반화한 `Nat.strongRecOn`을 쓰는 비공개 보조정리 `totalLoopValid`에 맡긴다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#totalHoareSound)
:::

*규칙의 각 조건이 쓰이는 곳.*

* 기저 경우를 따로 둘 필요가 없다. $`j=0`이면 단계 6b는 $`0`보다 작은 자연수를 만들어야 하므로 일어날 수 없다.
* 단계 6b에는 _전체 정확성_ 전제가 필요하다. 부분 정확성 전제는 $`\sigma_1`을 주지 않는다(연습문제 12.4).
* 단계 6c에는 _엄격한_ 감소가 필요하다. $`L(j)` 자신은 귀납가정에 들어 있지 않다(연습문제 12.3).

*구체적인 추적.* $`W_{\mathrm{dec}}`를 $`x=3`에서 실행하자. 단계 6b가 $`x:=x-1`을 실행하여 $`x=2`로 끝나는 $`D_1`을 준다. 단계 6c가 그 상태에서 $`L(2)`를 적용하여 $`D_2`를 준다. 단계 6d가 반복 규칙으로 $`D_1`과 $`D_2`를 잇는다. $`L(2)`는 다시 $`L(1)`을 쓰고, 그것은 다시 $`L(0)`을 쓰며, 거기서 가드가 거짓이므로 탈출 규칙이 유도를 끝낸다.

*따름정리 12.8.* $`\models_{\mathrm{tot}}\{0\le x\}\,W_{\mathrm{dec}}\,\{x=0\}`이다. 한편 $`\{0\le x\}\,W_{\mathrm{skip}}\,\{x=0\}`은 전체 정확성의 의미에서 타당하지 않으므로(예 12.2), 어떤 변량을 시도하든 $`\vdash_{\mathrm{tot}}` 유도를 갖지 않는다.

*증명.* 첫째 주장은 예 12.5(4행)와 정리 12.7에서 나온다. 둘째 주장은 정리 12.7의 대우이다. $`\square`

# 최약 사전 조건: wp와 wlp
%%%
tag := "ch12-s6"
%%%

1. 사후 조건을 `false`로 두고 `while true do skip`을 실행해 보자.
2. 어느 초기 상태에서 시작해도 반복문은 계속 돈다. 사후 조건을 어기는 종료 상태를 찾아보자. 검사할 종료 상태가 하나도 없다.
3. 그래서 부분 정확성을 위한 `wlp`는 모든 초기 상태에서 공허하게 참이다. 전체 정확성을 위한 `wp`는 종료도 요구하므로 어느 초기 상태에서도 성립하지 않는다.

유도는 _어떤_ 사전 조건 하나를 증명한다. 검증 도구에는 _가장 좋은_ 사전 조건, 곧 다른 모든 사전 조건이 함의하는 사전 조건이 필요하다. [10장 §10.6](chapter-10/index.html#ch10-s6)과 [11장 §11.5](chapter-11/index.html#ch11-s5)에서 이미 부분 정확성 판본 $`\mathrm{wlp}`를 썼으며, 이제 전체 정확성 짝을 나란히 놓는다.

*정의 12.9 (최약 사전 조건과 최약 자유 사전 조건).* 명령 $`c`와 단언 $`Q`에 대해 *최약 자유 사전 조건* $`\mathrm{wlp}(c,Q)`([10장 정의 10.14](chapter-10/index.html#ch10-s6))와 *최약 사전 조건* $`\mathrm{wp}(c,Q)`를 다음과 같이 정의한다.

$$`\mathrm{wlp}(c,Q)(\sigma)\coloneqq\forall\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma'),\qquad
\mathrm{wp}(c,Q)(\sigma)\coloneqq\exists\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\land Q(\sigma').`

$`\mathrm{wlp}`는 비종료를 허용하고 $`\mathrm{wp}`는 종료를 요구한다. 두 정의 모두 큰걸음 관계에서 바로 읽어 낸 의미론적 정의이며 구문 공식이 아니다.

*보조정리 12.10 (특성화).* 모든 단언 $`P,Q`와 모든 명령 $`c`에 대해 다음이 성립한다.

1. $`\models\{P\}\,c\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow\mathrm{wlp}(c,Q)(\sigma)`;
2. $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}\iff\forall\sigma\in\Sigma,\ P(\sigma)\Rightarrow\mathrm{wp}(c,Q)(\sigma)`.

*증명 전략.* 정의를 펼친다. 두 진술 모두 양화사의 순서를 바꾼 것에 지나지 않는다.

*증명.*

1. 1번은 [10장 정리 10.15](chapter-10/index.html#ch10-s6)이다. $`P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma')`를 커리화하고 $`\forall\sigma'`을 $`P(\sigma)` 뒤로 옮기면 우변이 된다.
2. 2번은 정의 12.1의 존재 진술에 $`\mathrm{wp}(c,Q)(\sigma)`라는 이름을 붙인 것이다. $`\square`

:::disclosure
Lean 4 형식화 · validIffWlp & totalValidIffWp

```signature
theorem PLBook.IMP.validIffWlp
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.com) :
    PLBook.IMP.Valid P c Q ↔ ∀ s, P s → PLBook.IMP.wlp c Q s
```

```signature
theorem PLBook.IMP.totalValidIffWp
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.com) :
    PLBook.IMP.TotalValid P c Q ↔ ∀ s, P s → PLBook.IMP.wp c Q s
```

`validIffWlp`는 바인더 순서를 바꾸어 보이고, `totalValidIffWp`는 정의상 동치(`Iff.rfl`)로 바로 성립한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#totalValidIffWp)
:::

특히 $`\mathrm{wp}(c,Q)`와 $`\mathrm{wlp}(c,Q)`는 그 자체로 타당한 사전 조건이며, 그러한 사전 조건 가운데 가장 약하다. [10장 보조정리 10.11](chapter-10/index.html#ch10-s4)은 1번에서 $`c=(x:=e)`인 경우이다.

*보조정리 12.11 (IMP에서 wp와 wlp의 관계).* 모든 명령 $`c`, 단언 $`Q`, 상태 $`\sigma`에 대해 다음이 성립한다.

$$`\mathrm{wp}(c,Q)(\sigma)\iff\mathrm{wlp}(c,Q)(\sigma)\land\exists\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'.`

즉 $`\mathrm{wp}=\mathrm{wlp}\wedge\text{termination}`이다. 특히 $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`이면 $`\models\{P\}\,c\,\{Q\}`이다.

*증명.*

1. ($`\Rightarrow`) $`\sigma'`을 $`\mathrm{wp}(c,Q)(\sigma)`의 증인이라 하자. 종료는 증인 $`\sigma'`으로 성립한다. $`\mathrm{wlp}`를 보이기 위해 $`\sigma\vdash c\Downarrow\sigma''`이라 하자. [3장 정리 3.7](chapter-03/index.html#ch03-s2)(결정성)에 의해 $`\sigma''=\sigma'`이므로 $`Q(\sigma'')`이다.
2. ($`\Leftarrow`) 종료 조건에서 $`\sigma\vdash c\Downarrow\sigma'`인 $`\sigma'`을 얻는다. 이 실행에 $`\mathrm{wlp}`를 적용하면 $`Q(\sigma')`를 얻는다.
3. 둘째 주장은 ($`\Rightarrow`) 방향과 보조정리 12.10을 합쳐 얻는다. $`\square`

:::disclosure
Lean 4 형식화 · `wpIffWlpAndTerm`, `totalValid_valid`

```signature
theorem PLBook.IMP.wpIffWlpAndTerm
    (c : PLBook.IMP.com) (Q : PLBook.IMP.Assertion) (s : PLBook.IMP.store) :
    PLBook.IMP.wp c Q s ↔ PLBook.IMP.wlp c Q s ∧ ∃ t, PLBook.IMP.cexec s c t
```

```signature
theorem PLBook.IMP.totalValid_valid
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (h : PLBook.IMP.TotalValid P c Q) :
    PLBook.IMP.Valid P c Q
```

두 정리 모두 `PLBook.IMP.deterministic`(3장 정리 3.7)을 써서 종료 증인 `t`를 다른 임의의 최종 상태 `t'`와 같게 만든다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#totalValid_valid)
:::

결정성을 쓰는 곳은 1단계뿐이다. 연습문제 12.1에서는 비결정적 명령으로 이 단계를 깨뜨려 본다.

*표 12.3 (wlp와 wp).*

:::table +header
*
  * 관점
  * $`\mathrm{wlp}(c,Q)`
  * $`\mathrm{wp}(c,Q)`
*
  * 양화사
  * 모든 최종 상태에 대해 $`\forall`
  * 최종 상태가 $`\exists` (IMP에서는 유일)
*
  * $`\mathsf{while\ true\ do\ skip}`, 임의의 $`Q`
  * 모든 곳에서 참
  * 모든 곳에서 거짓
*
  * 짝이 되는 개념
  * 부분 타당성
  * 전체 타당성
*
  * 반복문에 대한 식
  * 펼침 등식의 최대 고정점
  * 최소 고정점 / 반복 횟수
:::

*예 12.12 (등식).* 루프가 없는 명령에서는 두 변환이 같은 등식을 만족한다. $`T`가 $`\mathrm{wp}` 또는 $`\mathrm{wlp}`를 나타낸다고 하면

* $`T(\mathsf{skip},Q)=Q`;
* $`T(x:=e,Q)=Q[e/x]`;
* $`T(c_1;c_2,Q)=T(c_1,T(c_2,Q))`;
* $`T(\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2,Q)=(\mathrm T_b\wedge T(c_1,Q))\vee(\mathrm F_b\wedge T(c_2,Q))`.

각 등식은 해당 큰걸음 규칙의 역전([3장 보조정리 3.3](chapter-03/index.html#ch03-inversion))에서 나오며, $`\mathrm{wlp}`에 대해서는 [10장 정리 10.18](chapter-10/index.html#ch10-s6)이다.

$`W=\mathsf{while}\ b\ \mathsf{do}\ c`에 대해서는 두 변환 모두 다음 펼침 등식을 만족한다.

$$`T(W,Q)=(\mathrm F_b\wedge Q)\vee\bigl(\mathrm T_b\wedge T(c,T(W,Q))\bigr),`

이 등식은 $`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}`([6장 정리 6.7](chapter-06/index.html#ch06-s2), [11장 보조정리 11.7](chapter-11/index.html#ch11-s5) 비교)을 그대로 옮긴 것이다. 그러나 이 등식만으로는 변환이 하나로 정해지지 않는다.

* $`\mathrm{wp}(W,Q)`는 _최소_ 해이다. 이 해는 “어떤 $`k`에 대해 루프가 $`k`번 이내의 반복으로 끝난다”로 특성화되며, [8장 정의 8.3과 정리 8.13](chapter-08/index.html#ch08-s2)의 유한 근사와 같은 생각이다.
* $`\mathrm{wlp}(W,Q)`는 _최대_ 해이다.

$`\mathsf{while\ true\ do\ skip}`에 대해 이 등식은 $`X=X`가 된다. 최소 해는 거짓이고 최대 해는 참이며 표 12.3과 일치한다. 이 고정점 특성화는 방향을 잡기 위해 제시한 것이며, 가드가 $`\mathsf{true}`인 루프에 대해서는 연습문제 12.6에서 확인한다.

# 건전성과 상대적 완전성
%%%
tag := "ch12-s7"
%%%

*표 12.4 (건전성과 완전성).*

:::table +header
*
  * 관점
  * 건전성
  * 완전성
*
  * 방향
  * $`\vdash\ \Longrightarrow\ \models`
  * $`\models\ \Longrightarrow\ \vdash`
*
  * 뜻
  * 규칙은 거짓인 삼중항을 결코 증명하지 않는다
  * 타당한 삼중항은 모두 유도를 갖는다
*
  * 증명 아이디어
  * 유도에 대한 귀납법
  * $`\mathrm{wlp}/\mathrm{wp}`를 사전 조건으로 쓰는 $`c`에 대한 구조적 귀납법
*
  * 이 책
  * [정리 11.6](chapter-11/index.html#ch11-s4), 정리 12.7
  * 아래 정리 12.13 (진술; 증명 개요)
*
  * 단서
  * 없음
  * 단언 언어와 함의 판정 오라클에 _상대적으로_만 성립
:::

*정리 12.13 (의미론적 단언에 대한 완전성).* 단언이 상태에 대한 임의의 술어인 [11장 정의 11.4](chapter-11/index.html#ch11-s3)와 정의 12.4의 체계에서 다음이 성립한다.

1. $`\models\{P\}\,c\,\{Q\}`이면 $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`이다.
2. $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`이면 $`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}`이다.

*증명 전략 (개요).* $`Q`에 대해 일반화한 채 $`c`에 대한 구조적 귀납법으로 $`\vdash_{\mathrm H}\{\mathrm{wlp}(c,Q)\}\,c\,\{Q\}`를, 전체 정확성의 경우에는 $`\vdash_{\mathrm{tot}}\{\mathrm{wp}(c,Q)\}\,c\,\{Q\}`를 보인다. 그다음 귀결 규칙과 보조정리 12.10으로 마무리한다.

1. *skip, 대입, 순차 합성, 조건문:* 예 12.12의 등식을 쓴다.
2. *부분 정확성 반복문:* 불변식 $`I=\mathrm{wlp}(W,Q)`를 쓴다. 펼침 등식([11장 보조정리 11.7](chapter-11/index.html#ch11-s5))에서 $`I\wedge\mathrm T_b`가 $`\mathrm{wlp}(c,I)`를 함의하고 $`I\wedge\mathrm F_b`가 $`Q`를 함의한다는 것이 나온다.
3. *전체 정확성 반복문:* 불변식 $`I=\mathrm{wp}(W,Q)`와 변량 $`\mu(\sigma)`($`I(\sigma)`가 성립하면 $`\sigma`에서 출발한 $`W`의 반복 횟수, 그렇지 않으면 $`0`)를 쓴다. 실행이 유일하므로([3장 정리 3.7](chapter-03/index.html#ch03-s2)) 이 수는 잘 정의된다. 가드가 참인 상태에서 본체를 한 번 실행하면 이 수는 정확히 1 줄어든다. Nipkow와 Klein은 _Concrete Semantics_, §12.5(보조정리 12.14, 정리 12.15)에서 이 논증을 수행한다. $`\square`

*상대적 완전성 (Cook).* 위의 완전성을 쉽게 얻은 것은 모든 술어를 단언으로 인정하고 참인 함의라면 무엇이든 귀결 규칙에 쓸 수 있었기 때문이다. 이제 단언이 1차 산술의 논리식이라고 하자. 그러면 두 가지 사실이 중요해진다.

* 귀결 규칙에 넣는 함의가 참이지만 증명할 수 없을 수 있다. Gödel의 불완전성 정리에 따르면 이런 함의에 대한 완전한 증명 체계는 존재할 수 없다.
* $`\mathrm{wlp}(c,Q)`가 논리식으로 _표현 가능_해야 한다.

*정리 12.14 (Cook, 상대적 완전성, 진술만).* 단언 언어가 프로그래밍 언어에 대해 _표현력이 충분하다_고 하자. 즉 모든 $`c`와 정의 가능한 모든 $`Q`에 대해 $`\mathrm{wlp}(c,Q)`가 정의 가능하다고 하자. 정수 위의 1차 산술과 IMP가 이 조건을 만족한다. 이때 타당한 단언 함의를 모두 공리로 쓸 수 있다면, 타당한 부분 정확성 삼중항은 모두 Hoare 논리에서 유도 가능하다.

따라서 완전성은 단언 이론에 대한 오라클에 _상대적_이다. 이 책은 건전성만 증명하며, 건전성과 완전성의 대비를 정확히 하기 위해 정리 12.14를 진술한다.

# 범위, 반례, 다음 장으로의 다리
%%%
tag := "ch12-s8"
%%%

* *$`\mathbb N` 값 변량은 IMP에는 충분하지만 불편할 수 있다.* 어떤 루프는 사전식 순서로 비교하는 쌍으로 재는 것이 자연스럽다. *정초 관계*라면 무엇이든 쓸 수 있으며, 증명은 그대로 두고 강한 귀납법만 정초 귀납법으로 바꾸면 된다(더 읽을거리 참고).
* *결정성은 핵심 가정이다.* 연습문제 12.1, 보조정리 12.11, 정리 12.13의 완전성 변량에서 결정성이 필요하다. `choose`가 있으면 전체 정확성은 “모든 실행이 끝난다”를 요구해야 하고, 존재 양화사를 쓴 정의는 틀린 정의가 된다.
* *규칙을 약하게 만들면 건전성이 깨진다.* $`<`를 $`\le`로 바꾸거나 전체 정확성 전제를 부분 정확성 전제로 바꾸면 건전성이 성립하지 않는다(연습문제 12.3–12.4).
* *다리.* 이제 1부에는 세 가지 의미론이 있다. 운영적 의미론([2–6장](chapter-02/index.html)), 표시적 의미론([7–9장](chapter-07/index.html)), 공리적 의미론([10–12장](chapter-10/index.html))이다. 각 의미론에는 그것을 큰걸음 관계와 잇는 정리가 있다. [13장](chapter-13/index.html)은 이 대응들을 한데 모으고, [부록 A.1–A.7](appendix-a1/index.html)은 이를 컴파일러와 분석의 정확성으로 바꾼다.

# 연습문제
%%%
tag := "ch12-s9"
number := false
%%%

*12.1.* $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`가 $`\models\{P\}\,c\,\{Q\}`를 함의함을 직접 증명하고, [3장 정리 3.7](chapter-03/index.html#ch03-s2)을 쓰는 단계를 표시하라. 그다음 명령 `choose c or d`([3장 연습문제 3.2](chapter-03/index.html#ch03-s4))를 추가하고, 첫째 삼중항은 성립하지만 둘째 삼중항은 실패하는 단언 $`P,Q`와 명령을 제시하라.

*12.2.* [11장 §11.1](chapter-11/index.html#ch11-s1)의 합 계산 프로그램, 불변식 $`J`([예 11.3](chapter-11/index.html#ch11-s2)), 변량 $`\mu(\sigma)=\max(\sigma(n)-\sigma(i),0)`을 생각하자. 임의의 $`j`를 고정하고 본체의 사전 조건에 $`(\mu=j)`를 추가하라. 본체의 사후 조건을 $`J\wedge(\mu<j)`로 두고 [예 11.5](chapter-11/index.html#ch11-s3)의 1–5행을 $`\vdash_{\mathrm{tot}}`에 맞게 다시 써라. 새로 필요한 함의는 무엇이며 정리 12.7은 무엇을 결론짓는가?

*12.3.* 전체 정확성 반복문 규칙에서 $`(\mu<j)`를 $`(\mu\le j)`로 바꾸어라. 약해진 전제가 모든 $`j`에 대해 유도 가능하지만 결론은 전체 정확성의 의미에서 타당하지 않은 단언 $`P`, 변량, 루프를 찾고, 정리 12.7의 어느 단계가 실패하는지 밝혀라.

*12.4.* $`(\mu<j)`는 그대로 두고 전체 정확성 반복문 규칙의 전제에서 $`\vdash_{\mathrm{tot}}`를 [11장](chapter-11/index.html#ch11-s3)의 $`\vdash_{\mathrm H}`로 바꾸어라. §12.1에서 부분 정확성 삼중항은 공허하게 성립할 수 있음을 떠올리자. (a) 모든 $`j`에 대해 전제가 유도 가능함과 (b) 결론이 전체 정확성의 의미에서 타당하지 않음을 각각 확인하라. 정리 12.7의 어느 단계가 실패하는가?

*12.5.* 예 12.6의 $`W_2`에서 $`P_2(\sigma)`이고 $`\mu_2(\sigma)=k`일 때, $`\sigma`에서 출발한 $`W_2`의 실행 유도는 _모두_ 루프 반복 규칙을 정확히 $`k`번 쓴다는 것을 보여라. 관점이 바뀐다는 점에 주의하라. 이제는 유도를 만드는 대신 _주어진_ 유도의 마지막 규칙을 살펴본다. 전체 정확성 반복문 규칙의 전제 외에 어떤 사실들이 필요한가?

*12.6.* $`W_0=\mathsf{while\ true\ do\ skip}`이라 하자. 정의 12.9에서 직접 $`\mathrm{wp}(W_0,Q)`와 $`\mathrm{wlp}(W_0,Q)`를 계산하고 보조정리 12.11을 확인하라.

*12.7.* 순차 합성 역전([2장 보조정리 2.6](chapter-02/index.html#ch02-s3))을 써서 순차 합성 등식 $`\mathrm{wp}(c_1;c_2,Q)=\mathrm{wp}(c_1,\mathrm{wp}(c_2,Q))`를 증명하라.

*12.8.* $`x,y`를 서로 다른 이름이라 하고 $`W_g=\mathsf{while}\ (0<x\land0<y)\ \mathsf{do}\ \bigl(\mathsf{if}\ y\le x\ \mathsf{then}\ x:=x-y\ \mathsf{else}\ y:=y-x\bigr)`로 두자. 변량을 찾고 $`\models_{\mathrm{tot}}\{0\le x\land0\le y\}\,W_g\,\{x=0\lor y=0\}`을 증명하라. 찾은 변량은 반복 횟수를 정확히 세는가?

::::proofExercise
변량 값 $`j`에 대한 강한 귀납법으로 정리 12.7의 전체 정확성 반복문 규칙 종료성을 증명하라. 가드가 참일 때 어느 전제가 다음 상태 $`\sigma_1`을 주며 왜 귀납가정 $`L(j')`이 그 상태에서 적용되는지 설명하라.

:::disclosure
증명 개요

$`\vdash_{\mathrm{tot}}\{P\}\,c\,\{Q\}`의 유도 $`H`에 대한 바깥 귀납법으로 $`V_{\mathrm{tot}}(H)\coloneqq\forall\sigma,\ P(\sigma)\Rightarrow\exists\sigma',\ (\sigma\vdash c\Downarrow\sigma'\land Q(\sigma'))`를 증명한다. 각 규칙은 전제가 주는 실행들로부터 A.5의 규칙으로 새 실행을 만든다. 전체 정확성 반복문 경우에서는 $`j\in\mathbb N`에 대한 중첩 강한 귀납법으로 $`L(j)\coloneqq\forall\sigma,\ (P(\sigma)\land\mu(\sigma)=j)\Rightarrow\exists\sigma',\ (\sigma\vdash W\Downarrow\sigma'\land P(\sigma')\land B(b,\sigma')=\mathsf{false})`를 증명한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch12-s10"
number := false
%%%

*정의 · 10분.* $`x=1,y=2`에서 $`W_2`를 추적하며 각 루프 검사 시점의 $`\mu_2`를 적고, 그 옆에 $`\max(\sigma(x),0)`도 함께 적어 어디서 줄어들지 않는지 찾는다. 정의 12.1을 [10장 정의 10.5](chapter-10/index.html#ch10-s3) 옆에 나란히 놓고(표 12.1) 바뀐 양화사에 동그라미를 친다.

*공동 증명 · 30분.* $`V_{\mathrm{tot}}(H)`와 표 12.2를 적는다. 순차 합성과 조건문 경우를 간략히 훑으며 각 경우에 실행을 만드는 A.5 규칙을 밝힌다. 이어서 전체 정확성 반복문 경우 전체($`V_{\mathrm{tot}}(H_j)`, $`\sigma`가 안에 양화된 $`L(j)`, 6a단계, 6b–6d단계)를 발표하며 $`D_1`과 $`D_2`가 어디서 오는지 정당화한다. 끝으로 보조정리 12.11을 증명하고 결정성이 쓰이는 단계를 표시한다.

*증명 검토 · 20분.* 연습문제 12.3과 12.4처럼 전체 정확성 반복문 규칙의 두 종료 조건을 각각 약화하고 정리 12.7에서 실패하는 단계를 찾는다. 연습문제 12.6으로 표 12.3의 $`\mathrm{wlp}`와 $`\mathrm{wp}`를 비교하고 표 12.4를 검토한다.

*진행자 힌트.* 부분 정확성 삼중항은 최종 상태가 없는 본체에 대해서도 타당할 수 있다. 단계 6b가 $`\sigma_1`을 어디서 얻는지 묻고, 이어서 단계 6c가 왜 $`\sigma`가 아니라 $`\sigma_1`에서 $`L(j')`을 적용하는지 묻는다.

# 해답과 더 읽을거리
%%%
tag := "ch12-s11"
number := false
%%%

*12.1.* $`\models_{\mathrm{tot}}\{P\}\,c\,\{Q\}`, $`P(\sigma)`, $`\sigma\vdash c\Downarrow\sigma''`을 가정하자. 전체 정확성에서 $`\sigma\vdash c\Downarrow\sigma'`이고 $`Q(\sigma')`인 $`\sigma'`을 얻고, [3장 정리 3.7](chapter-03/index.html#ch03-s2)에서 $`\sigma'=\sigma''`이므로 $`Q(\sigma'')`이다. 선택 명령에서는 $`c=(\mathsf{choose}\ x:=0\ \mathsf{or}\ x:=1)`, $`P=\mathsf{true}`, $`Q=(x=0)`을 잡자. 모든 상태에서 한 선택은 $`x=0`으로 끝나므로 전체 삼중항은 성립하지만, 다른 선택은 $`x=1`로 끝나고 $`\sigma'=\sigma''`에 해당하는 단계가 없으므로 부분 삼중항은 실패한다.

*12.2.* 1행은 $`\vdash_{\mathrm{tot}}\{(J\wedge(\mu<j))[(a+i)/a]\}\ a:=a+i\ \{J\wedge(\mu<j)\}`가 되고 2–3행도 마찬가지로 바뀐다. 4행의 귀결 단계에서는 $`J(\sigma)`, $`\sigma(i)<\sigma(n)`, $`\max(\sigma(n)-\sigma(i),0)=j`로부터 $`\max(\sigma(n)-\sigma(i)-1,0)<j`를 추가로 보여야 하며, 이는 $`j=\sigma(n)-\sigma(i)\ge1`이므로 성립한다. 5행은 전체 정확성 반복문 규칙으로 바뀌고 6–11행은 $`\vdash_{\mathrm{tot}}`로 그대로 이어진다. 정리 12.7은 $`\sigma(n)\ge0`인 모든 상태에서 합 계산 프로그램이 $`2a=n(n+1)`로 종료함을 결론짓는다.

*12.3.* $`W_0=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`, $`P=\mathsf{true}`, $`\mu(\sigma)=0`으로 둔다. 각 $`j`에 대해 $`\mu(\sigma)=j`이면 $`\mu(\sigma)\le j`이므로 H-skip과 H-cons가 약해진 전제를 준다. 약해진 규칙은 $`\vdash_{\mathrm{tot}}\{P\}\,W_0\,\{P\wedge\mathrm{F}_{\mathsf{true}}\}`을 유도하지만, $`W_0`에는 종료하는 실행이 없으므로([2장 §2.4](chapter-02/index.html#ch02-s4)) 전체 정확성의 의미에서 타당하지 않다. 단계 6c가 실패한다. $`\sigma_1=\sigma`는 $`\mu(\sigma_1)=j`를 만족하지만 $`L(j)`는 $`\forall j'<j,\ L(j')`에 들어 있지 않다.

*12.4.* 12.3의 $`W_0`에 대해 $`W=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ W_0`, $`P=\mathsf{true}`, $`\mu(\sigma)=0`으로 둔다. (a) [11장 연습문제 11.4](chapter-11/index.html#ch11-s9)에 의해 모든 $`j`에 대해 $`\vdash_{\mathrm H}\{P\wedge\mathrm{T}_{\mathsf{true}}\wedge(\mu=j)\}\,W_0\,\{P\wedge(\mu<j)\}`이다. (b) 가드가 항상 참이고 $`W_0`에 종료 실행이 없으므로 $`W`에도 종료 실행이 없다. 단계 6b가 실패한다. 부분 정확성 전제는 $`\sigma_1`을 만들어 주지 않는다.

*12.5.* $`k`에 대한 귀납법을 쓴다. $`k=0`이면 $`P_2`에서 $`\sigma(x)=\sigma(y)=0`이므로 가드가 거짓이고 루프 탈출 규칙만 적용된다($`0`번 반복). $`k>0`이면 $`P_2`에 의해 한 카운터가 양수이므로 가드가 참이고 마지막 규칙은 루프 반복이다. [3장 보조정리 3.4](chapter-03/index.html#ch03-inversion)로 본체를 역전하면 $`P_2(\sigma_1)`이고 $`\mu_2(\sigma_1)=k-1`인 $`\sigma_1`을 얻으며, 귀납가정으로 루프 전제에서 $`k-1`번, 합쳐서 $`k`번을 얻는다. 규칙의 전제 외에 두 사실이 필요하다. $`\mu_2`가 _정확히_ 1 줄어든다는 것과, $`P_2`가 성립하고 $`\mu_2>0`이면 가드가 참이라는 것이다.

*12.6.* $`W_0`에는 어떤 상태 $`\sigma`에서도 종료 실행이 없으므로 $`\mathrm{wp}(W_0,Q)(\sigma)`는 어디서나 거짓(증인 $`\sigma'` 없음)이고 $`\mathrm{wlp}(W_0,Q)(\sigma)`는 어디서나 참(공허하게)이다. 종료 연언항 $`\exists\sigma',\ \sigma\vdash W_0\Downarrow\sigma'`이 거짓이므로 보조정리 12.11의 양변은 모두 거짓이다.

*12.7.* 정의 12.9에 따라 $`\mathrm{wp}(c_1;c_2,Q)(\sigma)`는 $`\sigma\vdash c_1;c_2\Downarrow\sigma'`이고 $`Q(\sigma')`인 $`\sigma'`의 존재와 동치이다. [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)에 의해 이는 $`\sigma\vdash c_1\Downarrow\sigma_1`, $`\sigma_1\vdash c_2\Downarrow\sigma'`, $`Q(\sigma')`인 $`\sigma_1,\sigma'`의 존재와 동치이고, 이는 곧 $`\exists\sigma_1,\ \sigma\vdash c_1\Downarrow\sigma_1\land\mathrm{wp}(c_2,Q)(\sigma_1)`, 즉 $`\mathrm{wp}(c_1,\mathrm{wp}(c_2,Q))(\sigma)`이다.

*12.8.* $`P_g\coloneqq(0\le x\land0\le y)`와 $`\mu_g(\sigma)=\max(\sigma(x),0)+\max(\sigma(y),0)`을 쓴다. $`0<\sigma(x)`이고 $`0<\sigma(y)`일 때 본체는 큰 쪽에서 작은 양수를 빼므로 둘 다 음이 아닌 채로 유지되고 $`\mu_g`가 양수만큼 줄어든다. 탈출 시 $`x\le0\lor y\le0`이며 $`P_g`와 합쳐 $`x=0\lor y=0`을 얻는다. 정리 12.7이 전체 타당성을 준다. 이 변량은 반복 횟수를 정확히 세지 않는다. $`(3,3)`에서 출발하면 한 번의 반복으로 $`(0,3)`에 도달해 멈추면서 $`\mu_g`가 $`6`에서 $`3`으로 떨어진다.

*더 읽을거리 · 정초 순서.* $`\mathbb N` 위의 강한 귀납법은 무한 하강 사슬이 없는 관계, 곧 *정초 관계* 위의 귀납법의 한 예이다. 자연수 쌍의 사전식 순서는 첫째 좌표가 엄격히 줄어들 때 둘째 좌표가 커지는 것을 허용한다(예컨대 $`W_2`의 첫 가지를 $`x:=x-1;\ y:=y+1`로 바꾼 루프이며, 이 예에는 자연수 변량 $`2x+y`도 있다). 강한 귀납법 대신 정초 귀납법을 쓰면 정리 12.7이 그대로 성립한다.

*더 읽을거리 · 관계형 규칙, 완전성, wp 계산법.* Nipkow와 Klein의 _Concrete Semantics_, §12.5는 상태와 자연수 사이의 관계 $`\rho`를 쓰는 전체 정확성 반복문 규칙을 정의하고, 함수 변량 규칙을 파생하며, 건전성(보조정리 12.13)과 완전성(보조정리 12.14, 정리 12.15)을 증명한다. Cook의 상대적 완전성과 표현력에 대해서는 S. A. Cook, “Soundness and completeness of an axiom system for program verification,” _SIAM J. Comput._ 7(1), 1978과 Winskel, _The Formal Semantics of Programming Languages_, 7장을 보라. $`\mathrm{wp}` 계산법에 대해서는 E. W. Dijkstra, _A Discipline of Programming_을 보라. [Concrete Semantics, §12.5](https://concrete-semantics.org/concrete-semantics.pdf#page=222)

# 출처와 형식화
%%%
tag := "ch12-notes"
number := false
%%%

전체 정확성 타당성, 변량을 갖춘 전체 정확성 반복문 규칙, 건전성은 Nipkow와 Klein의 _Concrete Semantics_, §12.5를 따르되 [A.5](imp-card/index.html#imp-a5)의 실행 관계에 맞추었다. 최약 사전 조건은 Dijkstra와 _Concrete Semantics_, §§12.3, 12.5를 따른다. [Concrete Semantics, §12.5, 212–214쪽](https://concrete-semantics.org/concrete-semantics.pdf#page=222)

* *정리 12.7.* CS 보조정리 12.13에 대응한다. Lean: [`totalHoareSound`](lean/Hoare.html#totalHoareSound) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 12.8.* 자체 진술. 종이 증명만(§12.5).
* *보조정리 12.10.* 자체 진술; 1번은 CS Fact 12.3에 대응한다. Lean: [`validIffWlp`](lean/Hoare.html#validIffWlp), [`totalValidIffWp`](lean/Hoare.html#totalValidIffWp) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 12.11.* 자체 진술. Lean: [`wpIffWlpAndTerm`](lean/Hoare.html#wpIffWlpAndTerm), [`totalValid_valid`](lean/Hoare.html#totalValid_valid) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 12.13.* 원전: CS 정리 12.5, 12.15. 종이 증명만(§12.7, 증명 개요).
* *정리 12.14.* 원전: Cook (1978), _SIAM J. Comput._ 7(1). 종이 증명만(§12.7, 진술만; 이 책에 증명 없음).
