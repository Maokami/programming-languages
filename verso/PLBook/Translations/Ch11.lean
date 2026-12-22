-- English SHA-256: 927f7fe198731e6531bc5ca5c3f1b49cfc03dd3433dfc2aa6a456467855b7a56
-- Terminology SHA-256: 33e39b9a43aeb5e04584582c23cef987318f20af8207adcff8fb983aebebf833
import PLBook.Disclosure
import PLBook.IMP.Hoare

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "루프 불변식과 검증 조건 생성" =>
%%%
tag := "ch11"
file := "chapter-11"
%%%

:::chapterGuide
*이 장에서.* 1부 · 공리적 의미론의 두 번째 장([10–12장](chapter-10/index.html))으로, 루프 없는 명령에서 루프로 넘어간다.

*10장의 한계.* [10장](chapter-10/index.html)은 치환과 최약 자유 사전 조건 $`\mathrm{wlp}`로 skip, 대입, 순차 합성, 조건문을 정확히 다루었지만, 반복 횟수가 초기 상태에 따라 달라지므로 `while`에 대해서는 닫힌 공식을 주지 못했다.

*이어지는 내용.* 이 장은 루프 불변식을 도입하고, Hoare 증명 체계의 건전성을 증명하며, 건전한 검증 조건 생성기로 루프 없는 추론을 자동화한다. [12장](chapter-12/index.html)은 종료와 전체 정확성을 위한 변량 $`\mu`와 함께 $`\mathrm{wp}`를 더한다.
:::

*Lean 4* · [Hoare.lean](lean/Hoare.html) (5개 선언)

# 동기와 준비
%%%
tag := "ch11-s1"
%%%

다음 프로그램은 $`1`부터 $`n`까지의 정수를 더한다.

$$`i:=0;\ \bigl(a:=0;\ W\bigr),\qquad W=\mathsf{while}\ i<n\ \mathsf{do}\ c,\qquad c=\bigl(i:=i+1;\ a:=a+i\bigr).`

$`n=3`으로 실행하면 가드를 네 번 검사한다. 각 검사 시점의 $`(i,a)`는 차례로 $`(0,0)`, $`(1,1)`, $`(2,3)`, $`(3,6)`이다. 네 쌍 모두 $`2a=i(i+1)`을 만족한다. 마지막 검사는 실패하며, 그때 $`i=n`이다. 그렇지만 $`n`의 값을 하나씩 확인하는 방식으로는 검증이 끝나지 않는다.

등식 $`2a=i(i+1)`만 불변식으로 삼아 보자. $`n=3`일 때 루프를 빠져나가면 $`a=6`이라고 결론 내릴 수 있을까? $`i=4,\ a=10`을 대입해 보자.

1. $`2\cdot10=4\cdot5`이므로 등식이 성립한다.
2. $`\neg(4<3)`이므로 가드는 거짓이다.
3. 그런데 $`10\ne6`이다. 탈출 조건에서 목표를 이끌어 내지 못한다.

실제 실행은 이 상태에 이르지 않지만 등식만으로는 이 상태를 배제할 수 없다. $`i\le n`을 추가하자. 가드가 거짓이면 $`n\le i`이므로 이제 $`i=n`을 얻는다. 이 값을 등식에 대입하면 된다.

[10장](chapter-10/index.html)에서는 대입 $`x:=e`가 사후 조건 $`Q`를 만족하는지 $`Q[e/x]`를 계산하여 확인했다. 이 방법은 대입과 분기로 이루어진 _고정된_ 명령열에도 그대로 쓸 수 있다. 하지만 루프는 펼칠 횟수가 초기 상태에 따라 달라지므로 이 방식으로 펼칠 수 없다. 따라서 다음 세 성질을 갖춘 단언 하나가 필요하다.

1. 루프 검사에 처음 도달할 때 성립한다.
2. 본체를 한 번 더 실행한 뒤에도 다시 성립한다.
3. 가드가 거짓이라는 사실과 함께 쓰면 원하는 결과가 나온다.

이 장에서 할 일은 네 가지이다.

* 이 논증을 Hoare 논리의 반복문 규칙으로 정식화하고, 논리의 건전성을 증명한다(§§11.2–11.4).
* $`\mathrm{wlp}(\mathsf{while}\ldots)`가 닫힌 형태가 없는 고정점임을 설명한다. 불변식이 필요한 이유가 바로 여기에 있다(§11.5).
* 프로그래머가 불변식만 적어 주면 증명의 나머지를 *검증 조건 생성기*(VCG)로 기계적으로 계산할 수 있음을 보인다(§11.6).
* VCG의 건전성을 증명하고(§11.6), 불변식 후보를 찾는 발견법을 정리한다(§11.7).

처음 읽을 때는 예 11.3에서 경계를 확인하자. 진입·보존·탈출을 [§11.6](chapter-11/index.html#ch11-s6) 예 11.12의 검증 조건과 하나씩 짝지어 보자. [§11.7](chapter-11/index.html#ch11-s7)에서는 직접 후보를 찾아본다. 두 번째로 읽을 때는 [§11.5](chapter-11/index.html#ch11-s5)에서 $`\mathrm{wlp}`가 왜 최대 고정점인지 살펴보자. 이어서 정리 11.11에서 생성한 검증 조건만으로 왜 충분한지 확인하자.

[10장 정의 10.4, 10.5, 10.8](chapter-10/index.html#ch10-s3)을 떠올리자. *단언*은 상태에 대한 술어이며, Hoare 삼중항 $`\{P\}\,c\,\{Q\}`가 다음을 만족할 때 타당하다고 하고 $`\models\{P\}\,c\,\{Q\}`로 쓴다.

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

단언에 대한 치환은 의미로 정의한다. 곧 $`Q[e/x](\sigma)\iff Q\bigl(\sigma[x\mapsto\mathrm{eval}(e,\sigma)]\bigr)`이다. 예에서는 단언을 변수 이름에 대한 정수 식으로 적는다. IMP의 식([A.1](imp-card/index.html#imp-a1))에는 $`+`와 $`-`만 있지만, 단언에는 곱셈도 쓸 수 있다. 가드 $`i<n`은 $`\neg(n\le i)`([A.4](imp-card/index.html#imp-a4))의 약기이므로 $`B(i<n,\sigma)=\mathsf{true}`는 $`\sigma(i)<\sigma(n)`과 동치이다.

*정의 11.1 (가드 단언과 논리곱).* 가드 $`b`와 단언 $`P,R`에 대해 *가드 단언* $`\mathrm{T}_b,\mathrm{F}_b`와 논리곱 $`P\wedge R`을 다음과 같이 정의한다.

$$`\mathrm{T}_b(\sigma)\coloneqq\bigl(B(b,\sigma)=\mathsf{true}\bigr),\qquad\mathrm{F}_b(\sigma)\coloneqq\bigl(B(b,\sigma)=\mathsf{false}\bigr),\qquad(P\wedge R)(\sigma)\coloneqq P(\sigma)\land R(\sigma).`

가드는 구문이고 그 값은 불리언이다. 반면 단언은 상태에 대한 명제이다. $`\mathrm{T}_b`와 $`\mathrm{F}_b`는 이 두 종류의 대상을 잇는다. 모든 상태는 $`\mathrm{T}_b`와 $`\mathrm{F}_b` 가운데 정확히 하나를 만족한다. 논리곱 $`\wedge`는 단언끼리 묶는 연산이며, [A.4](imp-card/index.html#imp-a4)의 가드 생성자 $`b_1\land b_2`와는 다르다.

# 루프 불변식: 직관과 정의
%%%
tag := "ch11-s2"
%%%

*정의 11.2 (루프 불변식).* 단언 $`P`가 $`\models\{P\wedge\mathrm{T}_b\}\,c\,\{P\}`, 곧 다음을 만족하면 $`\mathsf{while}\ b\ \mathsf{do}\ c`의 *루프 불변식*이라 한다.

$$`\forall\sigma,\sigma'\in\Sigma,\quad\bigl(P(\sigma)\land B(b,\sigma)=\mathsf{true}\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow P(\sigma').`

가드는 가정에 들어 있다. 본체는 언제나 가드가 참인 상태에서만 실행되기 때문이다.

*예 11.3 (합 계산 불변식).* 합 계산 루프에서 $`a`에는 합 $`S(i)=1+\dots+i`가 들어 있고, $`2S(i)=i(i+1)`이다. 루프를 빠져나올 때 $`i=n`을 되찾으려면 $`i`의 범위도 필요하다. 그래서 다음과 같이 둔다.

$$`J\coloneqq\bigl(0\le i\le n\ \land\ 2a=i(i+1)\bigr),\qquad P_{\mathrm{sum}}\coloneqq(0\le n),\qquad Q_{\mathrm{sum}}\coloneqq\bigl(2a=n(n+1)\bigr).`

$`P_{\mathrm{sum}}`에서 $`Q_{\mathrm{sum}}`까지 가는 데에는 다음 세 사실이면 충분하다.

* *진입.* $`P_{\mathrm{sum}}(\sigma)`이면 $`\sigma[i\mapsto 0][a\mapsto 0]`에서 $`J`가 성립한다. 실제로 $`0\le 0\le\sigma(n)`이고 $`2\cdot 0=0\cdot 1`이다.
* *보존.* $`J(\sigma)`, $`\sigma(i)<\sigma(n)`, $`\sigma\vdash c\Downarrow\sigma'`를 가정하고 $`j=\sigma(i)`로 두자. 순차 합성 역전([2장 보조정리 2.6](chapter-02/index.html#ch02-s3))과 대입 보조정리([3장 보조정리 3.4](chapter-03/index.html#ch03-inversion))에서 $`\sigma'(i)=j+1`, $`\sigma'(a)=\sigma(a)+j+1`, $`\sigma'(n)=\sigma(n)`을 얻는다. 두 번째 대입이 _갱신된_ 인덱스를 읽는다는 점에 주의하라. $`j`와 $`j+1` 사이에는 정수가 없으므로 $`j<\sigma(n)`에서 $`j+1\le\sigma(n)`이 나오고, $`2(\sigma(a)+j+1)=j(j+1)+2(j+1)=(j+1)(j+2)`이다.
* *탈출.* $`J(\sigma)`와 $`\mathrm{F}_{i<n}(\sigma)`가 성립하면, 가드에서 $`\sigma(n)\le\sigma(i)`를, $`J`에서 $`\sigma(i)\le\sigma(n)`을 얻는다. 따라서 $`\sigma(i)=\sigma(n)`이고, $`J`의 등식은 곧 $`Q_{\mathrm{sum}}`이 된다. 두 부등식 가운데 가드에서 나오는 것은 하나뿐이다.

# Hoare 증명 체계
%%%
tag := "ch11-s3"
%%%

타당성은 실행에 관한 진술이다. 증명 체계는 실행을 언급하지 않는 규칙들로 삼중항을 유도한다.

*정의 11.4 (Hoare 증명 체계).* 아래 여섯 규칙(*Hoare 증명 체계*)으로 삼중항의 유한한 유도를 만들 수 있을 때 $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`라 쓰고 그 삼중항을 *유도 가능한 삼중항*이라 한다.

$$`\frac{}{\vdash_{\mathrm H}\{P\}\ \mathsf{skip}\ \{P\}}\ (\text{H-skip})\qquad\frac{}{\vdash_{\mathrm H}\{Q[e/x]\}\ x:=e\ \{Q\}}\ (\text{H-assign})`

$$`\frac{\vdash_{\mathrm H}\{P\}\,c_1\,\{R\}\qquad\vdash_{\mathrm H}\{R\}\,c_2\,\{Q\}}{\vdash_{\mathrm H}\{P\}\,(c_1;c_2)\,\{Q\}}\ (\text{H-seq})\qquad
\frac{\vdash_{\mathrm H}\{P\wedge\mathrm{T}_b\}\,c_1\,\{Q\}\qquad\vdash_{\mathrm H}\{P\wedge\mathrm{F}_b\}\,c_2\,\{Q\}}{\vdash_{\mathrm H}\{P\}\,\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\,\{Q\}}\ (\text{H-if})`

$$`\frac{\vdash_{\mathrm H}\{P\wedge\mathrm{T}_b\}\,c\,\{P\}}{\vdash_{\mathrm H}\{P\}\,\mathsf{while}\ b\ \mathsf{do}\ c\,\{P\wedge\mathrm{F}_b\}}\ (\text{H-while})\qquad
\frac{\forall\sigma,\ P(\sigma)\Rightarrow P_1(\sigma)\qquad\vdash_{\mathrm H}\{P_1\}\,c\,\{Q_1\}\qquad\forall\sigma',\ Q_1(\sigma')\Rightarrow Q(\sigma')}{\vdash_{\mathrm H}\{P\}\,c\,\{Q\}}\ (\text{H-cons})`

삼중항이 아닌 전제를 가진 규칙은 *귀결 규칙*(H-cons) 하나뿐이다. 그 두 함의는 _모든_ 상태에 대한 수학적 사실이다. 반복문 규칙은 언제나 사후 조건 $`P\wedge\mathrm{F}_b`를 내놓고, 귀결 규칙이 이를 더 약한 사후 조건으로 바꾼다.

*예 11.5 (합 계산 프로그램의 유도).* $`i<n`을 $`b`로 줄여 쓴다. 유도는 목표에서 출발하여 _거꾸로_ 만든다. 본체 끝에서 $`J`가 성립해야 하므로 $`a:=a+i` 직전에는 $`J[(a+i)/a]`가 필요하고, 이것이 $`i:=i+1`의 사후 조건이 된다. 예 11.3의 중간 상태 $`\sigma_1`에서 이 단언은 새 $`i`를 $`a`에 더하면 $`J`가 회복된다는 뜻이다.

1. $`\vdash_{\mathrm H}\{J[(a+i)/a]\}\ a:=a+i\ \{J\}` — H-assign 규칙.
2. $`\vdash_{\mathrm H}\{J[(a+i)/a][(i+1)/i]\}\ i:=i+1\ \{J[(a+i)/a]\}` — H-assign 규칙.
3. $`\vdash_{\mathrm H}\{J[(a+i)/a][(i+1)/i]\}\ c\ \{J\}` — 2행과 1행에 H-seq.
4. $`\vdash_{\mathrm H}\{J\wedge\mathrm{T}_b\}\ c\ \{J\}` — 3행에 H-cons. 사전 조건 쪽 함의를 풀어 쓰면 $`0\le i+1\le n\land 2(a+i+1)=(i+1)(i+2)`이며, 이것이 보존 사실이다.
5. $`\vdash_{\mathrm H}\{J\}\ W\ \{J\wedge\mathrm{F}_b\}` — 4행에 H-while.
6. $`\vdash_{\mathrm H}\{J\}\ W\ \{Q_{\mathrm{sum}}\}` — 탈출 사실을 써서 5행에 H-cons.
7. $`\vdash_{\mathrm H}\{J[0/a]\}\ a:=0\ \{J\}` — H-assign 규칙.
8. $`\vdash_{\mathrm H}\{J[0/a]\}\ (a:=0;W)\ \{Q_{\mathrm{sum}}\}` — 7행과 6행에 H-seq.
9. $`\vdash_{\mathrm H}\{J[0/a][0/i]\}\ i:=0\ \{J[0/a]\}` — H-assign 규칙.
10. $`\vdash_{\mathrm H}\{J[0/a][0/i]\}\ i:=0;(a:=0;W)\ \{Q_{\mathrm{sum}}\}` — 9행과 8행에 H-seq.
11. $`\vdash_{\mathrm H}\{P_{\mathrm{sum}}\}\ i:=0;(a:=0;W)\ \{Q_{\mathrm{sum}}\}` — 진입 사실을 써서 10행에 H-cons.

자명한 함의를 빼면 4, 6, 11행의 측면 조건은 예 11.3의 세 사실과 정확히 같다. 이 일치가 우연이 아님을 11.6절에서 보인다.

# 증명 체계의 건전성
%%%
tag := "ch11-s4"
%%%

*정리 11.6 (건전성).* 모든 단언 $`P,Q`와 모든 명령 $`c`에 대해, $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`이면 $`\models\{P\}\,c\,\{Q\}`이다.

*증명 전략.* Hoare 유도 $`H`에 대한 귀납법을 쓰며, 귀납 성질은 다음과 같다.

$$`V(H)\coloneqq\forall\sigma,\sigma'\in\Sigma,\ \bigl(P(\sigma)\land\sigma\vdash c\Downarrow\sigma'\bigr)\Longrightarrow Q(\sigma').`

반복문을 뺀 모든 규칙은 실행의 역전과 전제에 대한 귀납가정만으로 처리된다. 반복문의 경우는 다르다. $`H`에 대한 귀납법은 _본체_에 대한 가정만 주는데, 한 번 반복한 뒤 남은 실행은 다시 $`W` 자신의 실행이다. 그래서 이 경우에는 실행 유도 $`D:\sigma\vdash W\Downarrow\sigma'`에 대한 *중첩 귀납법*이 필요하다([9장 §9.3](chapter-09/index.html#ch09-s3)).

*표 11.1 (정리 11.6의 두 귀납법).*

:::table +header
*
  * 관점
  * 바깥 귀납
  * 안쪽 귀납 (반복문 경우에만)
*
  * 대상
  * Hoare 유도 $`H`
  * $`W`의 실행 유도 $`D`
*
  * 귀납 성질
  * $`V(H)` (타당성)
  * $`L(D)\coloneqq P(\sigma)\Rightarrow P(\sigma')\land B(b,\sigma')=\mathsf{false}`
*
  * 귀납가정을 쓰는 곳
  * 본체 $`c_1` ($`V(H_1)`를 통해)
  * 남은 루프 실행 $`D_2`
:::

*증명.* 반복문 경우를 제외하면 $`P(\sigma)`와 $`\sigma\vdash c\Downarrow\sigma'`를 만족하는 $`\sigma,\sigma'`를 고정한다. $`Q(\sigma')`를 보여야 한다.

1. *H-skip.* $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`를 역전하면 $`\sigma'=\sigma`이므로 $`Q(\sigma')`는 곧 $`P(\sigma)`이다.
2. *H-assign.* [10장 정리 10.10](chapter-10/index.html#ch10-s4)([3장 보조정리 3.4](chapter-03/index.html#ch03-inversion) 사용)에 따라 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이고, 정의에 의해 $`Q[e/x](\sigma)`는 $`Q(\sigma')`이다.
3. *H-seq.* [10장 보조정리 10.12(a)](chapter-10/index.html#ch10-s5)처럼 [2장 보조정리 2.6](chapter-02/index.html#ch02-s3)에서 $`\sigma\vdash c_1\Downarrow\sigma_1`이고 $`\sigma_1\vdash c_2\Downarrow\sigma'`인 상태 $`\sigma_1`을 얻는다. $`V(H_1)`에서 $`R(\sigma_1)`을, 이어서 $`V(H_2)`에서 $`Q(\sigma')`를 얻는다.
4. *H-if.* 조건문 규칙([A.5](imp-card/index.html#imp-a5))을 역전하면 $`B(b,\sigma)`가 고른 가지가 $`\sigma'`까지 실행된다. $`B(b,\sigma)=\mathsf{true}`이면 $`(P\wedge\mathrm{T}_b)(\sigma)`가 성립하므로 $`V(H_1)`에서 $`Q(\sigma')`를 얻고, $`B(b,\sigma)=\mathsf{false}`이면 $`(P\wedge\mathrm{F}_b)(\sigma)`가 성립하므로 $`V(H_2)`에서 $`Q(\sigma')`를 얻는다.
5. *H-cons.* [10장 보조정리 10.12(b)](chapter-10/index.html#ch10-s5)처럼 $`P(\sigma)`에서 $`P_1(\sigma)`를, $`V(H_1)`에서 $`Q_1(\sigma')`를, 둘째 함의에서 $`Q(\sigma')`를 얻는다.
6. *H-while.* 이 경우 $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이고 $`Q=P\wedge\mathrm{F}_b`이다. 전제 가정 $`V(H_1)`는 $`P`가 루프 불변식이라는 뜻이다(정의 11.2). $`D:\sigma\vdash W\Downarrow\sigma'`의 높이에 대한 귀납법([3장 §3.3](chapter-03/index.html#ch03-s1))으로 $`L(D)`를 증명한다.
   * *루프 탈출:* $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이므로 $`P(\sigma)`에서 $`P(\sigma')`와 $`B(b,\sigma')=\mathsf{false}`가 바로 나온다.
   * *루프 반복:* 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`이고 측면 조건은 $`B(b,\sigma)=\mathsf{true}`이다. $`P(\sigma)`를 가정하자. $`P(\sigma)`, $`B(b,\sigma)=\mathsf{true}`, $`D_1`에 $`V(H_1)`를 적용하면 $`P(\sigma_1)`을 얻고, $`P(\sigma_1)`에 안쪽 귀납가정 $`L(D_2)`를 적용하면 $`P(\sigma')`와 $`B(b,\sigma')=\mathsf{false}`를 얻는다.

이로써 $`W`의 모든 유도에 대해 $`L(D)`가 성립하고, 따라서 $`V(H)`가 성립한다. 정의 11.4의 모든 규칙이 $`V`를 보존하므로 모든 유도 $`H`에 대해 $`V(H)`가 성립한다. $`\square`

:::disclosure
Lean 4 형식화 · hoareSound

```signature
theorem PLBook.IMP.hoareSound
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (derivation : PLBook.IMP.Hoare P c Q) :
    PLBook.IMP.Valid P c Q
```

`Hoare` 유도에 대한 귀납법으로 증명하며(`assignmentValid`, `validSequence`, `validConsequence`, 그리고 `cond`에서 `beval s b`로 분기), `loop` 경우는 while 루프의 `cexec` 유도에 대해 귀납하는 비공개 보조정리 `loopValid`에 맡긴다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#hoareSound)
:::

*범위와 반례.* 타당성은 _종료하는_ 실행에 대해서만 말한다. $`W_0=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`이라 하자. $`\mathrm{F}_{\mathsf{true}}`를 만족하는 상태는 없으므로 모든 $`P`와 $`Q`에 대해 $`\vdash_{\mathrm H}\{P\}\,W_0\,\{Q\}`를 유도할 수 있다(연습문제 11.4). 정리 11.6에 의해 이 삼중항들은 타당하지만, $`W_0`에 종료하는 실행이 없기 때문에 공허하게 타당할 뿐이다([2장 §2.4](chapter-02/index.html#ch02-s4)). 종료 문제는 [12장](chapter-12/index.html)에서 다룬다.

*표 11.2 (건전성과 상대적 완전성의 대조).*

:::table +header
*
  * 관점
  * *건전성*
  * *상대적 완전성*
*
  * 방향
  * $`\vdash_{\mathrm H}\ \Longrightarrow\ \models`
  * $`\models\ \Longrightarrow\ \vdash_{\mathrm H}`
*
  * 핵심 도구
  * 유도에 대한 귀납법
  * 가장 약한 타당한 사전 조건으로서의 $`\mathrm{wlp}`
*
  * 이 책에서의 상태
  * 정리 11.6
  * §11.5와 [12장 §12.7](chapter-12/index.html#ch12-s7)에서 논의
:::

# while에 불변식이 필요한 이유: 고정점으로서의 wlp
%%%
tag := "ch11-s5"
%%%

[10장 정의 10.14](chapter-10/index.html#ch10-s6)의 의미론적 최약 자유 사전 조건을 떠올리자.

$$`\mathrm{wlp}(c,Q)(\sigma)\iff\forall\sigma'\in\Sigma,\ \sigma\vdash c\Downarrow\sigma'\Rightarrow Q(\sigma').`

[10장 정리 10.15](chapter-10/index.html#ch10-s6)에 따라 $`\models\{P\}\,c\,\{Q\}`는 모든 상태에서 $`P\Rightarrow\mathrm{wlp}(c,Q)`가 성립하는 것과 동치이다. 루프가 없는 명령에서는 [정리 10.18](chapter-10/index.html#ch10-s6)로 $`\mathrm{wlp}`를 구문적으로 계산할 수 있다.

$$`\mathrm{wlp}(x:=e,Q)=Q[e/x],\quad \mathrm{wlp}(c_1;c_2,Q)=\mathrm{wlp}(c_1,\mathrm{wlp}(c_2,Q)),\quad \mathrm{wlp}(\mathsf{if}\ldots,Q)=(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c_1,Q))\wedge(\mathrm{F}_b\Rightarrow\mathrm{wlp}(c_2,Q)).`

*보조정리 11.7 (while의 wlp에 대한 고정점 등식).* $`W=\mathsf{while}\ b\ \mathsf{do}\ c`이고 $`I=\mathrm{wlp}(W,Q)`라 하자. 그러면 모든 상태 $`\sigma`에 대해 다음이 성립한다.

$$`I(\sigma)\iff\bigl(\mathrm{T}_b(\sigma)\Rightarrow\mathrm{wlp}(c,I)(\sigma)\bigr)\land\bigl(\mathrm{F}_b(\sigma)\Rightarrow Q(\sigma)\bigr).`

*증명 전략.* 루프 펼침 $`W\equiv\mathsf{if}\ b\ \mathsf{then}\ (c;W)\ \mathsf{else}\ \mathsf{skip}`([6장 정리 6.7](chapter-06/index.html#ch06-s2))을 떠올리자. 두 큰걸음 루프 규칙과 역전에서 직접 양변이 정확히 같은 최종 상태들을 양화함을 확인한다.

:::disclosure
심화 읽기 · 루프 규칙에서 두 함의 이끌어 내기

*증명.*

1. [A.5](imp-card/index.html#imp-a5)의 두 루프 규칙과 역전([3장 보조정리 3.3](chapter-03/index.html#ch03-inversion))에 의해, $`\sigma\vdash W\Downarrow\sigma'`는 $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이거나, $`B(b,\sigma)=\mathsf{true}`이고 $`\sigma\vdash c\Downarrow\sigma_1`, $`\sigma_1\vdash W\Downarrow\sigma'`인 $`\sigma_1`이 있는 것과 동치이다.
2. $`\mathrm{F}_b(\sigma)`라 하자. 최종 상태는 $`\sigma` 하나뿐이므로 $`I(\sigma)\iff Q(\sigma)`이다.
3. $`\mathrm{T}_b(\sigma)`라 하자. $`\sigma`에서 출발한 $`W`의 최종 상태는 $`c`로 도달하는 상태 $`\sigma_1`들에서 출발한 $`W`의 최종 상태와 정확히 같다. 따라서 $`I(\sigma)\iff\forall\sigma_1,\ \sigma\vdash c\Downarrow\sigma_1\Rightarrow I(\sigma_1)`이고, 우변은 $`\mathrm{wlp}(c,I)(\sigma)`이다.
4. 가드가 가질 수 있는 두 값에 대해 2단계와 3단계를 합치면 주장이 나온다. $`\square`
:::

:::disclosure
Lean 4 형식화 · wlpWhile

```signature
theorem PLBook.IMP.wlpWhile
    (b : PLBook.IMP.bexp) (c : PLBook.IMP.com)
    (Q : PLBook.IMP.Assertion) (s : PLBook.IMP.store) :
    PLBook.IMP.wlp (.WHILE b c) Q s ↔
      (PLBook.IMP.beval s b = true →
        PLBook.IMP.wlp c (PLBook.IMP.wlp (.WHILE b c) Q) s) ∧
      (PLBook.IMP.beval s b = false → Q s)
```

정방향에는 `.cexec_while_loop`와 `.cexec_while_done`을, 역방향에는 `whileInversion`을 쓴다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#wlpWhile)
:::

이 등식은 $`I`를 자기 자신으로 정의한다. 다음 연산자를 정의하자.

$$`\Phi(X)\coloneqq(\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,X))\wedge(\mathrm{F}_b\Rightarrow Q).`

보조정리 11.7은 $`\mathrm{wlp}(W,Q)`가 $`\Phi`의 고정점이라는 말이다. 실제로는 함의 순서에서 *최대 고정점*이다. 모든 후고정점이 그 아래에 놓인다. 루프 없는 구문적 계산으로는 이 고정점을 직접 만들 수 없다. 펼칠 때마다 $`\Phi(\top),\Phi^2(\top),\dots`처럼 층이 하나씩 늘어날 뿐이기 때문이다. [8장 정리 8.13](chapter-08/index.html#ch08-s5)의 최소 고정점 의미론을 술어의 관점에서 쌍대로 본 것이다. 일반적으로 이 고정점을 표현하는 유한한 식을 프로그램 텍스트만으로는 만들 수 없다.

왜 최대일까? 어떤 상태에서 출발해 종료하는 모든 실행이 $`Q`를 만족하면 그 상태는 $`\mathrm{wlp}(W,Q)`에 속한다. `while true do skip`은 검사할 종료 실행이 하나도 없다. 그래서 모든 상태가 조건을 만족한다. 다음 따름정리는 일반적인 루프에서도 두 함의를 만족하는 후보가 고르는 상태들이 모두 이 집합에 속함을 보인다.

*따름정리 11.8 (불변식은 후고정점이다).* 모든 상태에서 $`J\Rightarrow\Phi(J)`가 성립하면—곧 모든 상태에서 $`J\wedge\mathrm{T}_b\Rightarrow\mathrm{wlp}(c,J)`(보존)와 $`J\wedge\mathrm{F}_b\Rightarrow Q`(탈출)가 성립하면—모든 상태에서 $`J\Rightarrow\mathrm{wlp}(W,Q)`이며, 같은 말로 $`\models\{J\}\,W\,\{Q\}`이다.

*증명.* 보존 함의는 $`J`가 루프 불변식(정의 11.2)이라는 뜻이다. 정리 11.6의 반복문 경우에 의해 $`\models\{J\}\,W\,\{J\wedge\mathrm{F}_b\}`가 성립한다. 여기에 탈출 함의를 [10장 보조정리 10.12(b)](chapter-10/index.html#ch10-s5)로 합치면 $`\models\{J\}\,W\,\{Q\}`를 얻고, [정리 10.15](chapter-10/index.html#ch10-s6)로 이를 $`J\Rightarrow\mathrm{wlp}(W,Q)`로 바꾼다. $`\square`

:::disclosure
Lean 4 형식화 · invariantPostFixed

```signature
theorem PLBook.IMP.invariantPostFixed
    (J Q : PLBook.IMP.Assertion) (b : PLBook.IMP.bexp) (c : PLBook.IMP.com)
    (pres : ∀ s, J s → PLBook.IMP.beval s b = true → PLBook.IMP.wlp c J s)
    (exit : ∀ s, J s → PLBook.IMP.beval s b = false → Q s) :
    ∀ s, J s → PLBook.IMP.wlp (.WHILE b c) Q s
```

보존과 탈출 가정에 `validIffWlp.mp`, `validConsequence`, `loopValid`를 적용해 증명한다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#invariantPostFixed)
:::

프로그래머에게 불변식을 요구하는 까닭이 이것이다. 불변식 $`J`는 고정점을 아래에서 근사하는 유한한 증인이며, 우리는 두 함의만 확인하면 된다. $`\mathrm{wlp}(W,Q)` 자체를 계산할 일은 없다.

# 주석 달린 명령과 검증 조건
%%%
tag := "ch11-s6"
%%%

예 11.5에서 창의성이 필요한 곳은 $`J`를 고르는 한 군데뿐이었고, 나머지는 모두 기계적이었다. 검증 조건 생성은 이 관찰을 정확한 형태로 만든다.

*정의 11.9 (주석 달린 명령).* *주석 달린 명령*의 구문은 다음과 같다.

$$`C::=\mathsf{skip}\mid x:=e\mid C_1;C_2\mid \mathsf{if}\ b\ \mathsf{then}\ C_1\ \mathsf{else}\ C_2\mid \{I\}\ \mathsf{while}\ b\ \mathsf{do}\ C,`

여기서 $`I`는 단언이다. *지우기* $`|C|`는 모든 주석을 지워 보통의 IMP 명령을 돌려준다.

*정의 11.10 (pre와 vc).* 두 함수 모두 $`C`에 대한 구조적 재귀로 정의한다. $`\mathrm{pre}(C,Q)`는 단언을 돌려주고, $`\mathrm{vc}(C,Q)`는 명제(모든 상태에서 성립해야 하는 함의들의 논리곱, 곧 *검증 조건*)를 돌려준다.

*표 11.3 ($`\mathrm{pre}`와 $`\mathrm{vc}`의 정의).*

:::table +header
*
  * $`C`
  * $`\mathrm{pre}(C,Q)`
  * $`\mathrm{vc}(C,Q)`
*
  * $`\mathsf{skip}`
  * $`Q`
  * $`\top`
*
  * $`x:=e`
  * $`Q[e/x]`
  * $`\top`
*
  * $`C_1;C_2`
  * $`\mathrm{pre}(C_1,\mathrm{pre}(C_2,Q))`
  * $`\mathrm{vc}(C_1,\mathrm{pre}(C_2,Q))\land\mathrm{vc}(C_2,Q)`
*
  * $`\mathsf{if}\ b\ \mathsf{then}\ C_1\ \mathsf{else}\ C_2`
  * $`(\mathrm{T}_b\Rightarrow\mathrm{pre}(C_1,Q))\wedge(\mathrm{F}_b\Rightarrow\mathrm{pre}(C_2,Q))`
  * $`\mathrm{vc}(C_1,Q)\land\mathrm{vc}(C_2,Q)`
*
  * $`\{I\}\ \mathsf{while}\ b\ \mathsf{do}\ C`
  * $`I`
  * $`\bigl(\forall\sigma,\ (I\wedge\mathrm{T}_b)(\sigma)\Rightarrow\mathrm{pre}(C,I)(\sigma)\bigr)\land\bigl(\forall\sigma,\ (I\wedge\mathrm{F}_b)(\sigma)\Rightarrow Q(\sigma)\bigr)\land\mathrm{vc}(C,I)`
:::

$`\mathrm{pre}`는 “각 루프를 그 주석으로 바꾼 $`\mathrm{wlp}`”로 읽으면 된다. $`\mathrm{vc}`는 이때 증명해야 할 조건을 모은다. 루프마다 따름정리 11.8의 두 조건을 확인한다. $`\{P\}\,C\,\{Q\}`에 대한 검증 과제 전체는 다음과 같다.

$$`\mathrm{VC}(P,C,Q)\coloneqq\bigl(\forall\sigma,\ P(\sigma)\Rightarrow\mathrm{pre}(C,Q)(\sigma)\bigr)\land\mathrm{vc}(C,Q).`

*정리 11.11 (VCG의 건전성).* 모든 주석 달린 명령 $`C`와 모든 단언 $`Q`에 대해, $`\mathrm{vc}(C,Q)`가 성립하면 $`\vdash_{\mathrm H}\{\mathrm{pre}(C,Q)\}\,|C|\,\{Q\}`이다. 따라서 $`\mathrm{VC}(P,C,Q)`가 성립하면 $`\models\{P\}\,|C|\,\{Q\}`이다.

*증명 전략.* $`C`에 대한 구조적 귀납법을 쓰되, 귀납 성질 안에서 $`Q`를 _전칭 양화_한다.

$$`S(C)\coloneqq\forall Q,\ \mathrm{vc}(C,Q)\Longrightarrow\ \vdash_{\mathrm H}\{\mathrm{pre}(C,Q)\}\,|C|\,\{Q\}.`

순차 합성에서는 $`C_1`의 귀납가정에 사후 조건 $`\mathrm{pre}(C_2,Q)`를 넣는다. 반복문에서는 $`I`를 넣는다. 이렇게 사후 조건을 바꿔 쓰려면 양화사를 귀납 명제 안에 두어야 한다. [3장 정리 3.7](chapter-03/index.html#ch03-s2)의 결정성 증명에서 얻은 교훈과 같다. 여기서는(유도에 대한 귀납법 없이) 구조적 귀납법만으로 충분하다. $`\mathrm{pre}`와 $`\mathrm{vc}`는 구문에 대해 재귀하고 루프는 주석에서 끊기기 때문이다.

루프의 경우에는 귀납가정을 써서 본체 실행 뒤에 주석이 다시 성립함을 보인다. 보존 조건은 본체를 시작할 때 필요한 전제를 준다. 가드가 거짓이면 탈출 조건으로 $`Q`를 얻는다.

:::disclosure
심화 읽기 · 명령의 형태별로 VCG 건전성 증명하기

*증명.*

1. *skip과 대입.* H-skip과 H-assign을 바로 적용한다.
2. *순차 합성 $`C_1;C_2`.* $`\mathrm{vc}(C_2,Q)`와 $`S(C_2)`에서 $`\vdash_{\mathrm H}\{\mathrm{pre}(C_2,Q)\}\,|C_2|\,\{Q\}`를 얻는다. $`\mathrm{vc}(C_1,\mathrm{pre}(C_2,Q))`와 $`\mathrm{pre}(C_2,Q)`로 구체화한 $`S(C_1)`에서 $`\vdash_{\mathrm H}\{\mathrm{pre}(C_1,\mathrm{pre}(C_2,Q))\}\,|C_1|\,\{\mathrm{pre}(C_2,Q)\}`를 얻는다. 둘을 H-seq로 합친다.
3. *조건문.* $`\mathrm{pre}(\mathsf{if}\ b\ \mathsf{then}\ C_1\ \mathsf{else}\ C_2,\,Q)`를 $`p`라 쓰자. $`S(C_1)`에서 $`\vdash_{\mathrm H}\{\mathrm{pre}(C_1,Q)\}\,|C_1|\,\{Q\}`를 얻는다. 모든 상태에서 $`p\wedge\mathrm{T}_b\Rightarrow\mathrm{pre}(C_1,Q)`이므로 H-cons로 $`\vdash_{\mathrm H}\{p\wedge\mathrm{T}_b\}\,|C_1|\,\{Q\}`를 얻는다. else 가지도 대칭적이다. 이제 H-if를 적용한다.
4. *반복문 $`\{I\}\ \mathsf{while}\ b\ \mathsf{do}\ C_1`.* 사후 조건 $`I`에서의 $`S(C_1)`과 $`\mathrm{vc}(C_1,I)`로 $`\vdash_{\mathrm H}\{\mathrm{pre}(C_1,I)\}\,|C_1|\,\{I\}`를 얻는다. $`\mathrm{vc}`의 첫째 연언항과 H-cons로 $`\vdash_{\mathrm H}\{I\wedge\mathrm{T}_b\}\,|C_1|\,\{I\}`를, H-while로 $`\vdash_{\mathrm H}\{I\}\,W\,\{I\wedge\mathrm{F}_b\}`를 얻는다. $`\mathrm{vc}`의 둘째 연언항과 H-cons로 $`\vdash_{\mathrm H}\{I\}\,W\,\{Q\}`를 얻으며, $`I=\mathrm{pre}(\{I\}\,W,Q)`이다.
5. *귀결.* $`\mathrm{VC}(P,C,Q)`가 주어지면 $`P\Rightarrow\mathrm{pre}(C,Q)`로 H-cons를 적용해 $`\vdash_{\mathrm H}\{P\}\,|C|\,\{Q\}`를 얻고, 정리 11.6을 적용한다. $`\square`
:::

:::disclosure
Lean 4 형식화 · vcSound & vcSoundValid

```signature
theorem PLBook.IMP.vcSound (c : PLBook.IMP.acom) :
    ∀ Q, PLBook.IMP.vc c Q → PLBook.IMP.Hoare (PLBook.IMP.pre c Q) c.erase Q
```

```signature
theorem PLBook.IMP.vcSoundValid
    (P Q : PLBook.IMP.Assertion) (c : PLBook.IMP.acom)
    (entry : ∀ s, P s → PLBook.IMP.pre c Q s) (hvc : PLBook.IMP.vc c Q) :
    PLBook.IMP.Valid P c.erase Q
```

`vcSound`는 `Q`를 귀납 목표 안에 양화한 채 주석 달린 명령 `c`에 대해 구조적 귀납법으로 증명하고, `vcSoundValid`는 `vcSound`를 `.consequence`와 `hoareSound`로 감싼다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#vcSound)
:::

고정된 주석에 대해 VCG는 건전하지만 완전하지는 않다. 프로그램이 올바르더라도 주석이 나쁘면 $`\mathrm{vc}`가 거짓이 될 수 있다. 이때 반박되는 것은 프로그램이 아니라 주석이다. 단언으로 임의의 술어를 허용한다면, 따름정리 11.8에 의해 표준 주석 $`I=\mathrm{wlp}(W,Q)`는 언제나 통한다.

*예 11.12 (합 계산 루프에 VCG 적용).* 루프에 $`J`를 주석으로 단다.

$$`C=i:=0;\ \bigl(a:=0;\ \{J\}\ \mathsf{while}\ i<n\ \mathsf{do}\ (i:=i+1;\ a:=a+i)\bigr),\qquad Q=Q_{\mathrm{sum}}.`

안쪽부터 계산한다.

1. $`I=J`에 대한 본체: $`\mathrm{pre}(a:=a+i,J)=J[(a+i)/a]`이므로 $`\mathrm{pre}(\text{body},J)=J[(a+i)/a][(i+1)/i]`, 곧 $`0\le i+1\le n\land 2(a+i+1)=(i+1)(i+2)`이다. 본체의 $`\mathrm{vc}`는 $`\top`이다.
2. 루프: $`\mathrm{pre}=J`이고, $`\mathrm{vc}`는 (VC1) $`J\wedge(i<n)\Rightarrow 0\le i+1\le n\land 2(a+i+1)=(i+1)(i+2)`와 (VC2) $`J\wedge(n\le i)\Rightarrow 2a=n(n+1)`로 이루어진다.
3. $`a:=0`: $`\mathrm{pre}=J[0/a]`. $`i:=0`: $`\mathrm{pre}=J[0/a][0/i]=(0\le 0\le n\land 0=0)`.
4. 최상위 증명 의무는 (VC0) $`0\le n\Rightarrow 0\le 0\le n\land 2\cdot 0=0\cdot 1`이다.

VC0, VC1, VC2는 예 11.3의 진입·보존·탈출 사실과 정확히 같고, 예 11.5의 11, 4, 6행 측면 조건과도 정확히 같다. 셋 모두 순수한 정수 산술이므로 SMT 풀이기로 해결할 수 있다. Dafny나 Why3 같은 도구의 구조가 바로 이것이다. 사람은 불변식을 주고, VCG는 식을 만들고, 풀이기가 그 식을 확인한다.

# 불변식 후보 찾기
%%%
tag := "ch11-s7"
%%%

VCG를 쓰면 창의성은 모두 불변식으로 옮겨 간다. 표 11.4의 발견법이 흔히 쓰인다. 어느 것이나 _추측_일 뿐이며, 맞는지는 $`\mathrm{vc}`가 확인하거나 반박한다.

*표 11.4 (루프 불변식을 찾는 발견법).*

:::table +header
*
  * 발견법
  * 착상
  * 합 계산 루프
  * 흔한 실패
*
  * 실행을 표로 정리
  * 검사 시점마다 변수 값을 기록하고 관계를 맞춘다
  * $`(0,0),(1,1),(2,3),(3,6)\Rightarrow 2a=i(i+1)`
  * 표본에는 맞지만 일반적으로 보존되지 않는다
*
  * 사후 조건 일반화
  * 상수($`n`)를 루프 변수($`i`)로 바꾼다
  * $`2a=n(n+1)\rightsquigarrow 2a=i(i+1)`
  * $`i=n`을 되찾으려면 범위 조건이 더 필요하다
*
  * 가드 여집합 범위 추가
  * $`\mathrm{F}_b`와 함께 탈출 값을 강제하는 범위를 넣는다
  * $`i\le n`
  * 빠뜨리면 $`\Rightarrow` VC2가 실패한다 (연습문제 11.1)
*
  * 틀(frame) 사실
  * 루프가 바꾸지 않는 변수를 기록한다
  * $`n`은 바뀌지 않음 (여기서는 암묵적)
  * 사전 조건이 수정되는 변수를 언급할 때 빠지기 쉽다
*
  * 보존 실패 시 강화
  * 실패한 VC1에서 빠진 사실을 읽어 낸다
  * 아래 예 11.13의 짝수성
  * 강화하면 진입(VC0)이 깨질 수 있다
*
  * 추상 해석 ([부록 A.4–A.6](appendix-a4/index.html))
  * 구간·짝홀성을 자동으로 계산한다
  * $`0\le i`
  * 추상 영역으로는 $`2a=i(i+1)`을 표현할 수 없다
:::

*예 11.13 (도달 가능성과 귀납성).* $`x=0`에서 출발하여 $`x<9`인 동안 $`x:=x+2`를 실행한다. 단언 $`x\le 10`은 루프 불변식이지만, $`\mathrm{F}_{x<9}`와 함께 쓰면 도달할 수 없는 값 $`x=9`도 허용하므로 탈출 값 $`x=10`을 증명하지 못한다. 불변식을 “$`x\le 10`이고 $`x`는 짝수”로 강화하면 해결된다. 검증 조건은 도달 가능한 상태뿐 아니라 _모든_ 상태에서 성립해야 한다.

# 범위와 12장으로 가는 다리
%%%
tag := "ch11-s8"
%%%

* VCG가 확립하는 것은 _부분_ 정확성뿐이다. $`W_0=\mathsf{while\ true\ do\ skip}`에 $`\top`을 주석으로 달면 모든 검증 조건이 자명해진다.
* 루프 없는 코드에서 $`\mathrm{pre}`는 $`\mathrm{wlp}`와 일치한다. 루프에서는 주석을 쓴다. 따름정리 11.8의 전제가 성립하면 이 주석은 건전한 아래 근사다.
* 모든 상태에서 보존과 탈출을 나타내는 두 의미적 함의가 성립하면 따름정리 11.8로 $`I\Rightarrow\mathrm{wlp}(W,Q)`를 얻는다. 표 11.3의 구문적 검증 조건은 이 두 함의를 보이기에 충분하다(정리 11.11). 여기에는 본체 내부의 검증 조건도 포함된다. 예를 들어 `while false do skip`에 $`I=\top`을 붙이고 사후 조건을 $`Q=\mathsf{false}`로 두면 탈출 조건은 $`\top\Rightarrow\mathsf{false}`이다. 루프는 즉시 끝난다. 모든 상태에서 주석은 참이지만 사후 조건은 어느 상태에서도 성립하지 않는다.
* [12장](chapter-12/index.html)은 반복문 규칙에 변량 $`\mu:\Sigma\to\mathbb N`을 더해 종료를 보장하고, $`\mathrm{wlp}`를 전체 정확성의 최약 사전 조건 $`\mathrm{wp}`와 나란히 놓는다.

# 연습문제
%%%
tag := "ch11-s9"
number := false
%%%

*11.1.* $`J`에서 $`i\le n`을 빼고, 예 11.5 _전체_에서 $`J`를 이 약해진 단언으로 바꾸어라. 약해진 단언과 $`\mathrm{F}_{i<n}`은 만족하지만 $`Q_{\mathrm{sum}}`은 만족하지 않는 상태를 하나 제시하라. 예 11.5의 몇 행 측면 조건이 실패하는가? 예 11.12의 어느 VC가 실패하는가?

*11.2.* 본체의 대입 순서를 바꾸어 $`a:=a+i;\ i:=i+1`로 두자. $`n=2`로 루프를 실행해 보고, $`0\le i\le n`과 함께 루프 불변식이 되는 $`a`와 $`i` 사이의 등식을 찾아 보존을 확인하라.

*11.3.* H-while의 전제를 $`\vdash_{\mathrm H}\{P\wedge\mathrm{F}_b\}\,c\,\{P\}`로 바꾸어라. $`P`를 단언 $`x=0`으로 두고, 바뀐 규칙으로 $`\vdash_{\mathrm H}\{P\}\ \mathsf{while}\ x<1\ \mathsf{do}\ x:=5\ \{P\wedge\mathrm{F}_{x<1}\}`을 유도한 뒤 이 삼중항이 타당하지 않음을 보여라. 정리 11.6의 반복 경우에서 어느 단계가 실패하는가?

*11.4.* $`W_0=\mathsf{while}\ \mathsf{true}\ \mathsf{do}\ \mathsf{skip}`이라 하자. 임의의 단언 $`P,Q`에 대해 예 11.5의 형식으로 $`\vdash_{\mathrm H}\{P\}\,W_0\,\{Q\}`를 네 줄로 유도하라. 정리 11.6의 증명에 끝나지 않는 실행을 위한 경우가 필요 없는 까닭은 무엇인가?

*11.5.* 홀수 합 루프 $`\{I\}\ \mathsf{while}\ i<n\ \mathsf{do}\ (a:=a+i+i+1;\ i:=i+1)`에 대해 초기화 $`a:=0;\,i:=0`과 사후 조건 $`Q=(a=n^2)`로 $`\mathrm{pre}`와 $`\mathrm{vc}`를 계산하라. $`\mathrm{VC}(0\le n,C,Q)`가 성립하도록 $`I`를 고르고 세 의무를 모두 확인하라.

*11.6.* 루프 펼침에 기대지 말고 큰걸음 실행 규칙만으로 보조정리 11.7의 한 방향을 직접 증명하라.

*11.7.* $`\models\{\top\}\,|C|\,\{Q\}`는 성립하지만 $`\mathrm{vc}(C,Q)`는 거짓인 주석 달린 명령 $`C`와 사후 조건 $`Q`를 제시하라.

::::proofExercise
정리 11.6의 반복문 규칙 건전성을 증명하라. 본체 가정 $`V(H_1)`가 주어졌을 때, 루프 실행 $`D:\sigma\vdash W\Downarrow\sigma'`에 대한 귀납법으로 $`L(D)`를 보여라. 그다음 정리 11.11의 구조적 귀납법에 왜 중첩 실행 귀납이 필요 없는지 설명하라.

:::disclosure
증명 개요

정리 11.6에서는 Hoare 유도 $`H`에 대한 바깥 귀납법으로 $`V(H)\coloneqq\forall\sigma,\sigma',\ (P(\sigma)\land\sigma\vdash c\Downarrow\sigma')\Rightarrow Q(\sigma')`를 보이고, 반복문 경우에서는 $`D:\sigma\vdash W\Downarrow\sigma'`의 높이에 대한 중첩 귀납법으로 $`L(D)\coloneqq P(\sigma)\Rightarrow(P(\sigma')\land B(b,\sigma')=\mathsf{false})`를 보인다. 정리 11.11에서는 $`S(C)\coloneqq\forall Q,\ \mathrm{vc}(C,Q)\Rightarrow\vdash_{\mathrm H}\{\mathrm{pre}(C,Q)\}\,|C|\,\{Q\}`에 대해 $`C`에 대한 구조적 귀납법으로 Hoare 유도를 직접 만들고, 그 뒤에 정리 11.6이 의미론적 건전성을 부여한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch11-s10"
number := false
%%%

*정의 · 10분.* $`n=3`으로 합 계산 루프를 실행해 각 루프 검사 시점의 $`i`와 $`a`를 적는다. $`\mathrm{T}_b`, $`\mathrm{F}_b`(정의 11.1)와 정의 11.2를 적고, $`i`의 옛 값과 새 값을 따로 열로 나누어 한 번의 반복에 대한 보존을 확인한다.

*공동 증명 · 30분.* $`V(H)`와 표 11.1을 적은 뒤 정리 11.6의 반복문 경우 전체($`V(H_1)`, $`L(D)`, 루프 탈출, 루프 반복)를 발표한다. 이어서 $`\mathrm{pre}`와 $`\mathrm{vc}`(표 11.3)를 적고 정리 11.11의 순차 합성·반복문 경우를 증명하면서 왜 $`Q`를 $`S(C)` 안에 양화해야 하는지 설명한다.

*증명 검토 · 20분.* 연습문제 11.3으로 잘못된 반복문 규칙 아래서 실패하는 단계를 찾는다. 연습문제 11.1을 예 11.5와 예 11.12 양쪽에서 확인하고, 예 11.13으로 도달 가능성과 귀납성을 구별한다.

*진행자 힌트.* 정리 11.6의 반복 단계에서는 어느 귀납가정이 본체를, 어느 귀납가정이 남은 루프를 맡는지 묻는다. 예 11.12의 VC0, VC1, VC2를 예 11.5의 11, 4, 6행과 나란히 놓아 VCG가 똑같은 의무를 기계적으로 뽑아냄을 보이게 한다.

# 해답과 더 읽을거리
%%%
tag := "ch11-s11"
number := false
%%%

*11.1.* $`\sigma(n)=1`, $`\sigma(i)=2`, $`\sigma(a)=3`으로 둔다. 그러면 $`\sigma(n)\le\sigma(i)`이므로 $`\mathrm{F}_{i<n}(\sigma)`가 성립하고, $`0\le\sigma(i)`와 $`2\sigma(a)=6=\sigma(i)(\sigma(i)+1)`도 성립하지만 $`\sigma(n)(\sigma(n)+1)=2\ne6`이다. 예 11.5의 6행 탈출 함의와 예 11.12의 VC2가 모두 실패한다. 이 상태는 도달 가능할 필요가 없으며, H-cons의 함의 전제나 VC는 모든 상태에서 성립해야 하므로 반박되는 것은 프로그램이 아니라 증명이다.

*11.2.* 루프 검사 시점의 값은 $`(i,a)=(0,0),(1,0),(2,1)`이다. $`0\le i\le n\land 2a=i(i-1)`을 쓴다. 보존을 보려면 $`j=\sigma(i)`이고 $`2\sigma(a)=j(j-1)`이라 두자. 본체는 $`\sigma(a)+j`를 쓴 뒤 $`j+1`을 쓰며, $`2(\sigma(a)+j)=j(j-1)+2j=(j+1)j`이다. 범위는 예 11.3과 같고 탈출 시 $`2a=n(n-1)`이다.

*11.3.* 단언 $`P\wedge\mathrm{F}_{x<1}`은 $`\sigma(x)=0`과 $`1\le\sigma(x)`를 동시에 요구하므로 어떤 상태에서도 성립하지 않는다. H-assign으로 $`\vdash_{\mathrm H}\{P[5/x]\}\,x:=5\,\{P\}`를 얻고, 사전 조건 함의의 좌변이 만족 불가능하므로 H-cons가 바뀐 전제를 준다. 바뀐 규칙으로 삼중항을 유도할 수 있다. 그러나 $`\sigma(x)=0`에서 출발하면 가드가 참이고 본체가 $`\sigma_1=\sigma[x\mapsto5]`를 돌려주어 $`\sigma'=\sigma_1`에서 루프를 빠져나오는데, 거기서 $`P(\sigma')`가 거짓이다. 정리 11.6의 반복 경우에서 $`V(H_1)`를 적용하는 단계는 $`B(b,\sigma)=\mathsf{true}`일 때의 본체 가정을 필요로 하지만, 바뀐 가정은 $`B(b,\sigma)=\mathsf{false}`일 때만 다룬다.

*11.4.* (1) H-skip으로 $`\vdash_{\mathrm H}\{P\wedge\mathrm{T}_{\mathsf{true}}\}\,\mathsf{skip}\,\{P\wedge\mathrm{T}_{\mathsf{true}}\}`. (2) H-cons로 $`\vdash_{\mathrm H}\{P\wedge\mathrm{T}_{\mathsf{true}}\}\,\mathsf{skip}\,\{P\}`. (3) H-while로 $`\vdash_{\mathrm H}\{P\}\,W_0\,\{P\wedge\mathrm{F}_{\mathsf{true}}\}`. (4) $`P\wedge\mathrm{F}_{\mathsf{true}}`를 만족하는 상태가 없으므로 H-cons로 $`\vdash_{\mathrm H}\{P\}\,W_0\,\{Q\}`. 성질 $`V(H)`는 종료하는 실행의 최종 상태를, $`L(D)`는 유한한 유도를 양화하므로, 발산하는 실행은 확인할 경우를 만들지 않는다.

*11.5.* $`I\coloneqq(0\le i\le n\land a=i^2)`로 둔다. 본체를 거꾸로 계산하면 $`\mathrm{pre}(\text{body},I)=\bigl(0\le i+1\le n\land a+i+i+1=(i+1)^2\bigr)`이다. 따라서 VC1은 $`0\le i<n\land a=i^2\Rightarrow 0\le i+1\le n\land i^2+2i+1=(i+1)^2`로, VC2는 $`0\le i\le n\land a=i^2\land n\le i\Rightarrow a=n^2`로, VC0은 $`0\le n\Rightarrow 0\le 0\le n\land 0=0^2`로 귀결되며 셋 모두 성립한다.

*11.6.* ($`\Rightarrow`) 방향: $`\mathrm{wlp}(W,Q)(\sigma)`를 가정하자. $`B(b,\sigma)=\mathsf{false}`이면 루프 탈출 규칙으로 $`\sigma\vdash W\Downarrow\sigma`를 유도하므로 $`Q(\sigma)`가 성립한다. $`B(b,\sigma)=\mathsf{true}`이면 $`\sigma\vdash c\Downarrow\sigma_1`, $`\sigma_1\vdash W\Downarrow\sigma'`인 $`\sigma_1,\sigma'`를 고정할 때 루프 반복 규칙으로 $`\sigma\vdash W\Downarrow\sigma'`를 유도하므로 $`Q(\sigma')`가 성립하여 $`\mathrm{wlp}(c,\mathrm{wlp}(W,Q))(\sigma)`를 얻는다. 역방향은 $`\sigma\vdash W\Downarrow\sigma'`를 루프 탈출 또는 루프 반복 규칙으로 역전한다.

*11.7.* $`C=\bigl(x:=0;\ \{\top\}\ \mathsf{while}\ 0<x\ \mathsf{do}\ x:=x-1\bigr)`과 $`Q=(x=0)`을 잡자. 어떤 초기 상태에서 출발하든 $`|C|`는 $`x`를 $`0`으로 두고 곧바로 루프를 빠져나오므로 $`\models\{\top\}\,|C|\,\{x=0\}`이 성립한다. 그러나 $`\mathrm{vc}(C,Q)`의 루프 탈출 조건은 모든 상태에서 $`\top\land x\le0\Rightarrow x=0`을 요구하며, 이는 $`\sigma(x)=-1`에서 거짓이다. 주석 $`\top`을 $`0\le x`로 바꾸면 $`\mathrm{vc}`가 성립한다.

*더 읽을거리 · 누산기 등식과 오류 위치 특정.* 모든 자연수 $`j`에 대해 $`2S(j)=j(j+1)`을 증명하려면 $`2S(0)=0`이고 $`2S(j+1)=2S(j)+2(j+1)=(j+1)(j+2)`임을 쓰면 된다. $`J`의 범위 $`0\le i` 덕분에 나눗셈 없이 정수 산술 안에서 다룰 수 있다. 합 계산 본체의 두 대입 사이에서는 $`R\coloneqq\bigl(1\le i\le n\land 2a=(i-1)i\bigr)`가 성립하고 이는 $`J[(a+i)/a]`를 함의한다. 둘째 대입에 버그가 있어 $`a:=a+i+1`이라면, 도달 가능한 상태 $`n=1,i=1,a=0`에서 $`R`이 $`2(a+i+1)=i(i+1)`을 함의하지 못하므로 약한 불변식이 아니라 실제 프로그램 오류가 드러난다.

*더 읽을거리 · Concrete Semantics의 완전성과 VCG.* Nipkow와 Klein은 §12.3.1의 $`\mathrm{wlp}`(거기서는 `wp`로 표기)를 써서 의미론적 단언에 대한 부분 정확성 Hoare 논리의 완전성을 정리 12.5(206쪽)로 증명하고, §12.3.2에서 Cook의 상대적 완전성과 연결하며, §12.4에서 주석 달린 명령과 VCG(`pre`, `vc`, 건전성)를 형식화한다. [Concrete Semantics, §§12.3–12.4](https://concrete-semantics.org/concrete-semantics.pdf)

# 출처와 형식화
%%%
tag := "ch11-notes"
number := false
%%%

여섯 증명 규칙은 Nipkow와 Klein의 _Concrete Semantics_, 그림 12.3(단언을 상태에 대한 술어로 보는 방식)을 따르되 [A.4](imp-card/index.html#imp-a4)의 가드와 [A.5](imp-card/index.html#imp-a5)의 실행 관계에 맞추었다. 주석 달린 명령과 VCG는 _Concrete Semantics_, §12.4를 따른다. [Concrete Semantics, §§12.2–12.4, 192–212쪽](https://concrete-semantics.org/concrete-semantics.pdf)

* *정리 11.6.* CS 보조정리 12.2에 대응한다. Lean: [`hoareSound`](lean/Hoare.html#hoareSound) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 11.7.* 자체 진술. Lean: [`wlpWhile`](lean/Hoare.html#wlpWhile) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 11.8.* 자체 진술. Lean: [`invariantPostFixed`](lean/Hoare.html#invariantPostFixed) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *정리 11.11.* CS 정리 12.9(`vc_sound`)에 대응한다. Lean: [`vcSound`](lean/Hoare.html#vcSound), [`vcSoundValid`](lean/Hoare.html#vcSoundValid) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
