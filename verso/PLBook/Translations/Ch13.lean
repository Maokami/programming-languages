-- English SHA-256: 5eafa63f55ab92cf19d0685e3666eba6d46a9f1c50ab5bebca339c30475b2974
-- Terminology SHA-256: e106984622c85a2ef5a95a64fa544ba342f696af16cbf960361b774b38322dfa
import PLBook.Disclosure
import PLBook.IMP.Correspondence
import PLBook.IMP.Hoare
import PLBook.IMP.Fold

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "1부가 확립한 것, 그리고 컴파일러와 정적 분석의 자리" =>
%%%
tag := "ch13"
file := "chapter-13"
%%%

:::chapterGuide
*이 장에서.* 1부를 마무리하는 장이다. [2–12장](chapter-02/index.html)에서 얻은 운영적 의미론(큰걸음·작은걸음), 표시적 의미론, 공리적 의미론의 정리들을 한 지도 위에 모으고, 이어서 IMP 컴파일러와 정적 분석을 다루는 [부록 A](appendix-a1/index.html)를 요약한다.

*앞 장의 한계.* 앞 장들은 저마다 자기 정리를 증명했다. 그러나 그 정리들을 한자리에 놓고, 각 정리가 무엇을 비교하며 어떤 전제를 요구하는지 따져 본 장은 없었다.

*이어지는 내용.* [14장](chapter-14/index.html)에서는 IMP를 떠나 람다 계산법으로 넘어간다. 그곳에서는 함수가 값이며, 상태 갱신이 하던 역할을 치환이 맡는다.
:::

*Lean 4* · [Paths.lean](lean/Paths.html), [Correspondence.lean](lean/Correspondence.html), [Hoare.lean](lean/Hoare.html), [Fold.lean](lean/Fold.html) (6개 선언; 부록 A 결과는 Leroy 강좌에서 외부에서 검사됨)

$`x,y`를 서로 다른 이름이라 하고, $`c=(y:=x+1;\ x:=0)`, $`\sigma(x)=4`인 상태를 $`\sigma`라 하자. $`c`를 실행하면 $`\sigma'(y)=5`, $`\sigma'(x)=0`인 상태 $`\sigma'`에서 끝난다. 실행이 끝난 뒤에는 $`y`만 읽는다고 하자. 그러면 최적화기는 $`x:=0`을 $`\mathsf{skip}`으로 바꾸어도 된다. 바뀐 프로그램도 $`y=5`로 끝나지만, $`x`에는 값 $`4`가 그대로 남는다. 두 프로그램은 같은가? $`y`에서는 같고 $`x`에서는 다르다.

1부에는 “이 둘은 일치한다”는 꼴의 정리가 많다. 이런 정리를 한 줄로 인용하면 두 가지가 가려진다. 정리를 적용하기 전에 무엇을 확인해야 하는지, 그리고 결과의 어느 부분을 비교하는지다. 이 장에서는 1부의 주요 정리마다 이 두 가지를 되살린다. 그런 다음 위의 프로그램 $`c`를 그 정리들 모두에 통과시켜 본다.

# 1부의 지도
%%%
tag := "ch13-s1"
%%%

1부는 IMP 명령에 세 가지 방식으로 의미를 준다. 운영적 의미론은 실행을 기술하는데, 실행 전체를 한 번에 기술하거나(큰걸음 의미론) 한 걸음씩 기술한다(작은걸음 의미론). 표시적 의미론은 각 명령에 수학적 함수 하나, 곧 상태 변환기를 대응시킨다. 공리적 의미론은 실행을 언급하지 않고 프로그램에 관한 단언을 유도한다. 네 가지 제시 방식을 표 13.A에 나란히 놓았다.

*표 13.A (명령의 의미를 제시하는 네 방식).*

:::table +header
*
  * 관점
  * 큰걸음 ([2–3장](chapter-02/index.html))
  * 작은걸음 ([4장](chapter-04/index.html))
  * 표시적 ([7–8장](chapter-07/index.html))
  * 공리적 ([10–12장](chapter-10/index.html))
*
  * 기본 판단
  * $`\sigma\vdash c\Downarrow\sigma'`
  * $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`
  * $`f_c:\Sigma\to\Sigma_\bot`
  * $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`
*
  * 실행의 근거
  * 유한한 유도 트리
  * 전이로 이루어진 유한 경로
  * 값 $`f_c(\sigma)`
  * 없음. 유도 하나가 모든 실행을 다룬다
*
  * 비종료
  * 유도가 존재하지 않는다
  * 무한 경로
  * $`f_c(\sigma)=\bot`
  * 부분 정확성은 무시하고, 전체 정확성은 배제한다
*
  * 반복문
  * 두 개의 while 규칙
  * 가드 검사로 $`\mathsf{skip}` 또는 $`c;W`로 직접 전이
  * 펼침 연산자의 최소 고정점 ([8장](chapter-08/index.html))
  * 불변식 ([11장](chapter-11/index.html)), 변량 ([12장](chapter-12/index.html))
*
  * 전형적인 증명
  * 유도에 대한 귀납법
  * 경로 길이에 대한 귀납법
  * 구조적 귀납법과 고정점 추론
  * Hoare 유도에 대한 귀납법
:::

1부의 정리들은 이 열들 사이를 잇는 화살표다. 큰걸음 실행은 결정적이고([3장 정리 3.7](chapter-03/index.html#ch03-s2)), 종료하는 실행에서 큰걸음 실행과 작은걸음 경로는 일치하며(정리 13.2, [5장](chapter-05/index.html)), 큰걸음 실행과 표시적 상태 변환기는 양방향으로 대응하고(정리 13.3과 따름정리 13.4, [9장](chapter-09/index.html)), Hoare 논리는 큰걸음 실행에 대해 건전하다(정리 13.5, [11장](chapter-11/index.html)).

중심에는 큰걸음 실행이 있다. [3장](chapter-03/index.html)은 큰걸음 실행이 결정적임을, 곧 종료하는 실행의 최종 상태가 정확히 하나임을 보인다. [5장](chapter-05/index.html)은 큰걸음 실행을 작은걸음 경로와, [9장](chapter-09/index.html)은 상태 변환기와, [11장](chapter-11/index.html)은 Hoare 유도와 잇는다. [6장](chapter-06/index.html)은 명령을 큰걸음 동작으로 비교하며, [부록 A](appendix-a1/index.html)의 컴파일러와 정적 분석 정리들도 큰걸음 실행에서 출발한다.

# 정확성 정리를 읽는 법
%%%
tag := "ch13-s2"
%%%

*정의 13.1 (전제, 관찰, 생략).* 프로그램 실행에 관한 정리로서 “모든 $`\vec v`에 대해 $`H(\vec v)`이면 $`R(\vec v)`”꼴인 것을 생각하자.

1. 정리의 *전제*는 $`H`를 이루는 연언 성분들이다. 정리를 적용하기 전에 이것들을 확인해야 한다.
2. 정리의 *관찰*은 $`R`이 제약하는 실행의 부분이다. 최종 상태 전체일 수도, 일부 이름의 최종 값일 수도, 기계의 최종 구성일 수도 있다. 이는 [6장 §6.1](chapter-06/index.html#ch06-s1)의 뜻을 넓힌 것이다. 6장의 프로그램 동치는 최종 상태 전체를 관찰한다.
3. 정리의 *생략*은 실행에 관한 것 가운데 $`R`이 제약하지 않는 모든 것이다.

쌍조건문에서는 양쪽이 서로의 전제가 된다.

1부의 의미론 정리들을 이 꼴로 다시 진술한다. 증명은 각 정리가 속한 장에 그대로 있다.

*정리 13.2 (종료하는 실행의 동치; [5장 정리 5.8](chapter-05/index.html#ch05-s3)).* 모든 명령 $`c`와 상태 $`\sigma,\sigma'`에 대해,

$$`\sigma\vdash c\Downarrow\sigma'\iff\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

:::disclosure
Lean 4 형식화 · terminatingEquivalence

```signature
theorem PLBook.IMP.terminatingEquivalence
    {s : PLBook.IMP.store} {c : PLBook.IMP.com} {t : PLBook.IMP.store} :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t)
```

`cexec` 유도에 대한 귀납법(`pathFromExecution`)과 길이를 센 경로에 대한 귀납법(`finiteIffLength`와 `executionBeforePath`)을 짝짓는다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#terminatingEquivalence)
:::

*정리 13.3 (대응; [9장 정리 9.6](chapter-09/index.html#ch09-s3)).* 모든 명령 $`c`와 상태 $`\sigma,\sigma'\in\Sigma`에 대해,

$$`\sigma\vdash c\Downarrow\sigma'\iff f_c(\sigma)=\sigma'.`

*따름정리 13.4 (바닥은 종료하는 실행이 없음을 뜻한다; [9장 따름정리 9.7](chapter-09/index.html#ch09-s6)).* $`f_c(\sigma)=\bot`일 필요충분조건은 $`\sigma\vdash c\Downarrow\sigma'`를 만족하는 상태 $`\sigma'`가 없는 것이다.

:::disclosure
Lean 4 형식화 · executionIffDenotation, graphAndDivergence, threeSemanticsAgreement

```signature
theorem PLBook.IMP.executionIffDenotation
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.denote c s = some t
```

```signature
theorem PLBook.IMP.graphAndDivergence (c : PLBook.IMP.com) :
    (fun p : PLBook.IMP.store × PLBook.IMP.store ↦ PLBook.IMP.denote c p.1 = some p.2) =
        (fun p ↦ PLBook.IMP.cexec p.1 c p.2) ∧
    ∀ s, PLBook.IMP.denote c s = none ↔ ¬ ∃ t, PLBook.IMP.cexec s c t
```

```signature
theorem PLBook.IMP.threeSemanticsAgreement
    (c : PLBook.IMP.com) (s t : PLBook.IMP.store) :
    (PLBook.IMP.denote c s = some t ↔ PLBook.IMP.cexec s c t) ∧
    (PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t))
```

`executionIffDenotation`은 큰걸음 유도와 표시적 의미를 잇고, `graphAndDivergence`는 바닥의 특징짓기를 기록하며, `threeSemanticsAgreement`는 표시적·큰걸음·작은걸음 의미론을 한 진술에 모은다. [Correspondence.lean에서 전체 증명 보기](lean/Correspondence.html#threeSemanticsAgreement)
:::

*정리 13.5 (Hoare 논리의 건전성; [11장 정리 11.6](chapter-11/index.html#ch11-s4)).* 모든 단언 $`P,Q`와 모든 명령 $`c`에 대해, $`\vdash_{\mathrm H}\{P\}\,c\,\{Q\}`이면 $`\models\{P\}\,c\,\{Q\}`이다. 곧 모든 상태 $`\sigma,\sigma'`에 대해 $`\sigma`가 $`P`를 만족하고 $`\sigma\vdash c\Downarrow\sigma'`이면 $`\sigma'`은 $`Q`를 만족한다.

:::disclosure
Lean 4 형식화 · hoareSound

```signature
theorem PLBook.IMP.hoareSound
    {P : PLBook.IMP.Assertion} {c : PLBook.IMP.com} {Q : PLBook.IMP.Assertion}
    (derivation : PLBook.IMP.Hoare P c Q) :
    PLBook.IMP.Valid P c Q
```

`Hoare` 유도에 대해 귀납하며, 반복문 경우에는 `cexec` 유도에 대한 안쪽 귀납법(`loopValid`)을 쓴다. [Hoare.lean에서 전체 증명 보기](lean/Hoare.html#hoareSound)
:::

*전제를 자세히.* 정리 13.3에서 최종 $`\sigma'`은 상태를 범위로 하며 결코 $`\bot`이 아니다. 반복문의 의미 $`f_W`는 펼침 연산자의 *최소 고정점*이다([8장](chapter-08/index.html#ch08-s5)). 아무 고정점이나 허용한다면 의미에서 유도로 가는 방향은 일반적으로 성립하지 않는다. $`W=\mathsf{while\ true\ do\ skip}`의 펼침 연산자는 각 상태 변환기 $`g`를 $`g` 자신으로 보내므로 모든 상태 변환기가 고정점이다. 항등 함수를 고르면 $`W`가 모든 상태에서 “종료”하게 된다. $`\mathsf{while\ false\ do\ skip}`처럼 고정점이 하나뿐인 반복문도 있으므로, 이 문제는 일부 반복문에서만 생긴다. 최소 고정점을 택하면 모든 반복문에서 한꺼번에 이 문제가 사라진다([9장 §9.6](chapter-09/index.html#ch09-s6)).

정리 13.5는 종류가 다른 근거에서 출발한다. 실행이 아니라 Hoare 증명 체계의 유도다. 실행 하나가 사후 조건을 어기면 삼중항을 반박할 수 있다. 그러나 성공한 실행이 아무리 있어도, 모든 초기 상태에 관한 삼중항의 유도가 생기지는 않는다.

*표 13.B (1부의 의미론 정리).*

:::table +header
*
  * 정리
  * 전제
  * 관찰
  * 생략
*
  * 정리 13.2
  * 어느 쪽 형태든 종료하는 실행
  * 최종 상태. 유도에서는 뿌리에, 경로에서는 끝의 $`\mathsf{skip}` 옆에 있다
  * 경로 길이, 유도의 높이, 중간 구성. 유도가 없을 때의 무한 경로
*
  * 정리 13.3
  * 유도, 또는 $`\sigma'`이 상태인 $`f_c(\sigma)=\sigma'`. 반복문은 최소 고정점을 쓴다
  * 결과 $`f_c(\sigma)`가 상태일 때의 그 값
  * 중간 상태, 걸음 수. 따름정리 13.4에 의해 $`f_c(\sigma)=\bot`은 종료하는 실행이 없다는 사실만 말한다
*
  * 정리 13.5
  * $`\{P\}\,c\,\{Q\}`의 Hoare 유도
  * $`P`-상태에서 출발해 종료하는 모든 실행은 $`Q`-상태에서 끝난다
  * 종료. 타당성에서 유도 가능성으로 가는 방향
:::

# 의미론 정리들에 프로그램 하나를 통과시키기
%%%
tag := "ch13-s3"
%%%

*예 13.6 (계속 쓰는 프로그램).* 동기에서처럼 $`c=(y:=x+1;\ x:=0)`, $`\sigma(x)=4`라 하자. $`\sigma_1=\sigma[y\mapsto5]`, $`\sigma'=\sigma_1[x\mapsto0]`으로 둔다.

*증명 전략.* 귀납법은 필요 없다. 각 정리를 세 단계로 쓴다. 양화사를 구체화하고, 전제를 확인하고, 결론을 읽어 낸다. 실행은 IMP 카드 [A.5](imp-card/index.html#imp-a5)–[A.6](imp-card/index.html#imp-a6)의 규칙으로 계산한다.

1. *큰걸음.* 대입 규칙으로 $`\sigma\vdash y:=x+1\Downarrow\sigma_1`과 $`\sigma_1\vdash x:=0\Downarrow\sigma'`을 얻는다. 순차 합성 규칙으로 이 둘을 이어 높이 1인 유도 $`D:\sigma\vdash c\Downarrow\sigma'`을 만든다.
2. *정리 13.2.* $`D`가 왼쪽을 준다. 작은걸음 규칙으로 다음 경로를 얻는다.

$$`\langle c,\sigma\rangle\to\langle\mathsf{skip};x:=0,\ \sigma_1\rangle\to\langle x:=0,\ \sigma_1\rangle\to\langle\mathsf{skip},\sigma'\rangle.`

경로의 간선은 세 개이고 $`D`의 높이는 1이다. 정리가 비교하는 것은 최종 상태 $`\sigma'`뿐이다.
3. *정리 13.3.* 순차 합성의 의미 정의([7장 정의 7.5–7.6](chapter-07/index.html#ch07-s2))에 따라 $`f_c(\sigma)=f_{x:=0}^\dagger(f_{y:=x+1}(\sigma))=f_{x:=0}^\dagger(\sigma_1)=f_{x:=0}(\sigma_1)=\sigma'`이다. 함수는 $`\sigma`에서 실행이 도달하는 바로 그 상태를 돌려준다.
4. *정리 13.5.* $`\{x=4\}\ c\ \{y=5\}`를 유도한다. 중간 단언으로 $`y=5`를 쓴다. $`x:=0`에 대입 규칙을 쓰려면 사전 조건 $`(y=5)[0/x]`가 필요한데, 이는 $`y=5`이므로 $`\vdash_{\mathrm H}\{y=5\}\ x:=0\ \{y=5\}`이다. $`y:=x+1`에는 대입 규칙으로 $`\{x+1=5\}\ y:=x+1\ \{y=5\}`를 얻는다. $`x=4`이면 $`x+1=5`이므로 귀결 규칙으로 사전 조건을 $`x=4`로 강화한다. 순차 합성 규칙으로 두 삼중항을 잇는다. 정리 13.5에 의해 이 삼중항은 $`y`의 초기 값이 무엇이든 $`x=4`인 상태에서 출발해 종료하는 모든 실행을 다룬다. 그러나 $`x`의 최종 값에 대해서는 아무것도 말하지 않는다.

이처럼 실행 하나에 결과 네 개가 적용된다. 정리 13.2와 13.3은 같은 대상, 곧 최종 상태 $`\sigma'`을 관찰하지만, 이를 서로 다른 표현과 비교한다. 하나는 경로의 끝이고 다른 하나는 함수의 값이다. 정리 13.5는 최종 상태의 성질을 관찰하며, $`x=4`를 만족하는 모든 초기 상태에 대해 양화한다.

# 의미론 정리들이 말하지 않는 것
%%%
tag := "ch13-s4"
%%%

*예 13.7 (종료하지 않는 반복문).* $`W=\mathsf{while\ true\ do\ skip}`이라 하자. 이 반복문에는 종료하는 실행이 없다([2장 §2.4](chapter-02/index.html#ch02-s4)). 정리 13.2와 13.3은 쌍조건문이므로 $`W`에 대해서도 무언가를 말한다. $`\langle W,\sigma\rangle`에서 출발하는 어떤 경로도 $`\mathsf{skip}`에 닿지 않으며, 따름정리 13.4에 의해 $`f_W(\sigma)=\bot`이다. 그러나 두 정리 모두 그것만으로는 [4장 예 4.16](chapter-04/index.html#ch04-s3)의 무한 경로를 만들어 내지 않는다. 심화 문제에서 정리 13.2와 진행 보조정리로 이 경로를 만든다. Hoare 논리는 $`\{\mathsf{true}\}\ W\ \{\mathsf{false}\}`를 유도한다. 불변식 $`\mathsf{true}`로 while 규칙을 쓰면 $`\{\mathsf{true}\}\ W\ \{\mathsf{true}\wedge F_{\mathsf{true}}\}`를 얻고, 이 사후 조건은 $`\mathsf{false}`와 동치이다. 이 삼중항이 타당한 것은 오로지 종료하는 실행이 없기 때문이다. 부분 정확성은 종료에 대해 침묵한다.

*표 13.C (공리적 부분의 대비 쌍).*

:::table +header
*
  * 관점
  * 부분 정확성 $`\models\{P\}c\{Q\}`
  * 전체 정확성 $`\models_{\mathrm{tot}}\{P\}c\{Q\}`
*
  * 약속
  * $`P`에서 출발해 종료하는 모든 실행은 $`Q`에서 끝난다
  * 모든 $`P`-상태에서 어떤 실행이 $`Q`에서 종료한다
*
  * $`\{\mathsf{true}\}\ W\ \{\mathsf{false}\}`
  * 타당하다
  * 타당하지 않다
*
  * 반복문 규칙
  * 불변식 ([11장](chapter-11/index.html#ch11-s3))
  * 불변식과 변량 ([12장](chapter-12/index.html#ch12-s3))
:::

:::table +header
*
  * 관점
  * 건전성
  * (상대적) 완전성
*
  * 방향
  * 유도 가능 $`\Rightarrow` 타당
  * 타당 $`\Rightarrow` 유도 가능
*
  * 이 책에서
  * 증명함 (정리 13.5; [정리 12.7](chapter-12/index.html#ch12-s5))
  * [12장 §12.7](chapter-12/index.html#ch12-s7)에서 논의. 표현력 있는 단언과 타당한 함의에 대한 오라클이 필요하다
*
  * 실패한다면
  * 논리가 거짓 삼중항을 증명한다
  * 증명이 없는 참 삼중항이 있다
:::

# 한 절로 보는 부록 A: 컴파일러와 분석
%%%
tag := "ch13-s5"
%%%

[부록 A](appendix-a1/index.html)의 일곱 장(A.1–A.7)은 IMP를 스택 기계로 컴파일하는 방법과 정적 분석을 다룬다. 각 정리의 증명은 부록에 있다. 여기서는 각 장마다 한 문단과 핵심 정리 하나만 둔다. 더 깊은 기계 검증 컴파일러 패스와 최적화는 연계 교재 `lean4-compiler-verification`으로 이어진다. 부록의 장 A.1–A.7과 구별하기 위해, 이 절에서는 언어 카드를 _카드 A.n_(IMP)과 _카드 B.n_(기계)으로 적는다.

`y := x + 1; x := 0`으로 돌아가자. 마지막에 $`y`만 관찰한다면 어떤 입력에서든 지워도 되는 대입은 어느 쪽일까? $`x`도 관찰하면 답이 달라질까? 먼저 예측해 보자. 표 13.D에서 관찰 대상을 비교하고 예 13.17에서 답을 확인하자.

*접기 (A.1의 선수 정리; [32장](chapter-32/index.html)).* 생성자마다 연산 하나를 정하면 식 트리 위의 함수를 명세할 수 있다. 고정된 상태에서의 평가, 노드 세기, 식 컴파일러가 모두 이런 꼴이다. [32장](chapter-32/index.html#ch32-s2)은 3부에서 함수 영역을 다루기 전에 이 연산들이 함수를 정확히 하나 결정한다는 사실을 증명한다. 부록 A.1에서는 이 유일성을 직접 쓴다.

*정리 13.8 (접기의 존재와 유일성; [32장 정리 32.4](chapter-32/index.html#ch32-s2)).* 모든 집합 $`A`와 연산 $`L:\mathbb Z\to A`, $`V_A:V\to A`, $`P,M:A\times A\to A`에 대해, $`h(n)=L(n)`, $`h(x)=V_A(x)`, $`h(e_1+e_2)=P(h(e_1),h(e_2))`, $`h(e_1-e_2)=M(h(e_1),h(e_2))`를 만족하는 $`h:E\to A`가 정확히 하나 존재한다.

:::disclosure
Lean 4 형식화 · uniqueFold

```signature
theorem PLBook.IMP.uniqueFold
    {A : Type u} (ops : PLBook.IMP.Operations A) :
    ∃ h, PLBook.IMP.constructorEquations ops h ∧
      ∀ g, PLBook.IMP.constructorEquations ops g → g = h
```

구조적 재귀로 `fold ops`를 구성하고, `aexp`에 대한 구조적 귀납법과 `funext`로 유일성을 증명한다. [Fold.lean에서 전체 증명 보기](lean/Fold.html#uniqueFold)
:::

*[부록 A.1](appendix-a1/index.html) · 식 컴파일.* $`\mathrm{cexp}`는 $`\mathsf{push}`, $`\mathsf{load}`, $`\mathsf{plus}`, $`\mathsf{opp}`를 내놓는다. 정확성 진술은 모든 초기 스택에 대해 성립해야 한다. $`e_1+e_2`에서 $`e_2`의 코드는 이미 $`e_1`의 값이 올라가 있는 스택 위에서 실행되기 때문이다.

*정리 13.9 (식 컴파일러; [부록 A.1 따름정리 A.1.4](appendix-a1/index.html#app-a1-s3)).* $`\mathrm{at}(C,\mathit{pc},\mathrm{cexp}(e))`이면, 모든 스택 $`S`에 대해 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{cexp}(e)|,\ \mathrm{eval}(e,\sigma)::S,\ \sigma\rangle`이다.

*[부록 A.2](appendix-a2/index.html) · 가드 컴파일.* 가드는 값이 아니라 점프로 컴파일된다. $`\mathrm{cbexp}(b,d_1,d_0)`은 $`b`의 값에 따라 자신의 끝에서 $`d_1` 또는 $`d_0`개 명령어만큼 지난 곳에서 끝난다.

*정리 13.10 (컴파일된 가드의 계약; [부록 A.2 정리 A.2.2](appendix-a2/index.html#app-a2-s2)).* $`K=\mathrm{cbexp}(b,d_1,d_0)`이고 $`\mathrm{at}(C,\mathit{pc},K)`이면 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0),\ S,\ \sigma\rangle`이다.

*[부록 A.3](appendix-a3/index.html) · 명령 컴파일.* 반복문의 코드는 뒤로 가는 분기로 끝난다. 계약은 큰걸음 유도를 따라가며, 유도에 대한 귀납법으로 증명한다.

*정리 13.11 (컴파일된 명령은 계약을 지킨다; [부록 A.3 정리 A.3.2](appendix-a3/index.html#app-a3-s2)).* $`\sigma\vdash c\Downarrow\sigma'`이면, $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))`인 모든 $`C,\mathit{pc},S`에 대해 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|\mathrm{ccom}(c)|,S,\sigma'\rangle`이다.

*따름정리 13.12 (프로그램 전체; [부록 A.3 따름정리 A.3.3](appendix-a3/index.html#app-a3-s4)).* $`\sigma\vdash c\Downarrow\sigma'`라고 가정하자. $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`, $`\mathit{pc}=0`, $`S=[\,]`이면, 컴파일된 프로그램은 최종 상태 $`\sigma'`으로 정상 종료한다([카드 B.9](machine-card/index.html#machine-b9)).

*[부록 A.4](appendix-a4/index.html) · 추상 해석.* 추상 상태는 유한 개 이름에 대해 알려진 정수 값을 기록한다. 그 구체화 $`\gamma(A)`는 추상 상태가 기술하는 상태들의 집합이다. 추상 전이 $`f^\sharp_c`는 분기의 결과를 이름별로 이음한다.

*정리 13.13 (분석 건전성; [부록 A.4 정리 A.4.8](appendix-a4/index.html#app-a4-s3)).* $`\sigma\in\gamma(A)`이고 $`\sigma\vdash c\Downarrow\sigma'`이면 $`\sigma'\in\gamma(f^\sharp_c(A))`이다.

*[부록 A.5](appendix-a5/index.html) · 상수 전파.* A.4에서 얻은 사실을 이용해 $`\mathrm{cp}(A,c)`는 값이 알려진 이름을 읽는 곳을 리터럴로 바꾸고 상수 부분을 단순화한다.

*정리 13.14 (상수 전파; [부록 A.5 정리 A.5.4](appendix-a5/index.html#app-a5-s3)).* $`\sigma\in\gamma(A)`이고 $`\sigma\vdash c\Downarrow\sigma'`이면 $`\sigma\vdash\mathrm{cp}(A,c)\Downarrow\sigma'`이다.

*[부록 A.6](appendix-a6/index.html) · 생존 분석.* $`\mathrm{live}(c,L)`은 $`c` 다음에 $`L`의 이름들을 읽을 때 $`c` 앞에서 필요한 이름들의 집합이다. 뒤에서부터 계산하며, 반복문에서는 제한 반복으로 계산한다.

*정리 13.15 (루프 머리의 포함 관계; [부록 A.6 정리 A.6.6](appendix-a6/index.html#app-a6-s3)).* $`W=\mathsf{while}\ b\ \mathsf{do}\ c`이고 $`H=\mathrm{live}(W,L)`이면 $`\mathrm{FV}(b)\subseteq H`, $`L\subseteq H`, $`\mathrm{live}(c,H)\subseteq H`이다.

*[부록 A.7](appendix-a7/index.html) · 죽은 대입 제거.* $`\mathrm{elim}(c,L)`은 그 시점의 생존 집합 밖에 있는 이름에 대한 대입을 모두 $`\mathsf{skip}`으로 바꾼다. 증명에는 정리 13.15의 포함 관계만 쓰인다.

*정리 13.16 (죽은 대입 제거; [부록 A.7 정리 A.7.2](appendix-a7/index.html#app-a7-s2)).* $`\sigma\vdash c\Downarrow\sigma'`이고 $`\sigma|_{\mathrm{live}(c,L)}=\sigma''|_{\mathrm{live}(c,L)}`이면, $`\sigma''\vdash\mathrm{elim}(c,L)\Downarrow\sigma'''`이고 $`\sigma'|_L=\sigma'''|_L`인 $`\sigma'''`이 존재한다.

*표 13.D (정의 13.1의 관점에서 읽은 부록 정리).*

:::table +header
*
  * 정리
  * 전제
  * 관찰
  * 생략
*
  * 정리 13.11
  * $`\sigma\vdash c\Downarrow\sigma'`; $`\mathrm{at}(C,\mathit{pc},\mathrm{ccom}(c))`
  * 끝 위치, 같은 스택, 최종 상태
  * 블록 안의 구성들; 종료하지 않거나 실패하는 원시 프로그램; 기계 실행에서 원시 실행을 얻는 방향
*
  * 정리 13.14
  * $`\sigma\in\gamma(A)`; $`\sigma\vdash c\Downarrow\sigma'`
  * 최종 상태 전체
  * $`\gamma(A)` 밖의 상태; 종료하지 않거나 실패하는 원시 프로그램; 역방향
*
  * 정리 13.16
  * $`\sigma\vdash c\Downarrow\sigma'`; $`\mathrm{live}(c,L)` 위에서의 일치
  * $`L`에 속한 이름들의 최종 값
  * $`L` 밖의 이름; 종료하지 않거나 실패하는 원시 프로그램; 역방향
:::

*예 13.17 (계속 쓰는 프로그램을 부록에 통과시키기).* 예 13.6의 $`c`, $`\sigma`, $`\sigma_1`, $`\sigma'`을 그대로 쓴다.

*정리 13.11.* [카드 B.6](machine-card/index.html#machine-b6)과 [카드 B.8](machine-card/index.html#machine-b8)에 의해 $`\mathrm{ccom}(c)=[\mathsf{load}(x),\mathsf{push}(1),\mathsf{plus},\mathsf{setvar}(y),\mathsf{push}(0),\mathsf{setvar}(x)]`이다. $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`로 두면 [카드 B.4](machine-card/index.html#machine-b4)의 규칙에 의해 다음 경로를 얻는다.

$$`\langle0,[\,],\sigma\rangle\to\langle1,[4],\sigma\rangle\to\langle2,[1,4],\sigma\rangle\to\langle3,[5],\sigma\rangle\to\langle4,[\,],\sigma_1\rangle\to\langle5,[0],\sigma_1\rangle\to\langle6,[\,],\sigma'\rangle,`

그리고 $`C(6)=\mathsf{halt}`이다. 정리가 예측하는 것은 마지막 구성뿐이다. 중간의 스택들은 관찰하지 않는다.

*정리 13.14.* $`A=\{x\mapsto4\}`로 두면 $`\sigma\in\gamma(A)`이고 $`\mathrm{cp}(A,c)=(y:=5;\ x:=0)`이다. 정리에 의해 $`\sigma\vdash(y:=5;\ x:=0)\Downarrow\sigma'`이다. [6장](chapter-06/index.html)에서처럼 관찰 대상은 최종 상태 전체이다.

$`L=\{y\}`이면 `x := 0`을 지워도 된다. 첫 대입이 이미 $`x`의 이전 값을 읽어 $`y`에 $`5`를 저장했다. $`x`까지 관찰하면 $`4`와 $`0`의 차이가 드러난다.

:::disclosure
심화 읽기 · 생존 집합과 두 실행 확인하기

*정리 13.16 ($`L=\{y\}`, 일곱 단계로).*

1. 끝에서부터 생존 집합을 구한다. $`x\notin\{y\}`이므로 $`\mathrm{live}(x:=0,\{y\})=\{y\}`이다. $`y\in\{y\}`이므로 $`\mathrm{live}(y:=x+1,\{y\})=(\{y\}\smallsetminus\{y\})\cup\mathrm{FV}(x+1)=\{x\}`이다. 따라서 $`\mathrm{live}(c,\{y\})=\{x\}`이다.
2. $`\mathrm{elim}(c,\{y\})=\mathrm{elim}(y:=x+1,\{y\});\ \mathrm{elim}(x:=0,\{y\})=(y:=x+1;\ \mathsf{skip})`이다. 대입 $`x:=0`은 죽은 대입이다.
3. 첫째 전제: $`D`가 $`\sigma\vdash c\Downarrow\sigma'`을 유도한다.
4. 둘째 전제: $`\sigma''(x)=4`, $`\sigma''(y)=100`으로 잡는다. 그러면 $`\sigma|_{\{x\}}=\sigma''|_{\{x\}}`이다. $`y`에서는 아무것도 요구되지 않는다.
5. 결론: 규칙에 의해 $`\sigma'''=\sigma''[y\mapsto5]`이고 $`\sigma'(y)=5=\sigma'''(y)`이다.
6. 생략: $`\sigma'(x)=0`이지만 $`\sigma'''(x)=4`이다. $`\sigma''=\sigma`로 잡아도 $`\sigma'''=\sigma_1\neq\sigma'`이다. 정리로부터 $`\sigma'''=\sigma'`을 결론지을 수는 없다.
7. 표의 행: 전제는 실행과 $`\sigma(x)=\sigma''(x)`이다. 관찰은 $`y`의 최종 값이다. 생략은 $`x`의 최종 값이다.
:::

이것이 동기에서 던진 질문의 답이다. 두 프로그램은 정확히 정리 13.16의 관찰이라는 뜻에서 “일치”한다.

*공통의 한계.* 부록의 세 정리는 모두 $`\sigma\vdash c\Downarrow\sigma'`에서 출발한다. 예 13.7의 $`W`에 대해서는 아무것도 말하지 않는다. 코드 $`\mathrm{ccom}(W)=[\mathsf{branch}(-1)]`이 실제로 영원히 실행되기는 하지만([부록 A.3 §A.3.4](appendix-a3/index.html#app-a3-s4)), 이는 한 프로그램에 대한 계산일 뿐 정리 13.11의 귀결이 아니다. 어느 정리도 목표 실행을 원시 실행으로 바꾸어 주지 않는다. 역방향 결과는 더 읽을거리에 정리해 두었다.

*예 13.18 (실패하는 연산의 추가).* IMP에는 실패하는 실행이 없다([4장 보조정리 4.12](chapter-04/index.html#ch04-progress)). 위의 정리들은 IMP에 대해서만 진술되고 증명되었다. 0으로 나누기처럼 실패할 수 있는 연산을 언어에 추가한다고 하자. 그러면 모든 정리를 확장된 언어에 대해 다시 증명해야 한다. 같은 꼴로 정리를 다시 증명해도 원시 프로그램이 종료한다는 전제는 남는다. 따라서 실패하는 실행에 대해서는 아무것도 보장하지 않는다. 실제로 죽은 대입 $`z:=x/0`을 지우면 실패하는 실행이 종료하는 실행으로 바뀐다([부록 A.7 해답 A.7.4](appendix-a7/index.html#app-a7-s6)). 실패하는 프로그램을 컴파일한 코드는 오류로 멈출 수도 있고 아무 상태에서나 끝날 수도 있다([부록 A.3 §A.3.4](appendix-a3/index.html#app-a3-s4)).

*부록 A를 읽는 법.* 세 갈래의 경로가 있다. 모두 [2–5장](chapter-02/index.html)을 전제로 한다.

:::table +header
*
  * 경로
  * 부록 장
  * 추가 선수 지식
*
  * 컴파일러
  * [A.1](appendix-a1/index.html) → [A.2](appendix-a2/index.html) → [A.3](appendix-a3/index.html)
  * 접기 ([32장](chapter-32/index.html), 정리 13.8); [4장](chapter-04/index.html)의 경로
*
  * 상수
  * [A.4](appendix-a4/index.html) → [A.5](appendix-a5/index.html)
  * [6장](chapter-06/index.html) (관찰); 대비를 위한 [7장](chapter-07/index.html)의 순서
*
  * 생존
  * [A.6](appendix-a6/index.html) → [A.7](appendix-a7/index.html)
  * [6장](chapter-06/index.html) (관찰)
:::

[부록 A.1](appendix-a1/index.html)을 시작할 때는 정리 13.8의 접기 등식과 유일성을 쓰면 된다. 증명까지 읽으려면 네 생성자에 대응하는 연산을 따라 [32장 §32.3](chapter-32/index.html#ch32-s2)의 정리 32.4를 확인하자. 그런 다음 식 컴파일러로 돌아오자.

# 2부로 가는 다리: 명령에서 함수로
%%%
tag := "ch13-s6"
%%%

IMP에는 전역 상태가 하나뿐이고, 계산에 이름을 붙여 다시 쓰는 수단이 없다. 2부는 람다 계산법에서 시작한다. 그곳에서는 함수가 값이며, 호출은 매개변수를 인자로 치환한다([14장](chapter-14/index.html)). 현재의 2부와 3부로 어떤 생각들이 이어지는지를 표 13.E에 정리했다.

*표 13.E (2–3부에서 이어지는 1부의 생각).*

:::table +header
*
  * 1부
  * 2–3부
*
  * 상태 갱신 $`\sigma[x\mapsto n]`
  * 포획 회피 치환 ([14장](chapter-14/index.html))
*
  * 작은걸음 규칙, 순차 합성 문맥 $`\square;c_2`
  * 평가 전략 ([15장](chapter-15/index.html))과 CEK 기계 ([16장](chapter-16/index.html))
*
  * 진행: IMP는 결코 막히지 않는다
  * 막힌 항이 존재한다. 타입 안전성 = 진행 + 보존 ([17–19장](chapter-17/index.html))
*
  * 반복문의 최소 고정점
  * 함수 영역, Scott 귀납과 PCF ([33–34장](chapter-33/index.html))
*
  * 관찰, 프로그램 동치
  * 표현 독립성 ([31장](chapter-31/index.html)), 적절성을 통한 문맥 동치 ([37장](chapter-37/index.html))
*
  * 정리 13.3: 표시와 실행의 일치
  * PCF의 계산적 적절성 ([35–36장](chapter-35/index.html))
:::

이 장의 두 질문, 곧 무엇을 확인해야 하고 무엇을 비교하는가는 [29장](chapter-29/index.html)에서 다시 등장한다. 그곳에서는 타입 안전성이 무엇을 말하고 무엇을 말하지 않는지 묻는다.

# 연습문제
%%%
tag := "ch13-s7"
number := false
%%%

*13.1.* $`d=(z:=x;\ \mathsf{if}\ x\le0\ \mathsf{then}\ y:=1\ \mathsf{else}\ y:=2)`이고, $`\sigma(x)=3`이며 다른 모든 이름의 값은 $`0`이라 하자. 다음을 구하라. (a) 정리 13.2의 경로와 그 길이. (b) $`f_d(\sigma)`. (c) $`\mathrm{ccom}(d)`. 또한 $`C=\mathrm{ccom}(d)\mathbin{+\!\!+}[\mathsf{halt}]`, $`\mathit{pc}=0`, $`S=[\,]`에 대해 $`\mathrm{at}(C,0,\mathrm{ccom}(d))`를 확인한 뒤 정리 13.11이 주는 최종 구성. (d) $`L=\{y\}`일 때 $`\mathrm{live}(d,L)`, $`\mathrm{elim}(d,L)`, 그리고 $`\sigma`에서 출발한 $`d`와 $`\mathrm{elim}(d,L)`의 최종 상태가 서로 다른 이름.

*13.2.* 예 13.6의 $`c,\sigma`로, 전제 하나를 빼면 결론이 성립하지 않음을 보여라. (a) $`L=\{y\}`, $`\sigma''(x)=0`에서의 정리 13.16. (b) $`C=\mathrm{ccom}(c)\mathbin{+\!\!+}[\mathsf{halt}]`를 $`\langle1,[\,],\sigma\rangle`에서 시작할 때의 정리 13.11. (c) 실행이 없는 $`W`에 대한 정리 13.11 (임의의 $`\sigma'`에 대해).

*13.3.* $`L=\{x\}`로 예 13.17을 다시 풀어라. 어느 대입이 남고, 초기 상태에는 어떤 일치가 요구되는가?

*13.4.* $`W=\mathsf{while\ true\ do\ skip}`에 대해 표 13.B와 13.D를 한 행씩 따라가며 각 정리가 무엇을 주는지 말하라.

*13.5.* 예 13.6의 $`c`에 대해, 끝에서부터 치환한 단언을 계산하여 $`\{x=4\}\ c\ \{y=5\wedge x=0\}`을 유도하라.

*심화 문제.* $`\sigma\vdash c\Downarrow\sigma'`을 만족하는 $`\sigma'`이 없다고 하자. 정리 13.2와 진행 보조정리([4장 보조정리 4.12](chapter-04/index.html#ch04-progress))를 써서 $`\langle c,\sigma\rangle`에서 출발하는 무한 경로를 만들어라. 정리 13.2의 어느 방향을 쓰는가?

::::proofExercise
$`c=(y:=x+1;\ x:=0)`과 관찰 집합 $`\{y\}`에 대해 정리 13.16의 행을 채워라. 생존 집합과 $`\mathrm{elim}(c,\{y\})`를 계산하고, 두 전제를 확인하고, 변환된 명령을 실행한 뒤, 결론이 비교하는 것과 생략하는 것을 밝혀라. 일곱 단계로 전개한다(§13.5, 예 13.17).

:::disclosure
증명 개요

귀납법은 쓰지 않는다. 각 정리는 세 단계로 적용한다. 양화사를 구체화하고, 전제를 확인하며, 결론을 읽어 낸다. 예제의 실행은 카드 A.5, A.6, B.4의 규칙으로 계산한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch13-s8"
number := false
%%%

*정의 · 10분.* 표 13.A와 정의 13.1을 확인한다. 정리 13.2, 13.3, 13.5, 13.11, 13.16을 한 열에 적고, 각 전제에 밑줄을 긋고 각 결론의 관찰 대상에 동그라미를 친다.

*공동 증명 · 30분.* 발표자가 예 13.6을 정리 13.2, 13.3, 13.5에 통과시킨 뒤 예 13.17에서 정리 13.16의 행을 일곱 단계로 채운다. 참여자 세 명이 정리 13.11과 13.14의 실행을 계산해 표 13.D의 해당 행을 채운다.

*증명 검토 · 20분.* 연습문제 13.2를 풀어 전제를 하나 뺐을 때 결론이 어떻게 깨지는지 확인한다. 이어서 $`\mathsf{while\ true\ do\ skip}`에 대해 연습문제 13.4로 표 13.B와 13.D를 한 행씩 검토한다.

*진행자 힌트.* 모든 정리 앞에서 두 가지를 묻는다. 정리를 적용하기 전에 무엇을 확인해야 하는가, 그리고 최종 구성이나 상태의 어느 부분을 비교하는가.

# 해답과 더 읽을거리
%%%
tag := "ch13-s9"
number := false
%%%

*13.1.* 조건문을 $`I`라 쓰고 $`\sigma_1=\sigma[z\mapsto3]`, $`\sigma_3=\sigma_1[y\mapsto2]`로 둔다. (a) $`\langle d,\sigma\rangle\to\langle\mathsf{skip};I,\sigma_1\rangle\to\langle I,\sigma_1\rangle\to\langle y:=2,\sigma_1\rangle\to\langle\mathsf{skip},\sigma_3\rangle`이며, 간선은 네 개다. (b) $`f_d(\sigma)=f_I^\dagger(\sigma_1)=f_{y:=2}(\sigma_1)=\sigma_3`. (c) $`[\mathsf{load}(x),\mathsf{setvar}(z),\mathsf{load}(x),\mathsf{push}(0),\mathsf{ble}(0,3),\mathsf{push}(1),\mathsf{setvar}(y),\mathsf{branch}(2),\mathsf{push}(2),\mathsf{setvar}(y)]`로 명령어 열 개이다. $`C`는 $`[\,]\mathbin{+\!\!+}\mathrm{ccom}(d)\mathbin{+\!\!+}[\mathsf{halt}]`로 나뉘므로 위치 $`0`에서 배치 전제가 성립한다. 위치 4에서 $`\mathsf{ble}(0,3)`이 스택 맨 위에서 $`n_2=0`을, 그 아래에서 $`n_1=3`을 꺼낸다([카드 B.4](machine-card/index.html#machine-b4)). $`3\le0`이 거짓이므로 실행은 $`4+1+3=8`에서 이어진다. 최종 구성은 $`\langle10,[\,],\sigma_3\rangle`이다. (d) $`\mathrm{live}(I,L)=\{x\}`이고 $`z\notin\{x\}`이므로 $`\mathrm{live}(d,L)=\{x\}`, $`\mathrm{elim}(d,L)=(\mathsf{skip};I)`이다. 이 프로그램은 $`z`에서 값이 $`0`인 $`\sigma[y\mapsto2]`에서 끝나지만 $`\sigma_3(z)=3`이다. 두 최종 상태는 $`z`에서 다르다.

*13.2.* (a) $`\mathrm{elim}(c,\{y\})`는 $`\sigma''[y\mapsto1]`에서 끝난다. 결정성([3장 정리 3.7](chapter-03/index.html#ch03-s2))에 의해 이것이 유일한 최종 상태이고 $`1\neq5`이다. (b) $`C(1)=\mathsf{push}(1)`이므로 $`\langle2,[1],\sigma\rangle`가 된다. 그곳에서 $`\mathsf{plus}`는 스택에서 정수를 하나밖에 찾지 못하므로 다음 전이가 없어 오류로 멈추고([카드 B.9](machine-card/index.html#machine-b9)) 위치 $`7`에 닿지 못한다. $`\mathrm{ccom}(c)`는 위치 $`1`이 아니라 위치 $`0`에서 시작하므로 배치 전제가 성립하지 않는다. (c) $`\mathrm{ccom}(W)=[\mathsf{branch}(-1)]`은 $`\mathit{pc}`에서 $`\mathit{pc}+1-1=\mathit{pc}`로 점프한다. 각 구성의 다음 구성은 많아야 하나이므로([카드 B.4](machine-card/index.html#machine-b4)), 실행은 결코 $`\mathit{pc}+1`에 닿지 않는다.

*13.3.* $`\mathrm{live}(x:=0,\{x\})=\varnothing\cup\mathrm{FV}(0)=\varnothing`이다. $`y\notin\varnothing`이므로 $`\mathrm{live}(y:=x+1,\varnothing)=\varnothing`이다. 따라서 $`\mathrm{elim}(c,\{x\})=(\mathsf{skip};\ x:=0)`이다. 일치 전제는 $`\varnothing` 위에서의 일치이므로 모든 $`\sigma''`에 대해 성립한다. 두 프로그램 모두 $`x`의 최종 값은 $`0`이다.

*13.4.* 정리 13.2: 어떤 경로도 $`\mathsf{skip}`에 닿지 않는다. 정리 13.3과 따름정리 13.4: $`f_W(\sigma)=\bot`. 정리 13.5: $`W`에 대해 유도할 수 있는 삼중항은 $`\{\mathsf{true}\}W\{\mathsf{false}\}`를 포함하여 모두 타당하다. 정리 13.11, 13.14, 13.16: 전제가 성립하지 않으므로 아무것도 주지 않는다.

*13.5.* $`(y=5\wedge x=0)[0/x]`는 $`y=5\wedge0=0`이다. 여기에 $`y` 대신 $`x+1`을 치환하면 $`x+1=5\wedge0=0`이고, $`x=4`는 이를 함의한다. 대입 규칙을 두 번, 이어서 귀결 규칙, 마지막으로 순차 합성 규칙을 적용한다.

*심화 문제.* $`\langle c,\sigma\rangle\to^*p`인 모든 $`p`에는 다음 구성이 있다. 그렇지 않다면 진행([4장 보조정리 4.12](chapter-04/index.html#ch04-progress))에 의해 $`p=\langle\mathsf{skip},\sigma'\rangle`이고, 정리 13.2의 경로에서 유도로 가는 방향에 의해 $`\sigma\vdash c\Downarrow\sigma'`이 되는데, 이는 가정에서 배제되었다. $`f(0)=\langle c,\sigma\rangle`로 두고 $`f(i+1)`을 $`f(i)`의 다음 구성 하나로 정한다. $`i`에 대한 귀납법으로 각 $`f(i)`는 도달 가능하므로 다음 구성이 존재한다.

*더 읽을거리.* Nipkow와 Klein의 _Concrete Semantics_는 컴파일러 정리의 역방향을 증명하고(보조정리 8.18, 110쪽) 두 방향을 정리 8.19(111쪽)로 합친다. 죽은 코드 제거에 대해서는 역방향을 보조정리 10.20(170쪽)으로 증명하며, 따름정리 10.21(171쪽)은 모든 이름을 관찰하여 [6장](chapter-06/index.html)의 뜻에서의 동치를 얻는다. Xavier Leroy의 강의 _Compiler Verification_ 중 컴파일러 장은 발산하는 프로그램을 컴파일한 코드도 발산함을 증명한다. Lean 4로 기계 검증한 더 넓은 컴파일러 패스와 최적화는 연계 교재 `lean4-compiler-verification`에서 다룬다. [Concrete Semantics, §8.4](https://concrete-semantics.org/concrete-semantics.pdf#page=120) · [Concrete Semantics, §10.3](https://concrete-semantics.org/concrete-semantics.pdf#page=180) · [Leroy 강좌, 컴파일러 장](https://github.com/leanprover/LeroyCompilerVerificationCourse/blob/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01/LeroyCompilerVerificationCourse/Compil.lean)

*더 읽을거리 · 특강 S4.* 특강 [S4 (실패와 합성)](static/slides/s4/index.html)에서는 [7장](chapter-07/index.html)의 상태 변환기에 실패 결과를 더하고 순차 합성 법칙을 증명함으로써, 예 13.18에서 제쳐 둔 실패하는 실행을 다룬다.

# 출처와 형식화
%%%
tag := "ch13-notes"
number := false
%%%

이 장에서는 새로운 결과를 증명하지 않는다. 정리 13.2–13.5와 13.8–13.16은 다시 진술한 것이며, 각각 자기 장([5, 9, 11, 32장](chapter-05/index.html)과 [부록 A](appendix-a1/index.html))에 기록된 출처와 증명 상태를 그대로 따른다. 예 13.6과 13.17은 손으로 한 계산이다. [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf#page=120)

* *정리 13.2.* [5장 정리 5.8](chapter-05/index.html#ch05-notes)의 재진술. Lean: [`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence).
* *정리 13.3.* [9장 정리 9.6](chapter-09/index.html#ch09-notes)의 재진술. Lean: [`executionIffDenotation`](lean/Correspondence.html#executionIffDenotation), [`threeSemanticsAgreement`](lean/Correspondence.html#threeSemanticsAgreement).
* *따름정리 13.4.* [9장 따름정리 9.7](chapter-09/index.html#ch09-notes)의 재진술. Lean: [`graphAndDivergence`](lean/Correspondence.html#graphAndDivergence).
* *정리 13.5.* [11장 정리 11.6](chapter-11/index.html#ch11-notes)의 재진술. Lean: [`hoareSound`](lean/Hoare.html#hoareSound).
* *정리 13.8.* [32장 정리 32.4](chapter-32/index.html#ch32-notes)의 재진술. Lean: [`uniqueFold`](lean/Fold.html#uniqueFold).
* *정리 13.9.* [부록 A.1 따름정리 A.1.4](appendix-a1/index.html#app-a1-notes)의 재진술. 외부에서 검사됨.
* *정리 13.10.* [부록 A.2 정리 A.2.2](appendix-a2/index.html#app-a2-notes)의 재진술. 외부에서 검사됨.
* *정리 13.11.* [부록 A.3 정리 A.3.2](appendix-a3/index.html#app-a3-notes)의 재진술. 외부에서 검사됨.
* *따름정리 13.12.* [부록 A.3 따름정리 A.3.3](appendix-a3/index.html#app-a3-notes)의 재진술. 종이 증명만.
* *정리 13.13.* [부록 A.4 정리 A.4.8](appendix-a4/index.html#app-a4-notes)의 재진술. 외부에서 검사됨.
* *정리 13.14.* [부록 A.5 정리 A.5.4](appendix-a5/index.html#app-a5-notes)의 재진술. 외부에서 검사됨.
* *정리 13.15.* [부록 A.6 정리 A.6.6](appendix-a6/index.html#app-a6-notes)의 재진술. 외부에서 검사됨.
* *정리 13.16.* [부록 A.7 정리 A.7.2](appendix-a7/index.html#app-a7-notes)의 재진술. 외부에서 검사됨.
