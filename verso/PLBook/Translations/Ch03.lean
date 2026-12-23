-- English SHA-256: 51ddf96792952978861456aa84a69128e588f576221da51fc3b610cc69f67878
-- Terminology SHA-256: 7a3e576fdfcfa6a4d6e808fb4dfe0737c70f5551d0572a9b7d099e5554868837
import PLBook.Disclosure
import PLBook.IMP.Determinacy

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "역전, 결정성, 그리고 의미론 지도" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

:::chapterGuide
*이 장에서.* 1부 · 운영적 의미론 · 큰걸음 갈래. 작은걸음을 다루는 장들([4장](chapter-04/index.html#ch04-s1)과 [5장](chapter-05/index.html#ch05-s1))에 앞서는 마지막 큰걸음 장이다.

*2장의 한계.* $`\Downarrow`는 여섯 추론 규칙으로 정의한 관계다. 하나의 명령과 초기 상태에 최종 상태가 많아야 하나라는 보장은 아직 없다.

*이어지는 내용.* 이 장은 결정성을 증명하지만 전체성은 증명하지 않는다. 전체성이 깨지는 원인인 발산은 큰걸음 판단에 드러나지 않으므로, 작은걸음 장에서는 실행을 전이 하나씩 따라간다.
:::

*Lean 4* · [Determinacy.lean](lean/Determinacy.html) (9개 선언; 유도에 대한 귀납 원리는 Lean 내장)

:::keyTerms
*
  * 용어
  * 기호
  * 뜻
  * 처음 나오는 곳
*
  * [역전](glossary/index.html#term-inversion)
  * —
  * 가능한 마지막 규칙에서 전제를 되짚는다.
  * [1장](chapter-01/index.html#ch01-s4)
*
  * [유도에 대한 귀납법](glossary/index.html#term-induction-on-derivations)
  * $`P(D)`
  * 마지막 규칙 위의 더 작은 유도 트리를 이용한다.
  * [1장](chapter-01/index.html#ch01-s5)
*
  * [결정성](glossary/index.html#term-command-determinacy)
  * —
  * 같은 명령을 같은 초기 상태에서 실행할 때 가능한 최종 상태는 최대 하나다.
  * [3장](chapter-03/index.html#ch03-s2)
*
  * [부분 함수와 그 그래프](glossary/index.html#term-partial-function-and-its-graph)
  * —
  * 입력 하나에 출력이 없거나 하나 있다.
  * [3장](chapter-03/index.html#ch03-s3)
*
  * [전체성](glossary/index.html#term-totality)
  * —
  * 모든 입력에 출력이 있다.
  * [1장](chapter-01/index.html#ch01-s5)
:::

# 다리: 1–2장에서 쌓은 것과 의미론 지도
%%%
tag := "ch03-bridge"
%%%

*동기.* 1장은 산술식을 두 방식으로 기술했다. 함수 $`\mathrm{eval}(e,\sigma)`는 $`e`에 대한 구조적 재귀로 정수를 계산한다. 판단 $`\sigma\vdash e\Downarrow n`은 추론 규칙으로 정의한다. [1장 정리 1.7](chapter-01/index.html#ch01-s5)은 모든 유도를 이 함수와 연결했고, 따름정리 1.8은 각 상태에서 각 식의 값이 정확히 하나라고 결론지었다. 유일성은 거의 공짜로 얻었다. 함수는 입력마다 값을 하나만 돌려주기 때문이다.

2장은 식 위에 명령을 세우고 $`\sigma\vdash c\Downarrow\sigma'`을 여섯 추론 규칙으로 정의했다([정의 2.3](chapter-02/index.html#ch02-s2)). 이 판단 뒤에는 함수가 없다. 이것은 _관계_, 곧 규칙에 대해 닫힌 가장 작은 세 쌍의 집합이다. 관계는 한 입력을 여러 출력과 잇기도 하고, 어떤 출력과도 잇지 않기도 한다. [2장 §2.4](chapter-02/index.html#ch02-s4)에서 이미 보았듯 $`\Omega=\mathsf{while\ true\ do\ skip}`은 어떤 상태도 아무것과 잇지 않는다. 이 장은 반대 방향의 질문을 던진다. 한 명령이 한 상태를 _서로 다른 두_ 최종 상태와 이을 수 있는가? 그럴 수 없음을 보이는 것은, 명령을 하나 고정할 때마다 $`\Downarrow`가 부분 함수의 그래프임을 보이는 것과 같다.

*표 3.A (함수와 관계).*

:::table +header
*
  * 관점
  * 1장: $`\mathrm{eval}(e,\sigma)`
  * 2장: $`\sigma\vdash c\Downarrow\sigma'`
*
  * 정의 방식
  * $`e`에 대한 구조적 재귀
  * 추론 규칙 여섯 개 (귀납적으로 정의된 관계)
*
  * 결과가 많아야 하나인가?
  * 자동: 함수이므로
  * 증명해야 함 (정리 3.7)
*
  * 결과가 적어도 하나인가?
  * 그렇다: $`\mathrm{eval}`은 전체 함수
  * 아니다: $`\Omega`는 결과가 없음 (예 3.10)
*
  * 주된 증명 도구
  * $`e`에 대한 구조적 귀납법
  * 유도에 대한 귀납법 (보조정리 3.5)
:::

*지도.* 프로그래밍 언어의 의미론에는 세 갈래가 있다. _운영적 의미론_은 프로그램이 어떻게 실행되는지 기술한다. 실행 전체를 그 결과와 잇는 큰걸음 형태와, 잇따르는 구성들을 잇는 작은걸음 형태가 있다. _표시적 의미론_은 각 프로그램에 수학적 대상을 대응시키며, 그 대상은 부분들의 대상으로부터 합성적으로 만들어진다. _공리적 의미론_은 프로그램이 보장하는 상태에 관한 단언으로 프로그램을 기술한다. 1부는 IMP라는 한 언어에서 세 갈래를 모두 다루어, 같은 프로그램 위에서 서로 비교할 수 있게 한다. 이어서 2부는 함수·타입·제어·효과를, 3부는 논리 관계·영역·PCF를 다룬다.

*표 3.B (1부의 지도).*

:::table +header
*
  * 갈래
  * 중심 대상
  * 답하는 질문
  * 장
*
  * 운영적, 큰걸음
  * $`\sigma\vdash c\Downarrow\sigma'`
  * 완결된 실행은 어떤 최종 상태에 이르는가?
  * 1–3
*
  * 운영적, 작은걸음
  * $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`
  * 무한 실행을 포함해, 각 단계에서 무슨 일이 일어나는가?
  * 4–5
*
  * 프로그램 동치
  * $`c\equiv c'`
  * 두 명령은 언제 똑같이 동작하는가?
  * 6
*
  * 표시적
  * 상태 변환기 $`\Sigma\to\Sigma_\bot`
  * $`c`는 어떤 수학적 함수를 나타내는가?
  * 7–9
*
  * 공리적
  * $`\{P\}\,c\,\{Q\}`
  * $`c`는 상태의 어떤 성질을 보장하는가?
  * 10–12
*
  * 마무리, 부록 A
  * 컴파일러, 정적 분석
  * 의미론은 어떻게 쓰이는가?
  * 13
:::

*IMP 구문과 규칙 되짚기.* 이 장 전체에서는 1–2장에서 이미 정의하고 IMP 카드([A.1](imp-card/index.html#imp-a1)–[A.5](imp-card/index.html#imp-a5))에 모아 둔 IMP 구문과 큰걸음 의미론을 그대로 쓴다. 곧 산술식과 상태([1장 정의 1.1–1.3](chapter-01/index.html#ch01-s1)), 조건식과 명령([2장 정의 2.1–2.2](chapter-02/index.html#ch02-s1)), 그리고 실행 판단 $`\sigma\vdash c\Downarrow\sigma'`의 여섯 규칙([2장 정의 2.3](chapter-02/index.html#ch02-s2))이다. (Skip)과 (Asgn)은 실행 전제가 없고, (Seq)는 중간 상태 $`\sigma_1`로 두 전제를 잇고, (If)는 $`B(b,\sigma)`가 고른 가지 $`k`를 실행하며, (WhileF)와 (WhileT)는 $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`에 대해 측면 조건 $`B(b,\sigma)=\mathsf{false}` 또는 $`\mathsf{true}`를 검사한다. 규칙의 가로선 위 실행 판단만이 하위 유도를 요구한다.

*정의 3.1 (결정적, 전체적, 부분 함수).* $`R\subseteq X\times Y`를 관계라 하자.

1. $`(x,y)\in R`이고 $`(x,y')\in R`이면 $`y=y'`일 때, $`R`을 _결정적_이라 한다.
2. 모든 $`x\in X`에 대해 $`(x,y)\in R`인 $`y`가 있을 때, $`R`을 _전체적_이라 한다.
3. $`X`에서 $`Y`로 가는 _부분 함수_는 각 입력에 출력을 많아야 하나 대응시킨다. 그 _그래프_는 입출력 쌍의 집합이다. 관계가 결정적이라는 것은 그 관계가 어떤 부분 함수의 그래프라는 것과 같다.

관계 $`\{(\sigma,\sigma')\mid\sigma\vdash c\Downarrow\sigma'\}`이 결정적일 때 명령 $`c`를 _결정적_이라 한다.

# 역전: 트리를 거꾸로 읽기
%%%
tag := "ch03-inversion"
%%%

*예 3.2 (한 명령에 대한 두 트리).* 같은 상태 $`\sigma`에서 `x := 1; x := 2`를 두 번 실행하되, 중간 상태에는 서로 독립적으로 이름을 붙인다. $`D`에서는 $`\sigma_1`과 $`\sigma'`, $`E`에서는 $`\sigma_2`와 $`\sigma''`이라 부른다.

$$`D:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_1}\qquad\dfrac{}{\sigma_1\vdash x:=2\Downarrow\sigma'}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma'}`

$$`E:\quad\frac{\dfrac{}{\sigma\vdash x:=1\Downarrow\sigma_2}\qquad\dfrac{}{\sigma_2\vdash x:=2\Downarrow\sigma''}}{\sigma\vdash(x:=1\,;\,x:=2)\Downarrow\sigma''}`

$`E`의 윗부분을 가리고 결론만 보자. 세미콜론을 가장 바깥에 둘 수 있는 규칙은 무엇인가? (Skip), (Asgn), (If)는 각자 자기 꼴의 명령을 결론으로 삼고, 두 반복 규칙은 while 명령을 결론으로 삼는다. 맞는 것은 (Seq)뿐이다. 그러므로 보지 않고도, $`E` 안에는 어떤 상태에서 이어 붙은 `x := 1`의 트리와 `x := 2`의 트리가 있다. 이제 왼쪽 부분 트리의 결론을 드러내자. 맞는 규칙은 (Asgn)뿐이므로 그 출력은 $`\sigma[x\mapsto1]`이다. 따라서 $`\sigma_1=\sigma_2=\sigma[x\mapsto1]`이고, 오른쪽 잎들에서 $`\sigma'=\sigma_1[x\mapsto2]=\sigma_2[x\mapsto2]=\sigma''`을 얻는다.

이렇게 거꾸로 읽는 것을 *역전*이라 한다([1장 §1.3](chapter-01/index.html#ch01-s4)). 규칙을 적용하면 전제에서 결론으로 나아간다. 역전은 유도 가능한 결론에서 출발한다. 그 결론을 얻는 데 필요했던 전제를 거슬러 찾는다. 1장에서는 역전으로 식의 각 부분이 어떻게 평가되었는지 복원했다. 여기서는 한 명령에서 다음 명령으로 넘어가는 상태를 복원한다.

:::annotatedFormula
*순차 명령의 역전 읽기*

$$`\sigma\vdash(c_1;c_2)\Downarrow\sigma'\ \Longrightarrow\ \exists\sigma_1,\ \sigma\vdash c_1\Downarrow\sigma_1\ \land\ \sigma_1\vdash c_2\Downarrow\sigma'`

* 왼쪽 판단의 유도에서 시작한다. 가장 바깥의 세미콜론을 보고 (Seq) 규칙을 고른다.
* $`\sigma_1`은 마지막 규칙에서 찾은 증인이다. 첫 명령의 출력이자 둘째 명령의 입력이다.
* 오른쪽의 두 판단은 각각 전제 유도 트리를 갖는다. 두 트리를 이으면 원래 트리와 같은 최종 상태 $`\sigma'`에 도달한다.
:::

*보조정리 3.3 (실행의 역전).* $`W=\mathsf{while}\ b\ \mathsf{do}\ c_1`이라 하자.

1. $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`이면 $`\sigma'=\sigma`이다.
2. $`\sigma\vdash(c_1;c_2)\Downarrow\sigma'`이면 $`\sigma\vdash c_1\Downarrow\sigma_1`이고 $`\sigma_1\vdash c_2\Downarrow\sigma'`인 $`\sigma_1`이 있다([2장 보조정리 2.6](chapter-02/index.html#ch02-s3)).
3. $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2\Downarrow\sigma'`이면, $`B(b,\sigma)`가 고른 가지 $`k`에 대해 $`\sigma\vdash k\Downarrow\sigma'`이다.
4. $`\sigma\vdash W\Downarrow\sigma'`이면, $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이거나, $`B(b,\sigma)=\mathsf{true}`이고 $`\sigma\vdash c_1\Downarrow\sigma_1`, $`\sigma_1\vdash W\Downarrow\sigma'`인 $`\sigma_1`이 있다.

*증명.* 유도는 결론이 판단과 맞는 [2장 정의 2.3](chapter-02/index.html#ch02-s2)의 어떤 규칙으로 끝난다. skip, 순차 합성, 조건문에서는 그 꼴의 결론을 갖는 규칙이 정확히 하나이고, 그 전제가 바로 위에 나열한 것이다. 반복문에는 (WhileF)와 (WhileT) 두 규칙이 맞는다. 두 규칙의 측면 조건은 $`B(b,\sigma)`의 두 값을 가리키며, $`B`는 함수이므로 둘 중 정확히 하나만 성립한다. $`\square`

:::disclosure
Lean 4 형식화 · skipInversion, sequenceExecution, ifInversion, whileInversion

```signature
theorem PLBook.IMP.skipInversion
    {s t : PLBook.IMP.store} (run : PLBook.IMP.cexec s .SKIP t) : t = s
```

```signature
theorem PLBook.IMP.sequenceExecution
    {s : PLBook.IMP.store} {c d : PLBook.IMP.com} {t : PLBook.IMP.store} :
    PLBook.IMP.cexec s (.SEQ c d) t ↔
      ∃ u, PLBook.IMP.cexec s c u ∧ PLBook.IMP.cexec u d t
```

```signature
theorem PLBook.IMP.ifInversion
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {c d : PLBook.IMP.com}
    {t : PLBook.IMP.store} (run : PLBook.IMP.cexec s (.IFTHENELSE b c d) t) :
    PLBook.IMP.cexec s (if PLBook.IMP.beval s b then c else d) t
```

```signature
theorem PLBook.IMP.whileInversion
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {c : PLBook.IMP.com}
    {t : PLBook.IMP.store} (run : PLBook.IMP.cexec s (.WHILE b c) t) :
    (PLBook.IMP.beval s b = false ∧ t = s) ∨
      (PLBook.IMP.beval s b = true ∧ ∃ u, PLBook.IMP.cexec s c u ∧ PLBook.IMP.cexec u (.WHILE b c) t)
```

`sequenceExecution`은 2장 보조정리 2.6의 양방향 진술(`↔`)이다. 여기서는 정방향을 사용해 중간 상태와 두 실행의 유도를 얻는다. 역방향에서는 `cexec_seq`로 두 유도를 이어 붙인다. 각 역전 방향의 증명은 `cases run`으로 시작한다. 이때 명령 꼴이 맞지 않는 생성자가 제외되고 남은 경우의 전제가 드러난다. [skipInversion](lean/Determinacy.html#skipInversion) · [sequenceExecution](lean/Determinacy.html#sequenceExecution) · [ifInversion](lean/Determinacy.html#ifInversion) · [whileInversion](lean/Determinacy.html#whileInversion)
:::

*보조정리 3.4 (대입의 결과).* 모든 $`\sigma,x,e,\sigma'`에 대해, $`\sigma\vdash x:=e\Downarrow\sigma'`이면 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`이다.

*증명.* [2장 정의 2.3](chapter-02/index.html#ch02-s2)의 규칙 가운데 결론이 대입인 것은 (Asgn)뿐이다. 따라서 $`\sigma\vdash x:=e\Downarrow\sigma'`의 유도는 이 규칙 하나로 이루어지고, 그 결론이 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`을 강제한다. $`\square`

:::disclosure
Lean 4 형식화 · assignmentResult

```signature
theorem PLBook.IMP.assignmentResult
    {s : PLBook.IMP.store} {x : PLBook.IMP.ident} {a : PLBook.IMP.aexp}
    {t : PLBook.IMP.store} (run : PLBook.IMP.cexec s (.ASSIGN x a) t) :
    t = PLBook.IMP.update x (PLBook.IMP.aeval s a) s
```

`run`에 대한 경우 분석으로 `cexec_assign` 생성자만 남긴 뒤 `rfl`로 닫는다. [Determinacy.lean에서 전체 증명 보기](lean/Determinacy.html#assignmentResult)
:::

역전이 말해 주지 _않는_ 것에 주의하자. 역전은 주어진 트리 하나의 전제를 복원할 뿐, 그것만으로 두 트리를 비교하지는 못한다. 비교에는 귀납이 필요하다.

# 두 종류의 귀납
%%%
tag := "ch03-s1"
%%%

[2장 정의 2.8](chapter-02/index.html#ch02-s4)에서 정의한 유도의 _높이_를 떠올리자. 실행 전제가 없는 규칙이면 0이고, 그렇지 않으면 직접 실행 하위 유도들의 높이 최댓값에 1을 더한 값이다. 예 3.2에서 각 잎의 높이는 0, 각 뿌리의 높이는 1이다.

*보조정리 3.5 (실행 유도에 대한 귀납법).* $`P`를 유도에 관한 성질이라 하자. [2장 정의 2.3](chapter-02/index.html#ch02-s2)의 각 규칙과 그 규칙으로 끝나는 각 유도 $`D`에 대해, $`D`의 모든 직접 실행 하위 유도 $`D_i`에서 $`P(D_i)`가 성립하면 $`P(D)`도 성립한다고 하자. 그러면 모든 유도 $`D`에 대해 $`P(D)`가 성립한다.

*증명.* $`h\in\mathbb N`에 대한 강한 귀납법으로, 높이가 $`h`인 모든 $`D`에 대해 $`P(D)`를 보인다.

1. $`h`를 고정하고, 높이가 $`h`보다 작은 모든 유도 $`D'`에 대해 $`P(D')`이 성립한다고 가정한다.
2. $`D`의 높이가 $`h`라 하자. 마지막 규칙이 (Skip), (Asgn), (WhileF)이면 실행 전제가 없으므로 보조정리의 가정에서 곧바로 $`P(D)`를 얻는다.
3. 그렇지 않으면 높이의 정의에 따라 각 직접 실행 하위 유도 $`D_i`의 높이는 $`h-1` 이하이므로, 1단계가 $`P(D_i)`를 준다.
4. 마지막 규칙에 대한 가정이 이것들을 $`P(D)`로 바꾼다. $`\square`

규칙 여섯 개가 경우 여섯 개를 준다. (Skip), (Asgn), (WhileF)는 귀납가정을 주지 않고, (If)는 하나를, (Seq)와 (WhileT)는 각각 둘을 준다. (WhileT)에 대한 도식은 다음과 같다.

$$`\frac{\begin{gathered}D_1:\sigma\vdash c_1\Downarrow\sigma_1\qquad D_2:\sigma_1\vdash W\Downarrow\sigma'\\P(D_1)\qquad P(D_2)\end{gathered}}{P(D)}\qquad(D:\sigma\vdash W\Downarrow\sigma').`

*예 3.6 (명령에 대한 구조적 귀납법이 막히는 곳).* 결정성을 $`c`에 대한 구조적 귀납법으로 증명해 보자. $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`인 경우 직접 하위 명령은 $`c_1`뿐이므로 본체에 관한 귀납가정만 얻는다. 그런데 한 번 반복한 뒤 남은 실행은 새 상태 $`\sigma_1`에서 시작하는 $`W`의 실행이다. $`W`는 $`W`보다 작지 않으므로, 구조적 귀납법은 $`W` 자신에 관한 귀납가정을 주지 않는다. 유도에 대한 귀납법은 이 귀납가정을 준다. $`D_2`는 같은 명령 $`W`를 실행하지만, 그 트리는 $`D`보다 엄격히 낮다.

*표 3.C (구조적 귀납법과 유도에 대한 귀납법).*

:::table +header
*
  * 관점
  * $`c`에 대한 구조적 귀납법
  * 유도에 대한 귀납법 ($`D`)
*
  * 대상
  * 명령의 구문 트리
  * 실행 트리
*
  * 경우
  * 생성자 5개
  * 규칙 6개
*
  * 귀납가정이 주어지는 곳
  * 직접 하위 명령
  * 직접 전제 유도
*
  * 줄어드는 것
  * 명령의 크기
  * 유도의 높이
*
  * 반복문의 경우
  * 본체에 대한 귀납가정만
  * 본체 실행과 남은 반복 실행 모두에 대한 귀납가정
*
  * 결정성
  * 반복문에서 막힘
  * 성공 (정리 3.7)
*
  * 점검 사례
  * 식 $`e_1+e_2`에서 $`e_1`과 $`e_2`의 귀납가정을 얻는다.
  * (WhileT)의 재귀 전제에서 같은 루프 $`W`의 더 낮은 유도에 대한 귀납가정을 얻는다.
:::

# 결정성
%%%
tag := "ch03-s2"
%%%

*정리 3.7 (결정성).* 모든 $`c,\sigma,\sigma',\sigma''`에 대해, $`\sigma\vdash c\Downarrow\sigma'`이고 $`\sigma\vdash c\Downarrow\sigma''`이면 $`\sigma'=\sigma''`이다.

증명에 앞서 귀납 성질을 골라야 한다. 예 3.2의 두 트리로 돌아가, 첫 명령 $`c_1`에 대한 두 왼쪽 잎을 $`D_1`, $`E_1`이라 하자. $`D`의 왼쪽 잎은 중간 상태 $`\sigma_1`에서 끝나고, $`E`의 왼쪽 잎은 최종 상태 $`\sigma''`이 아닌 중간 상태 $`\sigma_2`에서 끝난다. 왼쪽 잎들을 먼저 비교하려면 $`D_1`에 관한 귀납가정이 $`E_1`을 받아들일 수 있어야 한다.

*예 3.8 (최종 상태를 고정하면 실패한다).* 귀납에 앞서 $`\sigma''`을 고정한다고 하자. 그러면 $`D:\sigma\vdash c\Downarrow\sigma'`에 대해 더 약한 성질

$$`P_{\sigma''}(D)\coloneqq(\sigma\vdash c\Downarrow\sigma'')\Rightarrow\sigma'=\sigma''.`

을 얻는다. 순차 합성의 첫 명령에 대해서는 $`P_{\sigma''}(D_1):(\sigma\vdash c_1\Downarrow\sigma'')\Rightarrow\sigma_1=\sigma''`이 된다. 그러나 $`E_1`은 $`\sigma_2`에서 끝난다. 예 3.2에서 $`c_1`은 $`x`에 1을 대입하므로 $`\sigma_2=\sigma[x\mapsto1]`이고, $`\sigma''=\sigma_2[x\mapsto2]`이다. $`\sigma_2(x)=1`, $`\sigma''(x)=2`이므로 두 상태는 다르고, $`E_1`은 전제 $`\sigma\vdash c_1\Downarrow\sigma''`을 제공할 수 없다. 귀납가정은 참이지만 쓸모가 없다. 최종 상태를 성질 _안에서_ 한정하면 이 자리에 $`\sigma_2`를 쓸 수 있다.

*증명 전략.* 보조정리 3.5를 첫 번째 유도에만 적용하며, 귀납 성질은

$$`P(D)\coloneqq\forall\sigma'',\ (\sigma\vdash c\Downarrow\sigma'')\Rightarrow\sigma'=\sigma'',`

이다. 여기서 $`\sigma,c,\sigma'`은 $`D`의 결론에서 읽는다. 증명의 모양은 세 가지 결정으로 정해진다. (i) 예 3.6 때문에 $`c`가 아니라 $`D`에 대해 귀납한다. (ii) 예 3.8 때문에 $`\sigma''`을 전칭 한정된 채로 둔다. 그러면 각 전제의 귀납가정을 두 번째 트리의 대응 전제가 끝나는 최종 상태가 무엇이든 그 상태에서 구체화할 수 있다. (iii) 두 번째 유도에 대해서는 귀납하지 않고 역전만 한다(보조정리 3.3). 각 전제는 저마다의 상태에서 시작하므로 시작 상태를 그 전제 자신의 결론에서 읽는다. 반면 1장에서는 식의 유도 내내 하나의 상태가 고정되어 있었다.

*증명.* 보조정리 3.5에 의해 $`D`의 마지막 규칙별로 다루면 충분하다. 각 경우에 $`\sigma''`과 두 번째 유도 $`E:\sigma\vdash c\Downarrow\sigma''`을 고정하고 $`\sigma'=\sigma''`을 보인다. 고정한 $`\sigma''`과 구별하기 위해 속박된 상태는 $`\sigma'''`이라 쓴다.

*(Skip)의 경우.* $`\sigma'=\sigma`이고, $`E`에 보조정리 3.3(1)을 적용하면 $`\sigma''=\sigma`이다.

*(Asgn)의 경우.* $`D`와 $`E`에 보조정리 3.4를 적용하면 $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]=\sigma''`이다.

*(Seq)의 경우.* $`c=c_1;c_2`이고, 어떤 $`\sigma_1`에 대해 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`이며, 귀납가정은 다음과 같다.

$$`\begin{aligned}
P(D_1)&:\ \forall\sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow\sigma_1=\sigma''',\\
P(D_2)&:\ \forall\sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''.
\end{aligned}`

1. 보조정리 3.3(2)로 $`E`를 역전한다. $`\sigma_2`와 $`E_1:\sigma\vdash c_1\Downarrow\sigma_2`, $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`을 얻는다.
2. $`P(D_1)`을 $`\sigma'''=\sigma_2`에서 구체화해 $`E_1`에 적용한다. $`\sigma_1=\sigma_2`를 얻는다.
3. 2단계의 등식을 오른쪽에서 왼쪽으로 써서 $`E_2`의 시작 상태 $`\sigma_2`를 $`\sigma_1`로 바꾼다. 이제 $`E_2`는 $`\sigma_1\vdash c_2\Downarrow\sigma''`을 증명한다.
4. $`P(D_2)`를 $`\sigma'''=\sigma''`에서 구체화해 고쳐 쓴 $`E_2`에 적용한다. $`\sigma'=\sigma''`을 얻는다.

*(If)의 경우.* $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`이고, 전제는 $`D_1:\sigma\vdash k\Downarrow\sigma'`, 귀납가정은 $`P(D_1):\forall\sigma''',\ (\sigma\vdash k\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''`이다. 보조정리 3.3(3)으로 $`E`를 역전하면 _같은 $`k`에 대해_ $`E_1:\sigma\vdash k\Downarrow\sigma''`을 얻는다. $`B`는 가드와 공통 초기 상태의 함수이기 때문이다. $`P(D_1)`을 $`\sigma''`에서 $`E_1`에 적용하면 $`\sigma'=\sigma''`이다.

*(WhileF)의 경우.* $`B(b,\sigma)=\mathsf{false}`이고 $`\sigma'=\sigma`이다. (WhileT)라면 $`B(b,\sigma)=\mathsf{true}`여야 하므로, 보조정리 3.3(4)에 의해 $`E`도 (WhileF)로 끝나고 $`\sigma''=\sigma=\sigma'`이다.

*(WhileT)의 경우.* $`c=W=\mathsf{while}\ b\ \mathsf{do}\ c_1`, $`B(b,\sigma)=\mathsf{true}`이고, 어떤 $`\sigma_1`에 대해 전제는 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash W\Downarrow\sigma'`이며, 귀납가정은 다음과 같다.

$$`\begin{aligned}
P(D_1)&:\ \forall\sigma''',\ (\sigma\vdash c_1\Downarrow\sigma''')\Rightarrow\sigma_1=\sigma''',\\
P(D_2)&:\ \forall\sigma''',\ (\sigma_1\vdash W\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''.
\end{aligned}`

1. $`B(b,\sigma)=\mathsf{true}`이므로 $`E`는 (WhileF)로 끝날 수 없다. 보조정리 3.3(4)에 의해 $`\sigma_2`와 $`E_1:\sigma\vdash c_1\Downarrow\sigma_2`, $`E_2:\sigma_2\vdash W\Downarrow\sigma''`이 있다.
2. $`P(D_1)`을 $`\sigma'''=\sigma_2`에서 $`E_1`에 적용한다. $`\sigma_1=\sigma_2`이다.
3. 순차 합성의 경우처럼 $`E_2`를 오른쪽에서 왼쪽으로 고쳐 써서 $`\sigma_1\vdash W\Downarrow\sigma''`을 얻는다.
4. $`P(D_2)`를 $`\sigma'''=\sigma''`에서 고쳐 쓴 $`E_2`에 적용한다. $`\sigma'=\sigma''`이다.

귀납가정 $`P(D_2)`는 바로 같은 명령 $`W`에 관한 것이다. 예 3.6에서 빠져 있던 귀납가정이 정확히 이것이다.

이로써 모든 $`D`에 대해 $`P(D)`가 성립한다. 정리의 두 유도가 주어지면 $`P(D)`를 $`\sigma''`에서 $`E`에 적용해 $`\sigma'=\sigma''`을 결론짓는다. $`\square`

:::disclosure
Lean 4 형식화 · deterministic

```signature
theorem PLBook.IMP.deterministic
    {s : PLBook.IMP.store} {c : PLBook.IMP.com} {t u : PLBook.IMP.store}
    (first : PLBook.IMP.cexec s c t) (other : PLBook.IMP.cexec s c u) : t = u
```

예 3.8에 맞춰 `induction first generalizing u`로 두 번째 최종 상태를 전칭 한정된 채로 유지하고, 여섯 경우마다 두 번째 유도 `other`를 `cases other`로 역전해 등식을 닫는다. [Determinacy.lean에서 전체 증명 보기](lean/Determinacy.html#deterministic)
:::

# 범위: 전체성 없는 결정성
%%%
tag := "ch03-s3"
%%%

*상태 전체.* 정리 3.7은 상태 전체를 함수로서 비교한다([A.2](imp-card/index.html#imp-a2)). $`x\neq y`라 하고, $`\sigma(y)=\tau(y)=5`인 $`\sigma`와 $`\tau`에서 각각 `x := y; y := x + 1`을 실행하자. 두 실행 모두 $`x`에 5, $`y`에 6을 갖고 끝난다. 그러나 세 번째 이름 $`z`에서 $`\sigma(z)\neq\tau(z)`이면 최종 상태도 $`z`에서 여전히 다르다. 순차 합성 경우의 3단계가 한 중간 상태를 다른 것으로 바꿔 쓸 수 있는 것은 상태 전체가 같기 때문이다.

*따름정리 3.9 (실행은 부분 함수다).* 각 명령 $`c`에 대해 관계 $`\{(\sigma,\sigma')\mid\sigma\vdash c\Downarrow\sigma'\}`은 상태에서 상태로 가는 어떤 부분 함수의 그래프다.

*증명.* 정리 3.7에 의해 각 $`\sigma`에 대해 집합 $`\{\sigma'\mid\sigma\vdash c\Downarrow\sigma'\}`은 공집합이거나 원소가 하나다. 원소가 있으면 $`\sigma`에서의 함숫값을 그 유일한 원소로 정하고, 없으면 정의하지 않는다. 이 함수의 그래프가 주어진 관계다(정의 3.1). $`\square`

:::disclosure
Lean 4 형식화 · execPartialFunction

```signature
theorem PLBook.IMP.execPartialFunction (c : PLBook.IMP.com) (s : PLBook.IMP.store) :
    ∀ t u, PLBook.IMP.cexec s c t → PLBook.IMP.cexec s c u → t = u
```

`deterministic`을 그대로 호출해, 고정된 명령과 초기 상태마다 최종 상태가 많아야 하나임을 부분 함수 꼴로 드러낸다. [Determinacy.lean에서 전체 증명 보기](lean/Determinacy.html#execPartialFunction)
:::

*예 3.10 (발산하는 반복문은 결정적이지만 전체적이지 않다).* $`\Omega=\mathsf{while\ true\ do\ skip}`이라 하자. [2장 §2.4](chapter-02/index.html#ch02-s4)의 최소 높이 논증에 의해 $`\sigma\vdash\Omega\Downarrow\sigma'`의 유도는 존재하지 않는다. 각 상태에서 최종 상태의 집합은 공집합이므로 원소가 많아야 하나다. 곧 $`\Omega`는 공허하게 결정적이다. 그러나 전체적이지는 않다. 따라서 IMP의 실행 관계는 결정적이지만 전체적이지 않으며, 이 구분은 [1장 따름정리 1.8](chapter-01/index.html#ch01-s5)에서 이미 예고되었다.

:::disclosure
Lean 4 형식화 · omegaNoRun

```signature
theorem PLBook.IMP.omegaNoRun (s t : PLBook.IMP.store) :
    ¬ PLBook.IMP.cexec s (.WHILE .TRUE .SKIP) t
```

`generalize hc : com.WHILE .TRUE .SKIP = c at h`로 반복 명령을 일반화한 뒤 `h`에 대해 귀납하여 `cexec_while_done`은 `simp [beval]`로 반박하고 `cexec_while_loop`에서는 재귀 귀납가정으로 모순을 전달한다. [Determinacy.lean에서 전체 증명 보기](lean/Determinacy.html#omegaNoRun)
:::

왜 한 성질은 성립하고 다른 성질은 깨질까? 결정성은 규칙의 모양에만 달려 있고, 전체성은 규칙을 유한 번 적용해 끝낼 수 있는지에 달려 있다.

아무 상태 $`\sigma`에서 `skip`과 $`\Omega`를 비교해 보자. 전자의 유일한 최종 상태는 $`\sigma`다. 후자에 유한한 유도 트리가 있다고 가정하자. 마지막 규칙은 (WhileT)여야 하고 그 전제에는 같은 판단의 더 작은 트리가 있어야 하므로 가장 낮은 트리가 존재할 수 없다. 두 경우 모두 결과는 많아야 하나다. 실제 결과는 `skip`에만 있다.

*표 3.D (결정성과 전체성).*

:::table +header
*
  * 관점
  * 결정성 (결과가 많아야 하나)
  * 전체성 (결과가 적어도 하나)
*
  * IMP 명령에서 성립하는가?
  * 그렇다 (정리 3.7)
  * 아니다 (예 3.10)
*
  * 이유
  * 각 명령 꼴에 대해 주어진 상태에서 적용되는 규칙은 많아야 하나이고, 전제의 입력은 앞선 전제가 정한다
  * 유도는 유한해야 한다. $`\Omega`에는 무한한 트리가 필요하다
*
  * 무엇이 깨뜨리는가
  * 같은 구성에 적용되는 두 규칙 (예 3.11)
  * 가드가 끝내 거짓이 되지 않는 반복문
*
  * 증명 방법
  * 첫 번째 유도에 대한 귀납법
  * 최소 높이에 의한 반박
:::

*예 3.11 (비결정적 확장).* IMP에 `choose c or d`를 더하자. 한 규칙은 $`\sigma`에서 $`c`의 아무 결과나 취하고, 다른 규칙은 $`\sigma`에서 $`d`의 아무 결과나 취한다. 그러면 `choose (x := 0) or (x := 1)`은 $`x`에서 다른 두 최종 상태를 가지므로 정리 3.7이 깨진다. 또한 `choose skip or Ω`의 최종 상태는 초기 상태 하나뿐이지만, 반복문을 고르면 영원히 실행된다. 정리 3.7은 _종료하는_ 실행끼리만 비교한다. 종료하는 실행이 같은 입력에서의 무한 실행을 배제하는지에 대해서는 아무것도 말하지 않는다.

# 작은걸음 의미론으로 가는 다리: 큰걸음이 말할 수 없는 것
%%%
tag := "ch03-next"
%%%

큰걸음 판단은 끝난 실행만 기록한다. 그 결과 다음이 생긴다.

1. 영원히 계속되는 실행과 적용할 규칙이 아예 없는 상황을 구별하지 못한다. 둘 다 유도가 없다는 모습으로만 나타난다.
2. 예 3.11이 남겨 둔 주장, 곧 종료하는 실행이 같은 입력에서의 무한 실행을 배제한다는 주장을 표현하지 못한다.
3. 추론할 중간 상태를 제공하지 않는다. 뒤의 장들에서 동시성, 예외, 기계 수준 컴파일을 다루려면 중간 상태가 필요하다.

그래서 [4장](chapter-04/index.html#ch04-s1)은 잔여 명령과 현재 상태를 묶어 _구성_ $`\langle c,\sigma\rangle`을 만든다. 구성 사이의 한 걸음은 _전이_ 관계로 나타낸다. 실행은 전이로 이루어진 유한 또는 [무한 경로](chapter-04/index.html#ch04-s3)가 되고, 발산은 무한 경로가 존재한다는 긍정적 진술이 된다. 그 장은 [각 구성의 후속이 많아야 하나](chapter-04/index.html#ch04-progress)임을, 곧 정리 3.7의 작은걸음 판본을 증명하고, [5장](chapter-05/index.html#ch05-s1)은 두 운영적 의미론이 종료하는 실행에서 일치함을 증명한다.

이 장의 증명 기법도 다시 등장한다. 이런 증명마다 세 가지를 물어보자. 역전은 두 번째 트리에서 어떤 전제를 복원하는가? 첫 번째 트리의 어떤 작은 트리들이 귀납가정을 주는가? 그 가정들은 어떤 상태를 고를 수 있게 해 주어야 하는가? 마지막 질문은 컴파일러 장들(부록 A)에서 다시 나온다. 그곳에서는 컴파일된 코드에 관한 증명이 귀납 성질 안에서 코드 위치와 점프 거리에 대해 한정한다.

# 연습문제
%%%
tag := "ch03-s4"
number := false
%%%

*3.1.* 정리 3.7의 순차 합성 경우에서 $`c_2`의 실행에 대한 귀납가정을 한정사까지 포함해 적어라. 그 가정을 쓸 수 있게 해 주는 등식을 찾고, 그 등식을 어느 방향으로 쓰는지 밝혀라.

*3.2.* 예 3.11처럼 `choose c or d`를 더하라. (a) 변수 하나짜리 반례를 들어라. (b) 정리 3.7의 선택 경우를 (If) 경우의 방식대로, 곧 두 유도를 역전하고 마지막 규칙을 비교하는 방식으로 시도하라. $`D`와 $`E`가 서로 다른 선택 규칙으로 끝날 때 (If) 경우의 어느 문장을 더는 정당화할 수 없는지 짚어라.

*3.3.* 두 가지가 모두 결정적이라고 가정하고, 가드·가지·초기 상태가 같은 조건문의 종료하는 두 실행이 같은 최종 상태를 가짐을 증명하라.

*3.4.* $`\sigma\vdash\mathsf{while}\ b\ \mathsf{do}\ c\Downarrow\sigma'`이면 $`B(b,\sigma')=\mathsf{false}`임을 증명하라. 어떤 귀납이 필요하며, (WhileT) 경우에서는 어떤 귀납가정을 쓰는가?

*3.5.* 정리 3.7에서 귀납 전에 $`\sigma''`을 고정하고(예 3.8처럼) (WhileT) 경우를 증명하려 한다고 하자. 본체 실행에 대한 더 약한 귀납가정 $`P_{\sigma''}(D_1)`을 적고, $`E_1`이 그 전제를 제공할 수 없는 구체적인 반복문 $`W`와 초기 상태 $`\sigma`를 제시하라.

*심화 문제.* 정의 3.1에 따르면 명령이 결정적이라는 것은 _모든_ 초기 상태에서 최종 상태가 많아야 하나라는 뜻이다. 조건문 `if b then c else d`에 다음 규칙을 더하자. $`B(b,\sigma)=\mathsf{false}`이면 $`\sigma\vdash\mathsf{if}\ b\ \mathsf{then}\ c\ \mathsf{else}\ d\Downarrow\sigma`이다. $`c`와 $`d`가 결정적이 되도록 $`b,c,d`를 고정하자. 확장된 조건문이 모든 초기 상태에서 결정적이기 위한 $`d`에 대한 정확한 조건을 제시하라. $`d`에 종료하는 실행이 없는 상태도 함께 확인하라.

::::proofExercise
정리 3.7의 순차 합성 경우에서, $`D`와 $`E`를 $`\sigma`에서 시작해 각각 $`\sigma'`과 $`\sigma''`에서 끝나는 $`c_1;c_2`의 두 실행 유도라 하자. $`D`의 두 전제 트리에 대한 귀납가정을 가정하고, 이를 써서 $`\sigma'=\sigma''`임을 증명하라.

:::disclosure
힌트

$`D`의 중간 상태를 $`\sigma_1`이라 부르자. 보조정리 3.3(2)로 $`E`를 역전하고 그 중간 상태를 $`\sigma_2`라 부르자.
:::

:::disclosure
전제

첫 번째 귀납가정을 $`\sigma_2`에서 구체화하여 $`E`의 왼쪽 전제에 적용하라. $`\sigma_1=\sigma_2`를 얻는다.
:::

:::disclosure
결론

이 등식을 오른쪽에서 왼쪽으로 써서 $`E`의 오른쪽 전제를 $`\sigma_1`에서 시작하는 $`c_2`의 실행으로 고쳐 써라. 두 번째 귀납가정을 $`\sigma''`에서 적용하면 $`\sigma'=\sigma''`을 얻는다.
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

*정의 · 10분.* 중간 상태에 서로 독립적으로 이름을 붙여 순차 유도 두 개를 그려 보자(예 3.2). 정리 3.7의 바깥쪽 전칭 한정사를 소리 내어 읽어 보자.

*공동 증명 · 30분.* 칠판에 $`P(D)`를 적는다. 한 사람은 $`E`를 역전하고, 다른 사람은 첫 번째 귀납가정을 적용하고, 세 번째 사람은 고쳐 쓴 뒤 두 번째 귀납가정을 적용하게 한다.

*증명 검토 · 20분.* (WhileT)에 대해 같은 논증을 되풀이하고, 예 3.6에서 정확히 어느 귀납가정이 빠지는지 확인한다. 연습문제 3.2로 증명을 시험한다.

*진행자 힌트.* 두 번째 유도 $`E`의 각 전제에 시작 상태를 표시하게 한다. 두 번째 귀납가정을 고정해 두고, 그 인수가 무엇을 증명해야 하는지 물어본다.

# 해답과 더 읽을거리
%%%
tag := "ch03-s6"
number := false
%%%

*3.1.* 귀납가정은 $`\forall\sigma''',\ (\sigma_1\vdash c_2\Downarrow\sigma''')\Rightarrow\sigma'=\sigma'''`이다. 역전하면 $`E_2:\sigma_2\vdash c_2\Downarrow\sigma''`을 얻는다. 첫 번째 귀납가정이 $`\sigma_1=\sigma_2`를 주고, 이 등식을 오른쪽에서 왼쪽으로 써서 $`E_2`의 시작을 $`\sigma_1`로 바꾼다. 그다음 $`\sigma'''=\sigma''`에서 구체화한다.

*3.2.* (a) 아무 상태에서나 `choose (x := 0) or (x := 1)`. (b) 역전은 $`E`에 대한 두 선택 규칙을 올바르게 나열한다. 깨지는 것은 (If) 경우의 “$`B`는 가드와 공통 초기 상태의 함수이기 때문에 같은 $`k`에 대해”라는 문장의 대응물이다. $`E`가 $`D`와 같은 규칙을 쓰도록 강제하는 것이 없으므로, 한 가지에 대한 귀납가정을 다른 가지의 실행에 적용할 수 없다.

*3.3.* 보조정리 3.3(3)으로 두 유도를 역전한다. 각각은 선택된 가지 $`k`의 실행을 준다. $`B(b,\sigma)`는 $`b`와 $`\sigma`가 정하므로 둘은 같은 $`k`를 고른다. $`k`의 결정성으로 증명이 끝난다.

*3.4.* 유도에 대한 귀납법(보조정리 3.5)을 쓰고, 성질은 “$`D`의 명령이 반복문 $`\mathsf{while}\ b\ \mathsf{do}\ c`이면 $`D`의 최종 상태에서 $`B(b,\sigma')=\mathsf{false}`”로 잡는다. 반복 규칙이 아닌 경우는 공허하게 성립한다. (WhileF)에서는 $`\sigma'=\sigma`이므로 측면 조건이 곧 결론이다. (WhileT)에서는 같은 반복문을 같은 최종 상태까지 실행하는 $`D_2`에 대한 귀납가정을 쓴다. $`c`에 대한 구조적 귀납법에는 이번에도 이 귀납가정이 없다.

:::disclosure
Lean 4 형식화 · whileExitGuard

```signature
theorem PLBook.IMP.whileExitGuard
    {s : PLBook.IMP.store} {b : PLBook.IMP.bexp} {c : PLBook.IMP.com}
    {t : PLBook.IMP.store} (h : PLBook.IMP.cexec s (.WHILE b c) t) :
    PLBook.IMP.beval t b = false
```

`generalize hc : com.WHILE b c = w at h`로 반복 명령을 일반화한 뒤 `h`에 대해 귀납하여, `cexec_while_done`은 가드 가정으로 곧바로 닫고 `cexec_while_loop`에서는 `ihLoop`를 통해 성질을 전파한다. [Determinacy.lean에서 전체 증명 보기](lean/Determinacy.html#whileExitGuard)
:::

*3.5.* 더 약한 귀납가정은 $`P_{\sigma''}(D_1):(\sigma\vdash c_1\Downarrow\sigma'')\Rightarrow\sigma_1=\sigma''`이다. $`\sigma(x)=0`에서 시작하는 $`W=\mathsf{while}\ (x\le 1)\ \mathsf{do}\ (x:=x+1)`을 잡자. 반복문 전체는 $`\sigma''=\sigma[x\mapsto2]`에서 끝나지만, 첫 본체 실행 $`E_1`은 $`\sigma_2=\sigma[x\mapsto1]`에서 끝난다. $`\sigma_2(x)=1\neq2=\sigma''(x)`이므로 $`E_1`은 전제 $`\sigma\vdash c_1\Downarrow\sigma''`을 제공할 수 없다.

*심화 문제.* 반례: 가드가 거짓이고 $`d`가 `x := 1`이며 $`\sigma(x)=0`이다. 일반 규칙은 $`\sigma[x\mapsto1]`을, 새 규칙은 $`\sigma`를 준다. 정확한 조건: $`B(b,\sigma)=\mathsf{false}`인 모든 $`\sigma`와 모든 $`\sigma'`에 대해, $`\sigma\vdash d\Downarrow\sigma'`이면 $`\sigma'=\sigma`이다. 필요성: 두 결과 모두 유도 가능하므로 결정성이 둘을 같게 만든다. 충분성: 가드가 참이면 두 유도 모두 참 가지 $`c`를 쓴다. 가드가 거짓이면 모든 결과는 새 규칙에서든 조건에 의해서든 $`\sigma`이다. $`d`가 발산하는 곳에서는 새 규칙이 유일한 종료 결과를 주므로 추가로 따질 것이 없다.

_The Hitchhiker’s Guide to Logical Verification_ §9.4에서 귀납적 술어의 도입과 제거를 비교해 보라. 기계화된 증명을 읽을 때는 귀납 뒤에 어느 변수가 여전히 전칭 한정된 채 남는지 확인하라. Nipkow와 Klein은 자신들의 IMP에 대해 대응하는 결과를 _Concrete Semantics_ §7.2.5에서 증명한다. [Lean 강의 자료](https://github.com/lean-forward/logical_verification_2026/tree/460f6be0846eefc3d9441e4e48d75753fcfe1709) · [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf)

*더 읽을거리 · 제한된 실행.* 연료 한계를 받는 인터프리터는 주어진 높이까지 유도를 탐색하고, 완전한 트리를 만든 뒤에만 결과를 내놓는다. 한계를 늘리면 전에는 얻지 못한 결과가 드러날 수 있지만, 정리 3.7에 의해 더 큰 성공적 실행이 다른 상태를 보증하는 일은 결코 없다. 한계 안의 탐색이 실패했다는 사실에서 최종 상태가 없다고 추론하려면 성공하는 모든 트리가 한계 안에 들어가야 한다. 원래 명령의 크기만으로 정당화한 한계는, 반복 횟수가 입력에 달린 반복문에 대해서는 이를 보장하지 못한다.

# 출처와 형식화
%%%
tag := "ch03-notes"
number := false
%%%

실행 관계는 Xavier Leroy의 컴파일러 검증 강의에 나오는 큰걸음 규칙 여섯 개이며, `PLBook/IMP/Language.lean`에 Lean으로 옮겨져 있다([`aexp`](lean/Language.html#aexp), [`bexp`](lean/Language.html#bexp), [`com`](lean/Language.html#com), [`store`](lean/Language.html#store), [`aeval`](lean/Language.html#aeval), [`beval`](lean/Language.html#beval), [`cexec`](lean/Language.html#cexec)). Nipkow와 Klein은 자신들의 IMP에 대해 대응하는 정리를 _Concrete Semantics_ §7.2.5에서 증명한다. [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Concrete Semantics](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 3.3.* 자체 진술((2)는 2장 보조정리 2.6). Lean: [`skipInversion`](lean/Determinacy.html#skipInversion), [`sequenceExecution`](lean/Determinacy.html#sequenceExecution), [`ifInversion`](lean/Determinacy.html#ifInversion), [`whileInversion`](lean/Determinacy.html#whileInversion) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 3.4.* 자체 진술. Lean: [`assignmentResult`](lean/Determinacy.html#assignmentResult) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *보조정리 3.5.* 자체 진술. 종이 증명만(§3.3에서 높이에 대한 강한 귀납법으로 정당화하며, Lean에서는 [`cexec`](lean/Language.html#cexec)에 대한 귀납 원리로 내장되어 있다).
* *정리 3.7.* 자체 진술; CS 보조정리 7.9에 대응한다. Lean: [`deterministic`](lean/Determinacy.html#deterministic), 여기서 `induction first generalizing u`가 $`\sigma''`을 전칭 한정된 채로 유지한다 · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *따름정리 3.9.* 자체 진술. Lean: [`execPartialFunction`](lean/Determinacy.html#execPartialFunction) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *예 3.10.* 자체 진술. Lean: [`omegaNoRun`](lean/Determinacy.html#omegaNoRun) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
* *연습문제 3.4.* 자체 진술. Lean: [`whileExitGuard`](lean/Determinacy.html#whileExitGuard) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources).
