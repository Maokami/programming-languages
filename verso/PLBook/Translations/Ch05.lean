-- English SHA-256: c080b0c602089d051e46d9100a2f3acabea84b02be5a549633fdca138bf0c8b3
-- Terminology SHA-256: 3d5c3345231055c41aa1e9f5683e3e9e71d5d5b775e03b9cfed29b9bd17f23f2
import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "큰걸음 의미론과 작은걸음 의미론의 일치" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

> *지도 위치.* 1부 · 운영적 의미론. 이 장은 큰걸음 의미론([2–3장](chapter-02/index.html))과 작은걸음 의미론([4장](chapter-04/index.html))을 하나로 잇는다.
>
> *4장의 한계.* [4장](chapter-04/index.html)은 실행을 전이의 경로로 기술한다. 그러나 이 경로가 [2장](chapter-02/index.html)의 실행 트리가 예측하는 상태에서 정확히 끝난다는 보장은 아직 없다.
>
> *다음 장 연결.* 정리 5.8 덕분에 [6장](chapter-06/index.html)에서는 두 의미론 가운데 편한 쪽을 골라 쓸 수 있다. 이 장의 양방향 증명 패턴은 [9장](chapter-09/index.html)(표시적 대 운영적), 컴파일러 장들([14–16장](chapter-14/index.html), v2.0의 부록 A)에서 다시 쓰이며, 평가 문맥을 통해 CEK 기계(v2.0의 16장)로도 이어진다.

*Lean 4 검증:* 7개 정리 Lean으로 검사됨 (수록 7/7 항목) · [Paths.lean 모듈 보기](lean/Paths.html)

# 두 의미론의 일치를 왜 증명하는가
%%%
tag := "ch05-s1"
%%%

지금까지 IMP 명령의 동작을 두 가지 방식으로 정의했다. [2장(정의 2.3)](chapter-02/index.html#ch02-s2)은 명령과 초기 상태를 유한한 실행 트리를 통해 최종 상태와 연결한다($`\sigma\vdash c\Downarrow\sigma'`). [4장(정의 4.3)](chapter-04/index.html#ch04-s1)은 같은 실행을 구성의 경로 $`\langle c,\sigma\rangle\to\langle c_1,\sigma_1\rangle\to\cdots`로 기술한다. 두 규칙 집합은 모두 사람이 직접 적은 것이며, 정의만으로는 둘이 같은 언어를 기술한다고 보장할 수 없다. 순차 합성의 오른쪽 피연산자가 먼저 움직이도록 작은걸음 규칙을 잘못 적었다면 경로는 여전히 그럴듯해 보이겠지만 어떤 프로그램은 다른 상태에서 끝나게 된다. 의미론은 명세이다. 한 언어에 명세가 둘 있다면 서로 맞는지 확인해야 한다.

이 장의 정리가 바로 그 확인이다. $`\sigma`에서 시작한 명령이 $`\sigma'`로 가는 큰걸음 실행을 갖는 것은 $`\langle c,\sigma\rangle`에서 출발한 작은걸음 경로가 $`\langle\mathsf{skip},\sigma'\rangle`에 도달하는 것과 정확히 동치이다. 이 정리를 증명하고 나면 종료하는 실행에 관한 사실은 증명하기 쉬운 의미론에서 보이고 다른 의미론으로 옮길 수 있다. 큰걸음 트리는 실행 전체에 대한 귀납에 편리하다. 결정성([3장](chapter-03/index.html))과 Hoare 논리의 건전성([10–12장](chapter-10/index.html))은 트리 위에서 증명한다. 작은걸음 경로는 중간 상태가 중요할 때 편리하다. 비종료([4장](chapter-04/index.html)), 추상 기계(v2.0의 16장), 컴파일된 코드([14–16장](chapter-14/index.html), v2.0의 부록 A)가 그런 경우이다.

이 정리는 이 책의 상당 부분을 관통하는 패턴이 처음 나타나는 사례이기도 하다. [9장](chapter-09/index.html)에서는 명령의 표시적 의미가 큰걸음 실행과 일치함을 증명한다. [14–16장](chapter-14/index.html)(v2.0의 부록 A)에서는 컴파일러가 만든 기계 코드가 원시 프로그램의 모든 큰걸음 실행을 실현함을 증명한다. 매번 같은 동작에 대한 두 기술이 있고, 함의가 두 방향으로 있으며, 방향마다 서로 다른 대상에 대해 귀납한다. 이 장은 그 패턴을 익히기에 가장 단순한 곳이다. 양쪽이 모두 *운영적 의미론*에 속하고 모든 경우가 짧기 때문이다.

공학적 비유로 생각해 보자. 참조 인터프리터와 최적화된 구현은 흔히 차등 테스트로 비교한다. 그러나 차등 테스트는 유한한 개수의 프로그램만 검사한다. 일치 정리는 모든 프로그램에 대해 한꺼번에 같은 역할을 한다. 게다가 그 증명은 둘이 _왜_ 일치하는지까지 알려 준다. 두 방향의 증명을 보면 어떤 작은걸음 간선이 어떤 큰걸음 규칙에 대응하는지가 정확히 드러난다.

두 대상의 모양이 가장 크게 다른 곳은 순차 합성 $`c_1;c_2`이다. 트리에서는 피연산자마다 자식이 하나씩 있다. 경로에서는 $`c_1`이 실행되는 동안 $`c_2`가 잔여 명령 안에서 그대로 기다린다. 둘을 연결하려면 명령을 더 큰 명령의 _안에서_ 실행한다는 것이 무엇인지 정확히 설명해야 한다. §5.2에서 그 설명을 제공한다.

# 순차 합성 문맥: 왼쪽의 구멍
%%%
tag := "ch05-s2"
%%%

*정의 5.1 (순차 합성 문맥).* 명령 $`k`에 대해, 뒷부분이 $`k`인 *순차 합성 문맥*이란 왼쪽에 구멍이 뚫린 명령으로 $`\square;k`로 쓴다. 명령 $`c`를 이 문맥에 _끼우면_ $`(\square;k)[c]=c;k`를 얻는다. 여기서 $`k`는 임의의 명령이다.

순차 합성의 왼쪽 자리만 구멍이 되는 까닭은 순차 합성에서 움직일 수 있는 것이 왼쪽 피연산자뿐이기 때문이다. 표 5.A는 [4장](chapter-04/index.html#ch04-s1)의 작은걸음 규칙 각각이 문맥과 어떻게 상호작용하는지 보여 준다.

*표 5.A (작은걸음 규칙과 $`\square;k`의 상호작용).*

:::table +header
*
  * 구멍의 내용
  * $`\langle c;k,\sigma\rangle`에서 일어나는 일
  * 규칙 (정의 4.3)
*
  * $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`인 $`c\neq\mathsf{skip}`
  * 구멍 안에서 한 걸음이 일어나고 문맥 $`\square;k`는 그대로 남는다
  * 올리기 규칙
*
  * $`\mathsf{skip}`
  * 문맥이 사라진다: $`\langle\mathsf{skip};k,\sigma\rangle\to\langle k,\sigma\rangle`
  * skip 버리기 규칙
*
  * — (뒷부분 $`k`)
  * 구멍의 실행이 끝나기 전에는 결코 움직이지 않는다
  * 규칙 없음
:::

따라서 문맥 $`\square;k` 안에서 명령을 따라가면 다음 세 단계를 거친다.

$$`\langle c;k,\sigma\rangle \xrightarrow{\text{lifted step of }c} \langle c';k,\sigma'\rangle \xrightarrow{\text{more lifted steps}} \langle\mathsf{skip};k,\sigma_1\rangle \xrightarrow{\text{discard }\mathsf{skip}} \langle k,\sigma_1\rangle.`

문맥은 중첩될 수 있다. $`(a;c);d`에서 지금 실행 중인 명령 $`a`는 $`(\square;c);d`의 구멍에 놓여 있다.

*정의 5.2 (IMP의 평가 문맥).* *평가 문맥*은 $`E::=\square\mid E;k`로 생성되며, 끼우기는 $`\square[c]=c`, $`(E;k)[c]=E[c];k`로 정의한다.

*보조정리 5.3 (문맥 안의 걸음).* $`\langle c,\sigma\rangle\to\langle c',\sigma'\rangle`이면 모든 평가 문맥 $`E`에 대해 $`\langle E[c],\sigma\rangle\to\langle E[c'],\sigma'\rangle`이다.

*증명.* $`E`에 대한 구조적 귀납법.

1. $`E=\square`이면 주장은 가정 그 자체이다.
2. $`E=E_0;k`이면 귀납가정에서 $`\langle E_0[c],\sigma\rangle\to\langle E_0[c'],\sigma'\rangle`를 얻는다. 여기에 뒷부분이 $`k`인 올리기 규칙을 한 번 적용하면 $`E_0[c];k`의 걸음이 나온다. $`\square`

:::disclosure
Lean 4 형식화 · ectx, ectx.plug, stepInContext (Lean으로 검사됨)

```signature
theorem PLBook.IMP.stepInContext
    {c : PLBook.IMP.com} {s : PLBook.IMP.store} {c' : PLBook.IMP.com} {s' : PLBook.IMP.store}
    (E : PLBook.IMP.ectx) (h : PLBook.IMP.red (c, s) (c', s')) :
    PLBook.IMP.red (E.plug c, s) (E.plug c', s')
```

`ectx`가 $`E::=\square\mid E;k`와 `ectx.plug`를 모델링하며, `stepInContext`는 `E`에 대한 귀납으로 `.hole`에서는 `h`를 돌려주고 `.seqL`에서는 귀납가정을 `red_seq_step`으로 감싼다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#stepInContext)
:::

같은 아이디어가 2부의 뼈대가 된다. 값 호출 λ-항에 대해 평가 문맥 $`E::=\square\mid E\,t\mid v\,E`(v2.0의 16장)와 단 하나의 계산 규칙 $`E[(\lambda x.t)\,v]\to E[[x\mapsto v]t]`를 쓰며, CEK 기계는 이 $`E`를 명시적인 자료 구조인 연속으로 저장한다.

*표 5.B (IMP와 값 호출 λ-계산의 평가 문맥 비교).*

:::table +header
*
  * 관점
  * IMP (이 장)
  * 값 호출 λ-계산 (v2.0 16장)
*
  * 문맥
  * $`E::=\square\mid E;k`
  * $`E::=\square\mid E\,t\mid v\,E`
*
  * 구멍 속의 레덱스
  * 대입, $`\mathsf{skip};k`, 조건문, 루프
  * $`(\lambda x.t)\,v`
*
  * 실행이 끝난 구멍
  * $`\mathsf{skip}`
  * 값 $`v`
*
  * 기계의 관점
  * 실행을 기다리는 뒷부분들
  * CEK의 연속 K
:::

*예 5.4 (대입 하나 올리기).* $`\sigma_1=\sigma[x\mapsto2]`로 두고 뒷부분을 `y := x`로 고정한다($`x\neq y`). 대입 걸음 $`\langle x:=2,\sigma\rangle\to\langle\mathsf{skip},\sigma_1\rangle`을 올리면 $`\langle x:=2;\ y:=x,\sigma\rangle\to\langle\mathsf{skip};\ y:=x,\sigma_1\rangle`이 된다. 이 시점에서 `y`는 아직 옛 값을 가진다. 뒷부분의 전이는 하나도 쓰이지 않았기 때문이다. skip을 버린 뒤에야 `y := x`가 갱신된 `x`를 읽는다.

*정의 5.5 (경로 올리기).* 경로 $`\langle c_0,\sigma_0\rangle\to\cdots\to\langle c_n,\sigma_n\rangle`과 뒷부분 $`k`가 주어졌을 때, 이 경로의 *경로 올리기*는 구성의 열 $`\langle c_0;k,\sigma_0\rangle,\ldots,\langle c_n;k,\sigma_n\rangle`이다. 즉 모든 명령을 문맥 $`\square;k`에 넣고 상태는 그대로 둔다.

*보조정리 5.6 (올리기).* $`\langle c,\sigma\rangle\to^{n}\langle c',\sigma'\rangle`이면 $`\langle c;k,\sigma\rangle\to^{n}\langle c';k,\sigma'\rangle`이다.

*증명.* 모든 시작 구성에 대해 $`n`에 대한 귀납법으로 증명한다.

1. $`n=0`. 이때 $`c=c'`이고 $`\sigma=\sigma'`이므로 올린 두 끝점이 같다. 간선이 0개인 경로로 충분하다.
2. $`n=j+1`. 첫 간선 $`\langle c,\sigma\rangle\to\langle d,\tau\rangle`과 나머지 $`\langle d,\tau\rangle\to^{j}\langle c',\sigma'\rangle`로 나눈다.
3. 올리기 규칙으로 첫 간선을 $`\langle c;k,\sigma\rangle\to\langle d;k,\tau\rangle`로 바꾼다.
4. 새로운 시작점 $`\langle d,\tau\rangle`에서 귀납가정을 적용하면 $`\langle d;k,\tau\rangle\to^{j}\langle c';k,\sigma'\rangle`을 얻는다. 앞에 첫 간선을 붙이면 간선 $`j+1`개가 된다. $`\square`

:::disclosure
Lean 4 형식화 · liftLength (Lean으로 검사됨)

```signature
theorem PLBook.IMP.liftLength
    {n : Nat} {p q : PLBook.IMP.com × PLBook.IMP.store}
    (k : PLBook.IMP.com) (path : PLBook.IMP.PathOfLength PLBook.IMP.red n p q) :
    PLBook.IMP.PathOfLength PLBook.IMP.red n (PLBook.IMP.withSuffix k p) (PLBook.IMP.withSuffix k q)
```

`PathOfLength`에 대한 귀납으로 `.stop`은 `.stop`으로 보내고 각 간선을 `red_seq_step`으로 감싸 간선 수 `n`을 정확히 보존한다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#liftLength)
:::

$`c'=\mathsf{skip}`이면 올린 경로는 $`\langle k,\sigma'\rangle`이 _아니라_ $`\langle\mathsf{skip};k,\sigma'\rangle`에서 끝난다. 간선 하나, 곧 skip 버리기 규칙이 더 필요하다. 이를 빠뜨리면 끝점이 맞물리지 않는 경로 조각이 생긴다. 올리기는 경로 잇기와도 잘 맞는다. 경로를 $`\langle c'',\sigma''\rangle`에서 자르면 올린 두 조각은 $`\langle c'';k,\sigma''\rangle`에서 만나므로 걸음을 원하는 대로 묶어도 된다.

*보조정리 5.7 (경로의 순차 합성).* $`\langle c_1,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle`이고 $`\langle c_2,\sigma_1\rangle\to^*q`이면 $`\langle c_1;c_2,\sigma\rangle\to^*q`이다.

*증명.*

1. [4장 보조정리 4.7](chapter-04/index.html#ch04-s2)에 의해 첫 경로의 길이 $`i`가 존재한다.
2. 뒷부분을 $`c_2`로 두고 보조정리 5.6을 적용하면 $`\langle c_1;c_2,\sigma\rangle\to^{i}\langle\mathsf{skip};c_2,\sigma_1\rangle`이다.
3. skip 버리기 규칙에 의해 $`\langle\mathsf{skip};c_2,\sigma_1\rangle\to\langle c_2,\sigma_1\rangle`이며 이것이 둘째 경로의 시작이다.
4. 세 조각을 이으면(다시 [보조정리 4.7](chapter-04/index.html#ch04-s2)을 사용) 주장이 나온다. $`c_1=\mathsf{skip}`이면 $`i=0`이지만 이때도 3단계는 여전히 필요하다. $`\square`

:::disclosure
Lean 4 형식화 · sequencePath (Lean으로 검사됨)

```signature
theorem PLBook.IMP.sequencePath
    {a : PLBook.IMP.com} {s m : PLBook.IMP.store} {b : PLBook.IMP.com}
    {q : PLBook.IMP.com × PLBook.IMP.store}
    (left : PLBook.IMP.star PLBook.IMP.red (a, s) (.SKIP, m))
    (right : PLBook.IMP.star PLBook.IMP.red (b, m) q) :
    PLBook.IMP.star PLBook.IMP.red (.SEQ a b, s) q
```

`left`를 `finiteIffLength`로 변환해 `liftLength b`로 올린 뒤, `red_seq_done` 간선과 `right`를 이어 붙인다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#sequencePath)
:::

# 주정리와 증명 전략
%%%
tag := "ch05-s3"
%%%

*정리 5.8 (종료하는 실행에 대한 일치).* 모든 $`c,\sigma,\sigma'`에 대해

$$`\sigma\vdash c\Downarrow\sigma'\iff\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

:::disclosure
Lean 4 형식화 · terminatingEquivalence (Lean으로 검사됨)

```signature
theorem PLBook.IMP.terminatingEquivalence
    {s : PLBook.IMP.store} {c : PLBook.IMP.com} {t : PLBook.IMP.store} :
    PLBook.IMP.cexec s c t ↔ PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t)
```

정방향은 `cexec`에 대한 귀납(`pathFromExecution`, `sequencePath` 사용)으로, 역방향은 길이 있는 경로에 대한 귀납(`finiteIffLength`와 `.cexec_skip`에서 시작하는 `executionBeforePath`)으로 짝짓는다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#terminatingEquivalence)
:::

두 방향은 서로 다른 귀납으로 증명한다. 정방향에서는 트리가 주어지므로 유도에 대한 귀납법으로 경로를 조립한다. 역방향에서는 경로가 주어지므로 경로 길이에 대해 귀납하고, 끝에서부터 간선 하나씩 트리를 다시 세운다.

*표 5.C (정리 5.8 두 방향의 비교).*

:::table +header
*
  * 관점
  * 큰걸음 → 작은걸음 (§5.4)
  * 작은걸음 → 큰걸음 (§5.5)
*
  * 주어진 것
  * 유도 $`D:\sigma\vdash c\Downarrow\sigma'`
  * 경로 $`\langle c,\sigma\rangle\to^{n}\langle\mathsf{skip},\sigma'\rangle`
*
  * 귀납 대상
  * 유도 $`D` (유도에 대한 귀납법)
  * 경로 길이 $`n`
*
  * 귀납 성질
  * $`P(D)`: $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`
  * 끝점의 트리로부터 시작점의 트리 (보조정리 5.11)
*
  * 핵심 보조정리
  * 올리기 (5.6), 경로의 순차 합성 (5.7)
  * 한 걸음 앞의 실행 / 머리 확장 (5.10)
*
  * 순차 합성 경우
  * 왼쪽 경로를 올리고 skip을 버리고 오른쪽 경로를 붙인다
  * 순차 합성 트리를 역전하고 중간 상태에서 귀납가정을 적용한다
*
  * 필요한 일반화
  * 없음. 끝점은 $`D`에서 온다
  * 보조정리 5.10에서 최종 상태 $`\sigma'`를 양화한다
*
  * 만들어지는 것
  * 이어 붙여 만든 경로
  * 뒤쪽으로 늘려 가는 트리
:::

이 비대칭은 본질적이다. 트리에는 모든 순차 합성의 중간 상태가 이미 들어 있으므로 정방향 증명은 간선을 배열하기만 하면 된다. 경로에는 $`c_1`이 끝나고 $`c_2`가 시작되는 지점이 표시되어 있지 않다. 역방향 증명은 이미 다시 세운 트리를 역전하여 그 경계를 되찾는다.

# 실행 트리에서 경로로
%%%
tag := "ch05-s4"
%%%

$`D:\sigma\vdash c\Downarrow\sigma'`에 대해 $`P(D)\coloneqq\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`로 두자. 유도에 대한 귀납법([3장 보조정리 3.5](chapter-03/index.html#ch03-s1))으로 $`P(D)`를 증명하며, 경우는 [2장 정의 2.3](chapter-02/index.html#ch02-s2)의 규칙마다 하나씩이다.

1. _Skip._ $`c=\mathsf{skip}`, $`\sigma'=\sigma`. 간선이 0개인 경로를 택한다.
2. _대입._ $`c=(x:=e)`, $`\sigma'=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. 작은걸음 대입 규칙이 간선 하나를 준다.
3. _순차 합성._ $`c=c_1;c_2`이고 자식은 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`, $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`이다. 귀납가정 $`P(D_1)`과 $`P(D_2)`는 보조정리 5.7의 두 전제와 정확히 같다($`q=\langle\mathsf{skip},\sigma'\rangle`). 결과 경로는 $`\langle c_1;c_2,\sigma\rangle\to^{i}\langle\mathsf{skip};c_2,\sigma_1\rangle\to\langle c_2,\sigma_1\rangle\to^{j}\langle\mathsf{skip},\sigma'\rangle`이다.
4. _조건문._ 자식 유도는 $`B(b,\sigma)`가 고른 가지 $`k`를 $`\sigma`에서 $`\sigma'`까지 실행한다. 조건문 걸음 $`\langle\mathsf{if}\ldots,\sigma\rangle\to\langle k,\sigma\rangle` 뒤에 귀납가정의 경로를 붙이면 된다.
5. _루프, 가드가 거짓._ $`\sigma'=\sigma`. 루프 탈출 규칙이 $`\langle\mathsf{skip},\sigma\rangle`로 가는 간선 하나를 준다.
6. _루프, 가드가 참._ $`W=\mathsf{while}\ b\ \mathsf{do}\ a`로 쓰자. 자식은 $`D_a:\sigma\vdash a\Downarrow\sigma_1`와 $`D_W:\sigma_1\vdash W\Downarrow\sigma'`이다. 반복 규칙이 $`\langle W,\sigma\rangle\to\langle a;W,\sigma\rangle`을 주고, $`P(D_a)`와 $`P(D_W)`에 보조정리 5.7을 적용하면 $`\langle a;W,\sigma\rangle`에서 $`\langle\mathsf{skip},\sigma'\rangle`까지 이어진다.

6번 경우에서 $`W`가 다시 나타나지만 귀납은 정당하다. $`D_W`는 $`D`의 진부분 트리이므로 그 귀납가정을 쓸 수 있다. [3장](chapter-03/index.html#ch03-s1)에서 설명했듯이 $`c`에 대한 구조적 귀납법이었다면 여기서 막혔을 것이다. $`\square` (정방향)

*예 5.9 (루프, 정방향).* $`W`를 `while x < 1 do x := x + 1`, $`a`를 그 본체라 하고 $`\sigma(x)=0`, $`\sigma_1=\sigma[x\mapsto1]`로 두자. 큰걸음 트리의 뿌리에는 가드가 참인 규칙이 있고, 왼쪽 자식은 $`\sigma\vdash a\Downarrow\sigma_1`(대입), 오른쪽 자식은 $`\sigma_1\vdash W\Downarrow\sigma_1`(가드가 거짓인 탈출)이다. 위의 구성을 따르면 다음 경로를 얻는다.

$$`\langle W,\sigma\rangle\to\langle a;W,\sigma\rangle\to\langle\mathsf{skip};W,\sigma_1\rangle\to\langle W,\sigma_1\rangle\to\langle\mathsf{skip},\sigma_1\rangle.`

첫째 간선은 반복 규칙, 둘째는 왼쪽 자식을 $`\square;W`를 통해 올린 것, 셋째는 skip 버리기, 넷째는 오른쪽 자식이다.

# 경로에서 실행 트리로
%%%
tag := "ch05-s5"
%%%

경로는 간선의 목록이고 언제든 들여다볼 수 있는 것은 첫 간선이다. 첫 간선을 떼어 내면 더 짧은 경로가 남으므로 길이에 대한 귀납으로 첫 간선 _다음_의 구성 $`\langle d,\sigma_1\rangle`에 대한 트리를 얻는다. 이제 그 트리를 간선 하나만큼 뒤로 늘려야 한다. 이것이 머리 확장 보조정리이다.

*보조정리 5.10 (한 걸음 앞의 실행; 머리 확장).* $`\langle c,\sigma\rangle\to\langle d,\sigma_1\rangle`이고 $`\sigma_1\vdash d\Downarrow\sigma'`이면 $`\sigma\vdash c\Downarrow\sigma'`이다.

*증명 전략.* 걸음의 유도에 대한 귀납법을 쓴다. 전제로 걸음을 갖는 규칙은 올리기 규칙뿐이므로 귀납가정이 생기는 경우도 그 하나뿐이다. 최종 상태는 귀납 성질 안에서 양화해야 한다.

$$`H(\langle c,\sigma\rangle\to\langle d,\sigma_1\rangle)\coloneqq\forall\sigma'.\ (\sigma_1\vdash d\Downarrow\sigma')\Rightarrow(\sigma\vdash c\Downarrow\sigma').`

올리기 경우에는 귀납가정을 명령 전체의 최종 상태가 아니라 _중간_ 상태에서 적용하게 된다. [3장](chapter-03/index.html#ch03-s2) 결정성 증명에서 안쪽 양화사를 둔 것과 같은 수이다.

*증명.* 걸음을 고정하고 $`\sigma_1\vdash d\Downarrow\sigma'`를 가정한다. 작은걸음 규칙마다 경우가 하나씩 있다.

1. _대입._ $`c=(x:=e)`, $`d=\mathsf{skip}`, $`\sigma_1=\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`. $`\sigma_1\vdash\mathsf{skip}\Downarrow\sigma'`를 역전하면 $`\sigma'=\sigma_1`이고([보조정리 3.3(1)](chapter-03/index.html#ch03-inversion)), 큰걸음 대입 규칙에서 $`\sigma\vdash x:=e\Downarrow\sigma_1`을 얻는다. 귀납가정은 쓰지 않는다.
2. _skip 버리기._ $`c=\mathsf{skip};k`, $`d=k`, $`\sigma_1=\sigma`. $`\sigma\vdash k\Downarrow\sigma'`이 주어져 있고 skip 규칙에서 $`\sigma\vdash\mathsf{skip}\Downarrow\sigma`이다. 중간 상태를 $`\sigma`로 두고 순차 합성 규칙을 적용하면 $`\sigma\vdash\mathsf{skip};k\Downarrow\sigma'`이다. 귀납가정은 쓰지 않는다.
3. _올리기._ $`c=c_1;k`, $`d=c_1';k`이고 전제는 $`\langle c_1,\sigma\rangle\to\langle c_1',\sigma_1\rangle`, 귀납가정은 $`\forall\tau.\ (\sigma_1\vdash c_1'\Downarrow\tau)\Rightarrow(\sigma\vdash c_1\Downarrow\tau)`이다. $`\sigma_1\vdash c_1';k\Downarrow\sigma'`를 역전하면([보조정리 2.6](chapter-02/index.html#ch02-s3)) $`\sigma_1\vdash c_1'\Downarrow\sigma_2`이고 $`\sigma_2\vdash k\Downarrow\sigma'`인 $`\sigma_2`가 존재한다. $`\tau=\sigma_2`에서 귀납가정을 적용해 $`\sigma\vdash c_1\Downarrow\sigma_2`를 얻는다—*귀납가정을 쓰는 곳은 여기뿐이며 $`\sigma'`이 아니라 $`\sigma_2`에서 쓴다*. 순차 합성 규칙으로 이를 $`\sigma_2\vdash k\Downarrow\sigma'`와 이으면 $`\sigma\vdash c_1;k\Downarrow\sigma'`이다.
4. _조건문._ $`c=\mathsf{if}\ b\ \mathsf{then}\ c_1\ \mathsf{else}\ c_2`이고 $`d`는 $`B(b,\sigma)`가 고른 가지, $`\sigma_1=\sigma`이다. 고른 가지에 대해 $`\sigma\vdash d\Downarrow\sigma'`이 주어져 있으므로 같은 가드 값으로 큰걸음 조건문 규칙을 적용하면 $`\sigma\vdash c\Downarrow\sigma'`이다.
5. _루프 탈출._ $`c=W`, $`B(b,\sigma)=\mathsf{false}`, $`d=\mathsf{skip}`, $`\sigma_1=\sigma`. $`\sigma\vdash\mathsf{skip}\Downarrow\sigma'`를 역전하면 $`\sigma'=\sigma`이고, 거짓 가드로 큰걸음 탈출 규칙을 적용하면 $`\sigma\vdash W\Downarrow\sigma`이다.
6. _루프 반복._ $`c=W=\mathsf{while}\ b\ \mathsf{do}\ a`, $`B(b,\sigma)=\mathsf{true}`, $`d=a;W`, $`\sigma_1=\sigma`. $`\sigma\vdash a;W\Downarrow\sigma'`를 역전하면 $`\sigma\vdash a\Downarrow\sigma_2`이고 $`\sigma_2\vdash W\Downarrow\sigma'`인 $`\sigma_2`가 존재한다. 큰걸음 반복 규칙에 참인 가드(걸음에서 얻음)와 이 두 유도를 넣으면 $`\sigma\vdash W\Downarrow\sigma'`를 얻는다.

여섯 경우가 작은걸음 규칙을 모두 다룬다. $`\square`

:::disclosure
Lean 4 형식화 · executionBeforeStep (Lean으로 검사됨)

```signature
theorem PLBook.IMP.executionBeforeStep
    {p q : PLBook.IMP.com × PLBook.IMP.store} {t : PLBook.IMP.store}
    (edge : PLBook.IMP.red p q) (d : PLBook.IMP.cexec q.2 q.1 t) :
    PLBook.IMP.cexec p.2 p.1 t
```

`induction edge generalizing t`로 최종 저장소를 양화한 채 유지하여, `red_seq_step` 경우에서 `d`를 `cexec_seq left right`로 역전하고 중간 저장소에서 `ih`를 `left`에 적용한다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#executionBeforeStep)
:::

*보조정리 5.11 (경로 앞의 실행).* $`\langle c,\sigma\rangle\to^{n}\langle d,\tau\rangle`이고 $`\tau\vdash d\Downarrow\sigma'`이면 $`\sigma\vdash c\Downarrow\sigma'`이다.

*증명.* 모든 시작 구성에 대해 $`n`에 대한 귀납법으로 증명한다.

1. $`n=0`: 두 구성이 같으므로 주어진 트리를 그대로 돌려준다.
2. $`n=j+1`: $`\langle c,\sigma\rangle\to\langle d_1,\sigma_1\rangle`을 떼어 낸다. 길이 $`j`인 나머지 경로에 대한 귀납가정에서 $`\sigma_1\vdash d_1\Downarrow\sigma'`을 얻고 보조정리 5.10으로 이를 첫 간선만큼 늘린다. $`\square`

:::disclosure
Lean 4 형식화 · executionBeforePath (Lean으로 검사됨)

```signature
theorem PLBook.IMP.executionBeforePath
    {n : Nat} {p q : PLBook.IMP.com × PLBook.IMP.store} {t : PLBook.IMP.store}
    (path : PLBook.IMP.PathOfLength PLBook.IMP.red n p q) (d : PLBook.IMP.cexec q.2 q.1 t) :
    PLBook.IMP.cexec p.2 p.1 t
```

`path`에 대한 귀납으로 `.stop`에서는 `d`를 돌려주고 `.next edge _ ih`에서는 `executionBeforeStep`으로 `edge`를 앞에 붙인다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#executionBeforePath)
:::

*정리 5.8의 완성 (역방향).* $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이 주어지면 [4장 보조정리 4.7](chapter-04/index.html#ch04-s2)이 길이 $`n`을 준다. $`d=\mathsf{skip}`, $`\tau=\sigma'`로 두고 skip 규칙의 트리 $`\sigma'\vdash\mathsf{skip}\Downarrow\sigma'`와 함께 보조정리 5.11을 적용한다. $`\square`

*예 5.12 (루프, 역방향).* 예 5.9의 트리를 마지막 간선부터 첫 간선까지 거꾸로 다시 세운다.

1. $`\langle\mathsf{skip},\sigma_1\rangle`에서 skip 규칙이 $`\sigma_1\vdash\mathsf{skip}\Downarrow\sigma_1`을 준다.
2. 간선 4(탈출): 5번 경우가 $`\sigma_1\vdash W\Downarrow\sigma_1`을 준다.
3. 간선 3(skip 버리기): 2번 경우가 $`\sigma_1\vdash\mathsf{skip};W\Downarrow\sigma_1`을 준다.
4. 간선 2(올린 대입): 3번 경우. 3단계의 순차 합성 트리를 역전하면 중간 상태 $`\sigma_1`이 나온다(왼쪽이 skip이므로 이 값으로 정해진다). 1번 경우가 왼쪽 자식을 $`\sigma\vdash a\Downarrow\sigma_1`로 바꾼다. 결과는 $`\sigma\vdash a;W\Downarrow\sigma_1`이며 이제 _이전_ 상태에서 시작한다.
5. 간선 1(반복): 6번 경우가 뿌리 $`\sigma\vdash W\Downarrow\sigma_1`을 다시 세운다.

뒤로 한 걸음 갈 때마다 최종 상태 $`\sigma_1`은 그대로 두고 새 트리를 만든다. 대입이 바꾼 상태를 되돌릴 필요는 어디에도 없다. 보조정리 5.10을 공통의 최종 상태가 임의인 구성에 대해 진술한 이유가 여기에 있다.

# 끝점이 기록하는 것
%%%
tag := "ch05-s6"
%%%

정리 5.8은 종료하는 실행의 최종 상태가 같다는 것만 말해 준다. 표 5.D는 일치하는 것과 그렇지 않은 것을 구분한다.

*표 5.D (정리 5.8이 연결하는 것과 그렇지 않은 것).*

:::table +header
*
  * 관점
  * 큰걸음 트리
  * 작은걸음 경로
  * 정리 5.8로 연결되는가?
*
  * 종료하는 실행의 최종 상태
  * 트리의 뿌리
  * $`\mathsf{skip}`에서의 상태
  * 예
*
  * 크기 척도
  * 높이 ([2장 §2.4](chapter-02/index.html#ch02-s4))
  * 간선 수
  * 아니오
*
  * 중간 상태
  * 순차 합성·루프 경계에서만
  * 모든 구성
  * 아니오
*
  * 비종료
  * 트리가 전혀 없음
  * 무한 경로 ([4장](chapter-04/index.html#ch04-s3))
  * 이 정리로는 아님
:::

`x := 1; y := 2`의 경우 트리의 높이는 1이지만 경로의 간선은 3개이다(쓰기 둘, skip 처리 하나). 또한 이 정리는 트리가 없을 때 무한 경로를 만들어 주지 않는다. $`\Omega`에 대해서는 [4장](chapter-04/index.html#ch04-s3)에서 명시적인 증인을 제시했다.

끝점만으로 진술되는 사실은 옮겨 갈 수 있다.

*따름정리 5.13 (종료 결과의 유일성).* $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이고 $`\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma''\rangle`이면 $`\sigma'=\sigma''`이다.

*증명.*

1. 정리 5.8의 역방향에서 $`\sigma\vdash c\Downarrow\sigma'`과 $`\sigma\vdash c\Downarrow\sigma''`을 얻는다.
2. 결정성([3장 정리 3.7](chapter-03/index.html#ch03-s2))에 의해 $`\sigma'=\sigma''`이다. $`\square`

:::disclosure
Lean 4 형식화 · terminalUnique (Lean으로 검사됨)

```signature
theorem PLBook.IMP.terminalUnique
    {c : PLBook.IMP.com} {s t t' : PLBook.IMP.store}
    (h₁ : PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t))
    (h₂ : PLBook.IMP.star PLBook.IMP.red (c, s) (.SKIP, t')) : t = t'
```

종료하는 두 작은걸음 경로를 `terminatingEquivalence.mpr`로 큰걸음 유도로 바꾼 뒤 3장의 `deterministic`을 곧바로 적용한다. [Paths.lean에서 전체 증명 보기](lean/Paths.html#terminalUnique)
:::

이것만으로 첫 작은걸음이 유일하다는 결론이 나오지는 않는다. 다른 전이 체계라면 두 갈래로 나뉘었다가 같은 최종 상태에서 다시 만날 수도 있다. 한 걸음의 유일성은 별개의 사실이다([4장 보조정리 4.13](chapter-04/index.html#ch04-progress)).

*다리.* [6장](chapter-06/index.html)은 프로그램 동치를 최종 상태로 정의하며 정리 5.8 덕분에 어느 의미론으로든 논증할 수 있다. [9장](chapter-09/index.html)은 운영적 의미와 표시적 의미 사이에서 양방향 패턴을 되풀이한다. [14–16장](chapter-14/index.html)(v2.0의 부록 A)은 정방향 패턴(트리 → 기계 경로)을 쓰는데, 명령을 $`\square;k`에 넣듯 코드를 더 큰 프로그램 안에 배치한다. v2.0의 16장은 정의 5.2를 λ-항으로 일반화한다.

# 연습문제
%%%
tag := "ch05-s7"
number := false
%%%

*5.1.* 대입 두 개를 순차 합성한 명령의 작은걸음 수를 세어라. 대응하는 큰걸음 트리의 크기를 규칙 적용 횟수로 구하라.

*5.2.* 보조정리 5.10의 6번 경우에서 큰걸음 규칙에 필요한 세 전제를 상태와 함께 적고 각각이 어디서 오는지 밝혀라.

*5.3.* 어떤 올리기 보조정리가 $`\langle a,\sigma\rangle\to^{n}\langle\mathsf{skip},\sigma'\rangle`이면 $`\langle a;k,\sigma\rangle\to^{n}\langle k,\sigma'\rangle`이라고 주장한다. $`n=0`에서 반박하고 바르게 고쳐라.

*5.4.* $`c\neq\mathsf{skip}`인 모든 명령은 유일한 평가 문맥 $`E`(정의 5.2)와 유일한 _레덱스_ $`r`을 써서 $`E[r]`로 나타낼 수 있음을 보여라. 여기서 레덱스란 대입, $`\mathsf{skip};k` 꼴의 명령, 조건문, 루프 가운데 하나이다.

*5.5.* 보조정리 5.10을 증명할 때 귀납 전에 최종 상태 $`\sigma'`을 고정했다고 하자. 3번 경우의 어느 단계가 실패하는지 찾아라.

*심화 문제.* 두 전이 체계의 종료 경로를 _양방향으로_ 비교하라. 대입 전이를 새로운 잔여 명령 `pending(x,v)`를 거치는 두 전이로 바꾼다. 첫째 전이는 현재 상태에서 식을 평가해 그 값 `v`를 기록하고, 둘째 전이는 `v`를 쓴 뒤 skip으로 간다. 루프가 없는 원시 명령에 대해, $`\langle\mathsf{skip},\sigma'\rangle`로 가는 종료 경로가 옛 체계에 있는 것과 새 체계에 있는 것이 동치임을 증명하고 경로 길이의 변화를 계산하라. 프로그램에 적힌 대입이 아니라 경로를 따라 _실행된_ 대입의 수를 세라.

::::proofExercise
중간 상태가 $`\sigma_1`인 $`c_1;c_2`의 실행 트리가 주어졌을 때 그 작은걸음 경로를 구성하라(보조정리 5.7). 두 실행 사이의 skip 버리기 간선 바로 앞과 바로 뒤의 두 구성을 표시하라. 이 가운데 어느 것이 $`c_2` 경로의 시작 구성인가?

:::disclosure
힌트

보조정리 5.6을 써서 $`c_1`의 경로를 순차 합성 문맥 $`\square;c_2`를 통해 올려라. 올린 경로는 어디서 끝나는가?
:::

:::disclosure
전제

귀납가정이 경로 $`\langle c_1,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle`과 $`\langle c_2,\sigma_1\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`을 준다.
:::

:::disclosure
결론

올리기는 $`\langle\mathsf{skip};c_2,\sigma_1\rangle`에 이르고, skip 버리기 간선이 $`c_2` 경로의 시작 구성인 $`\langle c_2,\sigma_1\rangle`로 옮긴다. 두 구성 모두 $`\sigma_1`을 지니며 바뀌는 것은 명령뿐이다.
:::

:::disclosure
증명 개요

트리에서는 실행 유도에 대한 귀납법(정리 5.8 정방향)을 쓴다. skip에서 끝나는 경로에서는 보조정리 5.10과 보조정리 5.11을 써서 길이에 대한 귀납으로 끝에서부터 실행을 복원한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch05-s8"
number := false
%%%

*정의 · 10분.* 중간 상태 $`\sigma_1`이 표시된 순차 합성 트리 옆에 길이 $`i,j`인 두 유한 경로를 그리고 표 5.C를 훑어본다.

*공동 증명 · 30분.* 보조정리 5.6(올리기)을 간선 두 개짜리 경로와 일반 경로에 대해 증명한다. 발표자 외의 참여자가 보조정리 5.7을 조립하고 skip 버리기 간선을 표시하게 한다.

*증명 검토 · 20분.* 보조정리 5.10의 3번 경우(올리기)와 연습문제 5.5로 $`\sigma'`을 양화해야 하는 까닭을 확인한다. 보조정리 5.11의 길이 0 경우를 점검하고 따름정리 5.13을 진술한다.

*진행자 힌트.* 구성 하나에서 뒷부분을 손으로 가리고 왼쪽 걸음을 수행한 뒤 뒷부분을 다시 붙이게 한다. 올린 경로의 마지막 잔여 명령과 둘째 경로의 시작 구성을 비교하게 한다.

# 해답과 더 읽을거리
%%%
tag := "ch05-s9"
number := false
%%%

*5.1.* 대입 간선 둘과 skip 처리 하나로 간선은 셋이다. 트리에는 대입 규칙 둘과 순차 합성 규칙 하나가 있어 적용 횟수도 셋이다. `skip; skip`이라면 간선 하나로 충분하지만 트리의 규칙 적용은 여전히 셋이다.

*5.2.* $`B(b,\sigma)=\mathsf{true}`(걸음에서 얻음), $`\sigma\vdash a\Downarrow\sigma_2`와 $`\sigma_2\vdash W\Downarrow\sigma'`(둘 모두, 그리고 $`\sigma_2` 자체도 잔여 순차 합성의 역전에서 얻음).

*5.3.* $`a=\mathsf{skip}`, $`\sigma=\sigma'`으로 두자. 간선이 0개인 경로는 $`\mathsf{skip};k`를 그대로 두며 이는 $`k`가 아니다. 올바른 진술: 간선 $`n`개로 $`\langle\mathsf{skip};k,\sigma'\rangle`에 도달하거나 간선 $`n+1`개로 $`\langle k,\sigma'\rangle`에 도달한다.

*5.4.* 존재성은 구조적 귀납법으로 보인다. $`c_1;c_2`에서 $`c_1=\mathsf{skip}`이면 $`E=\square`, $`r=c`로 두고, 그렇지 않으면 $`c_1=E_1[r]`로 분해하고 $`E=E_1;c_2`로 둔다. 유일성: $`\mathsf{skip}`은 분해되지 않으므로 레덱스는 $`E\neq\square`인 $`E[r']` 꼴이 결코 아니다. 이 분해는 skip이 아닌 구성마다 걸음이 정확히 하나 있는 이유를 설명해 준다.

*5.5.* 3번 경우에서는 $`c_1'` 다음의 상태인 $`\sigma_2`에서 귀납가정이 필요하다. $`\sigma'`을 고정하면 귀납가정은 $`\sigma'`에서만 쓸 수 있는데, 이 상태는 $`c_1'`이 아니라 $`c_1';k`의 최종 상태이다.

*심화 문제.* 옛 체계→새 체계: 실행된 대입 간선은 올린 것까지 포함하여 모두 `pending`을 거치는 간선 둘로 바꾸고 둘을 같은 문맥을 통해 올린다. 뒷부분이 먼저 움직이게 하는 규칙이 없으므로 그 사이에 다른 것이 끼어들 수 없다. 새 체계→옛 체계: 도달 가능한 활성 `pending`은 모두 바로 앞의 평가 걸음에서 생겼고 다음에 반드시 쓰기를 해야 하므로 각 쌍을 하나로 합친다. 두 방향 모두에서 끝점이 일치한다. 옛 경로의 길이가 $`i`이고 실행된 대입이 $`j`개이면 새 경로의 길이는 $`i+j`이다. 선택되지 않은 가지의 대입은 0을 더한다.

*더 읽을거리 · 걸음 수 세기.* 정방향 구성은 트리 위의 비용을 정의한다. skip은 0, 대입은 1, 조건문은 1 + 가지, 순차 합성은 합 + 1, 탈출하는 루프는 1, 반복하는 루프는 1 + 본체 + 1 + 나머지이다. 유한한 부분 유도에 대해 재귀하므로 이 정의는 정초되어 있다.

*더 읽을거리 · 더 풍부한 관찰.* 대입이 값을 출력한다면 `skip`과 `x := x`는 상태로는 일치하지만 출력으로는 일치하지 않는다. 강화한 정리에는 출력을 함께 지니는 큰걸음 판단이 필요하다.

*더 읽을거리 · 문헌.* 일반적 방법으로서의 평가 문맥은 Felleisen과 Hieb의 제어와 상태의 구문적 이론에서 비롯하며 CEK 기계는 Felleisen과 Friedman에서 비롯한다. Nipkow와 Klein의 [_Concrete Semantics_](https://concrete-semantics.org/concrete-semantics.pdf) §7.3.1도 같은 끝점 동치를 증명한다.

# 출처와 형식화
%%%
tag := "ch05-notes"
number := false
%%%

Leroy는 이 IMP 규칙에 대해 두 함의를 증명하며 역방향의 핵심 단계가 보조정리 5.10이다. Nipkow와 Klein도 자신들의 전이 규칙에 대해 같은 끝점 동치를 증명한다. [원전과 증명 참고 자료](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3.1](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 5.3.* 자체 진술(정의 5.2 포함). Lean으로 검사됨([`ectx`](lean/Paths.html#ectx), [`ectx.plug`](lean/Paths.html#ectx.plug), [`stepInContext`](lean/Paths.html#stepInContext) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *보조정리 5.6.* 자체 진술. Lean으로 검사됨([`liftLength`](lean/Paths.html#liftLength) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *보조정리 5.7.* 자체 진술. Lean으로 검사됨([`sequencePath`](lean/Paths.html#sequencePath) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *정리 5.8.* 원전: Leroy의 IMP; CS 따름정리 7.16에 대응한다. Lean으로 검사됨([`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *보조정리 5.10.* 원전: Leroy의 IMP. Lean으로 검사됨([`executionBeforeStep`](lean/Paths.html#executionBeforeStep) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *보조정리 5.11.* 자체 진술. Lean으로 검사됨([`executionBeforePath`](lean/Paths.html#executionBeforePath) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
* *따름정리 5.13.* 자체 진술. Lean으로 검사됨([`terminalUnique`](lean/Paths.html#terminalUnique) · [IMP 카드 참고 자료](imp-card/index.html#imp-sources)).
