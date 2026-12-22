-- English SHA-256: 2d2fd08d1dd176a977209524a53cfe0536060be3396fdf0edcc5055e8b5163f3
-- Terminology SHA-256: 4a7f60cdb5bf721115e618f53f3181fcea436b6b20c35f3d79cf47cfb5f2f8d0
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "계산적 적절성 I — 진술과 형식 근사 관계" =>
%%%
tag := "ch35"
file := "chapter-35"
%%%

:::chapterGuide
*이 장에서.* 3부(논리 관계, 영역 이론, PCF)로, [34장](chapter-34/index.html)의 PCF 구문·평가·표시 의미론과 [33장](chapter-33/index.html)의 Scott 귀납 위에서 이어진다.

*이 장의 목표.* PCF의 계산적 적절성을 진술하고 건전성과 구별한 뒤, 그 증명 도구인 형식 근사 관계 $`d\lhd_T t`를 세운다. 이 관계는 [30–31장](chapter-30/index.html)에 이은 논리 관계 사다리의 셋째 단이다.

*이어지는 내용.* [36장](chapter-36/index.html)에서 $`\lhd_T`의 기본 정리를 증명해 적절성을 이끌어 내고, [37장](chapter-37/index.html)에서 적절성을 문맥 동치와 완전 추상화에 응용한다.
:::

*Lean 4* · 종이 증명만 (번호 붙은 결과 4개: 정리 35.2, 따름정리 35.3, 보조정리 35.8, 보조정리 35.9; [출처와 형식화](chapter-35/index.html#ch35-notes) 참조).

# 건전성과 적절성
%%%
tag := "ch35-s1"
%%%

## 동기: 평가를 약속하는 의미
%%%
tag := "ch35-s1-motivation"
%%%

34장에서는 항 $`K\,\overline{1}`을 평가하지 않고 그 의미를 계산해 수 0을 얻었다. 이와 별도로 $`K\,\overline{1}`이 수 항 $`\overline{0}`으로 평가됨도 찾았다. 의미를 알게 된 순간 그 평가는 이미 보장되어 있었을까? 컴파일러 엔지니어도 최적화기가 대수적 모형으로 코드를 재작성할 때마다 같은 질문을 마주한다. 모형이 “이 식은 0이다”라고 말하면, 실행 중인 프로그램이 실제로 0을 내야 하는가, 아니면 무한 루프에 빠질 수도 있는가? 이 장에서는 이 보장, 곧 *계산적 적절성*(computational adequacy)을 진술하고 그 증명 도구를 세운다.

34장의 카운트다운 프로그램을 떠올리자.

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\,(\mathsf{pred}\ x),\qquad K=\mathsf{fix}\ G.`

$`\overline{n}`으로 후속자가 $`n`번 붙은 수 항을 나타낸다. 곧 $`\overline{0}=0`이고 $`\overline{n+1}=\mathsf{succ}\ \overline{n}`이다. 타입 $`\mathsf{Nat}`의 값은 정확히 수 항들이고, 수 항은 자기 자신으로만 평가되며, $`\llbracket \overline{n}\rrbracket =n`이다.

## 직관: 근사로 $`\llbracket K\,\overline{1}\rrbracket` 계산하기
%%%
tag := "ch35-s1-intuition"
%%%

*예 35.1 ($`K`의 Kleene 근사열).* 34장에서는 $`\llbracket K\rrbracket`를 $`g_0=\bot`, $`g_{j+1}=\llbracket G\rrbracket (g_j)`로 주어지는 $`\llbracket \mathsf{Nat}\to\mathsf{Nat}\rrbracket` 안의 증가하는 열 $`g_0\sqsubseteq g_1\sqsubseteq\cdots`의 최소 상계로 계산했다. 구체적으로 다음과 같다(표 35.1).

*표 35.1 (카운트다운 $`K`의 Kleene 근사열).*

:::table +header
*
  * $`j`
  * $`g_j(0)`
  * $`g_j(1)`
  * $`g_j(2)`
  * $`g_j(\bot)`
*
  * 0
  * $`\bot`
  * $`\bot`
  * $`\bot`
  * $`\bot`
*
  * 1
  * 0
  * $`\bot`
  * $`\bot`
  * $`\bot`
*
  * 2
  * 0
  * 0
  * $`\bot`
  * $`\bot`
*
  * 3
  * 0
  * 0
  * 0
  * $`\bot`
:::

일반적으로 $`k<j`이면 $`g_j(k)=0`, $`k\ge j`이면 $`g_j(k)=\bot`이고, $`g_j(\bot)=\bot`이다. 따라서 $`\llbracket K\,\overline{1}\rrbracket =\llbracket K\rrbracket (1)=0`이다. 34장은 $`K\,\overline{1}\Downarrow\overline{0}`의 유도도 제시했다. B-Fix가 $`K`를 $`G\,K`로 펼치고, B-App이 $`x:=\overline{1}`로 본체를 평가하며, 조건식은 else 가지를 택하고, B-Fix와 B-App을 한 번 더 거쳐 $`0`을 돌려준다.

두 결과는 일치한다. 한쪽 방향의 일치는 모든 닫힌 항에서 성립한다.

*정리 34.11 (평가의 건전성), 재진술.* 모든 타입 $`T`, $`\vdash t:T`인 모든 닫힌 항 $`t`, 모든 값 $`v`에 대해, $`t\Downarrow v`이면 $`\llbracket t\rrbracket =\llbracket v\rrbracket`이다.

이는 [34장, 정리 34.11](chapter-34/index.html#ch34-s4)을 다시 적은 것이다(여기서 새 번호를 붙이지 않는다). 증명은 $`t\Downarrow v`의 유도에 대한 귀납법이다. 타입 $`\mathsf{Nat}`에서 건전성은 $`t\Downarrow\overline{n}`이면 $`\llbracket t\rrbracket =n`이라고 말한다. 유도가 알려지지 않은 항에 대해서는 아무것도 말하지 않는다. 반대 방향은 *기저 타입*(ground type) $`\mathsf{Nat}`과 $`\mathsf{Bool}`에서 성립한다. $`\llbracket \mathsf{Bool}\rrbracket`는 원소 $`\bot`, $`\mathrm{tt}`, $`\mathrm{ff}`로 이루어진 평탄 영역이며 $`\llbracket \mathsf{true}\rrbracket =\mathrm{tt}`, $`\llbracket \mathsf{false}\rrbracket =\mathrm{ff}`임을 상기하자.

## 진술
%%%
tag := "ch35-s1-statement"
%%%

*정리 35.2 (계산적 적절성).* $`t`를 닫힌 항이라 하자.

1. 모든 $`n\in\mathbb{N}`에 대해, $`\vdash t:\mathsf{Nat}`이고 $`\llbracket t\rrbracket =n`이면 $`t\Downarrow\overline{n}`이다.
2. $`\vdash t:\mathsf{Bool}`이고 $`\llbracket t\rrbracket =\mathrm{tt}`이면 $`t\Downarrow\mathsf{true}`이다. $`\vdash t:\mathsf{Bool}`이고 $`\llbracket t\rrbracket =\mathrm{ff}`이면 $`t\Downarrow\mathsf{false}`이다.

이는 Cambridge 강의 노트의 Theorem 31이다. 증명은 [36장](chapter-36/index.html) 전체를 차지한다.

*따름정리 35.3 (기저 타입에서의 일치).* $`\vdash t:\mathsf{Nat}`인 모든 닫힌 항 $`t`와 모든 $`n\in\mathbb{N}`에 대해, $`t\Downarrow\overline{n}`일 때, 그리고 오직 그 때에만 $`\llbracket t\rrbracket =n`이다. 또한 $`t`가 값을 갖지 않을 때, 그리고 오직 그 때에만 $`\llbracket t\rrbracket=\bot`이다.

*증명.*

1. ($`\Rightarrow`) $`t\Downarrow\overline{n}`이면 정리 34.11에서 $`\llbracket t\rrbracket=\llbracket\overline{n}\rrbracket=n`을 얻는다.
2. ($`\Leftarrow`) $`\llbracket t\rrbracket=n`이면 정리 35.2(1)에서 $`t\Downarrow\overline{n}`을 얻는다.
3. 둘째 주장: $`t\Downarrow v`이면 어떤 $`m`에 대해 $`v=\overline{m}`이고(정의 34.4에 의해 $`v`의 타입은 $`\mathsf{Nat}`이며, 타입 $`\mathsf{Nat}`의 닫힌 값은 수 항이다), 단계 1에서 $`\llbracket t\rrbracket=m\neq\bot`이다. 거꾸로 $`\llbracket t\rrbracket=m\neq\bot`이면 단계 2에서 값이 존재한다. 두 방향을 각각 대우로 바꾸면 주장을 얻는다. $`\square`

예 35.1에서는 $`\llbracket K\,\overline{1}\rrbracket =0`을 계산했다. 이 결과만으로도 $`K\,\overline{1}\Downarrow\overline{0}`의 유도가 있음을 알 수 있다.

## 건전성 대 적절성
%%%
tag := "ch35-s1-table"
%%%

*표 35.2 (건전성 대 계산적 적절성).*

:::table +header
*
  * 비교 축
  * 건전성 (정리 34.11)
  * 계산적 적절성 (정리 35.2)
*
  * 함의 방향
  * 실행 $`\Rightarrow` 의미: $`t\Downarrow v\Rightarrow\llbracket t\rrbracket=\llbracket v\rrbracket`
  * 의미 $`\Rightarrow` 실행: $`\llbracket t\rrbracket=n\Rightarrow t\Downarrow\overline{n}`
*
  * 다루는 타입
  * 모든 타입 $`T`
  * 기저 타입 $`\mathsf{Nat}`, $`\mathsf{Bool}`만
*
  * 배제하는 것
  * 모형과 어긋나는 값으로의 평가
  * 발산하는 항에 대해 모형이 확정된 답을 주장하는 것
*
  * 증명 기법
  * $`t\Downarrow v`의 유도에 대한 귀납법
  * 타입에 대한 재귀로 정의한 논리 관계 $`\lhd_T` + Scott 귀납 (33장)
*
  * B-Fix를 지워도 성립하는가?
  * 예 (예 35.4)
  * 아니오 (예 35.4)
*
  * 37장에서의 역할
  * 의미가 같은 항은 값에서 결코 어긋나지 않는다
  * 의미가 같은 항은 문맥 동치이다
:::

*예 35.4 (건전성에서 적절성이 나오지 않는다).* $`\Downarrow^{-}`를 B-Fix를 제외한 34장의 모든 평가 규칙으로 정의한 판단이라 하자. $`t\Downarrow^{-}v`의 모든 유도는 $`t\Downarrow v`의 유도이기도 하므로 정리 34.11은 $`\Downarrow^{-}`에 대해서도 성립한다. 그러나 $`\Downarrow^{-}`에 대해 적절성은 성립하지 않는다. $`K\,\overline{1}\Downarrow^{-}v`의 유도는 B-App으로 끝나야 하고, 그 첫 전제는 $`K=\mathsf{fix}\ G`를 평가한다. 이 항은 값이 아니고, 남은 규칙 중 결론에 고정점 항을 갖는 규칙은 없다. 따라서 $`\llbracket K\,\overline{1}\rrbracket =0`인데도 $`K\,\overline{1}`은 $`\Downarrow^{-}` 아래에서 값을 갖지 않는다. 그러므로 적절성의 증명은 B-Fix를 반드시 써야 하며, 36장은 고정점 경우에서 이를 쓴다.

## 항에 대한 귀납만으로는 부족한 이유
%%%
tag := "ch35-s1-why"
%%%

정리 35.2를 $`t`에 대한 구조적 귀납법으로 증명해 보자. $`\vdash t_1:\mathsf{Nat}\to\mathsf{Nat}`, $`\vdash t_2:\mathsf{Nat}`인 $`t=t_1\,t_2`를 잡고 $`\llbracket t\rrbracket =\llbracket t_1\rrbracket (\llbracket t_2\rrbracket )=n`이라 하자. 세 가지 장애물이 나타난다.

1. 정리는 기저 타입에 대해서만 말하므로 $`t_1`에 대한 귀납가정이 아예 없다.
2. $`t_2`에 대한 귀납가정은 아무것도 주지 않을 수 있다. $`\Omega=\mathsf{fix}\,(\lambda x{:}\mathsf{Nat}.\,x)`라 하자. 34장에서 $`\llbracket \Omega\rrbracket =\bot`이고 $`\Omega`가 값을 갖지 않음을 보였다. 그런데도 $`(\lambda x{:}\mathsf{Nat}.\,0)\,\Omega\Downarrow\overline{0}`이다.
3. B-App은 연산자의 본체에 $`t_2`를 치환한 항을 평가하는데, 그 항은 $`t`의 부분항이 아니다.

빠진 것은 함수 타입의 항이 적용될 때 어떻게 행동하는지 기술하는, _모든 타입에서의_ 명제다. 이는 [30장](chapter-30/index.html)의 상황과 정확히 같다. 거기서도 “모든 타입이 있는 항은 정규화된다”를 항에 대한 귀납으로 증명할 수 없었고, 해결책은 화살표 절이 관계된 인자들을 양화하는, 타입에 대한 재귀로 정의한 술어였다. §35.2에서 적절성을 위한 같은 꼴의 관계를 세운다.

# 형식 근사 관계
%%%
tag := "ch35-s2"
%%%

## 직관: 기저 타입에서는 약속, 화살표 타입에서는 시험
%%%
tag := "ch35-s2-intuition"
%%%

기호 양쪽에 무엇이 오는지 먼저 보자. $`\sqsubseteq`는 의미 영역의 두 원소에 담긴 정보를 비교한다. $`\lhd_T`는 왼쪽의 의미 원소와 오른쪽의 타입 $`T`인 닫힌 항을 잇는다. 다음 세 줄 중 어느 줄이 평가의 종료를 요구하는가?

* $`5\lhd_{\mathsf{Nat}}\overline{5}`
* $`\bot\lhd_{\mathsf{Nat}}\overline{5}`
* $`\bot\lhd_{\mathsf{Nat}}\Omega`

첫 줄만 종료를 요구한다. 왼쪽에 수가 있으면 오른쪽 항이 그 수에 해당하는 수 항으로 평가되어야 한다. 나머지 두 줄은 결과를 약속하지 않는다. 수 항은 평가가 끝나지만 발산하는 항은 끝나지 않는다.

기저 타입에서 영역의 원소는 평가에 대한 약속을 한다. 수 0은 $`K\,\overline{1}`의 의미이고 $`K\,\overline{1}\Downarrow\overline{0}`을 약속한다. 그 유도가 존재하므로 0은 $`K\,\overline{1}`을 형식적으로 근사한다고 말하겠다. 원소 $`\bot`은 아무것도 약속하지 않으므로, 의미가 5인 $`\overline{5}`를 포함해 타입 $`\mathsf{Nat}`의 모든 닫힌 항을 형식적으로 근사한다. 수 3은 $`\overline{5}`를 형식적으로 근사하지 않는다. $`\overline{5}`는 자기 자신으로만 평가되기 때문이다.

함수 타입에서 닫힌 항은 람다 추상으로 평가되며, 람다 추상은 적용되기 전까지 자기 결과에 대해 아무것도 드러내지 않는다. 그래서 의미 함수를 인자들 위에서 시험한다.

*예 35.5 (항등 함수는 시험을 통과한다).* $`i`를 $`\mathbb{N}_\bot=\llbracket \mathsf{Nat}\rrbracket` 위의 항등 함수라 하고 $`I=\lambda x{:}\mathsf{Nat}.\,x`라 하자. $`I`에는 타입 $`\mathsf{Nat}`의 닫힌 항 $`u`를, $`i`에는 $`u`를 형식적으로 근사하는 원소 $`d`를 준다. 이때 $`i(d)`가 $`I\,u`를 형식적으로 근사하기를 요구한다.

1. $`d=n`이면 $`u\Downarrow\overline{n}`이다. B-App에서 $`I\,u\Downarrow\overline{n}`을 얻는다. 첫 전제는 $`I\Downarrow I`이고 둘째 전제는 $`[x\mapsto u]x=u\Downarrow\overline{n}`이다. 따라서 $`i(n)=n`은 $`I\,u`를 형식적으로 근사한다.
2. $`d=\bot`이면 $`i(d)=\bot`이고, 이는 모든 항을 형식적으로 근사한다.

이런 모든 쌍 $`(d,u)`에 대해 시험이 성공한다.

## 정식 정의
%%%
tag := "ch35-s2-def"
%%%

*정의 35.6 (형식 근사 관계).* 각 타입 $`T`에 대해, 원소 $`d\in\llbracket T\rrbracket`와 $`\vdash t:T`인 닫힌 항 $`t` 사이의 관계 $`d\lhd_T t`를 $`T`에 대한 재귀로 정의한다.

$$`\begin{aligned}
d\lhd_{\mathsf{Nat}}t\ &\iff\ \forall n\in\mathbb{N},\ d=n\Rightarrow t\Downarrow\overline{n}\\
d\lhd_{\mathsf{Bool}}t\ &\iff\ \bigl(d=\mathrm{tt}\Rightarrow t\Downarrow\mathsf{true}\bigr)\ \wedge\ \bigl(d=\mathrm{ff}\Rightarrow t\Downarrow\mathsf{false}\bigr)\\
f\lhd_{T\to S}t\ &\iff\ \forall d\in\llbracket T\rrbracket ,\ \forall u\ \text{with}\ \vdash u:T,\ \ d\lhd_T u\Rightarrow f(d)\lhd_S t\,u
\end{aligned}`

$`d\lhd_T t`는 “$`d`가 $`t`를 형식적으로 근사한다”로 읽는다. $`d\lhd_T u`인 쌍 $`(d,u)`를 $`T`에서의 *관계된 쌍*(related pair)이라 한다. 화살표 절은 엄밀히 더 작은 타입 $`T`와 $`S`에서의 관계만 쓰므로 이 재귀는 정초되어 있다. 이는 Cambridge 강의 노트의 Definition 27이다.

이 정의가 있으면 정리 35.2는 36장에서 증명할 하나의 명제, 곧 모든 닫힌 타입이 있는 항 $`t`에 대해 $`\llbracket t\rrbracket\lhd_T t`에서 따라 나온다. $`\mathsf{Nat}`에서 $`d=\llbracket t\rrbracket`로 정의 35.6을 펼치면 문자 그대로 정리 35.2(1)이 된다.

## 논리 관계의 사다리
%%%
tag := "ch35-s2-ladder"
%%%

정의 35.6은 3부가 오르는 사다리의 셋째 단이다(표 35.3).

*표 35.3 (3부의 논리 관계 사다리).*

:::table +header
*
  * 장
  * 관계
  * 항수와 양쪽
  * 기저 절
  * 화살표 절
  * 목표 성질
*
  * 30
  * 환원 가능성 $`t\in R_T`
  * 단항: 항 하나
  * $`t`가 강정규화됨($`\mathrm{SN}`)
  * 환원 가능한 인자 $`\Rightarrow` 환원 가능한 적용
  * STLC의 강정규화
*
  * 31
  * $`d\mathrel{R_T} d'`
  * 이항: 의미 값 $`\times` 의미 값
  * $`X`에서는 표현 관계; $`\mathsf{Nat}`에서는 상등
  * 관계된 인자 쌍 $`\Rightarrow` 관계된 결과 쌍
  * 표현 독립성
*
  * 35
  * $`d\lhd_T t`
  * 이항, 영역 교차: 의미 원소 $`\times` 닫힌 항
  * $`d`의 확정된 답 $`\Rightarrow` $`t`가 그 답으로 평가된다
  * $`d\lhd_T u\Rightarrow f(d)\lhd_S t\,u`
  * 계산적 적절성
:::

세 관계는 §35.1에서 항에 대한 귀납을 좌절시킨 바로 그 꼴을 공유한다. 모두 타입에 대한 재귀로 정의되고, 화살표 절은 “관계된 입력은 관계된 출력을 낸다”고 말한다. 여기서 새로운 점은 양쪽이 서로 다른 세계에 산다는 것이다. 왼쪽은 영역의 원소이고 오른쪽은 구문이다. 이 비대칭 때문에 기저 절은 한 방향 함의가 되고(모형의 약속은 지켜져야 하지만 $`\bot`은 아무것도 약속하지 않는다), 최소 상계(33장) 같은 영역 이론의 사실이 증명에 들어온다.

## 모든 관계된 쌍에 대한 양화
%%%
tag := "ch35-s2-quant"
%%%

화살표 절은 $`(\bot,\overline{5})`처럼 왼쪽이 오른쪽의 의미가 아닌 쌍을 포함해 모든 관계된 쌍을 양화한다. 실패하는 쌍이 하나만 있어도 관계는 반증된다.

*예 35.7 (실패하는 함수).* $`c`를 값이 1인 $`\mathbb{N}_\bot` 위의 상수 함수라 하고, 관계된 쌍 $`(2,\overline{2})`를 잡자. $`c\lhd_{\mathsf{Nat}\to\mathsf{Nat}}I`의 화살표 절은 $`1\lhd_{\mathsf{Nat}}I\,\overline{2}`, 곧 $`I\,\overline{2}\Downarrow\overline{1}`을 요구한다. $`I\,\overline{2}\Downarrow v`의 유도는 B-App으로 끝나고 그 둘째 전제는 $`\overline{2}\Downarrow v`이므로 $`v=\overline{2}`이다. 따라서 $`c\lhd_{\mathsf{Nat}\to\mathsf{Nat}}I`는 성립하지 않는다. 반면 $`f\lhd_{T\to S}t`를 _증명_하려면 임의의 관계된 쌍을 다뤄야 한다.

# 닫힘 성질
%%%
tag := "ch35-s3"
%%%

## 두 평가 규칙
%%%
tag := "ch35-s3-rules"
%%%

34장 정의 34.4의 평가 규칙 가운데 둘을 이 절과 36장에서 쓴다. B-App은 연산자를 람다 추상으로 평가한 다음, 평가하지 않은 인자를 치환한 본체를 평가한다. B-Fix는 $`\mathsf{fix}\ t`를 한 번 펼친다.

$$`\frac{t_1\Downarrow\lambda x{:}T.\,t_0\qquad[x\mapsto t_2]t_0\Downarrow v}{t_1\,t_2\Downarrow v}\ (\text{B-App})\qquad\qquad\frac{t\,(\mathsf{fix}\ t)\Downarrow v}{\mathsf{fix}\ t\Downarrow v}\ (\text{B-Fix})`

적용과 고정점 항은 값이 아니다. 그러므로 결론에서 적용을 평가하는 규칙은 B-App뿐이고, 결론에서 고정점 항을 평가하는 규칙은 B-Fix뿐이다. 아래의 모든 역전 단계는 이 사실에 기댄다.

## 동기: 극한으로 넘어가기
%%%
tag := "ch35-s3-limit"
%%%

36장에서는 모든 $`j`에 대해 $`g_j\lhd_{\mathsf{Nat}\to\mathsf{Nat}}K`를 보인 뒤 $`\bigsqcup_j g_j=\llbracket K\rrbracket\lhd K`를 결론지어야 한다. 관계된 인자 쌍 하나, $`(1,\overline{1})`을 보자. 결과 $`g_0(1)=\bot`, $`g_1(1)=\bot`, $`g_2(1)=0`, $`g_3(1)=0`, …은 $`\mathbb{N}_\bot`에서 증가하는 열을 이룬다. 각각은 $`K\,\overline{1}`을 형식적으로 근사한다. $`\bot`은 모든 항을 근사하고, 0은 $`K\,\overline{1}\Downarrow\overline{0}`이므로 $`K\,\overline{1}`을 근사한다. 이들의 최소 상계는 0이며, 그것이 $`K\,\overline{1}`을 근사한다는 근거는 단계 2의 근거와 같다. 다음 보조정리는 단계들에서 극한으로 넘어가는 일이 언제나 가능함을 말한다.

*보조정리 35.8 (관계된 집합은 허용 집합이다).* 모든 타입 $`T`와 $`\vdash t:T`인 모든 닫힌 항 $`t`에 대해 다음이 성립한다.

* (a) $`\bot\lhd_T t`이다.
* (b) $`\llbracket T\rrbracket` 안의 모든 증가하는 열 $`d_0\sqsubseteq d_1\sqsubseteq\cdots`에 대해, 모든 $`j`에서 $`d_j\lhd_T t`이면 $`\bigsqcup_j d_j\lhd_T t`이다.

따라서 집합 $`\{d\in\llbracket T\rrbracket \mid d\lhd_T t\}`는 [33장](chapter-33/index.html)(정의 33.9)의 의미에서 허용 집합이다. 곧 $`\bot`을 포함하고, 그 안의 모든 증가하는 열의 최소 상계를 포함한다. (a)는 Cambridge 강의 노트의 Lemma 32, (b)는 Lemma 33이다.

*증명 전략.* 정의 35.6이 타입에 대해 재귀하므로 두 부분 모두 $`t`가 아니라 타입 $`T`에 대한 귀납법으로 증명한다. 기저 타입에서는 $`\mathbb{N}_\bot`과 $`\mathbb{B}_\bot`의 평탄성 때문에 $`\bot`이 아닌 극한은 이미 유한 단계에서 나타난다. 화살표 타입에서는 관계된 인자 쌍 하나를 고정하고 문제를 항 $`t\,u`와 함께 $`S`로 넘긴다. 가정을 $`t`가 아닌 _다른_ 항 $`t\,u`에서 쓰므로, 항은 귀납 성질 안에서 전칭 양화되어야 한다. 이는 [3장](chapter-03/index.html#ch03-s2)에서 최종 상태를 귀납 성질 안에서 양화한 것과 같은 일반화다.

*(a)의 증명.* $`A(T)\coloneqq\forall t,\ \vdash t:T\Rightarrow \bot\lhd_T t`로 두고 $`T`에 대한 귀납법을 쓴다.

1. _$`\mathsf{Nat}` 경우._ $`\bot`은 수가 아니므로 모든 $`n`에 대해 함의 $`\bot=n\Rightarrow t\Downarrow\overline{n}`의 전제가 거짓이다.
2. _$`\mathsf{Bool}` 경우._ $`\bot\neq\mathrm{tt}`이고 $`\bot\neq\mathrm{ff}`이므로 두 연언지가 모두 공허하게 성립한다.
3. _$`T\to S` 경우_, 귀납가정 $`A(S)`. $`\llbracket T\to S\rrbracket`의 최소 원소는 함수 $`\lambda d.\bot`이다(33장, 정리 33.6). $`T`에서의 관계된 쌍 $`(d,u)`를 고정하자. 그러면 $`(\lambda d.\bot)(d)=\bot`이고, $`A(S)`를 항 $`t\,u`(닫혀 있고 타입이 $`S`)에 적용하면 $`\bot\lhd_S t\,u`를 얻는다. $`\square`

*(b)의 증명.* 모든 타입 $`T`에 대해 $`T`에 대한 귀납법으로 $`Q(T)`를 증명한다.

$$`Q(T)\coloneqq\forall t,\ \forall(d_j)_j,\ \bigl(\forall j,\ d_j\lhd_T t\bigr)\Rightarrow\bigsqcup_j d_j\lhd_T t,`

여기서 $`t`는 타입 $`T`의 닫힌 항 전체를, $`(d_j)_j`는 $`\llbracket T\rrbracket` 안의 증가하는 열 전체를 범위로 한다.

*$`\mathsf{Nat}` 경우.* 모든 $`j`에 대해 $`d_j\lhd_{\mathsf{Nat}}t`라 하고 $`d=\bigsqcup_j d_j`라 하자.

1. $`\mathsf{Nat}`에서의 정의 35.6에 따라 $`n\in\mathbb{N}`을 고정하고 $`d=n`이라 가정한다. $`t\Downarrow\overline{n}`을 보여야 한다.
2. 어떤 $`d_k`는 수다. 그렇지 않으면 모든 $`d_j`가 $`\bot`이므로 $`\bot`이 열의 상계가 되고 $`d=\bot\neq n`이 된다.
3. $`d_k=m`이라 하자. $`j\ge k`이면 $`m=d_k\sqsubseteq d_j`이고, 평탄 영역에서 수 $`m` 위에 있는 원소는 $`m` 자신뿐이므로 $`d_j=m`이다. $`j<k`이면 $`d_j\sqsubseteq d_k=m`이다. 따라서 $`m`은 상계이고, 모든 상계는 $`d_k=m` 위에 있다. 그러므로 $`d=m`이고, $`m=n`, $`d_k=n`이다.
4. 이 $`n`으로 가정 $`d_k\lhd_{\mathsf{Nat}}t`를 적용하면 $`t\Downarrow\overline{n}`을 얻는다.

*$`\mathsf{Bool}` 경우.* $`n` 대신 $`\mathrm{tt}`와 $`\mathrm{ff}`를 써서 $`\mathsf{Nat}`과 같이 한다(연습문제 35.1).

*$`T\to S` 경우.* 사용하는 귀납가정은 다음과 같다.

$$`Q(S):\quad\forall t'',\ \forall(e_j)_j,\ \bigl(\forall j,\ e_j\lhd_S t''\bigr)\Rightarrow\bigsqcup_j e_j\lhd_S t''.`

$`f_0\sqsubseteq f_1\sqsubseteq\cdots`를 $`\llbracket T\to S\rrbracket`에서 증가하는 열로서 모든 $`j`에 대해 $`f_j\lhd_{T\to S}t`인 것이라 하고, $`f=\bigsqcup_j f_j`라 하자.

1. $`T\to S`에서의 정의 35.6에 따라 $`d\in\llbracket T\rrbracket`와 $`d\lhd_T u`인 타입 $`T`의 닫힌 항 $`u`를 고정한다. $`f(d)\lhd_S t\,u`를 보여야 한다.
2. 각 $`j`에 대해 $`f_j\lhd_{T\to S}t`의 화살표 절을 $`(d,u)`에 적용하면 $`f_j(d)\lhd_S t\,u`를 얻는다.
3. 점별로 $`f_j\sqsubseteq f_{j+1}`이므로 $`f_j(d)\sqsubseteq f_{j+1}(d)`이다. 따라서 $`(f_j(d))_j`는 $`\llbracket S\rrbracket`에서 증가하는 열이다.
4. $`t''=t\,u`, $`e_j=f_j(d)`로 $`Q(S)`를 적용한다. 그 전제는 단계 2가 공급한다. 그러면 $`\bigsqcup_j f_j(d)\lhd_S t\,u`를 얻는다.
5. 연속 함수의 증가하는 열의 최소 상계는 점별로 계산되므로(33장, 정리 33.6) $`f(d)=\bigsqcup_j f_j(d)`이다. 따라서 $`f(d)\lhd_S t\,u`이다.

$`(d,u)`는 임의의 관계된 쌍이었으므로 $`f\lhd_{T\to S}t`이다. $`\square`

단계 4에서 의미 쪽은 열을 따라 움직이지만 항 $`t\,u`는 고정되어 있다. 단일 항 $`t`에 대해서만 진술한 가정은 $`t\,u`에 적용되지 않는다.

## 평가에 대한 닫힘
%%%
tag := "ch35-s3-eval"
%%%

B-Fix에 따라 $`G\,K`의 모든 값은 $`K`의 값이다. $`G\,(\mathsf{fix}\ G)\Downarrow v`의 유도의 뿌리에 B-Fix를 덧붙이면 $`K\Downarrow v`의 유도가 된다. 그러므로 $`K`는 $`G\,K`가 지키는 모든 약속을 지킨다. 다음 보조정리는 이 관찰을 관계에 대한 명제로 바꾼다.

*보조정리 35.9 (평가에 대한 닫힘).* $`T`를 타입, $`t,t'`를 타입 $`T`의 닫힌 항이라 하자. 모든 값 $`v`에 대해 $`t\Downarrow v`이면 $`t'\Downarrow v`라면, 모든 $`d\in\llbracket T\rrbracket`에 대해 $`d\lhd_T t`이면 $`d\lhd_T t'`이다.

이는 Cambridge 강의 노트의 Lemma 35이다. 예제에 적용하면, $`G\,K`를 형식적으로 근사하는 모든 원소는 $`K`도 형식적으로 근사한다.

*증명 전략.* $`T`에 대한 귀납법을 쓴다. 기저 경우는 정의에서 바로 나온다. 화살표 경우에는 가정을 $`t,t'`에서 $`t\,u,t'\,u`로 옮겨야 하는데, B-App에 대한 역전이 이를 해낸다. 여기서도 두 항 모두 성질 안에서 양화한다.

*증명.* 다음 성질로 $`T`에 대한 귀납법을 쓴다.

$$`E(T)\coloneqq\forall t,\ \forall t',\ \bigl(\forall v,\ t\Downarrow v\Rightarrow t'\Downarrow v\bigr)\Rightarrow\forall d,\ \bigl(d\lhd_T t\Rightarrow d\lhd_T t'\bigr).`

1. _$`\mathsf{Nat}` 경우._ $`d\lhd_{\mathsf{Nat}}t`이고 $`d=n`이라 가정하자. 그러면 $`t\Downarrow\overline{n}`이므로, $`v=\overline{n}`으로 가정을 쓰면 $`t'\Downarrow\overline{n}`이다.
2. _$`\mathsf{Bool}` 경우._ $`\mathsf{true}`와 $`\mathsf{false}`에 대해 같다.
3. _$`T\to S` 경우_, 귀납가정 $`E(S)`. $`t`의 모든 값이 $`t'`의 값이고 $`f\lhd_{T\to S}t`라 가정하자. $`T`에서의 관계된 쌍 $`(d,u)`를 고정한다.
4. 화살표 절에서 $`f(d)\lhd_S t\,u`를 얻는다.
5. $`t\,u`의 모든 값은 $`t'\,u`의 값이다. $`t\,u\Downarrow v`의 유도는 B-App(적용에 대한 유일한 규칙)으로 끝나며 전제는 $`t\Downarrow\lambda x{:}T.\,t_0`과 $`[x\mapsto u]t_0\Downarrow v`이다. 가정이 첫 전제를 $`t'\Downarrow\lambda x{:}T.\,t_0`으로 바꾸고, B-App에서 $`t'\,u\Downarrow v`를 얻는다.
6. 단계 5와 함께 $`E(S)`를 $`t\,u`와 $`t'\,u`에 적용하면 단계 4가 $`f(d)\lhd_S t'\,u`로 바뀐다.
7. $`(d,u)`는 임의였으므로 $`f\lhd_{T\to S}t'`이다. $`\square`

# 범위, 반례, 다리
%%%
tag := "ch35-s3b"
%%%

이 결과들이 말하지 _않는_ 것:

* *적절성은 기저 타입에서만 성립한다.* 의미가 같은 타입 $`\mathsf{Nat}\to\mathsf{Nat}`의 두 닫힌 항이 구문상 같은 람다 추상으로 평가될 필요는 없다. $`\lambda x{:}\mathsf{Nat}.\,x`와 $`\lambda x{:}\mathsf{Nat}.\,\mathsf{pred}\,(\mathsf{succ}\,x)`는 같은 함수를 나타내지만 서로 다른 값이다. 적절성은 함수의 정규형이 아니라 관찰 가능한 답에 관한 것이다.
* *역이 아니다(보조정리 35.9).* 이 보조정리는 $`t'`가 $`t`의 값을 _적어도_ 모두 가질 때에만 $`\lhd`를 $`t`에서 $`t'`로 옮긴다. 어떤 원소로 관계된 $`t`와 $`t'`가 같은 값을 갖는다고 말하지 않는다. $`\bot\lhd\Omega`이고 $`\bot\lhd\overline{5}`이다.
* *람다 추상을 돌려주는 것만으로는 부족하다.* 연습문제 35.2는 람다 추상으로 평가되지만 비슷해 보이는 람다 추상의 의미로는 근사되지 않는 항을 보여 준다. 화살표 절은 치환 뒤의 본체를 검사한다.
* *이 관계는 $`\llbracket\cdot\rrbracket`의 그래프가 아니다.* 한 항을 근사하는 원소는 여럿이며(연습문제 35.3), 화살표 절은 $`(\bot,\overline{5})` 같은 쌍에 대해서도 성립해야 한다.

*36장으로 가는 다리.* 이제 관계를 손에 넣었고, 그 관계가 허용 집합을 이루며(보조정리 35.8) 평가를 따라 옮겨짐(보조정리 35.9)을 안다. 남은 것은 _기본 정리_이다. 곧 관계된 치환으로 닫은 모든 타입이 있는 항은 자기 의미로 근사된다. [36장](chapter-36/index.html)은 이를 타입 유도에 대한 귀납법으로 증명한다. $`\mathsf{fix}` 경우에서는 보조정리 35.8의 허용 집합 위에서 Scott 귀납을 쓰고, 보조정리 35.9를 거쳐 B-Fix를 쓴다. B-Fix는 바로 예 35.4에서 지웠을 때 적절성을 무너뜨린 규칙이다.

# 연습문제
%%%
tag := "ch35-s4"
number := false
%%%

*35.1.* 보조정리 35.8(b)의 $`\mathsf{Bool}` 경우를 $`\mathsf{Nat}` 경우의 방식으로 적어라.

*35.2.* $`c_0`을 값이 0인 $`\mathbb{N}_\bot` 위의 상수 함수, $`\Omega=\mathsf{fix}\,(\lambda x{:}\mathsf{Nat}.\,x)`라 하자. 닫힌 항 $`\lambda x{:}\mathsf{Nat}.\,\Omega`는 자기 자신으로 평가된다. $`c_0\lhd_{\mathsf{Nat}\to\mathsf{Nat}}\lambda x{:}\mathsf{Nat}.\,\Omega`가 성립하지 않음을 보여라. 항이 람다 추상으로 평가된다는 사실만으로는 화살표 절을 확립할 수 없는 이유를 설명하라.

*35.3.* $`t=\overline{3}`, $`t=\Omega`, $`t=(\lambda x{:}\mathsf{Nat}.\,x)\,\overline{3}` 각각에 대해 $`\{d\in\mathbb{N}_\bot\mid d\lhd_{\mathsf{Nat}}t\}`를 구하라. 첫째와 셋째 집합이 같은 이유를 보조정리 35.9로 설명하라.

*35.4.* 예 35.4의 판단 $`\Downarrow^{-}`에 대해 표 35.2의 열을 적어라. 어느 칸이 바뀌는가?

*심화 문제 (아래로 닫힘).* 타입 $`T`의 닫힌 항 $`t`를 고정하자. $`d\lhd_T t`이고 $`d'\sqsubseteq d`이면 $`d'\lhd_T t`임을 보여라. 화살표 경우에서 아래로 내려갈 때 어느 항이 고정되는지 말하라. 이어서 $`\llbracket K\rrbracket\lhd_{\mathsf{Nat}\to\mathsf{Nat}}K`이면, $`g_j`가 $`K`의 의미가 아닌데도 모든 $`j`에 대해 $`g_j\lhd_{\mathsf{Nat}\to\mathsf{Nat}}K`임을 보여라.

::::proofExercise
$`\mathsf{Nat}`과 화살표 타입 $`T\to S`에 대해 보조정리 35.8(b)를 증명하라. 화살표 경우에서 공역에 대한 결과를 적용하기 전에 무엇을 고정해야 하는가?

:::disclosure
증명 개요

$`Q(T)\coloneqq\forall t,\ \forall(d_j)_j,\ (\forall j,\ d_j\lhd_T t)\Rightarrow\bigsqcup_j d_j\lhd_T t`로 두고 타입 $`T`에 대한 귀납법을 쓴다. $`\mathsf{Nat}`에서는 극한에 있는 수가 이미 유한 단계에서 나타난다. $`T\to S`에서는 관계된 인자 쌍 $`(d,u)`를 고정하고, 모든 단계에서 같은 항 $`t\,u`에 $`Q(S)`를 적용한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch35-s5"
number := false
%%%

*정의 · 10분.* 표 35.2를 써서 $`K\,\overline{1}`에 대한 건전성과 적절성을 나란히 놓고, 각각이 어느 방향을 주는지 말한다. 정의 35.6의 세 절을 적고, 표 35.3(30·31·35장) 위에 놓은 뒤 예 35.5를 확인한다.

*공동 증명 · 30분.* 보조정리 35.8(b)를 증명한다. $`t`에 대한 양화사를 포함해 $`Q(T)`를 적는다. $`\mathsf{Nat}` 경우를 한다. 이어서 화살표 경우: 한 사람이 관계된 쌍을 고정하고, 다른 사람이 모든 단계에서 화살표 절을 적용하며, 셋째 사람이 $`t\,u`에 $`Q(S)`를 적용하고 점별 최소 상계를 쓴다. 이 두 경우가 칠판에서 증명할 핵심이고, 보조정리 35.8(a)와 $`\mathsf{Bool}` 경우는 독학으로 읽는다.

*증명 검토 · 20분.* $`c\lhd I`를 반증한다(예 35.7). 보조정리 35.9의 화살표 경우를 증명한다. 연습문제 35.2로 람다 추상을 돌려주는 것만으로는 왜 부족한지 본다. 예 35.4를 떠올려 B-Fix가 왜 중요한지 확인한다.

*진행자 힌트.* 화살표 경우에서 항 $`t\,u`는 모든 단계에서 같다. 움직이는 것은 의미 쪽뿐이다.

# 해답과 더 읽을거리
%%%
tag := "ch35-s6"
number := false
%%%

*35.1.* 모든 $`j`에 대해 $`d_j\lhd_{\mathsf{Bool}}t`라 하고 $`d=\bigsqcup_j d_j`라 하자. $`d=\mathrm{tt}`라 가정한다. 단계 2와 같이 어떤 $`d_k\neq\bot`이다. 단계 3과 같이 $`j\ge k`이면 $`d_j=d_k`이고 $`d=d_k`이다. 따라서 $`d_k=\mathrm{tt}`이고, $`d_k\lhd_{\mathsf{Bool}}t`에서 $`t\Downarrow\mathsf{true}`를 얻는다. $`d=\mathrm{ff}`인 경우도 같다.

*35.2.* $`\overline{0}\Downarrow\overline{0}`이므로 쌍 $`(0,\overline{0})`은 관계된 쌍이다. $`c_0(0)=0`이므로 화살표 절은 $`(\lambda x{:}\mathsf{Nat}.\,\Omega)\,\overline{0}\Downarrow\overline{0}`을 요구한다. 그 유도는 B-App으로 끝나고 둘째 전제는 $`[x\mapsto\overline{0}]\Omega=\Omega\Downarrow\overline{0}`이지만, $`\Omega`는 값을 갖지 않는다. 람다 추상이 자기 자신으로 평가된다는 사실은 B-App의 첫 전제일 뿐이고, 화살표 절은 둘째 전제를 제약한다. $`\lambda x{:}\mathsf{Nat}.\,0`과 $`\lambda x{:}\mathsf{Nat}.\,\Omega`는 둘 다 값이며, $`c_0`은 앞의 것의 의미다.

*35.3.* 집합은 각각 $`\{\bot,3\}`, $`\{\bot\}`, $`\{\bot,3\}`이다. $`\overline{3}`은 자기 자신으로만 평가되고 $`\Omega`는 값을 갖지 않는다. $`(\lambda x{:}\mathsf{Nat}.\,x)\,\overline{3}\Downarrow v`의 유도는 둘째 전제가 $`\overline{3}\Downarrow v`인 B-App으로 끝난다. 따라서 첫째와 셋째 항은 같은 값을 가지며, 보조정리 35.9를 양방향으로 적용하면 두 집합이 같다.

*35.4.* 건전성은 모든 타입에서 “예”로 남는다. $`\mathsf{Nat}`에서의 적절성은 거짓이 된다($`K\,\overline{1}`). 적절성의 증명 기법 행은 B-Fix를 더 이상 쓸 수 없는 $`\mathsf{fix}` 경우에서 무너진다.

*심화 문제.* 항을 안에서 양화한 채 $`T`에 대한 귀납법을 쓴다. 기저 타입에서는 $`d'=\bot`이면 보조정리 35.8(a)를 쓰고, 그렇지 않으면 평탄성 때문에 $`d'=d`이다. $`T\to S`에서는 $`f'\sqsubseteq f`이고 $`f\lhd t`라 하자. 관계된 $`(d,u)`를 고정한다. 그러면 $`f(d)\lhd_S t\,u`이고 점별로 $`f'(d)\sqsubseteq f(d)`이다. 같은 항 $`t\,u`에 대한 $`S`에서의 귀납가정에서 $`f'(d)\lhd_S t\,u`를 얻는다. $`K`의 경우: 각 $`g_j\sqsubseteq\llbracket K\rrbracket`이므로 $`g_j\lhd K`이다. $`j=1`이면 $`g_1(1)=\bot`인 반면 $`\llbracket K\rrbracket(1)=0`이다.

*더 읽을거리.* PCF의 적절성 정리는 Plotkin, “LCF considered as a programming language”, _Theoretical Computer Science_ 5 (1977)에서 비롯한다. Cambridge 강의 노트의 Definition 27과 Lemma 32, 33, 35를 §§35.2–35.3과 함께 읽어라.

# 출처와 형식화
%%%
tag := "ch35-notes"
number := false
%%%

Cambridge _Denotational Semantics_ 강의 노트 2025–26년판(2024년 12월 5일 판). [Cambridge 강의 노트](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *정리 34.11 (재진술).* [34장 출처](chapter-34/index.html#ch34-notes) 참조. 종이 증명만 ([§34.4](chapter-34/index.html#ch34-s4)).
* *정리 35.2 (계산적 적절성).* 원전: Cambridge 강의 노트, Theorem 31. 종이 증명만 ([36장, §36.6](chapter-36/index.html#ch36-s5)에서 증명).
* *따름정리 35.3 (기저 타입에서의 일치).* 정리 34.11과 정리 35.2를 결합한다. 종이 증명만 ([§35.1](chapter-35/index.html#ch35-s1)).
* *정의 35.6 (형식 근사 관계).* 원전: Cambridge 강의 노트, Definition 27.
* *보조정리 35.8 (관계된 집합은 허용 집합이다).* 원전: Cambridge 강의 노트, Lemma 32 (a)와 Lemma 33 (b). 종이 증명만 ([§35.3](chapter-35/index.html#ch35-s3)).
* *보조정리 35.9 (평가에 대한 닫힘).* 원전: Cambridge 강의 노트, Lemma 35. 종이 증명만 ([§35.3](chapter-35/index.html#ch35-s3)).

이 장을 다루는 Lean 모듈은 아직 없으며, 번호 붙은 결과 네 개는 모두 종이로 증명한다.
