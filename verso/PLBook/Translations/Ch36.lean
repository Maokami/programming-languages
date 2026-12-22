-- English SHA-256: ffe0708e37b1f199f863ac6b649e325f3f6fca218dc69f9974490530b1401647
-- Terminology SHA-256: a8e3d4eebaca01601ce04b6cf9abc3bb465a11c0d518a2af578765327bebf3f5
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "계산적 적절성 II — 기본 정리와 적절성 증명" =>
%%%
tag := "ch36"
file := "chapter-36"
%%%

:::chapterGuide
*이 장에서.* 3부(논리 관계, 영역 이론, PCF)로, 계산적 적절성을 진술하고 형식 근사 관계 $`\lhd_T`를 정의한 [35장](chapter-35/index.html) 바로 다음이다.

*이 장의 목표.* 타입 유도에 대한 귀납으로 $`\lhd_T`의 기본 정리를 증명하고, 이로부터 PCF의 계산적 적절성을 끌어낸다.

*이어지는 내용.* [37장](chapter-37/index.html)에서 적절성을 써서 표시적 동치와 문맥 동치를 비교하고, 그 역 방향인 완전 추상화 문제(병렬 논리합)를 묻는다.
:::

*Lean 4* · 종이 증명만 (번호 붙은 결과 5개: 보조정리 36.3, 보조정리 36.4, 정리 36.6, 정리 36.7, 따름정리 36.8; [출처와 형식화](chapter-36/index.html#ch36-notes) 참조).

# 동기: 왜 증명에 열린 항이 필요한가
%%%
tag := "ch36-s0"
%%%

35장에서 계산적 적절성(정리 35.2)을 진술했다. $`t`가 $`\vdash t:\mathsf{Nat}`인 닫힌 PCF 항이고 $`\llbracket t\rrbracket =n`이면 $`t\Downarrow\overline{n}`이며, $`\mathsf{Bool}`에서도 마찬가지이다. 그리고 이 진술을 하나의 주장으로 환원했다. 곧 모든 타입 $`T`와 그 타입의 모든 닫힌 항 $`t`에 대해 $`\llbracket t\rrbracket \lhd_T t`이다. $`\mathsf{Nat}`에서 정의 35.6에 따라 $`\llbracket t\rrbracket \lhd_{\mathsf{Nat}} t`를 펼치면 정확히 적절성 진술이 된다.

컴파일러 엔지니어에게 이것은 익숙한 질문 “인터프리터가 기준 의미론과 일치하는가?”를 어려운 방향에서 묻는 것이다. 건전성(정리 34.11)은 평가기가 내놓는 결과를 수학이 모두 예측한다고 말한다. 적절성은 기저 타입에서 수학이 예측하는 결과를 평가기가 실제로 내놓는다고 말한다. 둘째 방향이 더 어려운 까닭은 평가 유도를 _구성_해야 하기 때문이다. 게다가 $`\mathsf{fix}`에서는 재귀 정의를 몇 번 펼칠지 모르는 채로 유도를 쌓아야 한다.

닫힌 항 $`t`에 대한 단순 귀납은 첫 람다 추상에서 막힌다. $`\lambda y{:}S.\,t_1`를 다루려면 본체 $`t_1`에 관해 무언가를 말해야 하는데, $`t_1`에는 자유 변수 $`y`가 있다. 의미 $`\llbracket t_1\rrbracket `에는 환경이 필요하고, 항 $`t_1`가 닫히려면 치환이 필요하다. 그래서 귀납으로 증명할 진술은 _열린_ 항에 관한 것이어야 한다. 각 자유 변수에 대해 $`\lhd`의 왼쪽에는 의미 원소를, 오른쪽에는 닫힌 항을 주고, 둘이 서로 관계되도록 한다. 이것은 [31장](chapter-31/index.html) 기본 정리에서 쓴 일반화와 같고, [3장](chapter-03/index.html#ch03-s2)에서 최종 상태를 귀납 성질 안에서 양화한 것과도 같은 수이다.

# 관계된 환경과 닫는 치환
%%%
tag := "ch36-s1"
%%%

## 먼저 손으로 계산해 보기
%%%
tag := "ch36-s1-example"
%%%

*예 36.1 (관계된 쌍 아래의 적용).* 문맥 $`y{:}\mathsf{Nat}\to\mathsf{Nat},\,x{:}\mathsf{Nat}`와 항 $`y\,x`를 생각하자. 환경 $`\rho(y)=i`, $`\rho(x)=5`로 변수에 의미 값을 주고, $`y`에 $`I`, $`x`에 $`\overline{5}`를 넣는 치환으로 닫힌 항을 준다. 여기서 $`i`는 $`\mathbb{N}_\bot` 위의 항등 함수이고 $`I=\lambda z{:}\mathsf{Nat}.\,z`이다(35장, [§35.2](chapter-35/index.html#ch35-s2)).

1. 두 쌍 모두 관계되어 있다. §35.2에 의해 $`i\lhd_{\mathsf{Nat}\to\mathsf{Nat}}I`이고, $`\overline{5}\Downarrow\overline{5}`이므로 $`5\lhd_{\mathsf{Nat}}\overline{5}`이다.
2. 항의 의미는 $`\llbracket y\,x\rrbracket \rho=\rho(y)(\rho(x))=i(5)=5`이다.
3. 치환한 뒤의 항은 $`I\,\overline{5}`이다.
4. $`i\lhd I`의 화살표 절을 관계된 쌍 $`(5,\overline{5})`에 적용하면 $`i(5)\lhd_{\mathsf{Nat}}I\,\overline{5}`, 곧 $`I\,\overline{5}\Downarrow\overline{5}`를 얻는다.

이 논증은 1단계의 두 관계 말고는 $`i`, $`I`, $`5`, $`\overline{5}`에 관해 아무것도 쓰지 않았다. 따라서 값과 닫힌 항을 서로 관계되게 고르기만 하면 어떤 선택에도 같은 네 줄이 그대로 통한다. 일반 증명의 적용 경우가 기록하는 것이 바로 이 균일성이다.

## 정식 정의
%%%
tag := "ch36-s1-defs"
%%%

*정의 36.2 (닫는 치환; 관계된 환경과 치환).* $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`라 하자.

1. $`\Gamma`에 대한 *닫는 치환*은 모든 $`i`에 대해 $`\vdash u_i:T_i`인 닫힌 항들의 목록 $`\vec{u}=u_1,\ldots,u_k`이다.
2. 항 $`t`에 대해, $`[\vec{x}\mapsto\vec{u}]t`는 $`t` 안의 각 $`x_i`의 자유 출현을 모두 $`u_i`로 바꾼 항이다.
3. $`\Gamma`에 대한 환경 $`\rho`($`\rho(x_i)\in\llbracket T_i\rrbracket `인 사상)와 $`\Gamma`에 대한 닫는 치환 $`\vec{u}`가 모든 $`i\in\{1,\ldots,k\}`에 대해 $`\rho(x_i)\lhd_{T_i}u_i`를 만족하면, 둘이 _관계되어 있다_고 하고 $`\rho\lhd_\Gamma\vec{u}`로 쓴다.

$`k=0`이면 환경은 정확히 하나(빈 환경), 닫는 치환도 정확히 하나(빈 목록)이며, 둘은 공허하게 관계되어 있다.

*보조정리 36.3 (닫는 치환).* $`\vec{u}`가 $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`에 대한 닫는 치환이라 하자.

* (a) $`\Gamma\vdash t:T`이면 $`\vdash[\vec{x}\mapsto\vec{u}]t:T`이다.
* (b) 치환은 모든 항 생성자와 교환된다. 예컨대 $`[\vec{x}\mapsto\vec{u}](t_1\,t_2)=([\vec{x}\mapsto\vec{u}]t_1)\,([\vec{x}\mapsto\vec{u}]t_2)`이고 $`[\vec{x}\mapsto\vec{u}](\mathsf{fix}\ t_1)=\mathsf{fix}\,([\vec{x}\mapsto\vec{u}]t_1)`이다.
* (c) $`y\notin\{x_1,\ldots,x_k\}`이면 $`[\vec{x}\mapsto\vec{u}](\lambda y{:}S.\,t_1)=\lambda y{:}S.\,[\vec{x}\mapsto\vec{u}]t_1`이고, 모든 닫힌 항 $`u`에 대해 $`[y\mapsto u]([\vec{x}\mapsto\vec{u}]t_1)=[\vec{x}\mapsto\vec{u},\,y\mapsto u]t_1`이다.

*증명.*

1. 모든 $`u_i`가 닫혀 있으므로 변수 포획이 일어날 수 없고, $`x_i`들을 동시에 바꾸든 하나씩 바꾸든 같은 항을 얻는다.
2. (a)는 [18장](chapter-18/index.html)의 타입 보존 항 치환 보조정리를 변수마다 한 번씩 적용한 것이다. PCF에서는 그 증명에 $`\mathsf{fix}` 경우가 하나 더 생기는데, 전제가 하나이고 바인더가 없으므로 $`\mathsf{succ}`와 같은 방식으로 처리한다.
3. (b)는 치환의 정의를 절마다 그대로 적은 것이다.
4. (c): 어떤 $`u_i`에도 $`y`가 자유롭게 나타나지 않으므로 치환의 람다 추상 절은 $`\lambda y` 아래로 그대로 들어간다. 또 $`[\vec{x}\mapsto\vec{u}]t_1`에는 어떤 $`x_i`도 자유롭게 나타나지 않으므로, 그 뒤에 $`y`에 $`u`를 넣는 것은 $`k+1`개의 닫힌 항을 한꺼번에 넣는 것과 같다. $`\square`

## 여기서 쓸 형태로 다시 적는 허용성
%%%
tag := "ch36-s1-admissible"
%%%

고정점 경우에는 Scott 귀납([33장, §33.4](chapter-33/index.html#ch33-s3))이 필요하고, Scott 귀납에는 허용 집합이 있어야 한다. 필요한 두 사실은 35장에서 이미 증명했다. 이 증명에서 쓰는 집합에 관한 보조정리 하나로 묶어 다시 적는다.

*보조정리 36.4 (근사 집합은 허용 성질을 이룬다).* 모든 타입 $`T`와 $`\vdash w:T`인 모든 닫힌 항 $`w`에 대해, 다음 집합을 생각하자.

$$`\mathcal{A}_w=\{d\in\llbracket T\rrbracket \mid d\lhd_T w\}`

이 집합은 $`\bot`을 포함하고 증가하는 사슬의 최소 상계에 대해 닫혀 있다. 곧 $`d_0\sqsubseteq d_1\sqsubseteq\cdots`이고 모든 $`j`에 대해 $`d_j\lhd_T w`이면 $`\bigsqcup_j d_j\lhd_T w`이다. 따라서 $`\mathcal{A}_w`는 허용 집합이다.

*증명.* 첫째 주장은 보조정리 35.8(a), 둘째 주장은 보조정리 35.8(b)를 닫힌 항 $`w`에서 사용한 것이다. 33장(정의 33.9)의 의미에서 허용성은 정확히 “$`\bot`을 포함하고 사슬의 최소 상계에 대해 닫혀 있다”는 뜻이다. $`\square`

무엇이 고정되어 있는지에 주의하라. 고정된 것은 _항_ $`w`이다. 사슬을 따라 움직이는 것은 의미 원소뿐이다. 보조정리 36.4는 단계마다 항이 바뀌는 집합에 관해서는 아무것도 말하지 않는다.

35장의 *평가에 대한 닫힘* 보조정리(*보조정리 35.9*)도 그대로 쓴다. $`d\lhd_T t'`이고 $`t'`의 모든 값이 $`t`의 값이면(곧 $`t'\Downarrow v`이면 $`t\Downarrow v`이면) $`d\lhd_T t`이다. 이 보조정리는 함수 타입을 포함한 모든 타입 $`T`에서 성립한다.

# 기본 정리: 진술과 전략
%%%
tag := "ch36-s2"
%%%

## 재귀 경우를 위한 준비 운동
%%%
tag := "ch36-s2-warmup"
%%%

*예 36.5 (손으로 다루는 고정점).* $`K=\mathsf{fix}\ G`를 34장 §34.1의 닫힌 항이라 하고, $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`라 하자. 이 예의 관계는 모두 $`\mathsf{Nat}\to\mathsf{Nat}`에서의 관계이므로 아래첨자를 생략한다. 상위 타입에서 $`\llbracket G\rrbracket \lhd G`라고 가정하자(이 가정은 귀납이 제공한다). $`g_0=\bot`, $`g_{j+1}=\llbracket G\rrbracket (g_j)`로 둔다.

1. 보조정리 36.4(첫째 부분)에 의해 $`g_0\lhd K`이다.
2. $`g_j\lhd K`라 하자. $`\llbracket G\rrbracket \lhd G`의 화살표 절을 관계된 쌍 $`(g_j,K)`에 적용하면 $`g_{j+1}\lhd G\,K`를 얻는다.
3. $`G\,K`의 모든 값은 $`K`의 값이다(규칙 B-Fix, [§35.3](chapter-35/index.html#ch35-s3)). 따라서 보조정리 35.9에서 $`g_{j+1}\lhd K`를 얻는다.
4. $`j`에 대한 귀납으로 모든 $`j`에 대해 $`g_j\lhd K`이고, 보조정리 36.4(둘째 부분)에서 $`\llbracket K\rrbracket =\bigsqcup_j g_j\lhd K`를 얻는다.

어느 단계에서든 오른쪽에는 같은 항 $`K`를 둔다. 왼쪽의 의미 원소만 다음 근사 단계로 넘어간다. Scott 귀납은 1–4단계를 하나로 묶는다. 영역 $`D` 위의 연속 함수 $`f`와 허용 집합 $`\mathcal{A}\subseteq D`를 잡자. 모든 $`d\in\mathcal{A}`에 대해 $`f(d)\in\mathcal{A}`이면 $`\mathrm{lfp}(f)\in\mathcal{A}`이다(정리 33.10).

## 진술
%%%
tag := "ch36-s2-statement"
%%%

*정리 36.6 (형식 근사 관계의 기본 정리).* $`\Gamma=x_1{:}T_1,\ldots,x_k{:}T_k`이고 $`\Gamma\vdash t:T`라 하자. $`\Gamma`에 대한 모든 환경 $`\rho`와 $`\Gamma`에 대한 모든 닫는 치환 $`\vec{u}`에 대해, $`\rho\lhd_\Gamma\vec{u}`이면 다음이 성립한다.

$$`\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t.`

이것은 Cambridge 강의 노트의 정리 30(“기본 성질”)이다. 형태는 [31장](chapter-31/index.html)의 기본 정리와 같다. 타입이 있는 모든 항은 자기 자신과 관계된다. 다만 여기서는 왼쪽에 그 의미가, 오른쪽에 그 닫힌 인스턴스가 놓인다.

## 증명 전략 개요
%%%
tag := "ch36-s2-strategy"
%%%

* *무엇에 대해 귀납하는가.* 타입 $`T`가 아니라 $`\Gamma\vdash t:T`의 타입 유도 $`\mathcal{D}`에 대해 귀납한다. 관계 $`\lhd_T` 자체는 35장에서 타입에 대한 재귀로 정의했지만, 이 정리는 유도에 대한 귀납법으로 증명한다.
* *왜 단순 귀납이 실패하는가.* 귀납 전에 $`\rho,\vec{u}`를 고정하면 람다 추상 경우에서 막힌다. 그 전제는 더 큰 문맥 $`\Gamma,y{:}S`에 있고, $`y`에 대한 쌍 $`(d,u)`는 그 경우 _안에서야_ 고른다(연습문제 36.3). 그래서 $`\rho`와 $`\vec{u}`를 귀납 성질 _안에서_ 전칭 양화한다.
* *어느 경우에 무엇을 쓰는가.* 변수, 상수, 산술 연산은 정의와 규칙을 차례로 확인하면 된다. 적용에는 화살표 절을 바로 쓴다. 람다 추상에서는 확장한 쌍에 일반화한 귀납가정을 쓰고 보조정리 35.9를 적용한다. 고정점에서는 보조정리 36.4의 허용 집합 $`\mathcal{A}_w`에 Scott 귀납을 쓴다. 이때 B-Fix로 고정점을 한 번 펼친다.

결론이 $`\Gamma\vdash t:T`인 유도에 대한 귀납 성질은 다음과 같다.

$$`P(\Gamma\vdash t:T)\coloneqq\forall\rho,\ \forall\vec{u},\ \rho\lhd_\Gamma\vec{u}\Rightarrow\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t.`

# 단계별 증명: 재귀가 아닌 경우
%%%
tag := "ch36-s3"
%%%

각 경우에서 $`\rho\lhd_\Gamma\vec{u}`인 $`\rho`와 $`\vec{u}`를 고정한다. 임의의 항 $`t'`에 대해 $`[\vec{x}\mapsto\vec{u}]t'`를 $`t'^{*}`로 쓴다. $`\llbracket\cdot\rrbracket `의 절은 정의 34.8의 것이고, 평가 규칙은 정의 34.4의 것이다.

정리 36.6을 처음 읽을 때는 관계의 양쪽이 어떻게 바뀌는지 따라가자. T-Abs에서는 $`d\lhd_S u`인 쌍을 새 변수 $`y`에 배정한다. 환경은 $`\rho[y\mapsto d]`로, 치환은 $`(\vec{u},u)`로 함께 확장한다. 둘은 여전히 관계되므로 함수 본문에 귀납가정을 쓸 수 있다.

[T-Fix](chapter-36/index.html#ch36-s4)에서 $`f`는 피연산자의 의미이고 $`h`는 피연산자에 닫는 치환을 적용한 항이다. 오른쪽은 $`w=\mathsf{fix}\ h`로 고정하고 왼쪽만 $`\bot`에서 출발해 사슬을 따라 올라간다. $`d\lhd_T w`라면 화살표 절로 $`f(d)\lhd_T h\,w`를 얻는다. B-Fix에 따라 $`h\,w`의 모든 값은 $`w`의 값이다. 따라서 보조정리 35.9를 쓰면 다시 $`f(d)\lhd_T w`가 된다. 보조정리 36.4가 허용성을 보장하므로 Scott 귀납으로 $`\mathrm{lfp}(f)\lhd_T w`를 얻는다.

:::disclosure
2차 심화 읽기: 나머지 비재귀 케이스(정리 36.6의 변수부터 조건식까지)

*변수.* $`t=x_i`, $`T=T_i`.

1. $`\llbracket x_i\rrbracket \rho=\rho(x_i)`이고 $`x_i^{*}=u_i`이다.
2. 가정 $`\rho\lhd_\Gamma\vec{u}`에서 $`\rho(x_i)\lhd_{T_i}u_i`를 얻으며, 이것이 바로 주장이다.

*상수.* $`t=0`.

1. $`\llbracket 0\rrbracket \rho=0`이고 $`0^{*}=0`이다.
2. $`\mathsf{Nat}`에서의 정의 35.6에 따라, 모든 $`n`에 대해 $`0=n`이면 $`0\Downarrow\overline{n}`임을 보여야 한다. 그런 $`n`은 $`0`뿐이고, B-Value에 의해 $`0\Downarrow 0`이다. 상수 $`\mathsf{true}`, $`\mathsf{false}`도 $`\mathsf{Bool}`에서 똑같다.

*후속자.* $`t=\mathsf{succ}\ t_1`, 귀납가정: $`\llbracket t_1\rrbracket \rho\lhd_{\mathsf{Nat}}t_1^{*}`.

1. $`\llbracket \mathsf{succ}\ t_1\rrbracket \rho=m`이라 하자. $`\bot`의 후속자는 $`\bot`이므로 $`\llbracket t_1\rrbracket \rho=n`이고 $`m=n+1`이다.
2. 귀납가정에서 $`t_1^{*}\Downarrow\overline{n}`을 얻는다.
3. B-Succ에서 $`\mathsf{succ}\ t_1^{*}\Downarrow\overline{n+1}`을 얻고, 보조정리 36.3(b)에 의해 $`(\mathsf{succ}\ t_1)^{*}=\mathsf{succ}\ t_1^{*}`이다.

*선행자.* $`t=\mathsf{pred}\ t_1`, 귀납가정은 위와 같다.

1. $`\llbracket \mathsf{pred}\ t_1\rrbracket \rho=n`이면, $`0`과 $`\bot`의 선행자는 $`\bot`이므로 $`\llbracket t_1\rrbracket \rho=n+1`이다.
2. 귀납가정에서 $`t_1^{*}\Downarrow\mathsf{succ}\ \overline{n}`을 얻고, B-PredSucc에서 $`\mathsf{pred}\ t_1^{*}\Downarrow\overline{n}`을 얻는다.

영 검사는 연습문제 36.2로 남긴다.

*조건식.* $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, 귀납가정: $`\llbracket t_1\rrbracket \rho\lhd_{\mathsf{Bool}}t_1^{*}`, $`\llbracket t_2\rrbracket \rho\lhd_T t_2^{*}`, $`\llbracket t_3\rrbracket \rho\lhd_T t_3^{*}`.

1. $`\llbracket t_1\rrbracket \rho=\bot`이면 $`\llbracket t\rrbracket \rho=\bot`이고, 보조정리 36.4에 의해 $`\bot\lhd_T t^{*}`이다.
2. $`\llbracket t_1\rrbracket \rho=\mathrm{tt}`이면 $`\llbracket t\rrbracket \rho=\llbracket t_2\rrbracket \rho`이고, 첫째 귀납가정에서 $`t_1^{*}\Downarrow\mathsf{true}`를 얻는다.
3. 이 전제가 있으면 B-IfTrue는 $`t_2^{*}\Downarrow v`의 모든 유도를 $`t^{*}\Downarrow v`의 유도로 바꾼다. 따라서 $`t_2^{*}`의 모든 값은 $`t^{*}`의 값이다.
4. 보조정리 35.9로 $`\llbracket t_2\rrbracket \rho\lhd_T t_2^{*}`를 $`\llbracket t_2\rrbracket \rho\lhd_T t^{*}`로 옮긴다.
5. $`\mathrm{ff}`인 경우는 B-IfFalse와 $`t_3`를 써서 대칭적으로 처리한다.

$`T`가 함수 타입일 수 있으므로, 4단계에서 정의 35.6의 절을 직접 확인할 수는 없다. 보조정리 35.9가 모든 타입에서 이를 균일하게 처리한다.

:::

*적용.* $`t=t_1\,t_2`, 전제 $`\Gamma\vdash t_1:S\to T`, $`\Gamma\vdash t_2:S`.

1. 귀납가정에서 $`\llbracket t_1\rrbracket \rho\lhd_{S\to T}t_1^{*}`와 $`\llbracket t_2\rrbracket \rho\lhd_S t_2^{*}`를 얻는다.
2. 첫째 관계의 화살표 절을 관계된 쌍 $`(\llbracket t_2\rrbracket \rho,\,t_2^{*})`에 적용하면 $`\llbracket t_1\rrbracket \rho\,(\llbracket t_2\rrbracket \rho)\lhd_T t_1^{*}\,t_2^{*}`이다.
3. 왼쪽은 $`\llbracket t_1\,t_2\rrbracket \rho`이고, 오른쪽은 보조정리 36.3(b)에 의해 $`(t_1\,t_2)^{*}`이다.

이것은 예 36.1에서 구체적인 쌍을 임의의 관계된 쌍으로 바꾼 것이다.

*람다 추상.* $`t=\lambda y{:}S.\,t_1`, 전제 $`\Gamma,y{:}S\vdash t_1:U`, $`T=S\to U`. 필요하면 $`y`의 이름을 바꿔 $`y\notin\{x_1,\ldots,x_k\}`가 되게 한다. 귀납가정은 다음과 같다.

$$`P(\Gamma,y{:}S\vdash t_1:U):\quad\forall\rho',\ \forall\vec{u}',\ \rho'\lhd_{\Gamma,y:S}\vec{u}'\Rightarrow\llbracket t_1\rrbracket \rho'\lhd_U[\vec{x},y\mapsto\vec{u}']t_1.`

1. 보조정리 36.3(c)에 의해 $`t^{*}=\lambda y{:}S.\,t_1^{*}`이다. 관계된 쌍 $`d\lhd_S u`를 고정하자. $`\llbracket t\rrbracket \rho\,(d)\lhd_U(\lambda y{:}S.\,t_1^{*})\,u`를 보여야 한다.
2. 람다 추상 절에 의해 $`\llbracket t\rrbracket \rho\,(d)=\llbracket t_1\rrbracket (\rho[y\mapsto d])`이다.
3. $`\rho[y\mapsto d]\lhd_{\Gamma,y:S}(\vec{u},u)`이다. 각 $`x_i`에서는 가정에 의해, $`y`에서는 $`d\lhd_S u`이기 때문이다.
4. 이 _확장된_ 쌍에 귀납가정을 적용하면 $`\llbracket t_1\rrbracket (\rho[y\mapsto d])\lhd_U[\vec{x}\mapsto\vec{u},\,y\mapsto u]t_1`을 얻고, 보조정리 36.3(c)에 의해 이 항은 $`[y\mapsto u]t_1^{*}`이다.
5. $`[y\mapsto u]t_1^{*}`의 모든 값은 $`(\lambda y{:}S.\,t_1^{*})\,u`의 값이다. B-App의 첫째 전제는 $`\lambda y{:}S.\,t_1^{*}\Downarrow\lambda y{:}S.\,t_1^{*}`(람다 추상은 값이다)이고, 둘째 전제는 $`[y\mapsto u]t_1^{*}\Downarrow v`이다.
6. 4단계와 5단계에 보조정리 35.9를 적용하면 $`\llbracket t\rrbracket \rho\,(d)\lhd_U(\lambda y{:}S.\,t_1^{*})\,u`를 얻는다. $`(d,u)`는 임의였으므로 $`\llbracket t\rrbracket \rho\lhd_{S\to U}t^{*}`이다.

일반화의 효과가 드러나는 곳은 4단계이다. 이 경우를 시작할 때는 존재하지 않던 쌍에서 귀납가정을 쓴다.

# 단계별 증명: 고정점 경우
%%%
tag := "ch36-s4"
%%%

*고정점.* 유도가 T-Fix로 끝난다. $`t=\mathsf{fix}\ t_1`, 전제 $`\Gamma\vdash t_1:T\to T`. 귀납가정은 다음과 같다.

$$`P(\Gamma\vdash t_1:T\to T):\quad\forall\rho',\ \forall\vec{u}',\ \rho'\lhd_\Gamma\vec{u}'\Rightarrow\llbracket t_1\rrbracket \rho'\lhd_{T\to T}[\vec{x}\mapsto\vec{u}']t_1.`

$`f=\llbracket t_1\rrbracket \rho`, $`h=t_1^{*}`, $`w=\mathsf{fix}\ h`로 쓰자. 보조정리 36.3(a)–(b)에 의해 $`w=(\mathsf{fix}\ t_1)^{*}`이고 $`\vdash h:T\to T`, $`\vdash w:T`이며, 둘 다 닫힌 항이다.

1. 고정점 절에 의해 $`\llbracket \mathsf{fix}\ t_1\rrbracket \rho=\mathrm{lfp}(f)`이고, $`f`는 $`\llbracket T\rrbracket ` 위의 연속 함수이다. $`\mathrm{lfp}(f)\lhd_T w`를 보여야 한다.
2. 주어진 쌍 $`\rho,\vec{u}`에 귀납가정을 적용하면 $`f\lhd_{T\to T}h`이다.
3. $`\mathcal{A}=\mathcal{A}_w=\{d\in\llbracket T\rrbracket \mid d\lhd_T w\}`로 두자. 보조정리 36.4에 의해 $`\mathcal{A}`는 허용 집합이다.
4. $`f`와 $`\mathcal{A}`에 대한 Scott 귀납(정리 33.10)에 의해 $`\forall d\in\mathcal{A},\ f(d)\in\mathcal{A}`만 보이면 충분하다. $`d\lhd_T w`인 $`d`를 고정하자.
5. 2단계의 화살표 절을 관계된 쌍 $`(d,w)`에 적용하면 $`f(d)\lhd_T h\,w`이다.
6. B-Fix에 의해 $`h\,(\mathsf{fix}\ h)\Downarrow v`의 유도는 $`\mathsf{fix}\ h\Downarrow v`의 유도가 된다. $`\mathsf{fix}\ h=w`이므로 $`h\,w`의 모든 값은 $`w`의 값이다.
7. 5단계에 6단계와 함께 보조정리 35.9를 적용하면 $`f(d)\lhd_T w`, 곧 $`f(d)\in\mathcal{A}`를 얻는다.
8. Scott 귀납에서 $`\mathrm{lfp}(f)\in\mathcal{A}`, 곧 $`\llbracket \mathsf{fix}\ t_1\rrbracket \rho\lhd_T(\mathsf{fix}\ t_1)^{*}`를 얻는다.

이로써 귀납이 끝나고 정리 36.6이 증명된다. $`\square`

5단계에서 항 $`w`는 두 번 나타난다. 한 번은 근사되는 항으로, 또 한 번은 $`h`에 주는 인자로 나타난다. 이것이 가능한 까닭은 $`\mathcal{A}`가 단 하나의 항 $`w`에 대한 집합이기 때문이다. 단계마다 항이 바뀔 수 있다면 보조정리 36.4를 적용할 수 없다. 6단계는 증명 전체에서 B-Fix를 쓰는 유일한 곳이며, §35.1에서 예고했듯 B-Fix를 쓰는 곳이 반드시 하나는 있어야 한다(연습문제 36.4).

# 계산적 적절성
%%%
tag := "ch36-s5"
%%%

*정리 36.7 (계산적 적절성; 정리 35.2).* $`t`가 닫힌 항이라 하자. $`\vdash t:\mathsf{Nat}`이고 $`\llbracket t\rrbracket =n`이면 $`t\Downarrow\overline{n}`이다. $`\vdash t:\mathsf{Bool}`이고 $`\llbracket t\rrbracket =\mathrm{tt}`(각각 $`\mathrm{ff}`)이면 $`t\Downarrow\mathsf{true}`(각각 $`t\Downarrow\mathsf{false}`)이다.

*증명 전략.* 정리 36.6을 빈 문맥에서 사용하고, 기저 타입에서 정의 35.6을 펼친다.

*증명.*

1. $`k=0`으로 정리 36.6을 적용한다. 이때 정의 36.2는 아무것도 요구하지 않으므로 빈 환경과 빈 치환은 관계되어 있다.
2. 빈 치환은 $`t`를 바꾸지 않으므로 $`\llbracket t\rrbracket \lhd_{\mathsf{Nat}}t`이다.
3. $`\mathsf{Nat}`에서의 정의 35.6을 $`n=\llbracket t\rrbracket `로 쓰면 $`t\Downarrow\overline{n}`을 얻는다.
4. $`\mathsf{Bool}`에서는 그 절이 $`\mathrm{tt}`로부터 $`t\Downarrow\mathsf{true}`를, $`\mathrm{ff}`로부터 $`t\Downarrow\mathsf{false}`를 준다. $`\square`

$`K\,\overline{1}`에 대해 34장의 근사 계산은 $`\llbracket K\,\overline{1}\rrbracket =0`을 주고, 정리 36.7은 $`K\,\overline{1}\Downarrow\overline{0}`의 유도를 보장한다. 34장에서 손으로 만든 유도가 바로 그런 유도 중 하나이며, 두 설명은 서로를 검산한다.

*따름정리 36.8 (기저 타입의 발산은 정확히 $`\bot`이다).* 닫힌 $`\vdash t:\mathsf{Nat}`에 대해, $`\llbracket t\rrbracket =\bot`일 때, 그리고 오직 그 때에만 $`t\Downarrow v`인 $`v`가 존재하지 않는다.

*증명.*

1. ($`\Leftarrow`, 대우.) $`t\Downarrow v`이면 $`v`의 타입은 $`\mathsf{Nat}`이므로(정의 34.4는 $`t\Downarrow v`를 두 항이 같은 타입일 때만 만든다) $`v=\overline{n}`이다. 건전성(정리 34.11)에서 $`\llbracket t\rrbracket =n\ne\bot`을 얻는다.
2. ($`\Rightarrow`, 대우.) $`\llbracket t\rrbracket \ne\bot`이면 어떤 $`n`에 대해 $`\llbracket t\rrbracket =n`이고, 정리 36.7에서 $`t\Downarrow\overline{n}`을 얻는다. $`\square`

1번 방향은 건전성을, 2번 방향은 적절성을 쓴다. 관계 $`\bot\lhd_{\mathsf{Nat}}t`만으로는 아무것도 알 수 없다(연습문제 36.1).

## 건전성, 적절성, 완전 추상화
%%%
tag := "ch36-s5-tables"
%%%

*표 36.1 (PCF의 건전성, 계산적 적절성, 완전 추상화).*

:::table +header
*
  * 성질
  * 함의 방향
  * PCF에 대한 진술
  * PCF에서 성립하는가?
  * 위치
*
  * 건전성
  * 실행 $`\Rightarrow` 의미
  * $`t\Downarrow v`이면 $`\llbracket t\rrbracket =\llbracket v\rrbracket `
  * 성립
  * 정리 34.11
*
  * 계산적 적절성
  * 의미 $`\Rightarrow` 실행 (기저 타입)
  * $`\llbracket t\rrbracket =n`이면 $`t\Downarrow\overline{n}`
  * 성립
  * 정리 36.7
*
  * 완전 추상화
  * 문맥 동치 $`\Leftrightarrow` 의미 동등
  * $`t\cong_{\mathrm{ctx}}t'`일 때, 그리고 오직 그 때에만 $`\llbracket t\rrbracket =\llbracket t'\rrbracket `
  * 불성립 ($`\Leftarrow` 방향만 성립; 병렬 논리합)
  * 37장
:::

증명 기법도 30–31장과 대조해 둘 만하다(표 36.2).

*표 36.2 (3부의 세 논리 관계).*

:::table +header
*
  * 논리 관계
  * 항수 / 양쪽
  * 정의 방식
  * 기본 정리의 결실
  * 재귀 처리 방식
*
  * 단항 (30장)
  * 항 하나
  * 타입에 대한 재귀
  * STLC 강정규화
  * 언어에 $`\mathsf{fix}` 없음
*
  * 이항 (31장)
  * 의미 값 둘
  * 타입에 대한 재귀
  * 표현 독립성
  * $`\mathsf{fix}` 없음
*
  * 형식 근사 $`\lhd_T` (35–36장)
  * 의미 원소 대 닫힌 항
  * 타입에 대한 재귀
  * 계산적 적절성
  * 허용 집합 $`\mathcal{A}_w`에 대한 Scott 귀납
:::

# 범위, 반례, 다음 장 다리
%%%
tag := "ch36-s6"
%%%

*이 정리가 말하지 않는 것.*

* _기저 관찰만 다룬다._ 적절성은 $`\mathsf{Nat}`과 $`\mathsf{Bool}`에서 진술된다. 함수 타입에서는 의미가 같아도 값이 같지 않을 수 있다.

*예 36.9 (같은 의미, 다른 값).* $`\lambda x{:}\mathsf{Nat}.\,x`와 $`\lambda x{:}\mathsf{Nat}.\,(\lambda z{:}\mathsf{Nat}.\,z)\,x`는 모두 $`\mathbb{N}_\bot` 위의 항등 함수를 표시한다. 둘은 각각 값이어서 자기 자신으로만 평가되며, 서로 다른 항이다. 의미가 같으면 결과가 같다는 결론은 함수를 기저 인자에 적용하고 기저 타입에서 관찰할 때에만 얻는다(아래 심화 문제).

* _정량적이지 않다._ 적절성은 존재 결과이다. 어떤 수가 처음 나타나는 근사 단계와 평가 유도의 크기를 잇는 어떤 한계도 주지 않는다. 처음 백 단계에서 $`\bot`을 관찰해도 발산에 관해서는 아무것도 증명되지 않는다. 극한이 $`\bot`이라는 증명이 있어야 하고, 그때 비로소 따름정리 36.8을 적용할 수 있다.
* _B-Fix는 필수이다._ B-Fix를 없애면(§35.1의 판단 $`\Downarrow^{-}`) §36.4의 모든 경우는 남지만 §36.5의 6단계가 무너진다. 그러면 $`K\,\overline{1}`의 의미는 $`0`인데 값이 없다(연습문제 36.4). 적절성은 의미론 하나가 아니라 (의미론, 평가기) _쌍_에 관한 진술이다.
* _역은 아니다._ 적절성으로부터 의미 동등이 문맥 동치를 함의함은 얻지만, 문맥 동치인 항들의 의미가 같다는 것은 얻지 못한다.

*37장으로 가는 다리.* 따름정리 36.8과 심화 문제는 $`\llbracket t\rrbracket =\llbracket t'\rrbracket `이면 $`t`와 $`t'`가 모든 기저 관찰 문맥에서 일치함을 보여 준다. [37장](chapter-37/index.html)은 그 역이 성립하는지, 곧 영역 모형이 프로그램이 관찰할 수 있는 구별_만_ 담고 있는지를 묻는다. PCF에서 답은 ‘아니다’이다. 영역에는 어떤 PCF 항으로도 정의되지 않는 병렬 논리합 원소가 있고, 이 원소는 어떤 PCF 문맥으로도 구별할 수 없는 두 항을 구별한다. 완전 추상화의 이 실패와 그 수습 방안이 3부를 마무리한다.

# 연습문제
%%%
tag := "ch36-s7"
number := false
%%%

*36.1.* $`\vdash t:\mathsf{Nat}`이고 $`\llbracket t\rrbracket =\bot`이라 하자. $`\llbracket t\rrbracket \lhd_{\mathsf{Nat}}t`만으로 $`t`에 값이 없음이 따라 나오는가? 값이 없음을 보여 주는 정리는 무엇인가?

*36.2.* 정리 36.6의 영 검사 경우를 후속자 경우와 같은 방식으로 써 보라. B-IszeroZero와 B-IszeroSucc를 사용하라.

*36.3.* 귀납 전에 $`\rho`와 $`\vec{u}`를 고정해서, 결론이 $`\Gamma\vdash t:T`인 유도의 성질이 단지 $`\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t`뿐이라고 하자. §36.4의 어느 경우를 더 이상 증명할 수 없는가? 실패하는 단계를 짚어 보라.

*36.4.* 정의 35.6, 보조정리 35.8과 35.9, 그리고 정리 36.6의 증명에서 $`\Downarrow`를 B-Fix가 없는 $`\Downarrow^{-}`([§35.1](chapter-35/index.html#ch35-s1))로 바꾸어 보라. 어느 증명이 여전히 통하는가? §36.5의 어느 단계가 실패하는가? $`K\,\overline{1}`로 확인해 보라.

*심화 문제.* $`t,t'`가 타입 $`\mathsf{Nat}\to\mathsf{Nat}`인 닫힌 항이고 $`\llbracket t\rrbracket =\llbracket t'\rrbracket `이라 하자. 타입 $`\mathsf{Nat}`인 모든 닫힌 항 $`u`와 모든 $`n`에 대해, $`t\,u\Downarrow\overline{n}`일 때, 그리고 오직 그 때에만 $`t'\,u\Downarrow\overline{n}`임을 보여라.

::::proofExercise
정리 36.6의 고정점 경우를 증명하라. 근사들의 어떤 성질 덕분에 그 최소 상계로 넘어갈 수 있는지 보여라(§36.5).

:::disclosure
증명 개요

$`P(\Gamma\vdash t:T)\coloneqq\forall\rho,\ \forall\vec{u},\ \rho\lhd_\Gamma\vec{u}\Rightarrow\llbracket t\rrbracket \rho\lhd_T[\vec{x}\mapsto\vec{u}]t`로 두고 타입 유도에 대해 귀납한다. 적용 경우에서는 연산자 귀납가정의 화살표 절에 피연산자의 쌍을 넣는다. 람다 추상 경우에서는 본체의 귀납가정을 확장된 쌍에 적용하고 보조정리 35.9로 되돌아온다. 고정점 경우에서는 보조정리 36.4의 허용 집합 $`\mathcal{A}_w`에 Scott 귀납을 적용하고, B-Fix와 보조정리 35.9로 한 번 펼친다. 적절성은 빈 문맥의 경우이다.
:::
::::

# 세미나 읽기
%%%
tag := "ch36-s8"
number := false
%%%

*정의 · 10분.* 안쪽 양화사 둘을 갖춘 $`P`를 적는다. 칠판에서 예 36.1을 풀고 적용 경우와 비교한다.

*공동 증명 · 30분.* 고정점 경우. 예 36.5의 $`g_0,g_1,g_2\lhd K`로 시작한다. 이어서 한 사람이 $`f,h,w,\mathcal{A}`를 설정하고(1–4단계), 다른 사람이 귀납가정과 B-Fix를 적용하며(5–6단계), 세 번째 사람이 보조정리 35.9와 Scott 귀납을 적용한다(7–8단계).

*증명 검토 · 20분.* 정리 36.7을 유도하고 $`K\,\overline{1}`에 적용한다. 람다 추상 경우에서 확장된 쌍이 어디 있는지 찾는다. 연습문제 36.4로 B-Fix가 들어가는 유일한 자리를 확인한다. 나머지 경우(상수, pred, 조건식)는 독학으로 읽는다.

*진행자 힌트.* 항 $`w`는 결코 바뀌지 않는다. 증가하는 사슬을 따라 움직이는 것은 의미 원소뿐이다.

# 해답과 더 읽을거리
%%%
tag := "ch36-s9"
number := false
%%%

*36.1.* 아니다. 보조정리 36.4는 모든 닫힌 항 $`t`에 대해 $`\bot\lhd_{\mathsf{Nat}}t`를 준다. $`t\Downarrow v`라면 $`v=\overline{n}`이고, 건전성(정리 34.11)에서 $`\llbracket t\rrbracket =n`을 얻어 $`\bot`과 모순이다. 따라서 $`t`에는 값이 없다. 이것은 적절성이 아니라 건전성에서 나온다(따름정리 36.8, 1번 방향).

*36.2.* $`t=\mathsf{iszero}\ t_1`, 귀납가정 $`\llbracket t_1\rrbracket \rho\lhd_{\mathsf{Nat}}t_1^{*}`. 의미는 $`\llbracket t_1\rrbracket \rho=0`이면 $`\mathrm{tt}`, $`=n+1`이면 $`\mathrm{ff}`, $`=\bot`이면 $`\bot`이다. $`\mathrm{tt}`이면 귀납가정에서 $`t_1^{*}\Downarrow0`을 얻고, B-IszeroZero에서 $`\mathsf{iszero}\ t_1^{*}\Downarrow\mathsf{true}`를 얻는다. $`\mathrm{ff}`이면 귀납가정에서 $`t_1^{*}\Downarrow\mathsf{succ}\ \overline{n}`을 얻고, B-IszeroSucc에서 $`\mathsf{false}`를 얻는다. $`\bot`인 경우에는 증명할 것이 없다.

*36.3.* 람다 추상 경우의 4단계이다. 귀납가정이 필요한 곳은 $`\rho[y\mapsto d]`, $`(\vec{u},u)`인데, $`(d,u)`는 귀납가정이 만들어진 뒤인 1단계에서 고른다. 게다가 전제의 문맥은 $`\Gamma,y{:}S`이다. 고정된 $`\rho`는 이 문맥의 환경이 아니고, $`y`의 값을 미리 고정하면 $`d`를 너무 일찍 고정하게 된다.

*36.4.* 보조정리 35.8은 평가 규칙을 하나도 쓰지 않고 보조정리 35.9는 B-App만 쓰므로 둘 다 살아남는다. §36.4는 B-Value, B-Succ, B-PredSucc, B-IszeroZero, B-IszeroSucc, B-IfTrue, B-IfFalse, B-App만 쓰며, 이 규칙들은 모두 남아 있다. 실패하는 것은 §36.5의 6단계이다. $`K`에 대해 $`\Downarrow^{-}` 아래에서 $`\llbracket K\rrbracket \lhd K`가 성립하려면 $`(1,\overline{1})`에서 $`K\,\overline{1}\Downarrow^{-}\overline{0}`이어야 하지만, §35.1에서 $`K\,\overline{1}`에 $`\Downarrow^{-}` 값이 없음을 보였다.

*심화 문제.* $`\llbracket t\,u\rrbracket =\llbracket t\rrbracket (\llbracket u\rrbracket )=\llbracket t'\rrbracket (\llbracket u\rrbracket )=\llbracket t'\,u\rrbracket `이다. $`t\,u\Downarrow\overline{n}`이면 건전성에서 $`\llbracket t'\,u\rrbracket =n`을 얻고, 정리 36.7에서 $`t'\,u\Downarrow\overline{n}`을 얻는다. 역 방향은 대칭이다. 그래도 값 자체는 다를 수 있음을 예 36.9가 보여 준다.

*더 읽을거리 · 단계와 유도.* $`t=\mathsf{fix}\ h:\mathsf{Nat}\to\mathsf{Nat}`에 대해, 어떤 프로그램이 $`f^{j}(\bot)(k)`를 계산하다가 단계 $`j`에서 3을 찾았다면 $`\llbracket t\,\overline{k}\rrbracket =3`이고 적절성은 $`t\,\overline{k}\Downarrow\overline{3}`의 유도를 보장한다. 하지만 $`j`와 그 유도의 크기를 잇는 것은 아무것도 없다. 단계 색인 논리 관계(step-indexed logical relation)는 이런 관계를 명시적으로 만들지만, 이 책의 범위를 넘는다.

*더 읽을거리 · 완전 추상화.* [37장, §37.5](chapter-37/index.html#ch37-s5)에서 역 방향 질문을 다루며, 그 장의 더 읽을거리에서 출처(Plotkin의 병렬 논리합, 게임 의미론)를 소개한다.

# 출처와 형식화
%%%
tag := "ch36-notes"
number := false
%%%

Cambridge _Denotational Semantics_ 강의 노트 2025–26(2024년 12월 5일 판). [Cambridge 강의 노트](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *정의 36.2 (닫는 치환).* 원전: Cambridge 강의 노트, 정리 30의 증명에 나오는 닫는 치환.
* *보조정리 36.3 (닫는 치환).* 원전: 치환 보조정리([18장](chapter-18/index.html); TAPL §9.3)를 $`\mathsf{fix}`로 확장. 종이 증명만 ([§36.2](chapter-36/index.html#ch36-s1)).
* *보조정리 36.4 (근사 집합은 허용 성질을 이룬다).* 원전: Cambridge 강의 노트, 보조정리 32–33(보조정리 35.8의 재구성). 종이 증명만 ([§36.2](chapter-36/index.html#ch36-s1)).
* *정리 36.6 (형식 근사 관계의 기본 정리).* 원전: Cambridge 강의 노트, 정리 30. 종이 증명만 ([§36.4](chapter-36/index.html#ch36-s3)–[§36.5](chapter-36/index.html#ch36-s4)).
* *정리 36.7 (계산적 적절성).* 원전: Cambridge 강의 노트, 정리 31(= 정리 35.2). 종이 증명만 ([§36.6](chapter-36/index.html#ch36-s5)).
* *따름정리 36.8 (기저 타입의 발산은 정확히 $`\bot`이다).* 원전: Cambridge 강의 노트, 정리 31 뒤의 논의. 종이 증명만 ([§36.6](chapter-36/index.html#ch36-s5)).

이 장을 다루는 Lean 모듈은 아직 없으며, 번호 붙은 결과 다섯 개는 모두 종이로 증명한다.
