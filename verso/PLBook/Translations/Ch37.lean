-- English SHA-256: 85746cc5c090e5a8e1375a1d50ab0d5db0c27a0a0952dc58544554978534f35a
-- Terminology SHA-256: 6daaf91f13b6572f976de438af23f5187a0ef05c727b79285e3c0593d797d23b
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "3부 결말: 완전 추상화와 현대 PL의 지평" =>
%%%
tag := "ch37"
file := "chapter-37"
%%%

:::chapterGuide
*이 장에서.* 3부(논리 관계, 영역 이론, PCF)로, [35–36장](chapter-35/index.html) 바로 다음이다. 두 장에서는 형식 근사 관계로 PCF의 계산적 적절성을 증명했다.

*이 장의 목표.* 적절성을 이용해 평가 유도를 의미 계산으로 대신하고, 병렬 논리합으로 적절성이 멈추는 지점인 완전 추상화 문제를 보인다.

*이 책 너머로.* 이 장으로 책을 마친다. 37개 장 전체와 [부록 A.1–A.7](appendix-a1/index.html)을 현대 연구와 기계 검증에 잇는다. 효과 핸들러, 의존 타입, Lean 4로 검증한 컴파일러와 ISA 명세가 그 대상이다.
:::

*Lean 4* · 종이 증명만 (번호 붙은 결과 5개: 정리 37.1, 보조정리 37.4, 따름정리 37.5, 정리 37.9, 정리 37.11; [출처와 형식화](chapter-37/index.html#ch37-notes) 참조).

# 동기: 만들고 싶지 않은 유도
%%%
tag := "ch37-s1"
%%%

[34장](chapter-34/index.html#ch34-s2)에서는 $`K\ \overline{1}\Downarrow 0`의 13줄짜리 유도를 손으로 만들었다. 두 수를 재귀로 더하는 프로그램에는 이보다 긴 유도가 필요하다. 이 프로그램을 $`\overline{2}`와 $`\overline{1}`에 적용하면 자기 자신을 세 번 호출한다. 호출마다 B-Fix 노드 하나, B-App 노드 둘, 조건식 하나가 더해진다.

컴파일러 엔지니어도 같은 문제를 다른 모습으로 만난다. 교환 가능한 연산의 인자를 맞바꾸는 최적화를 정당화하려면, 모든 실행을 다시 따라가기보다 _코드가 무엇을 뜻하는지_를 근거로 논증하고 싶다.

[35–36장](chapter-35/index.html)이 이를 위한 도구를 마련했다. 계산적 적절성을 쓰면 의미에서 평가로 되돌아갈 수 있다. 이 장에서는 이 도구를 세 가지로 쓴다.

1. 의미를 계산하고, 그로부터 프로그램이 무엇으로 평가되는지 결론짓는다(§37.2).
2. 서로 다른 두 프로그램의 의미가 같음을 보이고, 두 프로그램이 같은 관찰을 낳는다고 결론짓는다(§37.3).
3. 이 방법이 정확히 어디서 멈추는지 찾는다. 함수 타입에서, 그리고 완전 추상화라는 역방향 질문에서는 적절성만으로 부족하다(§37.4–§37.5).

장의 끝에는 책 전체 지도(§37.6)와 지평 절(§37.7)을 둔다.

# 건전성, 적절성, 그리고 의미 계산 예
%%%
tag := "ch37-s2"
%%%

평가와 의미를 잇는 정리는 두 개다(표 37.1).

* *건전성*([34장, 정리 34.11](chapter-34/index.html#ch34-s4))은 평가에서 의미로 간다. $`\vdash t:T`이고 $`t\Downarrow v`이면 $`\llbracket t\rrbracket=\llbracket v\rrbracket`이다.
* *적절성*은 반대 방향으로 돌아오지만, 기저 타입에서만 성립한다.

*표 37.1 (건전성, 계산적 적절성, 완전 추상화).*

:::table +header
*
  * 방향
  * 정리
  * 전제
  * 결론
  * 실패하는 경우
*
  * 평가 $`\to` 의미
  * 건전성 (정리 34.11)
  * $`\vdash t:T`, $`t\Downarrow v`
  * $`\llbracket t\rrbracket=\llbracket v\rrbracket`
  * 없음 (타입이 있는 닫힌 항에 대해)
*
  * 의미 $`\to` 평가
  * 적절성 (정리 35.2, 36.7)
  * 닫힌 항, 기저 타입, $`\llbracket t\rrbracket\neq\bot`
  * $`t\Downarrow\overline{n}` / $`\mathsf{true}` / $`\mathsf{false}`
  * 함수 타입; 의미가 $`\bot`
*
  * 문맥 동치 $`\Leftrightarrow` 의미의 같음
  * 완전 추상화
  * 닫힌 항, 같은 타입
  * 양방향
  * PCF (병렬 논리합, §37.5)
:::

*정리 37.1 (계산적 적절성, 정리 35.2와 36.7의 재진술).* $`t`를 닫힌 항이라 하자.

* $`\vdash t:\mathsf{Nat}`이고 어떤 $`n\in\mathbb{N}`에 대해 $`\llbracket t\rrbracket=n`이면, $`t\Downarrow\overline{n}`이다.
* $`\vdash t:\mathsf{Bool}`이고 $`\llbracket t\rrbracket=\mathrm{tt}`이면, $`t\Downarrow\mathsf{true}`이다.
* $`\vdash t:\mathsf{Bool}`이고 $`\llbracket t\rrbracket=\mathrm{ff}`이면, $`t\Downarrow\mathsf{false}`이다.

이 정리를 쓸 때마다 세 전제를 확인한다.

1. *항이 닫혀 있다.* 평가는 닫힌 항에서만 정의된다(정의 34.4).
2. *타입이 기저 타입*, 곧 Nat 또는 Bool이다. §37.4에서 보듯 함수 타입에서는 의미가 같아도 값이 같지 않다.
3. *의미가 $`\bot`이 아니라 수 또는 진릿값이다.* 의미가 $`\bot`이면 적절성은 아무것도 결론짓지 않는다. 이때는 건전성으로 항에 평가가 없음을 보인다(따름정리 34.12 및 [36장, 따름정리 36.8](chapter-36/index.html#ch36-s5)).

*정의 37.2 (덧셈 항).* 다음과 같이 정의한다.

$$`J=\lambda p{:}\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \lambda y{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ y\ \mathsf{else}\ \mathsf{succ}\ (p\ (\mathsf{pred}\ x)\ y),\qquad A=\mathsf{fix}\ J.`

$`\Phi=\llbracket J\rrbracket`, $`a=\llbracket A\rrbracket=\mathrm{lfp}(\Phi)`로 쓴다. 또 $`\mathit{inc}`는 $`\mathbb{N}_\bot` 위의 함수로, $`\mathit{inc}(n)=n+1`, $`\mathit{inc}(\bot)=\bot`이다.

화살표는 오른쪽으로, 적용은 왼쪽으로 결합한다. T-Abs를 세 번, T-Fix를 한 번 쓰면 $`\vdash A:\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}`을 얻는다. 이어서 T-App을 두 번 쓰면 $`\vdash A\ \overline{2}\ \overline{1}:\mathsf{Nat}`이다.

$`g\in\llbracket\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}\rrbracket`, $`d,e\in\mathbb{N}_\bot`라 하자. $`\rho=\rho_\varnothing[p\mapsto g][x\mapsto d][y\mapsto e]`로 두면, 정의 34.8의 절들에서 다음 세 경우를 얻는다.

1. $`\Phi(g)(\bot)(e)=\bot`.
2. $`\Phi(g)(0)(e)=e`.
3. $`\Phi(g)(k+1)(e)=\mathit{inc}(g(k)(e))`. $`\llbracket\mathsf{pred}\ x\rrbracket\rho=k`이기 때문이다.

고정점 등식 $`a=\Phi(a)`가 있으므로 이 세 경우를 $`g=a`로 놓고 읽을 수 있다.

*예 37.3 (의미로 합 평가하기).* $`A\ \overline{2}\ \overline{1}\Downarrow\overline{3}`임을 보이자.

1. 항 $`A\ \overline{2}\ \overline{1}`은 닫혀 있고 타입은 Nat이다.
2. $`a=\Phi(a)`와 경우 2로부터 $`a(0)(1)=1`이다.
3. $`k=0`인 경우 3으로부터 $`a(1)(1)=\mathit{inc}(a(0)(1))=2`이다.
4. $`k=1`인 경우 3으로부터 $`a(2)(1)=\mathit{inc}(a(1)(1))=3`이다.
5. 적용 절을 두 번 쓰면 $`\llbracket A\ \overline{2}\ \overline{1}\rrbracket=a(2)(1)=3`이다.
6. 타입 Nat, $`n=3`에서 정리 37.1을 쓰면 $`A\ \overline{2}\ \overline{1}\Downarrow\overline{3}`이다.

유도는 하나도 만들지 않았다. 적절성은 유도가 존재한다고 말할 뿐, 그 크기는 말하지 않는다. 2–4단계에서는 고정점 등식만 썼고, $`a`가 _최소_ 고정점이라는 사실은 쓰지 않았다.

최소성은 등식만으로 값이 정해지지 않을 때 필요하다. $`\Omega=\mathsf{fix}\ (\lambda x{:}\mathsf{Nat}.x)`에서는 $`\mathbb{N}_\bot`의 모든 원소가 등식을 만족한다. $`\llbracket\Omega\rrbracket=\bot`은 최소성에서만 나온다.

*보조정리 37.4 (덧셈 항의 의미).* 모든 $`m,n\in\mathbb{N}`에 대해 $`a(m)(n)=m+n`이다. 또 모든 $`d\in\mathbb{N}_\bot`에 대해 $`a(\bot)(d)=\bot`이고 $`a(d)(\bot)=\bot`이다.

*증명 전략.* $`a(\bot)(d)`에 관한 주장은 경우 1에서 바로 나온다. 나머지 주장은 첫째 인자 $`m\in\mathbb{N}`에 대한 보통의 귀납으로 증명한다. 수에서의 모든 값은 고정점 등식이 이미 정하므로 Scott 귀납은 쓰지 않는다.

귀납 성질은 둘째 인자가 $`\bot`인 경우와 수인 경우를 모두 담아야 한다. $`m+1` 단계에서는 둘째 인자 $`e`가 $`\bot`이든 수이든 같은 $`e`에서의 귀납가정을 쓰기 때문이다.

*증명.*

1. 경우 1과 $`a=\Phi(a)`로부터 모든 $`d`에 대해 $`a(\bot)(d)=\bot`이다.
2. $`R(m)\coloneqq a(m)(\bot)=\bot\ \wedge\ \forall n\in\mathbb{N},\ a(m)(n)=m+n`으로 정의한다.
3. _기저 경우._ 경우 2로부터 모든 $`e\in\mathbb{N}_\bot`에 대해 $`a(0)(e)=e`이다. $`e=\bot`과 $`e=n`을 대입하면 $`R(0)`을 얻는다.
4. _귀납 단계._ 귀납가정 $`R(m)`을 가정하자. 경우 3으로부터 $`a(m+1)(e)=\mathit{inc}(a(m)(e))`이다. $`e=\bot`에서는 $`R(m)`으로부터 $`\mathit{inc}(\bot)=\bot`이고, $`e=n`에서는 $`R(m)`으로부터 $`\mathit{inc}(m+n)=(m+1)+n`이다. 따라서 $`R(m+1)`이 성립한다.
5. $`d\in\mathbb{N}_\bot`는 $`\bot`이거나 수이므로, 1단계와 3–4단계를 합치면 모든 $`d`를 다룬다. $`\square`

# 같은 의미, 같은 관찰
%%%
tag := "ch37-s3"
%%%

항 $`A\ \overline{2}\ \overline{1}`과 $`A\ \overline{1}\ \overline{2}`의 유도는 서로 다르다. 앞의 것은 B-Fix를 세 번, 뒤의 것은 두 번 쓴다. 그런데 둘 다 3을 뜻한다. 일반적인 사실은 평가와 의미 사이의 두 방향을 모두 쓴다.

*따름정리 37.5 (타입 Nat에서 같은 의미).* $`t,t'`가 $`\vdash t:\mathsf{Nat}`, $`\vdash t':\mathsf{Nat}`, $`\llbracket t\rrbracket=\llbracket t'\rrbracket`를 만족하는 닫힌 항이라 하자. 그러면 모든 $`n\in\mathbb{N}`에 대해, $`t\Downarrow\overline{n}`일 때, 그리고 오직 그 때에만 $`t'\Downarrow\overline{n}`이다.

*증명 전략.* 건전성으로 평가에서 의미로 가고, 전제로 건너간 뒤, 적절성으로 돌아온다. 귀납은 필요 없다.

*증명.* $`n`을 고정하고 $`t\Downarrow\overline{n}`을 가정하자.

1. 정리 34.11로부터 $`\llbracket t\rrbracket=\llbracket\overline{n}\rrbracket=n`이다.
2. 전제로부터 $`\llbracket t'\rrbracket=n`이다.
3. 타입 Nat에서 정리 37.1을 쓰면 $`t'\Downarrow\overline{n}`이다.
4. 역방향은 $`t`와 $`t'`를 맞바꾸어 1–3단계를 되풀이하면 된다. $`\square`

*예 37.6 (덧셈 항의 교환법칙).* $`u,w`를 타입 Nat인 임의의 닫힌 항이라 하자.

보조정리 37.4로부터 모든 $`d,e\in\mathbb{N}_\bot`에 대해 $`a(d)(e)=a(e)(d)`이다. 양변 모두 수에서는 $`m+n`이고 그 밖에서는 $`\bot`이다. 따라서 적용 절로부터 다음 등식을 얻는다.

$$`\llbracket A\ u\ w\rrbracket=\llbracket A\ w\ u\rrbracket.`

이어서 따름정리 37.5로부터, 모든 $`n`에 대해 $`A\ u\ w\Downarrow\overline{n}`일 때, 그리고 오직 그 때에만 $`A\ w\ u\Downarrow\overline{n}`이다.

$`u`나 $`w`가 평가되는지는 전혀 알 필요가 없었다. $`u=\Omega`, $`w=\overline{0}`으로 두자. 두 항 모두 $`\bot`을 뜻하므로 어느 쪽에도 평가가 없지만, 실패하는 운영적 이유는 다르다. $`A\ \Omega\ \overline{0}`은 가드에서 발산하고, $`A\ \overline{0}\ \Omega`는 결과에서 발산한다.

운영적 증명이라면 모든 쌍 $`u,w`에 대해 모양이 다른 유도를 비교해야 한다. 등식 하나로 인자 교환을 정당화하는 것, 이것이 §37.1의 컴파일러 엔지니어가 바라던 일이다.

# 적절성이 멈추는 곳: 함수와 문맥
%%%
tag := "ch37-s4"
%%%

*예 37.7 (같은 의미, 다른 값).* $`\lambda x{:}\mathsf{Nat}.\ A\ x\ \overline{0}`과 $`\lambda x{:}\mathsf{Nat}.\ x`를 비교하자. 보조정리 37.4로부터 둘 다 $`\mathbb{N}_\bot` 위의 항등 함수를 뜻한다. 그러나 두 항 모두 값이고, 값은 자기 자신으로만 평가된다. 따라서 함수 타입에서는 의미가 같아도 값이 같지 않다. 거기서 정리 37.1은 결론을 내지 않는다.

남는 것은 _기저 관찰_ 아래의 같음이다. 이 생각이 올바른 동치 개념이다.

*정의 37.8 (닫는 문맥, 문맥 동치).* 타입 $`T`에 대한 _닫는 문맥_ $`C[\square]`는 구멍이 하나인 항으로, 구멍을 타입 $`T`인 닫힌 항으로 채울 때마다 결과가 기저 타입 $`G\in\{\mathsf{Nat},\mathsf{Bool}\}`의 닫힌 항이 되는 것이다.

타입 $`T`인 두 닫힌 항 $`t,t'`가 다음을 만족하면 *문맥 동치*라 하고 $`t\cong t'`로 쓴다. 모든 닫는 문맥 $`C`와 모든 기저 값 $`v`에 대해, $`C[t]\Downarrow v`일 때, 그리고 오직 그 때에만 $`C[t']\Downarrow v`이다.

예를 들어 문맥 $`C[\square]=\square\ \overline{0}`은 항등 함수와 $`\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`를 구별한다. 앞의 것은 $`\overline{0}`, 뒤의 것은 $`\overline{1}`을 낸다.

*정리 37.9 (표시의 같음은 문맥 동치를 함의한다).* 타입 $`T`인 모든 닫힌 항 $`t,t'`에 대해, $`\llbracket t\rrbracket=\llbracket t'\rrbracket`이면 $`t\cong t'`이다.

*증명 전략.* 합성성으로 의미의 같음을 임의의 문맥 안으로 옮긴다. 이어서 따름정리 37.5(와 그 Bool 판)로 기저 타입에서의 같음을 관찰의 일치로 바꾼다.

*증명.*

1. $`C`를 기저 타입 $`G`의 닫는 문맥이라 하자.
2. 정의 34.8의 합성성($`C`에 대한 구조적 귀납법으로 증명하며, 구멍을 닫힌 항으로 채울 때 보조정리 34.10과 맞물린다)에 의해 $`\llbracket C[t]\rrbracket=\llbracket C[t']\rrbracket`이다. 곧 구멍이 있는 모든 항에 대해, 채운 항의 의미는 채우는 항에 그 의미를 통해서만 의존한다.
3. $`G=\mathsf{Nat}`이면, 따름정리 37.5로부터 모든 $`n`에 대해 $`C[t]\Downarrow\overline{n}\iff C[t']\Downarrow\overline{n}`이다.
4. $`G=\mathsf{Bool}`이면, 정리 34.11과 정리 37.1의 Bool 절로 같은 세 단계가 통한다.
5. 모든 기저 값은 수 항이거나 불 값이므로(정준형), 모든 관찰이 일치한다. $`\square`

# 완전 추상화 문제와 병렬 논리합
%%%
tag := "ch37-s5"
%%%

*완전 추상화*는 정리 37.9의 역을 묻는다. 곧 $`t\cong t'`이면 언제나 $`\llbracket t\rrbracket=\llbracket t'\rrbracket`인가? 동치로 바꿔 말하면, 두 의미가 다를 때마다 두 항을 구별하는 문맥이 반드시 있어야 한다. 적절성은 그런 문맥을 주지 않는다.

*정의 37.10 (병렬 논리합).* $`\mathrm{por}\in\llbracket\mathsf{Bool}\to\mathsf{Bool}\to\mathsf{Bool}\rrbracket`를 다음과 같이 정의한다.

$$`\mathrm{por}(\mathrm{tt})(e)=\mathrm{tt},\quad \mathrm{por}(d)(\mathrm{tt})=\mathrm{tt},\quad \mathrm{por}(\mathrm{ff})(\mathrm{ff})=\mathrm{ff},\quad\text{and } \bot \text{ otherwise}.`

둘 중 하나라도 참이면 결과는 참이고 둘 다 거짓이면 거짓이다. 나머지 경우에는 모두 바닥 원소가 나온다. 이 함수는 단조이고 연속이므로 영역에 속한다. 두 인자를 병렬로 실행한다고 생각해 보자. 어느 쪽이든 참을 내는 순간 $`\mathrm{tt}`를 돌려준다.

:::table +header
*
  * 입력
  * 왼쪽 우선 논리합
  * 오른쪽 우선 논리합
  * 상수 참 함수
  * 병렬 $`\mathrm{por}`
*
  * $`(\mathrm{tt},\bot)`
  * $`\mathrm{tt}`
  * $`\bot`
  * $`\mathrm{tt}`
  * $`\mathrm{tt}`
*
  * $`(\bot,\mathrm{tt})`
  * $`\bot`
  * $`\mathrm{tt}`
  * $`\mathrm{tt}`
  * $`\mathrm{tt}`
*
  * $`(\mathrm{ff},\mathrm{ff})`
  * $`\mathrm{ff}`
  * $`\mathrm{ff}`
  * $`\mathrm{tt}`
  * $`\mathrm{ff}`
:::

*정리 37.11 (Plotkin 1977: PCF의 모델은 완전 추상적이지 않다).*

1. $`\mathrm{por}`를 표시하는 닫힌 PCF 항은 존재하지 않는다.
2. $`T_0\cong T_1`이면서 $`\llbracket T_0\rrbracket\neq\llbracket T_1\rrbracket`인 닫힌 항 $`T_0,T_1:(\mathsf{Bool}\to\mathsf{Bool}\to\mathsf{Bool})\to\mathsf{Nat}`가 존재한다.

*증명 전략.* 첫째 주장에는 PCF 평가의 _순차성_을 쓴다. $`f\ b_1\ b_2`를 평가할 때 인자를 검사하려면 어느 쪽을 먼저 볼지 정해야 한다. 입력이 $`(\bot,\mathrm{tt})`이면 $`\mathrm{por}`는 둘째 인자를 봐야 한다. $`(\mathrm{tt},\bot)`이면 첫째 인자를 봐야 한다. Plotkin은 레덱스의 활성(activity)을 분석해 이 직관을 순차성 보조정리로 증명한다.

둘째 주장을 보자. $`T_i\ f`는 $`f`를 세 입력 $`(\mathrm{tt},\bot)`, $`(\bot,\mathrm{tt})`, $`(\mathrm{ff},\mathrm{ff})`에서 시험한다. 세 시험을 모두 통과하면 $`i`를 돌려주고, 그렇지 않으면 발산한다. _정의 가능한_ 모든 $`f`에서 두 항은 모두 발산하므로 의미가 같다. 첫째 주장과 정의 가능성 논증을 쓰면 $`T_0\cong T_1`을 얻는다. 그러나 $`\mathrm{por}`를 넣으면 두 의미가 달라진다.

*증명.* 두 부분 모두 순차성 보조정리가 필요하다. 이 책이 논증을 의도적으로 재현하지 않는 유일한 곳이며, 이는 Plotkin 원 논문의 주제다. 결과는 인용 정리로 기록한다(종이 증명만, 외부). 반면 _개념_은 여기서 빠짐없이 진술했다. $`\square`

*범위, 반례, 그리고 보완.*

* 정리 37.9는 PCF에서 성립한다. 그 역은 성립하지 않으며, *병렬 논리합*이 이를 보이는 증인이다.
* Plotkin은 PCF에 병렬 조건식을 더하면 같은 모델이 완전 추상적이 됨도 보였다. 이 보완에서는 언어가 모델에 맞게 커진다.
* 다른 보완은 모델을 언어에 맞게 줄인다. 게임 의미론(Abramsky–Jagadeesan–Malacaria; Hyland–Ong, 1990년대)은 순차적 PCF의 완전 추상적 모델을 준다. Milner는 완전 추상적인 순서 외연적(order-extensional) 모델이 유일함을 보였지만, 그 실효적 표현에는 문제가 있다. Loader는 유한 PCF의 관찰 동치가 결정 불가능함을 증명했다.

이들은 더 깊은 학습을 위한 길잡이다. 핵심 교훈은 이 장에 남는다. _의미의 같음은 관찰에 대해 건전하지만, 완전할 필요는 없다._

# 책 전체를 한 장의 지도로
%%%
tag := "ch37-s6"
%%%

같은 건전성/적절성 패턴이 책 전체에서 되풀이된다(표 37.2).

*표 37.2 (책 전체 지도: 1–37장과 부록 A.1–A.7).*

:::table +header
*
  * 부
  * 대상 언어
  * 중심 질문
  * 대표 정리
  * 기법
*
  * 1 (1–13장)
  * IMP 언어
  * 프로그램은 어떻게 실행되고, 무엇을 뜻하며, 무엇을 만족하는가?
  * 큰걸음 $`\Leftrightarrow` 작은걸음 (5장), 운영적 $`\Leftrightarrow` 표시적 (9장), Hoare 건전성 (11장)
  * 구조적 귀납 / 규칙 귀납, 고정점 귀납
*
  * 부록 A.1–A.7
  * IMP 언어 $`\to` 스택 기계
  * 컴파일·분석은 의미를 보존하는가?
  * 컴파일 정확성, 분석 건전성
  * 시뮬레이션, 추상 해석
*
  * 2 (14–29장)
  * CBV $`\lambda`-계산과 그 확장
  * 타입이 있는 프로그램이 잘못될 수 있는가?
  * 진행 + 보존 (17–19장), HM 추론 (22–23장)
  * 타입 유도에 대한 귀납, 정준형, 치환 보조정리
*
  * 3 (30–37장)
  * STLC와 PCF
  * 의미는 실행과 맞는가? 프로그램은 언제 동치인가?
  * 강정규화 (30장), 표현 독립성 (31장), 적절성 (36장)
  * 논리 관계, Scott 귀납, 초기 대수
:::

행을 가로질러 읽으면 책은 한 가지 동작을 되풀이한다. 더 단순한 수학적 대상을 정의하고, 그것이 한 방향으로 실행과 일치함을 증명한 뒤(건전성), 성립하는 곳에서 역방향을 증명한다(적절성 / 완전성). 그때마다 반례가 경계를 표시한다. [4장](chapter-04/index.html)의 비종료, §37.4의 함수 값, §37.5의 병렬 논리합이 그 예다.

# 지평: 현대 PL과 형식 검증
%%%
tag := "ch37-s7"
%%%

* *대수적 효과와 핸들러.* [27장](chapter-27/index.html)의 예외와 CPS는 일반적인 아이디어의 특수한 경우다. 효과는 연산이고 핸들러는 그것을 해석하는데, 자유 대수 위의 접기([32장](chapter-32/index.html))와 매우 닮았다. OCaml 5와 Koka 같은 언어가 이를 바탕으로 한다. 그 의미론은 32장의 초기 대수 방법과 [30–31장](chapter-30/index.html)의 논리 관계를 결합한다.
* *의존 타입.* [20장](chapter-20/index.html)의 커리–하워드 대응을 항으로 색인된 타입으로 확장하면, 이 책의 Lean 증명을 적는 논리가 된다. 강정규화([30장](chapter-30/index.html))는 이런 타입 검사가 종료하고 그 논리가 무모순인 이유다.
* *소유권과 자원.* [28장](chapter-28/index.html)의 선형·아핀 판단은 Rust의 바탕이다. 분리 논리 위의 논리 관계(예: RustBelt 계열 연구)는 [31장](chapter-31/index.html)의 이항 관계를 실제 시스템 코드로 넓힌다.
* *검증된 컴파일러와 ISA 명세.* [부록 A.1–A.7](appendix-a1/index.html)에서는 IMP 컴파일이 종료 동작을 보존함을 증명했다. 산업 규모의 판(CompCert, CakeML)은 현실적인 언어에 대해 같은 모양의 정리를 증명한다. 형식 ISA 명세(RISC-V와 Arm의 Sail 모델 등)는 컴파일러의 목표 코드를 판정하는 가장 밑바닥 의미론을 제공한다. 자매 교재 `lean4-compiler-verification`이 이 길을 Lean 4로 이어 간다.
* *기계 검증된 메타이론.* 이 책의 1부는 전체가 Lean 4로 형식화되어 있다. 이 규율을 2–3부로 넓히는 작업은 진행 중이며, 각 장의 출처와 형식화 절을 보라.

[1장](chapter-01/index.html)의 `eval`에서 출발한 독자는 이제 도구를 모두 갖추었다. 운영 규칙은 프로그램이 어떻게 실행되는지 말한다. 표시는 프로그램이 무엇을 뜻하는지 말한다. 논리는 프로그램이 무엇을 만족하는지 말한다. 그리고 정리들이 명시적인 경계와 함께 이 셋을 잇는다.

# 연습문제
%%%
tag := "ch37-s8"
number := false
%%%

*37.1.* $`L=\lambda x{:}\mathsf{Nat}.\ A\ x\ x`라 하자. 보조정리 37.4로 $`\llbracket L\ \overline{3}\rrbracket`를 계산하고, 정리 37.1에서 무엇을 얻는지 진술하라. 확인한 세 전제를 나열하라.

*37.2.* $`\llbracket A\ \overline{0}\ (\mathsf{pred}\ \overline{0})\rrbracket`를 계산하라. 이 항에 평가가 없음을 보이는 정리는 건전성인가, 적절성인가? 유도를 시도할 때 어떤 규칙도 결론으로 내지 않는 판단을 찾아라.

*37.3.* $`\mathrm{por}`(정의 37.10)가 단조임을 확인하라. 순차적 논리합을 나타내는 PCF 항 $`\lambda b_1\,b_2.\ \mathsf{if}\ b_1\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ b_2`를 적어라. 그 의미가 $`\mathrm{por}`와 달라지는 입력을 찾아라.

*37.4 (심화 문제).* 정리 37.1을 쓰지 말고, $`n`에 대한 귀납으로 $`u\Downarrow\overline{n}`이면 $`A\ u\ \overline{0}\Downarrow\overline{n}`임을 증명하라. 이어서 같은 사실을 보조정리 37.4와 따름정리 37.5로 증명하라. 두 증명이 각각 무엇을 주는지 비교하라.

::::proofExercise
$`\llbracket A\ \overline{2}\ \overline{1}\rrbracket=3`을 계산하고 $`A\ \overline{2}\ \overline{1}\Downarrow\overline{3}`을 결론지어라(예 37.3). 이어서 따름정리 37.5를 증명하고 $`A\ u\ w`와 $`A\ w\ u`에 적용하라(예 37.6).

:::disclosure
증명 개요

의미는 정의 34.8의 절들과 고정점 등식에서 나온다. 보조정리 37.4는 $`A`의 첫째 인자에 대한 귀납이다. 따름정리 37.5는 정리 34.11로 평가에서 의미로 가고, 정리 37.1로 되돌아온다.
:::
::::

# 세미나 읽기
%%%
tag := "ch37-s9"
number := false
%%%

*정의 · 10분.* 표 37.1을 나란히 보여 준다. $`\Phi`의 세 경우를 적는다.

*공동 증명 · 30분.* 한 발표자가 예 37.3을 맡는다. 두 번째 발표자는 칠판에 $`R(m)`을 적고 보조정리 37.4를 증명한다. 세 번째 발표자는 따름정리 37.5와 정리 37.9의 1–3단계를 증명한다.

*검토 · 20분.* 예 37.7과 병렬 논리합(정의 37.10, 연습문제 37.3)을 토론한다. 5분 동안 §37.6의 지도를 함께 훑는다.

*진행자 힌트.* 평가에 관한 모든 결론은 건전성이나 적절성 중 하나를 거친다. 단계마다 어떤 정리를 썼는지 말하게 하라.

# 해답과 더 읽을거리
%%%
tag := "ch37-s10"
number := false
%%%

*37.1.* $`\llbracket L\ \overline{3}\rrbracket=a(3)(3)=6`이다. 세 전제가 성립한다. 항은 닫혀 있고, 타입은 Nat이며, 의미 6은 수다. 따라서 $`L\ \overline{3}\Downarrow\overline{6}`이다.

*37.2.* $`\llbracket\mathsf{pred}\ \overline{0}\rrbracket=\bot`이므로 의미는 $`a(0)(\bot)=\bot`이다. 평가가 없음을 보이는 것은 적절성이 아니라 건전성이다. 평가가 있다면 어떤 $`\overline{n}`으로 끝날 것이고, 그러면 건전성에 의해 의미가 $`n\neq\bot`이어야 하기 때문이다. 유도를 시도하면 $`\mathsf{pred}\ \overline{0}\Downarrow v`를 결론으로 내는 규칙이 하나도 없다.

*37.3.* 단조성: $`\bot`인 인자를 올려도 정의된 각 경우는 그대로 유지된다. 두 의미는 $`(\bot,\mathrm{tt})`에서 다르다. 순차적 논리합은 $`\bot`을, $`\mathrm{por}`는 $`\mathrm{tt}`를 낸다.

*37.4.* $`Q(n)\coloneqq\forall u,\ u\Downarrow\overline{n}\Rightarrow A\ u\ \overline{0}\Downarrow\overline{n}`을 쓰고, 귀납 단계에서 B-Fix, B-IszeroSucc, B-PredSucc, B-Succ를 쓴다. 의미 쪽에서는 $`\llbracket A\ u\ \overline{0}\rrbracket=\llbracket u\rrbracket`이고, 따름정리 37.5가 두 방향을 한꺼번에 준다.

*더 읽을거리.* G. D. Plotkin, “LCF considered as a programming language”, _Theoretical Computer Science_ 5 (1977). Cambridge _Denotational Semantics_ 강의 노트 6장(PCF의 표시 의미론과 건전성) 및 7–8장(계산적 적절성과 완전 추상화). Glynn Winskel, _The Formal Semantics of Programming Languages_, 11장(고차 타입 언어; 일반 영역 이론은 8장); Thomas Streicher, _Domain-Theoretic Foundations of Functional Programming_ (World Scientific, 2006), 4–6장(4장 계산적 적절성, 5장 Milner의 문맥 보조정리, 6장 PCF의 완전 추상화 문제).

# 출처와 형식화
%%%
tag := "ch37-notes"
number := false
%%%

정리 37.1은 Cambridge _Denotational Semantics_ 강의 노트(2025–26)의 정리 31이다. 덧셈 항은 이 책의 자체 구성이다. [Cambridge 강의 노트](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *정리 37.1 (계산적 적절성).* 정리 35.2와 36.7의 재진술; [36장 출처](chapter-36/index.html#ch36-notes) 참조. 종이 증명만 ([§37.2](chapter-37/index.html#ch37-s2)).
* *보조정리 37.4 (덧셈 항의 의미).* 자체 진술. 종이 증명만 ([§37.2](chapter-37/index.html#ch37-s2)).
* *따름정리 37.5 (타입 Nat에서 같은 의미).* 정리 34.11과 정리 37.1에서 이 책이 자체 진술. 종이 증명만 ([§37.3](chapter-37/index.html#ch37-s3)).
* *정리 37.9 (표시의 같음은 문맥 동치를 함의한다).* 원전: Cambridge 강의 노트, 6장. 종이 증명만 ([§37.4](chapter-37/index.html#ch37-s4)).
* *정리 37.11 (PCF의 모델은 완전 추상적이지 않다).* 원전: Plotkin (1977). 종이 증명만 (외부, 이 책에는 증명 없음; [§37.5](chapter-37/index.html#ch37-s5) 참조).

이 장을 다루는 Lean 모듈은 아직 없으며, 번호 붙은 결과 다섯 개는 모두 종이로 증명한다.
