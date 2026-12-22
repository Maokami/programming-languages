-- English SHA-256: 6dc17a2c7764cf156f45f06b50a6897fdc489ccff8e6f3eccfcffcffc5c1ea6c
-- Terminology SHA-256: 4a9c3a5b1c48575ce2ee0665083e1886928ad28d0129503de6e90154fb77be47
import PLBook.Disclosure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "이항 논리 관계와 표현 독립성" =>
%%%
tag := "ch31"
file := "chapter-31"
%%%

:::chapterGuide
*이 장에서.* 3부(논리 관계, 영역 이론, PCF)의 둘째 장으로, [30장](chapter-30/index.html)의 단항 논리 관계와 강정규화 바로 뒤에 이어지며 [26장](chapter-26/index.html)의 존재 타입 패키지 위에서 전개한다.

*이 장의 목표.* 추상 타입의 두 표현 사이의 관계를 모든 타입으로 끌어올리고, 이 이항 논리 관계의 기본 정리를 증명한 뒤, 카운터 클라이언트에 대한 표현 독립성을 이끌어 낸다.

*이어지는 내용.* [32장](chapter-32/index.html)에서는 초기 대수 위 접기의 유일성을 다루고, [33–36장](chapter-33/index.html)에서는 집합을 영역으로 바꾸어 이런 관계가 재귀를 다루고 의미와 평가를 잇게 한다.
:::

*Lean 4* · [CounterClients](lean/CounterClients.html), [TypedCounter](lean/TypedCounter.html) (번호 붙은 결과 3개 모두 검사됨: 보조정리 31.3, 정리 31.8, 따름정리 31.9; [출처와 형식화](chapter-31/index.html#ch31-notes) 참조).

[26장](chapter-26/index.html#ch26-s2)에서는 카운터의 표현을 타입 $`\mathit{Counter}` 뒤에 숨겼다. 같은 타입의 두 번째 패키지는 카운트 $`n`을 수의 쌍으로 표현할 수 있다. 클라이언트는 어느 패키지를 열었는지 모른 채 패키지를 연다. [26장, 예 26.8](chapter-26/index.html#ch26-s2)의 클라이언트는 두 패키지 모두에서 $`\mathsf{succ}\ 0`으로 평가된다. 그렇다면 _모든_ 클라이언트가 두 패키지에서 같은 결과를 낼까?

타입만으로는 답할 수 없다. 읽기 연산이 항상 $`0`을 돌려주는 패키지도 타입은 $`\mathit{Counter}`다. 같은 클라이언트가 이 패키지에서는 $`0`을 얻는다. 따라서 두 패키지가 어떻게 동작하는지도 살펴야 한다. 두 표현 사이에 관계를 하나 정하고 각 연산이 이 관계를 지키는지 한 번씩 확인하자. 여기에 쓰는 *이항 논리 관계*(binary logical relation)는 [30장](chapter-30/index.html)의 단항 술어를 두 인자로 확장한 것이다.

# 두 카운터와 하나의 관계
%%%
tag := "ch31-s1"
%%%

두 카운터를 손으로 한 번씩 돌려 보자. `Nat` 카운터에 $`3`이, `Nat × Nat` 카운터에 $`(3,0)`이 들어 있다고 하자. 쌍에서는 첫 성분만 읽으므로 둘 다 3을 돌려준다. 한 번씩 증가시키면 각각 $`4`와 $`(4,1)`이 된다. 이번에도 둘 다 4를 돌려준다. 둘째 성분이 답에 영향을 준 적이 있는가?

*동기: 한 타입의 두 패키지.* [26장, §26.2](chapter-26/index.html#ch26-s2)는 인터페이스와 첫 번째 패키지를 다음과 같이 정의했다.

$$`T_{\mathrm c}=X\times((X\to X)\times(X\to\mathsf{Nat})),\qquad\mathit{Counter}=\{\exists X,T_{\mathrm c}\},\qquad\mathit{counter}=\{{*}\mathsf{Nat},v_0\}\ \mathsf{as}\ \mathit{Counter},`

여기서 $`v_0=\{0,\{\mathit{inc},\mathit{read}\}\}`, $`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`, $`\mathit{read}=\lambda x{:}\mathsf{Nat}.x`이다. 두 번째 패키지는 카운트를 쌍의 첫 성분에 담는다. 두 번째 성분도 증가 횟수를 세지만, 이를 읽는 연산은 없다.

$$`\mathit{inc}'=\lambda y{:}\mathsf{Nat}\times\mathsf{Nat}.\{\mathsf{succ}\ y.1,\ \mathsf{succ}\ y.2\},\qquad\mathit{read}'=\lambda y{:}\mathsf{Nat}\times\mathsf{Nat}.y.1,`

$$`v_0'=\{\{0,0\},\{\mathit{inc}',\mathit{read}'\}\},\qquad\mathit{counter}'=\{{*}\mathsf{Nat}\times\mathsf{Nat},v_0'\}\ \mathsf{as}\ \mathit{Counter}.`

[C.2–C.4](lambda-card/index.html#lambda-c2)의 타입 규칙으로 $`v_0'`은 타입 $`[X\mapsto\mathsf{Nat}\times\mathsf{Nat}]T_{\mathrm c}`를 얻고, T-Pack([C.7](lambda-card/index.html#lambda-c7))으로 $`\vdash\mathit{counter}':\mathit{Counter}`를 얻는다. 클라이언트 $`\mathsf{let}\ \{X,c\}=\mathit{counter}'\ \mathsf{in}\ c.2.2\ (c.2.1\ c.1)`은 $`\{\mathsf{succ}\ 0,\mathsf{succ}\ 0\}.1`에 이르고 이어 값 $`\mathsf{succ}\ 0`에 이른다. 26장 클라이언트가 $`\mathit{counter}`에서 하는 것과 정확히 같다.

*직관: “같은 카운트를 나타낸다”.* Nat을 집합 $`\mathbb N`으로, 쌍을 순서쌍으로 읽자. _자연수 카운터_는 시작값 $`0\in\mathbb N`, 증가 $`n\mapsto n+1`, 읽기 $`n\mapsto n`을 가진다. _쌍 카운터_는 시작값 $`(0,0)\in\mathbb N\times\mathbb N`, 증가 $`(a,b)\mapsto(a+1,b+1)`, 읽기 $`(a,b)\mapsto a`를 가진다. 수 $`n`과 쌍 $`(a,b)`는 $`n=a`일 때 같은 카운트를 나타낸다. 이를 다음과 같이 쓴다.

$$`n\approx(a,b)\iff n=a\qquad(n,a,b\in\mathbb N).`

따라서 $`3\approx(3,3)`이고 $`3\approx(3,0)`이기도 하다. 이 관계는 어떤 연산도 읽지 않는 두 번째 성분을 무시한다. $`0\approx(0,0)`이므로 시작값끼리 관계된다. 두 증가 연산은 관계된 원소를 관계된 원소로 보내고, 두 읽기 연산은 관계된 원소에서 같은 수를 낸다. [§31.4](chapter-31/index.html#ch31-s4)에서 이 사실들을 자세히 확인한다.

구현마다 열을 하나씩 두고, 관계된 원소를 같은 행에 적는 그림을 머릿속에 두자.

*표 31.1 (자연수 카운터와 쌍 카운터의 나란한 추적).*

:::table +header
*
  * 자연수 카운터
  * 쌍 카운터
  * $`\approx`로 관계되는가?
*
  * $`0`
  * $`(0,0)`
  * 그렇다
*
  * $`1` (한 번 증가한 뒤)
  * $`(1,1)`
  * 그렇다
*
  * 읽기 결과 $`1`
  * 읽기 결과 $`1`
  * 같은 수
:::

*클라이언트 트리: 항이 없는 첫 번째 클라이언트 언어.* 증가와 읽기만 하는 클라이언트는 항 없이 기술할 수 있다.

*정의 31.1 (클라이언트 트리와 관찰값).* *클라이언트 트리*(client tree)는 각 노드에서 클라이언트가 현재 카운트를 돌려주는지, 카운터를 증가시키고 계속하는지, 카운트가 0인지 검사하는지를 기록한다.

$$`k ::= \mathsf{done}\mid\mathsf{adv}\ k\mid\mathsf{test}\ k\ k`

$`A`를 함수 $`f:A\to A`(증가)와 $`g:A\to\mathbb N`(읽기)를 갖춘 집합이라 하자. 원소 $`d\in A`에서 시작한 트리 $`k`의 *관찰값*(counter observation) $`\mathrm{obs}(k,d)\in\mathbb N`은 $`k`에 대한 구조적 재귀로 정의한다.

$$`\begin{aligned}
\mathrm{obs}(\mathsf{done},d)&=g(d),\\
\mathrm{obs}(\mathsf{adv}\ k_1,d)&=\mathrm{obs}(k_1,f(d)),\\
\mathrm{obs}(\mathsf{test}\ k_1\ k_2,d)&=\mathrm{obs}(k_1,d)\text{ if }g(d)=0,\text{ and }\mathrm{obs}(k_2,d)\text{ otherwise.}
\end{aligned}`

$`f':A'\to A'`와 $`g':A'\to\mathbb N`를 갖춘 두 번째 집합 $`A'`에 대해서는, $`f'`와 $`g'`로 만든 관찰값을 $`\mathrm{obs}'`로 쓴다. 관찰값은 클라이언트가 볼 수 있는 수이며, [6장](chapter-06/index.html#ch06-s1)에서 프로그램 동치에 쓴 관찰과 같은 뜻이다.

*예 31.2 (검사하는 클라이언트).* $`k=\mathsf{test}\ (\mathsf{adv}\ \mathsf{done})\ \mathsf{done}`과 $`0`에서 시작하는 자연수 카운터를 보자. 읽은 값 $`g(0)`이 $`0`이므로

$$`\mathrm{obs}(k,0)=\mathrm{obs}(\mathsf{adv}\ \mathsf{done},0)=\mathrm{obs}(\mathsf{done},1)=1.`

$`(0,0)`에서 시작하는 쌍 카운터에서도 읽은 값이 $`0`이고, $`\mathrm{obs}'(k,(0,0))=\mathrm{obs}'(\mathsf{adv}\ \mathsf{done},(0,0))=\mathrm{obs}'(\mathsf{done},(1,1))=1`이다.

*보조정리 31.3 (관계된 원소에서 클라이언트 트리의 일치).* $`A,f,g`와 $`A',f',g'`를 정의 31.1과 같이 두고, $`R\subseteq A\times A'`라 하자. 다음을 가정한다.

* (a) 모든 $`d\in A`와 $`d'\in A'`에 대해, $`d\mathrel{R}d'`이면 $`f(d)\mathrel{R}f'(d')`이다.
* (b) 모든 $`d\in A`와 $`d'\in A'`에 대해, $`d\mathrel{R}d'`이면 $`g(d)=g'(d')`이다.

그러면 모든 클라이언트 트리 $`k`와 $`d\mathrel{R}d'`인 모든 $`d\in A`, $`d'\in A'`에 대해 $`\mathrm{obs}(k,d)=\mathrm{obs}'(k,d')`이다.

*증명 전략.* $`k`의 구조에 대해 귀납하자. 시작값에서만 관찰이 같다고 가정하면 어디서 막힐까? $`\mathsf{adv}\ k_1`을 만나면 새 쌍 $`(f(d),f'(d'))`에서 부분 트리를 실행한다. 시작값에만 적용할 수 있는 귀납가정으로는 이 쌍을 다룰 수 없다. 그래서 귀납 성질 안에서 관계된 _모든_ 쌍을 양화한다.

*증명.* 다음 귀납 성질로 $`k`에 대한 구조적 귀납법을 쓴다.

$$`Q(k)\coloneqq\forall d\in A,\ \forall d'\in A',\ d\mathrel{R}d'\Rightarrow\mathrm{obs}(k,d)=\mathrm{obs}'(k,d').`

1. *$`\mathsf{done}` 경우.* $`d\mathrel{R}d'`를 고정한다. 양변은 $`g(d)`와 $`g'(d')`이고, (b)에 의해 같다.
2. *$`\mathsf{adv}\ k_1` 경우*, 귀납가정 $`Q(k_1)`. $`d\mathrel{R}d'`를 고정한다. (a)에 의해 $`f(d)\mathrel{R}f'(d')`이다. 이 새 쌍에 $`Q(k_1)`을 적용하면 $`\mathrm{obs}(k_1,f(d))=\mathrm{obs}'(k_1,f'(d'))`를 얻고, 정의 31.1에 의해 이것이 곧 주장이다.
3. *$`\mathsf{test}\ k_1\ k_2` 경우*, 귀납가정 $`Q(k_1)`과 $`Q(k_2)`. $`d\mathrel{R}d'`를 고정한다. (b)에 의해 $`g(d)=g'(d')`이므로, $`g(d)=0`일 때, 그리고 오직 그 때에만 $`g'(d')=0`이고, 양변은 같은 부분 트리 $`k_i`를 고른다. $`(d,d')`에 $`Q(k_i)`를 적용하면 주장을 얻는다. $`\square`

두 카운터에 대해서는 $`R`로 $`\approx`를 잡고 $`0\approx(0,0)`에서 시작한다.

시작 상태를 나중에 정하면 트리 $`k`마다 함수 $`d\mapsto\mathrm{obs}(k,d)`를 얻는다. [32장](chapter-32/index.html#ch32-s0)에서는 이렇게 자식의 결과로 부모의 결과를 만드는 방식을 접기(fold)라고 부른다.

보조정리 31.3의 Lean 증명에서 `induction k generalizing s t`를 찾아보자. `generalizing s t` 덕분에 두 카운터를 한 번씩 증가시킨 뒤에도 귀납가정으로 관찰값을 비교할 수 있다.

:::disclosure
Lean 4 형식화 · CounterClients.simulation

```lean
namespace CounterClients
inductive Client where
  | read
  | next (rest : Client)
  | branchZero (yes no : Client)

def observe {S : Type} (step : S → S) (readout : S → Nat) :
    Client → S → Nat
  | .read, s => readout s
  | .next k, s => observe step readout k (step s)
  | .branchZero yes no, s =>
    if readout s = 0 then observe step readout yes s
    else observe step readout no s

theorem simulation {S T : Type} (ss : S → S) (ts : T → T)
    (sr : S → Nat) (tr : T → Nat) (R : S → T → Prop)
    (stepEq : ∀ s t, R s t → R (ss s) (ts t))
    (readEq : ∀ s t, R s t → sr s = tr t)
    (k : Client) (s : S) (t : T) (h : R s t) :
    observe ss sr k s = observe ts tr k t := by
  induction k generalizing s t with
  | read => exact readEq s t h
  | next k ih => exact ih _ _ (stepEq s t h)
  | branchZero yes no ihYes ihNo =>
    simp only [observe, readEq s t h]
    split
    · exact ihYes _ _ h
    · exact ihNo _ _ h
end CounterClients
```

생성자 `read`, `next`, `branchZero`는 각각 $`\mathsf{done}`, $`\mathsf{adv}`, $`\mathsf{test}`에 대응한다. 집합은 Lean 타입으로, 관계는 두 인자 술어로 표현한다. 전략: `induction k generalizing s t`가 바로 $`Q(k)`를 관계된 모든 쌍에 대해 양화하는 단계에 맞는다.

[CounterClients에서 전체 증명 보기](lean/CounterClients.html#simulation)
:::

# 타입과 항의 의미
%%%
tag := "ch31-s2"
%%%

*동기: 연산을 주고받는 클라이언트.* 클라이언트 트리는 연산을 함수에 넘길 수 없다. 다음 항은 그렇게 한다. 변수 $`\mathit{start}`, $`\mathit{tick}`, $`\mathit{get}`은 각각 시작값, 증가, 읽기를 나타낸다. 이 항은 인자를 두 번 적용하는 함수에 증가 연산을 넘긴다.

$$`t_{\mathrm h}=\mathit{get}\ (u\ \mathit{tick}),\qquad u=\lambda h{:}X\to X.\,h\ (h\ \mathit{start}).`

함수 $`u`는 숨겨진 타입 위의 연산을 받는다. 보조정리 31.3은 이에 대해 아무것도 말하지 않는다. 이런 클라이언트의 결과를 비교하기 위해 각 타입에는 집합을, 타입이 있는 각 항에는 그 집합의 원소를 대응시킨다.

*정의 31.4 (클라이언트 조각).* *클라이언트 조각*(client fragment)의 타입과 항은 다음과 같다.

$$`T ::= X\mid\mathsf{Nat}\mid T\to T\qquad\qquad t ::= x\mid\lambda x{:}T.t\mid t\ t`

여기서 $`X`는 고정된 타입 변수 하나다. 타입 판단 $`\Gamma\vdash t:T`는 [C.3](lambda-card/index.html#lambda-c3)의 T-Var, T-Abs, T-App으로 유도하며, 문맥은 항 변수만 묶는다. 타입 $`X`는 기저 타입처럼 행동하며, 패키지 열기([C.7](lambda-card/index.html#lambda-c7))의 본체 안에서 추상 타입을 나타낸다. *카운터 문맥*(counter context)은 다음과 같다.

$$`\Gamma_{\mathrm{ctr}}=\mathit{start}{:}X,\ \mathit{tick}{:}X\to X,\ \mathit{get}{:}X\to\mathsf{Nat}.`

*클라이언트 본문*(client body)은 조각의 어떤 타입 $`T`에 대해 $`\Gamma_{\mathrm{ctr}}\vdash t:T`인 항 $`t`다.

[26장](chapter-26/index.html#ch26-s2)의 클라이언트 $`\mathsf{let}\ \{X,c\}=p\ \mathsf{in}\ t_2`는 $`c.1`, $`c.2.1`, $`c.2.2`를 통해 패키지를 쓴다. $`t_2`가 $`c`를 이 세 꼴로만 쓰고 나머지는 조각 안에 있으면, 이들을 $`\mathit{start}`, $`\mathit{tick}`, $`\mathit{get}`으로 바꾸어 클라이언트 본문을 얻는다. 26장 본체 $`c.2.2\ (c.2.1\ c.1)`은 $`\mathit{get}\ (\mathit{tick}\ \mathit{start})`가 된다.

예를 들어 $`\Gamma_{\mathrm{ctr}}\vdash t_{\mathrm h}:\mathsf{Nat}`이다. T-Var와 T-App을 두 번 쓰면 $`\Gamma_{\mathrm{ctr}},h{:}X\to X\vdash h\ (h\ \mathit{start}):X`를 얻는다. T-Abs로 $`\Gamma_{\mathrm{ctr}}\vdash u:(X\to X)\to X`를 얻는다. $`\mathit{tick}:X\to X`와 T-App으로 $`u\ \mathit{tick}:X`를, $`\mathit{get}:X\to\mathsf{Nat}`과 T-App으로 Nat을 얻는다.

*정의 31.5 (타입과 항의 의미).* $`X`의 의미가 될 집합 $`A`를 정하자. 타입의 *의미*(meaning)는 집합이다.

$$`\llbracket X\rrbracket_A=A,\qquad\llbracket\mathsf{Nat}\rrbracket_A=\mathbb N,\qquad\llbracket T_1\to T_2\rrbracket_A=\text{the set of all functions from }\llbracket T_1\rrbracket_A\text{ to }\llbracket T_2\rrbracket_A.`

문맥 $`\Gamma`에 대한 $`A`에서의 *환경*(environment)은 $`\mathrm{dom}(\Gamma)` 위의 함수 $`\rho`로, $`\Gamma`의 각 바인딩 $`x{:}T`에 대해 $`\rho(x)\in\llbracket T\rrbracket_A`를 만족한다. 환경 $`\rho[x\mapsto d]`는 $`x`를 $`d`로 보내고 다른 모든 변수에서는 $`\rho`와 같다. $`\Gamma\vdash t:T`의 유도와 $`A`에서의 $`\Gamma`에 대한 환경 $`\rho`가 주어지면, *의미* $`\llbracket t\rrbracket_A\rho\in\llbracket T\rrbracket_A`를 유도에 대한 재귀로 정의한다.

$$`\begin{aligned}
\llbracket x\rrbracket_A\rho&=\rho(x)&&\textsf{T-Var}\\
\llbracket\lambda x{:}T_1.t_2\rrbracket_A\rho&=\text{the function }d\mapsto\llbracket t_2\rrbracket_A(\rho[x\mapsto d])\text{ on }\llbracket T_1\rrbracket_A&&\textsf{T-Abs}\\
\llbracket t_1\ t_2\rrbracket_A\rho&=(\llbracket t_1\rrbracket_A\rho)(\llbracket t_2\rrbracket_A\rho)&&\textsf{T-App}
\end{aligned}`

각 절은 올바른 집합의 원소를 준다. T-Var에서는 바인딩 $`x{:}T`로부터 $`\rho(x)\in\llbracket T\rrbracket_A`이다. T-Abs에서는 $`x\notin\mathrm{dom}(\Gamma)`([C.3](lambda-card/index.html#lambda-c3))이므로 각 $`d\in\llbracket T_1\rrbracket_A`에 대해 $`\rho[x\mapsto d]`가 $`\Gamma,x{:}T_1`에 대한 환경이고, 따라서 본체는 $`\llbracket T_2\rrbracket_A` 안에 의미를 가진다. T-App에서는 연산자가 $`\llbracket T_{11}\rrbracket_A`에서 $`\llbracket T_{12}\rrbracket_A`로 가는 함수를, 피연산자가 $`\llbracket T_{11}\rrbracket_A`의 원소를 뜻한다. 모든 함수를 허용하고 조각에 재귀가 없으므로, 타입이 있는 모든 항은 의미를 가진다. 의미는 항을 평가하지 않는다. 항을 집합 원소의 기술로 읽을 뿐이며, [9장](chapter-09/index.html#ch09)에서 말한 표시적 의미론의 작은 사례다.

*예 31.6 (두 카운터에서 $`t_{\mathrm h}`의 의미).* 두 카운터는 $`\Gamma_{\mathrm{ctr}}`에 대한 두 환경을 준다. 하나는 $`\mathbb N`에서, 하나는 $`\mathbb N\times\mathbb N`에서의 환경이다.

$$`\rho_{\mathrm N}:\quad\mathit{start}\mapsto 0,\quad\mathit{tick}\mapsto(n\mapsto n+1),\quad\mathit{get}\mapsto(n\mapsto n),`

$$`\rho_{\mathrm P}:\quad\mathit{start}\mapsto(0,0),\quad\mathit{tick}\mapsto((a,b)\mapsto(a+1,b+1)),\quad\mathit{get}\mapsto((a,b)\mapsto a).`

$`\rho_{\mathrm N}[h\mapsto\varphi]`에서 본체 $`h\ (h\ \mathit{start})`는 $`\varphi(\varphi(0))`을 뜻한다. 따라서 $`\llbracket u\rrbracket_{\mathbb N}\rho_{\mathrm N}`은 함수 $`\varphi\mapsto\varphi(\varphi(0))`이다. 이를 $`n\mapsto n+1`에 적용하면 $`2`를 얻고, 읽기로 $`\llbracket t_{\mathrm h}\rrbracket_{\mathbb N}\rho_{\mathrm N}=2`를 얻는다. 마찬가지로 $`\llbracket u\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}`는 $`\varphi'\mapsto\varphi'(\varphi'((0,0)))`이다. 증가 연산에 적용하면 $`(2,2)`를, 읽기로 $`\llbracket t_{\mathrm h}\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}=2`를 얻는다.

$`u`의 두 의미는 _서로 다른_ 집합 위의 함수이므로 같을 수 없다. 그런데도 $`t_{\mathrm h}`는 같은 수를 낸다. 다음 절에서는 $`u`의 두 의미 사이의 대응에 이름을 붙인다.

# 논리 관계와 기본 정리
%%%
tag := "ch31-s3"
%%%

두 집합 $`A,A'`와 관계 $`R\subseteq A\times A'`를 고정하자. 진행 중인 예에서는 $`A=\mathbb N`, $`A'=\mathbb N\times\mathbb N`이고 $`R`은 $`\approx`이다.

*정의 31.7 (이항 논리 관계).* 조각의 각 타입 $`T`에 대해 관계 $`R_T\subseteq\llbracket T\rrbracket_A\times\llbracket T\rrbracket_{A'}`를 $`T`에 대한 재귀로 정의한다.

$$`R_X=R,\qquad R_{\mathsf{Nat}}=\{(n,n)\mid n\in\mathbb N\},`

$$`\varphi\mathrel{R_{T_1\to T_2}}\varphi'\iff\text{for all }d\in\llbracket T_1\rrbracket_A\text{ and }d'\in\llbracket T_1\rrbracket_{A'},\ d\mathrel{R_{T_1}}d'\Rightarrow\varphi(d)\mathrel{R_{T_2}}\varphi'(d').`

족 $`(R_T)_T`를 $`R`로부터 만든 *논리 관계*(logical relation)라 한다. $`A`에서의 $`\Gamma`에 대한 환경 $`\rho`와 $`A'`에서의 $`\Gamma`에 대한 환경 $`\rho'`가 $`\Gamma`의 모든 바인딩 $`x{:}T`에 대해 $`\rho(x)\mathrel{R_T}\rho'(x)`를 만족하면 두 환경을 *관계된 환경*(related environments)이라 하고, $`\rho\mathrel{R_\Gamma}\rho'`로 쓴다.

$`X`에서 논리 관계는 고른 관계 자체다. Nat에서는 같음이다. 클라이언트가 관찰하는 것이 수이기 때문이다. 화살표 타입에서는 관계된 인자가 관계된 결과를 낸다고 말한다. 화살표 절은 더 작은 타입의 $`R_{T_1}`과 $`R_{T_2}`만 쓰므로, $`T`에 대한 재귀는 정초되어 있다—[30장](chapter-30/index.html#ch30-s3)의 단항 술어와 정확히 같은 사정이다.

$`R`로 $`\approx`를 잡고 $`R_T`를 $`\approx_T`로 쓰자. 화살표 절을 풀면, $`\rho_{\mathrm N}(\mathit{tick})\approx_{X\to X}\rho_{\mathrm P}(\mathit{tick})`는 두 증가 연산이 관계된 원소를 관계된 원소로 보낸다는 뜻이고, $`\rho_{\mathrm N}(\mathit{get})\approx_{X\to\mathsf{Nat}}\rho_{\mathrm P}(\mathit{get})`는 두 읽기 연산이 관계된 원소에서 같은 수를 낸다는 뜻이다. 이는 보조정리 31.3의 가정 (a)와 (b)이다. 따라서 $`\rho_{\mathrm N}\approx_{\Gamma_{\mathrm{ctr}}}\rho_{\mathrm P}`는 시작값이 관계되고 (a)와 (b)가 성립한다는 뜻이다.

*단항 논리 관계와 이항 논리 관계.* 정의 31.7의 관계는 [30장](chapter-30/index.html#ch30-s3)의 환원 가능성 술어와 같은 두 층 모양을 가진다. 표 31.2는 하나의 항이 두 해석으로 바뀔 때 무엇이 달라지는지 정리한다.

*표 31.2 (단항 논리 관계와 이항 논리 관계).*

:::table +header
*
  * 비교 축
  * 단항 논리 관계 ([30장](chapter-30/index.html))
  * 이항 논리 관계 (이 장)
*
  * 항수
  * 타입 $`T`의 항 _하나_에 대한 술어
  * 타입 $`T`의 의미 _둘_ 사이의 관계
*
  * 관계 맺는 대상
  * 전체 β-축약 $`\leadsto` 아래의 열린 항 또는 닫힌 항
  * 두 집합 해석에서의 의미 $`\llbracket t\rrbracket_A\rho`와 $`\llbracket t\rrbracket_{A'}\rho'`
*
  * 기저 절
  * $`R_{\mathsf B}=\mathrm{SN}` (모든 축약 경로가 유한)
  * $`X`: 고른 관계 $`R`; Nat: 같음
*
  * 화살표 절
  * $`t\in R_{T_1\to T_2}\iff\forall u\in R_{T_1}.\ t\,u\in R_{T_2}` (CR1을 통해 $`t\in\mathrm{SN}` 함의)
  * 관계된 인자가 관계된 결과를 낸다
*
  * 환경 / 치환
  * 환원 가능한 치환 $`\gamma\models\Gamma` ($`R_{T_i}`의 항들)
  * 관계된 환경 $`\rho\mathrel{R_\Gamma}\rho'`
*
  * 기본 결과
  * 타입이 있는 모든 항이 $`\gamma\models\Gamma` 아래에서 $`R_T`에 속한다 ([보조정리 30.13](chapter-30/index.html#ch30-s5))
  * 타입이 있는 모든 항은 자기 자신과 관계된다 (정리 31.8)
*
  * 목표 성질
  * STLC의 강정규화 ([정리 30.14](chapter-30/index.html#ch30-s5))
  * 표현 독립성 (따름정리 31.9)
*
  * 단순 귀납이 실패하는 이유
  * $`f\in\mathrm{SN}`은 $`f`를 호출하는 일에 대해 아무것도 말하지 않는다
  * 서로 다른 집합 $`A`, $`A'` 사이에서 같음은 의미가 없다
:::

두 증명 모두 가정을 만족하는 인자에서 함수를 시험하며, 둘 다 귀납 성질을 환경이나 치환에 대해 양화하도록 강화해야 한다.

*정리 31.8 (기본 정리).* 모든 집합 $`A,A'`, 모든 관계 $`R\subseteq A\times A'`, 클라이언트 조각에서의 $`\Gamma\vdash t:T`의 모든 유도, 그리고 $`A`에서의 $`\Gamma`에 대한 모든 환경 $`\rho`와 $`A'`에서의 $`\Gamma`에 대한 모든 환경 $`\rho'`에 대해, $`\rho\mathrel{R_\Gamma}\rho'`이면 $`\llbracket t\rrbracket_A\rho\mathrel{R_T}\llbracket t\rrbracket_{A'}\rho'`이다.

*증명 전략.* $`A`, $`A'`, $`R`을 고정하고 ($`t`나 $`T`가 아니라) 유도에 대한 귀납법을 쓴다. 정의 31.5의 의미가 유도에 대한 재귀로 정의되었으므로 그 절들이 경우와 맞아떨어진다. 성질은 관계된 모든 환경에 대해 양화해야 한다. 추상 경우에서는 원래 환경이 아니라 _확장된_ 두 환경 $`\rho[x\mapsto d]`와 $`\rho'[x\mapsto d']`에 귀납가정을 적용하기 때문이다. 이는 보조정리 31.3($`\mathsf{adv}` 경우), [30장, 보조정리 30.13](chapter-30/index.html#ch30-s5), 그리고 [3장, 정리 3.7](chapter-03/index.html#ch03-s2)의 일반화와 같은 구조다.

*증명.* 모든 유도 $`D`에 대해 유도에 대한 귀납법으로 다음 성질 $`P(D)`를 증명한다.

$$`P(D)\coloneqq\forall\rho,\rho',\ \rho\mathrel{R_\Gamma}\rho'\Rightarrow\llbracket t\rrbracket_A\rho\mathrel{R_T}\llbracket t\rrbracket_{A'}\rho',`

여기서 $`\Gamma,t,T`는 $`D`의 결론 $`\Gamma\vdash t:T`에서 읽고, $`\rho,\rho'`는 각각 $`A`와 $`A'`에서의 $`\Gamma`에 대한 환경을 범위로 한다.

*T-Var 경우.* 이때 $`t=x`이고 $`x{:}T`가 $`\Gamma`에 있다.

1. $`\rho\mathrel{R_\Gamma}\rho'`를 고정한다.
2. 정의 31.5에 의해 두 의미는 $`\rho(x)`와 $`\rho'(x)`이다.
3. 정의 31.7의 관계된 환경에 의해 $`\rho(x)\mathrel{R_T}\rho'(x)`이다.

*T-App 경우.* 이때 $`t=t_1\ t_2`, $`T=T_{12}`이고, 전제는 $`D_1:\Gamma\vdash t_1:T_{11}\to T_{12}`와 $`D_2:\Gamma\vdash t_2:T_{11}`이며, 귀납가정은 다음과 같다.

$$`\begin{aligned}
P(D_1)&:\quad\forall\rho,\rho',\ \rho\mathrel{R_\Gamma}\rho'\Rightarrow\llbracket t_1\rrbracket_A\rho\mathrel{R_{T_{11}\to T_{12}}}\llbracket t_1\rrbracket_{A'}\rho',\\
P(D_2)&:\quad\forall\rho,\rho',\ \rho\mathrel{R_\Gamma}\rho'\Rightarrow\llbracket t_2\rrbracket_A\rho\mathrel{R_{T_{11}}}\llbracket t_2\rrbracket_{A'}\rho'.
\end{aligned}`

1. $`\rho\mathrel{R_\Gamma}\rho'`를 고정한다.
2. $`P(D_1)`은 $`t_1`의 두 의미를 $`T_{11}\to T_{12}`에서 관계 짓고, $`P(D_2)`는 $`t_2`의 두 의미를 $`T_{11}`에서 관계 짓는다.
3. 2단계의 쌍에 정의 31.7의 화살표 절을 적용하면 $`(\llbracket t_1\rrbracket_A\rho)(\llbracket t_2\rrbracket_A\rho)\mathrel{R_{T_{12}}}(\llbracket t_1\rrbracket_{A'}\rho')(\llbracket t_2\rrbracket_{A'}\rho')`를 얻는다.
4. 정의 31.5에 의해 이들은 $`t_1\ t_2`의 두 의미다.

*T-Abs 경우.* 이때 $`t=\lambda x{:}T_1.t_2`, $`T=T_1\to T_2`이고, 전제는 $`D_2:\Gamma,x{:}T_1\vdash t_2:T_2`이며, 귀납가정은 다음과 같다.

$$`P(D_2):\quad\forall\eta,\eta',\ \eta\mathrel{R_{\Gamma,x:T_1}}\eta'\Rightarrow\llbracket t_2\rrbracket_A\eta\mathrel{R_{T_2}}\llbracket t_2\rrbracket_{A'}\eta'.`

1. $`\rho\mathrel{R_\Gamma}\rho'`를 고정한다. 화살표 절에 의해 보여야 할 것은 다음이다: $`d\mathrel{R_{T_1}}d'`인 모든 $`d\in\llbracket T_1\rrbracket_A`와 $`d'\in\llbracket T_1\rrbracket_{A'}`에 대해 $`\llbracket t_2\rrbracket_A(\rho[x\mapsto d])\mathrel{R_{T_2}}\llbracket t_2\rrbracket_{A'}(\rho'[x\mapsto d'])`. 이런 $`d`와 $`d'`를 고정한다.
2. 확장된 두 환경은 $`\Gamma,x{:}T_1`에서 관계된다. $`x`에서는 $`T_1`에서 관계된 $`d`와 $`d'`를 준다. $`\Gamma`의 각 바인딩 $`y{:}S`에서는 $`y\neq x`이므로 $`\rho(y)`와 $`\rho'(y)`를 주고, $`\rho\mathrel{R_\Gamma}\rho'`이므로 이들은 $`S`에서 관계된다.
3. $`\eta=\rho[x\mapsto d]`, $`\eta'=\rho'[x\mapsto d']`로 $`P(D_2)`를 적용하면 1단계의 주장을 얻는다. $`\square`

`TypedCounter.fundamental`에서 `apply ih (extend ρ x) (extend η y)`가 정리 31.8의 람다 추상 경우 3단계다. 본문에 대한 귀납가정에 확장한 두 환경을 넘긴다.

:::disclosure
Lean 4 형식화 · TypedCounter.fundamental

```lean
namespace TypedCounter

inductive Ty where
  | rep | nat | arr (a b : Ty)

def Val (S : Type) : Ty → Type
  | .rep => S
  | .nat => Nat
  | .arr a b => Val S a → Val S b

def Rel {S T : Type} (R : S → T → Prop) :
    (a : Ty) → Val S a → Val T a → Prop
  | .rep => R
  | .nat => Eq
  | .arr a b => fun f g =>
      ∀ x y, Rel R a x y → Rel R b (f x) (g y)

inductive Var : List Ty → Ty → Type where
  | here : Var (a :: Γ) a
  | there : Var Γ a → Var (b :: Γ) a

inductive Term : List Ty → Ty → Type where
  | var : Var Γ a → Term Γ a
  | lam : Term (a :: Γ) b → Term Γ (.arr a b)
  | app : Term Γ (.arr a b) → Term Γ a → Term Γ b

abbrev Env (S : Type) (Γ : List Ty) :=
  ∀ {a}, Var Γ a → Val S a

def extend (ρ : Env S Γ) (x : Val S a) : Env S (a :: Γ)
  | _, .here => x
  | _, .there i => ρ i

def denote {S : Type} : Term Γ a → Env S Γ → Val S a
  | .var i, ρ => ρ i
  | .lam body, ρ => fun x => denote body (extend ρ x)
  | .app f u, ρ => denote f ρ (denote u ρ)

def EnvRel (R : S → T → Prop) (ρ : Env S Γ) (η : Env T Γ) :=
  ∀ {a} (i : Var Γ a), Rel R a (ρ i) (η i)

theorem fundamental (R : S → T → Prop) (e : Term Γ a)
    (ρ : Env S Γ) (η : Env T Γ) (h : EnvRel R ρ η) :
    Rel R a (denote e ρ) (denote e η) := by
  induction e with
  | var i => exact h i
  | app f u ihf ihu => exact ihf ρ η h _ _ (ihu ρ η h)
  | lam body ih =>
    intro x y hxy
    apply ih (extend ρ x) (extend η y)
    intro t i
    cases i with
    | here => exact hxy
    | there j => exact h j

end TypedCounter
```

타입 유도는 문맥과 타입을 지표로 갖는 `Term`으로 직접 표현한다. 변수는 가장 최근 바인딩부터 센 위치로 나타내므로 이름은 아무 역할도 하지 않는다. `Val`, `Rel`, `extend`, `denote`, `EnvRel`은 정의 31.5와 31.7을 따른다. 전략: 내재적으로 타입이 붙은 항에 대한 귀납이다. `lam` 경우에서는 `extend ρ x`와 `extend η y`에 귀납가정을 적용하며, 이는 추상 경우의 3단계에 그대로 대응한다.

[TypedCounter에서 전체 증명 보기](lean/TypedCounter.html#fundamental)
:::

# 표현 독립성
%%%
tag := "ch31-s4"
%%%

추상 타입의 두 구현에서 모든 클라이언트가 같은 관찰 결과를 내면, 두 구현은 *표현 독립성*(representation independence)을 만족한다. 여기서 카운터의 구현은 $`\Gamma_{\mathrm{ctr}}`에 대한 환경이고, 타입 Nat인 클라이언트 본문의 관찰 결과는 그 의미, 곧 하나의 수다.

*따름정리 31.9 (표현 독립성).* $`\rho`와 $`\rho'`를 각각 집합 $`A`와 $`A'`에서의 $`\Gamma_{\mathrm{ctr}}`에 대한 환경이라 하고, $`R\subseteq A\times A'`라 하자. 다음을 가정한다.

* (i) $`\rho(\mathit{start})\mathrel{R}\rho'(\mathit{start})`;
* (ii) $`d\mathrel{R}d'`인 모든 $`d\in A`와 $`d'\in A'`에 대해 $`\rho(\mathit{tick})(d)\mathrel{R}\rho'(\mathit{tick})(d')`;
* (iii) $`d\mathrel{R}d'`인 모든 $`d\in A`와 $`d'\in A'`에 대해 $`\rho(\mathit{get})(d)=\rho'(\mathit{get})(d')`.

그러면 $`\Gamma_{\mathrm{ctr}}\vdash t:\mathsf{Nat}`인 모든 클라이언트 본문 $`t`에 대해 $`\llbracket t\rrbracket_A\rho=\llbracket t\rrbracket_{A'}\rho'`이다. 또한 $`\rho_{\mathrm N}`, $`\rho_{\mathrm P}`, $`\approx`에 대해 (i)–(iii)이 성립한다.

*증명 전략.* 정의 31.7로 $`\rho\mathrel{R_{\Gamma_{\mathrm{ctr}}}}\rho'`를 풀면 글자 그대로 (i)–(iii)이다. 그다음 관계가 같음인 타입 Nat에서 정리 31.8을 적용한다. 남은 일은 두 구체적 카운터에 대해 (i)–(iii)을 확인하는 것이고, 자명하지 않은 것은 증가 연산 하나뿐이다.

*증명.*

1. 정의 31.7에 의해 $`\rho\mathrel{R_{\Gamma_{\mathrm{ctr}}}}\rho'`는 $`\rho(\mathit{start})\mathrel{R_X}\rho'(\mathit{start})`, $`\rho(\mathit{tick})\mathrel{R_{X\to X}}\rho'(\mathit{tick})`, $`\rho(\mathit{get})\mathrel{R_{X\to\mathsf{Nat}}}\rho'(\mathit{get})`를 요구한다.
2. $`R_X=R`이고 $`R_{\mathsf{Nat}}`이 같음이므로, 화살표 절에 의해 이 세 요구는 (i), (ii), (iii)이 된다. 따라서 $`\rho\mathrel{R_{\Gamma_{\mathrm{ctr}}}}\rho'`이다.
3. $`\Gamma=\Gamma_{\mathrm{ctr}}`, $`T=\mathsf{Nat}`으로 정리 31.8을 쓰면 $`\llbracket t\rrbracket_A\rho\mathrel{R_{\mathsf{Nat}}}\llbracket t\rrbracket_{A'}\rho'`를 얻고, 이것이 주장한 등식이다.

남은 것은 $`\rho_{\mathrm N}`, $`\rho_{\mathrm P}`, $`\approx`에 대해 (i)–(iii)을 확인하는 일이다.

*증가 연산 (ii).* $`\rho_{\mathrm N}(\mathit{tick})\approx_{X\to X}\rho_{\mathrm P}(\mathit{tick})`를 보인다.

4. 여기서 $`A=\mathbb N`, $`A'=\mathbb N\times\mathbb N`이다. $`n\approx(a,b)`인 $`n\in\mathbb N`과 $`(a,b)\in\mathbb N\times\mathbb N`을 고정한다. $`\approx`의 정의에 의해 $`n=a`이다.
5. $`\rho_{\mathrm N}`과 $`\rho_{\mathrm P}`의 정의에 의해 $`\rho_{\mathrm N}(\mathit{tick})(n)=n+1`이고 $`\rho_{\mathrm P}(\mathit{tick})(a,b)=(a+1,b+1)`이다.
6. $`\approx`의 정의에 의해, $`n+1\approx(a+1,b+1)`은 $`n+1=a+1`과 동치이다.
7. 4단계의 $`n=a`로부터 $`n+1=a+1`이다. 따라서 $`n+1\approx(a+1,b+1)`이다.
8. 수 $`n,a,b`는 임의였으므로 (ii)가 성립한다.

*시작값 (i).* $`0=0`이므로 $`0\approx(0,0)`이다.

*읽기 연산 (iii).* $`n\approx(a,b)`를 고정하면 $`n=a`이다. 그러면 $`\rho_{\mathrm N}(\mathit{get})(n)=n`이고 $`\rho_{\mathrm P}(\mathit{get})(a,b)=a`이며, 둘은 같다. $`\square`

`repIndep`의 증명이 왜 `fundamental R e ρ η h` 한 줄로 끝날까? 따름정리 31.9에서 클라이언트는 자연수를 돌려준다. 이 결과 타입에서는 두 값이 관계된다는 말이 곧 두 값이 같다는 뜻이다.

:::disclosure
Lean 4 형식화 · TypedCounter.repIndep 및 natPair\_envRel

```lean
namespace TypedCounter

def ctr : List Ty := [.arr .rep .nat, .arr .rep .rep, .rep]

theorem repIndep (R : S → T → Prop) (e : Term ctr .nat)
    (ρ : Env S ctr) (η : Env T ctr) (h : EnvRel R ρ η) :
    denote e ρ = denote e η :=
  fundamental R e ρ η h

def mkCounterEnv {S : Type} (start : S)
    (tick : S → S) (get : S → Nat) : Env S ctr
  | _, .here => get
  | _, .there .here => tick
  | _, .there (.there .here) => start

def natCounterEnv : Env Nat ctr :=
  mkCounterEnv 0 (fun n => n + 1) (fun n => n)

def pairCounterEnv : Env (Nat × Nat) ctr :=
  mkCounterEnv (0, 0) (fun p => (p.1 + 1, p.2 + 1))
    (fun p => p.1)

theorem natPair_envRel :
    EnvRel (fun (n : Nat) (p : Nat × Nat) => n = p.1)
      natCounterEnv pairCounterEnv := by
  intro a i
  cases i with
  | here =>
    intro n p h
    exact h
  | there j =>
    cases j with
    | here =>
      intro n p h
      exact congrArg (· + 1) h
    | there k =>
      cases k with
      | here => rfl
      | there m => cases m

theorem natPair_repIndep (e : Term ctr .nat) :
    denote e natCounterEnv = denote e pairCounterEnv :=
  repIndep _ e natCounterEnv pairCounterEnv natPair_envRel

end TypedCounter
```

`ctr`은 `get`, `tick`, `start`를 최근 바인딩 순으로 인코딩한 $`\Gamma_{\mathrm{ctr}}`이다. `repIndep`은 `.nat`에서 `fundamental`을 인스턴스화하고(여기서 `Rel R .nat`은 `Eq`이다), `natPair_envRel`은 세 문맥 변수에 대한 경우 분석으로 (iii), (ii), (i)를 검증한다.

[`repIndep`](lean/TypedCounter.html#repIndep) · [`natPair_envRel`](lean/TypedCounter.html#natPair_envRel)
:::

$`t_{\mathrm h}`에 대해 따름정리 31.9는 양변을 계산하지 않고도 $`\llbracket t_{\mathrm h}\rrbracket_{\mathbb N}\rho_{\mathrm N}=\llbracket t_{\mathrm h}\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}`를 준다. 예 31.6에서는 양쪽 모두 $`2`로 계산했다. 증명 안에서 정리 31.8은 $`u`의 두 의미를 $`(X\to X)\to X`에서 관계 짓는다. 즉 함수 $`\varphi\mapsto\varphi(\varphi(0))`과 $`\varphi'\mapsto\varphi'(\varphi'((0,0)))`은 관계된 증가 연산을 관계된 원소로 보낸다(연습문제 31.1).

*범위, 반례, 다음 장으로의 다리.* 따름정리 31.9에서 클라이언트에 대한 양화사의 범위는 정의 31.4의 타입이 있는 조각이다. 그 안에서 클라이언트는 주어진 연산으로 숨겨진 타입을 다룰 수 있고, 연산을 고계 함수에 넘길 수도 있다. 숨겨진 타입 $`X`에서 두 표현은 관계되기만 하면 되고, 관찰 가능한 타입 Nat에서 관계는 같음이다.

*예 31.10 (따름정리 31.9의 네 가지 한계).*

1. *결과 타입이 중요하다.* 클라이언트 본문 $`\mathit{start}`는 타입 $`X`를 가진다. 정리 31.8은 $`0\approx(0,0)`만 주며, 두 의미—수와 쌍—는 다르다. [26장](chapter-26/index.html#ch26)의 탈출 조건은 결과 타입에 $`X`가 나타나는 클라이언트를 모두 거부한다. $`X`가 없는 타입 $`T`에서는 관계 $`R_T`가 같음이므로(연습문제 31.3), 탈출 조건을 만족하는 타입의 모든 클라이언트 본문은 관계된 환경에서 같은 의미를 가진다.
2. *평가가 아니라 의미다.* 따름정리는 의미를 비교한다. 모든 클라이언트가 $`\mathit{counter}`와 $`\mathit{counter}'`에서 같은 값으로 _평가_된다고 결론 내리려면, 평가가 의미를 계산한다는 사실도 필요하다. [35–36장](chapter-35/index.html)은 PCF에 대해 이런 정리, 곧 계산적 적절성을 증명한다. 26장 클라이언트에서는 둘이 일치한다. 이 클라이언트는 두 패키지에서 모두 $`\mathsf{succ}\ 0`으로 평가되고, 그 본문 $`\mathit{get}\ (\mathit{tick}\ \mathit{start})`는 두 환경에서 모두 $`1`을 뜻한다.
3. *조각이 작다.* 수와 쌍은 각각 정리 31.8의 증명에 경우를 더한다(연습문제 31.3과 31.4). 재귀에는 [33–34장](chapter-33/index.html)의 영역이 필요하다. $`\mathsf{fix}`([21장](chapter-21/index.html#ch21))가 있으면 항이 발산할 수 있고, “모든 함수의 집합”으로는 더 이상 모든 항에 의미를 줄 수 없다. 타입 추상화에는 양화된 타입의 관계적 해석이 필요하다(더 읽을거리 참조).
4. *관계를 찾아야 한다.* 정리 31.8은 모든 $`R`에 대해 성립하지만, 따름정리에는 (i)–(iii)을 만족하는 $`R`이 필요하다. 타입 Nat인 어떤 클라이언트 본문이 $`\rho`와 $`\rho'`에서 다른 의미를 가지면, 그런 관계는 존재하지 않는다. $`\rho_{\mathrm Z}`를 $`\mathit{get}`이 항상 $`0`인 것만 빼고 $`\rho_{\mathrm P}`와 같게 두면, $`\mathit{get}\ (\mathit{tick}\ \mathit{start})`는 $`1` 대 $`0`을 뜻한다(연습문제 31.2).

*32장으로 가는 다리.* 관계 $`R_T`는 타입에 대한 재귀로 정의했고, 보조정리 31.3은 관찰값이 접기인 클라이언트 트리에 대한 구조적 귀납법으로 증명했다. [32장](chapter-32/index.html#ch32)은 이 두 번째 패턴을 정밀하게 만든다. 클라이언트 트리, 식, 그리고 그 관찰값은 초기 대수의 사례이며, “초기 대수에서 나가는 대수 준동형은 유일하다”는 사실이 $`\mathrm{obs}` 같은 구조적 재귀가 잘 정의되는 이유를 설명한다. 그다음 [33–36장](chapter-33/index.html)은 논리 관계로 돌아와, 이번에는 영역 원소와 닫힌 PCF 항 사이의 관계로 계산적 적절성—위 한계 2에서 빠진 고리—을 증명한다.

# 연습문제
%%%
tag := "ch31-s5"
number := false
%%%

*31.1.* $`u=\lambda h{:}X\to X.\,h\ (h\ \mathit{start})`라 하자. (a) 정의 31.7로부터 직접 $`\llbracket u\rrbracket_{\mathbb N}\rho_{\mathrm N}\approx_{(X\to X)\to X}\llbracket u\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}`를 보여라. (b) 클라이언트 본문 $`\mathit{tick}\ \mathit{start}`에 대해 정리 31.8은 무엇을 주는가? 그것은 등식인가?

*31.2.* $`\rho_{\mathrm Z}`가 $`\rho_{\mathrm Z}(\mathit{get})`이 상수 함수 $`(a,b)\mapsto 0`인 것만 빼고 $`\rho_{\mathrm P}`와 같다고 하자. (a) $`\rho_{\mathrm N}`과 $`\rho_{\mathrm Z}`에서 의미가 다른 타입 Nat의 클라이언트 본문을 찾아라. (b) $`\rho_{\mathrm N}`과 $`\rho_{\mathrm Z}`에 대해 따름정리 31.9의 (i)–(iii)을 만족하는 관계 $`R\subseteq\mathbb N\times(\mathbb N\times\mathbb N)`가 존재하지 않음을 결론지어라. (c) $`R`이 $`\approx`일 때, 어떤 조건이 어느 쌍에서 실패하는가?

*31.3.* (a) $`T`에 대한 귀납으로 다음을 보여라: $`X`가 $`T`에 나타나지 않으면 $`\llbracket T\rrbracket_A=\llbracket T\rrbracket_{A'}`이고 $`R_T`는 이 집합 위의 같음이다. (b) [C.2](lambda-card/index.html#lambda-c2)의 상수 $`0`과 꼴 $`\mathsf{succ}\ t`를 규칙 T-Zero, T-Succ 및 의미 $`\llbracket 0\rrbracket_A\rho=0`, $`\llbracket\mathsf{succ}\ t_1\rrbracket_A\rho=\llbracket t_1\rrbracket_A\rho+1`과 함께 조각에 더하라. 정리 31.8의 새 두 경우를 증명하라.

*31.4.* [C.4](lambda-card/index.html#lambda-c4)의 곱 타입 $`T\times T`, 쌍, 사영을 $`\llbracket T_1\times T_2\rrbracket_A=\llbracket T_1\rrbracket_A\times\llbracket T_2\rrbracket_A`와 함께 조각에 더하라. $`R_{T_1\times T_2}`의 절을 제시하고 T-Pair와 T-Proj1 경우를 증명하라. 그다음 §31.1의 두 패키지가 문맥 $`c{:}T_{\mathrm c}`에 대해 관계된 환경을 줌을 보여라.

*31.5 (단항 대 이항).* $`A'=A`로 두고 $`R`을 $`A` 위의 같음 관계라 하자. (a) $`T`에 대한 구조적 귀납법으로 $`R_T`가 $`\llbracket T\rrbracket_A` 위의 같음 관계임을 보여라(모든 $`\varphi,\varphi'\in\llbracket T\rrbracket_A`에 대해 $`\varphi\mathrel{R_T}\varphi'`일 필요충분조건은 $`\varphi=\varphi'`이다). (b) [30장](chapter-30/index.html)의 단항 술어와 비교하라: $`\llbracket T\rrbracket_A` 위의 단항 술어 $`S_T`가 주어졌을 때, $`S_T`에 속함을 부호화하는 $`\llbracket T\rrbracket_A\times\llbracket T\rrbracket_A` 위의 이항 관계는 무엇인가?

*심화 문제.* 타입 $`\mathit{Counter}`의 세 번째 패키지는 표현 Nat, 시작값 $`\mathsf{succ}\ 0`, 증가 $`\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`, 읽기 $`\lambda x{:}\mathsf{Nat}.\mathsf{pred}\ x`를 가진다. 집합으로는 시작값 $`1`, 증가 $`m\mapsto m+1`, 읽기는 $`m\geq 1`일 때 $`m\mapsto m-1`이고 $`0\mapsto 0`이다. 자연수 카운터와 이 카운터 사이에서 (i)–(iii)을 만족하는 관계를 찾고, 클라이언트 트리와 클라이언트 본문에 대해 결론을 내려라. $`\mathbb N` 위의 같음은 이런 관계인가?

::::proofExercise
카운터 (§31.4). 두 구현을 환경 $`\rho_{\mathrm N}`(표현 $`\mathbb N`)과 $`\rho_{\mathrm P}`(표현 $`\mathbb N\times\mathbb N`)로, 관계를 $`n\approx(a,b)\iff n=a`로 적어라. 두 증가 연산이 $`X\to X`에서 관계됨을 번호 매긴 다섯 단계로 증명하라. 시작값과 읽기 연산은 각각 한 줄이면 된다.

:::disclosure
증명 개요

각 타입에 집합을, 타입이 있는 각 항에 그 집합의 원소를 대응시킨다(정의 31.5). $`R`을 모든 타입으로 끌어올린다: $`X`에서는 $`R` 자체, Nat에서는 같음, 화살표 타입에서는 관계된 인자가 관계된 결과를 낸다(정의 31.7). 정리 31.8은 유도에 대한 귀납법으로 증명한다. 추상 경우에서 확장된 두 환경에 귀납가정을 적용하므로, 귀납 성질은 관계된 환경에 대해 양화한다. 따름정리 31.9에서 세 조건은 두 환경이 관계된다는 말과 정확히 같고, Nat에서의 관계는 같음이다.
:::
::::

# 세미나 읽기
%%%
tag := "ch31-s6"
number := false
%%%

*정의 · 10분.* 두 카운터를 $`\rho_{\mathrm N}`과 $`\rho_{\mathrm P}`로, 관계를 $`\approx`로 적는다. $`X`, Nat, $`X\to X`에 대해 $`\llbracket T\rrbracket_A`를 적는다. 두 환경에서 $`t_{\mathrm h}`의 의미를 계산한다(예 31.6). [30장](chapter-30/index.html)을 떠올리도록 표 31.2를 보조 칠판에 붙여 둔다.

*공동 증명 · 30분.* 정의 31.7을 적고 $`X\to X`와 $`X\to\mathsf{Nat}`에서 푼다. 따름정리 31.9의 증가 경우(4–8단계), 시작값과 읽기를 각각 한 줄로, 그리고 $`t_{\mathrm h}`에 대한 정리 31.8의 적용을 증명한다. 시간이 남으면 정리 31.8의 추상 경우를, 확장된 두 환경을 칠판에 그대로 둔 채 진행한다. 이 두 경우가 칠판 핵심이며, 변수·적용 경우와 보조정리 31.3은 독학 읽기로 지정한다.

*증명 검토 · 20분.* 연습문제 31.2를 푼다: 쌍 카운터의 읽기를 상수 0 함수로 바꾸고 실패하는 조건을 찾는다. 보조정리 31.3의 $`\mathsf{adv}\ k_1` 경우와 비교하며, 정리 31.8의 귀납 성질이 왜 환경에 대해 양화하는지 설명한다. 더 읽을거리의 System F 언급은 선택 사항이다.

*진행자 힌트.* 구현마다 열을 하나씩 두고 관계된 원소를 같은 행에 적는다. 화살표 타입에서 관계를 확인하려면, 관계된 인자 한 행을 잡고 관계된 결과 한 행을 만들어 낸다.

# 해답과 더 읽을거리
%%%
tag := "ch31-s7"
number := false
%%%

*31.1.* (a) $`\llbracket u\rrbracket_{\mathbb N}\rho_{\mathrm N}`은 $`\varphi\mapsto\varphi(\varphi(0))`이고 $`\llbracket u\rrbracket_{\mathbb N\times\mathbb N}\rho_{\mathrm P}`는 $`\varphi'\mapsto\varphi'(\varphi'((0,0)))`이다. $`\varphi\approx_{X\to X}\varphi'`를 고정한다. $`0\approx(0,0)`이므로 화살표 절에서 $`\varphi(0)\approx\varphi'((0,0))`을 얻고, 다시 적용하면 $`\varphi(\varphi(0))\approx\varphi'(\varphi'((0,0)))`을 얻는다. 이것이 $`(X\to X)\to X`에서의 화살표 절이다. (b) $`\Gamma_{\mathrm{ctr}}\vdash\mathit{tick}\ \mathit{start}:X`이므로 정리 31.8은 $`1\approx(1,1)`을 준다. 두 의미는 수와 쌍이며 같지 않다. 이 값의 타입에 $`X`가 나타나므로 클라이언트는 이를 돌려줄 수 없다.

*31.2.* (a) $`\mathit{get}\ (\mathit{tick}\ \mathit{start})`는 $`\rho_{\mathrm N}`에서 $`1`을, $`\rho_{\mathrm Z}`에서 $`0`을 뜻한다. (b) 어떤 $`R`이 (i)–(iii)을 만족한다면 따름정리 31.9로부터 $`1=0`을 얻는다. (c) $`\rho_{\mathrm Z}`는 $`\mathit{start}`와 $`\mathit{tick}`에서 $`\rho_{\mathrm P}`와 같으므로 (i)과 (ii)는 §31.4에서처럼 성립한다. (iii)은 $`1\approx(1,1)`에서 실패한다: 왼쪽 읽기는 $`1`, 오른쪽 읽기는 $`0`이다. 쌍 $`0\approx(0,b)`에서는 성립한다.

*31.3.* (a) $`X`가 $`T`에 나타나지 않으면 $`T`는 Nat이거나, 어느 쪽에도 $`X`가 없는 $`T=T_1\to T_2`이다. Nat이면 두 집합이 모두 $`\mathbb N`이고 $`R_{\mathsf{Nat}}`은 같음이다. 화살표이면 귀납가정에서 $`\llbracket T_i\rrbracket_A=\llbracket T_i\rrbracket_{A'}`이고 $`R_{T_i}`가 같음이다($`i=1,2`). 따라서 두 함수 집합이 일치하고, $`\varphi\mathrel{R_{T_1\to T_2}}\varphi'`는 모든 $`d`에 대해 $`\varphi(d)=\varphi'(d)`라는 뜻이다. 같은 집합 위의 두 함수는 모든 점에서 일치할 때, 그리고 오직 그 때에만 같다. (b) T-Zero: 두 의미가 모두 $`0`이고 Nat에서 관계된다. T-Succ: 전제의 타입이 Nat이므로 관계된 $`\rho,\rho'`에 대해 귀납가정에서 $`\llbracket t_1\rrbracket_A\rho=\llbracket t_1\rrbracket_{A'}\rho'`를 얻는다. 1을 더하면 같은 수가 된다.

*31.4.* $`(d_1,d_2)\mathrel{R_{T_1\times T_2}}(d_1',d_2')`를 $`d_1\mathrel{R_{T_1}}d_1'`이고 $`d_2\mathrel{R_{T_2}}d_2'`일 때, 그리고 오직 그 때에만 성립하도록 정의한다. 쌍 $`\{t_1,t_2\}`는 $`(\llbracket t_1\rrbracket_A\rho,\llbracket t_2\rrbracket_A\rho)`를 뜻하고, $`t_1.1`은 $`\llbracket t_1\rrbracket_A\rho`의 첫 성분을 뜻한다. T-Pair: 두 귀납가정이 성분들을 관계 짓는다. T-Proj1: 귀납가정이 쌍들을 관계 짓고, 곱 절이 그 첫 성분들을 관계 짓는다. $`c{:}T_{\mathrm c}`에 대해 두 환경은 $`c`를 $`(0,(n\mapsto n+1,\ n\mapsto n))`과 $`((0,0),((a,b)\mapsto(a+1,b+1),\ (a,b)\mapsto a))`로 보낸다. 곱 절과 화살표 절에 의해 이들은 (i)–(iii)이 성립할 때, 그리고 오직 그 때에만 $`T_{\mathrm c}`에서 관계되며, 이는 §31.4에서 확인했다.

*31.5.* (a) $`A'=A`이고 $`R`이 $`A` 위의 같음이면 연습문제 31.3(a)가 $`X`를 포함한 모든 타입으로 확장된다. $`X`와 $`\mathsf{Nat}`에서 $`R_T`는 같음이고, $`T_1\to T_2`에서는 귀납가정으로 $`R_{T_1}`과 $`R_{T_2}`가 같음이므로 $`\varphi\mathrel{R_{T_1\to T_2}}\varphi'`는 $`\forall d.\ \varphi(d)=\varphi'(d)`, 곧 함수 외연성에 의해 $`\varphi=\varphi'`이다. (b) 단항 술어 $`S_T`는 대각선으로 제한한 이항 관계 $`\{(d,d)\mid S_T(d)\}`에 대응한다. 이렇게 이항 관계는 단항 관계를 표현할 수 있지만, 그 역은 성립하지 않는다.

*심화 문제.* $`m=n+1`일 때 $`n`과 $`m`을 관계 짓는다. (i) $`0`은 $`1`과 관계된다. (ii) $`m=n+1`이면 $`m+1=(n+1)+1`이다. (iii) $`m=n+1`이면 $`m\geq 1`이고 오른쪽 읽기는 $`m-1=n`, 곧 왼쪽 읽기를 준다. 보조정리 31.3과 따름정리 31.9가 적용된다. $`0\neq 1`이므로 같음은 (i)을 만족하지 않는다. 두 표현 집합이 모두 $`\mathbb N`이므로, 어떤 원소들이 같은 카운트를 나타내는지 기록하는 것은 집합이 아니라 관계다.

*더 읽을거리 · System F.* 정리 31.8은 단 하나의 타입 변수 $`X`에 관계 $`R`을 주고 Nat은 고정한다. Reynolds의 추상화 정리는 이를 System F([26장](chapter-26/index.html#ch26))로 확장한다. $`\forall`나 $`\exists`로 묶인 각 타입 변수는 임의의 관계로 해석하고, 화살표 절은 정의 31.7 그대로 둔다. 전칭 타입의 두 값은 모든 두 타입과 그 사이의 모든 관계에 대해 인스턴스들이 관계될 때 관계된다. 존재 타입의 두 패키지는 표현들 사이의 어떤 관계가 성분들을 관계 지을 때 관계된다—따름정리 31.9를 논리 관계 안에 녹여 넣은 것이다. System F 전체에서는 타입의 의미가 더 이상 단순한 집합일 수 없으며, 보통 평가를 통해 닫힌 항 위의 관계로 정의한다. 예: 재귀가 없는 System F에서 $`\forall X.X\to X` 타입의 닫힌 항 $`p`를 보자. 임의의 타입과 그 값 $`a`, 그리고 $`a`를 오직 $`a`와만 관계 짓는 관계를 고정한다. $`p`의 두 인스턴스는 $`X\to X`에서 관계되므로 둘 다 $`a`에 적용하면 관계된 결과, 즉 둘 다 $`a`를 얻는다. $`p`는 항등 함수처럼 행동한다. Pfenning의 강의 노트가 이 흐름으로 표현 독립성과 매개변수성을 전개한다. [Pfenning, Representation Independence, §1.](https://www.cs.cmu.edu/~fp/courses/15814-f25/lectures/16-independence.pdf) [Pfenning, Parametricity.](https://www.cs.cmu.edu/~fp/courses/15814-f19/lectures/16-parametricity.pdf)

*더 읽을거리 · 정규화에서 관계로.* [30장](chapter-30/index.html)은 전체 β-축약 위에서 Tait와 Girard의 환원 가능성 후보를 사용했으며, 화살표 절 $`t\in R_{T_1\to T_2}\iff\forall u\in R_{T_1}.\ t\,u\in R_{T_2}`가 이미 CR1을 통해 $`t\in\mathrm{SN}`을 강제한다(Pierce, _Types and Programming Languages_, §12.1은 닫힌 항 값 호출 변형을 다룬다). 정의 31.7은 “좋은 인자가 좋은 결과를 낸다”는 같은 화살표 절 패턴을 유지한 채 항수를 두 배로 늘려 두 해석을 비교한다.

# 출처와 형식화
%%%
tag := "ch31-notes"
number := false
%%%

진술과 증명은 정의 31.5의 집합 의미 위에서 이 책이 정식화한 것이다. 추상 타입의 두 표현 사이의 관계를 고르는 Frank Pfenning의 표현 독립성 강의 노트 §3을 따른다. TAPL §24.2는 레코드로 추상 데이터 타입 카운터를 구성하지만, [26장](chapter-26/index.html)과 이 장은 쌍으로 적는다. §31.1, §31.3, §31.4의 인라인 Lean 코드가 번호 붙은 세 결과를 모두 검사한다. [Pfenning, Representation Independence, §3.](https://www.cs.cmu.edu/~fp/courses/15814-f25/lectures/16-independence.pdf) [Pfenning, Parametricity.](https://www.cs.cmu.edu/~fp/courses/15814-f19/lectures/16-parametricity.pdf)

* *보조정리 31.3 (관계된 원소에서 클라이언트 트리의 일치).* 이 책에서 정식화했다. Lean: [`CounterClients.simulation`](lean/CounterClients.html#simulation) ([§31.1](chapter-31/index.html#ch31-s1)).
* *정리 31.8 (기본 정리).* 이 책에서 정식화했다. Lean: [`TypedCounter.fundamental`](lean/TypedCounter.html#fundamental) ([§31.3](chapter-31/index.html#ch31-s3)).
* *따름정리 31.9 (표현 독립성).* 이 책에서 정식화했다. Lean: [`TypedCounter.repIndep`](lean/TypedCounter.html#repIndep), [`TypedCounter.natPair_envRel`](lean/TypedCounter.html#natPair_envRel), [`TypedCounter.natPair_repIndep`](lean/TypedCounter.html#natPair_repIndep) ([§31.4](chapter-31/index.html#ch31-s4)).

Lean 모듈: [CounterClients](lean/CounterClients.html), [TypedCounter](lean/TypedCounter.html).
