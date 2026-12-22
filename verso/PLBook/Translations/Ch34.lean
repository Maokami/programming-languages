-- English SHA-256: b33305b117c33a5cf8df454ec9579fcfb53b255d5c24981cc8f7d4d29ac43ca3
-- Terminology SHA-256: d6ecedb7fbdf52ffda21e8ff9e2a544fb174b08581d9c307286dafaa025b8241
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "PCF: 구문, 타입, 평가와 표시 의미의 건전성" =>
%%%
tag := "ch34"
file := "chapter-34"
%%%

:::chapterGuide
*이 장에서.* 3부(논리 관계, 영역 이론, PCF). [33장](chapter-33/index.html)의 함수 영역·최소 고정점·Scott 귀납과 [21장](chapter-21/index.html)의 타입 있는 재귀 `fix` 위에서 이어진다.

*이 장의 목표.* 이름 호출 재귀 언어 PCF의 구문, 타입, 큰걸음 평가, 표시 의미를 정의한다. 그런 다음 평가가 건전함을 증명한다. 곧 어떤 값으로 평가되는 항은 그 값과 같은 의미를 가진다.

*이어지는 내용.* [35–36장](chapter-35/index.html#ch35-s1)에서 기저 타입에 대한 역방향, 곧 계산적 적절성을 증명한다. 이 장에서는 건전성만으로는 그것을 얻을 수 없는 이유를 보인다.
:::

*Lean 4* · 종이 증명만 (번호 붙은 결과 4개: 보조정리 34.9, 보조정리 34.10, 정리 34.11, 따름정리 34.12; [출처와 형식화](chapter-34/index.html#ch34-notes) 참조).

재귀 함수는 실행할 수도 있고, 의미를 부여할 수도 있다. §34.1의 함수 $`K`를 보자. 이 함수는 인자를 0까지 세어 내려간 뒤 0을 돌려준다. $`K\ \overline{1}`을 평가하면 재귀 정의를 두 번 펼친다. 입력 1에서 $`K`의 의미도 계산해 보자. 아무 결과도 모르는 함수에 재귀 정의를 거듭 적용한다. 입력 1에서 처음으로 답을 내는 근사는 단계 2의 근사이다. 컴파일러 엔지니어는 두 계산을 매일 접한다. 인터프리터는 코드를 실행하고, 최적화기는 코드가 _무엇을 뜻하는지_ 추론한다. 두 계산이 어긋난다면 의미를 보존하는 재작성이 프로그램의 출력을 바꿀 수도 있다. 이 장에서는 PCF에 대해 두 계산을 모두 정의하고, 종료하는 평가에서 둘이 결코 어긋나지 않음을 증명한다.

# 언어 PCF
%%%
tag := "ch34-s1"
%%%

PCF는 [람다 언어 카드](lambda-card/index.html)의 불리언, 자연수, 함수로 이루어진 타입 있는 언어에서 세 가지를 바꾼 언어이다. 평가는 큰걸음 방식이며 적용을 _이름으로_ 평가한다. 항 $`\mathsf{pred}\ 0`은 평가되지 않는다. 그리고 재귀 호출을 표현하는 새 방법이 있다. 재귀 함수 후보를 써서 작성한 함수 본체가 주어지면, *재귀 연산자*(recursion operator) $`\mathsf{fix}`는 정의를 펼칠 때 그 재귀 함수 자체를 공급한다.

일반 정의에 앞서, 이 장 전체에서 따라갈 프로그램을 비형식적으로 적어 두자.

```
countdown x = if x == 0 then 0 else countdown (x - 1)
```

PCF에는 이름 붙은 정의가 없으므로, `countdown`을 `countdown`의 후보 함수를 인자 $`f`로 받는 함수 $`G`의 고정점으로 표현한다.

*정의 34.1 (타입, 항, 값).*

$$`T ::= \mathsf{Bool}\mid\mathsf{Nat}\mid T\to T`

$$`t ::= x\mid\lambda x{:}T.t\mid t\ t\mid\mathsf{true}\mid\mathsf{false}\mid\mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid 0\mid\mathsf{succ}\ t\mid\mathsf{pred}\ t\mid\mathsf{iszero}\ t\mid\mathsf{fix}\ t`

$$`v ::= \mathsf{true}\mid\mathsf{false}\mid nv\mid\lambda x{:}T.t\qquad\qquad nv ::= 0\mid\mathsf{succ}\ nv`

$`\mathsf{fix}\ t`를 제외한 모든 꼴은 언어 카드 [C.2–C.3](lambda-card/index.html#lambda-c2)의 것이며, 자유 변수·알파 동치·포획 회피 치환도 같다([14장](chapter-14/index.html)). $`\mathsf{fix}\ t`는 어떤 변수도 묶지 않으므로 $`[x\mapsto s](\mathsf{fix}\ t)=\mathsf{fix}\ ([x\mapsto s]t)`이다. 자연수 $`n`에 대해 *수 항*(numeral) $`\overline{n}`은 succ가 $`n`번 붙은 수 값이다. 곧 $`\overline{0}=0`이고 $`\overline{n+1}=\mathsf{succ}\ \overline{n}`이다. 모든 수 값은 수 항이다.

*정의 34.2 (타입 판단).* 판단 $`\Gamma\vdash t:T`는 [C.2](lambda-card/index.html#lambda-c2)의 규칙, [C.3](lambda-card/index.html#lambda-c3)의 규칙 T-Var·T-Abs·T-App, 그리고 다음 규칙으로 정의한다.

$$`\frac{\Gamma\vdash t_1:T_1\to T_1}{\Gamma\vdash\mathsf{fix}\ t_1:T_1}\;\textsf{T-Fix}`

항의 각 꼴은 정확히 하나의 타입 규칙의 결론이다. 따라서 주어진 문맥에서 한 항의 타입 유도는 많아야 하나이고, 타입도 많아야 하나이다.

*예 34.3 (카운트다운).* 다음과 같이 두자.

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\ (\mathsf{pred}\ x),\qquad K=\mathsf{fix}\ G.`

$`f{:}\mathsf{Nat}\to\mathsf{Nat},x{:}\mathsf{Nat}` 아래에서 조건 항의 타입은 Nat이다. T-Abs를 두 번 쓰면 $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`를 얻고, $`T_1=\mathsf{Nat}\to\mathsf{Nat}`로 T-Fix를 쓰면 $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`를 얻는다. 항 $`G`는 주어진 함수 $`f`를 써서 어떤 함수를 기술한다. 항 $`K`는 $`G`가 자기 자신을 써서 기술하는 바로 그 함수이다. $`K`를 _카운트다운_이라 부른다.

*정의 34.4 (평가).* 판단 $`t\Downarrow v`(“$`t`는 $`v`로 평가된다”)는 다음 규칙으로 정의한다.

$$`\frac{}{v\Downarrow v}\;\textsf{B-Value}\qquad\frac{t_1\Downarrow nv_1}{\mathsf{succ}\ t_1\Downarrow\mathsf{succ}\ nv_1}\;\textsf{B-Succ}\qquad\frac{t_1\Downarrow\mathsf{succ}\ nv_1}{\mathsf{pred}\ t_1\Downarrow nv_1}\;\textsf{B-PredSucc}`

$$`\frac{t_1\Downarrow 0}{\mathsf{iszero}\ t_1\Downarrow\mathsf{true}}\;\textsf{B-IszeroZero}\qquad\frac{t_1\Downarrow\mathsf{succ}\ nv_1}{\mathsf{iszero}\ t_1\Downarrow\mathsf{false}}\;\textsf{B-IszeroSucc}`

$$`\frac{t_1\Downarrow\mathsf{true}\quad t_2\Downarrow v}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\Downarrow v}\;\textsf{B-IfTrue}\qquad\frac{t_1\Downarrow\mathsf{false}\quad t_3\Downarrow v}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\Downarrow v}\;\textsf{B-IfFalse}`

$$`\frac{t_1\Downarrow\lambda x{:}T_{11}.t_{12}\quad[x\mapsto t_2]t_{12}\Downarrow v}{t_1\ t_2\Downarrow v}\;\textsf{B-App}\qquad\frac{t_1\ (\mathsf{fix}\ t_1)\Downarrow v}{\mathsf{fix}\ t_1\Downarrow v}\;\textsf{B-Fix}`

원전을 따라, 판단 $`t\Downarrow v`는 어떤 한 타입 $`T`에 대해 $`\vdash t:T`이고 $`\vdash v:T`일 때만 만든다. 규칙 사례는 그 안의 모든 판단이 이 꼴일 때만 쓸 수 있다. 따라서 유도에 나오는 모든 항은 닫혀 있고 타입이 있으며, 정준형(정의 34.1과 정의 34.2)에 의해 타입 Nat의 닫힌 값은 모두 수 항 $`\overline{n}`이고 타입 Bool의 닫힌 값은 모두 $`\mathsf{true}` 또는 $`\mathsf{false}`이다.

B-App은 피연산자 $`t_2`를 평가하지 않은 채 치환한다. 이것이 이름 호출이다. B-Fix는 재귀를 한 번 펼친다. 곧 $`\mathsf{fix}\ t_1`을 평가하려면 $`t_1`을 $`\mathsf{fix}\ t_1`에 적용한 항을 평가한다. 람다 추상의 본체를 평가하는 규칙은 없다. [C.2](lambda-card/index.html#lambda-c2)의 E-PredZero와 달리 $`\mathsf{pred}\ 0`에 대한 규칙은 없다. 원전을 따라 $`\mathsf{pred}\ 0`은 평가되지 않는다.

## 이름 호출 PCF 대 fix를 붙인 값 호출 STLC
%%%
tag := "ch34-s1-table"
%%%

PCF가 이 책의 첫 재귀 타입 언어는 아니다. [21장](chapter-21/index.html)은 작은걸음 규칙을 써서 값 호출 단순 타입 람다 계산에 $`\mathsf{fix}`를 더했고, [15장](chapter-15/index.html)은 비타입 설정에서 두 평가 전략을 대비했다. 표 34.1은 이 장에서 중요한 차이를 모은 것이다.

*표 34.1 (값 호출 STLC + `fix` 대 이름 호출 PCF).*

:::table +header
*
  * 비교 축
  * CBV STLC + `fix` (15, 21장)
  * CBN PCF (이 장)
*
  * 실행 규칙의 방식
  * 작은걸음 $`t\to t'`, 합동 규칙 포함
  * 큰걸음 $`t\Downarrow v`
*
  * 인자를 평가하는 시점
  * 호출 전: 피연산자가 값이 되어야 한다
  * 호출 전에는 결코 평가하지 않고, 본체가 검사할 때만 평가한다
*
  * `fix`의 펼침
  * $`\mathsf{fix}\ (\lambda f.t)\to[f\mapsto\mathsf{fix}\ (\lambda f.t)]t` (규칙 E-FixBeta)
  * B-Fix: $`\mathsf{fix}\ t_1`을 $`t_1\ (\mathsf{fix}\ t_1)`로 평가
*
  * $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega`
  * 발산(피연산자 $`\Omega`를 먼저 평가)
  * $`0`으로 평가됨(예 34.5)
*
  * $`\mathsf{pred}\ 0`
  * $`0`으로 한 걸음 진행(E-PredZero)
  * 평가 없음(원전 규약에서 막힘)
*
  * 대표 정리
  * 진행과 보존(구문적 타입 안전성)
  * 의미에 대한 평가의 건전성(정리 34.11)
*
  * 자연스러운 표시 의미 짝
  * 엄격 함수; 들어 올린 함수 공간
  * 모든 연속 함수 $`\llbracket T_1\rrbracket\to\llbracket T_2\rrbracket`
:::

기억해야 할 것은 마지막 행이다. 이름 호출에서는 인자가 끝내 검사되지 않을 수 있으므로, 함수의 의미는 인자가 $`\bot`일 때도 수를 돌려줄 수 있다. 연습문제 34.4는 값 호출 규칙을 이 장의 이름 호출 의미와 짝지으면 무엇이 깨지는지 보여 준다.

*예 34.5 (무시되는 발산 항).* $`\Omega=\mathsf{fix}\ (\lambda x{:}\mathsf{Nat}.x)`로 두면 $`\vdash\Omega:\mathsf{Nat}`이다. 이제부터 $`\Omega`는 이 타입 있는 항을 가리키며, 타입이 없는 [C.1](lambda-card/index.html#lambda-c1)의 비타입 항 $`(\lambda x.x\,x)\,(\lambda x.x\,x)`를 가리키지 않는다.

1. B-App에 의해 $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega\Downarrow 0`이다. 첫 전제 $`\lambda y{:}\mathsf{Nat}.0\Downarrow\lambda y{:}\mathsf{Nat}.0`은 B-Value로 성립하고, 둘째 전제 $`[y\mapsto\Omega]0=0\Downarrow 0`도 B-Value로 성립한다. 피연산자 $`\Omega`는 한 번도 평가되지 않는다.
2. $`\Omega` 자체는 평가되지 않는다. $`D`가 $`\Omega\Downarrow v`의 유도 가운데 높이가 가장 작은 것이라 하자([2장, §2.4](chapter-02/index.html#ch02-s4)의 높이 논증). $`\Omega`는 값이 아니므로 $`D`는 B-Fix로 끝난다. 그 전제 $`(\lambda x{:}\mathsf{Nat}.x)\ \Omega\Downarrow v`는 B-App으로 끝나고, 그 둘째 전제는 $`[x\mapsto\Omega]x=\Omega\Downarrow v`이다. 이 전제의 유도는 $`D`보다 높이가 작으므로 $`D`의 선택에 모순이다.

# 재귀 함수의 평가
%%%
tag := "ch34-s2"
%%%

$`G`의 본체에서 $`f`에 $`K`를 치환하면 람다 추상 $`H`를 얻는다.

$$`H=\lambda x{:}\mathsf{Nat}.\,H_x,\qquad H_u=\mathsf{if}\ \mathsf{iszero}\ u\ \mathsf{then}\ 0\ \mathsf{else}\ K\ (\mathsf{pred}\ u).`

닫힌 항 $`u`에 대해 $`[x\mapsto u]H_x=H_u`이다.

전체 유도를 따라가기 전에 $`K\ \overline{1}`의 실행과 의미를 나란히 보자.

* 큰걸음 평가에서는 첫 가드가 1을 검사하고 재귀 가지를 고른다. 재귀 호출에는 1에서 하나를 뺀 값을 구하는 식을 미리 평가하지 않고 그대로 넘긴다. 그 호출에서는 가드가 식을 평가해 0인지 검사한 뒤 0을 돌려주는 가지를 고른다.
* 표시적 의미의 근사값은 $`g_0(1)=\bot,\quad g_1(1)=\bot,\quad g_2(1)=0`이다. 한 번 펼치면 입력 0에 답할 수 있다. 두 번 펼치면 그 답으로 입력 1에도 답한다. [카운트다운의 의미](chapter-34/index.html#ch34-s3-countdown)에서 이어서 계산한다.

*예 34.6 ($`K\ \overline{1}`의 평가).* 다음 열세 판단은 $`K\ \overline{1}\Downarrow 0`의 유도를 이룬다. 각 줄에는 쓰인 규칙과 전제가 있는 줄 번호를 적었다.

:::disclosure
예 34.6의 전체 유도 (열세 판단)

1. B-Value에 의해 $`G\Downarrow G`.
2. B-Value에 의해 $`H\Downarrow H`.
3. 1과 2에서 B-App에 의해 $`G\ K\Downarrow H`. $`G`의 본체에서 $`f`에 $`K`를 넣으면 $`H`이다.
4. 3에서 B-Fix에 의해 $`K\Downarrow H`. $`K=\mathsf{fix}\ G`이고 $`G\ (\mathsf{fix}\ G)=G\ K`이기 때문이다.
5. $`\overline{1}=\mathsf{succ}\ 0`이므로 B-Value에 의해 $`\overline{1}\Downarrow\mathsf{succ}\ 0`.
6. 5에서 B-IszeroSucc에 의해 $`\mathsf{iszero}\ \overline{1}\Downarrow\mathsf{false}`.
7. 5에서 B-PredSucc에 의해 $`\mathsf{pred}\ \overline{1}\Downarrow 0`.
8. 7에서 B-IszeroZero에 의해 $`\mathsf{iszero}\ (\mathsf{pred}\ \overline{1})\Downarrow\mathsf{true}`.
9. B-Value에 의해 $`0\Downarrow 0`.
10. 8과 9에서 B-IfTrue에 의해 $`H_{\mathsf{pred}\ \overline{1}}\Downarrow 0`.
11. 4와 10에서 B-App에 의해 $`K\ (\mathsf{pred}\ \overline{1})\Downarrow 0`.
12. 6과 11에서 B-IfFalse에 의해 $`H_{\overline{1}}\Downarrow 0`.
13. 4와 12에서 B-App에 의해 $`K\ \overline{1}\Downarrow 0`.

4번 줄은 11번과 13번 줄에서 두 번 전제로 쓰인다. 트리로 그리면 유도에는 1–4번 줄의 사본이 두 개 들어 있으므로 B-Fix는 두 번 쓰인다. 한 번은 바깥 호출에, 한 번은 재귀 호출에 쓰인다. 1–4번 줄은 람다 추상 $`H`에서 멈추므로, 어느 사본도 $`K`의 호출이 종료한다고 가정하지 않는다. 이름 호출은 재귀 호출에 $`0`이 아니라 $`\mathsf{pred}\ \overline{1}`을 넘기며(11번 줄), 그 값은 가드가 검사할 때에야 계산된다(7번 줄). 가지 $`K\ (\mathsf{pred}\ (\mathsf{pred}\ \overline{1}))`는 평가되지 않는다. B-IfTrue에는 그 가지에 대한 전제가 없기 때문이다. 모든 $`n`에 대해 $`K\ \overline{n}\Downarrow 0`이고, 이때 B-Fix는 $`n+1`번 쓰인다(연습문제 34.2).
:::

# 항의 의미
%%%
tag := "ch34-s3"
%%%

*정의 34.7 (영역과 환경).* $`\mathbb{N}_\bot`은 자연수의 평탄 영역이다([33장, §33.2](chapter-33/index.html#ch33-s1)). 곧 집합 $`\mathbb{N}`에 새 최소 원소 $`\bot`을 더하고, 서로 다른 수끼리는 비교할 수 없게 한 것이다. $`\mathbb{B}_\bot`은 $`\mathbb{B}=\{\mathrm{tt},\mathrm{ff}\}` 위의 평탄 영역이다. 각 타입 $`T`는 영역 $`\llbracket T\rrbracket`를 정한다.

$$`\llbracket\mathsf{Nat}\rrbracket=\mathbb{N}_\bot,\qquad\llbracket\mathsf{Bool}\rrbracket=\mathbb{B}_\bot,\qquad\llbracket T_1\to T_2\rrbracket=\text{연속 함수들의 집합, 정의역 }\llbracket T_1\rrbracket\text{ 에서 공역 }\llbracket T_2\rrbracket\text{로, 점별 순서.}`

곧 화살표 타입의 영역은 정의역 영역에서 공역 영역으로 가는 연속 함수들을 점별로 순서 지은 것이다. [31장](chapter-31/index.html#ch31-s2)의 타입 있는 의미에서처럼, 문맥 $`\Gamma`에 대한 환경은 $`\mathrm{dom}(\Gamma)` 위의 함수 $`\rho`로서, $`\Gamma`의 모든 바인딩 $`x{:}T`에 대해 $`\rho(x)\in\llbracket T\rrbracket`인 것이다. 빈 문맥의 환경은 빈 함수 $`\rho_\varnothing` 하나뿐이다. 환경 $`\rho[x\mapsto d]`는 $`x`를 $`d`로 보내고 다른 모든 변수에서는 $`\rho`와 일치한다. 이것은 환경의 갱신이고, $`[x\mapsto s]t`는 항 안의 치환이다. 진릿값 $`\mathrm{tt},\mathrm{ff}`는 항 $`\mathsf{true},\mathsf{false}`와 다르고, 수 $`n`은 수 항 $`\overline{n}`과 다르다.

*정의 34.8 (의미).* $`\Gamma\vdash t:T`이고 $`\rho`가 $`\Gamma`에 대한 환경이면, 의미 $`\llbracket t\rrbracket\rho\in\llbracket T\rrbracket`를 $`t`에 대한 구조적 재귀로 정의한다. 여기서 $`n`은 $`\mathbb{N}`의 원소를 나타낸다.

$$`\begin{aligned}
&\llbracket x\rrbracket\rho=\rho(x)\qquad\llbracket 0\rrbracket\rho=0\qquad\llbracket\mathsf{true}\rrbracket\rho=\mathrm{tt}\qquad\llbracket\mathsf{false}\rrbracket\rho=\mathrm{ff}\\
&\llbracket\lambda x{:}T_1.t_2\rrbracket\rho=\text{the function }d\mapsto\llbracket t_2\rrbracket(\rho[x\mapsto d])\text{ on }\llbracket T_1\rrbracket\\
&\llbracket t_1\ t_2\rrbracket\rho=(\llbracket t_1\rrbracket\rho)(\llbracket t_2\rrbracket\rho)\\
&\llbracket\mathsf{fix}\ t_1\rrbracket\rho=\mathrm{lfp}(\llbracket t_1\rrbracket\rho)
\end{aligned}`

$$`\llbracket\mathsf{succ}\ t_1\rrbracket\rho=\begin{cases}n+1&\text{if }\llbracket t_1\rrbracket\rho=n\\\bot&\text{if }\llbracket t_1\rrbracket\rho=\bot\end{cases}\qquad\llbracket\mathsf{pred}\ t_1\rrbracket\rho=\begin{cases}n&\text{if }\llbracket t_1\rrbracket\rho=n+1\\\bot&\text{if }\llbracket t_1\rrbracket\rho\in\{0,\bot\}\end{cases}`

$$`\llbracket\mathsf{iszero}\ t_1\rrbracket\rho=\begin{cases}\mathrm{tt}&\text{if }\llbracket t_1\rrbracket\rho=0\\\mathrm{ff}&\text{if }\llbracket t_1\rrbracket\rho=n+1\\\bot&\text{if }\llbracket t_1\rrbracket\rho=\bot\end{cases}\qquad\llbracket\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\rrbracket\rho=\begin{cases}\llbracket t_2\rrbracket\rho&\text{if }\llbracket t_1\rrbracket\rho=\mathrm{tt}\\\llbracket t_3\rrbracket\rho&\text{if }\llbracket t_1\rrbracket\rho=\mathrm{ff}\\\bot&\text{if }\llbracket t_1\rrbracket\rho=\bot\end{cases}`

닫힌 항 $`t`에 대해 $`\llbracket t\rrbracket\rho_\varnothing`를 $`\llbracket t\rrbracket`로 쓴다. 람다 추상 절은 연속 함수를 내야 하고, fix 절은 Kleene의 $`\mathrm{lfp}` 구성(33장, 정리 33.5)을 쓰기 위해 $`\llbracket t_1\rrbracket\rho`가 연속이어야 한다. 원전은 $`t`에 대한 귀납으로 $`\llbracket t\rrbracket\rho`가 각 값 $`\rho(x)`에 대해 연속임을 증명한다. 이 사실은 증명 없이 쓰며, 그 점을 분명히 밝혀 둔다. 이것이 이 장에서 해소하지 않는 유일한 잘 정의됨 의무이다. 이 밖에 세 사실이 각 절에서 구조적 귀납법으로 따라 나온다. 첫째, 모든 $`n`에 대해 $`\llbracket\overline{n}\rrbracket=n`이다. 둘째, $`\llbracket t\rrbracket\rho`는 $`t`의 자유 변수에서의 $`\rho` 값에만 의존한다. 따라서 $`t`가 닫혀 있으면 $`\llbracket t\rrbracket\rho=\llbracket t\rrbracket`이다. 셋째, 정의 34.8은 _합성적_이다. 각 절은 직속 부분항에 그 의미를 통해서만 의존하므로, 어떤 부분항을 의미가 같은 다른 항으로 바꿔 넣어도 둘러싼 문맥의 의미가 보존된다(37장, 정리 37.9에서 사용).

## 카운트다운의 의미
%%%
tag := "ch34-s3-countdown"
%%%

$`F=\llbracket G\rrbracket`로 두자. $`g\in\llbracket\mathsf{Nat}\to\mathsf{Nat}\rrbracket`와 $`d\in\mathbb{N}_\bot`에 대해, 람다 추상 절을 두 번 쓰면 $`\rho=\rho_\varnothing[f\mapsto g][x\mapsto d]`로 두었을 때 $`F(g)(d)=\llbracket\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\ (\mathsf{pred}\ x)\rrbracket\rho`이다. iszero 절은 $`d=0`에서 $`\mathrm{tt}`, $`d=k+1`에서 $`\mathrm{ff}`, $`d=\bot`에서 $`\bot`을 준다. 그러면 조건 절에서 세 경우를 얻는다.

1. $`F(g)(\bot)=\bot`.
2. $`F(g)(0)=\llbracket 0\rrbracket\rho=0`.
3. $`F(g)(k+1)=\llbracket f\ (\mathsf{pred}\ x)\rrbracket\rho=g(\llbracket\mathsf{pred}\ x\rrbracket\rho)=g(k)`.

fix 절에 의해 $`\llbracket K\rrbracket=\mathrm{lfp}(F)=\bigsqcup_j g_j`이다. 여기서 $`g_0`는 $`\llbracket\mathsf{Nat}\to\mathsf{Nat}\rrbracket`의 최소 원소(어디서나 값이 $`\bot`인 함수)이고 $`g_{j+1}=F(g_j)`이다. $`g_j`를 $`\llbracket K\rrbracket`의 단계 $`j` 근사라 부른다. 위의 세 경우는 [33장, §33.3](chapter-33/index.html#ch33-s2)(정의 33.7과 보조정리 33.8)의 카운트다운 연산자의 세 절과 같으므로, $`g_j`는 그곳의 함수 $`z_j`이다. 입력 1에서는 경우 3과 경우 2를 차례로 써서 다음을 얻는다.

$$`g_0(1)=\bot,\qquad g_1(1)=g_0(0)=\bot,\qquad g_2(1)=g_1(0)=F(g_0)(0)=0.`

다음 표는 네 입력에서 처음 네 단계를 보여 준다.

$$`\begin{array}{c|cccc} j & g_j(\bot) & g_j(0) & g_j(1) & g_j(2)\\ \hline 0 & \bot & \bot & \bot & \bot\\ 1 & \bot & 0 & \bot & \bot\\ 2 & \bot & 0 & 0 & \bot\\ 3 & \bot & 0 & 0 & 0 \end{array}`

입력 1에서 첫 답은 단계 2에서 나타난다. 예 34.6의 유도도 B-Fix를 두 번 썼다. 이 패턴에서 일반 진술을 짐작할 수 있다.

*보조정리 34.9 (카운트다운의 근사).* 모든 자연수 $`j`에 대해 $`g_j(\bot)=\bot`이고, 모든 자연수 $`k`에 대해 $`k<j`이면 $`g_j(k)=0`, $`k\ge j`이면 $`g_j(k)=\bot`이다. 따라서 $`\llbracket K\rrbracket(\bot)=\bot`이고, 모든 자연수 $`k`에 대해 $`\llbracket K\ \overline{k}\rrbracket=\llbracket K\rrbracket(k)=0`이다.

*증명 전략.* 근사는 단계 $`j`에 대한 재귀로 정의되므로 $`j`에 대해 귀납한다. 입력 $`k`에 대한 귀납만으로는 실패한다. $`g_j(k+1)`은 다른 단계의 $`g_{j-1}(k)`로 표현되기 때문이다. 따라서 귀납 성질은 고정된 단계에서 모든 입력 $`k`를 양화해야 한다. 극한은 그다음 점별로 따라 나온다.

*증명.* 다음 성질로 $`j`에 대해 귀납한다.

$$`Q(j)\coloneqq g_j(\bot)=\bot\ \wedge\ \forall k\in\mathbb{N},\ \bigl(k<j\Rightarrow g_j(k)=0\bigr)\wedge\bigl(k\ge j\Rightarrow g_j(k)=\bot\bigr).`

1. _기저._ $`g_0`는 어디서나 값이 $`\bot`이고 $`k<0`인 $`k`는 없으므로 $`Q(0)`이 성립한다.
2. _귀납 단계._ 귀납가정 $`Q(j)`를 가정하자. 경우 1에서 $`g_{j+1}(\bot)=\bot`이다.
3. 경우 2에서 $`g_{j+1}(0)=0`이며, 실제로 $`0<j+1`이다.
4. 경우 3에서 $`g_{j+1}(k+1)=g_j(k)`이다. $`Q(j)`에 의해 이 값은 $`k<j`, 곧 $`k+1<j+1`이면 $`0`이고, $`k\ge j`, 곧 $`k+1\ge j+1`이면 $`\bot`이다. 따라서 $`Q(j+1)`이 성립한다.
5. _극한._ 함수 영역의 최소 상계는 각 입력에서 계산한다(33장, 정리 33.6). $`\bot`에서는 모든 $`g_j`가 $`\bot`을 준다. $`k`에서는 $`j\le k`일 때 값이 $`\bot`, $`j>k`일 때 $`0`이며, 이들의 $`\mathbb{N}_\bot`에서의 최소 상계는 $`0`이다.
6. 마지막으로 적용 절과 $`\llbracket\overline{k}\rrbracket=k`에 의해 $`\llbracket K\ \overline{k}\rrbracket=\llbracket K\rrbracket(\llbracket\overline{k}\rrbracket)=\llbracket K\rrbracket(k)`이다. $`\square`

# 평가의 건전성
%%%
tag := "ch34-s4"
%%%

보조정리 34.9에서 $`\llbracket K\ \overline{1}\rrbracket=0`을 얻고, 예 34.6에서 $`K\ \overline{1}\Downarrow 0`을 유도했다. 두 계산이 일치한다. 정리 34.11은 평가가 종료하면 둘이 언제나 일치한다고 말한다. 그 B-App 경우에는 항 안의 치환과 환경의 갱신을 연결하는 보조정리 하나가 필요하다. 예를 들어 $`\mathsf{succ}\ x`에서 $`x`에 $`\overline{2}`를 치환하면 $`\llbracket\mathsf{succ}\ \overline{2}\rrbracket=3`이고, $`x`를 $`\llbracket\overline{2}\rrbracket=2`로 보내는 환경에서 $`\mathsf{succ}\ x`의 의미도 $`3`이다.

*보조정리 34.10 (치환).* $`\Gamma,x{:}S\vdash t:T`이고 $`\vdash s:S`라 하자. 그러면 $`\Gamma`에 대한 모든 환경 $`\rho`에 대해 다음이 성립한다.

$$`\llbracket[x\mapsto s]t\rrbracket\rho=\llbracket t\rrbracket(\rho[x\mapsto\llbracket s\rrbracket]).`

[18장](chapter-18/index.html)의 타입 보존 항 치환 보조정리(T-Fix 경우는 바로 나온다)에 의해 $`\Gamma\vdash[x\mapsto s]t:T`이므로 좌변은 정의된다. 원전은 열린 항 $`s`에 대해 이 성질을 진술하지만, 여기서는 닫힌 $`s`만 필요하다.

*증명 전략.* 양변 모두 $`t`에 대한 구조적 재귀로 정의되므로 $`t`의 구조에 대해 귀납한다. 바인더 아래에서는 문맥과 환경이 바뀌므로 귀납 성질은 모든 $`\Gamma`, $`T`, $`\rho`를 양화해야 한다. 그렇지 않으면 람다 추상 경우에서 $`\rho[y\mapsto d]`로 귀납가정을 쓸 수 없다.

*증명.* 다음 성질로 $`t`에 대해 귀납한다.

$$`P(t)\coloneqq\forall\Gamma,T,\rho,\ (\Gamma,x{:}S\vdash t:T)\Rightarrow\llbracket[x\mapsto s]t\rrbracket\rho=\llbracket t\rrbracket(\rho[x\mapsto\llbracket s\rrbracket]).`

1. $`t=x`이면 $`s`가 닫혀 있으므로 양변 모두 $`\llbracket s\rrbracket`이다.
2. $`t`가 다른 변수 $`y`이면 양변 모두 $`\rho(y)`이다.
3. $`t=\lambda y{:}T_1.t_2`이면 $`y\neq x`가 되도록 $`y`의 이름을 바꾼다. $`s`가 닫혀 있으므로 다른 이름 바꾸기는 필요 없다. 각 $`d\in\llbracket T_1\rrbracket`에서 좌변은 $`\llbracket[x\mapsto s]t_2\rrbracket(\rho[y\mapsto d])`이다. 문맥 $`\Gamma,y{:}T_1`(바인딩의 순열, 18장)과 환경 $`\rho[y\mapsto d]`로 귀납가정 $`P(t_2)`를 쓰면 $`\llbracket t_2\rrbracket(\rho[y\mapsto d][x\mapsto\llbracket s\rrbracket])`를 얻는다. 서로 다른 변수 $`x`와 $`y`에서의 갱신은 교환되므로, 이것은 $`d`에서의 우변이다.
4. 나머지 모든 꼴은 변수를 묶지 않는다. 치환은 각 직속 부분항에 작용하고, 그 꼴의 절은 같은 환경에서 직속 부분항들의 의미를 조합한다. 각 직속 부분항에 $`P`를 적용한다. $`\square`

*정리 34.11 (평가의 건전성).* 모든 닫힌 항 $`t`, 타입 $`T`, 값 $`v`에 대해, $`\vdash t:T`이고 $`t\Downarrow v`이면 $`\llbracket t\rrbracket=\llbracket v\rrbracket`이다.

*증명 전략.* 유도에 나오는 항은 $`t`의 부분항이 아니다. B-App과 B-Fix는 $`t_1\ (\mathsf{fix}\ t_1)`처럼 더 큰 항을 만든다. 따라서 $`t`에 대한 구조적 귀납법은 [3장](chapter-03/index.html)의 while 루프에서처럼 정확히 재귀 경우에서 실패한다. 대신 유도에 대해 귀납한다. 내용을 담은 경우는 둘이다. B-Fix는 고정점 등식을 쓰고, B-App은 보조정리 34.10을 쓴다. 나머지는 직접 계산이다.

*증명.* 모든 유도 $`D`에 대해 $`D`에 대한 귀납으로 $`P(D)`를 증명한다. 결론이 $`t\Downarrow v`인 $`D`에 대해

$$`P(D)\coloneqq\llbracket t\rrbracket=\llbracket v\rrbracket.`

유도의 모든 판단은 닫힌, 타입 있는 항에 관한 것이므로(정의 34.4) 양변은 정의된다.

*B-Fix 경우.* 이때 $`t=\mathsf{fix}\ t_1`이고 $`\vdash t_1:T\to T`이며, 전제는 $`D_1:t_1\ (\mathsf{fix}\ t_1)\Downarrow v`이고 귀납가정은 다음과 같다.

$$`P(D_1):\quad\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket=\llbracket v\rrbracket.`

$`\llbracket T\rrbracket` 위의 연속 함수 $`f=\llbracket t_1\rrbracket`로 쓰자.

1. 정의 34.8의 fix 절에서 $`\llbracket\mathsf{fix}\ t_1\rrbracket=\mathrm{lfp}(f)`이다.
2. 33장의 고정점 등식(정리 33.5(b))에서 $`\mathrm{lfp}(f)=f(\mathrm{lfp}(f))`이다.
3. 1단계에 의해 $`f(\mathrm{lfp}(f))=\llbracket t_1\rrbracket(\llbracket\mathsf{fix}\ t_1\rrbracket)`이고, 적용 절에서 $`\llbracket t_1\rrbracket(\llbracket\mathsf{fix}\ t_1\rrbracket)=\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket`이다.
4. $`P(D_1)`을 적용하면 $`\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket=\llbracket v\rrbracket`이다.

모으면 $`\llbracket\mathsf{fix}\ t_1\rrbracket=\mathrm{lfp}(f)=f(\mathrm{lfp}(f))=\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket=\llbracket v\rrbracket`이다. 1–3단계는 *펼침 등식* $`\llbracket\mathsf{fix}\ t_1\rrbracket=\llbracket t_1\ (\mathsf{fix}\ t_1)\rrbracket`를 증명한다. 이것이 B-Fix 한 번 사용의 의미이다. 여기서는 $`\mathrm{lfp}`의 _고정점_ 성질만 쓰고 _최소성_은 전혀 쓰지 않는다는 점에 주목하라.

*카운트다운으로 확인.* 예 34.6에서 B-Fix는 $`t_1=G`로 4번 줄에서 쓰인다. 거기서 펼침 등식은 $`\llbracket K\rrbracket=\llbracket G\ K\rrbracket=F(\llbracket K\rrbracket)`가 되고, 이 경우의 결론은 $`\llbracket K\rrbracket=\llbracket H\rrbracket`이다. 13번 줄에 정리를 적용하면 $`\llbracket K\ \overline{1}\rrbracket=\llbracket 0\rrbracket=0`을 얻는다. 보조정리 34.9는 이 값을 $`\bigsqcup_j g_j(1)`로 얻으며, $`g_2(1)=0`에서 도달한다.

*B-App 경우.* 이때 $`t=t_1\ t_2`이고, 전제는 $`D_1:t_1\Downarrow\lambda x{:}T_{11}.t_{12}`와 $`D_2:[x\mapsto t_2]t_{12}\Downarrow v`이다. 정의 34.4와 T-App·T-Abs의 역전에 의해 $`\vdash t_2:T_{11}`이고 $`x{:}T_{11}\vdash t_{12}:T`이다.

1. 적용 절: $`\llbracket t_1\ t_2\rrbracket=\llbracket t_1\rrbracket(\llbracket t_2\rrbracket)`.
2. $`P(D_1)`: $`\llbracket t_1\rrbracket=\llbracket\lambda x{:}T_{11}.t_{12}\rrbracket`.
3. 람다 추상 절: $`\llbracket\lambda x{:}T_{11}.t_{12}\rrbracket(\llbracket t_2\rrbracket)=\llbracket t_{12}\rrbracket(\rho_\varnothing[x\mapsto\llbracket t_2\rrbracket])`.
4. 빈 문맥으로 보조정리 34.10을 쓰면 이것은 $`\llbracket[x\mapsto t_2]t_{12}\rrbracket`와 같다.
5. $`P(D_2)`에 의해 이것은 $`\llbracket v\rrbracket`와 같다.

피연산자 $`t_2`는 한 번도 평가되지 않는다. 그 의미는 보조정리 34.10을 통해서만 들어오며, $`\bot`일 수도 있다.

*나머지 경우.*

1. B-Value 경우: $`t=v`이다.
2. B-IfTrue: $`P(D_1)`에서 $`\llbracket t_1\rrbracket=\mathrm{tt}`이므로 조건 절에서 $`\llbracket t\rrbracket=\llbracket t_2\rrbracket`이고, $`P(D_2)`에서 $`\llbracket t_2\rrbracket=\llbracket v\rrbracket`이다. B-IfFalse는 대칭이다.
3. 수에 관한 네 규칙에서 $`nv_1`은 수 항 $`\overline{n}`이므로 $`\llbracket nv_1\rrbracket=n`이다. B-Succ: $`P(D_1)`에서 $`\llbracket t_1\rrbracket=n`이므로 $`\llbracket\mathsf{succ}\ t_1\rrbracket=n+1=\llbracket\mathsf{succ}\ nv_1\rrbracket`이다. B-PredSucc: $`P(D_1)`에서 $`\llbracket t_1\rrbracket=n+1`이므로 $`\llbracket\mathsf{pred}\ t_1\rrbracket=n=\llbracket nv_1\rrbracket`이다.
4. B-IszeroZero와 B-IszeroSucc: $`P(D_1)`에서 각각 $`\llbracket t_1\rrbracket=0`, $`n+1`이고, iszero 절에서 각각 $`\mathrm{tt}=\llbracket\mathsf{true}\rrbracket`, $`\mathrm{ff}=\llbracket\mathsf{false}\rrbracket`이다.

이로써 모든 유도 $`D`에 대해 $`P(D)`가 증명되고, 따라서 정리가 성립한다. $`\square`

*따름정리 34.12 (의미가 $`\bot`이면 평가가 없다).* $`\vdash t:\mathsf{Nat}` 또는 $`\vdash t:\mathsf{Bool}`인 모든 닫힌 항 $`t`에 대해, $`\llbracket t\rrbracket=\bot`이면 $`t\Downarrow v`인 값 $`v`는 존재하지 않는다. 특히 $`\Omega`는 평가되지 않는다.

*증명.*

1. $`t\Downarrow v`라 하자. 그러면 $`v`는 같은 기저 타입의 닫힌 값이므로, 정준형(정의 34.4)에 의해 $`\mathsf{true}`, $`\mathsf{false}`, 또는 수 항 $`\overline{m}`이다.
2. 그 의미는 $`\mathrm{tt}`, $`\mathrm{ff}`, 또는 $`m`이며, 결코 $`\bot`이 아니다.
3. 정리 34.11에서 $`\llbracket t\rrbracket=\llbracket v\rrbracket\ne\bot`이므로 모순이다.
4. $`\Omega`의 경우: $`\llbracket\Omega\rrbracket`는 $`\mathbb{N}_\bot` 위 항등 함수의 최소 고정점이며, 이는 $`\bot`이다. $`\square`

이로써 예 34.5(2)를 높이 논증 없이 다시 얻는다. 평가에 관한 정리로 어떤 항에 평가가 없음을 보인 것이다.

# 범위: 건전성은 적절성이 아니다
%%%
tag := "ch34-s5"
%%%

정리 34.11은 한 방향, 곧 _평가에서 의미로_만 간다. 모델로 프로그램을 추론할 때 실제로 원하는 것은 역방향이다. 의미를 계산한 뒤 프로그램이 무엇을 하는지 결론 내리는 것이다. 그 역방향은 일반적으로 거짓이며, 참인 곳에서도 상당한 작업이 필요하다.

*예 34.13 (함수 타입에서 역방향은 실패한다).* 값 $`\lambda x{:}\mathsf{Nat}.x`와 $`\lambda x{:}\mathsf{Nat}.\mathsf{pred}\ (\mathsf{succ}\ x)`는 의미가 같다. 둘 다 $`\mathbb{N}_\bot` 위의 항등 함수이다($`\bot`, $`0`, $`k+1`을 정의 34.8에 대조해 보라). 그러나 각각은 자기 자신으로만 평가된다. 따라서 “$`\llbracket t\rrbracket=\llbracket v\rrbracket`이면 $`t\Downarrow v`”는 타입 $`\mathsf{Nat}\to\mathsf{Nat}`에서 실패한다.

기저 타입에서는 역방향이 참이다. $`\vdash t:\mathsf{Nat}`이고 $`\llbracket t\rrbracket=n`이면 $`t\Downarrow\overline{n}`이다. 이것이 *계산적 적절성*이다. 건전성으로는 왜 이것을 증명할 수 없는가? 우리가 쓴 귀납을 보라. 그것은 유도에 대한 귀납이고, 유도는 평가가 이미 성공했을 때만 존재한다. 의미에서 출발할 때는 귀납할 대상이 없다. $`t`에 대한 직접적인 구조적 귀납법은 적용에서 깨진다. $`\llbracket t_1\rrbracket(\llbracket t_2\rrbracket)=n`에서 $`t_1\ t_2\Downarrow\overline{n}`을 보이려면 $`t_1`이 _인자에 대해 어떻게 행동하는지_ 알아야 하는데, 예 34.13은 함수 자신의 평가가 그에 대해 아무것도 알려 주지 않음을 보여 준다. 또한 B-Fix 경우는 $`\mathrm{lfp}(f)=f(\mathrm{lfp}(f))`만 썼고 $`\mathrm{lfp}`가 _최소_라는 사실은 쓰지 않았다. 적절성은 최소성을 써야 한다. 최소 고정점이 아니라면 $`\Omega`가 결코 내지 않는 수를 배정할 수 있기 때문이다. [35–36장](chapter-35/index.html#ch35-s1)은 세 문제를 모두 의미와 닫힌 항 사이의 타입 첨자 *형식 근사 관계* $`\lhd_T`로 해결한다. 이것은 30–31장의 의미에서의 논리 관계이며, $`\mathsf{fix}`에 대해서는 Scott 귀납(33장)으로 증명한다.

*표 34.2 (PCF의 건전성, 계산적 적절성, 완전 추상화).*

:::table +header
*
  * 성질
  * 방향
  * PCF에서 성립하는가?
  * 위치
*
  * 건전성
  * 평가 $`\Rightarrow` 의미
  * 예, 모든 타입
  * 정리 34.11
*
  * 계산적 적절성
  * 의미 $`\Rightarrow` 평가, 기저 타입
  * 예
  * 35–36장
*
  * 완전 추상화
  * 문맥 동치 $`\Leftrightarrow` 의미 동치
  * 아니오(병렬 논리합)
  * 37장
:::

두 번째 한계는 카운트다운 자체에서 보인다. 정리는 $`K\ \overline{1}`의 값을 예측하지만, 그 값이 몇 번째 근사 단계에서 나타나는지, 평가가 B-Fix를 몇 번 쓰는지는 예측하지 않는다. 건전성은 값에 관한 것이지 비용에 관한 것이 아니다.

# 연습문제
%%%
tag := "ch34-s6"
number := false
%%%

*34.1.* $`g_j(3)=0`인 가장 작은 단계 $`j`를 구하라. $`K\ \overline{3}\Downarrow 0`의 유도에서 가드가 검사하는 항, 각 가드가 얻는 값, B-Fix의 사용 횟수를 나열하라.

*34.2.* 모든 자연수 $`n`에 대해 $`K\ \overline{n}\Downarrow 0`을 증명하라. 성질 $`K\ \overline{n}\Downarrow 0`으로 $`n`에 대해 귀납하면 재귀 호출에서 실패한다. 실패하는 단계를 찾고, 성질을 $`u\Downarrow\overline{n}`인 모든 닫힌 $`u`로 강화하라.

*34.3.* $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega`를 평가하라. $`\lambda y{:}\mathsf{Nat}.0`의 의미는 모든 $`d\in\mathbb{N}_\bot`에 대해 $`c_0(d)=0`인 상수 함수 $`c_0`이다. $`c_0`를 $`\llbracket K\rrbracket`와 비교하라. 정리 34.11을 써서 $`K\ \Omega`가 평가되지 않음을 보여라.

*34.4.* B-App을 세 전제 $`t_1\Downarrow\lambda x{:}T_{11}.t_{12}`, $`t_2\Downarrow v_2`, $`[x\mapsto v_2]t_{12}\Downarrow v`를 갖는 값 호출 규칙으로 바꾸어라. 정리 34.11의 새 경우를 증명하라. 그다음 의미는 수이지만 새 규칙 아래에서 평가되지 않는 Nat 타입의 닫힌 항을 찾아라.

*심화 문제.* $`\mathsf{if}\ u\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`를 $`\mathsf{not}\ u`로 쓰자. $`E=\mathsf{fix}\ (\lambda f{:}\mathsf{Nat}\to\mathsf{Bool}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{not}\ (f\ (\mathsf{pred}\ x)))`로 두고, $`e_j`를 $`\llbracket E\rrbracket`의 근사라 하자. $`j`에 대한 귀납으로 $`e_j(\bot)=\bot`이고, $`k<j`일 때 $`e_j(k)`는 $`k`가 짝수이면 $`\mathrm{tt}`, $`k`가 홀수이면 $`\mathrm{ff}`이며, $`k\ge j`일 때 $`e_j(k)=\bot`임을 증명하라. 그다음 35–36장 없이, 짝수 $`n`에 대해 $`E\ \overline{n}\Downarrow\mathsf{true}`, 홀수 $`n`에 대해 $`E\ \overline{n}\Downarrow\mathsf{false}`임을 증명하라.

::::proofExercise
B-Fix. 먼저 카운트다운 $`K`에 대해 $`K\ \overline{1}\Downarrow 0`을 유도하고(예 34.6), 입력 0과 1에서 근사 $`g_0,g_1,g_2`를 계산하라(§34.3). 그다음 정리 34.11의 B-Fix 경우를 증명하고, 그것을 유도의 4번 줄에서 읽어라.

:::disclosure
증명 개요

$`P(D)\coloneqq\llbracket t\rrbracket=\llbracket v\rrbracket`로 두고 $`t\Downarrow v`의 유도 $`D`에 대해 귀납한다. 각 경우에서 결론에 해당하는 정의 34.8의 절로 $`\llbracket t\rrbracket`를 계산하고, 전제에 귀납가정을 적용한다. B-App은 보조정리 34.10(치환)을 쓴다. B-Fix는 고정점 등식 $`f(\mathrm{lfp}(f))=\mathrm{lfp}(f)`를 쓴다.
:::
::::

# 세미나 읽기
%%%
tag := "ch34-s7"
number := false
%%%

*정의 · 10분.* $`G`와 $`K`의 타입을 적어라(예 34.3). $`K\Downarrow H`를 유도하고(예 34.6의 1–4번 줄), 이 유도가 $`K` 호출의 종료에 대해 아무것도 가정하지 않는 이유를 말하라. 정의 34.8의 람다 추상·적용·$`\mathsf{fix}` 절을 적어라. 표 34.1을 소리 내어 읽고 $`(\lambda y.0)\ \Omega` 행을 예측하라.

*공동 증명 · 30분.* 한 사람은 안쪽 가드에서 바깥으로 $`K\ \overline{1}\Downarrow 0`의 유도를 쌓는다. 두 번째 사람은 $`F`의 세 경우로 입력 0과 1에서 $`g_0,g_1,g_2`를 계산한다. 세 번째 사람은 칠판에서 정리 34.11의 B-Fix 경우를 증명하고 4번 줄에서 읽는다. 이것이 칠판 경우이고, 보조정리 34.9와 정리 34.11의 나머지 경우는 독학으로 읽는다.

*증명 검토 · 20분.* 보조정리 34.10으로 B-App 경우를 증명하라. 연습문제 34.4로 이름 호출이 들어오는 곳을 짚어라. 따름정리 34.12를 $`K\ \Omega`에 적용하라. §34.5로 마무리하며 건전성으로 적절성을 증명할 수 없는 세 가지 이유를 말하라.

*진행자 힌트.* $`K`의 펼침 횟수를 산술 평가와 따로 세라. 입력 0에도 펼침이 한 번 필요하다.

# 해답과 더 읽을거리
%%%
tag := "ch34-s8"
number := false
%%%

*34.1.* 보조정리 34.9에 의해 가장 작은 단계는 $`j=4`이다. 가드는 $`\overline{3}`, $`\mathsf{pred}\ \overline{3}`, $`\mathsf{pred}\ (\mathsf{pred}\ \overline{3})`, $`\mathsf{pred}\ (\mathsf{pred}\ (\mathsf{pred}\ \overline{3}))`를 검사하며, 이들은 각각 $`\overline{3}`, $`\overline{2}`, $`\overline{1}`, $`0`으로 평가된다. 처음 세 가드는 $`\mathsf{false}`를, 마지막 가드는 $`\mathsf{true}`를 준다. B-Fix는 $`K`의 호출마다 한 번씩, 모두 네 번 쓰인다.

*34.2.* 성질 $`K\ \overline{n}\Downarrow 0`으로는 $`n+1`의 단계에서 $`K\ (\mathsf{pred}\ \overline{n+1})`을 평가해야 하는데, 그 인자가 수 항 $`\overline{n}`이 아니므로 귀납가정을 쓸 수 없다. 대신 $`n`에 대한 귀납으로 $`Q'(n)\coloneqq\forall u,\ (u\Downarrow\overline{n})\Rightarrow K\ u\Downarrow 0`을 증명한다. 두 경우 모두 예 34.6의 4번 줄을 첫 전제로 하는 B-App을 쓰므로 $`H_u\Downarrow 0`만 유도하면 된다. $`n=0`이면 B-IszeroZero로 $`\mathsf{iszero}\ u\Downarrow\mathsf{true}`이고, $`0\Downarrow 0`과 함께 B-IfTrue를 쓰면 $`H_u\Downarrow 0`이다. $`n+1`이면 $`u\Downarrow\mathsf{succ}\ \overline{n}`에서 $`\mathsf{iszero}\ u\Downarrow\mathsf{false}`와 $`\mathsf{pred}\ u\Downarrow\overline{n}`을 얻는다. $`Q'(n)`에서 $`K\ (\mathsf{pred}\ u)\Downarrow 0`이고, B-IfFalse에서 $`H_u\Downarrow 0`이다. B-Value와 함께 $`u=\overline{n}`으로 두면 된다. 호출마다 4번 줄의 사본이 하나씩 늘어나므로 B-Fix는 $`n+1`번 쓰인다.

*34.3.* 예 34.5에서처럼 $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega\Downarrow 0`이다. 함수 $`c_0`와 $`\llbracket K\rrbracket`는 모든 자연수에서 일치하고 $`\bot`에서 다르다. $`c_0(\bot)=0`인 반면 보조정리 34.9에 의해 $`\llbracket K\rrbracket(\bot)=\bot`이다. $`\llbracket K\ \Omega\rrbracket=\llbracket K\rrbracket(\bot)=\bot`이므로 따름정리 34.12에 의해 $`K\ \Omega`는 평가되지 않는다. 운영적으로는 $`H_\Omega`의 가드가 $`\Omega`를 평가해야 한다.

*34.4.* 귀납가정은 $`\llbracket t_1\rrbracket=\llbracket\lambda x{:}T_{11}.t_{12}\rrbracket`, $`\llbracket t_2\rrbracket=\llbracket v_2\rrbracket`, $`\llbracket[x\mapsto v_2]t_{12}\rrbracket=\llbracket v\rrbracket`이다. 그러면 $`s=v_2`로 보조정리 34.10을 써서 $`\llbracket t_1\ t_2\rrbracket=\llbracket t_{12}\rrbracket(\rho_\varnothing[x\mapsto\llbracket t_2\rrbracket])=\llbracket t_{12}\rrbracket(\rho_\varnothing[x\mapsto\llbracket v_2\rrbracket])=\llbracket[x\mapsto v_2]t_{12}\rrbracket=\llbracket v\rrbracket`를 얻는다. 따라서 값 호출도 여전히 건전하다. 그러나 $`(\lambda y{:}\mathsf{Nat}.0)\ \Omega`는 의미가 $`0`이지만 새 규칙 아래에서 평가되지 않는다. 이 의미를 쓰면 값 호출에서는 Nat에서의 적절성이 실패한다. 값 호출 모델은 엄격 함수를 써야 한다(표 34.1의 마지막 행 참고).

*심화 문제.* $`\mathsf{not}\ u`의 의미는 $`u`의 의미가 $`\mathrm{tt}`, $`\mathrm{ff}`, $`\bot`일 때 각각 $`\mathrm{ff}`, $`\mathrm{tt}`, $`\bot`이다. $`E`의 연산자는 $`e`를 $`\bot`에서 $`\bot`, $`0`에서 $`\mathrm{tt}`, $`k+1`에서 $`e(k)`의 부정을 값으로 갖는 함수로 보낸다. 보조정리 34.9에서처럼 $`j`에 대해 귀납하라. 부정은 $`k`의 홀짝을 $`k+1`의 홀짝으로 바꾸고 $`\bot`은 보존한다. 평가에 대해서는 34.2에서처럼 $`u\Downarrow\overline{n}`인 모든 닫힌 $`u`로 강화하고, $`n`에 대해 귀납하며, B-Fix와 B-App으로 $`E`를 펼쳐라.

*더 읽을거리 · 근사는 달라도 극한은 같다.* $`G`의 조건 항을 $`\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ 0`으로 바꾸어 보라. 새 연산자는 $`g`를 무시하므로 단계 1 근사가 이미 최소 고정점이며, 이는 $`\llbracket K\rrbracket`와 같다. 의미가 같아도 근사열은 다를 수 있다.

*더 읽을거리 · 출처.* Cambridge 강의 노트 6장은 합성성도 증명하고, 건전성을 써서 모든 문맥에서 프로그램을 비교한다. PCF의 기원은 G. D. Plotkin, “LCF considered as a programming language”, _Theoretical Computer Science_ 5 (1977)이다. Pierce, _Types and Programming Languages_ §11.11은 작은걸음 규칙을 쓰는 값 호출 언어에 $`\mathsf{fix}`를 더한다(이 책의 21장). [Cambridge 노트](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

# 출처와 형식화
%%%
tag := "ch34-notes"
number := false
%%%

Cambridge _Denotational Semantics_ 2025–26 강의 노트(2024년 12월 5일 판) §§5.1–5.2와 6장. 이 노트는 PCF, 그 평가 관계와 표시 의미론을 정의하고, 평가가 건전함(그들의 Theorem 28)을 증명한다. 이것이 정리 34.11이다. 보조정리 34.10은 그들의 Proposition 27을 닫힌 치환 항으로 특수화한 것이다. 그들의 규칙과 의미 절을 쓰되 항은 람다 언어 카드의 표기로 적었다. 카운트다운 예, 보조정리 34.9, 따름정리 34.12는 이 책의 것이다. [Cambridge 노트](https://www.cl.cam.ac.uk/teaching/2526/DenotSem/DenSem-Notes.pdf)

* *보조정리 34.9 (카운트다운의 근사).* 자체 진술. 종이 증명만 ([§34.3](chapter-34/index.html#ch34-s3)).
* *보조정리 34.10 (치환).* 원전: Cambridge 노트 §6.3, Proposition 27을 닫힌 치환 항으로 특수화. 종이 증명만 ([§34.4](chapter-34/index.html#ch34-s4)).
* *정리 34.11 (평가의 건전성).* 원전: Cambridge 노트, Theorem 28. 종이 증명만 ([§34.4](chapter-34/index.html#ch34-s4)).
* *따름정리 34.12 (의미가 $`\bot`이면 평가가 없다).* 정리 34.11에서 이 책이 자체 진술. 종이 증명만 ([§34.4](chapter-34/index.html#ch34-s4)).

이 장을 다루는 Lean 모듈은 아직 없으며, 번호 붙은 결과 네 개는 모두 종이로 증명한다.
