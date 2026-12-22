-- English SHA-256: 754e4382ce5c14b4b2cb09f4ef521814541a980c499ffcf8668d2beb086207c5
-- Terminology SHA-256: 8ca06bf3a71a5e3a0dd60f0d56fe51226129a95bb3e442845c717b07175f0b92
import VersoManual

open Verso.Genre Manual

#doc (Manual) "람다 언어 카드" =>
%%%
tag := "lambda-card"
file := "lambda-card"
number := false
%%%

2부의 두 물음은 항이 어떻게 한 걸음 진행하는가와 어떤 타입을 갖는가다. 예를 들어 [C.3](lambda-card/index.html#lambda-c3)에서 적용 $`(\lambda x{:}\mathsf{Bool}.x)\,\mathsf{true}`는 타입 규칙에 따라 타입 $`\mathsf{Bool}`을 갖고 평가 규칙에 따라 $`\mathsf{true}`로 한 걸음 진행한다. [C.8](lambda-card/index.html#lambda-c8)은 두 판단을 잇는 안전성 결과를 모은다.

* [C.1](lambda-card/index.html#lambda-c1)은 타입 없는 람다 항의 평가와 치환을 제시한다.
* 각 장은 앞 장들에서 도입한 타입 있는 구문을 그대로 유지한다. 타입 있는 언어는 [불과 자연수](lambda-card/index.html#lambda-c2)에서 시작해 [함수와 Unit](lambda-card/index.html#lambda-c3), [곱·합·Empty](lambda-card/index.html#lambda-c4), [일반 재귀와 동형 재귀 타입](lambda-card/index.html#lambda-c4p)을 차례로 덧붙인다. 문법에서 $`\cdots`는 앞서 도입한 형태들을 나타낸다.
* [C.5](lambda-card/index.html#lambda-c5)는 타입 있는 언어에 let을 덧붙인다. 추론 형식은 C.1의 타입 없는 항처럼 타입 주석을 생략한다. [C.5′](lambda-card/index.html#lambda-c5p)는 24장에서 다루는 독립 확장으로 레코드, `Top`, 서브타이핑, 포섭을 덧붙이며, 25–26장은 `Top`과 T-Sub가 없는 구문 주도 타입 체계로 돌아간다(System F와 서브타이핑의 완전한 결합인 $`F_{<:}`는 2부 범위 밖이다). [C.6](lambda-card/index.html#lambda-c6)은 평가 판단에 참조와 저장소를 덧붙인다. [C.7](lambda-card/index.html#lambda-c7)은 타입 추상화와 존재 패키지를 덧붙인다. [C.7′](lambda-card/index.html#lambda-c7p)는 타입 있는 예외와 CPS 제어(27장)를 덧붙인다. [C.9](lambda-card/index.html#lambda-c9)는 선형 타입과 아핀 타입의 부분구조 규칙(28장)을 제시한다. [C.8](lambda-card/index.html#lambda-c8)은 17–29장에 걸친 안전성 표의 1–10행을 모아 [`Safety.lean`](lean/Safety.html#safety)에서 하나로 통합한다.

규칙 이름은 Pierce의 _Types and Programming Languages_를 따른다. [원전 절](lambda-card/index.html#lambda-sources)에서 각 확장에 해당하는 대목을 확인할 수 있다.

# 판단과 표기 약속
%%%
tag := "lambda-judgments"
number := false
%%%

*기호 약속.* $`t,s,u`는 항, $`v`는 값, $`x,y,z`는 항 변수, $`w`는 클로저, $`\rho`는 환경, $`E`는 평가 문맥(27장에서는 처리기 없는 프레임으로 $`E_{\mathrm{nf}}`), $`\kappa`는 연속(16장), $`T,S,U`는 타입(27장에서는 고정된 예외 타입 $`T_{\mathrm{exn}}`, CPS 답 타입 $`R`), $`X,Y,Z`는 타입 변수, $`\Gamma,\Delta`는 타입 문맥, $`\sigma,\gamma`는 타입 치환, $`C`는 제약 집합, $`l`은 위치, $`\mu`는 저장소, $`\Sigma`는 저장소 타입을 나타낸다. 아래첨자와 프라임은 $`t_1`, $`t_{12}`, $`t'`처럼 메타변수를 구별할 뿐이다. 1부에서는 $`\sigma,\sigma',\sigma''`이 IMP 상태, $`\sigma_1,\sigma_2`가 중간 상태, $`\mu`가 변량(12장), $`\gamma`가 구체화(부록 A.4), $`C`와 $`S`가 코드와 스택(스택 기계 카드)을 뜻했다. 2부에서는 이 문자들이 여기서 정한 뜻을 갖는다. 기호 $`!`에도 주의하라. [C.6](lambda-card/index.html#lambda-c6)(25장)에서 $`{!}t`는 참조 셀에 대한 항 수준의 역참조이고, [C.9](lambda-card/index.html#lambda-c9)(28장)에서 $`{!}T`는 비제한(지수) 타입 양상이다.

*판단.* 평가 한 걸음은 $`t\to t'`으로 쓰고 “$`t`가 $`t'`으로 한 걸음 진행한다”라고 읽는다. 15장에서는 $`t\to_{\mathrm n}t'`(이름 호출), $`t\to_\beta t'`(완전 베타 축약), $`t\Rrightarrow t'`(병렬 축약)도 쓴다. 16장에서는 평가 상태 $`\langle t,\rho,\kappa\rangle`와 반환 상태 $`\langle\!\langle w,\kappa\rangle\!\rangle` 사이의 CEK 기계 한 걸음 전이를 $`S\Rightarrow S'`으로 쓴다. 25장부터는 $`t\mid\mu\to t'\mid\mu'`으로 쓴다. 평가는 작은걸음, 값 호출, 왼쪽에서 오른쪽 순서이며 람다 추상 안쪽에서는 어떤 규칙도 진행하지 않는다. 타입 판단은 $`\Gamma\mid\Sigma\vdash t:T`([C.9](lambda-card/index.html#lambda-c9)의 선형 계산에서는 $`\Gamma\vdash_{\mathrm L} t:T`)다. 이는 항의 구문과 구별되는 귀납적으로 정의된 관계로, 아래의 타입 규칙에 의한 유한한 유도가 존재할 때, 그리고 오직 그때에만 성립한다. 25장 전까지는 $`\Sigma`가 빈 저장소 타입이므로 생략한다. 곧 $`\Gamma\vdash t:T`는 $`\Gamma\mid\varnothing\vdash t:T`, $`\vdash t:T`는 $`\varnothing\mid\varnothing\vdash t:T`의 약자다. 어떤 타입 $`T`에 대해 $`\vdash t:T`이면(25장부터는 어떤 $`\Sigma`와 $`T`에 대해 $`\varnothing\mid\Sigma\vdash t:T`이면) 항 $`t`는 *타입이 있다*고 한다.

*괄호.* 적용은 왼쪽으로 결합하며 사영을 제외한 다른 모든 형태보다 강하게 결합한다. 사영도 왼쪽으로 결합하므로 $`t.2.1`은 $`(t.2).1`이다. 람다 추상의 본체와 if, let, case의 마지막 부분은 오른쪽으로 가능한 한 멀리 뻗는다. 화살표는 오른쪽으로 결합하므로 $`T_1\to T_2\to T_3`은 $`T_1\to(T_2\to T_3)`이다. 생성자 $`\times`와 $`+`는 $`\to`보다 강하게 결합한다. 그 밖의 묶음은 괄호로 적는다.

# C.1 타입 없는 람다 항과 CEK 기계 · 14–16장
%%%
tag := "lambda-c1"
number := false
%%%

타입 없는 조각에는 세 가지 항 형태와 한 가지 값 형태가 있다.

$$`t ::= x\mid\lambda x.t\mid t\ t\qquad\qquad v ::= \lambda x.t`

항은 변수, *람다 추상* $`\lambda x.t`, 또는 *적용* $`t_1\,t_2`다. 람다 추상 $`\lambda x.t`는 *매개변수* $`x`를 *본체* $`t` 안에 묶는다. $`x`의 출현이 매개변수 $`x`를 가진 람다 추상의 본체 안에 놓이면 *묶인* 출현이며, 가장 가까운 그러한 람다 추상에 속한다. 그 밖의 모든 출현은 *자유* 출현이다. *값*은 람다 추상이다. 앞의 괄호 규칙에 따라 $`\lambda x.f\,x\,y`는 $`\lambda x.((f\,x)\,y)`다.

*자유 변수.* 집합 $`\mathrm{FV}(t)`는 구조적 재귀로 정의한다.

$$`\mathrm{FV}(x)=\{x\}\qquad\mathrm{FV}(\lambda x.t_1)=\mathrm{FV}(t_1)\setminus\{x\}\qquad\mathrm{FV}(t_1\,t_2)=\mathrm{FV}(t_1)\cup\mathrm{FV}(t_2)`

$`\mathrm{FV}(t)=\varnothing`이면 항 $`t`를 *닫혀 있다*고 한다. 예를 들어 $`\mathrm{FV}(\lambda x.(\lambda x.x)\,y)=\{y\}`이다.

*알파 동치.* 항 안의 한 람다 추상 $`\lambda x.t_1`의 매개변수와 $`t_1` 안의 $`x`의 자유 출현들을 $`t_1` 어디에도 나타나지 않는 변수로 일제히 이름을 바꾼다. 이런 이름 바꾸기와 그 역과정을 유한 번 이어 얻는 항들은 서로 *알파 동치*다. 따라서 $`\lambda x.\lambda y.x`와 $`\lambda a.\lambda b.a`는 알파 동치이지만, $`\lambda a.\lambda b.b`는 이들과 알파 동치가 아니다. 알파 동치인 항들은 같은 항으로 본다. 아래의 모든 정의와 규칙은 임의의 대표 원소에 적용하며, 측면 조건이 요구할 때마다 묶인 변수의 이름을 바꾼다.

*포획 회피 치환.* 항 $`[x\mapsto s]t`는 $`t` 안의 $`x`의 자유 출현을 모두 $`s`로 바꾼다.

$$`\begin{aligned}
[x\mapsto s]x&=s\\
[x\mapsto s]y&=y&&\text{if }y\neq x\\
[x\mapsto s](\lambda y.t_1)&=\lambda y.\,[x\mapsto s]t_1&&\text{if }y\neq x\text{ and }y\notin\mathrm{FV}(s)\\
[x\mapsto s](t_1\,t_2)&=([x\mapsto s]t_1)\,([x\mapsto s]t_2)
\end{aligned}`

$`y=x`이거나 $`y\in\mathrm{FV}(s)`이면, 먼저 매개변수 $`y`를 $`x`와 다르고 $`s`와 $`t_1` 어디에도 나타나지 않는 변수로 이름을 바꾼다. 그러면 세 번째 등식이 적용된다. 예를 들어 $`[x\mapsto y](\lambda y.x\,y)=\lambda z.y\,z`이고, $`[x\mapsto s](\lambda x.t_1)=\lambda x.t_1`이다.

*값 호출 평가.* *레덱스*는 $`(\lambda x.t_{12})\,t_2` 꼴의 항이다. 한 걸음 $`t\to t'`은 다음 세 규칙으로 정의한다.

$$`\frac{t_1\to t_1'}{t_1\,t_2\to t_1'\,t_2}\;\textsf{E-App1}\qquad\frac{t_2\to t_2'}{v_1\,t_2\to v_1\,t_2'}\;\textsf{E-App2}`

$$`\frac{}{(\lambda x.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}`

연산자를 먼저 평가한다. 연산자가 값이 되면 피연산자를 평가한다. 레덱스는 피연산자가 값일 때에만 축약한다. E-AppAbs처럼 평가 전제가 없는 규칙은 *계산 규칙*, 평가 전제가 있는 규칙은 *합동 규칙*이다. $`t\to t'`을 만족하는 $`t'`이 없으면 항 $`t`는 *정규형*이다. 모든 값은 정규형이다. [A.6](imp-card/index.html#imp-a6)의 유한 경로와 같이, $`t`에서 0번 이상의 걸음으로 $`t'`에 도달할 때 $`t\to^*t'`으로 쓴다.

*비교를 위한 이름 호출.* 한 걸음 관계 $`t\to_{\mathrm n}t'`은 피연산자를 평가하지 않고 바로 치환한다. 규칙은 두 개다.

$$`\frac{t_1\to_{\mathrm n}t_1'}{t_1\,t_2\to_{\mathrm n}t_1'\,t_2}\;\textsf{N-App1}\qquad\frac{}{(\lambda x.t_{12})\,t_2\to_{\mathrm n}[x\mapsto t_2]t_{12}}\;\textsf{N-AppAbs}`

$`\Omega=(\lambda x.x\,x)\,(\lambda x.x\,x)`라 두자. E-AppAbs에 의해 $`\Omega\to\Omega`다. 항 $`(\lambda y.\lambda z.z)\,\Omega`는 E-App2에 의해 자기 자신으로 진행하는 반면, N-AppAbs에 의해 $`(\lambda y.\lambda z.z)\,\Omega\to_{\mathrm n}\lambda z.z`가 된다. N-App1과 N-AppAbs는 이 책의 이름이다.

*완전 베타 축약과 강정규화 · 15장, 30장.* 완전 베타 축약 $`t\to_\beta t'`은 람다 추상 본체 안쪽을 포함해 항 어디에 있는 레덱스든 축약하며, 네 규칙으로 정의한다(30장에서는 타입 주석이 붙은 람다 추상 $`\lambda x{:}T.t`로 그대로 확장한다).

$$`\frac{}{(\lambda x.t_{12})\,t_2\to_\beta [x\mapsto t_2]t_{12}}\;\textsf{R-Beta}\qquad\frac{t_1\to_\beta t_1'}{t_1\,t_2\to_\beta t_1'\,t_2}\;\textsf{R-App1}`

$$`\frac{t_2\to_\beta t_2'}{t_1\,t_2\to_\beta t_1\,t_2'}\;\textsf{R-App2}\qquad\frac{t\to_\beta t'}{\lambda x.t\to_\beta\lambda x.t'}\;\textsf{R-Abs}`

*강정규화하는* 항들의 집합 $`\mathrm{SN}`은 하나의 귀납 규칙에 대해 닫혀 있는 최소 집합이다.

$$`\frac{\forall t'.\ t\to_\beta t'\implies t'\in\mathrm{SN}}{t\in\mathrm{SN}}\;\textsf{SN-Intro}`

정규형은 전제를 공허하게 만족하므로 모든 정규형은 $`\mathrm{SN}`에 속한다. 30장은 타입이 있는 모든 STLC 항이 $`\mathrm{SN}`에 속함을 증명한다(정리 30.14).

*평가 문맥과 CEK 기계 · 16장.* 값 호출 평가 문맥 $`E`, 클로저 $`w`, 환경 $`\rho`, 연속 $`\kappa`, 상태 $`S`는 다음과 같이 정의한다.

$$`E ::= \square\mid E\,t\mid v\,E\qquad w ::= \langle\lambda x.t,\rho\rangle\qquad \rho ::= \varnothing\mid\rho[x\mapsto w]`

$$`\kappa ::= \mathsf{halt}\mid\mathsf{arg}(t,\rho,\kappa)\mid\mathsf{fn}(w,\kappa)\qquad S ::= \langle t,\rho,\kappa\rangle\mid\langle\!\langle w,\kappa\rangle\!\rangle`

기계 한 걸음 $`S\Rightarrow S'`은 다섯 규칙으로 정의한다([`PLBook.CEK`](lean/CEK.html)에 형식화됨).

$$`\begin{array}{lll}
\langle x,\rho,\kappa\rangle & \Rightarrow \langle\!\langle \rho(x),\kappa\rangle\!\rangle & \textsf{M-Var}\quad(x\in\mathrm{dom}(\rho))\\
\langle \lambda x.t,\rho,\kappa\rangle & \Rightarrow \langle\!\langle \langle\lambda x.t,\rho\rangle,\kappa\rangle\!\rangle & \textsf{M-Abs}\\
\langle t_1\,t_2,\rho,\kappa\rangle & \Rightarrow \langle t_1,\rho,\mathsf{arg}(t_2,\rho,\kappa)\rangle & \textsf{M-App}\\
\langle\!\langle w,\mathsf{arg}(t_2,\rho,\kappa)\rangle\!\rangle & \Rightarrow \langle t_2,\rho,\mathsf{fn}(w,\kappa)\rangle & \textsf{M-Arg}\\
\langle\!\langle w_2,\mathsf{fn}(\langle\lambda x.t_{12},\rho'\rangle,\kappa)\rangle\!\rangle & \Rightarrow \langle t_{12},\rho'[x\mapsto w_2],\kappa\rangle & \textsf{M-Call}
\end{array}`

# C.2 불과 자연수 · 17장
%%%
tag := "lambda-c2"
number := false
%%%

읽고 있는 장까지 도입된 구문을 사용한다. 타입 있는 언어는 불과 자연수로 시작한다. 아직 변수는 없다.

$$`t ::= \mathsf{true}\mid\mathsf{false}\mid\mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid 0\mid\mathsf{succ}\ t\mid\mathsf{pred}\ t\mid\mathsf{iszero}\ t`

$$`v ::= \mathsf{true}\mid\mathsf{false}\mid nv\qquad\qquad nv ::= 0\mid\mathsf{succ}\ nv`

$`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`에서 항 $`t_1`이 *가드*다. *수 값* $`nv`는 $`0`이거나 수 값의 후속이다. 항 $`\mathsf{succ}\ (\mathsf{pred}\ 0)`은 값이 아니다. 그 인자가 아직 한 걸음 더 진행해야 한다.

*평가.*

$$`\frac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t_2}\;\textsf{E-IfTrue}\qquad\frac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to t_3}\;\textsf{E-IfFalse}`

$$`\frac{t_1\to t_1'}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\to\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3}\;\textsf{E-If}\qquad\frac{t_1\to t_1'}{\mathsf{succ}\ t_1\to\mathsf{succ}\ t_1'}\;\textsf{E-Succ}`

$$`\frac{}{\mathsf{pred}\ 0\to 0}\;\textsf{E-PredZero}\qquad\frac{}{\mathsf{pred}\ (\mathsf{succ}\ nv_1)\to nv_1}\;\textsf{E-PredSucc}\qquad\frac{t_1\to t_1'}{\mathsf{pred}\ t_1\to\mathsf{pred}\ t_1'}\;\textsf{E-Pred}`

$$`\frac{}{\mathsf{iszero}\ 0\to\mathsf{true}}\;\textsf{E-IszeroZero}\qquad\frac{}{\mathsf{iszero}\ (\mathsf{succ}\ nv_1)\to\mathsf{false}}\;\textsf{E-IszeroSucc}\qquad\frac{t_1\to t_1'}{\mathsf{iszero}\ t_1\to\mathsf{iszero}\ t_1'}\;\textsf{E-IsZero}`

닫힌 항이 정규형이면서 값이 아니면 *막혀 있다*고 한다. 예를 들어 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`와 $`\mathsf{succ}\ \mathsf{false}`는 막혀 있다.

*타입과 타입 부여.*

$$`T ::= \mathsf{Bool}\mid\mathsf{Nat}`

$$`\frac{}{\Gamma\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{T-True}\qquad\frac{}{\Gamma\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{T-False}\qquad\frac{\Gamma\vdash t_1:\mathsf{Bool}\quad\Gamma\vdash t_2:T\quad\Gamma\vdash t_3:T}{\Gamma\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T}\;\textsf{T-If}`

$$`\frac{}{\Gamma\vdash 0:\mathsf{Nat}}\;\textsf{T-Zero}\qquad\frac{\Gamma\vdash t_1:\mathsf{Nat}}{\Gamma\vdash\mathsf{succ}\ t_1:\mathsf{Nat}}\;\textsf{T-Succ}\qquad\frac{\Gamma\vdash t_1:\mathsf{Nat}}{\Gamma\vdash\mathsf{pred}\ t_1:\mathsf{Nat}}\;\textsf{T-Pred}\qquad\frac{\Gamma\vdash t_1:\mathsf{Nat}}{\Gamma\vdash\mathsf{iszero}\ t_1:\mathsf{Bool}}\;\textsf{T-IsZero}`

여기서 $`\Gamma`는 타입 문맥(C.3)이다. 이 절의 규칙들은 문맥을 검사하지 않는다. 17장은 빈 문맥만 사용하며 $`\vdash t:T`로 쓴다([`ArithSafety.lean`](lean/ArithSafety.html)에 형식화됨). 예를 들어 $`\vdash\mathsf{if}\ \mathsf{iszero}\ 0\ \mathsf{then}\ \mathsf{succ}\ 0\ \mathsf{else}\ 0:\mathsf{Nat}`이다. 막힌 항 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`는 타입이 없다. T-If가 가드의 타입이 Bool이기를 요구하기 때문이다. T-If는 평가가 버리는 가지를 포함해 두 가지 모두에 타입을 부여한다.

# C.3 함수와 Unit · 18–19장
%%%
tag := "lambda-c3"
number := false
%%%

$$`T ::= \cdots\mid T\to T\mid\mathsf{Unit}`

$$`t ::= \cdots\mid x\mid\lambda x{:}T.t\mid t\ t\mid\mathsf{unit}\qquad\qquad v ::= \cdots\mid\lambda x{:}T.t\mid\mathsf{unit}`

$`\lambda x{:}T.t`의 주석 $`T`는 *매개변수 타입*이다. 람다 추상은 $`x`를 $`t` 안에 묶는다. 자유 변수, 알파 동치, 치환은 C.1의 정의를 확장한다. 특히 $`\mathrm{FV}(\lambda x{:}T.t_1)=\mathrm{FV}(t_1)\setminus\{x\}`이고, C.1의 측면 조건 아래에서 $`[x\mapsto s](\lambda y{:}T.t_1)=\lambda y{:}T.\,[x\mapsto s]t_1`이다. 상수에는 자유 변수가 없고 치환으로도 바뀌지 않는다. 변수를 묶지 않는 모든 구문에서는 $`\mathrm{FV}`가 직속 부분항들의 합집합을 취하고 치환이 각 직속 부분항에 작용한다. 뒤의 각 절은 자기 바인더를 명시하며, 각 바인더에서 치환은 C.1과 같이 묶인 변수의 이름을 바꾼다.

*타입 문맥.*

$$`\Gamma ::= \varnothing\mid\Gamma,x{:}T`

*타입 문맥*은 바인딩의 유한 열이다. $`\mathrm{dom}(\Gamma)`는 문맥이 묶는 변수의 집합이고, $`x{:}T\in\Gamma`는 바인딩 $`x{:}T`가 $`\Gamma`에 나타남을 뜻한다. 확장 $`\Gamma,x{:}T`는 $`x\notin\mathrm{dom}(\Gamma)`일 때에만 형성한다. 이 조건을 만족하기 위해 필요하면 묶인 변수의 이름을 바꾼다.

*타입 부여.*

$$`\frac{x{:}T\in\Gamma}{\Gamma\vdash x:T}\;\textsf{T-Var}\qquad\frac{\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\lambda x{:}T_1.t_2:T_1\to T_2}\;\textsf{T-Abs}`

$$`\frac{\Gamma\vdash t_1:T_{11}\to T_{12}\quad\Gamma\vdash t_2:T_{11}}{\Gamma\vdash t_1\,t_2:T_{12}}\;\textsf{T-App}\qquad\frac{}{\Gamma\vdash\mathsf{unit}:\mathsf{Unit}}\;\textsf{T-Unit}`

*평가.* E-App1과 E-App2는 C.1의 규칙과 같되, 이제 $`v`가 타입 있는 언어의 모든 값을 나타낸다. 계산 규칙은 타입 주석을 그대로 지닌다.

$$`\frac{}{(\lambda x{:}T_{11}.t_{12})\,v_2\to[x\mapsto v_2]t_{12}}\;\textsf{E-AppAbs}`

상수 $`\mathsf{unit}`은 값이며 평가 규칙이 없다. 예를 들어 T-App에 의해 $`\vdash(\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x)\,0:\mathsf{Nat}`이고, E-AppAbs에 의해 $`(\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x)\,0\to\mathsf{succ}\ 0`이다. 모든 주석을 지워 $`\lambda x{:}T.`를 $`\lambda x.`로 바꾸면 이 절의 함수 항은 C.1로, E-AppAbs는 C.1의 규칙으로 대응한다.

*순차 합성.* 항 $`t_1;t_2`는 $`x\notin\mathrm{FV}(t_2)`일 때 $`(\lambda x{:}\mathsf{Unit}.t_2)\,t_1`의 약자다. 이는 $`t_1`을 값으로 평가해 버린 뒤 $`t_2`로 이어간다. 25장에서 이 표기를 사용한다.

# C.4 곱, 합, Empty · 20장
%%%
tag := "lambda-c4"
number := false
%%%

$$`T ::= \cdots\mid T\times T\mid T+T\mid\mathsf{Empty}`

$$`t ::= \cdots\mid\{t,t\}\mid t.1\mid t.2\mid\mathsf{inl}\ t\ \mathsf{as}\ T\mid\mathsf{inr}\ t\ \mathsf{as}\ T\mid\mathsf{case}\ t\ \mathsf{of}\ \mathsf{inl}\ x\Rightarrow t\mid\mathsf{inr}\ x\Rightarrow t\mid\mathsf{abort}_T\ t`

$$`v ::= \cdots\mid\{v,v\}\mid\mathsf{inl}\ v\ \mathsf{as}\ T\mid\mathsf{inr}\ v\ \mathsf{as}\ T`

*사영* $`t.1`과 $`t.2`는 *쌍* $`\{t_1,t_2\}`의 성분을 고른다. *주입* $`\mathsf{inl}\ t\ \mathsf{as}\ T`와 $`\mathsf{inr}\ t\ \mathsf{as}\ T`는 주입되는 항만으로는 정해지지 않는 전체 합 타입 $`T`를 함께 적는다. $`\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2`에서는 변수 $`x_1`이 $`t_1`에, $`x_2`가 $`t_2`에 묶인다.

*쌍의 평가.*

$$`\frac{}{\{v_1,v_2\}.1\to v_1}\;\textsf{E-PairBeta1}\qquad\frac{}{\{v_1,v_2\}.2\to v_2}\;\textsf{E-PairBeta2}\qquad\frac{t_1\to t_1'}{t_1.1\to t_1'.1}\;\textsf{E-Proj1}\qquad\frac{t_1\to t_1'}{t_1.2\to t_1'.2}\;\textsf{E-Proj2}`

$$`\frac{t_1\to t_1'}{\{t_1,t_2\}\to\{t_1',t_2\}}\;\textsf{E-Pair1}\qquad\frac{t_2\to t_2'}{\{v_1,t_2\}\to\{v_1,t_2'\}}\;\textsf{E-Pair2}`

*합의 평가.*

$$`\frac{}{\mathsf{case}\ (\mathsf{inl}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2\to[x_1\mapsto v_0]t_1}\;\textsf{E-CaseInl}`

$$`\frac{}{\mathsf{case}\ (\mathsf{inr}\ v_0\ \mathsf{as}\ T_0)\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2\to[x_2\mapsto v_0]t_2}\;\textsf{E-CaseInr}`

$$`\frac{t_0\to t_0'}{\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2\to\mathsf{case}\ t_0'\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2}\;\textsf{E-Case}`

$$`\frac{t_1\to t_1'}{\mathsf{inl}\ t_1\ \mathsf{as}\ T_2\to\mathsf{inl}\ t_1'\ \mathsf{as}\ T_2}\;\textsf{E-Inl}\qquad\frac{t_1\to t_1'}{\mathsf{inr}\ t_1\ \mathsf{as}\ T_2\to\mathsf{inr}\ t_1'\ \mathsf{as}\ T_2}\;\textsf{E-Inr}`

*타입 부여.*

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma\vdash t_2:T_2}{\Gamma\vdash\{t_1,t_2\}:T_1\times T_2}\;\textsf{T-Pair}\qquad\frac{\Gamma\vdash t_1:T_{11}\times T_{12}}{\Gamma\vdash t_1.1:T_{11}}\;\textsf{T-Proj1}\qquad\frac{\Gamma\vdash t_1:T_{11}\times T_{12}}{\Gamma\vdash t_1.2:T_{12}}\;\textsf{T-Proj2}`

$$`\frac{\Gamma\vdash t_1:T_1}{\Gamma\vdash\mathsf{inl}\ t_1\ \mathsf{as}\ T_1+T_2:T_1+T_2}\;\textsf{T-Inl}\qquad\frac{\Gamma\vdash t_1:T_2}{\Gamma\vdash\mathsf{inr}\ t_1\ \mathsf{as}\ T_1+T_2:T_1+T_2}\;\textsf{T-Inr}`

$$`\frac{\Gamma\vdash t_0:T_1+T_2\quad\Gamma,x_1{:}T_1\vdash t_1:T\quad\Gamma,x_2{:}T_2\vdash t_2:T}{\Gamma\vdash\mathsf{case}\ t_0\ \mathsf{of}\ \mathsf{inl}\ x_1\Rightarrow t_1\mid\mathsf{inr}\ x_2\Rightarrow t_2:T}\;\textsf{T-Case}`

예를 들어 E-PairBeta2에 의해 $`\{\mathsf{succ}\ 0,\mathsf{true}\}.2\to\mathsf{true}`이고, T-Inl에 의해 $`\vdash\mathsf{inl}\ 0\ \mathsf{as}\ \mathsf{Nat}+\mathsf{Bool}:\mathsf{Nat}+\mathsf{Bool}`이다.

*빈 타입 (커리–하워드 확장).* 타입 $`\mathsf{Empty}`에는 값 형태도 도입 규칙도 없으며, $`\mathsf{abort}_T\ t`가 이를 제거한다(C.2–C.4와 함께 [`STLC.lean`](lean/STLC.html)에 형식화됨).

$$`\frac{\Gamma\vdash t:\mathsf{Empty}}{\Gamma\vdash\mathsf{abort}_T\ t:T}\;\textsf{T-Abort}\qquad\frac{t\to t'}{\mathsf{abort}_T\ t\to\mathsf{abort}_T\ t'}\;\textsf{E-Abort}`

# C.4′ 일반 재귀와 동형 재귀 타입 · 21장
%%%
tag := "lambda-c4p"
number := false
%%%

$$`T ::= \cdots\mid X\mid\mu X.T`

$$`t ::= \cdots\mid\mathsf{fix}\ t\mid\mathsf{fold}\,[T]\ t\mid\mathsf{unfold}\,[T]\ t\qquad\qquad v ::= \cdots\mid\mathsf{fold}\,[T]\ v`

$`\mathsf{fix}\ t`는 결코 값이 아니며 변수를 묶지 않는다. 재귀 타입 $`\mu X.T`는 타입 변수 $`X`를 $`T` 안에 묶으며, 타입 문맥과 주석 $`[T]`에는 닫힌 타입만 나타난다. $`\mathsf{fold}`와 $`\mathsf{unfold}`는 모두 항 변수를 묶지 않는다.

*`fix`의 평가와 타입 부여.*

$$`\frac{\Gamma\vdash t_1:T_1\to T_1}{\Gamma\vdash\mathsf{fix}\ t_1:T_1}\;\textsf{T-Fix}\qquad\frac{t_1\to t_1'}{\mathsf{fix}\ t_1\to\mathsf{fix}\ t_1'}\;\textsf{E-Fix}\qquad\frac{}{\mathsf{fix}\ (\lambda x{:}T_1.t_2)\to[x\mapsto\mathsf{fix}\ (\lambda x{:}T_1.t_2)]t_2}\;\textsf{E-FixBeta}`

파생 형태 $`\mathsf{letrec}\ x{:}T_1=t_1\ \mathsf{in}\ t_2`는 $`\mathsf{let}\ x=\mathsf{fix}\ (\lambda x{:}T_1.t_1)\ \mathsf{in}\ t_2`(또는 $`(\lambda x{:}T_1.t_2)\,(\mathsf{fix}\ (\lambda x{:}T_1.t_1))`)의 약자다.

*동형 재귀 타입의 평가와 타입 부여.* $`U=\mu X.T_1`이라 두자.

$$`\frac{\Gamma\vdash t_1:[X\mapsto U]T_1}{\Gamma\vdash\mathsf{fold}\,[U]\ t_1:U}\;\textsf{T-Fold}\qquad\frac{\Gamma\vdash t_1:U}{\Gamma\vdash\mathsf{unfold}\,[U]\ t_1:[X\mapsto U]T_1}\;\textsf{T-Unfold}`

$$`\frac{}{\mathsf{unfold}\,[S]\,(\mathsf{fold}\,[T]\ v_1)\to v_1}\;\textsf{E-UnfldFld}\qquad\frac{t_1\to t_1'}{\mathsf{fold}\,[T]\ t_1\to\mathsf{fold}\,[T]\ t_1'}\;\textsf{E-Fld}\qquad\frac{t_1\to t_1'}{\mathsf{unfold}\,[T]\ t_1\to\mathsf{unfold}\,[T]\ t_1'}\;\textsf{E-Unfld}`

# C.5 추론 형식, let, 타입 스킴 · 22–23장
%%%
tag := "lambda-c5"
number := false
%%%

*주석 없는 항 · 22장.* 추론 형식은 타입 있는 언어에서 타입 주석을 지운다.

$$`t ::= x\mid\lambda x.t\mid t\ t\mid\mathsf{unit}\mid\mathsf{true}\mid\mathsf{false}\mid\mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t\mid 0\mid\mathsf{succ}\ t\mid\mathsf{pred}\ t\mid\mathsf{iszero}\ t\mid\{t,t\}\mid t.1\mid t.2`

23장에서는 $`\mathsf{let}\ x=t\ \mathsf{in}\ t`(아래)를 덧붙인다. 값과 평가 규칙은 C.1–C.4에서 주석을 지운 것이다. 따라서 E-AppAbs는 $`(\lambda x.t_{12})\,v_2\to[x\mapsto v_2]t_{12}`가 되고, $`t_1;t_2`는 $`x\notin\mathrm{FV}(t_2)`일 때 $`(\lambda x.t_2)\,t_1`의 약자가 된다. 합 타입은 추론 형식에 포함하지 않는다.

*타입 변수가 있는 타입.*

$$`T ::= X\mid\mathsf{Bool}\mid\mathsf{Nat}\mid\mathsf{Unit}\mid T\to T\mid T\times T`

타입 변수 $`X,Y,Z`는 무한 집합에서 뽑는다. 이 절에서 타입 변수는 추론이 아직 정하지 않은 타입을 나타내며 바인더가 필요 없다. $`\mathrm{FV}(T)`는 $`T`에 나타나는 타입 변수들의 집합이다.

*주석 없는 항의 타입 부여.* 타입 규칙은 위 형태들에 대한 C.2–C.4의 규칙에서 T-Abs를 주석 없는 형태로 바꾼 것이다. 여기서 매개변수 타입 $`T_1`은 임의의 타입이다.

$$`\frac{\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\lambda x.t_2:T_1\to T_2}\;\textsf{T-Abs}`

예를 들어 $`\vdash\lambda x.x:\mathsf{Nat}\to\mathsf{Nat}`이고 $`\vdash\lambda x.x:X\to X`다.

*타입 치환.* *타입 치환* $`\sigma=[X_1\mapsto T_1,\ldots,X_n\mapsto T_n]`(여기서 $`X_i`들은 서로 다르다)은 타입 변수에서 타입으로 가는 유한 사상이다. $`\mathrm{dom}(\sigma)=\{X_1,\ldots,X_n\}`이고, $`[\,]`은 빈 치환이다. $`\sigma T`는 $`T` 안의 각 $`X_i`의 모든 출현을 한꺼번에 $`T_i`로 바꾼다. 예를 들어 $`[X\mapsto\mathsf{Nat},Y\mapsto X\to X](X\to Y)=\mathsf{Nat}\to(X\to X)`이다. 치환은 문맥 안의 각 타입에 작용함으로써 문맥에 작용하고, 각 등식의 양변에 작용함으로써 제약 집합에 작용한다. 합성은 $`(\sigma\circ\gamma)T=\sigma(\gamma T)`다. 어떤 치환 $`\gamma`에 대해 $`\sigma'=\gamma\circ\sigma`이면 $`\sigma`가 $`\sigma'`보다 *더 일반적인* 치환이라 하고 $`\sigma\sqsubseteq\sigma'`으로 쓴다.

*제약 집합.* *제약 집합* $`C`는 타입 사이의 등식 $`S=T`들의 유한 집합이다. $`C`의 모든 등식 $`S=T`에 대해 $`\sigma S`와 $`\sigma T`가 완전히 같으면 치환 $`\sigma`가 $`C`를 *단일화*한다고 한다. $`C`의 *주 단일화자*는 $`C`의 모든 단일화자 $`\sigma'`에 대해 $`\sigma\sqsubseteq\sigma'`인 $`C`의 단일화자 $`\sigma`다.

*제약 타입 부여.* 판단 $`\Gamma\vdash t:T\mid_{\mathcal X}C`는 $`C`의 등식들이 성립할 때마다 $`\Gamma` 아래에서 $`t`가 타입 $`T`를 가짐을 뜻한다. $`\mathcal X`는 유도 과정에서 도입된 타입 변수들의 집합이다. 규칙이 $`\mathcal X`에 새로 덧붙이는 모든 타입 변수는 *새 변수*다. 곧 유도 안의 다른 모든 타입 변수, $`\Gamma`의 타입 변수, 결론의 다른 부분에 나오는 타입 변수와 모두 다르다. TAPL은 이 요구를 명시적인 측면 조건으로 적는다.

$$`\frac{x{:}T\in\Gamma}{\Gamma\vdash x:T\mid_{\varnothing}\varnothing}\;\textsf{CT-Var}\qquad\frac{\Gamma,x{:}X\vdash t_2:T_2\mid_{\mathcal X}C\quad X\ \text{fresh}}{\Gamma\vdash\lambda x.t_2:X\to T_2\mid_{\mathcal X\cup\{X\}}C}\;\textsf{CT-AbsInf}`

$$`\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X_1}C_1\quad\Gamma\vdash t_2:T_2\mid_{\mathcal X_2}C_2\quad X\ \text{fresh}}{\Gamma\vdash t_1\,t_2:X\mid_{\mathcal X_1\cup\mathcal X_2\cup\{X\}}C_1\cup C_2\cup\{T_1=T_2\to X\}}\;\textsf{CT-App}`

$$`\frac{}{\Gamma\vdash\mathsf{true}:\mathsf{Bool}\mid_{\varnothing}\varnothing}\;\textsf{CT-True}\qquad\frac{}{\Gamma\vdash\mathsf{false}:\mathsf{Bool}\mid_{\varnothing}\varnothing}\;\textsf{CT-False}\qquad\frac{}{\Gamma\vdash 0:\mathsf{Nat}\mid_{\varnothing}\varnothing}\;\textsf{CT-Zero}`

$$`\frac{\Gamma\vdash t_1:T\mid_{\mathcal X}C}{\Gamma\vdash\mathsf{succ}\ t_1:\mathsf{Nat}\mid_{\mathcal X}C\cup\{T=\mathsf{Nat}\}}\;\textsf{CT-Succ}\qquad\frac{\Gamma\vdash t_1:T\mid_{\mathcal X}C}{\Gamma\vdash\mathsf{pred}\ t_1:\mathsf{Nat}\mid_{\mathcal X}C\cup\{T=\mathsf{Nat}\}}\;\textsf{CT-Pred}`

$$`\frac{\Gamma\vdash t_1:T\mid_{\mathcal X}C}{\Gamma\vdash\mathsf{iszero}\ t_1:\mathsf{Bool}\mid_{\mathcal X}C\cup\{T=\mathsf{Nat}\}}\;\textsf{CT-IsZero}`

$$`\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X_1}C_1\quad\Gamma\vdash t_2:T_2\mid_{\mathcal X_2}C_2\quad\Gamma\vdash t_3:T_3\mid_{\mathcal X_3}C_3}{\Gamma\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T_2\mid_{\mathcal X_1\cup\mathcal X_2\cup\mathcal X_3}C_1\cup C_2\cup C_3\cup\{T_1=\mathsf{Bool},T_2=T_3\}}\;\textsf{CT-If}`

*Unit과 쌍.* TAPL에는 이 형태들의 제약 규칙이 없다. 이 책에서는 다음 규칙을 사용한다.

$$`\frac{}{\Gamma\vdash\mathsf{unit}:\mathsf{Unit}\mid_{\varnothing}\varnothing}\;\textsf{CT-Unit}\qquad\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X_1}C_1\quad\Gamma\vdash t_2:T_2\mid_{\mathcal X_2}C_2}{\Gamma\vdash\{t_1,t_2\}:T_1\times T_2\mid_{\mathcal X_1\cup\mathcal X_2}C_1\cup C_2}\;\textsf{CT-Pair}`

$$`\frac{\Gamma\vdash t_1:T\mid_{\mathcal X}C\quad X_1,X_2\ \text{fresh}}{\Gamma\vdash t_1.1:X_1\mid_{\mathcal X\cup\{X_1,X_2\}}C\cup\{T=X_1\times X_2\}}\;\textsf{CT-Proj1}\qquad\frac{\Gamma\vdash t_1:T\mid_{\mathcal X}C\quad X_1,X_2\ \text{fresh}}{\Gamma\vdash t_1.2:X_2\mid_{\mathcal X\cup\{X_1,X_2\}}C\cup\{T=X_1\times X_2\}}\;\textsf{CT-Proj2}`

예를 들어 $`x{:}X` 아래에서 규칙 CT-Var는 $`x:X\mid_{\varnothing}\varnothing`을 주고, CT-Succ는 $`\mathsf{succ}\ x:\mathsf{Nat}\mid_{\varnothing}\{X=\mathsf{Nat}\}`을 준다. 이어서 CT-AbsInf는 $`\vdash\lambda x.\mathsf{succ}\ x:X\to\mathsf{Nat}\mid_{\{X\}}\{X=\mathsf{Nat}\}`을 준다.

*해와 주 타입.* $`\Gamma\vdash t:S\mid_{\mathcal X}C`라 하자. $`(\Gamma,t,S,C)`의 *해*는 $`\sigma`가 $`C`를 단일화하고 $`\sigma S=T`를 만족하는 쌍 $`(\sigma,T)`다. 모든 해 $`(\sigma',T')`에 대해 $`\sigma\sqsubseteq\sigma'`이면 이 해를 *주 해*라 한다. 주 해의 타입 $`T`가 $`\Gamma` 아래에서 $`t`의 *주 타입*이다.

*단일화.* 함수 $`\mathrm{unify}`는 제약 집합을 받아 실패하거나 치환을 돌려준다. 각 경우는 위에서부터 차례로 시도한다.

$$`\begin{aligned}
\mathrm{unify}(\varnothing)&=[\,]\\
\mathrm{unify}(\{S=T\}\cup C')&=\begin{cases}
\mathrm{unify}(C') & \text{if } S \text{ and } T \text{ are identical}\\
\mathrm{unify}([X\mapsto T]C')\circ[X\mapsto T] & \text{if } S \text{ is a variable } X \text{ and } X\notin\mathrm{FV}(T)\\
\mathrm{unify}([X\mapsto S]C')\circ[X\mapsto S] & \text{if } T \text{ is a variable } X \text{ and } X\notin\mathrm{FV}(S)\\
\mathrm{unify}(C'\cup\{S_1=T_1,S_2=T_2\}) & \text{if } S=S_1\to S_2 \text{ and } T=T_1\to T_2\\
\mathrm{unify}(C'\cup\{S_1=T_1,S_2=T_2\}) & \text{if } S=S_1\times S_2 \text{ and } T=T_1\times T_2\\
\text{fail} & \text{otherwise}
\end{cases}
\end{aligned}`

검사 $`X\notin\mathrm{FV}(T)`가 *출현 검사*다. 곱 경우는 TAPL 알고리즘에 이 책이 덧붙인 것이다. 22장은 타입 변수, Bool, Nat, $`\to`로 만든 타입들에 대해 $`\mathrm{unify}(C)`가 실패할 필요충분조건은 $`C`에 단일화자가 없는 것이고, 그렇지 않으면 $`C`의 주 단일화자를 돌려줌을 증명한다([`Unify.lean`](lean/Unify.html)에 형식화됨). 연습문제 22.4가 곱 경우를 덧붙인다. 예를 들어 $`\{X\to X=\mathsf{Nat}\to Y\}`에 대해 화살표 경우는 $`\{X=\mathsf{Nat},X=Y\}`를 내놓는다. $`X=\mathsf{Nat}`을 먼저 택하면 결과는 $`[Y\mapsto\mathsf{Nat}]\circ[X\mapsto\mathsf{Nat}]`이며, $`\{X=X\to Y\}`는 출현 검사에서 실패한다.

*let · 23장.* 항 $`\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2`는 $`x`를 $`t_2`에는 묶지만 $`t_1`에는 묶지 않으므로 $`\mathrm{FV}(\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2)=\mathrm{FV}(t_1)\cup(\mathrm{FV}(t_2)\setminus\{x\})`이다. 이 항은 타입 있는 언어와 추론 형식 모두에 속한다. 어떤 let 항도 값이 아니다.

$$`\frac{}{\mathsf{let}\ x=v_1\ \mathsf{in}\ t_2\to[x\mapsto v_1]t_2}\;\textsf{E-LetV}\qquad\frac{t_1\to t_1'}{\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2\to\mathsf{let}\ x=t_1'\ \mathsf{in}\ t_2}\;\textsf{E-Let}`

타입 있는 언어에서 let의 타입 규칙은 다음과 같다.

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-Let}`

추론 형식에서는 let에 타입 스킴으로 타입을 부여한다.

*타입 스킴 · 23장.* *타입 스킴*은 $`n\ge 0`이고 $`T`가 이 절의 타입일 때 $`\forall X_1\ldots X_n.T` 꼴이다. $`n=0`이면 타입 $`T`와 같다. 스킴은 오직 문맥 안에만 나타난다. 추론 형식에서 문맥은 각 변수를 스킴에 묶어 $`\Gamma ::= \varnothing\mid\Gamma,x{:}\forall X_1\ldots X_n.T`가 되며, 람다 추상으로 묶인 변수는 $`n=0`인 스킴을 받는다. 스킴은 결코 항의 타입이 되지 않으며 타입 안에도 나타나지 않는다. 스킴의 양화사는 C.7의 타입 $`\forall X.T`와 다르다. $`\mathrm{FV}(\forall X_1\ldots X_n.T)=\mathrm{FV}(T)\setminus\{X_1,\ldots,X_n\}`이고, $`\mathrm{FV}(\Gamma)`는 $`\Gamma`에 들어 있는 스킴들의 $`\mathrm{FV}`의 합집합이다. $`\forall X_1\ldots X_n.T`의 *인스턴스*는 $`[X_1\mapsto T_1,\ldots,X_n\mapsto T_n]T` 꼴의 타입이다. 양화 변수의 이름만 다른 스킴들은 같은 것으로 본다. 타입 치환 $`\sigma`를 스킴에 적용할 때는 먼저 양화 변수들을 $`\mathrm{dom}(\sigma)`에 속하지 않고 $`X\in\mathrm{dom}(\sigma)`인 어떤 $`\sigma X`에도 나타나지 않는 새 변수들로 이름을 바꾼 뒤 본체에 적용한다(23장, §23.3).

*일반화.* 문맥에 스킴이 들어오면 T-Var와 T-Let은 다음 두 규칙으로 바뀐다. $`n=0`일 때 이 규칙들은 각각 T-Var와 T-Let이 된다.

$$`\frac{x{:}\forall X_1\ldots X_n.T\in\Gamma}{\Gamma\vdash x:[X_1\mapsto T_1,\ldots,X_n\mapsto T_n]T}\;\textsf{T-VarInst}`

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma,x{:}\forall X_1\ldots X_n.T_1\vdash t_2:T_2\quad\{X_1,\ldots,X_n\}\cap\mathrm{FV}(\Gamma)=\varnothing}{\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-LetGen}`

T-LetGen의 마지막 전제가 *일반화 조건*이다. 타입 변수는 $`\Gamma`에서 자유 변수가 아닐 때에만 양화할 수 있다. 제약 규칙은 TAPL §22.7의 절차를 따른다. CT-VarInst가 CT-Var를 대체하고 CT-LetGen이 let에 타입을 부여한다.

$$`\frac{x{:}\forall X_1\ldots X_n.T\in\Gamma\quad Y_1,\ldots,Y_n\ \text{fresh}}{\Gamma\vdash x:[X_1\mapsto Y_1,\ldots,X_n\mapsto Y_n]T\mid_{\{Y_1,\ldots,Y_n\}}\varnothing}\;\textsf{CT-VarInst}`

$$`\frac{\begin{gathered}\Gamma\vdash t_1:S_1\mid_{\mathcal X_1}C_1\qquad\sigma=\mathrm{unify}(C_1)\qquad\{Y_1,\ldots,Y_n\}=\mathrm{FV}(\sigma S_1)\setminus\mathrm{FV}(\sigma\Gamma)\\\sigma\Gamma,x{:}\forall Y_1\ldots Y_n.\sigma S_1\vdash t_2:S_2\mid_{\mathcal X_2}C_2\end{gathered}}{\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:S_2\mid_{\mathcal X_1\cup\mathcal X_2}C_1\cup C_2}\;\textsf{CT-LetGen}`

CT-LetGen은 먼저 $`t_1`의 제약을 풀고, 양화할 변수를 계산하기 전에 그 해를 $`\Gamma`에 적용한다. $`\mathrm{unify}(C_1)`이 실패하면 그 let 항에는 제약 타입 부여가 없다. 결론은 $`\Gamma`의 변수에 걸린 등식들이 계속 효력을 갖도록 $`C_1`을 유지한다. 예를 들어 $`\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \mathsf{if}\ \mathit{id}\ \mathsf{true}\ \mathsf{then}\ \mathit{id}\ 0\ \mathsf{else}\ 0`에서 우변은 제약 없이 $`X\to X`를 주므로 $`\mathit{id}{:}\forall X.X\to X`가 된다. $`\mathit{id}`의 두 출현은 새 인스턴스 $`Y_1\to Y_1`과 $`Y_2\to Y_2`를 받아 각각 $`\mathsf{Bool}\to Z_1`과 $`\mathsf{Nat}\to Z_2`와 단일화된다. 전체 항은 타입 Nat을 갖는다.

# C.5′ 서브타이핑과 레코드 · 24장
%%%
tag := "lambda-c5p"
number := false
%%%

$$`T ::= \cdots\mid\mathsf{Top}\mid\{\ell_i{:}T_i\}^{i\in1..n}\qquad t ::= \cdots\mid\{\ell_i{=}t_i\}^{i\in1..n}\mid t.\ell\qquad v ::= \cdots\mid\{\ell_i{=}v_i\}^{i\in1..n}`

한 레코드 안의 레이블 $`\ell_i`들은 서로 다르며, $`n=0`일 때 빈 레코드 $`\{\}`을 얻는다.

*레코드의 평가.*

$$`\frac{}{\{\ell_i{=}v_i\}^{i\in1..n}.\ell_j\to v_j}\;\textsf{E-ProjRcd}\qquad\frac{t_1\to t_1'}{t_1.\ell\to t_1'.\ell}\;\textsf{E-Proj}`

$$`\frac{t_j\to t_j'}{\{\ell_i{=}v_i\}^{i\in1..j-1},\ell_j{=}t_j,\{\ell_k{=}t_k\}^{k\in j+1..n}\to\{\ell_i{=}v_i\}^{i\in1..j-1},\ell_j{=}t_j',\{\ell_k{=}t_k\}^{k\in j+1..n}}\;\textsf{E-Rcd}`

*선언적 서브타이핑.*

$$`\frac{}{S<:S}\;\textsf{S-Refl}\qquad\frac{S<:U\quad U<:T}{S<:T}\;\textsf{S-Trans}\qquad\frac{}{S<:\mathsf{Top}}\;\textsf{S-Top}\qquad\frac{T_1<:S_1\quad S_2<:T_2}{S_1\to S_2<:T_1\to T_2}\;\textsf{S-Arrow}`

$$`\frac{}{\{\ell_i{:}T_i\}^{i\in1..n+k}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdWidth}\qquad\frac{S_i<:T_i\ \text{for each }i}{\{\ell_i{:}S_i\}^{i\in1..n}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdDepth}`

$$`\frac{\{k_j{:}S_j\}^{j\in1..n}\ \text{is a permutation of}\ \{\ell_i{:}T_i\}^{i\in1..n}}{\{k_j{:}S_j\}^{j\in1..n}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{S-RcdPerm}`

*포섭이 있는 타입 부여.*

$$`\frac{\Gamma\vdash t_i:T_i\ \text{for each }i\in1..n}{\Gamma\vdash\{\ell_i{=}t_i\}^{i\in1..n}:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{T-Rcd}\qquad\frac{\Gamma\vdash t_1:\{\ell_i{:}T_i\}^{i\in1..n}}{\Gamma\vdash t_1.\ell_j:T_j}\;\textsf{T-Proj}\qquad\frac{\Gamma\vdash t:S\quad S<:T}{\Gamma\vdash t:T}\;\textsf{T-Sub}`

*알고리즘적 서브타이핑.* 선언적 서브타이핑과의 동치와 함께 [`Subtyping.lean`](lean/Subtyping.html)에 형식화되어 있다.

$$`\frac{}{\vdash_{\mathrm a}S<:\mathsf{Top}}\;\textsf{SA-Top}\qquad\frac{B\in\{\mathsf{Bool},\mathsf{Nat},\mathsf{Unit}\}}{\vdash_{\mathrm a}B<:B}\;\textsf{SA-Base}\qquad\frac{\vdash_{\mathrm a}T_1<:S_1\quad\vdash_{\mathrm a}S_2<:T_2}{\vdash_{\mathrm a}S_1\to S_2<:T_1\to T_2}\;\textsf{SA-Arrow}`

$$`\frac{\{\ell_i\}^{i\in1..n}\subseteq\{k_j\}^{j\in1..m}\qquad k_j=\ell_i\ \Rightarrow\ \vdash_{\mathrm a}S_j<:T_i}{\vdash_{\mathrm a}\{k_j{:}S_j\}^{j\in1..m}<:\{\ell_i{:}T_i\}^{i\in1..n}}\;\textsf{SA-Rcd}`

# C.6 참조 · 25장
%%%
tag := "lambda-c6"
number := false
%%%

$$`T ::= \cdots\mid\mathsf{Ref}\ T`

$$`t ::= \cdots\mid\mathsf{ref}\ t\mid{!}t\mid t\mathrel{:=}t\mid l\qquad\qquad v ::= \cdots\mid l`

항 $`\mathsf{ref}\ t`는 새 셀을 할당하고, $`{!}t`는 셀을 읽으며, $`t_1\mathrel{:=}t_2`는 셀에 값을 쓴다. *위치* $`l`은 무한 집합에서 뽑는다. *프로그램*은 위치가 나타나지 않는 항이며, 위치는 평가 도중에만 생긴다.

*저장소.* *저장소*는 실행 중인 항의 메모리다. 이 저장소는 1부의 상태와 다르다. IMP 상태는 전체 함수 $`\mathrm{Name}\to\mathbb Z`로서 모든 변수 이름이 처음부터 정수를 갖는다. 반면 저장소 $`\mu`는 정의역이 유한한 부분 사상 $`\mathrm{Location}\rightharpoonup\mathrm{Value}`다. 빈 저장소는 $`\varnothing`, 그 정의역은 $`\mathrm{dom}(\mu)`, $`l\in\mathrm{dom}(\mu)`에서의 값은 $`\mu(l)`로 쓴다. $`l\notin\mathrm{dom}(\mu)`에 대해 확장 $`(\mu,l\mapsto v)`는 $`l`도 $`v`로 보낸다. $`l\in\mathrm{dom}(\mu)`에 대해 갱신 $`[l\mapsto v]\mu`는 $`l`을 $`v`로 보내고 나머지 위치에서는 $`\mu`와 같다.

*평가.* 이제 한 걸음은 $`t\mid\mu\to t'\mid\mu'`다. 앞 절들의 각 계산 규칙은 저장소를 그대로 보존한다. 곧 $`t\to t'`이 $`t\mid\mu\to t'\mid\mu`가 된다. 각 합동 규칙은 전제의 저장소 변화를 결론으로 옮긴다. 예를 들어 E-App1은 다음과 같다.

$$`\frac{t_1\mid\mu\to t_1'\mid\mu'}{t_1\,t_2\mid\mu\to t_1'\,t_2\mid\mu'}\;\textsf{E-App1}`

새 규칙들은 다음과 같다.

$$`\frac{l\notin\mathrm{dom}(\mu)}{\mathsf{ref}\ v_1\mid\mu\to l\mid(\mu,l\mapsto v_1)}\;\textsf{E-RefV}\qquad\frac{t_1\mid\mu\to t_1'\mid\mu'}{\mathsf{ref}\ t_1\mid\mu\to\mathsf{ref}\ t_1'\mid\mu'}\;\textsf{E-Ref}`

$$`\frac{\mu(l)=v}{{!}l\mid\mu\to v\mid\mu}\;\textsf{E-DerefLoc}\qquad\frac{t_1\mid\mu\to t_1'\mid\mu'}{{!}t_1\mid\mu\to{!}t_1'\mid\mu'}\;\textsf{E-Deref}\qquad\frac{}{l\mathrel{:=}v_2\mid\mu\to\mathsf{unit}\mid[l\mapsto v_2]\mu}\;\textsf{E-Assign}`

$$`\frac{t_1\mid\mu\to t_1'\mid\mu'}{t_1\mathrel{:=}t_2\mid\mu\to t_1'\mathrel{:=}t_2\mid\mu'}\;\textsf{E-Assign1}\qquad\frac{t_2\mid\mu\to t_2'\mid\mu'}{v_1\mathrel{:=}t_2\mid\mu\to v_1\mathrel{:=}t_2'\mid\mu'}\;\textsf{E-Assign2}`

갱신은 $`l\in\mathrm{dom}(\mu)`일 때에만 정의되므로 E-Assign도 그때에만 적용한다. 프로그램 $`t`는 빈 저장소에서 $`t\mid\varnothing`으로 시작한다. 폐포 $`t\mid\mu\to^*t'\mid\mu'`은 0번 이상의 걸음이다.

*저장소 타입.* *저장소 타입* $`\Sigma`는 위치에서 타입으로 가는 유한 사상이다. $`\Sigma(l)`은 $`l`에 저장된 값의 타입이며, 위치 자체의 타입은 $`\mathsf{Ref}\ \Sigma(l)`이다. 여기서 $`\Sigma`는 [A.2](imp-card/index.html#imp-a2)의 IMP 상태 집합이 아니다. $`\varnothing`은 빈 저장소 타입이고, $`(\Sigma,l{:}T)`는 $`l\notin\mathrm{dom}(\Sigma)`에서 $`\Sigma`를 확장한다. $`\mathrm{dom}(\Sigma)\subseteq\mathrm{dom}(\Sigma')`이고 모든 $`l\in\mathrm{dom}(\Sigma)`에 대해 $`\Sigma'(l)=\Sigma(l)`이면 $`\Sigma\subseteq\Sigma'`으로 쓰고 $`\Sigma'`이 $`\Sigma`를 *확장한다*고 말한다.

*타입 부여.* 이제 판단을 생략 없이 $`\Gamma\mid\Sigma\vdash t:T`로 쓴다. 앞의 모든 타입 규칙은 모든 전제와 결론에 같은 $`\Sigma`를 두고 읽는다. 새 규칙들은 다음과 같다.

$$`\frac{\Sigma(l)=T_1}{\Gamma\mid\Sigma\vdash l:\mathsf{Ref}\ T_1}\;\textsf{T-Loc}\qquad\frac{\Gamma\mid\Sigma\vdash t_1:T_1}{\Gamma\mid\Sigma\vdash\mathsf{ref}\ t_1:\mathsf{Ref}\ T_1}\;\textsf{T-Ref}\qquad\frac{\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_{11}}{\Gamma\mid\Sigma\vdash{!}t_1:T_{11}}\;\textsf{T-Deref}`

$$`\frac{\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_{11}\quad\Gamma\mid\Sigma\vdash t_2:T_{11}}{\Gamma\mid\Sigma\vdash t_1\mathrel{:=}t_2:\mathsf{Unit}}\;\textsf{T-Assign}`

*타입이 맞는 저장소.* $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`이고 모든 $`l\in\mathrm{dom}(\mu)`에 대해 $`\Gamma\mid\Sigma\vdash\mu(l):\Sigma(l)`이면 저장소 $`\mu`가 $`\Gamma`와 $`\Sigma` 아래에서 *타입이 맞는다*고 하고 $`\Gamma\mid\Sigma\vdash\mu`로 쓴다. 저장된 값은 $`\Sigma` 전체 아래에서 타입을 부여받으므로 자기 자신의 위치를 언급할 수 있다.

$`t_1;t_2`에서 세미콜론은 $`\mathrel{:=}`보다 약하게 결합한다. 예를 들어 C.3의 순차 합성을 쓰면 다음과 같다.

$$`\mathsf{let}\ r=\mathsf{ref}\ 0\ \mathsf{in}\ (r\mathrel{:=}\mathsf{succ}\ ({!}r);\ {!}r)\mid\varnothing\ \to^*\ \mathsf{succ}\ 0\mid(\varnothing,l\mapsto\mathsf{succ}\ 0).`

이 프로그램은 빈 저장소 타입 아래에서 타입 Nat을 갖는다. $`l`을 할당하는 첫 걸음 뒤에는 항이 $`(\varnothing,l{:}\mathsf{Nat})` 아래에서 타입을 갖는다.

*추론 형식의 참조.* T-Ref, T-Deref, T-Assign은 주석 없는 항에도 그대로 적용한다. 프로그램에는 위치가 없으므로 추론에서는 빈 저장소 타입을 사용한다.

*참조의 제약 규칙.* TAPL에는 참조의 제약 규칙이 없다. 이 책에서는 다음 규칙을 사용하며, $`\mathrm{unify}`에 Ref 경우를 덧붙인다.

$$`\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X}C}{\Gamma\vdash\mathsf{ref}\ t_1:\mathsf{Ref}\ T_1\mid_{\mathcal X}C}\;\textsf{CT-Ref}\qquad\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X}C\quad X\ \text{fresh}}{\Gamma\vdash{!}t_1:X\mid_{\mathcal X\cup\{X\}}C\cup\{T_1=\mathsf{Ref}\ X\}}\;\textsf{CT-Deref}`

$$`\frac{\Gamma\vdash t_1:T_1\mid_{\mathcal X_1}C_1\quad\Gamma\vdash t_2:T_2\mid_{\mathcal X_2}C_2}{\Gamma\vdash t_1\mathrel{:=}t_2:\mathsf{Unit}\mid_{\mathcal X_1\cup\mathcal X_2}C_1\cup C_2\cup\{T_1=\mathsf{Ref}\ T_2\}}\;\textsf{CT-Assign}`

$$`\mathrm{unify}(\{\mathsf{Ref}\ S_1=\mathsf{Ref}\ T_1\}\cup C')=\mathrm{unify}(C'\cup\{S_1=T_1\}).`

*값 제한.* 참조가 있을 때 T-LetGen과 CT-LetGen은 $`t_1`이 값일 때에만 타입 변수를 양화할 수 있다($`n>0`). 그렇지 않으면 $`x`는 $`n=0`인 스킴을 받는다. 이 제한이 없으면 프로그램

$$`\mathsf{let}\ r=\mathsf{ref}\ (\lambda x.x)\ \mathsf{in}\ (r\mathrel{:=}(\lambda x.\mathsf{succ}\ x);\ ({!}r)\ \mathsf{true})`

이 $`r{:}\forall X.\mathsf{Ref}\ (X\to X)`로 타입이 부여되어 쓰기에서는 Nat으로, 읽기에서는 Bool로 인스턴스화된다. 이 프로그램은 막힌 항 $`\mathsf{succ}\ \mathsf{true}`로 평가된다.

# C.7 타입 추상화 · 26장
%%%
tag := "lambda-c7"
number := false
%%%

$$`T ::= \cdots\mid X\mid\forall X.T\mid\{\exists X,T\}`

$$`t ::= \cdots\mid\lambda X.t\mid t\ [T]\mid\{{*}T,t\}\ \mathsf{as}\ T\mid\mathsf{let}\ \{X,x\}=t\ \mathsf{in}\ t\qquad\qquad v ::= \cdots\mid\lambda X.t\mid\{{*}T,v\}\ \mathsf{as}\ T`

$`\forall X.T`는 *전칭 타입*이고 $`\{\exists X,T\}`는 *존재 타입*이다. 둘 다 $`X`를 $`T` 안에 묶는다. *타입 추상화* $`\lambda X.t`는 $`X`를 $`t` 안에 묶고, *타입 적용* $`t\ [T]`는 타입 인자를 공급한다. *패키지* $`\{{*}T_1,t_2\}\ \mathsf{as}\ T`는 *표현 타입* $`T_1`을 감춘다. *패키지 열기* $`\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2`는 $`X`와 $`x`를 $`t_2` 안에 묶는다. 타입 적용은 적용과 함께 왼쪽으로 결합하므로 $`t\ [T]\ s`는 $`(t\ [T])\ s`다.

*타입 변수와 치환.* 여기서 타입 변수는 $`\forall`, $`\exists`, 타입 추상화, 패키지 열기에 의해 묶인다. C.5의 미지수가 아니다. $`\mathrm{FV}(T)`는 $`T`의 자유 타입 변수 집합이다. $`\mathrm{FV}(X)=\{X\}`, $`\mathrm{FV}(\forall X.T)=\mathrm{FV}(\{\exists X,T\})=\mathrm{FV}(T)\setminus\{X\}`이며, 다른 타입 생성자들은 합집합을 취한다. 묶인 타입 변수의 이름만 다른 타입들은 같은 것으로 본다. $`[X\mapsto S]T`는 $`S`에 자유롭게 나타나는 $`T`의 묶인 타입 변수들의 이름을 먼저 바꾼 뒤 $`T` 안의 $`X`의 자유 출현을 $`S`로 바꾼다. 예를 들어 $`[X\mapsto Y](\forall Y.X\to Y)=\forall Z.Y\to Z`다. 항에 대해 $`[X\mapsto S]t`는 매개변수 타입, 타입 인자, 패키지 타입, 주입 주석 등 $`t`에 적힌 모든 타입에 이 치환을 적용한다. 항 치환 $`[x\mapsto s]t`는 $`t`의 묶인 타입 변수가 $`s`에 적힌 타입 안에 자유롭게 나타나면 그 이름을 바꾼다.

*문맥.*

$$`\Gamma ::= \cdots\mid\Gamma,X`

이제 $`\mathrm{dom}(\Gamma)`에는 $`\Gamma`에 묶인 타입 변수도 포함된다. 확장 $`\Gamma,X`는 $`X\notin\mathrm{dom}(\Gamma)`일 때에만 형성하며, 필요하면 묶인 타입 변수의 이름을 바꾼다.

*정형 타입과 정형 문맥.* 타입의 모든 자유 타입 변수가 $`\Gamma`에 묶여 있으면 그 타입은 $`\Gamma`에서 *정형*이다. 각 바인딩 $`x{:}T`에서 타입 $`T`가 그 왼쪽의 문맥 부분에서 정형이면 그 문맥은 정형이다. 타입 규칙은 정형 문맥에서만 사용한다. 항에 적힌 모든 타입은 이를 검사하는 규칙의 문맥에서 정형이어야 하며, 저장소 타입 안의 타입들은 닫혀 있어야 한다. TAPL은 이 조건들을 암묵적으로 둔다. 이 조건이 없으면 T-TAbs가 이미 $`\Gamma`에서 자유로운 타입 변수를 묶을 수 있다.

*평가.*

$$`\frac{t_1\to t_1'}{t_1\ [T_2]\to t_1'\ [T_2]}\;\textsf{E-TApp}\qquad\frac{}{(\lambda X.t_{12})\ [T_2]\to[X\mapsto T_2]t_{12}}\;\textsf{E-TappTabs}`

$$`\frac{t_{12}\to t_{12}'}{\{{*}T_{11},t_{12}\}\ \mathsf{as}\ T_1\to\{{*}T_{11},t_{12}'\}\ \mathsf{as}\ T_1}\;\textsf{E-Pack}\qquad\frac{t_1\to t_1'}{\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2\to\mathsf{let}\ \{X,x\}=t_1'\ \mathsf{in}\ t_2}\;\textsf{E-Unpack}`

$$`\frac{}{\mathsf{let}\ \{X,x\}=(\{{*}T_{11},v_{12}\}\ \mathsf{as}\ T_1)\ \mathsf{in}\ t_2\to[X\mapsto T_{11}][x\mapsto v_{12}]t_2}\;\textsf{E-UnpackPack}`

*타입 부여.*

$$`\frac{\Gamma,X\vdash t_2:T_2}{\Gamma\vdash\lambda X.t_2:\forall X.T_2}\;\textsf{T-TAbs}\qquad\frac{\Gamma\vdash t_1:\forall X.T_{12}\quad\Gamma\vdash T_2\ \mathsf{wf}}{\Gamma\vdash t_1\ [T_2]:[X\mapsto T_2]T_{12}}\;\textsf{T-TApp}`

$$`\frac{\Gamma\vdash U\ \mathsf{wf}\quad\Gamma,X\vdash T_2\ \mathsf{wf}\quad\Gamma\vdash t_2:[X\mapsto U]T_2}{\Gamma\vdash\{{*}U,t_2\}\ \mathsf{as}\ \{\exists X,T_2\}:\{\exists X,T_2\}}\;\textsf{T-Pack}`

$$`\frac{\Gamma\vdash t_1:\{\exists X,T_{12}\}\quad X\notin\mathrm{dom}(\Gamma)\quad\Gamma,X,x{:}T_{12}\vdash t_2:T_2\quad X\notin\mathrm{FV}(T_2)}{\Gamma\vdash\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-Unpack}`

T-Unpack의 측면 조건 $`X\notin\mathrm{FV}(T_2)`는 추상 타입 $`X`가 자기 범위 안에 머물도록 지킨다. 곧 본체의 타입이 이를 언급할 수 없다. TAPL은 문맥 안 $`X`의 유효 범위로부터 이 제약을 얻으며, 이 카드는 이를 전제로 적는다. 예를 들어 다음과 같이 두자.

$$`\mathit{counter}=\{{*}\mathsf{Nat},\{0,\{\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x,\ \lambda x{:}\mathsf{Nat}.x\}\}\}\ \mathsf{as}\ \{\exists X,X\times((X\to X)\times(X\to\mathsf{Nat}))\}.`

둘째 성분이 타입 $`[X\mapsto\mathsf{Nat}](X\times((X\to X)\times(X\to\mathsf{Nat})))`을 가지므로 T-Pack이 여기에 타입을 부여한다. 클라이언트 $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.2.2\ (c.2.1\ c.1)`은 타입 Nat을 가지며 $`\mathsf{succ}\ 0`으로 평가된다. C.5′의 `Top` 타입과 포섭 규칙 T-Sub가 없으면 클라이언트 $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.1`은 본체가 오직 타입 $`X`만 가지므로 타입이 없다.

# C.7′ 예외와 CPS · 27장
%%%
tag := "lambda-c7p"
number := false
%%%

닫힌 예외 탑재 타입 $`T_{\mathrm{exn}}`을 고정한다(27장의 구체적 예에서는 $`\mathsf{Nat}`을 쓴다).

$$`t ::= \cdots\mid\mathsf{raise}\ t\mid\mathsf{try}\ t\ \mathsf{with}\ t`

값 $`v`는 변하지 않는다. $`\mathsf{raise}\ v`는 값이 아니라 *잡히지 않은 예외*(값과 나란한 세 번째 종결 결과)다. *처리기 없는 평가 프레임* $`E_{\mathrm{nf}}`는 $`\mathsf{try}\ \square\ \mathsf{with}\ t_2`를 제외한 모든 한 층짜리 값 호출 평가 프레임이다(예: $`\square\,t_2`, $`v_1\,\square`, $`\mathsf{if}\ \square\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, $`\mathsf{succ}\ \square`, $`\mathsf{pred}\ \square`, $`\mathsf{iszero}\ \square`, $`\{\square,t_2\}`, $`\{v_1,\square\}`, $`\square.1`, $`\square.2`, $`\mathsf{raise}\ \square`).

*평가.*

$$`\frac{t_1\to t_1'}{\mathsf{raise}\ t_1\to\mathsf{raise}\ t_1'}\;\textsf{E-Raise}\qquad\frac{}{\mathsf{raise}\ (\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-RaiseRaise}`

$$`\frac{}{(\mathsf{raise}\ v)\,t_2\to\mathsf{raise}\ v}\;\textsf{E-AppRaise1}\qquad\frac{}{v_1\,(\mathsf{raise}\ v)\to\mathsf{raise}\ v}\;\textsf{E-AppRaise2}\qquad\frac{}{E_{\mathrm{nf}}[\mathsf{raise}\ v]\to\mathsf{raise}\ v}\;\textsf{E-FrameRaise}`

$$`\frac{t_1\to t_1'}{\mathsf{try}\ t_1\ \mathsf{with}\ t_2\to\mathsf{try}\ t_1'\ \mathsf{with}\ t_2}\;\textsf{E-Try}\qquad\frac{}{\mathsf{try}\ v_1\ \mathsf{with}\ t_2\to v_1}\;\textsf{E-TryV}\qquad\frac{}{\mathsf{try}\ (\mathsf{raise}\ v)\ \mathsf{with}\ t_2\to t_2\,v}\;\textsf{E-TryRaise}`

*타입 부여.*

$$`\frac{\Gamma\vdash t_1:T_{\mathrm{exn}}}{\Gamma\vdash\mathsf{raise}\ t_1:T}\;\textsf{T-Raise}\qquad\frac{\Gamma\vdash t_1:T\quad\Gamma\vdash t_2:T_{\mathrm{exn}}\to T}{\Gamma\vdash\mathsf{try}\ t_1\ \mathsf{with}\ t_2:T}\;\textsf{T-Try}`

T-Raise는 예외가 임의의 결과 타입 $`T`를 갖도록 허용한다(C.4의 T-Abort와 유사하다). 이 확장에서 진행은 타입이 있는 닫힌 항 $`t`가 값이거나, 잡히지 않은 예외 $`\mathsf{raise}\ v`이거나, 한 걸음 $`t\to t'`을 진행함을 말한다.

*CPS 변환과 `callcc`.* 답 타입 $`R`을 고정하고, 타입 $`T`의 값을 기다리는 연속의 타입을 $`\neg T := T\to R`로 쓰자. 값 호출 CPS 변환은 각 타입 $`T`를 값 타입 $`T^{\circ}`로, 각 항 $`\Gamma\vdash t:T`를 계산 $`\Gamma^{\circ}\vdash \llbracket t\rrbracket_{\mathrm{cps}}:\neg\neg T^{\circ}`로 보낸다.

$$`B^{\circ}=B\qquad (T_1\to T_2)^{\circ}=T_1^{\circ}\to\neg\neg T_2^{\circ}`

$$`\llbracket v\rrbracket_{\mathrm{cps}}=\lambda k{:}\neg T^{\circ}.\,k\,v^{\circ}\qquad\llbracket t_1\,t_2\rrbracket_{\mathrm{cps}}=\lambda k.\,\llbracket t_1\rrbracket_{\mathrm{cps}}\,(\lambda f.\,\llbracket t_2\rrbracket_{\mathrm{cps}}\,(\lambda a.\,f\,a\,k))`

일급 연속은 계산에 $`\mathsf{Cont}\ T`($`\neg T`를 나타냄), $`\mathsf{callcc}\,(\lambda k{:}\mathsf{Cont}\ T.\,t):T`, 그리고 $`\mathsf{throw}\ t_1\ t_2:S`($`t_1:\mathsf{Cont}\ T`이고 $`t_2:T`)를 덧붙이며, 커리–하워드 대응을 통해 Peirce 법칙 $`((T\to R)\to T)\to T`에 대응한다.

# C.8 안전성 표 · 17–29장
%%%
tag := "lambda-c8"
number := false
%%%

*값은 정규형이다.* C.2–C.7′과 C.9에서 값은 어떤 걸음도 진행할 수 없으며, 저장소를 쓰는 의미론에서는 어떤 저장소에서도 진행할 수 없다. 이를 증명하려면 값의 구조에 대한 귀납법을 쓴다. 어떤 계산 규칙도 결론의 왼쪽에 값을 두지 않는다. 값에서 출발할 수 있는 유일한 합동 규칙은 E-Succ, E-Pair1, E-Pair2, E-Inl, E-Inr, E-Fld, E-Rcd, E-Pack(그리고 C.9의 E-Tens1, E-Tens2)뿐이며, 각 규칙은 그 자체가 값인 직속 성분의 한 걸음을 요구하므로 귀납가정이 이를 배제한다.

*일반 진술.* 다음 진술들은 해당 장의 타입 있는 언어 전체에 대해 양화한다. 25장 이전에는 다음과 같다.

* *진행.* 모든 항 $`t`와 타입 $`T`에 대해, $`\vdash t:T`이면 $`t`는 값이거나 $`t\to t'`인 항 $`t'`이 존재한다. (예외가 있는 27장에서는 $`t`가 값이거나, 잡히지 않은 예외 $`\mathsf{raise}\ v`이거나, 한 걸음 진행한다.)
* *보존.* 모든 문맥 $`\Gamma`, 항 $`t,t'`, 타입 $`T`에 대해, $`\Gamma\vdash t:T`이고 $`t\to t'`이면 $`\Gamma\vdash t':T`이다.

진행의 전제 $`\vdash t:T`는 빈 문맥에서 $`t`에 타입을 부여한다. 타입이 있는 항의 모든 자유 변수는 $`\mathrm{dom}(\Gamma)`에 속하므로 $`t`는 닫혀 있다. 이 전제는 뺄 수 없다. $`x{:}\mathsf{Nat}\to\mathsf{Nat}\vdash x\ 0:\mathsf{Nat}`이지만 $`x\ 0`은 값도 아니고 한 걸음 진행할 수도 없다. 25장부터는 진술이 다음과 같다.

* *진행.* 모든 항 $`t`, 타입 $`T`, 저장소 타입 $`\Sigma`에 대해, $`\varnothing\mid\Sigma\vdash t:T`이면 $`t`는 값이거나, $`\varnothing\mid\Sigma\vdash\mu`인 모든 저장소 $`\mu`에 대해 $`t\mid\mu\to t'\mid\mu'`인 $`t'`과 $`\mu'`이 존재한다.
* *보존.* 25장의 타입 있는 언어에서는 $`\Gamma`를 임의의 문맥으로 둔다. 타입 추상화를 덧붙인 언어(26장)에서는 표의 모든 행에서 $`\Gamma=\varnothing`으로 둔다. 모든 $`\Sigma,\mu,t,t',\mu',T`에 대해, $`\Gamma\mid\Sigma\vdash t:T`, $`\Gamma\mid\Sigma\vdash\mu`, $`t\mid\mu\to t'\mid\mu'`이면 $`\Sigma\subseteq\Sigma'`, $`\Gamma\mid\Sigma'\vdash t':T`, $`\Gamma\mid\Sigma'\vdash\mu'`인 저장소 타입 $`\Sigma'`이 존재한다. [§26.3의 할당 예](chapter-26/index.html#ch26-s3)가 이 제한의 이유를 설명한다.

할당이 위치를 새로 덧붙이므로 저장소 타입은 커질 수 있다. 17–24장의 타입 있는 언어에서는 25장 진술에서 $`\Sigma=\varnothing`으로 두고 저장소를 생략하면 된다.

*안전성.* $`\varnothing\mid\Sigma\vdash t:T`, $`\varnothing\mid\Sigma\vdash\mu`, $`t\mid\mu\to^*t'\mid\mu'`이면 $`t'`은 값이거나 $`t'\mid\mu'`이 한 걸음 진행한다. 25장 이전에는 $`\vdash t:T`이고 $`t\to^*t'`이면 $`t'`은 값이거나 $`t'`이 한 걸음 진행한다. 안전성은 진행과 $`\Gamma=\varnothing`일 때의 보존으로부터 걸음 수에 대한 귀납법으로 따라 나온다. 29장은 이 추상 여러 걸음 정리를 [`Safety.lean`](lean/Safety.html#safety)에서 모든 행에 대해 한 번에 증명하고 1행과 2–3행에 인스턴스화한다. 따라서 타입이 있는 프로그램의 평가는 결코 막히지 않는다.

*표의 형식.* 표는 구문 묶음마다 하나씩 열 개의 행(1–10행)으로 이루어진다. 각 행은 이를 덧붙이는 장을 밝히고 세 항목을 적는다.

* *정준형.* 그 행의 각 타입 생성자에 대해, $`v`가 값이고 그 생성자를 갖는 타입 $`T`에 대해 $`\varnothing\mid\Sigma\vdash v:T`이면 $`v`는 명시된 모양을 갖는다.
* *진행.* 그 행의 각 타입 규칙에 대해, 문맥이 빈 직속 부분유도들에서 진행이 성립한다고 가정할 때 그 규칙으로 끝나는 $`\varnothing\mid\Sigma\vdash t:T` 유도에 대한 진행 진술이다. 이 항목은 걸음을 제공하는 평가 규칙을 밝힌다.
* *보존.* 그 행의 각 평가 규칙에 대해, 평가 전제에서 보존이 성립한다고 가정할 때 그 규칙에 의한 걸음에 대한 보존 진술이다. 이 항목은 $`\Sigma'`을 밝히고 역전과 귀납가정 외에 사용하는 각 보조정리를 적는다.

25장 이전에는 $`\Sigma`와 $`\Sigma'`을 $`\varnothing`으로 읽고 저장소를 생략한다. 이때 17–24장은 보조정리를 적지 않은 $`\Sigma'=\Sigma` 항목을 “보조정리 없음”으로, 그렇지 않은 항목은 해당 보조정리를 “사용함”으로 적는다. 그 경우는 역전, 타입 규칙 하나, 그리고 그 보조정리만으로 충분하다. 보존 항목에서 “전제”는 귀납가정이 평가 전제에 대해 주는 저장소 타입을 $`\Sigma'`으로 택함을 뜻한다. 25장부터는 다른 직속 부분항들도 저장소 약화(7행)로 $`\Sigma'` 아래에서 다시 타입을 부여받는다. 새 행이 더해질 때마다 앞선 각 정준형 진술에는 경우가 추가된다. 증명이 새 값 형태들을 배제해야 하기 때문이다. 마찬가지로 치환 보조정리와 그것이 쓰는 보조정리들(18장 보조정리 18.4, 18.7–18.9, 정리 18.11)에도 새 타입 규칙마다 경우가 하나씩 추가된다. 20장 보조정리 20.9가 C.4의 경우들을 덧붙인다.

*1행 · 불과 자연수 · 17장.*

* *정준형.* $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\mathsf{Bool}`이면 $`v=\mathsf{true}` 또는 $`v=\mathsf{false}`다. $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\mathsf{Nat}`이면 $`v`는 수 값 $`nv`다.
* *진행.* T-True, T-False, T-Zero: 항이 값이다. T-Succ: $`\mathsf{succ}\ t_1`은 값이거나 E-Succ로 진행한다. T-If: E-If, E-IfTrue, 또는 E-IfFalse로 진행한다. T-Pred: E-Pred, E-PredZero, 또는 E-PredSucc로 진행한다. T-IsZero: E-IsZero, E-IszeroZero, 또는 E-IszeroSucc로 진행한다.
* *보존.* E-IfTrue, E-IfFalse, E-PredZero, E-PredSucc, E-IszeroZero, E-IszeroSucc: $`\Sigma'=\Sigma`. E-If, E-Succ, E-Pred, E-IsZero: 전제.

*2행 · 함수와 Unit · 19장.*

* *정준형.* $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:T_1\to T_2`이면 어떤 $`x`와 $`t_2`에 대해 $`v=\lambda x{:}T_1.t_2`다. $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\mathsf{Unit}`이면 $`v=\mathsf{unit}`이다.
* *진행.* T-Var: $`\varnothing\mid\Sigma\vdash x:T`의 유도는 존재하지 않는다. T-Abs, T-Unit: 항이 값이다. T-App: E-App1, E-App2, 또는 E-AppAbs로 진행한다.
* *보존.* E-AppAbs: $`\Sigma'=\Sigma`. 18장의 *치환 보조정리*(정리 18.11)를 사용한다. 곧 $`\Gamma,x{:}S\mid\Sigma\vdash t:T`이고 $`\Gamma\mid\Sigma\vdash s:S`이면 $`\Gamma\mid\Sigma\vdash[x\mapsto s]t:T`이다. E-App1, E-App2: 전제.

*3행 · 곱, 합, Empty · 20장.*

* *정준형.* $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:T_1\times T_2`이면 어떤 값 $`v_1,v_2`에 대해 $`v=\{v_1,v_2\}`다. $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:T_1+T_2`이면 어떤 값 $`v_1`에 대해 $`v=\mathsf{inl}\ v_1\ \mathsf{as}\ T_1+T_2`이거나 어떤 값 $`v_2`에 대해 $`v=\mathsf{inr}\ v_2\ \mathsf{as}\ T_1+T_2`다. 타입 $`\mathsf{Empty}`를 갖는 닫힌 값은 없다.
* *진행.* T-Pair: $`\{t_1,t_2\}`는 값이거나 E-Pair1 또는 E-Pair2로 진행한다. T-Proj1: E-Proj1 또는 E-PairBeta1로 진행한다. T-Proj2: E-Proj2 또는 E-PairBeta2로 진행한다. T-Inl, T-Inr: 항이 값이거나 각각 E-Inl, E-Inr로 진행한다. T-Case: E-Case, E-CaseInl, 또는 E-CaseInr로 진행한다. T-Abort: E-Abort로 진행한다(타입 $`\mathsf{Empty}`를 갖는 값이 없다).
* *보존.* E-PairBeta1, E-PairBeta2: $`\Sigma'=\Sigma`. E-CaseInl, E-CaseInr: $`\Sigma'=\Sigma`, 치환 보조정리 사용. E-Pair1, E-Pair2, E-Proj1, E-Proj2, E-Inl, E-Inr, E-Case, E-Abort: 전제.

*4행 · 일반 재귀와 동형 재귀 타입 · 21장.*

* *정준형.* $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\mu X.T_1`이면 어떤 값 $`v_1`에 대해 $`v=\mathsf{fold}\,[\mu X.T_1]\ v_1`이다.
* *진행.* T-Fix: E-Fix 또는 E-FixBeta로 진행한다. T-Fold: 항이 값이거나 E-Fld로 진행한다. T-Unfold: E-Unfld 또는 E-UnfldFld로 진행한다.
* *보존.* E-FixBeta: $`\Sigma'=\Sigma`, (값이 아닌 $`\mathsf{fix}\ t_1`에 대해) 치환 보조정리 사용. E-UnfldFld: $`\Sigma'=\Sigma`. E-Fix, E-Fld, E-Unfld: 전제.

*5행 · let · 23장.* 이 행은 타입 있는 언어에서 T-Let으로 타입을 부여하는 let을 다룬다.

* *정준형.* 없음. 어떤 값도 let 항이 아니다.
* *진행.* T-Let: E-Let 또는 E-LetV로 진행한다.
* *보존.* E-LetV: $`\Sigma'=\Sigma`, 치환 보조정리 사용. E-Let: 전제.

*6행 · 서브타이핑과 레코드 · 24장.* `Top`, 레코드, 포섭 T-Sub를 덧붙이는 독립 확장이다. 25–26장은 `Top`과 T-Sub가 없는 구문 주도 체계로 돌아간다.

* *정준형.* $`v`가 값이고 $`\vdash v:\{\ell_i{:}T_i\}^{i\in1..n}`이면 $`v=\{k_j{=}v_j\}^{j\in1..m}`이며 모든 $`\ell_i`가 $`k_j`들 가운데 나타난다. $`\mathsf{Top}`에는 정준형 조항이 적용되지 않는다.
* *진행.* T-Sub: 전제에 대한 귀납가정. T-Rcd: 값이거나 E-Rcd로 진행한다. T-Proj: E-Proj 또는 E-ProjRcd로 진행한다.
* *보존.* 타입 유도에 대한 귀납법(T-Sub를 직접 처리): E-AppAbs는 보조정리 24.11(a), 인자에 대한 T-Sub, 치환을 사용한다. E-ProjRcd는 보조정리 24.11(b)를 사용한다. E-Rcd와 E-Proj는 귀납가정을 사용한다.

*7행 · 참조 · 25장.*

* *정준형.* $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\mathsf{Ref}\ T_1`이면 $`v`는 $`\Sigma(l)=T_1`인 위치 $`l`이다.
* *진행.* T-Loc: 항이 값이다. T-Ref: E-Ref 또는 E-RefV로 진행한다. $`\mathrm{dom}(\mu)`가 유한하므로 $`l\notin\mathrm{dom}(\mu)`인 위치가 존재한다. T-Deref: E-Deref 또는 E-DerefLoc으로 진행한다. $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`이므로 $`\mu(l)`이 정의된다. T-Assign: E-Assign1, E-Assign2, 또는 E-Assign으로 진행한다. T-Deref와 마찬가지로 $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`이므로 E-Assign이 적용된다.
* *보존.* E-RefV: $`\Sigma'=(\Sigma,l{:}T_1)`, 여기서 $`T_1`은 저장된 값의 타입이다. *저장소 약화*를 사용한다. 곧 $`\Gamma\mid\Sigma\vdash t:T`이고 $`\Sigma\subseteq\Sigma'`이면 $`\Gamma\mid\Sigma'\vdash t:T`이다. E-DerefLoc: $`\Sigma'=\Sigma`, $`\Gamma\mid\Sigma\vdash\mu`를 사용한다. E-Assign: $`\Sigma'=\Sigma`. *저장소 갱신*을 사용한다. 곧 $`\Gamma\mid\Sigma\vdash\mu`, $`\Sigma(l)=T`, $`\Gamma\mid\Sigma\vdash v:T`이면 $`\Gamma\mid\Sigma\vdash[l\mapsto v]\mu`이다. E-Ref, E-Deref, E-Assign1, E-Assign2: 전제.

25장은 1–5행도 저장소 형식으로 다시 진술한다. 그 계산 규칙들은 $`\Sigma'=\Sigma`로 두고 저장소를 유지하며, 합동 규칙들은 다른 직속 부분항들에 대해 저장소 약화를 사용한다.

*8행 · 전칭 타입과 존재 타입 · 26장.* 26장은 `Top`과 T-Sub가 없는 구문 주도 체계에서 이 행을 증명 없이 진술한다.

* *정준형.* $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\forall X.T_{12}`이면 어떤 $`t_{12}`에 대해 $`v=\lambda X.t_{12}`다. $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\{\exists X,T_{12}\}`이면 어떤 타입 $`T_{11}`과 값 $`v_{12}`에 대해 $`v=\{{*}T_{11},v_{12}\}\ \mathsf{as}\ \{\exists X,T_{12}\}`다.
* *진행.* T-TAbs: 항이 값이다. T-TApp: E-TApp 또는 E-TappTabs로 진행한다. T-Pack: 항이 값이거나 E-Pack으로 진행한다. T-Unpack: E-Unpack 또는 E-UnpackPack으로 진행한다.
* *보존.* E-TappTabs: $`\Sigma'=\Sigma`. *타입 치환 보조정리*를 사용한다. 곧 $`\Gamma,X,\Delta\mid\Sigma\vdash t:T`이고 $`S`가 $`\Gamma`에서 정형이면 $`\Gamma,[X\mapsto S]\Delta\mid\Sigma\vdash[X\mapsto S]t:[X\mapsto S]T`이다. 여기서 $`\Delta`는 바인딩의 열이고 $`[X\mapsto S]\Delta`는 그 타입들에 치환을 적용한다. E-UnpackPack: $`\Sigma'=\Sigma`, 치환 보조정리, 타입 치환 보조정리, 그리고 $`[X\mapsto T_{11}]T_2=T_2`를 주는 T-Unpack의 측면 조건 $`X\notin\mathrm{FV}(T_2)`를 사용한다. E-TApp, E-Pack, E-Unpack: 전제.

*9행 · 예외 · 27장.* 진행에 세 번째 결과인 잡히지 않은 예외 $`\mathsf{raise}\ v`가 더해진다.

* *정준형.* 없음. $`\mathsf{raise}\ v`는 값이 아니며 T-Raise는 새 값 형태를 덧붙이지 않는다.
* *진행.* T-Raise: $`\mathsf{raise}\ t_1`은 잡히지 않은 예외 $`\mathsf{raise}\ v`이거나, E-Raise로 진행하거나, E-RaiseRaise로 합쳐진다. T-Try: E-Try, E-TryV, 또는 E-TryRaise로 진행한다. 앞선 제거 규칙들은 E-FrameRaise(예: E-AppRaise1, E-AppRaise2)를 통한 전파 경우를 얻는다.
* *보존.* E-RaiseRaise, E-AppRaise1, E-AppRaise2, E-FrameRaise: 원하는 결과 타입 $`T`로 T-Raise를 다시 적용한다. E-TryV: T-Try의 역전으로 바로 얻는다. E-TryRaise: 처리기 타입 $`\Gamma\vdash t_2:T_{\mathrm{exn}}\to T`와 T-Raise의 역전에서 얻은 탑재 값 타입 $`\Gamma\vdash v:T_{\mathrm{exn}}`에 T-App을 적용한다. E-Raise, E-Try: 전제.

*10행 · 선형 타입과 아핀 타입 · 28장.* 비제한 약화와 축약 대신 문맥 분할 $`\Gamma_1\uplus\Gamma_2`를 쓰는 독립 부분구조 계산([C.9](lambda-card/index.html#lambda-c9))이다.

* *정준형.* $`v`가 닫힌 선형 값이고 $`\varnothing\vdash_{\mathrm L} v:T_1\multimap T_2`이면 $`v=\lambda x{:}T_1.t_2`다. $`\varnothing\vdash_{\mathrm L} v:T_1\otimes T_2`이면 $`v=\langle v_1,v_2\rangle`다. $`\varnothing\vdash_{\mathrm L} v:\mathsf{Unit}`이면 $`v=\mathsf{unit}`이다. $`\varnothing\vdash_{\mathrm L} v:\mathsf{Bool}`이면 $`v=\mathsf{true}` 또는 $`v=\mathsf{false}`다.
* *진행.* L-Var: $`\varnothing` 아래에서 불가능하다. L-Unit, L-True, L-False, L-Abs: 값이다. L-App: E-App1, E-App2, 또는 E-AppAbs로 진행한다. L-Tens: 값이거나 E-Tens1, E-Tens2로 진행한다. L-LetTens: E-LetTens 또는 E-LetTensV로 진행한다. L-If: E-If, E-IfTrue, 또는 E-IfFalse로 진행한다.
* *보존.* E-AppAbs와 E-LetTensV는 *선형 치환 보조정리*(28장 보조정리 28.11)를 사용한다. 곧 $`\Gamma_1,x{:}S\vdash_{\mathrm L} t:T`, $`\Gamma_2\vdash_{\mathrm L} v:S`, $`\mathrm{dom}(\Gamma_1)\cap\mathrm{dom}(\Gamma_2)=\varnothing`이면 $`\Gamma_1\uplus\Gamma_2\vdash_{\mathrm L}[x\mapsto v]t:T`이다. 합동 규칙들은 분할된 문맥을 그대로 보존한다.

# C.9 선형 타입과 아핀 타입 · 28장
%%%
tag := "lambda-c9"
number := false
%%%

28장은 비제한 약화와 축약이 없는 독립 부분구조 타입 있는 람다 계산을 다룬다. 문맥 분할 $`\Gamma=\Gamma_1\uplus\Gamma_2`는 $`\mathrm{dom}(\Gamma_1)\cap\mathrm{dom}(\Gamma_2)=\varnothing`이고 $`\Gamma_1\cup\Gamma_2=\Gamma`인 두 서로소 문맥으로 $`\Gamma`를 분할한다(순열을 법으로 결합법칙과 교환법칙이 성립한다).

$$`T ::= \mathsf{Unit}\mid\mathsf{Bool}\mid T\multimap T\mid T\otimes T\qquad(\text{optional exponential: }\mid{!}T)`

$$`t ::= x\mid\mathsf{unit}\mid\mathsf{true}\mid\mathsf{false}\mid\lambda x{:}T.t\mid t\ t\mid\langle t,t\rangle\mid\mathsf{let}\ \langle x,y\rangle=t\ \mathsf{in}\ t\mid\mathsf{if}\ t\ \mathsf{then}\ t\ \mathsf{else}\ t`

$$`v ::= \mathsf{unit}\mid\mathsf{true}\mid\mathsf{false}\mid\lambda x{:}T.t\mid\langle v,v\rangle`

*표기 주의.* 선택적 지수 양상 $`{!}T`(복사하고 버릴 수 있는 비제한 타입 $`T`의 값을 뜻하며 §28.7에서 도입함)는 *타입* 생성자다. [C.6](lambda-card/index.html#lambda-c6)의 *항* 수준 역참조 연산자 $`{!}t`와 혼동하지 말라.

*선형 타입 부여($`\Gamma\vdash_{\mathrm L} t:T`).*

$$`\frac{}{x{:}T\vdash_{\mathrm L} x:T}\;\textsf{L-Var}\qquad\frac{}{\varnothing\vdash_{\mathrm L}\mathsf{unit}:\mathsf{Unit}}\;\textsf{L-Unit}\qquad\frac{}{\varnothing\vdash_{\mathrm L}\mathsf{true}:\mathsf{Bool}}\;\textsf{L-True}\qquad\frac{}{\varnothing\vdash_{\mathrm L}\mathsf{false}:\mathsf{Bool}}\;\textsf{L-False}`

$$`\frac{\Gamma,x{:}T_1\vdash_{\mathrm L} t_2:T_2}{\Gamma\vdash_{\mathrm L}\lambda x{:}T_1.t_2:T_1\multimap T_2}\;\textsf{L-Abs}\qquad\frac{\Gamma_1\vdash_{\mathrm L} t_1:T_1\multimap T_2\quad\Gamma_2\vdash_{\mathrm L} t_2:T_1}{\Gamma_1\uplus\Gamma_2\vdash_{\mathrm L} t_1\,t_2:T_2}\;\textsf{L-App}`

$$`\frac{\Gamma_1\vdash_{\mathrm L} t_1:T_1\quad\Gamma_2\vdash_{\mathrm L} t_2:T_2}{\Gamma_1\uplus\Gamma_2\vdash_{\mathrm L}\langle t_1,t_2\rangle:T_1\otimes T_2}\;\textsf{L-Tens}\qquad\frac{\Gamma_1\vdash_{\mathrm L} t_1:T_1\otimes T_2\quad\Gamma_2,x{:}T_1,y{:}T_2\vdash_{\mathrm L} t_2:T}{\Gamma_1\uplus\Gamma_2\vdash_{\mathrm L}\mathsf{let}\ \langle x,y\rangle=t_1\ \mathsf{in}\ t_2:T}\;\textsf{L-LetTens}`

$$`\frac{\Gamma_1\vdash_{\mathrm L} t_1:\mathsf{Bool}\quad\Gamma_2\vdash_{\mathrm L} t_2:T\quad\Gamma_2\vdash_{\mathrm L} t_3:T}{\Gamma_1\uplus\Gamma_2\vdash_{\mathrm L}\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:T}\;\textsf{L-If}`

L-If에서 가드는 $`\Gamma_1`을 소비하는 반면 *두* 가지는 실행 시점에 정확히 한 가지만 실행되므로 같은 가법적 나머지 $`\Gamma_2`를 공유한다. 축약은 계속 금지한 채 쓰지 않은 가정을 버리는 것(약화)을 허용하면 *아핀* 타입 체계(Rust의 이동 전용 소유권의 모형)를 얻는다.

*평가.* 값과 E-App1, E-App2, E-AppAbs, E-If, E-IfTrue, E-IfFalse는 C.2–C.3과 같으며, 텐서 평가는 다음 규칙을 덧붙인다.

$$`\frac{t_1\to t_1'}{\langle t_1,t_2\rangle\to\langle t_1',t_2\rangle}\;\textsf{E-Tens1}\qquad\frac{t_2\to t_2'}{\langle v_1,t_2\rangle\to\langle v_1,t_2'\rangle}\;\textsf{E-Tens2}`

$$`\frac{t_1\to t_1'}{\mathsf{let}\ \langle x,y\rangle=t_1\ \mathsf{in}\ t_2\to\mathsf{let}\ \langle x,y\rangle=t_1'\ \mathsf{in}\ t_2}\;\textsf{E-LetTens}\qquad\frac{}{\mathsf{let}\ \langle x,y\rangle=\langle v_1,v_2\rangle\ \mathsf{in}\ t_2\to[x\mapsto v_1][y\mapsto v_2]t_2}\;\textsf{E-LetTensV}`

# 원전 절
%%%
tag := "lambda-sources"
number := false
%%%

절 번호는 Benjamin C. Pierce, _Types and Programming Languages_, MIT Press, 2002를 가리키며, 27–28장에 대해서는 Harper(_Practical Foundations for Programming Languages_, 2nd ed., 2016)와 Walker(_Substructural Type Systems_, ATTAPL 수록, 2005)로 보완했다. [C.5](lambda-card/index.html#lambda-c5)의 주석 없는 항 타입 부여, Unit과 쌍의 제약 규칙, 일반화 규칙과 [C.6](lambda-card/index.html#lambda-c6)의 참조 제약 규칙은 이 책에서 정식화했다. N-App1, N-AppAbs, T-VarInst, T-LetGen, CT-VarInst, CT-LetGen이라는 이름도 이 책 고유의 이름이다. 그 밖의 규칙 이름은 TAPL을 따른다. [목차.](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* C.1: §5.3(구문, 자유 변수, 치환, 값 호출 규칙); §5.1(이름 호출과 완전 베타 축약을 포함한 평가 전략); §5.2(항 $`\Omega`); §3.5(계산 규칙과 합동 규칙, 정규형, 여러 걸음 평가); §12.1과 Girard–Lafont–Taylor Ch. 6(30장의 `SN-Intro`와 강정규화).
* C.2: §§3.2, 3.5(항, 값과 평가, 막힌 항); §§8.1–8.2(타입과 타입 규칙).
* C.3: §§9.1–9.2(함수 타입, 타입 문맥, 타입 규칙); §11.2(Unit); §11.3(파생 형태로서의 순차 합성).
* C.4: §11.6(쌍); §11.9(타입 주석이 있는 합); §9.4(20장에서 읽는 커리–하워드 대응, `Empty` / `abort`로 확장).
* C.4′: §11.11(`fix`와 `letrec`); §20.2(동형 재귀 타입, `fold`와 `unfold`).
* C.5: §22.1(타입 변수와 타입 치환); §22.3(제약 타입 부여); §22.4(단일화); §22.5(주 타입); §22.6(주석 없는 람다 추상); §11.5(let); §22.7(let 다형성과 일반화).
* C.5′: Ch. 15(서브타이핑, 레코드, Top, 변성, 보존과 진행); Ch. 16(알고리즘적 서브타이핑).
* C.6: §§13.1–13.3(참조, 위치, 저장소와 평가); §13.4(저장소 타입과 타입이 맞는 저장소); §13.5(안전성); §15.5(Ref의 불변성); §22.7(값 제한).
* C.7: §23.3(System F); §23.5(그 기본 성질); §24.1(존재 타입); §24.2(존재 타입을 통한 데이터 추상화).
* C.7′: TAPL Ch. 14(예외, §14.1–14.3); Harper Ch. 29(예외)와 Ch. 30(연속); Plotkin(1975)과 Griffin(1990)(CPS와 `callcc`).
* C.8: §8.3(1행); §9.3(2행과 치환 보조정리); §§11.5–11.11, 20.2(3, 4, 5행); §15.3(6행); §13.5(7행); §§23.5, 24.1(8행); Ch. 14(9행); Walker(2005)(10행); [`Safety.lean`](lean/Safety.html#safety)의 통합 여러 걸음 정리.
* C.9: Girard(1987); Walker, _Substructural Type Systems_(ATTAPL 1장, 2005); Wadler(1990).
