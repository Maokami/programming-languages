-- English SHA-256: 5c3d5d9a980d98e21e890e9107196ff1321f0047444f2bc410d26f06dcbe0c65
-- Terminology SHA-256: 0901ea4a075799b1163cc0d03d320429c2cb7ffae48eb99c50e49a658e88897d
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "System F와 존재 타입" =>
%%%
tag := "ch26"
file := "chapter-26"
%%%

:::chapterGuide
*이 장에서.* 호출자가 타입을 고르는 명시적 타입 추상화($`\forall X.T`)와 구현자가 타입을 골라 숨기는 존재 타입 패키지($`\{\exists X,T\}`)를 더하고, 정형성 전제를 명시한 타입 유도를 만들며, 탈출 조건이 추상 타입을 유효 범위 안에 가두는 것임을 증명한다.

*23–25장의 한계.* `let` 다형성은 추론 도중 `let`으로 묶인 이름만 일반화할 수 있고, 일반 람다 추상은 여전히 매개변수 타입 하나만 고정하며 추상 인터페이스 뒤에 표현 타입을 숨길 수 없다.

*이어지는 내용.* [27장](chapter-27/index.html)이 비국소 제어(예외, CPS)를 더하고, [28장](chapter-28/index.html)이 선형·소유권 타입을 위해 구조 규칙을 제한하며, [29장](chapter-29/index.html)이 2부를 마무리한다. 이어서 [31장](chapter-31/index.html)이 논리 관계로 같은 존재 타입을 가진 두 패키지를 어떤 클라이언트도 구분할 수 없음을 증명한다.
:::

기반은 C.2–C.4, C.5의 let, C.6의 저장소 언어다. 명시적 타입 추상화와 적용, 존재 패키지를 더한다(C.7, 8행). Top, 레코드, 포섭은 이 확장에서 제외한다. 아래 네 결과는 종이로 다루며 Lean 4 검증 항목은 없다. 저장소 타입이 닫혀 있으므로 보존은 빈 문맥에서 다룬다. 확장 전체의 안전성은 진술과 핵심 경우를 제시한다.

*Lean 4* · 종이 증명만 (보조정리·정리 4개: 정리 26.9, 보조정리 26.10, 보조정리 26.11, 정리 26.12; 이 장 위에 세운 표현 독립성 결과는 [31장](chapter-31/index.html)에서 검사됨; [출처와 형식화](chapter-26/index.html#ch26-notes) 참조).

# 동기: 매개변수 타입 하나로는 부족하다
%%%
tag := "ch26-s0"
number := false
%%%

두 항 $`\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda x{:}\mathsf{Nat}.f\ (f\ x)`와 $`\lambda f{:}\mathsf{Bool}\to\mathsf{Bool}.\lambda x{:}\mathsf{Bool}.f\ (f\ x)`는 모두 함수를 두 번 적용한다. 둘은 타입 주석만 다르다. 그런데 [25장](chapter-25/index.html)의 타입 언어에서는 람다 추상이 정확히 하나의 매개변수 타입을 가지므로 두 항이 모두 필요하다. let 다형성([23장](chapter-23/index.html))은 let으로 묶인 이름에 한해서, 그리고 타입을 추론할 때에만 이 중복을 피한다.

이 장은 하나의 질문, 곧 _타입을 누가 고르는가?_에 정반대로 답하는 두 구문을 더한다.

1. *타입 추상화* $`\lambda X.t`에서는 _호출자_가 고른다. 하나의 항 $`\mathit{twice}`가 첫 인자로 타입을 받고, 호출자는 $`\mathit{twice}\ [\mathsf{Nat}]` 또는 $`\mathit{twice}\ [\mathsf{Bool}]`라고 쓴다.
2. 존재 타입의 *패키지*에서는 _구현자_가 고르고 그 선택을 숨긴다. 수로 표현한 카운터를 클라이언트에게 건네되, 클라이언트는 _어떤_ 타입에 시작값·증가 연산·읽기 연산이 있다는 사실만 안다. 클라이언트는 읽기 연산을 거쳐 수를 얻을 수 있다. 그러나 시작값을 그대로 돌려줄 수는 없다. 그러면 지역적으로 묶인 표현 타입이 결과 타입에 드러나기 때문이다.

시스템 엔지니어는 둘 다 매일 만난다. 제네릭 컨테이너는 호출자가 인스턴스화한다. `struct counter;`를 선언하고 `struct counter *` 위의 함수를 내보내는 C 헤더는 표현을 클라이언트에게 숨긴다. 아래 규칙은 이 둘을 정확히 기술한다. 규칙에는 어떤 타입이 어떤 문맥에서 _정형_이어야 하는지를 말하는 측면 조건이 명시되어 있다. 이 측면 조건이 §26.3 논증의 핵심을 떠받치기 때문이다.

# 타입 추상화와 타입 적용
%%%
tag := "ch26-s1"
%%%

## 먼저 계산부터
%%%
tag := "ch26-s1-comp"
%%%

항등 함수 $`\mathit{id}=\lambda X.\lambda x{:}X.x`를 보자. $`\lambda X`는 "네가 주는 어떤 타입 $`X`에 대해서든"이라고 읽는다. Nat을 주면 주석 안의 자유로운 $`X`가 바뀐다.

$$`\mathit{id}\ [\mathsf{Nat}]\ 0\ \to\ (\lambda x{:}\mathsf{Nat}.x)\ 0\ \to\ 0.`

첫 걸음은 주석 안의 타입 변수를 치환하고, 둘째 걸음은 본체 안의 항 변수를 치환한다. 둘은 서로 다른 바인더이다. $`\mathit{twice}=\lambda X.\lambda f{:}X\to X.\lambda x{:}X.f\ (f\ x)`에서 바인더 $`\lambda X`는 주석에 나오는 $`X` 세 개를 묶고, $`\lambda f`와 $`\lambda x`는 본체 $`f\ (f\ x)` 안의 $`f`와 $`x`를 묶는다.

## 정식 정의
%%%
tag := "ch26-s1-defs"
%%%

*정의 26.1 (존재 타입을 갖춘 System F의 구문).* C.2–C.4, C.5(`let`), C.6의 구문 주도 타입 언어([24장](chapter-24/index.html)과 [C.5′](lambda-card/index.html#lambda-c5p)의 `Top` 타입·레코드·포섭 규칙 T-Sub 제외)를 확장하여, [C.7](lambda-card/index.html#lambda-c7)은 타입 변수 $`X,Y,Z`와 다음 꼴을 더한다.

$$`T ::= \cdots \mid X \mid \forall X.T \mid \{\exists X,T\}\qquad t ::= \cdots \mid \lambda X.t \mid t\ [T] \mid \{{*}T,t\}\ \mathsf{as}\ T \mid \mathsf{let}\ \{X,x\}=t\ \mathsf{in}\ t`

$$`v ::= \cdots \mid \lambda X.t \mid \{{*}T,v\}\ \mathsf{as}\ T\qquad \Gamma ::= \cdots \mid \Gamma,X`

바인더 $`\forall X`, $`\exists X`, $`\lambda X`는 각자의 본체에서 $`X`를 묶고, $`\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2`는 $`t_2`에서 $`X`와 $`x`를 묶는다. 타입과 항은 묶인 변수의 이름 바꾸기를 무시하고 동일시한다($`\alpha`-동치, [14장](chapter-14/index.html)). 확장 $`\Gamma,X`는 $`X\notin\mathrm{dom}(\Gamma)`를 요구한다.

*정의 26.2 (타입 정형성).* $`T`의 모든 자유 타입 변수가 $`\Gamma`에 묶여 있을 때 $`\Gamma\vdash T\ \mathsf{wf}`라고 쓴다. 문맥의 각 바인딩 $`x{:}T`에 대해 $`T`가 그 왼쪽 부분 문맥에서 정형이면 문맥이 정형이라고 한다. 항 안에 쓰인 모든 타입은 그 타입을 검사하는 규칙의 문맥에서 정형이어야 한다.

예를 들어 T-Var와 T-Abs로 $`X\vdash\lambda x{:}X.x:X\to X`이지만, 빈 문맥에서 $`\lambda x{:}X.x`는 타입이 없다. 거기서는 $`\nvdash X\ \mathsf{wf}`이기 때문이다.

*정의 26.3 (타입 치환).* $`[X\mapsto S]T`는 $`T` 안의 _자유로운_ $`X`만 $`S`로 바꾸며, $`S`의 자유 변수가 포획되지 않도록 필요하면 $`T`의 묶인 변수 이름을 바꾼다. 항에 대한 같은 연산 $`[X\mapsto S]t`는 $`t` 안의 모든 타입 주석에 작용하고 항 변수는 건드리지 않는다.

따라서 $`[X\mapsto Y](\forall Y.X\to Y)`는 $`\forall Y.Y\to Y`가 아니라 $`\forall Z.Y\to Z`이다.

*정의 26.4 (전칭 타입의 규칙).*

$$`\frac{\Gamma,X\vdash t_2:T_2}{\Gamma\vdash\lambda X.t_2:\forall X.T_2}\;\textsf{T-TAbs}\qquad\frac{\Gamma\vdash t_1:\forall X.T_{12}\quad \Gamma\vdash T_2\ \mathsf{wf}}{\Gamma\vdash t_1\ [T_2]:[X\mapsto T_2]T_{12}}\;\textsf{T-TApp}`

$$`\frac{t_1\to t_1'}{t_1\ [T_2]\to t_1'\ [T_2]}\;\textsf{E-TApp}\qquad\frac{}{(\lambda X.t_{12})\ [T_2]\to[X\mapsto T_2]t_{12}}\;\textsf{E-TappTabs}`

T-TAbs는 바인딩 $`X`를 더한 문맥에서 본체의 타입을 매긴다($`X\notin\mathrm{dom}(\Gamma)`가 되도록 이름을 바꾼다). T-TApp은 타입 인자 $`T_2`를 _현재 문맥_ $`\Gamma`에서 검사한 뒤 전칭 타입의 본체에 치환한다. E-TappTabs는 그것을 추상의 본체에 치환한다. 타입 추상화 안으로 들어가는 규칙은 없으므로, $`t`가 무엇이든 $`\lambda X.t`는 값이다.

## 첫 결과
%%%
tag := "ch26-s1-example"
%%%

*예 26.5 (twice의 타입과 인스턴스화).*

* (a) $`\vdash\mathit{twice}:\forall X.(X\to X)\to X\to X`.
* (b) $`\vdash\mathit{twice}\ [\mathsf{Nat}]:(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}`.
* (c) $`\mathit{twice}\ [\mathsf{Nat}]\to\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda x{:}\mathsf{Nat}.f\ (f\ x)`이고, 그 결과는 (b)의 타입을 가진다.

*증명 전략.* 각 타입 판단에서 항의 바깥 형태를 먼저 본다. 그 형태에 맞는 규칙을 적용한 뒤 안쪽 항에 필요한 전제를 차례로 구한다. 미묘한 점은 순서 하나뿐이다. $`f`와 $`x`를 해소한 뒤 T-TAbs를 마지막에 적용하는데, 그 바인딩들이 $`X`를 언급하므로 그 오른쪽에 놓여야 하기 때문이다.

*증명.* 화살표는 오른쪽 결합이다. $`\Gamma_{\mathrm{tw}}=X,\ f{:}X\to X,\ x{:}X`라 두자. 이 문맥은 정형이다. $`X\vdash X\to X\ \mathsf{wf}`이고 $`X,f{:}X\to X\vdash X\ \mathsf{wf}`이기 때문이다.

1. T-Var로 $`\Gamma_{\mathrm{tw}}\vdash x:X`.
2. T-Var로 $`\Gamma_{\mathrm{tw}}\vdash f:X\to X`.
3. 2와 1에 T-App을 적용해 $`\Gamma_{\mathrm{tw}}\vdash f\ x:X`.
4. 2와 3에 T-App을 적용해 $`\Gamma_{\mathrm{tw}}\vdash f\ (f\ x):X`.
5. 4에 T-Abs를 적용해 $`X,\ f{:}X\to X\vdash\lambda x{:}X.f\ (f\ x):X\to X`.
6. 5에 T-Abs를 적용해 $`X\vdash\lambda f{:}X\to X.\lambda x{:}X.f\ (f\ x):(X\to X)\to X\to X`.
7. 6에 T-TAbs를 적용해 $`\vdash\mathit{twice}:\forall X.(X\to X)\to X\to X`. 이것이 (a)이다.
8. Nat에는 자유 타입 변수가 없으므로 $`\vdash\mathsf{Nat}\ \mathsf{wf}`.
9. $`[X\mapsto\mathsf{Nat}]((X\to X)\to X\to X)=(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}`이므로, 7과 8에 T-TApp을 적용해 $`\vdash\mathit{twice}\ [\mathsf{Nat}]:(\mathsf{Nat}\to\mathsf{Nat})\to\mathsf{Nat}\to\mathsf{Nat}`. 이것이 (b)이다.
10. $`\mathit{twice}\ [\mathsf{Nat}]`는 $`t_{12}=\lambda f{:}X\to X.\lambda x{:}X.f\ (f\ x)`, $`T_2=\mathsf{Nat}`인 꼴 $`(\lambda X.t_{12})\ [T_2]`이다. E-TappTabs로 $`[X\mapsto\mathsf{Nat}]t_{12}`를 얻는다. 치환은 주석 안의 자유로운 $`X`를 바꾸며, 본체 $`f\ (f\ x)`에는 타입이 없으므로 그대로이다.
11. 1–6행에서 $`X` 자리에 Nat을 넣고 바인딩 $`X`를 빼면, 결과 항에 대해 9행의 타입을 유도할 수 있다. 이로써 (c)가 증명된다. $`\square`

11행은 보조정리 26.11(§26.3)의 한 사례이다. 즉 타입 변수에 정형 타입을 치환하면 유도가 유도로 바뀐다.

다음 세 변형은 각각 이름 붙은 전제에서 실패한다. $`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x`라 두자.

* $`\mathit{twice}\ \mathit{inc}`는 타입이 없다. T-App은 함수 타입의 연산자를 요구하는데, T-TAbs는 $`\mathit{twice}`에 전칭 타입을 준다.
* $`\mathit{twice}\ [0]`은 항이 아니다. 대괄호 안에는 타입만 올 수 있다.
* $`\mathit{twice}\ [Y]`는 빈 문맥에서 타입이 없다. T-TApp의 전제 $`\vdash Y\ \mathsf{wf}`가 성립하지 않는다.

# 패키지와 패키지 열기
%%%
tag := "ch26-s2"
%%%

## 직관: 무엇을 숨길지는 주석이 정한다
%%%
tag := "ch26-s2-intuition"
%%%

전칭 타입은 호출자가 타입을 고르게 하고, 존재 타입은 구현자가 타입을 골라 숨기게 한다. _패키지_ $`\{{*}U,t_2\}\ \mathsf{as}\ \{\exists X,T_2\}`는 타입 $`U`(_표현 타입_)와 타입이 $`[X\mapsto U]T_2`인 항 $`t_2`를 짝지은 것이다. 쌍 $`\{0,\mathsf{succ}\ 0\}`의 타입은 $`\mathsf{Nat}\times\mathsf{Nat}`이고, 이것은 $`[X\mapsto\mathsf{Nat}](X\times\mathsf{Nat})`, $`[X\mapsto\mathsf{Nat}](\mathsf{Nat}\times X)`, $`[X\mapsto\mathsf{Nat}](X\times X)`와 모두 같다. 따라서 같은 쌍에서 패키지 세 개가 나온다. 첫째 패키지의 클라이언트는 둘째 성분을 수로 쓸 수 있지만 첫째 성분은 $`X`로만 쓸 수 있다. 셋째 패키지의 클라이언트는 두 성분의 타입이 같다는 사실만 안다.

아래 카운터 패키지를 열어 숨은 타입 $`X`와 내용물 `c`를 얻었다고 하자. `c.1`을 그대로 돌려주면 열기 전체의 타입이 $`X`가 되는데, 본체 밖에는 그 타입 이름을 묶는 곳이 없다. `c.2.2 c.1`을 돌려주면 공개 관찰 함수를 숨은 상태에 적용해 `Nat`을 얻는다. 이 결과 타입은 $`X\notin\mathrm{FV}(T_2)`를 만족하므로 T-Unpack을 적용할 수 있다.

*정의 26.6 (존재 타입의 규칙).* _패키지 열기_ $`\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2`는 $`t_1`을 패키지로 평가하고, $`t_2` 안에서 그 타입 부분을 $`X`에, 항 부분을 $`x`에 묶는다. 패키지를 여는 항을 _클라이언트_라 한다. $`t_2` 안에서 $`X`는 _추상 타입_이다. T-Unpack의 전제 $`X\notin\mathrm{FV}(T_2)`를 _탈출 조건_이라 한다.

$$`\frac{\Gamma\vdash U\ \mathsf{wf}\quad \Gamma,X\vdash T_2\ \mathsf{wf}\quad \Gamma\vdash t_2:[X\mapsto U]T_2}{\Gamma\vdash\{{*}U,t_2\}\ \mathsf{as}\ \{\exists X,T_2\}:\{\exists X,T_2\}}\;\textsf{T-Pack}`

$$`\frac{\Gamma\vdash t_1:\{\exists X,T_{12}\}\quad X\notin\mathrm{dom}(\Gamma)\quad \Gamma,X,x{:}T_{12}\vdash t_2:T_2\quad X\notin\mathrm{FV}(T_2)}{\Gamma\vdash\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-Unpack}`

$$`\frac{t_{12}\to t_{12}'}{\{{*}T_{11},t_{12}\}\ \mathsf{as}\ T_1\to\{{*}T_{11},t_{12}'\}\ \mathsf{as}\ T_1}\;\textsf{E-Pack}\qquad\frac{t_1\to t_1'}{\mathsf{let}\ \{X,x\}=t_1\ \mathsf{in}\ t_2\to\mathsf{let}\ \{X,x\}=t_1'\ \mathsf{in}\ t_2}\;\textsf{E-Unpack}`

$$`\frac{}{\mathsf{let}\ \{X,x\}=(\{{*}T_{11},v_{12}\}\ \mathsf{as}\ T_1)\ \mathsf{in}\ t_2\to[X\mapsto T_{11}][x\mapsto v_{12}]t_2}\;\textsf{E-UnpackPack}`

T-Pack은 표현 타입 $`U`를 $`\Gamma`에서, 주석의 본체 $`T_2`를 $`X`가 묶인 $`\Gamma,X`에서 검사한다. 이 두 전제를 합치면 $`\{\exists X,T_2\}`가 $`\Gamma`에서 정형이라는 뜻이 된다.

*패키지 열기의 바인더 규약.* $`t_1`의 존재 타입과 패키지 열기의 바인더에 같은 문자 $`X`가 나타나는 것은 규약일 뿐 항에 대한 요구가 아니다. $`\mathsf{let}\ \{Y,c\}=t_1\ \mathsf{in}\ t_2`에 T-Unpack을 적용하려면 다음 순서를 따른다.

1. 패키지 열기의 바인더를 $`\Gamma`에 대해 새롭게 고른다. $`Y\in\mathrm{dom}(\Gamma)`이면 (바인더와 $`t_2` 안의 자유 출현을 함께) 어떤 $`Z\notin\mathrm{dom}(\Gamma)`로 이름을 바꾼다.
2. 존재 타입의 묶인 변수 이름을 그에 맞게 바꾼다. 예를 들어 $`\{\exists X,T_{\mathrm c}\}`와 $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`는 같은 타입이다.
3. 그런 뒤에야 $`T_{12}`를 읽어 내고 본체 문맥 $`\Gamma,Y,x{:}T_{12}`를 만든다.

*E-UnpackPack의 치환 규약.* 두 치환은 모두 포획 회피 치환이다(정의 26.3, 14장). 둘은 $`t_2` 안의 자유로운 $`X`와 $`x`만 바꾸며, 바인더는 $`T_{11}`과 $`v_{12}`의 자유 변수에 대해 새롭게 고른다. 이 새 변수 조건 아래에서 $`[X\mapsto T_{11}][x\mapsto v_{12}]t_2`는 항을 먼저 치환하든 타입을 먼저 치환하든 같다. $`X\notin\mathrm{FV}(v_{12})`이므로 $`[X\mapsto T_{11}]v_{12}=v_{12}`이기 때문이다. 이 장의 예에서는 모든 프로그램이 닫혀 있으므로 이 규약 때문에 이름을 바꿀 일은 없다. 그러나 $`t_2`에 또 다른 $`\lambda X`나 중첩된 패키지 열기가 들어 있으면 곧바로 중요해진다.

## 이어지는 예
%%%
tag := "ch26-s2-counter"
%%%

*정의 26.7 (카운터 패키지).* 시작값, 증가 연산, 읽기 연산을 중첩 쌍으로 써서 다음과 같이 둔다.

$$`\mathit{inc}=\lambda x{:}\mathsf{Nat}.\mathsf{succ}\ x,\qquad\mathit{read}=\lambda x{:}\mathsf{Nat}.x,\qquad v_0=\{0,\{\mathit{inc},\mathit{read}\}\},`

$$`T_{\mathrm c}=X\times((X\to X)\times(X\to\mathsf{Nat})),\qquad\mathit{Counter}=\{\exists X,T_{\mathrm c}\},\qquad\mathit{counter}=\{{*}\mathsf{Nat},v_0\}\ \mathsf{as}\ \mathit{Counter}.`

타입이 $`T_{\mathrm c}`인 $`c`에 대해 시작값은 $`c.1`, 증가 연산은 $`c.2.1`, 읽기 연산은 $`c.2.2`이다(사영은 왼쪽 결합이다).

*예 26.8 (카운터 열기).* $`\mathit{client}=\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.2.2\ (c.2.1\ c.1)`라 두자.

* (a) $`\vdash\mathit{counter}:\mathit{Counter}`.
* (b) $`\vdash\mathit{client}:\mathsf{Nat}`.
* (c) E-UnpackPack으로 $`\mathit{client}\to v_0.2.2\ (v_0.2.1\ v_0.1)`.

*증명 전략.* 패키지는 T-Pack으로 타입을 매기되 정형성 전제를 한 줄씩 따로 검사한다. 본체는 추상 문맥 아래에서 타입을 매긴다. T-Unpack으로 마무리하며 탈출 조건을 확인하고, 치환 규약에 따라 한 걸음을 계산한다.

*증명.* (a)부터 보자.

1. T-Zero로 $`\vdash 0:\mathsf{Nat}`.
2. T-Var, T-Succ, T-Abs로 $`\vdash\mathit{inc}:\mathsf{Nat}\to\mathsf{Nat}`이고, T-Var, T-Abs로 $`\vdash\mathit{read}:\mathsf{Nat}\to\mathsf{Nat}`.
3. 2에 T-Pair를 적용해 $`\vdash\{\mathit{inc},\mathit{read}\}:(\mathsf{Nat}\to\mathsf{Nat})\times(\mathsf{Nat}\to\mathsf{Nat})`.
4. 1과 3에 T-Pair를 적용해 $`\vdash v_0:[X\mapsto\mathsf{Nat}]T_{\mathrm c}`.
5. $`\vdash\mathsf{Nat}\ \mathsf{wf}`(자유 타입 변수 없음)이고 $`X\vdash T_{\mathrm c}\ \mathsf{wf}`($`X`만 언급함)이다.
6. $`U=\mathsf{Nat}`, $`T_2=T_{\mathrm c}`로 5와 4에 T-Pack을 적용해 $`\vdash\mathit{counter}:\mathit{Counter}`.

(b)에서는 바인더로 $`X`를 고른다. 이는 빈 문맥에 대해 새 변수이고 $`\mathit{Counter}`가 이미 $`X`를 쓰므로 이름을 바꿀 필요가 없다. $`\Gamma_{\mathrm c}=X,\ c{:}T_{\mathrm c}`라 두면 5행에 의해 정형이다.

7. T-Var로 $`\Gamma_{\mathrm c}\vdash c:T_{\mathrm c}`.
8. 7에서 T-Proj1로 $`\Gamma_{\mathrm c}\vdash c.1:X`, T-Proj2로 $`\Gamma_{\mathrm c}\vdash c.2:(X\to X)\times(X\to\mathsf{Nat})`.
9. 8에서 T-Proj1, T-Proj2로 $`\Gamma_{\mathrm c}\vdash c.2.1:X\to X`와 $`\Gamma_{\mathrm c}\vdash c.2.2:X\to\mathsf{Nat}`.
10. 9와 8에 T-App을 적용해 $`\Gamma_{\mathrm c}\vdash c.2.1\ c.1:X`.
11. 9와 10에 T-App을 적용해 $`\Gamma_{\mathrm c}\vdash c.2.2\ (c.2.1\ c.1):\mathsf{Nat}`.
12. 6, $`X\notin\mathrm{dom}(\varnothing)`, 11, 그리고 $`X\notin\mathrm{FV}(\mathsf{Nat})=\varnothing`에 T-Unpack을 적용해 $`\vdash\mathit{client}:\mathsf{Nat}`.

(c)는 다음과 같다.

13. $`\mathit{client}`는 $`T_{11}=\mathsf{Nat}`, $`v_{12}=v_0`, $`t_2=c.2.2\ (c.2.1\ c.1)`로 E-UnpackPack에 들어맞는다. 항 치환을 먼저 하면 $`[c\mapsto v_0]t_2=v_0.2.2\ (v_0.2.1\ v_0.1)`이다. 바인더 $`X,c`는 $`\mathrm{FV}(v_0)=\varnothing`와 $`\mathrm{FV}(\mathsf{Nat})=\varnothing`에 대해 새 변수이므로 이름을 바꾸지 않는다. 결과에는 타입 변수가 없으므로 $`[X\mapsto\mathsf{Nat}]`는 이를 바꾸지 않는다. $`\square`

추상 타입이 실제로 일하는 곳은 10행이다. 증가 연산은 $`X`를 $`X`로 보내고 시작값은 $`X`이므로, 클라이언트가 $`X`가 Nat임을 몰라도 둘이 맞물린다. 한 걸음 뒤에는 추상 타입이 사라지고, 일곱 걸음을 더 가면 $`\mathsf{succ}\ 0`에 이른다(연습문제 26.1).

본체 안에서 클라이언트는 숨겨진 것을 쓸 수 없다. $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \mathsf{succ}\ (c.1)`은 타입이 없다. T-Succ는 $`\Gamma_{\mathrm c}\vdash c.1:\mathsf{Nat}`을 요구하지만 $`c.1`의 타입은 $`X`뿐이고, $`X`는 Nat이 아니다. 평가는 아무 문제 없이 $`\mathsf{succ}\ 0`에 이르겠지만, 이 항은 표현에 기대므로 타입 판단이 거부한다.

*타입을 누가 고르는가.*

:::table +header
*
  * 비교 축
  * 전칭 타입 $`\forall X.T`
  * 존재 타입 $`\{\exists X,T\}`
*
  * $`X`를 고르는 쪽
  * 호출자($`t\ [T_2]`에서)
  * 구현자($`\{{*}U,t\}`에서)
*
  * 도입 / 제거
  * 규칙 T-TAbs / T-TApp
  * 규칙 T-Pack / T-Unpack
*
  * 정형성 검사
  * 적용 시 $`\Gamma\vdash T_2\ \mathsf{wf}`
  * 패키지 생성 시 $`\Gamma\vdash U\ \mathsf{wf}`, $`\Gamma,X\vdash T_2\ \mathsf{wf}`; 패키지 열기 시 새 바인더
*
  * 상대편이 가정할 수 있는 것
  * 본체는 모든 $`X`에 대해 동작해야 함
  * 클라이언트는 모든 표현에 대해 동작해야 함
*
  * 계산 규칙
  * 규칙 E-TappTabs: $`[X\mapsto T_2]t_{12}`
  * 규칙 E-UnpackPack: $`[X\mapsto T_{11}][x\mapsto v_{12}]t_2`
*
  * 공학적 대응물
  * 호출자가 인스턴스화하는 제네릭 함수
  * 헤더 뒤에 숨은 불투명 `struct`
:::

# 탈출 조건과 안전성 표
%%%
tag := "ch26-s3"
%%%

패키지 열기는 클라이언트에게 표현 타입의 이름 $`X`를 주며, 이 이름은 본체 안에서만 유효하다. 탈출 조건은 이 이름이 결과 타입을 통해 본체 밖으로 새어 나가지 못하게 막는다.

*정리 26.9 (탈출 조건은 새는 클라이언트를 거부한다).* 정의 26.1의 구문 주도 System F(`Top`과 포섭 규칙 T-Sub 제외)에서 $`\mathit{leak}=\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.1`이라 두자. 모든 타입 $`T`에 대해 $`\nvdash\mathit{leak}:T`이다.

*증명 전략.* 부정 명제를 역전으로 증명한다. 이 장은 T-Sub를 제외하므로 각 항의 꼴마다 적용할 수 있는 타입 규칙이 정확히 하나뿐이어서 어떤 유도든 모양이 강제된다. 탈출 전제가 거짓이 될 수밖에 없는 지점까지 그 유도를 따라간다.

*증명.* $`D`가 $`\vdash\mathit{leak}:T`를 유도한다고 하자.

1. 패키지 열기를 결론으로 갖는 규칙은 T-Unpack뿐이다. 따라서 $`\vdash\mathit{counter}:\{\exists X,T_{12}\}`, $`X,c{:}T_{12}\vdash c.1:T`, $`X\notin\mathrm{FV}(T)`를 만족하는 $`T_{12}`가 존재한다.
2. 패키지를 결론으로 갖는 규칙은 T-Pack뿐이고, 이 규칙은 주석에 적힌 타입을 준다. 따라서 $`\{\exists X,T_{12}\}=\mathit{Counter}`이므로 $`T_{12}=T_{\mathrm c}`이고, 본체 판단은 $`\Gamma_{\mathrm c}\vdash c.1:T`이다.
3. 첫째 사영을 결론으로 갖는 규칙은 T-Proj1뿐이다. 따라서 어떤 $`S`에 대해 $`\Gamma_{\mathrm c}\vdash c:T\times S`이다.
4. 변수를 결론으로 갖는 규칙은 T-Var뿐이다. 따라서 $`c{:}T\times S\in\Gamma_{\mathrm c}`이다. $`c`의 바인딩은 $`c{:}T_{\mathrm c}`뿐이므로, 첫째 성분을 비교하면 $`T=X`이다.
5. 그러면 $`X\in\mathrm{FV}(T)`가 되어 1단계와 모순이다. 따라서 $`D`는 존재하지 않는다. $`\square`

*바인더 이름 바꾸기.* $`\mathsf{let}\ \{Y,c\}=\mathit{counter}\ \mathsf{in}\ c.1`을 보자. 바인더 규약을 따르면 (i) $`Y\notin\mathrm{dom}(\varnothing)`이므로 바인더는 $`Y` 그대로이다. (ii) $`\mathit{Counter}`를 $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`로 고쳐 쓴다. (iii) 본체 문맥은 $`Y,\ c{:}Y\times((Y\to Y)\times(Y\to\mathsf{Nat}))`이고 정형이다. 이제 2단계에서 $`T_{12}=[X\mapsto Y]T_{\mathrm c}`, 3–4단계에서 $`T=Y`를 얻고, $`Y\notin\mathrm{FV}(Y)`가 성립하지 않는다. 핵심은 바인더의 이름이 아니다. 이름이 무엇이든 본체 타입이 추상 타입을 언급한다는 것이 핵심이다. 평가만으로는 아무것도 알아채지 못한다. $`\mathit{leak}\to v_0.1\to 0`이다.

*탈출 조건이 지키는 것 (명시한 변형 체계에서의 반례).* 이 조건이 왜 있는지 보기 위해 체계를 정확히 바꾸어 보자. *T-Unpack′*를 T-Unpack에서 마지막 전제를 뺀 규칙이라 하고, 결론의 타입이 바깥 문맥에서 정형인지 검사하는 다른 장치는 전혀 없다고 가정한다. $`\mathit{not}=\lambda b{:}\mathsf{Bool}.\mathsf{if}\ b\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`라 두고 다음 두 패키지를 보자.

$$`p_{\mathsf N}=\{{*}\mathsf{Nat},\{0,\mathit{inc}\}\}\ \mathsf{as}\ \{\exists X,X\times(X\to X)\},\qquad p_{\mathsf B}=\{{*}\mathsf{Bool},\{\mathsf{true},\mathit{not}\}\}\ \mathsf{as}\ \{\exists X,X\times(X\to X)\}.`

이 변형 체계에서는 $`\vdash\mathsf{let}\ \{X,d\}=p_{\mathsf B}\ \mathsf{in}\ d.2:X\to X`이고 $`\vdash\mathsf{let}\ \{X,c\}=p_{\mathsf N}\ \mathsf{in}\ c.1:X`이므로, T-App은 앞의 것을 뒤의 것에 적용한 항을 타입 $`X`로 받아들인다. 평가는 다음과 같다.

* 두 걸음 만에 연산자가 $`\mathit{not}`으로 줄어든다(E-UnpackPack, 다음에 E-PairBeta2, 둘 다 E-App1 아래에서).
* 두 걸음 만에 피연산자가 $`0`으로 줄어든다(E-UnpackPack, 다음에 E-PairBeta1, 둘 다 E-App2 아래에서).
* E-AppAbs로 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`를 얻는데, 이 항은 막혀 있다([C.2](lambda-card/index.html#lambda-c2)).

두 $`X`는 이름만 같은 서로 다른 두 추상 타입이다. 각자의 본체 안에서는 각자의 표현을 가리키지만, 본체 밖에서는 둘을 구별할 길이 없다.

이번에는 대신 모든 판단 $`\Gamma\vdash t:T`가 $`\Gamma\vdash T\ \mathsf{wf}`를 만족한다는 불변식을 유지하자. 그러면 $`X`는 빈 문맥에서 정형이 아니므로 두 피연산자 판단이 모두 거부된다. 이것은 우연이 아니다.

*보조정리 26.10 (탈출 조건 = 정형성).* 모든 $`\Gamma`, $`X\notin\mathrm{dom}(\Gamma)`, 그리고 $`\Gamma,X\vdash T_2\ \mathsf{wf}`인 모든 $`T_2`에 대해, $`X\notin\mathrm{FV}(T_2)`일 때, 그리고 오직 그 때에만 $`\Gamma\vdash T_2\ \mathsf{wf}`이다.

*증명.*

1. ($`\Rightarrow`) 모든 $`Y\in\mathrm{FV}(T_2)`는 $`\Gamma,X`에 묶여 있다. $`Y\neq X`이므로 $`Y\in\mathrm{dom}(\Gamma)`이다.
2. ($`\Leftarrow`) $`X\in\mathrm{FV}(T_2)`라면 $`\Gamma`에서의 정형성으로부터 $`X\in\mathrm{dom}(\Gamma)`가 나와 가정과 모순이다. $`\square`

즉 탈출 조건은 정형성 불변식을, 그것이 깨질 수 있는 유일한 규칙에 적어 둔 것이다.

## 타입 치환과 안전성 표
%%%
tag := "ch26-s3-subst"
%%%

예 26.5와 예 26.8의 걸음은 타입을 유지했다. 예 26.5의 11행에서 결과 항의 유도는 본체의 유도에서 $`X` 자리에 Nat을 넣어 얻었다. 다음 보조정리는 이것을 일반적으로 해낸다. 이 언어에는 25장의 참조가 들어 있으므로 [C.6](lambda-card/index.html#lambda-c6)의 저장소 타입 $`\Sigma`를 함께 다룬다.

*보조정리 26.11 (타입 치환).* 모든 $`\Gamma`, 바인딩의 열 $`\Delta`, 저장소 타입 $`\Sigma`, 항 $`t`, 타입 $`S,T`, 타입 변수 $`X`에 대해, $`\Gamma,X,\Delta\mid\Sigma\vdash t:T`이고 $`\Gamma\vdash S\ \mathsf{wf}`이면 $`\Gamma,[X\mapsto S]\Delta\mid\Sigma\vdash[X\mapsto S]t:[X\mapsto S]T`이다.

*증명 전략.* $`t`가 아니라 유도에 대해 귀납한다. $`\Delta`를 고정한 단순 귀납은 실패한다. T-Abs, T-TAbs, T-Unpack, T-Case, T-Let이 문맥을 오른쪽으로 확장하므로, 귀납가정을 모든 접미 $`\Delta`에 대해 양화해야 한다.

*증명.* $`\Gamma\vdash S\ \mathsf{wf}`인 $`\Gamma,X,S`를 고정한다. $`\Gamma_D\mid\Sigma\vdash t:T`의 유도 $`D`에 대해 다음 성질로 귀납한다.

$$`P(D)\coloneqq\forall\Delta,\ (\Gamma_D=\Gamma,X,\Delta)\Rightarrow(\Gamma,[X\mapsto S]\Delta\mid\Sigma\vdash[X\mapsto S]t:[X\mapsto S]T).`

각 규칙에서 귀납가정은 모든 전제 유도 $`D_i`에 대해 $`P(D_i)`를 말한다.

1. _T-Var, $`x{:}T\in\Gamma`._ $`T`는 $`\Gamma`의 접두에서 정형이고 그 접두는 $`X`를 묶지 않으므로 $`[X\mapsto S]T=T`이며, T-Var를 적용한다.
2. _T-Var, $`x{:}T\in\Delta`._ 바인딩 $`x{:}[X\mapsto S]T`가 $`[X\mapsto S]\Delta`에 있다.
3. _T-Loc._ 타입은 $`\Sigma`에서 오며 그 타입들은 닫혀 있으므로 변하지 않는다.
4. _T-Abs._ 전제의 문맥은 $`\Gamma,X,\Delta,x{:}T_1`이다. $`\Delta':=\Delta,x{:}T_1`로 $`P`를 적용하고 T-Abs로 다시 짓는다.
5. _T-TAbs._ 묶인 $`Y`를 $`Y\neq X`, $`Y\notin\mathrm{FV}(S)`, $`Y\notin\mathrm{dom}(\Gamma,\Delta)`가 되도록 이름을 바꾼다. $`\Delta,Y`로 $`P`를 적용하면 $`[X\mapsto S](\forall Y.T_2)=\forall Y.[X\mapsto S]T_2`이다.
6. _T-TApp과 T-Pack._ 항 전제에는 귀납가정을 쓰고, 정형성 전제는 $`[X\mapsto S]`를 통과시키며($`\Gamma\vdash S\ \mathsf{wf}`이므로 정형성이 보존된다), $`T_{12}`에 대한 구조적 귀납법으로 증명하는 교환 법칙 $`[X\mapsto S]([Y\mapsto T_2]T_{12})=[Y\mapsto[X\mapsto S]T_2]([X\mapsto S]T_{12})`($`Y\neq X`, $`Y\notin\mathrm{FV}(S)`)를 쓴다.
7. _T-Unpack._ 5번 경우처럼 바인더 $`Y`의 이름을 바꾼다. 첫 전제에는 $`\Delta`로, 본체 전제에는 $`\Delta,Y,x{:}T_{12}`로 귀납가정을 적용한다. 탈출 전제 $`Y\notin\mathrm{FV}(T_2)`는 살아남는다. $`\mathrm{FV}([X\mapsto S]T_2)\subseteq(\mathrm{FV}(T_2)\setminus\{X\})\cup\mathrm{FV}(S)`이고 $`Y`는 어느 쪽에도 없기 때문이다.
8. _나머지 모든 규칙._ 각 전제에 같은 $`\Delta`(또는 확장된 접미)로 귀납가정을 적용하고 같은 규칙을 다시 쓴다. $`\square`

*보존에서 빈 문맥을 쓰는 이유.* 문맥 $`X`에서 $`\mathsf{ref}\ (\lambda x{:}X.x)`의 타입은 $`\mathsf{Ref}\ (X\to X)`이고, 이 항은 새 위치 $`l`로 한 걸음 가는데, T-Loc에 따르면 $`\Sigma'(l)=X\to X`가 필요하다. 그런데 [C.7](lambda-card/index.html#lambda-c7)은 모든 셀 타입이 닫혀 있기를 요구한다. 빈 문맥에서는 모든 정형 타입이 닫혀 있으므로, 할당은 저장된 값의 타입으로 $`\Sigma`를 확장할 수 있다.

*정리 26.12 (8행 · 전칭 타입과 존재 타입).* [C.8](lambda-card/index.html#lambda-c8)에서처럼 읽되, 보존에서는 $`\Gamma=\varnothing`로 둔다.

* _정준형._ $`v`가 값이고 $`\varnothing\mid\Sigma\vdash v:\forall X.T_{12}`이면 $`v=\lambda X.t_{12}`이다. $`\varnothing\mid\Sigma\vdash v:\{\exists X,T_{12}\}`이면 어떤 타입 $`T_{11}`과 값 $`v_{12}`에 대해 $`v=\{{*}T_{11},v_{12}\}\ \mathsf{as}\ \{\exists X,T_{12}\}`이다.
* _진행._ T-TAbs: 값이다. T-TApp: E-TApp 또는 E-TappTabs로 한 걸음 간다. T-Pack: 값이거나 E-Pack으로 한 걸음 간다. T-Unpack: E-Unpack 또는 E-UnpackPack으로 한 걸음 간다.
* _보존._ E-TappTabs: $`\Sigma'=\Sigma`, 보조정리 26.11에 의해. E-UnpackPack: $`\Sigma'=\Sigma`, 항 치환 보조정리(C.8 2행), 보조정리 26.11, 그리고 $`[X\mapsto T_{11}]T_2=T_2`를 주는 탈출 조건에 의해. E-TApp, E-Pack, E-Unpack: 전제.

*전략과 상태.* 이 장에서는 경우들을 진술만 하고 완전히 증명하지는 않는다. "전제"는 평가 전제에 귀납가정을 적용해 그 $`\Sigma'`를 취하고 같은 규칙으로 다시 짓는다는 뜻이다. E-UnpackPack 경우에 보조정리 26.11은 결과에 타입 $`[X\mapsto T_{11}]T_2`를 준다. §26.2의 치환 규약에 따라 바인더 $`X`는 $`T_{11}`에 대해 새 변수이며, 이것을 패키지 열기의 타입 $`T_2`와 같게 만드는 것은 오직 탈출 조건이다. 탈출 조건이 없다면 $`\mathit{leak}`에서 $`T_2`는 $`X`인데 결과 $`v_0.1`의 타입은 Nat이므로, 보존이 첫 걸음에서 깨진다. 8행은 값 꼴 둘을 더하므로, 앞의 각 정준형 진술에 배제 경우가 둘씩 늘어난다(타입 추상화는 타입 Nat을 갖지 않는다, 패키지는 함수 타입을 갖지 않는다).

# 범위, 반례, 다음 장 다리
%%%
tag := "ch26-s4"
%%%

이 장의 결과는 겉보기보다 적은 것을 말한다.

* *타입 판단은 안전성에 대해 불완전하다.* $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \mathsf{let}\ \{Y,d\}=\mathit{counter}\ \mathsf{in}\ d.2.2\ (c.2.1\ d.1)`은 안전하게 실행되어 $`\mathsf{succ}\ 0`에 이르지만 거부된다(연습문제 26.5). _같은_ 패키지를 두 번 열면 서로 무관한 추상 타입 둘이 생긴다.
* *카운터를 돌려주는 것은 허용된다.* 탈출 조건이 금지하는 것은 $`X`를 언급하는 결과 타입이지, 표현을 담은 결과가 아니다. 닫힌 타입 $`\mathit{Counter}`로 다시 포장하는 것은 괜찮다(심화 문제).
* *서브타이핑과 `Top` (정리 26.9의 범위).* 정리 26.9는 [24장](chapter-24/index.html)의 포섭 규칙 T-Sub와 `Top`을 제외한다는 전제에 기댄다. System F와 서브타이핑을 결합한 체계($`F_{<:}`)에서는 T-Proj1이 $`\Gamma_{\mathrm c}\vdash c.1:X`를 주고, S-Top과 T-Sub가 이를 $`\Gamma_{\mathrm c}\vdash c.1:\mathsf{Top}`으로 올린 뒤, $`X\notin\mathrm{FV}(\mathsf{Top})`이므로 T-Unpack이 $`\vdash\mathit{leak}:\mathsf{Top}`을 유도할 수 있다. 그러나 그 경우에도 `Top`은 어떤 제거 연산도 허용하지 않으므로 숨겨진 표현 $`X`는 여전히 노출되지 않는다.
* *안전성은 추상화가 아니다(정리 26.12).* 안전성은 타입이 있는 클라이언트가 막히지 않는다는 것만 말한다. 표현이 다른 두 패키지를 클라이언트가 구분할 수 없다는 것까지는 말하지 않는다. 그 더 강한 주장에는 두 실행 사이의 관계가 필요하다.
* *추론은 없다.* 23장과 달리 모든 타입 인자가 명시적이다. System F의 완전한 타입 추론은 결정 불가능하다(Wells 1999; 더 읽을거리 참조).

이 한계들은 세 방향으로 이어진다. [27장](chapter-27/index.html)은 예외와 연속을 더해 CPS의 다형적 답 타입($`\forall R.(T\to R)\to R`)에 같은 정형성 규율을 적용하고, [28장](chapter-28/index.html)은 타입 언어는 그대로 둔 채 변수를 _몇 번_ 쓸 수 있는지를 제한해 숨겨진 표현을 소유된 자원으로 바꾸며, [31장](chapter-31/index.html)은 타입에 대한 귀납으로 이항 논리 관계를 정의하고 관계된 두 카운터 구현의 클라이언트가 같은 결과를 관찰함을 증명함으로써 추상화 질문에 답한다.

# 연습문제
%%%
tag := "ch26-s5"
number := false
%%%

*26.1.* (a) $`\mathit{twice}\ [\mathsf{Nat}]\ \mathit{inc}\ 0`을 값까지 평가하라. (b) $`v_0.2.2\ (v_0.2.1\ v_0.1)`을 값까지 이어서 평가하라. 각 계산 규칙과 그것을 끌어올리는 합동 규칙의 이름을 적어라.

*26.2.* $`U=\forall X.X\to X`라 두자. T-TApp의 정형성 전제를 포함해 $`\vdash\mathit{id}\ [U]\ \mathit{id}:U`를 유도하고 이 항을 평가하라. E-TappTabs에서 $`X`를 대신하는 타입은 무엇인가?

*26.3.* $`\mathit{both}=\lambda k{:}(\forall X.X\to X).\{k\ [\mathsf{Nat}]\ 0,\ k\ [\mathsf{Bool}]\ \mathsf{true}\}`라 두자. (a) 그 타입을 유도하고(정형성 전제는 각각 한 줄씩) $`\mathit{both}\ \mathit{id}`를 평가하라. (b) [C.5](lambda-card/index.html#lambda-c5)의 어떤 타입 $`S`에 대해서도 $`\lambda k{:}S.\{k\ 0,\ k\ \mathsf{true}\}`가 타입을 갖지 않음을, 두 T-App 전제가 $`S`에 요구하는 바를 비교해 보여라. (c) 한 매개변수가 두 호출을 모두 감당하게 해 주는 구문이 무엇인지 한 문장으로 말하라.

*26.4.* 각 본체 $`t_2`에 대해 $`\Gamma_{\mathrm c}` 아래에서의 타입을 구하고, $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ t_2`가 타입을 갖는지 판정하라. (a) $`c.2.1\ c.1`. (b) $`c.2.2\ c.1`. (c) $`\lambda u{:}\mathsf{Unit}.c.2.2\ (c.2.1\ c.1)`. (d) $`\lambda u{:}\mathsf{Unit}.c.2.1\ c.1`.

*26.5.* $`\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \mathsf{let}\ \{Y,d\}=\mathit{counter}\ \mathsf{in}\ d.2.2\ (c.2.1\ d.1)`이 타입을 갖지 않음을 보여라. 평가는 막히는가?

*26.6 (바인더 이름 바꾸기).* $`\Gamma=X`에서 작업하라. (a) 어떤 $`T`에 대해 $`\Gamma\vdash\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ c.2.2\ c.1:T`인지 판정하라. 본체의 타입을 매기기 전에 실제로 쓰는 바인더와 이름을 바꾼 $`\mathit{Counter}`를 적어라. (b) $`\mathsf{let}\ \{Y,c\}=\mathit{counter}\ \mathsf{in}\ c.2.1\ c.1`에 대해서도 같이 하라. T-Unpack의 각 전제가 성립하는지 말하라.

*26.7 (두 변형).* $`\mathsf{let}\ \{X,d\}=p_{\mathsf B}\ \mathsf{in}\ (\mathsf{let}\ \{Y,c\}=p_{\mathsf N}\ \mathsf{in}\ d.2\ c.1)`을 생각하자. (a) T-Unpack′ 아래에서 타입을 갖는가? (b) 원래의 T-Unpack 아래에서 처음 실패하는 전제를 찾아라. (c) 평가는 막히는가? §26.3의 막힌 항과 비교하라.

*심화 문제.* $`\mathit{next}=\mathsf{let}\ \{X,c\}=\mathit{counter}\ \mathsf{in}\ \{{*}X,\{c.2.1\ c.1,\ c.2\}\}\ \mathsf{as}\ \mathit{Counter}`라 두자. 표현 타입 $`X`는 $`\Gamma_{\mathrm c}`에서, 결과 타입 $`\mathit{Counter}`는 빈 문맥에서 검사하면서 $`\vdash\mathit{next}:\mathit{Counter}`를 보여라. $`\mathit{next}`를 평가하고, $`\mathsf{let}\ \{X,c\}=\mathit{next}\ \mathsf{in}\ c.2.2\ c.1`이 무엇으로 평가되는지 말하라.

::::proofExercise
세 가지 계산. (1) $`\mathit{twice}`의 타입을 유도하고, 정형성 전제와 함께 T-TApp으로 Nat에서 인스턴스화한 뒤 E-TappTabs 걸음을 밟아라(예 26.5). (2) 두 정형성 전제와 함께 T-Pack으로 카운터의 타입을 매기고, $`\Gamma_{\mathrm c}` 아래에서 클라이언트 본체의 타입을 매긴 뒤 T-Unpack으로 마무리하고 E-UnpackPack 걸음을 밟아라(예 26.8). (3) 역전으로 본체 $`c.1`의 타입이 $`X`임을 보여 탈출 조건이 실패함을 보이고, 이름 바꾸기 절차를 써서 바인더 $`Y`로 반복하라(정리 26.9).

:::disclosure
증명 개요

T-Sub가 없는 구문 주도 체계에서는 각 항의 꼴마다 그 꼴의 결론을 갖는 타입 규칙이 정확히 하나이므로, 유도는 바깥에서 안쪽으로 짓고 역전으로 되읽는다. 정형성 전제는 자유 타입 변수를 살펴 해소한다. 각 계산은 타입 변수에 타입을 한 번 치환하는 것, 곧 E-TappTabs 또는 E-UnpackPack이다. 정리 26.9에서는 역전이 T-Unpack을 강제하고, 이어 T-Pack이 $`T_{12}`를 고정하며, T-Proj1과 T-Var가 본체 타입을 추상 타입으로 강제한다. 바인더 $`Y`의 경우에는 먼저 존재 타입을 $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`로 이름을 바꾼다.
:::
::::

:::disclosure
26.3(b), 26.6, 26.7 힌트

26.3(b): 이 문제는 문법이 아니라 타입에 관한 것이며, 주석 $`S`는 주어져 있다. $`k\ 0`에 대한 T-App은 $`S=\mathsf{Nat}\to S_1`을 강제하고, $`k\ \mathsf{true}`에 대한 T-App은 $`S=\mathsf{Bool}\to S_2`를 강제한다. C.5에서 타입의 같음은 구문적이다. 26.6: 먼저 $`X\notin\mathrm{dom}(\Gamma)`를 확인하라. 성립하지 않으면 새 $`Z`를 골라 바인더와 존재 타입의 이름을 함께 바꾼다. 26.7: 안쪽 본체에서는 $`X`와 $`Y`가 모두 묶여 있다. 탈출을 생각하기 전에 $`d.2`와 $`c.1`의 타입을 비교하라.
:::

# 세미나 읽기
%%%
tag := "ch26-s6"
number := false
%%%

*정의 · 10분.* 정의 26.1–26.4와 26.6. $`\mathit{twice}`를 Nat에서 인스턴스화하라. 그 적용에서 타입을 누가 고르는지, 카운터를 포장할 때 표현을 누가 고르는지 말하라. T-TApp, T-Pack, T-Unpack 각각에 대해 어떤 타입을 어떤 문맥에서 검사하는지 진술하라.

*공동 증명 · 30분.* 칠판에서 예 26.8(b)와 정리 26.9를 다룬다. 한 번 증가시키고 읽는 클라이언트의 타입을 매긴 뒤, 본체를 시작값으로 바꾸어 보라. 각 유도에서 결과 타입에 동그라미를 치고 탈출 조건을 적용하라. 이어서 세 단계 이름 바꾸기를 명시적으로 적으며 바인더 $`Y`로 정리 26.9를 다시 증명하라. 시간이 남으면 보조정리 26.10을 진술하라.

*증명 검토 · 20분.* 성공한 클라이언트의 E-UnpackPack 걸음을 "항 치환 다음 타입 치환" 순서로 재구성하고, 새 변수 조건이 쓰이는 곳을 표시하라. T-Unpack′ 반례를 토론하라. 각 변형 체계에서 어떤 전제가 이를 거부하는가? 보조정리 26.11과 정리 26.12는 독학 읽기로 지정한다.

*진행자 힌트.* 칠판에 두 열을 유지하라. 구현자가 고른 타입(Nat)과 클라이언트가 가정할 수 있는 타입($`X`)이다. 타입 적용은 호출자가 고르게 하고, 패키지는 구현자가 고르게 한다.

# 해답과 더 읽을거리
%%%
tag := "ch26-s7"
number := false
%%%

*26.1.* (a) 다섯 걸음이며, 모든 항의 타입은 Nat이다. E-TappTabs(E-App1 두 번 아래에서)로 $`(\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\lambda x{:}\mathsf{Nat}.f\ (f\ x))\ \mathit{inc}\ 0`; E-AppAbs(E-App1 아래에서)로 $`(\lambda x{:}\mathsf{Nat}.\mathit{inc}\ (\mathit{inc}\ x))\ 0`; E-AppAbs로 $`\mathit{inc}\ (\mathit{inc}\ 0)`; E-AppAbs(E-App2 아래에서)로 $`\mathit{inc}\ (\mathsf{succ}\ 0)`; E-AppAbs로 $`\mathsf{succ}\ (\mathsf{succ}\ 0)`.
(b) $`w=\{\mathit{inc},\mathit{read}\}`라 두면 일곱 걸음이다. $`v_0.2\to w`(E-Proj2, E-App1 아래의 E-PairBeta2); $`w.2\to\mathit{read}`(E-App1 아래의 E-PairBeta2); $`v_0.2\to w`(E-Proj1, E-App1, E-App2 아래의 E-PairBeta2); $`w.1\to\mathit{inc}`(E-App1, E-App2 아래의 E-PairBeta1); $`v_0.1\to 0`(E-App2 두 번 아래의 E-PairBeta1); $`\mathit{inc}\ 0\to\mathsf{succ}\ 0`(E-App2 아래의 E-AppAbs); $`\mathit{read}\ (\mathsf{succ}\ 0)\to\mathsf{succ}\ 0`(E-AppAbs).

*26.2.* $`\vdash\mathit{id}:U`이고, $`U`는 닫혀 있으므로 $`\vdash U\ \mathsf{wf}`이다. $`[X\mapsto U](X\to X)=U\to U`이므로 T-TApp으로 $`\vdash\mathit{id}\ [U]:U\to U`, T-App으로 타입 $`U`를 얻는다. 이 항은 E-TappTabs(E-App1 아래에서)로 $`(\lambda x{:}U.x)\ \mathit{id}`가 되고, E-AppAbs로 $`\mathit{id}`가 된다. $`X`를 대신하는 것은 전칭 타입 $`U`이다. 타입 인자 자체가 전칭 타입일 수 있다.

*26.3.* (a) $`k{:}\forall X.X\to X` 아래에서 T-Var, $`\vdash\mathsf{Nat}\ \mathsf{wf}`, $`\vdash\mathsf{Bool}\ \mathsf{wf}`, T-TApp으로 $`k\ [\mathsf{Nat}]:\mathsf{Nat}\to\mathsf{Nat}`과 $`k\ [\mathsf{Bool}]:\mathsf{Bool}\to\mathsf{Bool}`를 얻고, T-App, T-Pair, T-Abs로 $`(\forall X.X\to X)\to\mathsf{Nat}\times\mathsf{Bool}`을 얻는다. $`\mathit{both}\ \mathit{id}`는 $`\{0,\mathsf{true}\}`로 평가된다. (b) $`k\ 0`에 대한 T-App은 $`S=\mathsf{Nat}\to S_1`을, $`k\ \mathsf{true}`에 대한 T-App은 $`S=\mathsf{Bool}\to S_2`를 요구한다. 구문적 같음은 $`\mathsf{Nat}=\mathsf{Bool}`을 강제하는데, 이는 거짓이다. (c) 타입 추상화이다. 매개변수의 전칭 타입이 각 사용처에서 T-TApp으로 따로 인스턴스화된다.

*26.4.* (a) $`X`; 탈출 조건으로 거부된다. (b) Nat; 받아들여지며 $`0`으로 평가된다. (c) $`\mathsf{Unit}\to\mathsf{Nat}`; 받아들여지며 $`\mathsf{unit}`에 적용하면 $`\mathsf{succ}\ 0`을 준다. (d) $`\mathsf{Unit}\to X`; 탈출 조건은 모든 자유 출현을 배제하므로 거부된다.

*26.5.* 바인더 규약에 따라 안쪽 패키지 열기는 $`\mathit{Counter}`를 $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`로 이름을 바꾸므로, $`d.1:Y`이고 $`c.2.1:X\to X`이다. T-App은 $`Y=X`를 요구하는데 이는 성립하지 않는다. 평가는 막히지 않는다. 두 번의 E-UnpackPack 걸음으로 $`v_0.2.2\ (v_0.2.1\ v_0.1)`을 얻고, 이어서 $`\mathsf{succ}\ 0`에 이른다.

*26.6.* (a) 바인더 $`X\in\mathrm{dom}(\Gamma)`이므로 $`Z`로 이름을 바꾼다. 항은 $`\mathsf{let}\ \{Z,c\}=\mathit{counter}\ \mathsf{in}\ c.2.2\ c.1`이고, $`\mathit{Counter}=\{\exists Z,[X\mapsto Z]T_{\mathrm c}\}`, 본체 문맥은 $`X,Z,c{:}[X\mapsto Z]T_{\mathrm c}`(정형), 본체 타입은 Nat이며 탈출 조건이 성립한다. 타입은 Nat이다. (b) $`Y\notin\mathrm{dom}(\Gamma)`; $`\mathit{Counter}=\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`; 본체 문맥 $`X,Y,c{:}\ldots`; 본체 타입 $`Y`; 탈출 조건이 실패한다. 바깥의 $`X`는 추상 타입과 무관하다는 점에 유의하라.

*26.7.* (a)–(b) 두 변형 모두에서 본체 $`d.2\ c.1`이 T-App에서 실패한다. $`d.2:X\to X`, $`c.1:Y`, $`X\neq Y`이다. 실패 원인이 탈출 조건이 아니므로 두 답이 일치한다. (c) 이 항은 끝내 타입을 갖지 않지만, 실행하면 막힌다. 두 번의 E-UnpackPack 걸음 뒤 쌍 사영으로 $`\mathit{not}\ 0`을 얻고, E-AppAbs로 막힌 조건식을 얻는다. 여기서는 두 추상 타입의 이름이 달라 T-App이 이미 둘을 갈라놓는다. §26.3에서는 이름이 같았으므로 오직 탈출 조건만이 둘을 갈라놓을 수 있었다.

*심화 문제.* 예 26.8의 10행과 8행, 그리고 T-Pair로 $`\Gamma_{\mathrm c}\vdash\{c.2.1\ c.1,\ c.2\}:T_{\mathrm c}`를 얻는다. $`\mathit{Counter}`를 $`\{\exists Y,[X\mapsto Y]T_{\mathrm c}\}`로 이름을 바꾸면 $`[Y\mapsto X]([X\mapsto Y]T_{\mathrm c})=T_{\mathrm c}`이다. $`\Gamma_{\mathrm c}\vdash X\ \mathsf{wf}`와 $`\Gamma_{\mathrm c},Y\vdash[X\mapsto Y]T_{\mathrm c}\ \mathsf{wf}`를 갖춘 T-Pack이 패키지에 타입 $`\mathit{Counter}`를 준다. T-Unpack으로 $`\vdash\mathit{next}:\mathit{Counter}`를 얻으며, $`\mathit{Counter}`는 닫혀 있으므로 탈출 조건이 성립한다. E-UnpackPack은 표현 타입 $`X`를 Nat으로 바꾸고, 다섯 번의 E-Pack 걸음으로 $`\{{*}\mathsf{Nat},\{\mathsf{succ}\ 0,w\}\}\ \mathsf{as}\ \mathit{Counter}`를 얻는다. 이를 읽으면 $`\mathsf{succ}\ 0`이 나온다.

*더 읽을거리 · Church 인코딩.* System F는 함수만으로 불리언과 수를 정의한다(TAPL §23.4). 타입 $`\forall X.(X\to X)\to X\to X`는 수를 인코딩하며, $`\mathit{twice}`는 2이다.

*더 읽을거리 · 추론.* 완전한 System F의 타입 재구성은 결정 불가능하다. TAPL §23.6이 그 결과와 부분 추론을 개관한다. 23장이 다형성을 let으로 제한한 이유가 여기에 있다.

# 출처와 형식화
%%%
tag := "ch26-notes"
number := false
%%%

Benjamin C. Pierce, _Types and Programming Languages_ (TAPL). 전칭 타입은 System F(§23.3)를 따르며, 진행과 보존은 §23.5에 있다. 존재 타입은 §24.1을 따른다. §24.2는 레코드로 카운터를 추상 데이터 타입으로 만들지만, 이 책은 쌍을 쓴다. $`\mathit{twice}`는 §23.4에 double로 나온다. TAPL은 탈출 조건을 $`X`의 유효 범위에서 얻지만, 이 책은 이를 T-Unpack의 전제로 적고 T-TApp과 T-Pack에 명시적 정형성 전제를 더한다(C.7과 일치). [원전 절](lambda-card/index.html#lambda-sources) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

이 장을 다루는 Lean 모듈은 없다. 이 장 위에 세운 클라이언트 동치 결과는 [31장](chapter-31/index.html)에서 검사된다.

* *예 26.5.* 자체 진술. 종이 증명만([§26.1](chapter-26/index.html#ch26-s1)).
* *예 26.8.* 자체 진술. 종이 증명만([§26.2](chapter-26/index.html#ch26-s2)).
* *정리 26.9.* 자체 진술. 종이 증명만([§26.3](chapter-26/index.html#ch26-s3)).
* *보조정리 26.10.* 자체 진술. 종이 증명만([§26.3](chapter-26/index.html#ch26-s3)).
* *보조정리 26.11.* 자체 진술(TAPL §23.5 참조). 종이 증명만([§26.3](chapter-26/index.html#ch26-s3)).
* *정리 26.12.* TAPL §§23.5, 24.1의 대응 정리. 종이 증명만(경우 표는 [§26.3](chapter-26/index.html#ch26-s3), 전체 증명은 TAPL).
