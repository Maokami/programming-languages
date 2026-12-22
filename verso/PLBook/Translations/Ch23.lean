-- English SHA-256: 09f227994e9200d662563ee318c35990cb4a6c28f38ee57e491befbc3d01154b
-- Terminology SHA-256: 5e06f504058453c160bf2d0e2fa63f9c5e60de3f3269c6864593db4d3a9a8c5d
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "let 다형성" =>
%%%
tag := "ch23"
file := "chapter-23"
%%%

:::chapterGuide
*이 장에서.* `let`으로 묶은 변수에 _타입 스킴_을 주어 쓰임마다 서로 다른 인스턴스를 고를 수 있게 하고, 일반화 조건 아래에서 일반화가 건전함을 증명하며, 일반화를 알고리즘(`CT-LetGen`)으로 실행한다.

*17–22장의 한계.* 단형 `let`과 제약 타입 판단은 각 변수에 타입을 하나만 주므로, `let id = λx. x in {id 0, id true}`는 `{0, true}`로 평가되는데도 타입을 붙일 수 없다.

*이어지는 내용.* [24장](chapter-24/index.html)은 인스턴스화 대신 서브타이핑으로 타입 사이의 관계를 맺는다. [25장](chapter-25/index.html)은 가변 참조가 있으면 일반화 조건만으로는 부족함을 보이고 값 제한을 도입한다.
:::

§23.1은 합을 포함한 17–20장의 명시적 타입 언어에 단형 let을 더해 안전성을 증명한다(정리 23.3, 5행). §23.2–23.4는 별도의 주석 없는 C.5 추론 언어를 사용하며 스킴, 일반화, 새 변수로 인스턴스화하는 과정을 다룬다. 이 추론 언어에는 합, 재귀 타입, 가변 참조가 없다. 아래 다섯 결과는 모두 종이로 다루며 Lean 4 검증 항목은 없다.

*Lean 4* · 종이 증명만 (결과 5개: 정리 23.3, 보조정리 23.8, 정리 23.9, 정리 23.10, 예 23.12; [출처와 형식화](chapter-23/index.html#ch23-notes) 참조).

# 동기: 항등 함수 하나, 타입 둘
%%%
tag := "ch23-motivation"
number := false
%%%

항등 함수 $`\lambda x.x`는 타입 $`\mathsf{Nat}\to\mathsf{Nat}`도 갖고 타입 $`\mathsf{Bool}\to\mathsf{Bool}`도 갖는다([C.5](lambda-card/index.html#lambda-c5)). 프로그램

$$`\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}`

은 $`\{0,\mathsf{true}\}`로 평가된다. 그런데 문맥이 $`\mathit{id}`에 타입을 _하나만_ 준다면, 첫째 성분은 정의역을 Nat으로, 둘째 성분은 Bool로 강제하므로 이 프로그램에는 타입이 없다. 반면 치환한 프로그램 $`\{(\lambda x.x)\ 0,(\lambda x.x)\ \mathsf{true}\}`는 타입 $`\mathsf{Nat}\times\mathsf{Bool}`을 갖는다. 두 사본의 $`\lambda x.x`를 따로 타입 판단하기 때문이다. 컴파일러 엔지니어라면 이 절충을 알아볼 것이다. 인라인하면 프로그램에 타입이 붙지만 코드가 중복된다. 우리가 원하는 것은 공유 정의를 한 번만 타입 판단하면서도 두 타입에서 쓰는 것이다.

이 장은 $`\mathit{id}`에 _타입 스킴_ $`\forall X.X\to X`를 주고, 각 출현이 자기 인스턴스를 고르게 한다. 진짜 질문은 let이 _어떤_ 타입 변수를 양화해도 되느냐이다. 답 — 문맥에 자유로운 변수는 절대 안 된다 — 이 _일반화 조건_이다. §23.3은 이 조건을 빼면 타입이 붙고서 막히는 프로그램을 보이고, §23.4는 [22장](chapter-22/index.html)의 추론 알고리즘 안에서 생기는 비슷한 위험을 보인다.

# 타입 언어의 let
%%%
tag := "ch23-s1"
%%%

먼저 17–20장의 타입 언어에 단형(monomorphic) let을 더하고 안전성이 유지되는지 확인한다.

_예부터 보자._ $`\mathsf{let}\ x=\mathsf{pred}\ (\mathsf{succ}\ 0)\ \mathsf{in}\ \{x,\mathsf{iszero}\ x\}`를 생각하자. 이 항은 세 걸음 만에 값에 이른다.

1. E-PredSucc를 전제로 한 E-Let으로 $`\mathsf{let}\ x=0\ \mathsf{in}\ \{x,\mathsf{iszero}\ x\}`를 얻는다.
2. E-LetV로 $`\{0,\mathsf{iszero}\ 0\}`를 얻는다.
3. E-IszeroZero를 전제로 한 E-Pair2로 값 $`\{0,\mathsf{true}\}`를 얻는다.

오른쪽 변은 치환되기 전에 한 번만 평가된다.

*정의 23.1 (let: 구문, 평가, 단형 타입 판단).* 항 $`\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2`는 $`x`를 $`t_2` 안에서 묶고 $`t_1` 안에서는 묶지 않는다. 어떤 let 항도 값이 아니다. 평가와 타입 판단은 다음과 같다.

$$`\frac{}{\mathsf{let}\ x=v_1\ \mathsf{in}\ t_2\to[x\mapsto v_1]t_2}\;\textsf{E-LetV}\qquad\frac{t_1\to t_1'}{\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2\to\mathsf{let}\ x=t_1'\ \mathsf{in}\ t_2}\;\textsf{E-Let}`

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-Let}`

*예 23.2 (단형 let의 타입 판단).* T-Zero, T-Succ, T-Pred로 $`\vdash\mathsf{pred}\ (\mathsf{succ}\ 0):\mathsf{Nat}`를 얻는다. T-Var, T-IsZero, T-Pair로 $`x{:}\mathsf{Nat}\vdash\{x,\mathsf{iszero}\ x\}:\mathsf{Nat}\times\mathsf{Bool}`를 얻는다. T-Let으로 let 전체가 타입 $`\mathsf{Nat}\times\mathsf{Bool}`을 갖는다.

결론이 let인 규칙은 T-Let뿐이다. 따라서 _역전_이 성립한다. $`\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2`로부터 $`\Gamma\vdash t_1:T_1`이고 $`\Gamma,x{:}T_1\vdash t_2:T_2`인 어떤 $`T_1`을 얻는다. [18장](chapter-18/index.html#ch18-s3)의 약화 보조정리와 치환 보조정리(보조정리 18.9, 정리 18.11)에는 T-Let 경우가 하나 늘어나는데, 이는 T-Abs 경우와 똑같이 처리한다. 람다 추상이 매개변수를 묶듯 let도 $`x`를 $`t_2` 안에서 묶기 때문이다.

*정리 23.3 (안전성 표의 5행).* let을 더한 타입 언어에서 C.8의 안전성 표에 다음 행이 더해진다.

* _정준형._ 새 경우가 없다. 어떤 값도 let 항이 아니다.
* _진행._ 모든 $`t,T`에 대해, $`\vdash t:T`의 유도가 T-Let으로 끝나면 $`t`는 E-Let 또는 E-LetV로 한 걸음 간다.
* _보존._ 모든 $`\Gamma,t,t',T`에 대해, $`\Gamma\vdash t:T`이고 E-LetV 또는 E-Let으로 $`t\to t'`이면 $`\Gamma\vdash t':T`이다.

*증명 전략.* 진행은 [19장, 정리 19.8](chapter-19/index.html#ch19-s3)처럼 타입 유도에 대한 귀납으로 증명하며, 새 경우인 T-Let만 보인다. 보존은 평가 유도에 대한 귀납으로 증명한다. 이때 $`\Gamma`와 $`T`를 귀납 성질 _안에서_ 양화해 두어야, E-Let 전제에 대한 귀납가정을 역전으로 얻은 타입 $`T_1`에서 쓸 수 있다. E-LetV에는 치환 보조정리([18장, 정리 18.11](chapter-18/index.html#ch18-s3))가 필요하다.

*증명.* 진행. $`D:\Gamma\vdash t:T`에 대해 다음 성질을 두자.

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\ \text{is a value}\ \lor\ \exists t',\ t\to t'\bigr).`

1. $`D`가 T-Let으로 끝나고 $`\Gamma=\varnothing`이라 하자. 그러면 $`t=\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2`이고 전제 $`D_1:\ \vdash t_1:T_1`가 있다.
2. $`D_1`의 문맥은 비어 있으므로 귀납가정 $`P(D_1)`에서 $`t_1`은 값이거나 $`\exists t_1',\ t_1\to t_1'`이다. ($`t_2`에 관한 전제의 귀납가정은 쓰지 않는다. 그 문맥 $`x{:}T_1`은 비어 있지 않다.)
3. $`t_1\to t_1'`이면 E-Let으로 $`t\to\mathsf{let}\ x=t_1'\ \mathsf{in}\ t_2`이다.
4. $`t_1=v_1`이 값이면 E-LetV로 $`t\to[x\mapsto v_1]t_2`이다. E-LetV는 모든 값을 받아들이므로 정준형 보조정리가 필요 없다.

보존. $`E:t\to t'`에 대해 다음 성질을 두자.

$$`Q(E)\coloneqq\forall\Gamma\ \forall T,\ (\Gamma\vdash t:T)\Rightarrow(\Gamma\vdash t':T).`

5. E-LetV 경우: $`t=\mathsf{let}\ x=v_1\ \mathsf{in}\ t_2`, $`t'=[x\mapsto v_1]t_2`. 역전으로 $`\Gamma\vdash v_1:T_1`과 $`\Gamma,x{:}T_1\vdash t_2:T`를 얻고, 치환 보조정리(정리 18.11)로 $`\Gamma\vdash[x\mapsto v_1]t_2:T`를 얻는다.
6. 전제가 $`E_1:t_1\to t_1'`인 E-Let 경우. 역전으로 $`\Gamma\vdash t_1:T_1`과 $`\Gamma,x{:}T_1\vdash t_2:T`를 얻는다. 귀납가정 $`Q(E_1)`을 $`\Gamma`와 $`T_1`에서 쓰면 $`\Gamma\vdash t_1':T_1`이고, T-Let으로 $`\Gamma\vdash\mathsf{let}\ x=t_1'\ \mathsf{in}\ t_2:T`를 얻는다. $`\square`

5행은 값을 더하지 않으므로 1–4행의 정준형 보조정리에는 새 경우가 생기지 않는다.

# 타입 스킴과 두 인스턴스
%%%
tag := "ch23-s2"
%%%

이제부터는 C.5의 _추론 형식_에서 작업한다. 주석 없는 람다 추상 $`\lambda x.t`를 쓰고, 타입 규칙은 C.2–C.4의 규칙에 아래의 T-VarInst와 T-LetGen을 더한 것이다.

_T-Let이 실패하는 이유._ $`\Gamma=\mathit{id}{:}T_1`이라 하고 $`\Gamma\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:S`라 가정하자. T-Pair를 역전하고 이어서 T-App을 역전하면 $`\Gamma\vdash0:U_1`과 함께 $`\Gamma\vdash\mathit{id}:U_1\to S_1`을, $`\Gamma\vdash\mathsf{true}:U_2`와 함께 $`\Gamma\vdash\mathit{id}:U_2\to S_2`를 얻는다. T-Zero와 T-True가 $`U_1=\mathsf{Nat}`, $`U_2=\mathsf{Bool}`을 강제한다. $`\Gamma` 아래에서 $`\mathit{id}`의 타입은 $`T_1` 하나뿐이므로 $`\mathsf{Nat}\to S_1=T_1=\mathsf{Bool}\to S_2`이어야 하는데, 이는 불가능하다. β-레덱스 $`(\lambda\mathit{id}.\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\})\ (\lambda x.x)`도 같은 방식으로 실패한다. T-Abs 역시 매개변수에 타입을 하나만 주기 때문이다.

*정의 23.4 (타입 스킴, 인스턴스, 자유 변수).* _타입 스킴_은 $`n\ge 0`인 $`\forall X_1\ldots X_n.T`이다. $`X_1,\ldots,X_n`을 그 _양화 변수_라 한다. 스킴의 _인스턴스_는 어떤 타입 $`[X_1\mapsto S_1,\ldots,X_n\mapsto S_n]T`이다. 스킴의 자유 변수는 $`\mathrm{FV}(\forall X_1\ldots X_n.T)=\mathrm{FV}(T)\setminus\{X_1,\ldots,X_n\}`이다. 추론 형식에서 문맥은 각 변수를 스킴에 묶고, $`\mathrm{FV}(\Gamma)`는 그 스킴들의 자유 변수의 합집합이다. $`n=0`인 스킴은 그냥 타입이며, 람다 추상은 매개변수를 이런 스킴에 묶는다. 양화 변수의 이름만 다른 스킴은 같은 것으로 본다([C.1](lambda-card/index.html#lambda-c1)에서 알파 동치인 항을 같게 보듯이).

예를 들어 $`\forall X.X\to X`의 인스턴스에는 $`\mathsf{Nat}\to\mathsf{Nat}`, $`\mathsf{Bool}\to\mathsf{Bool}`, $`(Y\to Y)\to(Y\to Y)`가 있다. $`\forall X.X\to X\times Y`의 인스턴스에는 $`\mathsf{Nat}\to\mathsf{Nat}\times Y`와 $`\mathsf{Bool}\to\mathsf{Bool}\times Y`가 있다. 한 인스턴스 안에서 $`X`의 모든 출현은 같은 타입을 받고, $`Y`는 결코 바뀌지 않는다. 여기서 $`\mathrm{FV}=\{Y\}`이다.

*정의 23.5 (T-VarInst와 T-LetGen).* 추론 형식에서 다음 두 규칙이 T-Var와 T-Let을 대신한다($`n=0`이면 둘은 원래 규칙과 일치한다).

$$`\frac{x{:}\forall X_1\ldots X_n.T\in\Gamma}{\Gamma\vdash x:[X_1\mapsto T_1,\ldots,X_n\mapsto T_n]T}\;\textsf{T-VarInst}`

$$`\frac{\Gamma\vdash t_1:T_1\quad\Gamma,x{:}\forall X_1\ldots X_n.T_1\vdash t_2:T_2\quad\{X_1,\ldots,X_n\}\cap\mathrm{FV}(\Gamma)=\varnothing}{\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-LetGen}`

T-LetGen은 _일반화_(generalization)를 수행하며, 셋째 전제가 _일반화 조건_(generalization condition)이다. _let 다형성_(let-polymorphism)은 이렇게 해서 let으로 묶은 변수를 여러 인스턴스에서 쓸 수 있게 된 능력을 말한다. 변수를 타입 판단하는 규칙은 T-VarInst뿐이고 let을 타입 판단하는 규칙은 T-LetGen뿐이므로, 둘 다 역전할 수 있다.

*예 23.6 (다형 항등 함수).* $`\vdash\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}`임을 보이자. $`\Gamma_1=\mathit{id}{:}\forall X.X\to X`라 쓴다.

1. 오른쪽 변: T-VarInst($`n=0`)로 $`x{:}X\vdash x:X`, T-Abs로 $`\vdash\lambda x.x:X\to X`를 얻는다.
2. 조건: $`\{X\}\cap\mathrm{FV}(\varnothing)=\varnothing`이므로 $`X`를 양화해도 된다.
3. $`X\mapsto\mathsf{Nat}`인 T-VarInst, T-Zero, T-App: $`\Gamma_1\vdash\mathit{id}\ 0:\mathsf{Nat}`.
4. $`X\mapsto\mathsf{Bool}`인 T-VarInst, T-True, T-App: $`\Gamma_1\vdash\mathit{id}\ \mathsf{true}:\mathsf{Bool}`.
5. T-Pair로 $`\Gamma_1\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}`를 얻는다.
6. 전제 1, 5, 2로 T-LetGen을 적용한다.

$$`\frac{\vdash\lambda x.x:X\to X\qquad\Gamma_1\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}\qquad\{X\}\cap\mathrm{FV}(\varnothing)=\varnothing}{\vdash\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:\mathsf{Nat}\times\mathsf{Bool}}\;\textsf{T-LetGen}`

3단계와 4단계는 인스턴스를 서로 독립적으로 고른다. 두 인스턴스는 빈 문맥에서 $`\lambda x.x` 자신의 타입이기도 하다. 정리 23.9는 일반화 조건이 성립할 때마다 이 사실이 성립함을 증명한다.

:::table +header
*
  * let의 규칙
  * $`t_2` 안에서 $`x`의 타입
  * $`t_1`을 타입 판단하는 횟수
  * 항등 함수 예를 받아들이는가?
  * 측면 조건
*
  * T-Let (단형, 정의 23.1)
  * 타입 하나 $`T_1`
  * 한 번
  * 아니다
  * 없음
*
  * T-LetGen (정의 23.5)
  * 스킴 $`\forall\vec X.T_1`; 쓰임마다 새 인스턴스
  * 한 번
  * 그렇다
  * $`\vec X\cap\mathrm{FV}(\Gamma)=\varnothing`
*
  * T-LetPoly (TAPL §22.7, 치환 뒤 타입 판단)
  * 판단하지 않음; $`[x\mapsto t_1]t_2`를 판단
  * $`x`의 출현마다 한 번 (그리고 한 번 더)
  * 그렇다
  * 없음
:::

# 일반화 조건
%%%
tag := "ch23-s3"
%%%

두 유도를 비교하자. 빈 문맥에서 $`\vdash\lambda x.x:X\to X`이고, $`X`를 모든 곳에서 Bool로 바꾸면 $`\vdash\lambda x.x:\mathsf{Bool}\to\mathsf{Bool}`을 얻는다. 문맥 $`y{:}Y`에서는 T-VarInst로 $`y{:}Y\vdash y:Y`를 얻는다. 그런데 타입에서만 $`Y`를 Bool로 바꾼 $`y{:}Y\vdash y:\mathsf{Bool}`은 유도할 수 없다. 변수를 위한 규칙은 T-VarInst뿐이고 스킴 $`Y`의 인스턴스는 $`Y`뿐이기 때문이다. 문맥에 자유로운 타입 변수는 _하나의_ 타입, 곧 $`y`가 담을 값의 타입을 나타낸다.

아래 정리 23.9는 타입에서만 변수를 바꾸는 일이 언제나 안전한 경우를 말한다. 그 변수가 문맥에 자유롭지 않을 때이다. 문맥에 자유로운 변수에는 그런 보장이 없다. 그것을 바꾸면 $`y`의 경우처럼 유도할 수 없는 판단이 나올 수도 있고, 우연히 잘될 수도 있다. 예컨대 $`y{:}Y\vdash\lambda x.x:Y\to Y`는 $`y{:}Y\vdash\lambda x.x:\mathsf{Bool}\to\mathsf{Bool}`로 바꿔도 여전히 유도할 수 있다. 이 정리는 충분조건이지 필요충분 특성화가 아니다.

*정의 23.7 (스킴과 문맥 위의 타입 치환).* $`Z\notin\mathrm{dom}(\sigma)`이고 $`W\in\mathrm{dom}(\sigma)`인 어떤 $`\sigma W`에도 $`Z`가 나타나지 않으면, 타입 치환 $`\sigma`가 $`Z`를 _피한다_고 한다. $`\sigma`를 스킴에 적용할 때는 먼저 그 양화 변수를 $`\sigma`가 피하는 변수로 이름을 바꾸고, 그다음 $`\sigma(\forall X_1\ldots X_n.T)=\forall X_1\ldots X_n.\sigma T`로 정한다. 예: $`[Y\mapsto X](\forall X.X\to Y)=\forall Z.Z\to X`. [14장](chapter-14/index.html)에서처럼 이름 바꾸기가 포획을 막는다. $`\sigma\Gamma`는 각 스킴에 $`\sigma`를 적용한 것이다.

_사실._ $`\mathrm{dom}(\sigma)`의 어떤 변수도 $`\Gamma`에 자유롭지 않으면 $`\sigma\Gamma=\Gamma`이다. 실제로 이름을 바꾼 뒤 $`\sigma`는 스킴 $`\forall Y_1\ldots Y_m.U`에 $`U`에서와 똑같이 작용한다. $`U`에 나타나는 $`\mathrm{dom}(\sigma)`의 변수는 어떤 $`Y_j`이거나($`\sigma`가 피하는 변수) $`\Gamma`에 자유로운 변수이어야 하므로, $`\sigma U=U`이다.

*보조정리 23.8 (타입 치환 아래의 타입 판단).* 모든 문맥 $`\Gamma`, 항 $`t`, 타입 $`T`, 타입 치환 $`\sigma`에 대해, $`\Gamma\vdash t:T`이면 $`\sigma\Gamma\vdash t:\sigma T`이다.

*증명 전략.* 타입 유도 $`D`에 대한 귀납이다. [3장](chapter-03/index.html)에서 최종 상태를 그랬듯, 치환은 귀납 성질 _안에서_ 양화해야 한다. T-LetGen의 첫째 전제에서는 치환 $`\sigma`를 그대로 쓰면 바인더 이름이 맞지 않는다. 이름을 바꾼 치환 $`\sigma\circ\rho`에 귀납가정을 적용한다. 일반화 조건은 정확히 한 번, 이름 바꾸기 $`\rho`가 $`\Gamma`를 바꾸지 않음을 보일 때 쓴다.

*증명.* $`D:\Gamma\vdash t:T`에 대해 $`P(D)\coloneqq\forall\sigma,\ \sigma\Gamma\vdash t:\sigma T`라 하자.

1. _T-VarInst._ $`t=x`, $`x{:}\forall X_1\ldots X_n.U\in\Gamma`, $`T=[X_i\mapsto S_i]U`. $`\sigma`가 $`X_i`를 피하도록 이름을 바꾸면 $`x{:}\forall X_1\ldots X_n.\sigma U\in\sigma\Gamma`이다. $`\sigma S_1,\ldots,\sigma S_n`으로 T-VarInst를 적용하면 $`\sigma\Gamma\vdash x:[X_i\mapsto\sigma S_i](\sigma U)`이다. 이것은 $`\sigma T`와 같다. $`X_i`의 출현에서는 양쪽 모두 $`\sigma S_i`를 준다($`\sigma X_i=X_i`이므로). 다른 변수 $`W`에서는 양쪽 모두 $`\sigma W`를 준다(여기에는 $`X_i`가 없다).
2. _T-Abs._ $`t=\lambda x.t_2`, $`T=T_1\to T_2`, 전제 $`D_2:\Gamma,x{:}T_1\vdash t_2:T_2`. 귀납가정 $`P(D_2)`를 $`\sigma`에서 쓰면 $`\sigma\Gamma,x{:}\sigma T_1\vdash t_2:\sigma T_2`이고, T-Abs로 $`\sigma\Gamma\vdash t:\sigma T_1\to\sigma T_2=\sigma T`를 얻는다.
3. _T-LetGen._ 전제는 $`D_1:\Gamma\vdash t_1:T_1`, $`D_2:\Gamma,x{:}\forall X_1\ldots X_n.T_1\vdash t_2:T`, $`\{X_i\}\cap\mathrm{FV}(\Gamma)=\varnothing`이다. $`\sigma`가 피하고 $`\Gamma`에도 $`T_1`에도 나타나지 않는 서로 다른 $`Y_1,\ldots,Y_n`을 고르고, $`\rho=[X_i\mapsto Y_i]`라 하자.
   1. 조건에 의해 $`\rho\Gamma=\Gamma`이다(사실). 귀납가정 $`P(D_1)`을 $`\sigma\circ\rho`에서 쓰면 $`\sigma\Gamma\vdash t_1:\sigma(\rho T_1)`이다.
   2. $`\forall X_1\ldots X_n.T_1=\forall Y_1\ldots Y_n.\rho T_1`이고, $`\sigma`는 이것을 $`\forall Y_1\ldots Y_n.\sigma(\rho T_1)`로 보낸다. 귀납가정 $`P(D_2)`를 $`\sigma`에서 쓰면 $`\sigma\Gamma,x{:}\forall Y_1\ldots Y_n.\sigma(\rho T_1)\vdash t_2:\sigma T`이다.
   3. 어떤 $`Y_i`도 $`\sigma\Gamma`에 자유롭지 않다. $`Y_i`는 $`\Gamma`에 나타나지 않고 $`\sigma`도 그것을 들여오지 않는다.
   4. 3.1–3.3으로 T-LetGen을 적용하면 $`\sigma\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:\sigma T`이다.
4. _나머지 규칙._ $`\sigma`는 Bool, Nat, Unit을 고정하고 $`\to`, $`\times`와 교환하므로, $`\sigma`에서의 귀납가정들에 같은 규칙을 적용하면 된다. 예컨대 T-App에서는 $`\sigma\Gamma\vdash t_1:\sigma T_{11}\to\sigma T_{12}`와 $`\sigma\Gamma\vdash t_2:\sigma T_{11}`로부터 $`\sigma\Gamma\vdash t_1\ t_2:\sigma T_{12}`를 얻는다. $`\square`

*정리 23.9 (일반화).* 모든 $`\Gamma`, $`t`, $`T`와 타입 변수 $`X_1,\ldots,X_n`에 대해, $`\Gamma\vdash t:T`이고 $`\{X_1,\ldots,X_n\}\cap\mathrm{FV}(\Gamma)=\varnothing`이면, 모든 타입 $`S_1,\ldots,S_n`에 대해 $`\Gamma\vdash t:[X_1\mapsto S_1,\ldots,X_n\mapsto S_n]T`이다.

*증명 전략.* 보조정리 23.8을 따름정리처럼 바로 적용한다. 조건이 문맥을 변하지 않게 만든다.

*증명.*

1. $`\sigma=[X_i\mapsto S_i]`라 하자. $`\mathrm{dom}(\sigma)`의 어떤 변수도 $`\Gamma`에 자유롭지 않으므로 $`\sigma\Gamma=\Gamma`이다(정의 23.7 뒤의 사실).
2. 보조정리 23.8로 $`\sigma\Gamma\vdash t:\sigma T`, 곧 $`\Gamma\vdash t:[X_i\mapsto S_i]T`를 얻는다. $`\square`

따라서 T-LetGen으로 만든 스킴의 모든 인스턴스는 같은 문맥에서 $`t_1`의 타입이다. 평가에 필요한 것이 바로 이것이다. E-LetV는 $`x`의 각 출현을 $`v_1`로 바꾸고, T-VarInst는 각 출현을 어떤 인스턴스 $`S`로 타입 판단했다. 정리 23.9로 $`\Gamma\vdash v_1:S`를 얻는다. 이렇게 얻는 _스킴 치환 보조정리_ — $`\Gamma,x{:}\forall\vec X.T_1\vdash t_2:T_2`, $`\Gamma\vdash v_1:T_1`, $`\vec X\cap\mathrm{FV}(\Gamma)=\varnothing`이면 $`\Gamma\vdash[x\mapsto v_1]t_2:T_2` — 는 $`t_2`의 유도에 대한 귀납으로 증명하며, $`x`의 각 출현에서 정리 23.9를, 그리고 추론 형식의 약화를 쓴다. 그 T-LetGen 경우는 보조정리 23.8로 양화 변수의 이름을 바꾼다. 이 보조정리가 추론 형식에서 보존의 E-LetV 경우를 채운다(연습문제 23.5).

*정리 23.10 (조건은 필요하다).* $`\textsf{T-LetGen}^{-}`를 셋째 전제를 뺀 T-LetGen이라 하고, 다음 항을 두자.

$$`u=\mathsf{let}\ f=\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k)\ \mathsf{in}\ \mathsf{if}\ f\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}.`

$`\textsf{T-LetGen}^{-}`를 쓰면 $`\vdash u:\mathsf{Bool}`이다. 그러나 $`u\to^*\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`이고 이 항은 막힌 항이다. T-LetGen을 쓰면 $`u`에는 타입이 없다.

함수 $`\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k)`는 $`\lambda x.x`처럼 인자를 그대로 돌려준다. 평가는 결코 $`0`을 불리언으로 바꾸지 않는다. 잘못되는 곳은 _타입 판단_이다. 약화된 규칙은 증명이 이 함수에 스킴 $`\forall Y\,Z.Y\to Z`를 주도록 허용하고, 그 인스턴스 $`\mathsf{Nat}\to\mathsf{Bool}`은 $`0`에 적용하면 불리언이 나온다고 주장한다.

*증명 전략.* 유도를 명시적으로 세워 단 하나의 불법 일반화가 어디인지 짚고, 이어서 평가한다. 마지막 주장에는 올바른 조건을 써서 안쪽 함수의 모든 타입이 $`S\to S` 꼴임을 보인다.

*증명.* $`\Gamma_2=y{:}Y`, $`\Gamma_3=y{:}Y,k{:}\forall Y.Y`, $`\Gamma_4=f{:}\forall Y\,Z.Y\to Z`라 쓰자. $`\Gamma_3`에서 양화사 $`\forall Y`의 범위는 $`k`의 스킴뿐이다. $`y{:}Y`의 $`Y`는 여전히 자유로우므로 $`\mathrm{FV}(\Gamma_3)=\{Y\}`이다.

1. T-VarInst($`n=0`)로 $`\Gamma_2\vdash y:Y`를 얻는다.
2. 안쪽 let에서 $`Y`를 양화해 $`k{:}\forall Y.Y`로 둔다. T-LetGen이라면 $`\{Y\}\cap\mathrm{FV}(\Gamma_2)=\varnothing`을 요구하지만 $`\mathrm{FV}(\Gamma_2)=\{Y\}`이다. 전제가 성립하지 않는데 $`\textsf{T-LetGen}^{-}`는 이를 검사하지 않는다. 오류: 2단계는 오른쪽 변 $`y`가 문맥과 공유하는 변수를 양화했다.
3. $`Y\mapsto Z`인 T-VarInst: $`\Gamma_3\vdash k:Z`.
4. 1과 3에 $`\textsf{T-LetGen}^{-}`: $`\Gamma_2\vdash\mathsf{let}\ k=y\ \mathsf{in}\ k:Z`. T-Abs: $`\vdash\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k):Y\to Z`.
5. 바깥 문맥은 비어 있으므로 $`Y,Z`를 양화하는 것은 합법이다: $`f{:}\forall Y\,Z.Y\to Z`. $`Y\mapsto\mathsf{Nat},Z\mapsto\mathsf{Bool}`인 T-VarInst, 이어서 T-Zero, T-App, T-True, T-False, T-If: $`\Gamma_4\vdash\mathsf{if}\ f\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}:\mathsf{Bool}`. T-LetGen: $`\vdash u:\mathsf{Bool}`.
6. 평가: E-LetV로 $`\mathsf{if}\ (\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k))\ 0\ \mathsf{then}\ldots`, E-AppAbs를 전제로 한 E-If로 $`\mathsf{if}\ (\mathsf{let}\ k=0\ \mathsf{in}\ k)\ \mathsf{then}\ldots`, E-LetV를 전제로 한 E-If로 $`\mathsf{if}\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`를 얻는다.
7. 이 항은 막힌 항이다(C.2). 값이 아니고, 가드가 값이므로 E-If는 적용되지 않으며, $`0`은 $`\mathsf{true}`도 $`\mathsf{false}`도 아니다.
8. 조건이 있으면 안쪽 let은 $`y`의 타입 $`S`에 나타나지 않는 변수만 양화할 수 있다. 그러면 $`k`의 스킴의 모든 인스턴스는 $`S`이므로 안쪽 함수의 모든 타입은 $`S\to S` 꼴이다. 따라서 $`f\ 0`에서 쓰는 $`f`의 인스턴스는 $`\mathsf{Nat}\to\mathsf{Nat}`이고, 가드의 타입은 Nat이 되어 T-If가 실패한다. 그러므로 $`u`에는 타입이 없다. $`\square`

규칙을 어기는 곳은 2단계뿐이다. 5단계는 애초에 유도되어서는 안 되었던 타입을 합법적으로 일반화할 뿐이다. $`\textsf{T-LetGen}^{-}` 아래에서는 두 사실이 나란히 성립한다. 4단계는 $`\vdash\lambda y.(\mathsf{let}\ k=y\ \mathsf{in}\ k):Y\to Z`를 주는데, 이 함수는 타입 $`\mathsf{Nat}\to\mathsf{Bool}`을 갖지 않는다. 둘째 사실은 T-Abs를 역전해 보인다. 그런 유도는 T-Abs로 끝나야 하고 그 전제는 $`y{:}\mathsf{Nat}\vdash\mathsf{let}\ k=y\ \mathsf{in}\ k:\mathsf{Bool}`인데, 연습문제 23.4가 이것이 유도 불가능함을 보인다. $`\mathsf{Nat}\to\mathsf{Bool}`은 $`Y\to Z`의 인스턴스이고 빈 문맥에는 자유 변수가 없으므로, 2단계를 허용하는 순간 정리 23.9가 무너진다.

# 추론에서의 일반화
%%%
tag := "ch23-s4"
%%%

_목표._ T-LetGen을 알고리즘으로 실행한다. [22장](chapter-22/index.html)의 판단 꼴 $`\Gamma\vdash t:S\mid_{\mathcal X}C`로 let의 타입, 새 변수, 제약을 손으로 계산한다.

22장에서는 let을 단형으로 타입 판단했으므로, 제약 타입 판단은 모든 등식을 모아 마지막에 한 번 풀었다. $`x`의 타입이 하나라면, 그 해를 아직 알든 모르든 같은 타입이다. 일반화는 이 미루기를 깨뜨린다. T-LetGen은 어떤 변수를 양화할지 _let에서_ 결정해야 하고, 조건은 어떤 변수가 문맥에 자유로운지를 묻는다. 단일화 전에는 문맥이 해가 $`X\to Z`인 변수 $`F`를 언급할 수 있다. 문맥에 없는 듯한 변수도 풀리지 않은 등식으로 문맥에 묶여 있을 수 있다. 그래서 CT-LetGen은 먼저 풀고, 풀린 문맥에 대해 일반화한 다음 넘어간다.

let이 본체의 제약만 돌려주면 바깥 적용에서 어떤 정보를 잃을까? 제약 $`C_1`에 바깥 매개변수의 타입을 결정하는 식이 들어 있을 수 있다. 먼저 제약 $`C_1`을 풀고 해결된 문맥 $`\sigma\Gamma`에 자유롭게 나타나지 않는 변수만 일반화한다. 바깥 적용에서도 같은 식을 만족하도록 본체의 제약과 함께 $`C_1`도 돌려준다.

*정의 23.11 (CT-VarInst와 CT-LetGen).* CT-VarInst는 $`x{:}\forall Y_1\ldots Y_n.S`의 출현을 새 변수 $`Y_i'`로 $`[Y_i\mapsto Y_i']S\mid_{\{Y_1',\ldots,Y_n'\}}\varnothing`라고 타입 판단한다. CT-LetGen은 $`\Gamma` 아래에서 $`\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2`를 네 단계와 하나의 결론으로 타입 판단한다.

1. $`\Gamma\vdash t_1:S_1\mid_{\mathcal X_1}C_1`을 계산한다.
2. $`\sigma=\mathrm{unify}(C_1)`을 계산한다. 단일화가 실패하면 그 let에는 제약 타입 판단이 없다. [22장, 정리 22.8](chapter-22/index.html#ch22-s3)에 따르면, 단일화는 $`C_1`에 단일화자가 없을 때, 그리고 오직 그때에만 실패하고, 그렇지 않으면 $`\sigma`는 주 단일화자이다.
3. $`\{Y_1,\ldots,Y_n\}=\mathrm{FV}(\sigma S_1)\setminus\mathrm{FV}(\sigma\Gamma)`를 양화한다.
4. $`\sigma\Gamma,\ x{:}\forall Y_1\ldots Y_n.\sigma S_1\vdash t_2:S_2\mid_{\mathcal X_2}C_2`를 계산한다.
5. $`\Gamma\vdash\mathsf{let}\ x=t_1\ \mathsf{in}\ t_2:S_2\mid_{\mathcal X_1\cup\mathcal X_2}C_1\cup C_2`라고 결론짓는다.

새 변수 조건은 22장의 것과 같다. $`\mathcal X_1\cap\mathcal X_2=\varnothing`이고, 각 $`\mathcal X_i`는 $`\Gamma`의 변수와 서로소이다(그리고 $`\mathcal X_2`는 $`\sigma`의 변수와도 서로소이다). 3단계는 풀린 문맥에 대해 검사하는 일반화 조건이다.

_이 형식으로 본 항등 함수 예._ 1단계: $`\vdash\lambda x.x:X\to X\mid_{\{X\}}\varnothing`. 2단계: $`\sigma=[\,]`. 3단계는 $`\{X\}`를 양화한다. 4단계: CT-VarInst가 두 출현에 $`Y_1\to Y_1`과 $`Y_2\to Y_2`를 주므로

$$`\mathit{id}{:}\forall X.X\to X\vdash\{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}:Z_1\times Z_2\mid_{\{Y_1,Z_1,Y_2,Z_2\}}\{Y_1\to Y_1=\mathsf{Nat}\to Z_1,\ Y_2\to Y_2=\mathsf{Bool}\to Z_2\}.`

5단계는 이 타입과 제약 집합을 유지한다(여기서 $`C_1=\varnothing`). 단일화로 $`Y_1=Z_1=\mathsf{Nat}`, $`Y_2=Z_2=\mathsf{Bool}`이 되어 주 타입 $`\mathsf{Nat}\times\mathsf{Bool}`을 얻는다.

_왜 풀린 문맥인가._ $`\lambda f.\mathsf{let}\ h=\lambda x.f\ x\ \mathsf{in}\ \{h\ 0,h\ \mathsf{true}\}`를 생각하자. CT-AbsInf가 $`f`에 새 변수 $`F`를 준다. 1단계: $`f{:}F\vdash\lambda x.f\ x:X\to Z\mid_{\{X,Z\}}\{F=X\to Z\}`. 2단계: $`\sigma=[F\mapsto X\to Z]`이므로 $`\sigma\Gamma=f{:}X\to Z`. 3단계는 $`\{X,Z\}\setminus\{X,Z\}=\varnothing`을 양화한다. 그러면 본체가 $`X=\mathsf{Nat}`과 $`X=\mathsf{Bool}`을 요구하여 단일화자가 없다. $`h`가 두 인자를 같은 함수 $`f`에 넘기므로 이것이 옳다. 3단계가 $`\Gamma`를 썼다면 $`\{X,Z\}\setminus\{F\}=\{X,Z\}`를 양화하여 이 항에 타입이 붙고, 이것을 $`\lambda n.\mathsf{iszero}\ n`에 적용한 항에도 타입이 붙는다. 그런데 그 항은 막힌 쌍 $`\{\mathsf{true},\mathsf{iszero}\ \mathsf{true}\}`에 이른다.

*예 23.12 ($`C_1`을 버리면 타입이 맞지 않는 항을 받아들인다).* 3단계에서 이미 그 해를 썼는데 왜 5단계가 $`C_1`을 유지해야 하는가? 다음 항을 보자.

$$`w=(\lambda f.\mathsf{let}\ h=\lambda x.f\ x\ \mathsf{in}\ h\ 0)\ \mathsf{true}.`

_진술한 대로의 5단계._ 람다 추상 안에서 1–3단계는 위와 같고 $`h{:}X\to Z`이다(아무것도 양화되지 않는다). 4단계: CT-App이 $`h\ 0:W\mid\{X\to Z=\mathsf{Nat}\to W\}`를 준다. let은 제약 $`C_1\cup C_2=\{F=X\to Z,\ X\to Z=\mathsf{Nat}\to W\}`와 함께 $`W`를, 람다 추상은 $`F\to W`를 받고, 바깥 적용이 $`F\to W=\mathsf{Bool}\to R`를 더한다. 단일화는 $`F=X\to Z`와 $`F=\mathsf{Bool}`을 끌어내어 충돌한다. $`w`는 거부된다.

_5단계에서 $`C_1`을 버리면._ 제약은 $`\{X\to Z=\mathsf{Nat}\to W,\ F\to W=\mathsf{Bool}\to R\}`이고 $`X=\mathsf{Nat}`, $`F=\mathsf{Bool}`, $`Z=W=R`로 풀린다. $`w`는 타입 $`R`로 받아들여진다. 그러나 선언적 규칙 아래에서 $`w`에는 타입이 없다. T-App과 T-Abs를 역전하면 $`f`는 타입 Bool을 가져야 하고, $`f{:}\mathsf{Bool}` 아래에서 람다 추상 $`\lambda x.f\ x`에는 타입이 없으므로 T-LetGen에 첫째 전제가 없다. 게다가 막힌다. E-AppAbs로 $`\mathsf{let}\ h=\lambda x.\mathsf{true}\ x\ \mathsf{in}\ h\ 0`, E-LetV로 $`(\lambda x.\mathsf{true}\ x)\ 0`, E-AppAbs로 $`\mathsf{true}\ 0`을 얻는데, 이것은 막힌 항이다. 3단계는 양화를 결정하는 데만 $`\sigma`를 썼다. 등식 $`F=X\to Z`는 여전히 let _바깥_에서 묶인 $`f`를 제약하며, 항 전체가 이를 지켜야 한다.

:::table +header
*
  * 측면
  * 선언적 (T-VarInst / T-LetGen)
  * 알고리즘적 (CT-VarInst / CT-LetGen)
*
  * 인스턴스 선택
  * 유도 안에서 추측한다
  * 새 변수로 두고 나중에 단일화가 정한다
*
  * 일반화 조건
  * $`\vec X\cap\mathrm{FV}(\Gamma)=\varnothing`
  * $`C_1`을 푼 뒤 $`\mathrm{FV}(\sigma S_1)\setminus\mathrm{FV}(\sigma\Gamma)`
*
  * 조건을 잘못 읽었을 때의 실패
  * 정리 23.10 (막힌 항에 타입이 붙음)
  * 예 23.12 / $`\Gamma` 대 $`\sigma\Gamma`
:::

# 범위, 반례, 다리
%%%
tag := "ch23-scope"
%%%

이 장이 말하지 _않는_ 것. (1) 정리 23.9는 충분조건이지 필요조건이 아니다. 문맥의 자유 변수를 치환해도 여전히 유도 가능한 판단이 나오는 경우가 있다(§23.3). (2) T-LetGen에 대한 CT-LetGen의 완전성이나 Damas와 Milner의 주 스킴 정리는 증명하지 않았다. 이들은 출처로만 언급한다. (3) 람다로 묶은 변수는 여전히 단형이다. $`\lambda x.x\ x`에는 타입이 없다(연습문제 23.3). 이 항에 타입을 주려면 [26장](chapter-26/index.html)의 명시적 다형성이 필요하다. (4) 안전성 논증은 일반화 조건이 _충분하다_는 데 기대고 있다. 여기의 순수 언어에서는 그렇지만, 효과가 있으면 그렇지 않다.

_다리._ 하나의 바인딩에 여러 타입이라는 생각은 두 방향으로 확장된다. [24장](chapter-24/index.html)은 _서브타이핑_ $`S<:T`와 포섭으로 한 값이 여러 타입에 속하게 하며, 거기서는 인스턴스화 대신 변성이 핵심 질문이 된다. [25장](chapter-25/index.html)은 가변 참조를 더한다. $`\mathsf{let}\ r=\mathsf{ref}\ (\lambda x.x)\ \mathsf{in}\ldots`에서 $`r`의 타입을 일반화하면, 일반화 조건이 성립하는데도 한 쓰임은 Nat 함수를 저장하고 다른 쓰임은 그것을 Bool 함수로 읽을 수 있다. 해법 — 오른쪽 변이 구문적 값일 때만 일반화한다 — 이 _값 제한_이며, 그 증명은 보조정리 23.8과 §23.3의 스킴 치환 보조정리를 다시 쓴다.

# 연습문제
%%%
tag := "ch23-s5"
number := false
%%%

*23.1.* CT-VarInst에서 예 23.6의 $`\mathit{id}`의 두 출현에 같은 변수 $`Y`를 주어라. 본체의 제약 집합을 쓰고 $`\mathrm{unify}`를 실행하라. 어떤 등식들이 충돌하는가?

*23.2.* $`\Gamma=y{:}Y`라 하자. (a) $`\mathsf{let}\ k=\lambda x.y\ \mathsf{in}\ \{k\ 0,k\ \mathsf{true}\}`에서 T-LetGen이 양화할 수 있는 변수는 무엇인가? 타입을 유도하라. (b) $`\mathsf{let}\ k=\lambda x.\{x,y\}\ \mathsf{in}\ \{k\ 0,k\ \mathsf{true}\}`에 대해서도 같은 질문에 답하라. 어느 성분들이 서로 다를 수 있는가?

*23.3.* $`\mathit{id}`의 각 인스턴스를 밝히면서 $`\vdash\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ (\mathsf{let}\ h=\mathit{id}\ \mathit{id}\ \mathsf{in}\ \{h\ 0,h\ \mathsf{true}\}):\mathsf{Nat}\times\mathsf{Bool}`를 유도하라. 이어서 $`\lambda x.x\ x`에 타입이 없음을 보여라.

*23.4.* $`\textsf{T-LetGen}^{-}`를 쓰더라도 $`y{:}\mathsf{Nat}\vdash\mathsf{let}\ k=y\ \mathsf{in}\ k:\mathsf{Bool}`은 유도할 수 없음을 보여라. §23.3의 어떤 결과가 $`\textsf{T-LetGen}^{-}`에서 성립하지 않으며, 그 증명은 어느 경우의 어느 단계에서 깨지는가?

*23.5.* §23.3의 스킴 치환 보조정리를 진술하고 증명하라. 그리고 이를 써서 추론 형식에서 보존의 E-LetV 경우를 보여라.

*23.6.* $`v=\mathsf{let}\ f=\lambda y.(\mathsf{let}\ k=\lambda z.y\ \mathsf{in}\ k\ 0)\ \mathsf{in}\ \mathsf{if}\ f\ 0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`라 하자. (a) $`y{:}Y` 아래에서 $`\lambda z.y`의 타입을 판단하고 양화할 수 있는 변수를 나열하라. (b) $`\textsf{T-LetGen}^{-}`를 쓰면 어떤 추가 변수가 $`f`에 인스턴스 $`\mathsf{Nat}\to\mathsf{Bool}`을 주는가? (c) 조건이 있을 때 $`v`에 타입이 붙는가?

*23.7.* $`\lambda g.\mathsf{let}\ p=\lambda x.\{g\ x,x\}\ \mathsf{in}\ p`에 다섯 줄 형식의 CT-LetGen을 실행하여 $`\mathcal X_1,C_1,\sigma`, 양화 집합, $`S_2\mid_{\mathcal X_2}C_2`를 구하라. 주 타입을 제시하라. $`C_1`을 빼고 다시 실행한 뒤, 이 항의 타입이 아닌 인스턴스를 하나 제시하라.

::::proofExercise
(a) $`\mathit{id}`의 각 출현이 자기 인스턴스를 갖도록 예 23.6을 유도하라. (b) $`\textsf{T-LetGen}^{-}`로 $`\vdash u:\mathsf{Bool}`을 유도하고, 불법 일반화를 표시한 뒤, $`u`를 막힌 항까지 평가하라. (c) 예 23.12를 두 변형 모두 재현하라.

:::disclosure
증명 개요

보조정리 23.8: $`D`에 대한 귀납, $`P(D)\coloneqq\forall\sigma,\ \sigma\Gamma\vdash t:\sigma T`. T-LetGen 경우는 $`\rho`로 이름을 바꾸고 조건을 써서 $`\rho\Gamma=\Gamma`를 얻는다. 정리 23.9: $`\sigma=[X_i\mapsto S_i]`에서 보조정리 23.8. 정리 23.10: 1–8단계. 예 23.12: $`F=X\to Z`가 있을 때와 없을 때의 제약 집합을 비교한다.
:::
::::

:::disclosure
23.7의 힌트

$`g`에 변수 $`G`를, $`x`에 변수 $`X`를, $`g\ x`에 결과 $`W`를 주면 $`C_1=\{G=X\to W\}`이다. $`\sigma`를 적용한 뒤 $`X`와 $`W`가 $`\sigma\Gamma`에 자유로운지 확인하라.
:::

# 세미나 읽기
%%%
tag := "ch23-s6"
number := false
%%%

*정의 · 10분.* 정의 23.4–23.5: $`\forall X.X\to X\times Y`, 그 인스턴스 둘, $`\mathrm{FV}(y{:}Y,k{:}\forall X.X\to X\times Y)`를 칠판에 적는다.

*공동 증명 · 30분.* 칠판에서: 예 23.6(인스턴스를 두 색으로), 이어서 정리 23.10. 2단계에서 멈춰 $`\mathrm{FV}(\Gamma_2)`를 계산하고, 평가로 마무리한다. 시간이 남으면 보조정리 23.8의 T-LetGen 경우를 다룬다.

*증명 검토 · 20분.* 보조정리 23.8에서 조건이 쓰이는 단 한 곳을 찾는다. 연습문제 23.4를 푼다. §23.4의 $`\Gamma` 대 $`\sigma\Gamma`와 예 23.12를 비교한다. 보조정리 23.8과 정리 23.3의 나머지 경우는 독학으로 읽는다.

*진행자 힌트.* 양화하기 전에, 문맥의 모든 스킴에 대해 그 스킴 자신의 양화 변수는 건너뛰고 자유 변수를 나열하라. 나열된 각 변수는 바깥 바인더와 공유하는 하나의 타입을 나타낸다.

# 해답과 더 읽을거리
%%%
tag := "ch23-s7"
number := false
%%%

*23.1.* 제약 $`\{Y\to Y=\mathsf{Nat}\to Z_1,\ Y\to Y=\mathsf{Bool}\to Z_2\}`는 $`Y=\mathsf{Nat},Y=Z_1,Y=\mathsf{Bool},Y=Z_2`로 분해된다. $`Y=\mathsf{Nat}`과 $`Y=\mathsf{Bool}` 중 하나를 풀고 나면 다른 하나는 $`\mathsf{Nat}=\mathsf{Bool}`이 되어 unify가 실패한다.

*23.2.* (a) $`\lambda x.y:X\to Y`. $`X`만 양화할 수 있다. 타입은 $`Y\times Y`. (b) $`k{:}\forall X.X\to X\times Y`. 타입은 $`(\mathsf{Nat}\times Y)\times(\mathsf{Bool}\times Y)`. 첫째 성분은 인자를 따르고, 둘째 성분은 둘 다 $`Y`이다.

*23.3.* 인스턴스는 $`(Y\to Y)\to(Y\to Y)`와 $`Y\to Y`. $`\Gamma_1\vdash\mathit{id}\ \mathit{id}:Y\to Y`이고 $`\mathrm{FV}(\Gamma_1)=\varnothing`이므로 $`h{:}\forall Y.Y\to Y`. $`\lambda x.x\ x`에 대해서는 T-App이 $`T_1=T_1\to S`를 요구하는데, 타입은 결코 자기 자신의 진부분이 될 수 없으므로 불가능하다.

*23.4.* $`y{:}\mathsf{Nat}` 아래에서 $`y`의 타입은 Nat뿐이므로 $`k`의 어떤 스킴도 인스턴스가 Nat뿐이다. $`[Y\mapsto\mathsf{Nat},Z\mapsto\mathsf{Bool}]`로 보조정리 23.8을 쓰면 4단계의 판단이 이 판단으로 옮겨지므로, 보조정리 23.8(과 정리 23.9)이 성립하지 않는다. 증명은 T-LetGen 경우의 3.1단계에서 깨진다. 거기서 $`\rho\Gamma=\Gamma`는 $`Y\notin\mathrm{FV}(y{:}Y)`를 필요로 한다.

*23.5.* $`t_2`의 유도에 대한 귀납. $`x`에서 T-VarInst는 어떤 인스턴스 $`S`를 썼고, 정리 23.9로 $`\Gamma\vdash v_1:S`를 얻으며, 약화로 이를 그 출현의 문맥까지 넓힌다.

*23.6.* (a) $`Z\to Y`. $`Z`만. (b) 안쪽 let의 $`Y`. (c) 안쪽 함수의 모든 타입은 $`S\to S`이고 $`f\ 0:\mathsf{Nat}`이므로 T-If가 실패한다. $`v`에는 타입이 없다.

*23.7.* $`C_1=\{G=X\to W\}`, $`\sigma=[G\mapsto X\to W]`, 양화되는 것 없음, $`S_2=X\to W\times X`, $`C_2=\varnothing`. 주 타입은 $`(X\to W)\to(X\to W\times X)`. $`C_1`을 빼면 $`G\to(X\to W\times X)`가 되고, 그 인스턴스 $`\mathsf{Bool}\to(\mathsf{Nat}\to\mathsf{Nat}\times\mathsf{Nat})`은 이 항의 타입이 아니다.

*더 읽을거리 · T-LetPoly.* TAPL §22.7은 먼저 $`[x\mapsto t_1]t_2`를 타입 판단하는 방식으로 let 다형성을 얻는다(§23.2의 표 참조). 스킴이 필요 없지만 $`t_1`을 출현마다 다시 타입 판단한다. _Damas–Milner._ T-VarInst/T-LetGen은 Damas와 Milner의 체계("Principal type-schemes for functional programs", POPL 1982)를 구문 주도 형태로 쓴 것이다. 이에 앞선 것이 Milner의 "A theory of type polymorphism in programming", JCSS 17 (1978)이다. 거기서 추론 알고리즘이 가장 일반적인 스킴을 찾음이 증명된다.

# 출처와 형식화
%%%
tag := "ch23-notes"
number := false
%%%

Pierce, _Types and Programming Languages_, §22.7 (let 다형성), §11.5 (let과 T-Let), §22.1 (타입 치환). 규칙 T-VarInst, T-LetGen, CT-VarInst, CT-LetGen은 이 책의 정식화이다(C.5). [원전 절](lambda-card/index.html#lambda-sources)

* *정리 23.3.* 자체 진술. 종이 증명만 ([§23.1](chapter-23/index.html#ch23-s1)).
* *보조정리 23.8.* TAPL §22.1에 대응. 종이 증명만 ([§23.3](chapter-23/index.html#ch23-s3)).
* *정리 23.9.* 자체 진술. 종이 증명만 ([§23.3](chapter-23/index.html#ch23-s3)).
* *정리 23.10.* 자체 진술. 종이 증명만 ([§23.3](chapter-23/index.html#ch23-s3)).
* *예 23.12.* 자체 진술. 종이 증명만 ([§23.4](chapter-23/index.html#ch23-s4)).

Lean: 아직 모듈이 없다. 보조정리 23.8과 정리 23.9는 2부 `Lambda/` 모듈의 단계적 목표이다.
