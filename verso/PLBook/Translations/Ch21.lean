-- English SHA-256: ec4b80436a9d9c1b70da132e4715e0f07bb30dddee88b37e1f5f93b2349be90e
-- Terminology SHA-256: 17434482d2f6e3b673149c34070d1310908ff4716e5b93652a32b4e8777883db
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "일반 재귀: fix, 재귀 타입, 대수적 데이터 타입" =>
%%%
tag := "ch21"
file := "chapter-21"
%%%

:::chapterGuide
*이 장에서.* 2부 · 항 수준 재귀(`fix`), 동형 재귀 타입($`\mu X.T`), 대수적 데이터 타입([C.4′](lambda-card/index.html#lambda-c4p)). 타입이 있는 프로그램이 종료하지 않을 수 있는 첫 장이다.

*17–20장의 한계.* [17–20장](chapter-20/index.html)의 언어에는 재귀도, 크기 제한이 없는 데이터도 없어 타입이 있는 닫힌 항은 모두 값에 도달한다. 대신 팩토리얼도, 리스트도, 트리도 쓸 수 없다.

*이어지는 내용.* [22장](chapter-22/index.html)은 이 장에서 손으로 적은 타입을 추론하고, [34장](chapter-34/index.html)은 PCF에서 `fix`의 의미를 최소 고정점으로 주며, [30장](chapter-30/index.html)은 `fix`와 음의 $`\mu`가 _없을 때_ 왜 종료가 성립하는지 단항 논리 관계로 설명한다.
:::

*Lean 4* · 종이 증명만 (4개 결과: 정리 21.6, 보조정리 21.7, 보조정리 21.12, 정리 21.13)

# 동기: 타입이 있는 언어로는 표현할 수 없는 것
%%%
tag := "ch21-s1"
%%%

[17–20장](chapter-20/index.html)을 읽은 컴파일러 엔지니어라면 곧 다음과 같은 코드를 쓰고 싶어진다.

```
let rec fact n = if n = 0 then 1 else n * fact (n - 1)
type list = Nil | Cons of nat * list
```

지금 언어로는 둘 다 쓸 수 없다. 첫째 줄은 함수가 자기 자신을 가리켜야 하고, 둘째 줄은 타입이 자기 자신을 가리켜야 한다. [14장](chapter-14/index.html)의 타입 없는 계산에서는 $`\Omega=(\lambda x.x\,x)\,(\lambda x.x\,x)`처럼 자기 적용으로 자기 참조를 만들 수 있었다. 타입이 있는 언어에서는 이것이 막힌다. $`x\,x`에 타입을 주려면 $`x`의 타입 $`T`가 $`T=T\to S`를 만족해야 하는데, 이 등식을 만족하는 유한한 타입 트리는 없다. 따라서 T-App으로는 이 항에 타입을 줄 수 없다.

이 장에서는 자기 참조를 통제된 두 가지 형태로 되돌려 놓는다.

1. *항 수준 재귀:* 고유한 타입 규칙과 평가 규칙을 가진 기본 연산자 $`\mathsf{fix}`(§21.2–21.4).
2. *타입 수준 재귀:* 타입이 자기 자신을 언급할 수 있게 하는 재귀 타입 $`\mu X.T`(§21.5–21.6). 그러면 리스트와 트리는 곱, 합, $`\mu`로 짓는 _대수적 데이터 타입_ 이 된다(§21.7).

두 확장 모두 타입 안전성은 지킨다. 이것이 정리 21.6과 21.13의 내용이다. 그러나 둘 다 종료성은 깨뜨린다(§21.8). 재귀 타입만 있어도 $`\mathsf{fix}` 없이 $`\Omega`를 되살릴 수 있다. 안전성은 남고 종료성은 잃는 이 맞교환이 이 장의 핵심 교훈이다.

# 직관: 고정점으로서의 재귀
%%%
tag := "ch21-s2"
%%%

팩토리얼 본체에서 재귀 호출 부분을 인자로 빼내어 쓰면 다음과 같다.

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ \ldots\ \mathsf{else}\ \ldots f\,(\mathsf{pred}\ x)\ldots`

$`G`는 _생성기_ 다. 함수의 근사 $`f`를 받아 더 나은 근사를 만든다. 원하는 함수는 $`F=G\,F`의 해, 곧 $`G`의 고정점이다. 연산자 $`\mathsf{fix}`는 이 해에 이름을 붙이고, _펼침_ 으로 계산한다. 즉 $`\mathsf{fix}\,G`는 $`G\,(\mathsf{fix}\,G)`처럼 동작한다.

예로는 [34장](chapter-34/index.html#ch34-s1)의 카운트다운 함수를 쓴다. [17장](chapter-17/index.html)의 기본 연산만으로 쓸 수 있기 때문이다.

$$`G=\lambda f{:}\mathsf{Nat}\to\mathsf{Nat}.\ \lambda x{:}\mathsf{Nat}.\ \mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\ (\mathsf{pred}\ x),\qquad K=\mathsf{fix}\ G.`

# fix의 구문과 규칙
%%%
tag := "ch21-s3"
%%%

이 장의 언어는 람다 카드 [C.2–C.4](lambda-card/index.html#lambda-c4)의 값 호출·왼쪽에서 오른쪽 평가를 따르는 타입 있는 언어(불리언, 자연수, 함수, Unit, 곱, 합)를 다음과 같이 확장한 것이다([C.4′](lambda-card/index.html#lambda-c4p)).

*정의 21.1 (`fix`를 포함한 구문).*

$$`t ::= \cdots\mid\mathsf{fix}\ t`

값은 그대로이며 $`\mathsf{fix}\ t`는 결코 값이 아니다. 이 형태는 변수를 묶지 않으므로 $`\mathrm{FV}(\mathsf{fix}\,t)=\mathrm{FV}(t)`이고 $`[x\mapsto s](\mathsf{fix}\,t)=\mathsf{fix}\,([x\mapsto s]t)`이다.

*정의 21.2 (`fix`의 타입 규칙과 평가 규칙).*

$$`\frac{\Gamma\vdash t_1:T_1\to T_1}{\Gamma\vdash\mathsf{fix}\ t_1:T_1}\;\textsf{T-Fix}`

$$`\frac{t_1\to t_1'}{\mathsf{fix}\ t_1\to\mathsf{fix}\ t_1'}\;\textsf{E-Fix}\qquad\frac{}{\mathsf{fix}\ (\lambda x{:}T_1.t_2)\to[x\mapsto\mathsf{fix}\ (\lambda x{:}T_1.t_2)]t_2}\;\textsf{E-FixBeta}`

[C.1](lambda-card/index.html#lambda-c1)의 용어로 E-Fix는 합동 규칙, E-FixBeta는 계산 규칙이다. T-Fix는 [34장](chapter-34/index.html#ch34-s1)의 T-Fix와 같은 규칙이다. 작은걸음 규칙은 TAPL §11.11을 따른다. [34장](chapter-34/index.html#ch34-s1)에서는 대신 이름 호출 큰걸음 규칙 B-Fix를 쓴다(아래 표 21.2 참고). 값 호출인데도 E-FixBeta는 _평가하지 않은_ 항 $`\mathsf{fix}\,(\lambda x{:}T_1.t_2)`를 대입한다. 이것이 허용되는 까닭은 계산 규칙을 갖는 $`\mathsf{fix}` 형태가 이것 하나뿐이고, 한 번에 한 겹씩만 펼치기 때문이다.

*정의 21.3 (`letrec`, 파생 형태).*

$$`\mathsf{letrec}\ x{:}T_1=t_1\ \mathsf{in}\ t_2\ \ \stackrel{\mathrm{def}}{=}\ \ \mathsf{let}\ x=\mathsf{fix}\ (\lambda x{:}T_1.t_1)\ \mathsf{in}\ t_2`

여기서 $`x`는 $`t_1`과 $`t_2` 모두에서 묶인다. `let`([C.5](lambda-card/index.html#lambda-c5))이 없으면 $`(\lambda x{:}T_1.t_2)\,(\mathsf{fix}\,(\lambda x{:}T_1.t_1))`로 정의한다. 파생 타입 규칙은 다음과 같다.

$$`\frac{\Gamma,x{:}T_1\vdash t_1:T_1\quad\Gamma,x{:}T_1\vdash t_2:T_2}{\Gamma\vdash\mathsf{letrec}\ x{:}T_1=t_1\ \mathsf{in}\ t_2:T_2}\;\textsf{T-LetRec (derived)}`

이 규칙은 T-Abs, T-Fix, T-Let(또는 T-App)에서 따라 나온다.

*예 21.4 (카운트다운의 타입과 실행).* $`f{:}\mathsf{Nat}\to\mathsf{Nat},x{:}\mathsf{Nat}` 아래에서 조건식은 T-If, T-IsZero, T-Zero, T-App에 의해 타입 Nat을 가진다. T-Abs를 두 번 쓰면 $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`이고, T-Fix로 $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`을 얻는다. $`H=\lambda x{:}\mathsf{Nat}.\,\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ K\,(\mathsf{pred}\ x)`로 두면 실행은 다음과 같다.

1. E-FixBeta 위에 E-App1을 적용하면 $`K\,1\to H\,1`이다. $`G`가 $`\lambda f.\,(\lambda x.\ldots)` 꼴이므로 대입한 본체가 바로 $`H`이다.
2. E-AppAbs로 $`H\,1\to\mathsf{if}\ \mathsf{iszero}\ 1\ \mathsf{then}\ 0\ \mathsf{else}\ K\,(\mathsf{pred}\ 1)`.
3. 가드가 $`\mathsf{false}`로 한 걸음 진행하고, E-IfFalse로 $`K\,(\mathsf{pred}\ 1)`이 된다.
4. E-FixBeta 위에 E-App1을 적용하면 $`K\,(\mathsf{pred}\ 1)\to H\,(\mathsf{pred}\ 1)`. 이어서 E-PredSucc 위에 E-App2를 적용해 $`\to H\,0`이 된다. $`H`가 값이므로 이 규칙을 쓸 수 있다.
5. 세 걸음을 더 가면 $`0`에 도달한다.

E-FixBeta는 두 번 쓰인다. 이는 [34장](chapter-34/index.html#ch34-s2)에서 $`K\,\overline{1}\Downarrow 0`을 유도할 때 B-Fix가 두 번 쓰인 것과 맞아떨어진다. 다만 4단계에서 값 호출은 호출 _전에_ $`\mathsf{pred}\,1`을 평가하지만, 이름 호출은 이를 평가하지 않은 채로 넘긴다는 점에 유의하자. $`\square`

*예 21.5 (타입이 있으면서 발산하는 항).* $`\Omega_T=\mathsf{fix}\,(\lambda x{:}T.x)`라 하자. T-Fix에 의해 _모든_ 타입 $`T`에 대해 $`\vdash\Omega_T:T`이다. E-FixBeta에 의해 $`\Omega_T\to[x\mapsto\Omega_T]x=\Omega_T`이므로, 이 항의 평가 열은 무한한 것 하나뿐이다. $`T`가 임의이므로 $`\Omega_{\mathsf{Bool}}`은 Bool을 “증명”한다. [커리–하워드 대응](chapter-20/index.html#ch20-s4)으로 읽으면 $`\mathsf{Empty}`를 포함한 _어떤_ 명제든 증명하는 셈이어서 논리가 모순이 된다. 이 문제는 §21.8에서 다시 다룬다. $`\square`

# fix가 있을 때의 안전성
%%%
tag := "ch21-s4"
%%%

진행과 보존(함수는 [19장](chapter-19/index.html), 곱과 합은 [20장](chapter-20/index.html))은 확장된 언어에 대해 다시 진술해야 한다. 진술의 모양은 바뀌지 않는다.

*정리 21.6 (`fix`가 있을 때의 진행과 보존).* 정의 21.1–21.2의 언어에서 다음이 성립한다.

* (a) _진행._ $`\vdash t:T`이면 $`t`는 값이거나, 어떤 $`t'`에 대해 $`t\to t'`이다.
* (b) _보존._ $`\Gamma\vdash t:T`이고 $`t\to t'`이면 $`\Gamma\vdash t':T`이다.

이 정리가 말하지 _않는_ 것에 주의하자. $`t`가 값에 도달한다고는 말하지 않는다. 예 21.5는 영원히 진행하는 타입 있는 항이며, 정리 21.6과 모순되지 않는다. $`\Omega_T`의 모든 상태는 한 걸음 진행할 수 있고, 모든 상태의 타입은 $`T`이다.

*증명 전략.* [19–20장](chapter-20/index.html)처럼 진행은 타입 유도에 대해 귀납한다. 임의의 문맥으로 일반화한 뒤 $`\Gamma=\varnothing`을 가정해 결론을 얻는다. 보존은 평가 유도에 대해 귀납한다. 이때 귀납 술어 안에서 $`\Gamma`와 $`T`를 양화한다. 두 증명 모두 _유도_에 대해 귀납하므로 규칙을 추가해도 기존 경우의 증명은 그대로 쓴다([3장](chapter-03/index.html)의 구조적 귀납법과 유도에 대한 귀납법 비교 참조). 새 경우에는 다음 네 가지가 필요하다.

* $`\mathsf{fix}`에 대한 역전 항목,
* 이미 있는 정준형 사실: 타입 $`T_1\to T_1`인 닫힌 값은 람다 추상이다([보조정리 19.7(a)](chapter-19/index.html#ch19-s2)),
* E-FixBeta에 쓰이는 타입 보존 항 치환 보조정리([정리 18.11](chapter-18/index.html#ch18-s3)),
* 치환 보조정리 자체의 증명에 $`\mathsf{fix}`에 대한 구조적 경우 하나를 더하는 일. $`\mathsf{fix}`는 아무것도 묶지 않으므로 기계적이다.

*보조정리 21.7 (`fix`의 역전).* $`\Gamma\vdash\mathsf{fix}\,t_1:T`이면 $`\Gamma\vdash t_1:T\to T`이다.

*증명.* $`\mathsf{fix}\,t_1`을 결론 형태로 갖는 타입 규칙은 T-Fix 하나뿐이다. 그 전제가 바로 주장이며 $`T_1=T`이다. $`\square`

*정리 21.6의 증명(새 경우).*

*진행, T-Fix 경우.* $`t=\mathsf{fix}\,t_1`이고 $`\vdash t_1:T\to T`이다.

1. 귀납가정에 의해 $`t_1`은 값이거나 $`t_1\to t_1'`이다.
2. $`t_1\to t_1'`이면 E-Fix로 $`\mathsf{fix}\,t_1\to\mathsf{fix}\,t_1'`이다.
3. $`t_1`이 값이면 함수의 정준형([보조정리 19.7(a)](chapter-19/index.html#ch19-s2))에 의해 $`t_1=\lambda x{:}T.t_2`이고, E-FixBeta를 적용할 수 있다.

*보존, E-Fix와 E-FixBeta 경우.* 귀납 술어 안에 $`\Gamma`와 $`T`를 양화하고 평가 유도 $`t\to t'`에 대한 귀납법으로 증명한다.

1. _E-Fix:_ $`t=\mathsf{fix}\,t_1`, $`t'=\mathsf{fix}\,t_1'`이고 전제는 $`t_1\to t_1'`이다. $`\Gamma\vdash\mathsf{fix}\,t_1:T`가 주어지면 보조정리 21.7로 $`\Gamma\vdash t_1:T\to T`를 얻는다. 귀납가정으로 $`\Gamma\vdash t_1':T\to T`를 얻고, T-Fix로 $`\Gamma\vdash t':T`이다.
2. _E-FixBeta:_ $`t=\mathsf{fix}\,t_1`이고 $`t_1=\lambda x{:}T_1.t_2`, $`t'=[x\mapsto\mathsf{fix}\,t_1]t_2`이다. $`\Gamma\vdash\mathsf{fix}\,t_1:T`가 주어졌다고 하자.
   - (i) 보조정리 21.7로 $`\Gamma\vdash t_1:T\to T`를 얻고, 람다 추상의 역전([보조정리 19.6(b)](chapter-19/index.html#ch19-s2))으로 $`T\to T=T_1\to T_2`와 $`\Gamma,x{:}T_1\vdash t_2:T_2`(필요하면 $`x\notin\mathrm{dom}(\Gamma)`이 되도록 이름을 바꾼다)를 얻는다. 타입은 구문 트리이므로 $`T_1=T_2=T`이다.
   - (ii) 유도 $`\Gamma\vdash\mathsf{fix}\,t_1:T`는 처음에 주어진 것이다.
   - (iii) (i)과 (ii)에 치환 보조정리([정리 18.11](chapter-18/index.html#ch18-s3))를 적용하면 $`\Gamma\vdash[x\mapsto\mathsf{fix}\,t_1]t_2:T`이다. $`\square`

*주의할 어려운 단계.* 2(iii)에서 대입되는 항 $`\mathsf{fix}\,t_1`은 값이 _아니다_. 이 단계가 성립하는 이유는 바로 [정리 18.11](chapter-18/index.html#ch18-s3)이 값만이 아니라 $`\Gamma\vdash s:S`인 임의의 항 $`s`에 대해 진술되어 있기 때문이다.

# 재귀 타입: 직관
%%%
tag := "ch21-s5"
%%%

자연수 리스트에 타입을 주려면 다음을 만족하는 타입 $`L`이 필요하다.

$$`L\;=\;\mathsf{Unit}+(\mathsf{Nat}\times L).`

왼쪽 합항이 `Nil`, 오른쪽 합항이 `Cons`이다. 항 수준의 $`\mathsf{fix}`처럼, 해에 이름을 붙이는 바인더를 도입한다: $`\mathsf{NatList}=\mu X.\,\mathsf{Unit}+(\mathsf{Nat}\times X)`. 이때 “$`=`”를 읽는 방법은 두 가지다.

* *동형 재귀(iso-recursive).* $`\mu X.T`와 그 _펼침_ $`[X\mapsto\mu X.T]T`는 _서로 다른_ 타입이지만 _동형_ 이다. 명시적 변환 $`\mathsf{fold}`와 $`\mathsf{unfold}`가 이 동형을 증언한다.
* *동치 재귀(equi-recursive).* 둘은 타입으로서 _같다_. 타입을 무한할 수도 있는 정규 트리로 읽으며, 항에는 변환이 나타나지 않는다.

# 동형 재귀 타입의 정식화
%%%
tag := "ch21-s6"
%%%

*정의 21.8 (재귀 타입의 구문).*

$$`T ::= \cdots\mid X\mid\mu X.T\qquad t ::= \cdots\mid\mathsf{fold}\,[T]\ t\mid\mathsf{unfold}\,[T]\ t\qquad v ::= \cdots\mid\mathsf{fold}\,[T]\ v`

$`\mu X.T`는 $`T` 안에서 타입 변수 $`X`를 묶는다. 타입 수준의 자유 변수, 알파 동치, 치환 $`[X\mapsto S]T`는 [C.1](lambda-card/index.html#lambda-c1)을 따르며, 타입 변수는 [C.7](lambda-card/index.html#lambda-c7)처럼 $`X,Y,Z`로 쓴다. 타입 문맥과 주석에는 _닫힌_ 타입만 나타난다. 주입의 $`\mathsf{as}\,T`([C.4](lambda-card/index.html#lambda-c4))와 마찬가지로 주석 $`[T]`가 타입을 유일하게 만든다. $`\mathsf{fold}`와 $`\mathsf{unfold}`는 어느 것도 항 변수를 묶지 않는다.

*정의 21.9 (동형 재귀의 타입 규칙과 평가 규칙).* $`U=\mu X.T_1`이라 하자.

$$`\frac{\Gamma\vdash t_1:[X\mapsto U]T_1}{\Gamma\vdash\mathsf{fold}\,[U]\ t_1:U}\;\textsf{T-Fold}\qquad\frac{\Gamma\vdash t_1:U}{\Gamma\vdash\mathsf{unfold}\,[U]\ t_1:[X\mapsto U]T_1}\;\textsf{T-Unfold}`

$$`\frac{}{\mathsf{unfold}\,[S]\,(\mathsf{fold}\,[T]\ v_1)\to v_1}\;\textsf{E-UnfldFld}\qquad\frac{t_1\to t_1'}{\mathsf{fold}\,[T]\,t_1\to\mathsf{fold}\,[T]\,t_1'}\;\textsf{E-Fld}\qquad\frac{t_1\to t_1'}{\mathsf{unfold}\,[T]\,t_1\to\mathsf{unfold}\,[T]\,t_1'}\;\textsf{E-Unfld}`

규칙 이름은 TAPL §20.2를 따른다. 평가는 주석을 무시한다.

*예 21.10 (리스트).* $`\mathsf{NL}=\mu X.\,\mathsf{Unit}+(\mathsf{Nat}\times X)`로 두고, 그 펼침을 $`\mathsf{NLBody}=\mathsf{Unit}+(\mathsf{Nat}\times\mathsf{NL})`라 하자. 다음과 같이 정의한다.

$$`\mathsf{nil}=\mathsf{fold}\,[\mathsf{NL}]\,(\mathsf{inl}\ \mathsf{unit}\ \mathsf{as}\ \mathsf{NLBody}),\qquad \mathsf{cons}=\lambda n{:}\mathsf{Nat}.\lambda l{:}\mathsf{NL}.\,\mathsf{fold}\,[\mathsf{NL}]\,(\mathsf{inr}\ \{n,l\}\ \mathsf{as}\ \mathsf{NLBody}).`

T-Inl과 T-Fold로 $`\vdash\mathsf{nil}:\mathsf{NL}`을 얻는다. T-Pair, T-Inr, T-Fold, 그리고 T-Abs 두 번으로 $`\vdash\mathsf{cons}:\mathsf{Nat}\to\mathsf{NL}\to\mathsf{NL}`을 얻는다. 패턴 매칭은 $`\mathsf{unfold}` 뒤의 $`\mathsf{case}`이다.

$$`\mathsf{sum}=\mathsf{fix}\,\big(\lambda s{:}\mathsf{NL}\to\mathsf{Nat}.\,\lambda l{:}\mathsf{NL}.\ \mathsf{case}\ \mathsf{unfold}\,[\mathsf{NL}]\,l\ \mathsf{of}\ \mathsf{inl}\ u\Rightarrow 0\mid\mathsf{inr}\ p\Rightarrow\mathsf{plus}\ p.1\ (s\ p.2)\big)`

여기서 $`\mathsf{plus}`도 $`\mathsf{fix}`로 정의한다(연습문제 21.2). $`\mathsf{sum}`은 두 가지 재귀를 모두 쓴다. 데이터에는 $`\mu`를, 순회에는 $`\mathsf{fix}`를 쓴다. $`\square`

*예 21.11 (이진 트리).* $`\mathsf{NT}=\mu X.\,\mathsf{Unit}+(X\times\mathsf{Nat}\times X)`이며, 관례에 따라 $`\times`는 오른쪽으로 결합한다. 잎은 $`\mathsf{fold}\,[\mathsf{NT}]\,(\mathsf{inl}\ \mathsf{unit}\ \mathsf{as}\ \ldots)`이다. $`\square`

*보조정리 21.12 ($`\mu`의 역전과 정준형).*

* (a) $`\Gamma\vdash\mathsf{fold}\,[U]\,t_1:T`이면 $`U=T=\mu X.T_1`이고 $`\Gamma\vdash t_1:[X\mapsto U]T_1`이다.
* (b) $`\Gamma\vdash\mathsf{unfold}\,[U]\,t_1:T`이면 $`U=\mu X.T_1`, $`T=[X\mapsto U]T_1`이고 $`\Gamma\vdash t_1:U`이다.
* (c) $`v`가 값이고 $`\vdash v:\mu X.T_1`이면, 어떤 값 $`v_1`에 대해 $`v=\mathsf{fold}\,[\mu X.T_1]\,v_1`이다.

*증명 개요.* (a)와 (b): 각 형태를 결론으로 갖는 규칙은 정확히 하나다. (c): 값 형태를 하나씩 살핀다. $`\mu` 타입을 결론으로 내는 타입 규칙 가운데 주어가 값인 것은 T-Fold뿐이다. 빈 문맥에서는 T-Var를 쓸 수 없다. 나머지 값 형태(람다 추상, 쌍, 주입, 상수)는 모두 함수·곱·합·기본 타입을 결론으로 내며, 이들은 $`\mu X.T_1`과 구문적으로 다르다. $`\square`

*정리 21.13 (동형 재귀 타입이 있을 때의 안전성).* 정의 21.8–21.9를 추가해도 진행과 보존(정리 21.6)은 여전히 성립한다.

*증명(새 경우).* 정리 21.6과 마찬가지로 진행은 타입 유도에 대한 귀납법으로, 보존은 평가 유도에 대한 귀납법으로 증명한다.

1. _진행, T-Fold._ 귀납가정에 의해 $`t_1`이 한 걸음 진행하면 E-Fld를 적용하고, $`t_1`이 값이면 $`\mathsf{fold}\,[U]\,t_1`이 값이다.
2. _진행, T-Unfold._ $`t_1`이 진행하면 E-Unfld를 쓴다. 그렇지 않으면 $`t_1`은 타입 $`\mu X.T_1`인 값이다. 보조정리 21.12(c)에 의해 $`t_1=\mathsf{fold}\,[U]\,v_1`이므로 E-UnfldFld를 적용할 수 있다.
3. _보존, E-Fld와 E-Unfld._ 보조정리 21.12(a) 또는 21.12(b)로 타입 유도를 역전하고, $`t_1\to t_1'`에 귀납가정을 적용한 뒤 T-Fold 또는 T-Unfold를 다시 적용한다.
4. _보존, E-UnfldFld._ $`\Gamma\vdash\mathsf{unfold}\,[U]\,(\mathsf{fold}\,[U']\,v_1):T`라 하자. 보조정리 21.12(b)로 $`T=[X\mapsto U]T_1`과 $`\Gamma\vdash\mathsf{fold}\,[U']\,v_1:U`를 얻는다. 이어서 보조정리 21.12(a)로 $`U'=U`이고 $`\Gamma\vdash v_1:[X\mapsto U]T_1=T`이다. $`\square`

새 치환 보조정리는 필요하지 않다. E-UnfldFld는 아무것도 대입하지 않으며, _타입_ 치환은 규칙의 전제 안에만 나타나고 거기서 양쪽이 같은 펼침을 쓰기 때문이다. 정리 21.6과 정리 21.13을 합친 것이 안전성 표([C.8](lambda-card/index.html#lambda-c8))의 *4행 · 일반 재귀와 동형 재귀 타입 · 21장*이다.

*동치 재귀 타입(설계 요약, 이 장에서는 증명하지 않음).* $`\mathsf{fold}`와 $`\mathsf{unfold}`를 없애고 타입 동치 규칙을 추가한다.

$$`\frac{\Gamma\vdash t:S\quad S\equiv T}{\Gamma\vdash t:T}\;\textsf{T-Eq}`

여기서 $`\equiv`는 $`\mu X.T`를 $`[X\mapsto\mu X.T]T`와 관계 짓고 타입 생성자에 대해 닫혀 있다. 동치 재귀 변형에서는 재귀 타입에 _수축성(contractiveness)_ 조건을 요구한다. 즉 $`\mu X.T` 안의 모든 재귀 순환은 적어도 하나의 타입 생성자($`\to`, $`\times`, $`+` 등)를 거쳐야 한다. 이 조건은 반복해 펼쳐도 생성자가 드러나지 않아 생성자 라벨이 붙은 정규 트리를 정하지 못하는 $`\mu X.X` 같은 공허한 재귀 타입을 배제하며(그렇지 않으면 단순한 가정 기억 검사가 $`\mu X.X`를 임의의 타입과 같다고 판정할 수 있다), 수축적 타입 위에서 $`\equiv`는 최대 고정점으로 판정한다. 곧 두 타입의 무한 펼침을 정규 트리로 읽었을 때 일치하면 같은 타입으로 본다(TAPL 21장; [32장](chapter-32/index.html)의 초기 대수와 대비되는 공귀납법). T-Eq 규칙은 _구문 주도적이지 않으므로_ [19–20장](chapter-20/index.html)의 역전 보조정리(“이 형태를 결론으로 내는 규칙은 정확히 하나”)가 성립하지 않는다. 이것이 동치 재귀의 대가다.

*표 21.1 (동형 재귀와 동치 재귀).*

:::table +header
*
  * 관점
  * 동형 재귀
  * 동치 재귀
*
  * $`\mu X.T`와 그 펼침의 관계
  * 동형이지만 서로 다른 타입
  * 같은 타입
*
  * 항 구문
  * 명시적 $`\mathsf{fold}`/$`\mathsf{unfold}`
  * 변환 없음
*
  * 타입 규칙
  * 구문 주도적; 역전은 19–20장과 같음
  * T-Eq가 구문 주도성을 깨뜨림
*
  * 타입 상등
  * 구문적(알파 동치 제외)
  * 정규 트리의 공귀납적 동치(수축적 타입 대상)
*
  * 검사 비용
  * 자명함
  * 공귀납적 알고리즘 필요(가정 기억)
*
  * 안전성 증명
  * 기계적인 경우 4개 추가(정리 21.13)
  * $`\equiv`를 법으로 한 역전 필요
*
  * 실제 언어
  * ML/Haskell/Rust/Lean 데이터 타입: 생성자 = fold, match = unfold
  * 타입 있는 객체, 일부 구조적 체계(예: OCaml `-rectypes`)
:::

# μ + 합 + 곱으로서의 대수적 데이터 타입
%%%
tag := "ch21-s7"
%%%

ML 방식의 선언

```
type T = C1 of S1 | C2 of S2 | ... | Cn of Sn     (Si may mention T)
```

은 다음으로 풀어 쓸 수 있다.

$$`T=\mu X.\ S_1'+(S_2'+\cdots+S_n'),\qquad S_i'=S_i[T\mapsto X],`

인자가 없는 생성자는 $`\mathsf{Unit}`을 쓴다. 각 생성자 $`C_i`는 “$`i`번째 합항에 주입한 뒤 $`\mathsf{fold}`”이고, `match`는 “$`\mathsf{unfold}`한 뒤 중첩 $`\mathsf{case}`”이다. 실제 데이터 타입의 모양이 이렇게 설명된다.

* *합* = 생성자의 선택([C.4](lambda-card/index.html#lambda-c4)의 태그).
* *곱* = 생성자가 담는 필드.
* *$`\mu`* = 크기 제한 없는 데이터를 허용하는 자기 참조.
* ADT의 _대수적_ 이라는 말은 $`1+N\times X` 같은 다항식 모양을 가리킨다. [32장](chapter-32/index.html)이 식에 대해 다루는 초기 대수가 바로 이 함자의 초기 대수이며, 구조적 재귀라는 주제는 [13장](chapter-13/index.html)과 [부록 A](appendix-a1/index.html)에서도 예고되었다.

*표 21.2 (구조적 재귀와 일반 재귀).*

:::table +header
*
  * 관점
  * 구조적 재귀(ADT 위의 접기; [1장](chapter-01/index.html), [32장](chapter-32/index.html))
  * 일반 재귀($`\mathsf{fix}`)
*
  * 재귀 호출 대상
  * 직속 부분 구조만
  * 임의의 인자
*
  * 종료성
  * 유한 데이터에 대해 보장
  * 보장되지 않음(예 21.5)
*
  * 정의 원리
  * 유일한 접기 / 초기 대수
  * 고정점; 일반적으로 유일하지 않음
*
  * 추론 원리
  * 구조적 귀납법
  * 평가 유도에 대한 귀납법 / 고정점 귀납([33장](chapter-33/index.html))
*
  * 논리적 해석(커리–하워드)
  * 무모순(귀납법에 의한 증명)
  * 모순($`\Omega_T`가 모든 $`T`의 원소)
*
  * 강제하는 곳
  * Lean, Coq, Agda 종료 검사기
  * ML, Haskell, PCF 등
*
  * 의미론
  * 집합론적 함수
  * 부분 함수; 영역에서의 최소 고정점([34장](chapter-34/index.html))
:::

[34장](chapter-34/index.html#ch34-s1)의 의미론과도 대비해 두자. 거기서 $`\mathsf{fix}`는 B-Fix($`t_1\,(\mathsf{fix}\,t_1)\Downarrow v\ \Rightarrow\ \mathsf{fix}\,t_1\Downarrow v`)로 이름 호출로 평가된다. 여기서는 E-FixBeta로 값 호출로 평가된다. 두 규칙은 카운트다운에서는 일치하지만 인자의 엄격성에서는 다르다(연습문제 21.6).

# 범위, 반례, 그리고 종료성이 사라지는 이유
%%%
tag := "ch21-s8"
%%%

1. *`fix`만으로도 종료성이 깨진다.* $`\Omega_T`(예 21.5)는 닫혀 있고 타입이 있으며 발산한다.
2. *$`\mu`만으로도 종료성이 깨진다.* $`\mathsf{fix}`는 필요 없다. $`D=\mu X.\,X\to T`로 두고 다음을 정의하자.
   $$`\omega=\lambda x{:}D.\,(\mathsf{unfold}\,[D]\,x)\ x\ :\ D\to T,\qquad \Omega'=\omega\,(\mathsf{fold}\,[D]\,\omega)\ :\ T.`
   E-AppAbs 한 걸음과 E-UnfldFld 한 걸음이면 다시 $`\Omega'`로 돌아온다(연습문제 21.4). 타입 $`D`는 _음의_ 타입이다. 즉 $`X`가 화살표의 왼쪽에 나타난다. Lean의 귀납 타입처럼 _엄격하게 양인_ 출현만 허용하면 이 항은 배제된다.
3. *$`\mathsf{fix}`조차 부호화할 수 있다.* 임의의 함수 타입 $`T_1\to T_2`를 고르고 $`D=\mu X.\,X\to(T_1\to T_2)`로 값 호출용 Z 조합자를 만들자. 이 조합자는 타입이 $`((T_1\to T_2)\to(T_1\to T_2))\to(T_1\to T_2)`인 닫힌 항이다. 인자가 오기 전에 발산하지 않고 호출할 때마다 한 겹씩 펼쳐진다(연습문제 21.7). 이름 호출에서는 η-확장하지 않은 Y 조합자가 임의의 타입 $`T`에서 동작한다.
4. *남는 것.* 타입 안전성은 남는다. 정리 21.6과 21.13이 성립한다. 한 걸음 평가의 결정성도 남는다. 새 형태마다 규칙이 서로 겹치지 않기 때문이다. 무너지는 것은 _정규화_ 이다. [30장](chapter-30/index.html)은 $`\mathsf{fix}`와 $`\mu`가 없는 순수 STLC가 강정규화됨을 증명하며, 그 논리 관계 증명은 정확히 T-Fix와 음의 $`\mu`에서 실패한다.
5. *34장으로 가는 다리.* 프로그램이 발산할 수 있다면 의미론은 그런 프로그램에도 의미를 주어야 한다. [34장](chapter-34/index.html)은 $`\mathsf{fix}\,t`를 영역에서의 최소 고정점 $`\bigsqcup_n f^n(\bot)`으로, $`\Omega_{\mathsf{Nat}}`을 $`\bot`으로 해석한다. [35–36장](chapter-35/index.html)은 이 의미가 평가와 일치함을 증명한다.

## 패턴 매칭의 완전성과 중복 검사
%%%
tag := "ch21-s8-patterns"
%%%

리스트의 첫 원소를 꺼내되 빈 리스트이면 0을 돌려주자. 예 21.10의 리스트에 대해 `match l with Nil ⇒ 0 | Cons(n, xs) ⇒ n`의 두 가지를 작은 결정 트리로 바꿀 수 있다. 리스트를 한 겹 펼쳐 합 타입의 태그를 본다. 오른쪽 가지에서는 쌍의 첫 번째 성분이 리스트의 첫 원소다.

$$`\mathsf{case}\ \mathsf{unfold}\,[\mathsf{NL}]\,l\ \mathsf{of}\ \mathsf{inl}\ u\Rightarrow 0\mid\mathsf{inr}\ p\Rightarrow p.1`

`Cons` 가지를 지우면 어떤 입력이 빠질까? `Nil` 가지는 왼쪽 주입만 처리한다. 빠진 오른쪽 주입의 증인을 만들려면 자연수 자리에 `0`을, 꼬리 자리에 `Nil`을 넣으면 된다. 이렇게 얻은 입력이 `Cons(0, Nil)`이다. 완전성 검사에서 이 매칭을 미리 거부하면 실행 중에 계산이 막히거나 매칭 실패 예외가 나는 일을 막을 수 있다.

이번에는 맨 앞에 `_ ⇒ 0`을 넣자. 와일드카드 `_`는 두 태그를 모두 받아들인다. 처음 일치하는 가지를 택하므로 뒤의 두 가지에는 결코 도달하지 않는다. 완전성 검사는 마지막 가지까지 살핀 뒤에도 남는 입력이 있는지 묻는다. 중복 검사는 각 가지에 이르렀을 때 그 가지가 새로 처리할 입력이 있는지 묻는다.

# 연습문제
%%%
tag := "ch21-exercises"
number := false
%%%

* *연습문제 21.1 (★).* $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`의 타입 유도 전체를 써라. _힌트:_ 뿌리에는 T-Fix가 오고, 조건식에는 $`f`에 대한 T-App이 필요하다.
* *연습문제 21.2 (★).* $`\mathsf{fix}`로 $`\mathsf{plus}:\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}`을 정의하고 $`\mathsf{plus}\ 1\ 1`을 평가하라. _힌트:_ 첫째 인자에 대해 재귀하고 $`\mathsf{pred}`를 써라.
* *연습문제 21.3 (★★).* T-LetRec이 유도 가능함을 증명하라. _힌트:_ 정의 21.3을 펼치고 $`t_2`에는 약화([18장](chapter-18/index.html))를 써라.
* *연습문제 21.4 (★★).* §21.8의 $`\omega`와 $`\Omega'`에 타입을 주고 $`\Omega'\to^2\Omega'`임을 보여라. _힌트:_ $`D`의 펼침은 $`D\to T`이다.
* *연습문제 21.5 (★★).* 정리 21.13에 필요한 $`\mathsf{fold}`/$`\mathsf{unfold}`의 치환 경우를 진술하고 증명하라. _힌트:_ 주석은 닫힌 타입이며 항 변수를 담지 않는다.
* *연습문제 21.6 (★★).* [34장](chapter-34/index.html#ch34-s1)의 이름 호출 규칙 B-Fix/B-App에서는 수렴하지만 이 장의 값 호출 규칙에서는 발산하는 항을 찾아라. _힌트:_ $`(\lambda y{:}\mathsf{Nat}.0)\,\Omega_{\mathsf{Nat}}`.
* *연습문제 21.7 (★★★).* $`D=\mu X.\,X\to(T_1\to T_2)`를 써서, 모든 생성기 값 $`g`와 인자 값 $`v:T_1`에 대해 이 장의 값 호출 의미론에서 $`(Z_{T_1,T_2}\,g)\,v`가 $`(g\,(\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,w)\,w\,y))\,v`(여기서 $`w`는 타입 $`D`인 접힌 자기 적용자)로 축약되는 닫힌 값 호출 고정점 조합자 $`Z_{T_1,T_2}:((T_1\to T_2)\to(T_1\to T_2))\to(T_1\to T_2)`를 정의하라. 또한 $`D'=\mu X.\,X\to T`에 대한 더 단순한 이름 호출 조합자 $`Y_T=\lambda g{:}T\to T.\,(\lambda x{:}D'.\,g\,((\mathsf{unfold}\,[D']\,x)\,x))\,(\mathsf{fold}\,[D']\,(\lambda x{:}D'.\,g\,((\mathsf{unfold}\,[D']\,x)\,x)))`가 값 호출에서는 곧바로 발산하는 이유를 설명하라. _힌트:_ 안쪽 자기 적용을 $`\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,x)\,x\,y`로 η-확장하라.
* *연습문제 21.8 (★★★).* §21.6의 T-Eq 체계에서 구문 주도적 역전이 성립하지 않음을 보여라. 타입 $`\mu X.\mathsf{Nat}\to X`를 가지는 람다 추상인 값을 제시하라. _힌트:_ 동형 재귀 체계에서는 보조정리 21.12(c)가 바로 이것을 금지한다.

::::proofExercise
*연습문제 21.9 (핵심 보존 단계 둘 확인하기).* 이 장에서 도입한 두 계산 규칙 (a) 정리 21.6의 E-FixBeta와 (b) 정리 21.13의 E-UnfldFld에 대한 보존 증명을 써라. 어느 단계가 일반 치환 보조정리([정리 18.11](chapter-18/index.html#ch18-s3))를 필요로 하며, 다른 쪽은 왜 필요하지 않은지 밝혀라.

:::disclosure
증명 개요

1. *E-FixBeta의 경우:* $`\Gamma\vdash\mathsf{fix}\,(\lambda x{:}T_1.t_2):T`에서 보조정리 21.7로 $`\Gamma\vdash\lambda x{:}T_1.t_2:T\to T`를 얻는다. 람다 추상의 역전([보조정리 19.6(b)](chapter-19/index.html#ch19-s2))으로 $`T_1=T`와 $`\Gamma,x{:}T\vdash t_2:T`를 얻는다. [정리 18.11](chapter-18/index.html#ch18-s3)은 값만이 아니라 임의의 타입 있는 항 $`s`에 적용되므로, 원래 유도 $`\Gamma\vdash\mathsf{fix}\,(\lambda x{:}T.t_2):T`를 $`x`에 대입하면 $`\Gamma\vdash[x\mapsto\mathsf{fix}\,(\lambda x{:}T.t_2)]t_2:T`를 얻는다.
2. *E-UnfldFld의 경우:* $`\Gamma\vdash\mathsf{unfold}\,[U]\,(\mathsf{fold}\,[U']\,v_1):T`에서 보조정리 21.12(b)로 $`U=\mu X.T_1`, $`T=[X\mapsto U]T_1`, $`\Gamma\vdash\mathsf{fold}\,[U']\,v_1:U`를 얻는다. 이어서 보조정리 21.12(a)로 $`U'=U`와 $`\Gamma\vdash v_1:[X\mapsto U]T_1=T`를 얻는다. 항 치환이 일어나지 않으므로 치환 보조정리를 호출하지 않는다.
:::
::::

# 세미나 읽기
%%%
tag := "ch21-seminar"
number := false
%%%

* *정의 · 10분.* 정의 21.2(T-Fix, E-Fix, E-FixBeta)와 정의 21.8–21.9(동형 재귀 `fold`/`unfold`)를 진술하고, 예 21.4를 추적한다.
* *공동 증명 · 30분.* 정리 21.6의 E-FixBeta 보존 경우를 증명하고, 정리 21.13에서 `fold`와 `unfold`의 경우를 검토한다.
* *증명 검토 · 20분.* 연습문제 21.4와 §21.8을 보고 `fix`와 음의 $`\mu`가 각각 어떻게 비종료를 일으키는지 비교한다. Lean 같은 증명 보조기는 귀납 타입에 엄격한 양의 출현을 강제하는 반면, OCaml이나 Haskell 같은 함수형 언어는 임의의 음의 재귀 타입을 허용하는 이유는 무엇인가?

# 해답과 더 읽을거리
%%%
tag := "ch21-solutions"
number := false
%%%

* *연습문제 21.1:* $`\Gamma=f{:}\mathsf{Nat}\to\mathsf{Nat},\,x{:}\mathsf{Nat}`로 두자. T-Var로 $`\Gamma\vdash x:\mathsf{Nat}`을 얻고, 따라서 T-IsZero로 $`\Gamma\vdash\mathsf{iszero}\ x:\mathsf{Bool}`, T-Pred로 $`\Gamma\vdash\mathsf{pred}\ x:\mathsf{Nat}`을 얻는다. T-Var로 $`\Gamma\vdash f:\mathsf{Nat}\to\mathsf{Nat}`이므로 T-App이 $`\Gamma\vdash f\,(\mathsf{pred}\ x):\mathsf{Nat}`을 준다. 여기에 T-Zero($`\Gamma\vdash 0:\mathsf{Nat}`)를 더해 T-If를 적용하면 $`\Gamma\vdash\mathsf{if}\ \mathsf{iszero}\ x\ \mathsf{then}\ 0\ \mathsf{else}\ f\,(\mathsf{pred}\ x):\mathsf{Nat}`이다. $`x`에 T-Abs를 적용해 $`f{:}\mathsf{Nat}\to\mathsf{Nat}\vdash\lambda x{:}\mathsf{Nat}.\ldots:\mathsf{Nat}\to\mathsf{Nat}`을 얻고, $`f`에 T-Abs를 한 번 더 적용해 $`\vdash G:(\mathsf{Nat}\to\mathsf{Nat})\to(\mathsf{Nat}\to\mathsf{Nat})`을 얻은 뒤, 뿌리에 T-Fix를 적용하면 $`\vdash K:\mathsf{Nat}\to\mathsf{Nat}`이다.
* *연습문제 21.2:* $`\mathsf{plus}=\mathsf{fix}\,(\lambda p{:}\mathsf{Nat}\to\mathsf{Nat}\to\mathsf{Nat}.\,\lambda m{:}\mathsf{Nat}.\,\lambda n{:}\mathsf{Nat}.\,\mathsf{if}\ \mathsf{iszero}\ m\ \mathsf{then}\ n\ \mathsf{else}\ \mathsf{succ}\ (p\,(\mathsf{pred}\ m)\,n))`.
* *연습문제 21.3:* $`\Gamma,x{:}T_1\vdash t_1:T_1`과 $`\Gamma,x{:}T_1\vdash t_2:T_2`를 가정한다(필요하면 $`x\notin\mathrm{dom}(\Gamma)`이 되도록 이름을 바꾼다. $`t_2`가 $`\Gamma`만으로 타입이 매겨졌다면 [18장](chapter-18/index.html)의 약화로 $`x{:}T_1`을 더한다). 첫째 전제에 T-Abs를 적용하면 $`\Gamma\vdash\lambda x{:}T_1.t_1:T_1\to T_1`이고, T-Fix로 $`\Gamma\vdash\mathsf{fix}\,(\lambda x{:}T_1.t_1):T_1`을 얻는다. 이것과 $`\Gamma,x{:}T_1\vdash t_2:T_2`에 T-Let을 적용하면 $`\Gamma\vdash\mathsf{let}\ x=\mathsf{fix}\,(\lambda x{:}T_1.t_1)\ \mathsf{in}\ t_2:T_2`이다. `let`이 없으면 T-Abs로 $`\Gamma\vdash\lambda x{:}T_1.t_2:T_1\to T_2`를 얻고 T-App으로 $`\Gamma\vdash(\lambda x{:}T_1.t_2)\,(\mathsf{fix}\,(\lambda x{:}T_1.t_1)):T_2`를 얻는다.
* *연습문제 21.4:* $`x{:}D` 아래에서 T-Unfold로 $`\mathsf{unfold}\,[D]\,x:D\to T`를 얻고, T-App으로 $`(\mathsf{unfold}\,[D]\,x)\,x:T`, T-Abs로 $`\vdash\omega:D\to T`를 얻는다. $`[X\mapsto D](X\to T)=D\to T`이므로 T-Fold로 $`\vdash\mathsf{fold}\,[D]\,\omega:D`이고 T-App으로 $`\vdash\Omega':T`이다. E-AppAbs 한 걸음으로 $`(\mathsf{unfold}\,[D]\,(\mathsf{fold}\,[D]\,\omega))\,(\mathsf{fold}\,[D]\,\omega)`가 되고, E-UnfldFld 위의 E-App1으로 $`\omega\,(\mathsf{fold}\,[D]\,\omega)=\Omega'`로 돌아온다.
* *연습문제 21.5:* 치환 보조정리([정리 18.11](chapter-18/index.html#ch18-s3))—$`x\notin\mathrm{dom}(\Gamma)`일 때 $`\Gamma,x{:}S\vdash u:T`와 $`\Gamma\vdash s:S`이면 $`\Gamma\vdash[x\mapsto s]u:T`—에서 두 형태 모두 항 변수를 묶지 않고 $`U=\mu X.T_1`은 닫힌 타입이므로 $`[x\mapsto s](\mathsf{fold}\,[U]\,t_1)=\mathsf{fold}\,[U]\,([x\mapsto s]t_1)`과 $`[x\mapsto s](\mathsf{unfold}\,[U]\,t_1)=\mathsf{unfold}\,[U]\,([x\mapsto s]t_1)`이 성립한다. T-Fold 경우에서는 $`T=U`이고 전제가 $`\Gamma,x{:}S\vdash t_1:[X\mapsto U]T_1`이므로, 귀납가정으로 $`\Gamma\vdash[x\mapsto s]t_1:[X\mapsto U]T_1`을 얻고 T-Fold로 $`\Gamma\vdash\mathsf{fold}\,[U]\,([x\mapsto s]t_1):U`를 얻는다. T-Unfold 경우에서는 $`T=[X\mapsto U]T_1`이고 전제가 $`\Gamma,x{:}S\vdash t_1:U`이므로, 귀납가정으로 $`\Gamma\vdash[x\mapsto s]t_1:U`를 얻고 T-Unfold로 $`\Gamma\vdash\mathsf{unfold}\,[U]\,([x\mapsto s]t_1):[X\mapsto U]T_1`을 얻는다.
* *연습문제 21.6:* 이름 호출에서는 B-App이 $`\Omega_{\mathsf{Nat}}`을 평가하지 않은 채 $`0`에 대입하므로 $`(\lambda y{:}\mathsf{Nat}.0)\,\Omega_{\mathsf{Nat}}\Downarrow 0`이다. 값 호출에서는 E-App2가 먼저 $`\Omega_{\mathsf{Nat}}`을 축약해야 하므로 E-FixBeta로 영원히 돈다.
* *연습문제 21.7:* $`F=T_1\to T_2`, $`D=\mu X.\,X\to F`, $`h=\lambda x{:}D.\,g\,(\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,x)\,x\,y):D\to F`로 두면 $`Z_{T_1,T_2}=\lambda g{:}F\to F.\,h\,(\mathsf{fold}\,[D]\,h)`가 타입을 가진다. 값 호출에서 $`Z_{T_1,T_2}`를 생성기 값 $`g`에 적용하면 $`g\,(\lambda y{:}T_1.\,(\mathsf{unfold}\,[D]\,(\mathsf{fold}\,[D]\,h))\,(\mathsf{fold}\,[D]\,h)\,y)`로 진행하며, 인자가 람다 값이므로 값 $`v:T_1`로 호출될 때까지 다시 펼쳐지지 않는다. $`(\mathsf{unfold}\,[D]\,x)\,x`를 η-확장하지 않으면 E-App2가 $`g`를 호출하기 전에 곧바로 $`(\mathsf{unfold}\,[D]\,(\mathsf{fold}\,[D]\,h))\,(\mathsf{fold}\,[D]\,h)`를 강제 평가해 무한 루프에 빠진다.
* *연습문제 21.8:* $`U=\mu X.\,\mathsf{Nat}\to X`로 두면 그 펼침은 $`\mathsf{Nat}\to U\equiv U`를 만족한다. 람다 추상 값 $`v=\lambda n{:}\mathsf{Nat}.\,\Omega_U`(예 21.5의 $`\Omega_U=\mathsf{fix}\,(\lambda y{:}U.y):U` 사용)를 택하자. T-Abs가 $`\vdash v:\mathsf{Nat}\to U`를 주고, 이어서 T-Eq가 $`\vdash v:U`를 준다. 즉 람다 추상이 $`\mu`-타입의 원소가 되며, 이는 동형 재귀 체계에서는 보조정리 21.12(c)가 금지하는 일이다. T-Eq는 _어느_ 항 형태의 유도 끝에나 올 수 있으므로($`\vdash v:\mathsf{Nat}\to U`조차 T-Abs만으로 유도할 수도, T-Abs 뒤에 $`U`를 거치는 T-Eq 두 번으로 유도할 수도 있다), 마지막 규칙이 더 이상 항의 맨 바깥 생성자로 고정되지 않아 구문 주도적 역전이 실패하고 $`\equiv`를 법으로 한 역전으로 대체해야 한다.
* *더 읽을거리:* Pierce, _Types and Programming Languages_, §11.11(`fix`와 `letrec`), 20장(동형 재귀와 동치 재귀 타입), 21장(공귀납법을 통한 동치 재귀 타입의 메타이론); Harper, _Practical Foundations for Programming Languages_, IV·VI부(일반 재귀와 재귀 타입).

# 출처와 형식화
%%%
tag := "ch21-notes"
number := false
%%%

`fix`, `letrec`, 재귀 타입 규칙은 Pierce, _Types and Programming Languages_, §11.11과 20–21장, 그리고 Harper, _Practical Foundations for Programming Languages_ 를 따른다. T-Fix와 카운트다운 $`K`는 [34장](chapter-34/index.html#ch34-s1)과 직접 연결된다. 이 장의 이름 붙은 네 결과는 모두 종이로만 증명했으며 아직 Lean으로 형식화되지 않았다.

* *정리 21.6 (`fix`가 있을 때의 진행과 보존):* 종이 증명만.
* *보조정리 21.7 (`fix`의 역전):* 종이 증명만.
* *보조정리 21.12 ($`\mu`의 역전과 정준형):* 종이 증명만.
* *정리 21.13 (동형 재귀 타입이 있을 때의 안전성):* 종이 증명만.
