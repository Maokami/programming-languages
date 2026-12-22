-- English SHA-256: 6342979e6567a62785434030531c506758a1f21960351cda2199f0563416b2a9
-- Terminology SHA-256: 88100254a379a3275000c9fa505d34f74b1759011f7e68c3d6b78710ccda3c6e
import PLBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "참조, 불변성, 값 제한" =>
%%%
tag := "ch25"
file := "chapter-25"
%%%

:::chapterGuide
*이 장에서.* 타입이 있는 언어에 가변 참조를 더하고, 저장소 타입 $`\Sigma`로 위치에 타입을 주며, 저장소가 자라는 동안에도 진행과 보존이 성립함을 증명하고, 공유가 값 제한과 $`\mathsf{Ref}\ T`의 불변성(invariance)을 모두 강제하는 이유를 보인다.

*17–24장의 한계.* 14–24장의 바인딩은 모두 불가변(immutable)이며, 어떤 타입 규칙도 할당으로 생기는 실행 시점 저장소 위치에 타입을 줄 수 없다.

*이어지는 내용.* [26장](chapter-26/index.html)은 암묵적 `let` 일반화를 System F의 명시적 양화사로 바꾼다. 이어서 [27장](chapter-27/index.html)은 비국소 제어를 더하고, [28장](chapter-28/index.html)은 선형·소유권 타입으로 명시적 해제 문제를 다룬다.
:::

1–5행의 구문 주도 언어에 가변 위치, 저장소 $`\mu`, 저장소 타입 $`\Sigma`를 더한다(C.6, 7행). 안전성 증명에는 T-Sub를 넣지 않는다. 값 제한 반례에서는 별도로 참조와 let 일반화를 결합한다. 아래 여덟 결과는 종이로 다루며 Lean 4 검증 항목은 없다. 값 제한을 적용한 전체 추론 언어의 안전성은 이 결과들의 범위 밖이다.

*Lean 4* · 종이 증명만 (보조정리·정리·따름정리 8개: 보조정리 25.5–25.8, 정리 25.9–25.10, 따름정리 25.11, 정리 25.12; [출처와 형식화](chapter-25/index.html#ch25-notes) 참조).

14–24장의 바인딩은 모두 _불가변_(immutable)이다. $`\mathsf{let}\ x=v`가 $`x` 자리에 $`v`를 치환하고 나면, $`x`가 가리키는 대상은 다시 바뀌지 않는다. 그러나 실제 언어에는 내용이 바뀌는 셀도 있다. C의 포인터, Java의 필드, OCaml의 `ref`, Rust의 `&mut`가 그렇다. 이런 언어에서는 두 변수가 한 셀을 가리킬 수 있다. 다음 프로그램을 보자.

$$`\mathsf{let}\ r=\mathsf{ref}\ 0\ \mathsf{in}\ \mathsf{let}\ q=r\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}r)`

쓰기는 $`q`를 거치고 읽기는 $`r`을 거친다. 그런데 읽은 결과는 $`\mathsf{succ}\ 0`이다. 이 프로그램은 첫 걸음을 내딛자마자 _위치_를 품게 된다. 17–24장의 어떤 타입 규칙도 위치에 타입을 주지 않는다.

이 장이 할 일은 세 가지다. 첫째, _저장소 타입_으로 위치에 타입을 주고, 한 걸음이 타입을 보존함을 증명한다. 할당하는 걸음도 예외가 아니다. 둘째, 공유가 앞에서 본 두 기능을 깨뜨림을 보인다. [23장](chapter-23/index.html)의 다형적 let을 그대로 두면 한 타입으로 쓰고 다른 타입으로 읽을 수 있다. [24장](chapter-24/index.html)에서 다룬 공변 서브타이핑을 그대로 두면 상위 타입으로 쓰고 하위 타입으로 읽을 수 있다. 셋째, 두 실패 각각에 처방을 준다. 다형성에는 _값 제한_을, 서브타이핑에는 $`\mathsf{Ref}\ T`의 _불변성_(invariance)을 준다.

# 위치와 저장소
%%%
tag := "ch25-s1"
%%%

## 동기: 저장소는 IMP 상태가 아니다
%%%
tag := "ch25-s1-motivation"
%%%

*정의 25.1 (참조, 위치, 저장소).* [C.6](lambda-card/index.html#lambda-c6)은 17–23장의 타입이 있는 언어에 다음을 더한다.

* 세 가지 항 형태: $`\mathsf{ref}\ t`는 새 셀을 할당하고, $`{!}t`는 셀을 읽고, $`t_1\mathrel{:=}t_2`는 셀에 쓴다.
* 타입 $`\mathsf{Ref}\ T`.
* 무한 집합에서 뽑는 _위치_ $`l`. 위치는 값이다. 위치는 평가 도중에만 생기므로 원시 프로그램에는 하나도 나타나지 않는다.

_저장소_ $`\mu`는 유한 부분 사상 $`\mathrm{Location}\rightharpoonup\mathrm{Value}`이다. 이제 한 걸음은 구성 사이의 관계 $`t\mid\mu\to t'\mid\mu'`이다. 새 계산 규칙은 다음과 같다.

$$`\frac{l\notin\mathrm{dom}(\mu)}{\mathsf{ref}\ v_1\mid\mu\to l\mid(\mu,l\mapsto v_1)}\;\textsf{E-RefV}\qquad\frac{\mu(l)=v}{{!}l\mid\mu\to v\mid\mu}\;\textsf{E-DerefLoc}\qquad\frac{l\in\mathrm{dom}(\mu)}{l\mathrel{:=}v_2\mid\mu\to\mathsf{unit}\mid[l\mapsto v_2]\mu}\;\textsf{E-Assign}`

여기에 합동 규칙 E-Ref, E-Deref, E-Assign1, E-Assign2가 따른다. 앞 장들의 모든 규칙은 저장소를 바꾸지 않고 넘기는 꼴로 다시 쓴다.

저장소를 1부의 상태와 혼동해서는 안 된다. 다음 표는 둘을 비교한다.

:::table +header
*
  * 축
  * IMP 상태 $`\sigma` (1–13장, [A.2](imp-card/index.html#imp-a2))
  * 저장소 $`\mu` (이 장)
*
  * 사상의 종류
  * 전체 함수 $`\mathrm{Name}\to\mathbb Z`
  * 정의역이 유한한 부분 사상 $`\mathrm{Location}\rightharpoonup\mathrm{Value}`
*
  * 시간에 따른 정의역
  * 고정: 처음부터 모든 변수에 값이 있다
  * $`\mathsf{ref}`가 할당할 때 자란다
*
  * 내용
  * 정수만
  * 함수와 다른 위치를 포함한 임의의 값
*
  * 별칭
  * 불가능: 이름마다 셀이 다르다
  * 두 변수가 같은 위치를 담을 수 있다
*
  * 타입
  * 필요 없다: 모두 정수다
  * 저장소 타입 $`\Sigma` (정의 25.3)
:::

## 손으로 따라가는 실행
%%%
tag := "ch25-s1-trace"
%%%

*예 25.2 (복사된 위치를 통한 별칭).* 첫머리의 프로그램은 $`\varnothing`에서 여섯 걸음을 간다. 순차 합성 $`t_1;t_2`는 $`(\lambda y{:}\mathsf{Unit}.t_2)\,t_1`의 줄임이다([C.3](lambda-card/index.html#lambda-c3)).

1. E-Let으로 들어 올린 E-RefV가 위치 $`l\notin\mathrm{dom}(\varnothing)`을 할당한다. 구성은 $`\mathsf{let}\ r=l\ \mathsf{in}\ \mathsf{let}\ q=r\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}r)\mid(\varnothing,l\mapsto 0)`이 된다.
2. E-LetV가 $`r` 자리에 $`l`을 치환해 $`\mathsf{let}\ q=l\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}l)`을 얻는다.
3. E-LetV가 $`q` 자리에 $`l`을 치환해 $`(\lambda y{:}\mathsf{Unit}.{!}l)\,(l\mathrel{:=}\mathsf{succ}\ 0)`을 얻는다. 2·3단계는 저장소 $`(\varnothing,l\mapsto 0)`을 그대로 둔다.
4. E-App2로 들어 올린 E-Assign이 셀에 쓴다: $`(\lambda y{:}\mathsf{Unit}.{!}l)\,\mathsf{unit}\mid(\varnothing,l\mapsto\mathsf{succ}\ 0)`.
5. E-AppAbs로 $`{!}l`을 얻는다.
6. E-DerefLoc가 셀을 읽어 $`\mathsf{succ}\ 0\mid(\varnothing,l\mapsto\mathsf{succ}\ 0)`을 얻는다.

2·3단계가 복사하는 것은 셀이 아니라 _위치_다. 그래서 4단계의 쓰기와 6단계의 읽기는 같은 셀에 닿는다. 프로그램이 $`q`를 $`\mathsf{ref}\ ({!}r)`에 묶는다고 해 보자. 그러면 두 번째 할당이 다른 위치에 셀을 만들고, 쓰기는 그 셀로 가며, 읽기는 $`0`을 돌려준다(연습문제 25.1). 두 프로그램 모두 타입이 Nat이다. 둘을 가르는 것은 타입이 아니라 셀의 개수다.

## 셀에서 타입을 읽어 내면 안 되는 이유
%%%
tag := "ch25-s1-store-typing"
%%%

1단계 뒤에 $`l`의 타입은 무엇이어야 하는가? 셀에 $`0`이 있으므로 $`\mathsf{Ref}\ \mathsf{Nat}`이 자연스러운 답이다. 그러나 셀에서 타입을 읽어 내는 방식은 두 가지로 실패한다.

* 항의 타입이 저장소에 의존하게 되는데, 저장소는 쓰기마다 바뀐다.
* 셀이 자기 위치를 언급할 수 있다. 프로그램 $`\mathsf{let}\ r=\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y)\ \mathsf{in}\ r\mathrel{:=}(\lambda y{:}\mathsf{Unit}.({!}r)\,y)`는 저장소 $`(\varnothing,l\mapsto\lambda y{:}\mathsf{Unit}.({!}l)\,y)`로 끝난다. 내용에서 $`l`의 타입을 얻으려면 이 람다 추상에 타입을 주어야 한다. 그런데 이 람다 추상은 $`l`을 품고 있어 다시 같은 셀로 돌아가게 하므로, 타입 유도가 끝나지 않는다.

*정의 25.3 (저장소 타입, T-Loc, 타입이 맞는 저장소).* _저장소 타입_(store typing) $`\Sigma`는 위치에서 타입으로 가는 유한 사상이다. (이 $`\Sigma`는 IMP 상태의 집합과 무관하다.) 타입 판단은 $`\Gamma\mid\Sigma\vdash t:T`가 된다. 앞의 모든 규칙은 $`\Sigma`를 바꾸지 않고 넘기며, 새 규칙은 다음과 같다.

$$`\frac{\Sigma(l)=T_1}{\Gamma\mid\Sigma\vdash l:\mathsf{Ref}\ T_1}\;\textsf{T-Loc}\qquad\frac{\Gamma\mid\Sigma\vdash t_1:T_1}{\Gamma\mid\Sigma\vdash\mathsf{ref}\ t_1:\mathsf{Ref}\ T_1}\;\textsf{T-Ref}`

$$`\frac{\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_1}{\Gamma\mid\Sigma\vdash{!}t_1:T_1}\;\textsf{T-Deref}\qquad\frac{\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_1\quad\Gamma\mid\Sigma\vdash t_2:T_1}{\Gamma\mid\Sigma\vdash t_1\mathrel{:=}t_2:\mathsf{Unit}}\;\textsf{T-Assign}`

두 조건 $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`와, 모든 $`l\in\mathrm{dom}(\mu)`에 대해 $`\Gamma\mid\Sigma\vdash\mu(l):\Sigma(l)`이 성립할 때, 저장소 $`\mu`는 $`\Gamma`와 $`\Sigma` 아래에서 _타입이 맞는다_(well typed)고 하고 $`\Gamma\mid\Sigma\vdash\mu`로 쓴다.

T-Loc은 $`\Sigma`만 읽고 저장소는 결코 읽지 않는다. 저장된 값은 $`\Sigma` 전체 아래에서 타입을 받으므로, 저장된 값이 자기 위치를 언급해도 된다. $`\Sigma_c=(\varnothing,l{:}\mathsf{Unit}\to\mathsf{Unit})`, $`\Gamma_y=(\varnothing,y{:}\mathsf{Unit})`라 하자. 다음 유한 유도는 순환 저장소가 $`\Sigma_c` 아래에서 타입이 맞음을 보인다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{\Sigma_c(l)=\mathsf{Unit}\to\mathsf{Unit}}{\Gamma_y\mid\Sigma_c\vdash l:\mathsf{Ref}\ (\mathsf{Unit}\to\mathsf{Unit})}\;\textsf{T-Loc}}{\Gamma_y\mid\Sigma_c\vdash{!}l:\mathsf{Unit}\to\mathsf{Unit}}\;\textsf{T-Deref}\qquad\dfrac{y{:}\mathsf{Unit}\in\Gamma_y}{\Gamma_y\mid\Sigma_c\vdash y:\mathsf{Unit}}\;\textsf{T-Var}}{\Gamma_y\mid\Sigma_c\vdash({!}l)\,y:\mathsf{Unit}}\;\textsf{T-App}}{\varnothing\mid\Sigma_c\vdash\lambda y{:}\mathsf{Unit}.({!}l)\,y:\mathsf{Unit}\to\mathsf{Unit}}\;\textsf{T-Abs}`

정의의 뜻을 굳히는 확인을 두 가지 더 해 두자. 저장소 $`(\varnothing,l\mapsto 0)`은 $`(\varnothing,l{:}\mathsf{Nat})` 아래에서 타입이 맞는다. $`(\varnothing,l{:}\mathsf{Bool})` 아래에서는 타입이 맞지 않는데, $`0`의 타입이 Bool이 아니기 때문이다. $`\varnothing` 아래에서도 타입이 맞지 않는데, 정의역이 다르기 때문이다.

*정의 25.4 (저장소 타입의 확장).* $`\Sigma\subseteq\Sigma'`는 $`\mathrm{dom}(\Sigma)\subseteq\mathrm{dom}(\Sigma')`이고 모든 $`l\in\mathrm{dom}(\Sigma)`에 대해 $`\Sigma'(l)=\Sigma(l)`임을 뜻한다. 확장은 위치를 더할 수는 있지만, 이미 있는 위치의 타입을 바꿀 수는 없다.

정의 25.4가 이 장의 _저장소 단조성_ 규율이다. 어떤 평가를 따라가든 저장소 타입은 자라기만 하고, 한번 타입을 얻은 위치는 그 타입을 영원히 유지한다. §25.4에서는 이 사실 하나가 값 제한과 $`\mathsf{Ref}`의 불변성을 모두 설명함을 보인다.

# 역전, 약화, 갱신
%%%
tag := "ch25-s2"
%%%

C.6의 항 형태마다 그 꼴을 결론으로 갖는 타입 규칙은 정확히 하나다. 예를 들어 $`\varnothing\mid\varnothing\vdash\mathsf{ref}\ 0:T`의 유도는 T-Ref로 끝나야 한다. 그 전제는 $`0`의 타입을 주므로 T-Zero로 끝나고, 따라서 $`T=\mathsf{Ref}\ \mathsf{Nat}`이다. [17장의 역전](chapter-17/index.html#ch17-s2)에서처럼 항의 형태에서 전제를 읽어 낸다.

*보조정리 25.5 (참조에 대한 역전).* 모든 $`\Gamma`, $`\Sigma`, $`T`, 항 $`t_1,t_2`, 위치 $`l`에 대해 다음이 성립한다.

* (a) $`\Gamma\mid\Sigma\vdash l:T`이면 $`l\in\mathrm{dom}(\Sigma)`이고 $`T=\mathsf{Ref}\ \Sigma(l)`이다.
* (b) $`\Gamma\mid\Sigma\vdash\mathsf{ref}\ t_1:T`이면 $`T=\mathsf{Ref}\ T_1`이고 $`\Gamma\mid\Sigma\vdash t_1:T_1`인 타입 $`T_1`이 존재한다.
* (c) $`\Gamma\mid\Sigma\vdash{!}t_1:T`이면 $`\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T`이다.
* (d) $`\Gamma\mid\Sigma\vdash t_1\mathrel{:=}t_2:T`이면 $`T=\mathsf{Unit}`이고, $`\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_{11}`이며 $`\Gamma\mid\Sigma\vdash t_2:T_{11}`인 타입 $`T_{11}`이 존재한다.

*증명.* 결론이 이 꼴인 타입 규칙은 각각 T-Loc, T-Ref, T-Deref, T-Assign뿐이다. 역전([1장](chapter-01/index.html#ch01-s4))에 따라 가정의 유도는 그 규칙으로 끝난다. 규칙의 결론이 $`T`를 정하고, 그 전제가 나머지 주장이다. $`\square`

한 걸음은 저장소 타입에 위치를 더할 수 있다. 그 걸음 전에 타입을 받은 항은 타입을 유지해야 한다. $`\Sigma_1=(\varnothing,l_1{:}\mathsf{Nat})`, $`\Sigma_2=(\Sigma_1,l_2{:}\mathsf{Bool})`라 하자. T-Loc, T-Deref, T-Succ로 $`\varnothing\mid\Sigma_1\vdash\mathsf{succ}\ ({!}l_1):\mathsf{Nat}`을 얻는다. $`\Sigma_2` 아래에서도 같은 세 규칙으로 같은 판단을 얻는다. T-Loc 잎이 읽는 값이 $`\Sigma_2(l_1)=\Sigma_1(l_1)=\mathsf{Nat}`이기 때문이다. $`(\varnothing,l_1{:}\mathsf{Bool})` 아래에서는 이 항에 타입이 없다. 이 사상은 기존 바인딩을 바꾸므로 $`\Sigma_1`의 확장이 아니다.

*보조정리 25.6 (저장소 약화 / 단조성).* 모든 $`\Gamma`, $`\Sigma`, $`\Sigma'`, $`t`, $`T`에 대해, $`\Gamma\mid\Sigma\vdash t:T`이고 $`\Sigma\subseteq\Sigma'`이면 $`\Gamma\mid\Sigma'\vdash t:T`이다.

*증명 전략.* $`\Sigma\subseteq\Sigma'`를 고정하고 타입 유도에 대해 귀납한다. $`\Sigma`를 읽는 규칙은 T-Loc뿐이고, 정의 25.4가 그 자리에서 같은 타입을 읽음을 보장한다. T-Abs의 전제에서는 문맥이 바뀌므로 귀납 성질은 임의의 $`\Gamma`에 대해 진술한다.

*증명.* $`\Sigma\subseteq\Sigma'`를 고정한다. 유도 $`D:\Gamma\mid\Sigma\vdash t:T`에 대해 다음과 같이 정의하자.

$$`P(D)\coloneqq\Gamma\mid\Sigma'\vdash t:T.`

$`D`에 대한 귀납으로 모든 $`D`에 대해 $`P(D)`를 증명한다.

1. T-Loc인 경우. $`t=l`, $`l\in\mathrm{dom}(\Sigma)`, $`T=\mathsf{Ref}\ \Sigma(l)`이다. 정의 25.4에서 $`\Sigma'(l)=\Sigma(l)`을 얻는다. 그러면 T-Loc으로 $`\Gamma\mid\Sigma'\vdash l:\mathsf{Ref}\ \Sigma(l)`을 얻는다.
2. 전제가 $`D_1,\dots,D_k`인 그 밖의 규칙인 경우. 귀납가정은 $`P(D_1),\dots,P(D_k)`이고, 각각 자기 전제의 문맥에서 읽는다. 예컨대 T-Abs에서 귀납가정은 $`P(D_1)=(\Gamma,x{:}T_1\mid\Sigma'\vdash t_2:T_2)`이다.
3. 이 규칙들은 $`\Sigma`를 들여다보지도 바꾸지도 않는다. 귀납가정의 결론에 같은 규칙을 적용하면 $`\Gamma\mid\Sigma'\vdash t:T`를 얻는다. $`\square`

쓰기는 저장소 타입을 유지한다. 예 25.2의 4단계는 타입이 Nat인 셀에서 $`0`을 $`\mathsf{succ}\ 0`으로 바꾼다. T-Assign은 $`t_2`의 타입이 $`\Sigma(l)`일 때에만 $`l\mathrel{:=}t_2`를 허용한다. $`(\varnothing,l{:}\mathsf{Nat})` 아래에서는 $`l\mathrel{:=}\mathsf{true}`를 거부한다.

*보조정리 25.7 (저장소 갱신).* 모든 $`\Gamma`, $`\Sigma`, $`\mu`, $`l`, $`v`, $`T`에 대해, $`\Gamma\mid\Sigma\vdash\mu`이고 $`\Sigma(l)=T`이며 $`\Gamma\mid\Sigma\vdash v:T`이면 $`\Gamma\mid\Sigma\vdash[l\mapsto v]\mu`이다.

*증명.*

1. $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`이므로 갱신이 정의되고, $`\mathrm{dom}([l\mapsto v]\mu)=\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`이다.
2. $`l'\in\mathrm{dom}(\mu)`라 하자. $`l'=l`이면 셀에 $`v`가 있고, 가정에서 $`\Gamma\mid\Sigma\vdash v:\Sigma(l)`이 성립한다.
3. $`l'\neq l`이면 셀에는 여전히 $`\mu(l')`이 있고, $`\mu`의 타입이 맞으므로 $`\Gamma\mid\Sigma\vdash\mu(l'):\Sigma(l')`이 성립한다. $`\square`

# 진행과 보존
%%%
tag := "ch25-s3"
%%%

$`\Sigma_1=(\varnothing,l{:}\mathsf{Nat})`라 하자. 그러면 $`\varnothing\mid\Sigma_1\vdash{!}l:\mathsf{Nat}`이다. 저장소 $`(\varnothing,l\mapsto 0)`에서 항 $`{!}l`은 E-DerefLoc로 $`0`이 된다. 저장소 $`\varnothing`에서는 값도 아니고 걸음도 없다. E-DerefLoc에는 $`l`에 있는 셀이 필요하기 때문이다. 그런데 저장소 $`\varnothing`은 $`\Sigma_1` 아래에서 타입이 맞지 않는다. 따라서 진행 정리는 타입이 맞는 저장소를 가정해야 하고, Ref 값의 정준형은 $`\Sigma`를 그 저장소와 이어야 한다.

*보조정리 25.8 (정준형).* $`v`를 값, $`\Sigma`를 저장소 타입이라 하자.

* (a) $`\varnothing\mid\Sigma\vdash v:\mathsf{Ref}\ T_1`이면 $`v`는 $`\Sigma(l)=T_1`인 위치 $`l`이다.
* (b) $`v`가 위치이면, $`\mathsf{Bool}`, $`\mathsf{Nat}`, $`T_1\to T_2`, $`\mathsf{Unit}`, $`T_1\times T_2`, $`T_1+T_2` 꼴의 어떤 타입 $`T`에 대해서도 $`\varnothing\mid\Sigma\vdash v:T`는 성립하지 않는다.

*증명.* (b) 보조정리 25.5(a)에 따라 위치의 타입은 모두 $`\mathsf{Ref}\ \Sigma(l)` 꼴이다. (a) 값의 문법에 따라 $`v`는 불 값, 수 값, 람다 추상, $`\mathsf{unit}`, 쌍, 주입, 위치 가운데 하나다. 위치가 아닌 형태에 타입을 주는 규칙은 T-True, T-False, T-Zero, T-Succ, T-Abs, T-Unit, T-Pair, T-Inl, T-Inr이다. 이 가운데 어느 것도 Ref 타입을 결론으로 내지 않으므로 $`v`는 위치 $`l`이다. 그러면 보조정리 25.5(a)에서 $`\mathsf{Ref}\ T_1=\mathsf{Ref}\ \Sigma(l)`, 곧 $`\Sigma(l)=T_1`을 얻는다. $`\square`

(b)에 따라 [C.8](lambda-card/index.html#lambda-c8)의 1–5행 정준형 보조정리는 증명을 그대로 유지한다. 새로운 종류의 값은 결코 그 타입들을 갖지 않기 때문이다.

*정리 25.9 (진행).* 모든 항 $`t`, 타입 $`T`, 저장소 타입 $`\Sigma`에 대해, $`\varnothing\mid\Sigma\vdash t:T`이면 $`t`가 값이거나, 아니면 $`\varnothing\mid\Sigma\vdash\mu`인 모든 저장소 $`\mu`에 대해 $`t\mid\mu\to t'\mid\mu'`인 $`t'`과 $`\mu'`이 존재한다.

*증명 전략.* [19장의 진행](chapter-19/index.html#ch19-s3)에서처럼 타입 유도에 대해 귀납한다. 귀납은 문맥이 임의의 형태인 타입 유도를 대상으로 한다. 진행의 결론을 이끌 때는 문맥이 비었다는 조건 $`\Gamma=\varnothing`을 가정한다. 저장소가 유한하므로 새 위치를 고를 수 있다. 읽거나 쓸 위치가 저장소의 정의역 $`\mathrm{dom}(\mu)`에 속함은 저장소의 타입이 맞다는 전제에서 얻는다.

*증명.* $`\Sigma`를 고정한다. $`D:\Gamma\mid\Sigma\vdash t:T`에 대해 다음과 같이 정의하자.

$$`P(D)\coloneqq(\Gamma=\varnothing)\Rightarrow\bigl(t\ \text{is a value}\ \lor\ \forall\mu,\ (\varnothing\mid\Sigma\vdash\mu)\Rightarrow\exists t',\mu',\ t\mid\mu\to t'\mid\mu'\bigr).`

$`D`에 대한 귀납으로 $`P(D)`를 증명한다. 1–5행의 경우는 17–21장과 23장의 경우에 저장소를 넘기는 것만 더한 것이다. 그 경우들이 정준형을 쓰는 자리마다 보조정리 25.8(b)가 위치를 배제한다. 아래의 새 경우마다 $`\Gamma=\varnothing`을 가정하고 $`\varnothing\mid\Sigma\vdash\mu`인 $`\mu`를 고정한다.

1. T-Loc: $`t=l`은 값이다.
2. T-Ref: $`t=\mathsf{ref}\ t_1`. $`t_1`이 값 $`v_1`이면 $`l\notin\mathrm{dom}(\mu)`를 고른다. $`\mathrm{dom}(\mu)`는 유한하고 위치는 무한히 많으므로 그런 $`l`이 존재한다. 그러면 E-RefV가 적용된다. 그렇지 않으면 귀납가정에서 $`t_1\mid\mu\to t_1'\mid\mu'`을 얻고, E-Ref가 적용된다.
3. T-Deref: $`\varnothing\mid\Sigma\vdash t_1:\mathsf{Ref}\ T`인 $`t={!}t_1`. $`t_1`이 걸음을 내딛으면 E-Deref가 적용된다. $`t_1`이 값이면, 보조정리 25.8(a)에 따라 그것은 위치 $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`이다. 따라서 $`\mu(l)`이 정의되고 E-DerefLoc가 적용된다.
4. T-Assign: $`t=t_1\mathrel{:=}t_2`. $`t_1`이 걸음을 내딛으면 E-Assign1이 적용된다. $`t_1`이 값이고 $`t_2`가 걸음을 내딛으면 E-Assign2가 적용된다. 둘 다 값이면, 보조정리 25.8(a)에 따라 $`t_1`은 위치 $`l\in\mathrm{dom}(\mu)`이고 E-Assign이 적용된다. $`\square`

보존 정리는 저장소 타입이 자라도록 허용해야 한다. 첫머리의 프로그램은 $`\varnothing` 아래에서 타입이 Nat이다. 1단계 뒤의 항은 $`l`을 품으므로, $`l`에 타입을 주는 저장소 타입 아래에서만 타입을 갖는다. $`\Sigma_1=(\varnothing,l{:}\mathsf{Nat})` 아래에서 그 타입은 Nat이고, 저장소 $`(\varnothing,l\mapsto 0)`도 타입이 맞는다. 2–6단계는 $`\Sigma_1`을 유지한다.

*정리 25.10 (저장소 타입을 갖춘 보존).* 모든 $`\Gamma`, $`\Sigma`, $`\mu`, $`t`, $`t'`, $`\mu'`, $`T`에 대해, $`\Gamma\mid\Sigma\vdash t:T`이고 $`\Gamma\mid\Sigma\vdash\mu`이며 $`t\mid\mu\to t'\mid\mu'`이면, $`\Sigma\subseteq\Sigma'`, $`\Gamma\mid\Sigma'\vdash t':T`, $`\Gamma\mid\Sigma'\vdash\mu'`을 모두 만족하는 저장소 타입 $`\Sigma'`이 존재한다.

*증명 전략.* 타입 유도가 아니라 평가 유도에 대해 귀납한다. $`\Sigma`와 $`T`를 고정한 단순 귀납은 실패한다. 합동 경우에 걸음을 내딛는 부분항은 _다른_ 타입을 가지며, 그 걸음은 다른 저장소 타입 아래에서 일어날 수 있다. 그래서 [17장의 보존](chapter-17/index.html#ch17-s3)에서처럼 $`\Sigma`와 $`T`를 모두 귀납 성질 안에서 전칭 양화한다. 존재 양화된 $`\Sigma'`이 보조정리 25.6과 함께 형제 부분항들을 할당 너머로 옮긴다.

*증명.* $`\Gamma`를 고정한다. $`E:t\mid\mu\to t'\mid\mu'`에 대해 다음과 같이 정의하자.

$$`Q(E)\coloneqq\forall\Sigma,T,\ (\Gamma\mid\Sigma\vdash t:T\ \land\ \Gamma\mid\Sigma\vdash\mu)\Rightarrow\exists\Sigma',\ \Sigma\subseteq\Sigma'\ \land\ \Gamma\mid\Sigma'\vdash t':T\ \land\ \Gamma\mid\Sigma'\vdash\mu'.`

$`E`에 대한 귀납으로 $`Q(E)`를 증명한다.

_E-RefV인 경우._ $`t=\mathsf{ref}\ v_1`, $`t'=l`, $`\mu'=(\mu,l\mapsto v_1)`이고 $`l\notin\mathrm{dom}(\mu)`이다. 귀납가정은 없다.

1. $`\Sigma`와 $`T`를 고정한다. $`D:\Gamma\mid\Sigma\vdash\mathsf{ref}\ v_1:T`와 $`\Gamma\mid\Sigma\vdash\mu`를 가정한다.
2. $`D`에 보조정리 25.5(b)를 적용하면 $`T=\mathsf{Ref}\ T_1`이고 $`\Gamma\mid\Sigma\vdash v_1:T_1`인 타입 $`T_1`을 얻는다.
3. _(새 위치 조건.)_ 저장소의 타입이 맞으므로 $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`이고, 따라서 $`l\notin\mathrm{dom}(\Sigma)`이다. 그러므로 $`\Sigma'\coloneqq(\Sigma,l{:}T_1)`이 정의되고 $`\Sigma\subseteq\Sigma'`이다.
4. $`\Sigma'(l)=T_1`이므로 T-Loc으로 $`\Gamma\mid\Sigma'\vdash l:\mathsf{Ref}\ T_1`, 곧 $`\Gamma\mid\Sigma'\vdash t':T`를 얻는다.
5. 정의역이 일치한다: $`\mathrm{dom}(\mu')=\mathrm{dom}(\mu)\cup\{l\}=\mathrm{dom}(\Sigma)\cup\{l\}=\mathrm{dom}(\Sigma')`.
6. _(새 셀.)_ $`\mu'(l)=v_1`이고 $`\Sigma'(l)=T_1`이다. 2단계와 3단계에 보조정리 25.6을 적용하면 $`\Gamma\mid\Sigma'\vdash v_1:T_1`을 얻는다.
7. _(기존 셀.)_ $`l'\in\mathrm{dom}(\mu)`에 대해 $`\mu'(l')=\mu(l')`이고 $`\Sigma'(l')=\Sigma(l')`이다. 가정에서 $`\Gamma\mid\Sigma\vdash\mu(l'):\Sigma(l')`을 얻고, 보조정리 25.6에서 $`\Gamma\mid\Sigma'\vdash\mu(l'):\Sigma'(l')`을 얻는다.
8. 5–7단계에서 $`\Gamma\mid\Sigma'\vdash\mu'`을 얻는다. 3·4단계와 합치면 $`Q(E)`가 증명된다.

_E-DerefLoc인 경우._ $`t={!}l`, $`t'=\mu(l)`, $`\mu'=\mu`이다.

1. 보조정리 25.5(c)와 (a)에서 $`\Sigma(l)=T`를 얻는다.
2. 저장소의 타입이 맞으므로 $`\Gamma\mid\Sigma\vdash\mu(l):T`이다.
3. $`\Sigma'=\Sigma`로 잡는다.

_E-Assign인 경우._ $`t=l\mathrel{:=}v_2`, $`t'=\mathsf{unit}`, $`\mu'=[l\mapsto v_2]\mu`이다.

1. 보조정리 25.5(d)와 (a)에서 $`T=\mathsf{Unit}`, $`\Sigma(l)=T_{11}`, $`\Gamma\mid\Sigma\vdash v_2:T_{11}`을 얻는다.
2. T-Unit이 $`\mathsf{unit}`에 타입을 준다.
3. 보조정리 25.7에서 $`\Gamma\mid\Sigma\vdash[l\mapsto v_2]\mu`를 얻는다.
4. $`\Sigma'=\Sigma`로 잡는다. 쓰기는 저장소의 내용만 바꾸고 정의역은 바꾸지 않으며, T-Assign은 새 값이 기존 타입 $`\Sigma(l)`을 갖도록 강제했다.

_E-Assign1인 경우._ $`t=t_1\mathrel{:=}t_2`이고 $`t'=t_1'\mathrel{:=}t_2`이다. 전제는 $`E_1:t_1\mid\mu\to t_1'\mid\mu'`이고, 귀납가정은 다음과 같다.

$$`Q(E_1):\ \forall\Sigma_0,S,\ (\Gamma\mid\Sigma_0\vdash t_1:S\land\Gamma\mid\Sigma_0\vdash\mu)\Rightarrow\exists\Sigma',\ \Sigma_0\subseteq\Sigma'\land\Gamma\mid\Sigma'\vdash t_1':S\land\Gamma\mid\Sigma'\vdash\mu'.`

1. 보조정리 25.5(d)에서 $`T=\mathsf{Unit}`, $`\Gamma\mid\Sigma\vdash t_1:\mathsf{Ref}\ T_{11}`, $`\Gamma\mid\Sigma\vdash t_2:T_{11}`을 얻는다.
2. $`Q(E_1)`을 $`\Sigma_0=\Sigma`, $`S=\mathsf{Ref}\ T_{11}`로 구체화한다. $`T`와 다른 타입으로 이렇게 구체화해야 하므로 $`T`를 양화해야 한다. 그 결과 $`\Gamma\mid\Sigma'\vdash t_1':\mathsf{Ref}\ T_{11}`이고 $`\Gamma\mid\Sigma'\vdash\mu'`인 $`\Sigma'\supseteq\Sigma`를 얻는다.
3. 보조정리 25.6에서 $`\Gamma\mid\Sigma'\vdash t_2:T_{11}`을 얻는다.
4. T-Assign으로 $`\Gamma\mid\Sigma'\vdash t':\mathsf{Unit}`을 얻는다.

E-Assign2, E-Ref, E-Deref도 같은 방식으로 다룬다. E-Assign2에서 보조정리 25.6으로 다시 타입을 주는 형제는 값 $`v_1`이다.

_1–5행._ 앞의 계산 규칙은 모두 저장소를 그대로 두므로 $`\Sigma'=\Sigma`로 잡는다. E-AppAbs, E-CaseInl, E-CaseInr, E-LetV는 $`\Sigma`를 고정한 채 치환 보조정리([18장, 정리 18.11](chapter-18/index.html#ch18-s3))를 쓴다. 그 증명과 그 증명이 쓰는 약화 보조정리의 증명에는 T-Loc, T-Ref, T-Deref, T-Assign 경우가 더해진다. T-Loc 경우는 $`[x\mapsto s]l=l`이고 T-Loc이 문맥을 읽지 않으므로 바로 끝난다. 앞의 합동 규칙은 모두 E-Assign1처럼 다룬다. 주어진 $`\Sigma`와 $`T`에서 $`Q(E)`를 적용하면 증명이 끝난다. $`\square`

*따름정리 25.11 (저장소를 갖춘 안전성).* $`\varnothing\mid\Sigma\vdash t:T`, $`\varnothing\mid\Sigma\vdash\mu`, $`t\mid\mu\to^*t'\mid\mu'`이면, $`t'`이 값이거나 $`t'\mid\mu'`이 한 걸음을 내딛는다. 특히 $`\Sigma=\mu=\varnothing`으로 잡으면 모든 프로그램에 대해 이것이 성립한다.

*증명.* $`T`를 고정한다. 경로 $`\pi:t\mid\mu\to^*t'\mid\mu'`([A.6](imp-card/index.html#imp-a6))에 대해 다음과 같이 두자.

$$`R(\pi)\coloneqq\forall\Sigma,\ (\varnothing\mid\Sigma\vdash t:T\land\varnothing\mid\Sigma\vdash\mu)\Rightarrow\exists\Sigma',\ \varnothing\mid\Sigma'\vdash t':T\land\varnothing\mid\Sigma'\vdash\mu'.`

1. 걸음마다 저장소 타입이 커질 수 있으므로 저장소 타입을 $`R(\pi)` 안에서 양화한다.
2. 빈 경로이면 $`\Sigma'=\Sigma`로 잡는다.
3. 경로 $`t\mid\mu\to t_1\mid\mu_1\to^*t'\mid\mu'`이면, $`\Gamma=\varnothing`에서 정리 25.10을 적용해 $`t_1`과 $`\mu_1`에 타입을 주는 $`\Sigma_1\supseteq\Sigma`를 얻는다. $`\Sigma_1`에서 귀납가정을 적용하면 원하는 $`\Sigma'`을 얻는다.
4. 마지막 $`\Sigma'`에서 정리 25.9를 적용하면 증명이 끝난다. $`\square`

[C.8](lambda-card/index.html#lambda-c8)의 *7행 · 참조 · 25장*:

* _정준형:_ 보조정리 25.8.
* _진행:_ 유한성이 보장하는 새 위치의 존재와 $`l\in\mathrm{dom}(\Sigma)=\mathrm{dom}(\mu)`.
* _보존:_ E-RefV는 $`\Sigma`를 확장한다. E-Assign은 보조정리 25.7을 쓴다. 합동 규칙은 보조정리 25.6을 쓴다.

이 장부터 1–5행은 저장소 꼴로 다시 진술한다. `Top`과 T-Sub가 들어간 서브타이핑([24장](chapter-24/index.html))은 독립 확장으로 다루고 25–26장은 구문 주도 체계로 돌아오므로, 여기서는 6행을 건너뛴다.

# 단조 저장소 타입, 불변성, 값 제한
%%%
tag := "ch25-s4"
%%%

## 동기: 공유는 앞서 본 두 타입 기법을 무너뜨린다
%%%
tag := "ch25-s4-motivation"
%%%

정리 25.10은 $`\Sigma`가 _단조_이기에 성립한다. 곧 모든 위치는 하나의 타입을 영원히 유지한다(정의 25.4). 한 셀을 두 가지 다른 타입으로 보게 허용하는 타입 규칙은 어느 것이든 이 단조성과 모순된다. 그런 규칙 두 가지를 이미 알고 있다.

## 다형성: 고전적인 건전성 붕괴
%%%
tag := "ch25-s4-poly"
%%%

[23장](chapter-23/index.html#ch23-s2)에서 항 $`\mathsf{let}\ \mathit{id}=\lambda x.x\ \mathsf{in}\ \{\mathit{id}\ 0,\mathit{id}\ \mathsf{true}\}`는 $`\mathit{id}`에 스킴 $`\forall X.X\to X`를 준다. 잠시 T-LetGen이 _모든_ 오른쪽 항을 일반화할 수 있다고 가정하고, 다음 항을 생각하자.

$$`u=\mathsf{let}\ r=\mathsf{ref}\ (\lambda x.x)\ \mathsf{in}\ (r\mathrel{:=}(\lambda x.\mathsf{succ}\ x);\ ({!}r)\ \mathsf{true}).`

*정리 25.12 (값이 아닌 항의 일반화는 건전하지 않다).* T-LetGen이 모든 오른쪽 항에 대해 타입 변수를 양화할 수 있다면, $`\vdash u:\mathsf{Bool}`이고 $`u\mid\varnothing\to^*\mathsf{succ}\ \mathsf{true}\mid(\varnothing,l\mapsto\lambda x.\mathsf{succ}\ x)`이다. 마지막 항 $`\mathsf{succ}\ \mathsf{true}`는 막힌 항이다. 따라서 이 규칙을 둔 추론 형태에서는 안전성이 무너진다.

*증명 전략.* 서로 독립인 두 계산, 곧 타입 유도 하나와 평가 경로 하나로 이루어진다. 타입 유도는 하나의 스킴을 두 번 인스턴스화한다. 평가는 두 인스턴스가 같은 셀을 가리킴을 보인다.

*증명.* 먼저 타입이다. $`\Gamma_r=(\varnothing,r{:}\forall X.\mathsf{Ref}\ (X\to X))`로 쓴다.

1. 매개변수 타입이 $`X`인 주석 없는 T-Abs와 이어지는 T-Ref로 $`\vdash\mathsf{ref}\ (\lambda x.x):\mathsf{Ref}\ (X\to X)`를 얻는다. $`X\notin\mathrm{FV}(\varnothing)`이므로 23장의 일반화 조건이 성립하고, T-LetGen이 $`r{:}\forall X.\mathsf{Ref}\ (X\to X)`를 묶는다.
2. $`X\mapsto\mathsf{Nat}`인 T-VarInst와 T-Assign으로 $`\Gamma_r\vdash r\mathrel{:=}(\lambda x.\mathsf{succ}\ x):\mathsf{Unit}`을 얻는다.
3. $`X\mapsto\mathsf{Bool}`인 T-VarInst에 이어 T-Deref, T-True, T-App으로 $`\Gamma_r\vdash({!}r)\ \mathsf{true}:\mathsf{Bool}`을 얻는다.
4. 순차 합성의 타입과 T-LetGen으로 $`\vdash u:\mathsf{Bool}`을 얻는다.

다음은 $`\varnothing`에서 시작하는 평가다.

5. E-Let 아래의 E-RefV가 $`l\mapsto\lambda x.x`를 할당한다.
6. E-LetV가 $`r`의 두 출현 모두에 _같은_ $`l`을 치환한다.
7. E-App2 아래의 E-Assign이 $`l`에 $`\lambda x.\mathsf{succ}\ x`를 저장한다.
8. E-AppAbs로 $`({!}l)\ \mathsf{true}`를 얻고, E-App1 아래의 E-DerefLoc로 $`(\lambda x.\mathsf{succ}\ x)\ \mathsf{true}`를 얻는다.
9. E-AppAbs로 $`\mathsf{succ}\ \mathsf{true}`를 얻는다. 이 항은 값도 아니고 걸음을 내딛지도 못한다([C.2](lambda-card/index.html#lambda-c2)). $`\square`

단조성은 여기서 깨진다. 6단계 뒤의 항은 $`l\mathrel{:=}\lambda x.\mathsf{succ}\ x`와 $`({!}l)\ \mathsf{true}`를 모두 품는다. 보조정리 25.5에 따라 앞의 것은 $`\Sigma''(l)=\mathsf{Nat}\to\mathsf{Nat}`을, 뒤의 것은 $`\Sigma''(l)=\mathsf{Bool}\to T'`을 요구한다. 저장소 타입은 $`l`에 타입을 하나만 주므로, 정리 25.10 꼴의 보존 진술은 어느 것도 성립할 수 없다. 23장의 일반화 조건도 도움이 되지 않는다. 그 조건이 지키는 것은 $`\Gamma`의 타입 변수인데, 여기서는 $`\Gamma`가 비어 있다.

T-LetGen은 묶인 변수의 출현마다 오른쪽 항의 사본을 따로 갖는 것처럼 let에 타입을 준다. 값 $`v_1`에 대해서는 이것이 정확하다. E-LetV가 $`v_1` 자체를 치환하기 때문이다. 그러나 아직 실행해야 하는 오른쪽 항은 한 번만 실행되고, 그것이 할당한 셀은 공유된다.

일반화가 실패하는 과정을 세 장면으로 추적하자. 항 열에는 현재 계산하는 식이나 남은 연산을 적었다. 두 곳의 `r`은 같은 위치 $`\ell`을 가리킨다. 마지막 열에는 이 위치의 저장소 타입에 필요한 조건을 적었다.

:::table +header
*
  * 항 $`t`
  * 저장소 $`\mu`
  * 저장소 타입 $`\Sigma`
*
  * `let r = ref (λx. x)`로 할당
  * $`\ell\mapsto\lambda x.x`
  * 위치 $`\ell`에 내용물 타입 $`A\to A` 하나를 부여
*
  * Nat 인스턴스로 `λn. succ n`을 저장
  * $`\ell\mapsto\lambda n.\mathsf{succ}\ n`
  * 쓰려면 $`A=\mathsf{Nat}`이어야 함
*
  * Bool 인스턴스로 `(!r) true`를 호출하면 `succ true`에서 멈춤
  * $`\ell\mapsto\lambda n.\mathsf{succ}\ n`
  * 같은 위치에서 읽으려면 $`A=\mathsf{Bool}`이어야 함
:::

*정의 25.13 (값 제한).* T-LetGen과 CT-LetGen은 오른쪽 항이 구문적 값일 때에만 타입 변수를 양화할 수 있다. 그렇지 않으면 묶인 변수는 단형 스킴($`n=0`)을 받는다.

정의 25.13 아래에서 오른쪽 항 $`\mathsf{ref}\ (\lambda x.x)`는 값이 아니므로 $`r`은 하나의 타입 $`\mathsf{Ref}\ (T_1\to T_1)`을 받는다. 쓰기는 $`T_1=\mathsf{Nat}`을, 읽기는 $`T_1=\mathsf{Bool}`을 강제하므로, 제약 기반 타입 판단에서 단일화가 실패하고 $`u`는 거부된다. _호출될 때_ 할당하는 값은 여전히 일반화된다. $`\mathsf{let}\ f=\lambda y.\mathsf{ref}\ y\ \mathsf{in}\ \{{!}(f\ 0),{!}(f\ \mathsf{true})\}`에서 변수 $`f`는 $`\forall X.X\to\mathsf{Ref}\ X`를 받고, 호출마다 새 셀을 할당하며, 항의 타입은 $`\mathsf{Nat}\times\mathsf{Bool}`이다. 이 책은 값 제한을 둔 추론 형태가 안전하다는 것을 증명하지 않는다.

## 서브타이핑: `Ref T`가 불변인 이유
%%%
tag := "ch25-s4-invariance"
%%%

*예 25.14 (공변 참조는 건전하지 않다).* [24장](chapter-24/index.html#ch24-s2)의 레코드 서브타이핑으로 언어를 확장하자. $`S=\{x{:}\mathsf{Nat},y{:}\mathsf{Nat}\}`, $`T=\{x{:}\mathsf{Nat}\}`라 하면 $`S<:T`이다. 불가변(immutable) 레코드는 필드에 대해 공변이다. $`T`를 통해 $`x`를 읽는 것은 안전하다.

이제 $`r:\mathsf{Ref}\ S`가 $`\{x=0,y=0\}`을 담고 있고, $`\mathsf{Ref}`가 공변이어서 $`\mathsf{Ref}\ S<:\mathsf{Ref}\ T`라고 가정하자. 그러면 $`(\lambda p{:}\mathsf{Ref}\ T.\,p\mathrel{:=}\{x=1\})\ r`이 타입 검사를 통과한다. 호출 뒤 $`({!}r).y`의 타입은 Nat이지만, 셀에는 필드 $`y`가 없는 레코드가 들어 있으므로 사영이 막힌다. 여기서도 한 위치가 두 타입, 곧 $`r`을 통해서는 $`S`로, $`p`를 통해서는 $`T`로 보인다. $`p`를 통해 읽으려면 $`S<:T`가, $`p`를 통해 쓰려면 $`T<:S`가 필요하다. 따라서 건전한 규칙은 _불변성_(invariance)이다.

$$`\frac{S<:T\quad T<:S}{\mathsf{Ref}\ S<:\mathsf{Ref}\ T}\;\textsf{S-Ref}`

24장의 용어로 말하면, 셀의 내용 타입은 출력 위치(읽기)와 입력 위치(쓰기)에 모두 나타난다. 읽기 전용($`\mathsf{Source}`, 공변)과 쓰기 전용($`\mathsf{Sink}`, 반변) 권한을 따로 두면 변성을 되찾는다(TAPL §15.5; [24장, §24.6](chapter-24/index.html#ch24-s6)).

## 비교: 한 문제에 대한 두 처방
%%%
tag := "ch25-s4-comparison"
%%%

:::table +header
*
  * 축
  * 구문적 값 제한 (정의 25.13)
  * $`\mathsf{Ref}\ T`의 불변성 (규칙 S-Ref, 24장)
*
  * 제약하는 기능
  * let 다형성 (23장)
  * 서브타이핑 / 포섭 (24장)
*
  * 한 셀이 두 타입을 얻는 경로
  * 한 스킴 $`\forall X.\mathsf{Ref}\ (X\to X)`의 두 인스턴스
  * 상위 타입으로 타입이 매겨진 별칭, $`\mathsf{Ref}\ S`를 $`\mathsf{Ref}\ T`로 사용
*
  * 반례
  * 정리 25.12, 항 $`u`
  * 예 25.14, $`\{x=1\}`을 쓴 뒤 $`.y`를 읽기
*
  * 부과하는 제한
  * 구문적 값만 일반화
  * $`S<:T`와 $`T<:S`를 모두 요구
*
  * 지키는 불변 조건
  * 각 위치는 $`\Sigma`에서 하나의 타입을 갖는다 (정의 25.4)
  * 같다
*
  * 치르는 대가
  * 안전한 비값 항도 거부한다 (연습문제 25.4(a)). 에타 확장으로 우회한다
  * 공변성을 잃는다. Source/Sink로 나누어 되찾는다
*
  * 불가변(immutable) 대응물
  * 값은 E-LetV가 정확히 복사하므로 일반화해도 안전하다
  * 불가변 레코드와 함수는 공변·반변성을 유지한다
:::

두 행은 이 장의 교훈 하나를 표현한다. _유연한 타입 판단을 허락하는 것은 불가변성(immutability)이다._ 가변 셀은 위치마다 하나의 고정된 타입을 강제한다.

## 범위, 반례, 다음 장으로의 다리
%%%
tag := "ch25-s4-scope"
%%%

정리 25.9–25.10은 종료를 약속하지 않는다. §25.1의 순환 셀로부터 영원히 멈추지 않는 타입이 있는 프로그램을 얻는다(해답 참고). 이것이 저장소를 통한 재귀다. 이 정리들은 저장소가 저장소 타입을 결정한다고 말하지도 않는다(연습문제 25.3). 해제에 대해서는 아무것도 말하지 않는다. 명시적 `free`가 있으면 위치가 $`\Sigma`에는 남은 채 $`\mathrm{dom}(\mu)`를 떠날 수 있고, 그러면 보조정리 25.8은 더 이상 정의된 셀을 보장하지 못한다. [28장](chapter-28/index.html)이 선형·소유권 타입으로 이 문제에 돌아온다. 새 위치 조건은 필수다. $`l\notin\mathrm{dom}(\mu)`를 빼면 E-RefV 경우의 3단계가 무너진다(연습문제 25.2). 마지막으로, 값 제한은 암묵적 일반화를 위한 처방이다. [26장](chapter-26/index.html)은 System F에서 양화를 명시적으로 만드는데, 거기서는 $`\Lambda X.t` 자체가 값이며 같은 긴장이 더 깔끔한 꼴로 다시 나타난다.

# 연습문제
%%%
tag := "ch25-s6"
number := false
%%%

*25.1.* 예 25.2에서 $`\mathsf{let}\ q=r`을 $`\mathsf{let}\ q=\mathsf{ref}\ ({!}r)`로 바꾸어라. $`\varnothing`에서 시작하는 평가를 걸음마다 규칙 이름을 붙여 따라가라. 마지막 항과 저장소를 제시하고, 할당이 일어날 때마다 그 직후의 저장소 타입을 제시하라.

*25.2.* E-RefV가 $`l\notin\mathrm{dom}(\mu)`를 빼고 기존 셀을 덮어쓴다고 하자. (a) E-RefV 경우의 어느 단계가 실패하는가? (b) 평가가 막힌 항에 이를 수 있는 타입이 있는 프로그램을 제시하라.

*25.3.* 저장소 $`\mu`와, $`\mu`가 타입이 맞게 되는 서로 다른 두 저장소 타입 $`\Sigma_1,\Sigma_2`를 찾아라. 이것은 정리 25.10의 $`\Sigma'`에 대해 무엇을 말해 주는가?

*25.4.* 값 제한 아래에서 각 항에 대해 $`g`가 일반화되는지, 항에 타입이 있는지 판정하라. (a) $`\mathsf{let}\ g=(\lambda z.z)\,(\lambda x.x)\ \mathsf{in}\ \{g\ 0,g\ \mathsf{true}\}`. (b) $`\mathsf{let}\ g=\lambda y.(\lambda z.z)\,(\lambda x.x)\,y\ \mathsf{in}\ \{g\ 0,g\ \mathsf{true}\}`. (a)에서 일반화하는 것은 안전하지 않은가?

*25.5.* $`\mathsf{Ref}`의 반변성도 건전하지 않음을 보여라. 예 25.14를 고쳐서 $`\mathsf{Ref}\ T<:\mathsf{Ref}\ S`가 막힌 사영으로 이어지게 하라.

*심화 문제.* E-RefV에서 새 위치를 두 가지로 고른 결과는 타입 판단을 보존하는 위치 이름 바꾸기만큼만 다름을 보여라.

::::proofExercise
E-RefV에 의한 할당에 대해 보존을 증명하라. 확장된 저장소 타입을 제시하고, 새 위치에 타입을 주고, 새 저장소의 모든 셀의 타입을 정당화하라.

:::disclosure
증명 개요

$`\Sigma`와 $`T`를 양화한 $`Q(E)`를 쓴다. $`\Sigma'=(\Sigma,l{:}T_1)`로 잡는다. $`\mathrm{dom}(\mu)=\mathrm{dom}(\Sigma)`이므로 이것은 정의된다. $`l`에는 T-Loc으로 타입을 준다. 새 값과 기존의 모든 셀에는 저장소 약화(보조정리 25.6)로 다시 타입을 준다.
:::
::::

# 세미나 읽기
%%%
tag := "ch25-s7"
number := false
%%%

*정의 · 10분.* 위치마다 한 행, 걸음마다 한 열을 두고 예 25.2를 따라가며, 각 열 아래에 저장소 타입을 적는다. 순환 셀에 T-Loc으로 타입을 준다.

*공동 증명 · 30분.* 칠판에서 정리 25.10의 E-RefV 경우를 여덟 단계로 발표한다. 새 위치 조건(3단계)과 보조정리 25.6의 두 번 사용(6–7단계)을 표시한다. 이어서 E-Assign1을 발표하고 $`T`를 $`Q` 안에서 양화하는 이유를 설명한다.

*검토 · 20분.* 정리 25.12(타입 유도와 실행)와 예 25.14를 발표한다. 칠판에 비교표를 채운다. 연습문제 25.2로 할당 경우를 점검한다.

*진행자 힌트.* _항으로서의_ 위치는 타입 $`\mathsf{Ref}\ T_1`을 갖는다. 항목 $`\Sigma(l)`은 내용 타입 $`T_1`만 기록한다. 진행(정리 25.9), 나머지 합동 경우, 따름정리는 독학 범위다.

# 해답과 더 읽을거리
%%%
tag := "ch25-s8"
number := false
%%%

*25.1.* 실행은 여덟 걸음이다.

1. E-Let 아래의 E-RefV가 $`l_1\mapsto 0`을 할당한다. 저장소 타입은 $`(\varnothing,l_1{:}\mathsf{Nat})`이다.
2. E-LetV로 $`\mathsf{let}\ q=\mathsf{ref}\ ({!}l_1)\ \mathsf{in}\ (q\mathrel{:=}\mathsf{succ}\ 0;\ {!}l_1)`을 얻는다.
3. E-Let 아래 E-Ref 아래의 E-DerefLoc로 $`\mathsf{let}\ q=\mathsf{ref}\ 0\ \mathsf{in}\ \ldots`을 얻는다.
4. E-RefV가 $`0`을 담은 $`l_2\neq l_1`을 할당한다. 저장소 타입은 $`(\varnothing,l_1{:}\mathsf{Nat},l_2{:}\mathsf{Nat})`이다.
5. E-LetV로 $`(\lambda y{:}\mathsf{Unit}.{!}l_1)\,(l_2\mathrel{:=}\mathsf{succ}\ 0)`을 얻는다.
6. E-App2 아래의 E-Assign이 $`l_2`에 $`\mathsf{succ}\ 0`을 쓴다.
7. E-AppAbs로 $`{!}l_1`을 얻는다.
8. E-DerefLoc로 $`0`을 얻는다.

마지막 구성은 $`0\mid(\varnothing,l_1\mapsto 0,l_2\mapsto\mathsf{succ}\ 0)`이다.

*25.2.* (a) 3단계가 실패한다. $`l\in\mathrm{dom}(\Sigma)`이면 모든 $`\Sigma'\supseteq\Sigma`에서 $`\Sigma'(l)=\Sigma(l)`이 유지되므로, $`\Sigma(l)\neq T_1`일 때 4단계가 실패한다. (b) $`\mathsf{let}\ r=\mathsf{ref}\ 0\ \mathsf{in}\ \mathsf{let}\ q=\mathsf{ref}\ \mathsf{true}\ \mathsf{in}\ \mathsf{succ}\ ({!}r)`를 잡는다. 두 번째 할당이 $`l`을 재사용하면 실행은 $`\mathsf{succ}\ \mathsf{true}`에 이른다.

*25.3.* 순환 저장소 $`\mu=(\varnothing,l\mapsto\lambda y{:}\mathsf{Unit}.({!}l)\,y)`와 $`\Sigma_1=(l{:}\mathsf{Unit}\to\mathsf{Unit})`, $`\Sigma_2=(l{:}\mathsf{Unit}\to\mathsf{Nat})`를 잡는다. 어느 쪽 아래에서도 저장된 람다 추상은 기록된 타입을 정확히 갖는다. 따라서 정리 25.10은 알맞은 $`\Sigma'`이 존재한다는 것만 주장할 뿐이며, $`\Sigma'`은 $`\mu'`의 함수가 아니다.

*25.4.* (a) 오른쪽 항이 적용이므로 $`g`는 일반화되지 않고 항에는 타입이 없다. 아무것도 할당하지 않으므로 일반화해도 안전했을 것이다. 값 제한은 보수적이다. (b) 오른쪽 항이 람다 추상이므로 $`g{:}\forall X.X\to X`이고, 항의 타입은 $`\mathsf{Nat}\times\mathsf{Bool}`이다. 에타 확장이 오른쪽 항을 값으로 만든다.

*25.5.* $`p:\mathsf{Ref}\ T`가 $`\{x=0\}`을 담고 있고, 이것을 $`\mathsf{Ref}\ S`가 기대되는 자리에서 쓴다고 하자. 그러면 $`({!}p).y`는 $`S`에서 타입 검사를 통과하지만, 셀에는 필드 $`y`가 없다.

*심화 문제.* 항, 저장소, 저장소 타입 전체에서 $`l_1`과 $`l_2`를 맞바꾼다. 타입이 있는 항이나 타입이 맞는 저장소에 있는 모든 위치는 $`\mathrm{dom}(\Sigma)`에 속하므로, 두 위치 모두 $`\mathsf{ref}\ v`, $`\mu`, $`\Sigma`에 나타나지 않는다. 따라서 맞바꿈은 처음 구성을 고정하고, 한 결과를 그 저장소 타입과 함께 다른 결과로 보낸다.

*더 읽을거리 · 저장소를 통한 재귀.* 프로그램 $`\mathsf{let}\ r=\mathsf{ref}\ (\lambda y{:}\mathsf{Unit}.y)\ \mathsf{in}\ (r\mathrel{:=}(\lambda y{:}\mathsf{Unit}.({!}r)\,y);\ ({!}r)\ \mathsf{unit})`는 타입이 Unit이고 영원히 돈다. 이것이 "Landin의 매듭"이다. 경로 위의 모든 항이 타입을 갖고 걸음을 내딛으므로 안전성은 여전히 성립한다.

*더 읽을거리 · 다형성과 참조.* TAPL §22.7은 값 제한과 그 대안을 개관한다. [Pierce.](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

# 출처와 형식화
%%%
tag := "ch25-notes"
number := false
%%%

Pierce, _Types and Programming Languages_ (TAPL), §§13.1–13.5 (참조, 저장소 타입, 진행과 보존), §15.5 (참조의 서브타이핑), §22.7 (값 제한). [원전 절](lambda-card/index.html#lambda-sources)

* *보조정리 25.5.* 자체 진술. 종이 증명만 ([§25.2](chapter-25/index.html#ch25-s2)).
* *보조정리 25.6.* TAPL §13.5에 대응. 종이 증명만 ([§25.2](chapter-25/index.html#ch25-s2)).
* *보조정리 25.7.* TAPL §13.5에 대응. 종이 증명만 ([§25.2](chapter-25/index.html#ch25-s2)).
* *보조정리 25.8.* 자체 진술. 종이 증명만 ([§25.3](chapter-25/index.html#ch25-s3)).
* *정리 25.9.* TAPL §13.5에 대응. 종이 증명만 ([§25.3](chapter-25/index.html#ch25-s3)).
* *정리 25.10.* TAPL §13.5에 대응. 종이 증명만 ([§25.3](chapter-25/index.html#ch25-s3)). 2부 2차 Lean 검증 대상.
* *따름정리 25.11.* 자체 진술. 종이 증명만 ([§25.3](chapter-25/index.html#ch25-s3)).
* *정리 25.12.* TAPL §22.7에 대응. 종이 증명만 ([§25.4](chapter-25/index.html#ch25-s4)).
