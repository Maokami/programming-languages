-- English SHA-256: 86a78a98f9e89fbfe92f7bdd61a3d14ac2e34a9f2bb791306bffeb6fd1d87826
-- Terminology SHA-256: c1e969f94eeca54d9b3d7961a28e8c97bfa76ec5bbf3698155a9fe3b287571cc

import VersoManual

open Verso.Genre Manual

#doc (Manual) "영한 용어집" =>
%%%
tag := "glossary"
file := "glossary"
number := false
%%%

용어를 처음 만난 부에서 찾아보자. 표의 각 행에는 영어 표제어, 한국어 대응어, 이 교재에서의 뜻, 처음 쓰인 곳으로 가는 링크를 실었다.

* [1부 · IMP](glossary/index.html#glossary-part-1)에서는 프로그램 실행, 명령에 관한 증명, 컴파일을 다룬다.
* [2부 · 함수와 타입](glossary/index.html#glossary-part-2)에서는 람다 항의 평가, 타입 추론, 참조를 다룬다.
* [3부 · 논리적 관계와 PCF](glossary/index.html#glossary-part-3)에서는 표현 독립성과 계산적 적절성을 다룬다.

*장 끝의 주석 읽기.* 각 장은 *출처와 형식화*로 끝난다. 결과는 번호로 찾을 수 있다. 원전은 진술이 어디에서 왔는지 알려 주고, 증명 주석은 어디까지 검증했는지 설명한다. 주석의 Lean 선언을 선택해 증명을 읽거나 교재의 [Lean 소스 색인](lean/index.html)을 살펴보자.

* *자체 진술*. 이 교재의 정의에 맞추어 세운 진술이다.
* *대응 정리*. 인용한 결과는 원전의 정의를 사용해 같은 형태를 갖는다. CS는 Nipkow와 Klein의 _Concrete Semantics_를 줄인 말이다.
* *원전*. 인용한 문헌에 해당 진술이 나온다.
* *Lean으로 검사됨*. 교재를 빌드할 때 명시된 정의에 대한 해당 결과의 증명을 검사한다.
* *일부 경우만 Lean으로 검사됨*. 교재를 빌드할 때 주석이 지정한 경우를 검사한다.
* *외부에서 검사됨*. 진술이 인용한 형식화에서 검사된 선언과 일치한다. 링크된 카드에 저장소, 리비전, 선언이 적혀 있다.
* *종이 증명만*. 교재에서 증명을 제시하는 절을 가리키며, 증명 개요인 경우 이를 명시한다. 교재에서 증명을 생략한 경우 원전을 밝히고 ‘교재에 증명 없음’이라고 표시한다.

*번호 매기기.* 부록 A.1, A.5, A.7은 정의와 결과에 별도로 번호를 붙인다. 예를 들어 정의 A.1.1과 보조정리 A.1.1이 모두 있다. 부록 A.2, A.3, A.4, A.6과 1–37장은 각각 공통 번호를 순서대로 매긴다.

*순서의 관례.* [§7.4](chapter-07/index.html#ch07-s4)와 [§33.2](chapter-33/index.html#ch33-s1)에서는 정보 순서에서 위로 이동하면 미정의 결과가 정의될 수 있다. [§A.4.1](appendix-a4/index.html#app-a4-s1)의 정밀도 순서에서는 위로 이동하면 알려진 정수가 ‘알 수 없음’을 나타내는 추상 값으로 바뀔 수 있다. [C.5](lambda-card/index.html#lambda-c5)의 타입 치환에서는 왼쪽 치환이 더 일반적이다. 오른쪽 치환은 왼쪽 치환에 다른 치환을 합성해 얻는다.

# 1부 · IMP
%%%
tag := "glossary-part-1"
number := false
%%%

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * abstract syntax / concrete syntax
  * 추상 구문 / 구체 구문
  * 프로그램을 구성하는 요소의 트리 / 프로그램을 적는 데 쓰는 표기.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * BNF-style notation
  * BNF식 표기
  * 여러 대안을 나열하는 문법 표기. 여기서는 추상 구문 트리가 취할 수 있는 형태를 나타낸다.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * metavariable
  * 메타변수
  * 문법이나 규칙에서 임의의 식, 이름, 정수 등을 대신하는 문자.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * syntactic category
  * 구문 범주
  * 문법이 구별하는 구절의 종류. 예를 들어 조건 명령은 가드로 조건식을 받고 두 분기에 각각 명령을 받는다.
  * 2장 · [A.4](imp-card/index.html#imp-a4)
*
  * inductive definition
  * 귀납적 정의
  * 생성자나 규칙을 유한 번 적용해 얻는 정의. 해당 생성자나 규칙에 대해 닫힌 최소 집합을 취한다.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * inductively defined relation
  * 귀납적으로 정의된 관계
  * 주어진 규칙에 대해 닫힌 최소 관계. 이 관계의 판단에는 유한한 유도 트리가 있다.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * completeness (evaluation rules)
  * 완전성 (평가 규칙)
  * 평가 함수가 계산하는 모든 결과를 평가 규칙으로 유도할 수 있다는 성질.
  * 1장 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * object language / metalanguage
  * 대상 언어 / 메타언어
  * 설명할 언어 / 그 언어의 구문, 규칙, 수학적 해석을 기술하는 언어.
  * 1장 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * denotation / denotational semantics
  * 표시 / 표시적 의미론
  * 프로그램의 수학적 의미 / 각 구문 요소를 그 부분들의 의미로 해석해 프로그램의 의미를 정하는 방식. IMP 식은 상태에서 정수로 가는 함수를 나타낸다. 명령은 [§7.1](chapter-07/index.html#ch07-s1)을 보라.
  * 1장 · [더 읽을거리](chapter-01/index.html#ch01-s9)
*
  * compositionality
  * 합성성
  * 복합식의 의미는 생성자와 직계 부분식들의 의미로 결정된다.
  * 1장 · [더 읽을거리](chapter-01/index.html#ch01-s9)
*
  * operational semantics
  * 운영적 의미론
  * 프로그램 실행을 기술하는 규칙. 큰걸음 규칙은 계산과 그 결과를 연결하고, 작은걸음 규칙은 연이은 두 구성을 연결한다.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * totality
  * 전체성
  * 관계의 모든 입력에 결과가 존재한다는 성질. 결정성까지 있으면 결과는 많아야 하나다.
  * 1장 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * arithmetic expression
  * 산술식
  * 리터럴, 변수, 또는 두 식의 합이나 차.
  * 1장 · [A.1](imp-card/index.html#imp-a1)
*
  * binder
  * 바인더
  * 자기 범위 안에서 특정 이름의 출현을 바인딩하는 구문 요소.
  * 1장 · [§1.5](chapter-01/index.html#ch01-s3)
*
  * constructor
  * 생성자
  * 입력으로부터 식 하나를 만드는 연산. 리터럴에는 정수, 변수에는 이름, 덧셈과 뺄셈에는 각각 식 트리 두 개가 필요하다.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * derivation
  * 유도
  * 판단을 성립시키는 규칙과 전제를 기록한 유한 트리.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * evaluation function
  * 평가 함수
  * 주어진 상태에서 산술식의 정숫값을 계산하는 함수.
  * 1장 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * evaluation judgment
  * 평가 판단
  * 주어진 상태에서 식을 평가하면 지정한 정수가 나온다는 판단.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * free variable
  * 자유 변수
  * 같은 이름을 바인딩하는 모든 바인더의 범위 밖에 출현하는 변수.
  * 1장 · [§1.5](chapter-01/index.html#ch01-s3)
*
  * IMP state
  * 상태
  * 변수 이름에서 정수로 가는 전체 함수.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * IMP state update
  * 상태 갱신
  * 한 이름에 지정된 값을 할당하고 나머지 모든 이름의 조회 결과를 유지해 얻는 상태.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * induction hypothesis
  * 귀납가정
  * 귀납 단계에서 직계 부분식이나 직계 부분 유도에 대해 성립한다고 가정하는 명제.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * induction on derivations
  * 유도에 대한 귀납법
  * 마지막 규칙에 따라 경우를 나누고 각 전제의 직계 유도에 대해 성질을 가정하는 증명.
  * 1장 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * induction property
  * 귀납 성질
  * 귀납 대상 각각에 대해 증명할 명제.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * inference rule
  * 추론 규칙
  * 전제 판단을 유도하고 추가 검사 조건을 충족하면 결론을 내릴 수 있게 하는 규칙.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * inversion
  * 역전
  * 유도의 결론에서 가능한 마지막 규칙과 각각의 전제를 알아내는 방법.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * judgment
  * 판단
  * 주어진 추론 규칙으로 유도할 수 있는지를 묻는 진술.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4)
*
  * structural induction
  * 구조적 귀납법
  * 생성자에 따라 경우를 나누고 직계 부분에 대해 명제가 성립한다고 가정할 수 있는 증명.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * structural recursion
  * 구조적 재귀
  * 입력을 만드는 방법에 따라 경우를 나누어 함수를 정의하는 방식. 여기서 다루는 유한 트리는 루트 바로 아래의 자식 트리에 함수를 재귀 호출한다. 잎에서는 재귀 호출이 필요 없다.
  * 1장 · [§1.2](chapter-01/index.html#ch01-s2)
*
  * variable name
  * 변수 이름
  * 변수를 식별하는 문자열.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * agreement on a set
  * 집합 위의 일치 (X 위에서 일치한다)
  * 모든 $`y\in X`에서 $`\sigma(y)=\sigma''(y)`가 성립하며, 이를 $`\sigma|_X=\sigma''|_X`로 적는다.
  * 1장 · [§1.5](chapter-01/index.html#ch01-s3)
*
  * big-step semantics
  * 큰걸음 의미론
  * 계산 전체를 그 결과와 연결하는 규칙.
  * 1장 · [§1.3](chapter-01/index.html#ch01-s4). Commands in [§2.2](chapter-02/index.html#ch02-s2).
*
  * Boolean expression
  * 조건식
  * 주어진 상태에서 참 또는 거짓으로 평가되는 식.
  * 2장 · [§2.1](chapter-02/index.html#ch02-s1)
*
  * command
  * 명령
  * 건너뛰기, 대입, 순차 합성, 분기, 반복으로 구성하는 IMP 프로그램.
  * 2장 · [§2.1](chapter-02/index.html#ch02-s1)
*
  * derived rule
  * 파생 규칙
  * 정의에 쓰인 규칙들로 각 사례를 유도할 수 있는 규칙.
  * 2장 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * execution judgment
  * 실행 판단
  * 주어진 상태에서 시작한 명령이 지정된 상태에서 종료한다는 평가 판단.
  * 2장 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * execution relation
  * 실행 관계
  * 정의 2.3의 관계 $`\sigma\vdash c\Downarrow\sigma'`을 세쌍들의 집합으로 본 것. 명령 c를 고정하면 그 상태 쌍들이 Exec(c)를 이룬다(6장, 정의 6.2).
  * 2장 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * guard
  * 가드
  * 분기나 반복을 제어하는 조건식.
  * 2장 · [§2.1](chapter-02/index.html#ch02-s1)
*
  * height of a derivation
  * 유도의 높이
  * 실행 전제가 없는 규칙에서는 0이다. 그 외에는 직계 실행 부분 유도의 최대 높이에 1을 더한다.
  * 2장 · [§2.4](chapter-02/index.html#ch02-s4)
*
  * sequencing
  * 순차 합성
  * 첫 명령의 최종 상태에서 둘째 명령을 시작하는 합성. 상태 변환기를 합성할 때는 둘째 상태 변환기를 엄격하게 확장한 뒤 첫째 상태 변환기에 이어 적용한다(§7.2).
  * 2장 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * side condition
  * 측면 조건
  * 규칙을 적용하려면 성립해야 하는 검사 조건. 반복 규칙에서는 가드의 값을 계산한다.
  * 2장 · [§2.2](chapter-02/index.html#ch02-s2)
*
  * command determinacy
  * 결정성
  * 주어진 명령과 초기 상태에서 실행이 종료한다면 그 최종 상태가 유일하다는 성질.
  * 3장 · [§3.4](chapter-03/index.html#ch03-s2)
*
  * partial function and its graph
  * 부분 함수와 그 그래프
  * 입력의 부분집합에서 정의되며 정의된 각 입력에 출력이 하나씩 있는 함수. 그래프는 입력과 출력으로 이루어진 쌍의 집합이다.
  * 3장 · [§3.5](chapter-03/index.html#ch03-s3)
*
  * configuration
  * 구성
  * 잔여 명령과 현재 상태의 쌍. 2부에서는 항과 저장소의 쌍 `t | μ`(§25.1).
  * 4장 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * finite path
  * 유한 경로
  * 한 구성에서 다른 구성까지 0번 이상 이어지는 전이.
  * 4장 · [§4.2](chapter-04/index.html#ch04-s2)
*
  * infinite path
  * 무한 경로
  * 자연수로 번호를 붙인 구성들의 열로, 연속하는 두 구성 사이에 전이가 있다.
  * 4장 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * progress
  * 진행
  * 명령이 skip과 다른 모든 구성에는 다음 구성이 있다.
  * 4장 · [§4.3](chapter-04/index.html#ch04-progress)
*
  * residual command
  * 잔여 명령
  * 아직 실행해야 할 부분을 나타내는 명령.
  * 4장 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * small-step semantics
  * 작은걸음 의미론
  * 개별 전이를 정하는 운영적 의미론. 실행은 전이 경로로 표현한다.
  * 4장 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * step-closed set
  * 걸음에 닫힌 집합
  * 각 원소의 다음 구성이 같은 집합에 하나 이상 있는 구성의 집합. 다음 구성이 자기 자신이어도 된다.
  * 4장 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * coinduction
  * 공귀납법
  * IMP의 무한 경로를 보이려면 시작 구성을 포함하며 각 구성의 다음 구성이 하나 이상 속하는 집합을 제시한다.
  * 4장 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * transition
  * 전이
  * 작은걸음 규칙이 허용하는 구성 사이의 한 걸음.
  * 4장 · [§4.1](chapter-04/index.html#ch04-s1)
*
  * diverge / divergence
  * 발산하다 / 발산
  * 해당 구성에서 무한 경로가 시작한다(IMP §4.4, 기계 B.9). 항의 경우, 주어진 전략으로는 정규형에 도달할 수 없다(정의 15.10).
  * 4장 · [§4.4](chapter-04/index.html#ch04-s3)
*
  * evaluation context
  * 평가 문맥
  * 다음 작은걸음이 일어나는 활성 구멍 하나를 가진 명령($`E::=\square\mid E;k`) 또는 람다 항($`E::=\square\mid E\,t\mid v\,E`, [§16.4](chapter-16/index.html#ch16-s4)).
  * 5장 · [§5.2](chapter-05/index.html#ch05-s2)
*
  * path lifting
  * 경로 올리기
  * 경로의 모든 명령을 같은 순차 문맥에 넣되 상태와 각 간선을 보존하는 것.
  * 5장 · [§5.2](chapter-05/index.html#ch05-s2)
*
  * sequence context
  * 순차 합성 문맥
  * 고정된 뒷부분 앞에 명령을 놓아 순차 합성을 만드는 연산.
  * 5장 · [§5.2](chapter-05/index.html#ch05-s2)
*
  * command context
  * 명령 문맥
  * 임의의 하위 명령 위치에 구멍 $`\square` 하나가 있는 명령. $`C[c]`는 그 구멍에 명령 $`c`를 채운 결과다.
  * 6장 · [§6.4](chapter-06/index.html#ch06-s4)
*
  * congruence
  * 합동
  * 모든 명령 생성자, 따라서 모든 명령 문맥 $`C`가 보존하는 명령의 동치 관계.
  * 6장 · [§6.4](chapter-06/index.html#ch06-s4)
*
  * loop unfolding
  * 루프 펼침
  * `while b do c`를 `if b then (c; while b do c) else skip`으로 바꾸는 것.
  * 6장 · [§6.2](chapter-06/index.html#ch06-s2)
*
  * observation
  * 관찰
  * 동치 관계가 실행에서 비교하는 대상. 정의 6.2에서는 종료하는 각 실행의 최종 상태 전체를 말한다.
  * 6장 · [§6.1](chapter-06/index.html#ch06-s1)
*
  * refinement
  * 정제
  * 동작을 포함 관계로 순서 지을 때, 명세가 구현의 모든 동작을 허용한다는 성질. 비교할 동작은 선택한 관찰에 따라 결정된다.
  * 6장 · [§6.1](chapter-06/index.html#ch06-s1)
*
  * program equivalence
  * 프로그램 동치
  * 두 명령의 초기 상태와 최종 상태 쌍의 집합이 같다.
  * 6장 · [§6.1](chapter-06/index.html#ch06-s1)
*
  * bottom
  * 바닥
  * 상태와 구별되는 원소 ⊥. 명령의 결과가 이 원소이면 최종 상태가 없다(비종료).
  * 7장 · [§7.1](chapter-07/index.html#ch07-s1)
*
  * increasing sequence
  * 증가하는 열
  * 모든 n에 대해 r\_n ⊑ r\_\{n+1\}이 성립한다.
  * 7장 · [§7.5](chapter-07/index.html#ch07-s5)
*
  * information order
  * 정보 순서
  * 한 결과가 다른 결과 이하인 경우, 앞의 결과가 바닥 원소이거나 두 결과가 같다. 순서에서 위로 갈수록 정보가 늘어난다. 상태 변환기에는 점별 순서를 적용한다.
  * 7장 · [§7.4](chapter-07/index.html#ch07-s4)
*
  * least upper bound
  * 최소 상계
  * 모든 상계 이하인 상계. ⨆\_n r\_n으로 적는다.
  * 7장 · [§7.5](chapter-07/index.html#ch07-s5)
*
  * meaning of a command
  * 명령의 의미
  * 정의 7.6에서 주는 상태 변환기 f\_c. 반복은 8장 정의 8.9에서 추가한다.
  * 7장 · [§7.2](chapter-07/index.html#ch07-s2)
*
  * outcome
  * 결과
  * Σ⊥ = Σ ∪ \{⊥\}의 원소. 상태 또는 바닥 원소다.
  * 7장 · [§7.1](chapter-07/index.html#ch07-s1)
*
  * state transformer
  * 상태 변환기
  * 상태에서 결과로 가는 전체 함수.
  * 7장 · [§7.1](chapter-07/index.html#ch07-s1)
*
  * strict extension
  * 엄격 확장
  * 상태 변환기 g를 결과에 적용할 수 있게 확장한 함수 g†. 바닥 원소에서는 g†(⊥) = ⊥이고 상태 $`\sigma'`에서는 $`g^\dagger(\sigma')=g(\sigma')`이다.
  * 7장 · [§7.2](chapter-07/index.html#ch07-s2)
*
  * upper bound
  * 상계
  * 수열의 모든 원소 이상인 원소.
  * 7장 · [§7.5](chapter-07/index.html#ch07-s5)
*
  * approximation (of a loop)
  * 근사
  * 모든 곳에서 ⊥인 변환기에 `F`를 n번 적용해 얻는 변환기 `w_n`. 여기서 `n`은 근사 단계다.
  * 8장 · [§8.2](chapter-08/index.html#ch08-s2)
*
  * continuous operator
  * 연속 연산자
  * 증가열의 최소 상계를 보존하는 상태 변환기 위의 단조 연산자.
  * 8장 · [§8.6](chapter-08/index.html#ch08-s6)
*
  * fixed point
  * 고정점
  * `F(g) = g`를 만족하는 변환기 `g`.
  * 8장 · [§8.5](chapter-08/index.html#ch08-s5)
*
  * least fixed point
  * 최소 고정점
  * 점별 순서에서 모든 고정점 이하인 고정점.
  * 8장 · [§8.5](chapter-08/index.html#ch08-s5)
*
  * stage
  * 단계
  * 반복 펼침으로 얻는 근사열에서 각 근사의 번호.
  * 8장 · [§8.2](chapter-08/index.html#ch08-s2)
*
  * unfolding operator
  * 펼침 연산자
  * 변환기에 작용하는 연산자 `F`. 가드를 검사하고 본체를 실행한 뒤 본체의 결과를 후보 반복 의미에 넘긴다.
  * 8장 · [§8.2](chapter-08/index.html#ch08-s2)
*
  * nested induction
  * 중첩 귀납법
  * 귀납법의 한 경우 안에서 수행하는 또 다른 귀납법. 바깥쪽 귀납가정을 안에서도 사용할 수 있다.
  * 9장 · [§9.3](chapter-09/index.html#ch09-s3)
*
  * relational composition
  * 관계 합성
  * 어떤 중간 상태 $`\sigma_1`에 대해 $`(\sigma,\sigma_1)`이 첫 관계에 속하고 $`(\sigma_1,\sigma')`이 둘째 관계에 속하는 쌍 $`(\sigma,\sigma')`의 집합.
  * 9장 · [§9.2](chapter-09/index.html#ch09-s2)
*
  * axiomatic semantics
  * 공리적 의미론
  * 프로그램에 관한 단언을 공리와 추론 규칙으로 다루는 의미론. 호어 논리는 전조건, 명령, 후조건으로 이루어진 삼중항을 유도한다.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * assertion
  * 단언
  * 각 상태에서 참 또는 거짓인 진술.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * assertion written with expressions
  * 식으로 쓴 단언
  * 식의 값을 통해서만 상태를 읽는 단언 φ(a\_1,…,a\_j).
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * substitution lemma (IMP expressions)
  * 식 치환 보조정리
  * $`\mathrm{eval}(a[e/x],\sigma)=\mathrm{eval}(a,\sigma[x\mapsto\mathrm{eval}(e,\sigma)])`
  * 10장 · [§10.2](chapter-10/index.html#ch10-s2)
*
  * Hoare triple
  * Hoare 삼중항
  * \{P\} c \{Q\}: 전조건, 명령, 후조건.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * partial correctness
  * 부분 정확성
  * 정의 10.5의 타당성. 종료하는 실행에 대해서만 조건을 요구한다.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * postcondition
  * 사후 조건
  * 삼중항이 모든 최종 상태에서 보장하는 단언.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * precondition
  * 사전 조건
  * 삼중항이 초기 상태에 요구하는 단언.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * substituted assertion
  * 치환한 단언
  * Q\[e/x\]: 상태 $`\sigma[x\mapsto\mathrm{eval}(e,\sigma)]`에서 Q가 성립할 때 상태 $`\sigma`에서 성립한다.
  * 10장 · [§10.4](chapter-10/index.html#ch10-s4)
*
  * substitution
  * 치환
  * a\[e/x\]: a에서 x가 출현하는 각 자리를 한 번씩 e로 바꾼 식.
  * 10장 · [§10.2](chapter-10/index.html#ch10-s2)
*
  * valid triple
  * 타당한 삼중항
  * P를 만족하는 상태에서 출발해 종료하는 모든 실행이 Q를 만족하는 상태에 이른다.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * weakest liberal precondition
  * 최약 자유 사전 조건
  * $`\mathrm{wlp}(c,Q)`: 상태 $`\sigma`에서 시작하는 c의 모든 종료 실행이 Q를 만족하는 상태에 이를 때 $`\sigma`에서 성립한다.
  * 10장 · [§10.6](chapter-10/index.html#ch10-s6)
*
  * weakest precondition
  * 최약 사전 조건
  * 명령과 후조건에 대한 가장 약한 타당한 전조건. 부분 정확성에서는 $`\mathrm{wlp}(c,Q)`([§10.6](chapter-10/index.html#ch10-s6)), 전체 정확성에서는 $`\mathrm{wp}(c,Q)`([§12.6](chapter-12/index.html#ch12-s6))다.
  * 10장 · [§10.6](chapter-10/index.html#ch10-s6)
*
  * annotated command
  * 주석 달린 명령
  * while 반복에 불변식 주석을 단 명령. |C|는 주석을 지운 결과다.
  * 11장 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * consequence rule
  * 귀결 규칙
  * 전조건을 강화하고 후조건을 약화하는 규칙.
  * 11장 · [§11.3](chapter-11/index.html#ch11-s3)
*
  * derivable triple
  * 유도 가능한 삼중항
  * 호어 증명 체계에서 유한하게 유도할 수 있는 삼중항. ⊢\_H \{P\} c \{Q\}로 적는다.
  * 11장 · [§11.3](chapter-11/index.html#ch11-s3)
*
  * erasure
  * 지우기
  * |C|는 주석 달린 명령 C에서 불변식 주석을 지워 얻는 일반 IMP 명령이다.
  * 11장 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * greatest fixed point
  * 최대 고정점
  * 모든 후고정점 이상인 고정점. $`\mathrm{wlp}(\mathsf{while}\ b\ \mathsf{do}\ c,Q)`는 술어 펼침 연산자의 최대 고정점이다.
  * 11장 · [§11.5](chapter-11/index.html#ch11-s5)
*
  * guard assertion
  * 가드 단언
  * 주어진 상태에서 단언 T\_b는 가드의 값이 참일 때 그리고 그때에만 성립한다. 단언 F\_b는 가드의 값이 거짓일 때 그리고 그때에만 성립한다.
  * 11장 · [§11.1](chapter-11/index.html#ch11-s1)
*
  * Hoare proof system
  * Hoare 증명 체계
  * 실행을 언급하지 않고 삼중항을 유도하는 여섯 규칙. 건너뛰기, 대입, 순차 합성, 분기, 반복, 귀결이다.
  * 11장 · [§11.3](chapter-11/index.html#ch11-s3)
*
  * loop invariant
  * 루프 불변식
  * 반복문 `while b do c`에 대해 ⊨ \{P ∧ T\_b\} c \{P\}를 만족하는 단언 P.
  * 11장 · [§11.2](chapter-11/index.html#ch11-s2)
*
  * post-fixed point
  * 후고정점
  * `J ⇒ Φ(J)`를 만족하는 단언 `J`(일반적으로 `X ⊆ F(X)`). 반복 종료 시 후조건 `Q`도 함의하는 반복 불변식은 술어 펼침 연산자 `Φ`의 후고정점이다(따름정리 11.8).
  * 11장 · [§11.5](chapter-11/index.html#ch11-s5)
*
  * relative completeness (Hoare logic)
  * 상대적 완전성
  * 중간 단언을 충분히 표현할 수 있고 단언 이론의 참인 함의를 이용할 수 있으면, 표현 가능한 모든 타당한 삼중항을 유도할 수 있다.
  * 11장 · [§11.4](chapter-11/index.html#ch11-s4). Details in [§12.7](chapter-12/index.html#ch12-s7).
*
  * soundness
  * 건전성
  * 유도 가능한 모든 판단이 지정한 의미론과 일치한다는 성질. 1장에서는 평가 규칙으로 유도한 모든 결과가 평가 함수의 결과와 같다. 호어 논리에서는 유도 가능한 모든 삼중항이 타당하다. [§11.4](chapter-11/index.html#ch11-s4)를 보라.
  * 1장 · [§1.4](chapter-01/index.html#ch01-s5)
*
  * verification condition
  * 검증 조건
  * 주석 달린 명령으로부터 기계적으로 생성하며 각 상태에서 성립해야 하는 함의. 모든 검증 조건이 성립하면 호어 삼중항을 유도할 수 있다.
  * 11장 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * verification-condition generator
  * 검증 조건 생성기
  * 주석 달린 명령과 후조건에서 검증 조건을 만드는 구조적 재귀 절차(`pre`와 `vc`).
  * 11장 · [§11.6](chapter-11/index.html#ch11-s6)
*
  * strong induction
  * 강한 귀납법
  * 각 자연수 j에 대해, j′ < j인 모든 j′에서 L(j′)이 성립한다는 사실로부터 L(j)를 증명한다.
  * 12장 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * total correctness (valid for total correctness)
  * 전체 정확성
  * ⊨\_tot \{P\} c \{Q\}: P를 만족하는 각 상태에서 시작하는 c의 실행 중 Q를 만족하는 상태에서 종료하는 실행이 있다.
  * 12장 · [§12.2](chapter-12/index.html#ch12-s2)
*
  * total while rule
  * 전체 정확성 반복문 규칙
  * 모든 j ∈ ℕ에 대해 ⊢\_tot \{P ∧ T\_b ∧ (μ=j)\} c \{P ∧ (μ<j)\}가 성립하면 ⊢\_tot \{P\} while b do c \{P ∧ F\_b\}를 유도한다.
  * 12장 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * total-correctness proof system
  * 전체 정확성 증명 체계
  * 정의 11.4에서 반복 규칙을 전체 정확성 반복 규칙으로 바꾼 규칙들. 유도 가능성은 ⊢\_tot으로 적는다.
  * 12장 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * variant
  * 변량
  * 상태에서 자연수로 가는 함수 μ. 가드가 참인 상태에서 반복 본체를 실행할 때마다 값이 엄격히 감소해야 한다.
  * 12장 · [§12.3](chapter-12/index.html#ch12-s3)
*
  * well-founded relation
  * 정초 관계
  * 무한 하강열이 없는 관계. 더 작은 모든 원소에 대한 성질을 이용하는 귀납법을 뒷받침한다.
  * 12장 · [§12.8](chapter-12/index.html#ch12-s8)
:::

*식의 폴드, 컴파일러, 정적 분석(32장, 부록 A.1–A.7).*

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * algebra / homomorphism (for expressions)
  * 대수 / 준동형
  * 식의 각 생성자에 대응하는 연산이 하나씩 있는 집합 / 네 연산을 모두 보존하는 사상.
  * 32장 · [§32.4](chapter-32/index.html#ch32-s3)
*
  * initial algebra / catamorphism
  * 초기 대수 / 카타모피즘
  * 같은 시그니처를 가진 각 대수로 가는 연산 보존 사상이 정확히 하나인 대수 / 그 유일한 사상. 식 트리에서는 그 사상이 폴드다.
  * 32장 · [§32.4](chapter-32/index.html#ch32-s3)
*
  * constructor equation
  * 생성자 등식
  * 한 생성자에 대해 필드와 자식의 결과로 전체 결과를 정하는 등식.
  * 32장 · [§32.2](chapter-32/index.html#ch32-s1)
*
  * fold
  * 접기
  * 각 생성자를 지정한 연산으로 바꾸어 계산하는 식 위의 함수.
  * 32장 · [§32.2](chapter-32/index.html#ch32-s1)
*
  * branch-free code
  * 분기 없는 코드
  * push, load, plus, opp 네 종류의 명령만 사용하는 코드.
  * 부록 A.1 · [§A.1.1](appendix-a1/index.html#app-a1-s1)
*
  * bridge lemma
  * 다리 보조정리
  * 보조정리 A.1.3. 분기 없는 코드의 리스트 실행이 기계 전이로 실현된다.
  * 부록 A.1 · [§A.1.3](appendix-a1/index.html#app-a1-s3)
*
  * code
  * 코드
  * 명령어의 유한 리스트.
  * 부록 A.1 · [B.2](machine-card/index.html#machine-b2)
*
  * code at a position
  * 위치에 놓인 코드
  * `at(C,pc,K)`: C를 C1 ++ K ++ C2로 나눌 수 있고 |C1| = pc이다.
  * 부록 A.1 · [B.2](machine-card/index.html#machine-b2)
*
  * instruction
  * 기계 명령어
  * B.1의 아홉 기계 연산 중 하나.
  * 부록 A.1 · [B.1](machine-card/index.html#machine-b1)
*
  * joining paths
  * 경로 잇기
  * 한 구성에서 만나는 두 유한 경로를 이어 붙이는 것.
  * 부록 A.1 · [B.5](machine-card/index.html#machine-b5)
*
  * list execution
  * 목록 실행
  * $`\mathrm{run}_\sigma(K)`: 상태 $`\sigma`에서 분기 없는 코드가 계산하는 스택 위의 부분 함수.
  * 부록 A.1 · [§A.1.1](appendix-a1/index.html#app-a1-s1)
*
  * machine configuration
  * 기계 구성
  * 프로그램 카운터, 스택, 상태의 세쌍.
  * 부록 A.1 · [B.3](machine-card/index.html#machine-b3)
*
  * program counter
  * 프로그램 카운터
  * 다음 명령어의 위치.
  * 부록 A.1 · [B.3](machine-card/index.html#machine-b3)
*
  * stack
  * 스택
  * 맨 위 원소가 왼쪽에 놓인 정수의 유한 리스트.
  * 부록 A.1 · [B.3](machine-card/index.html#machine-b3)
*
  * branch distance
  * 상대 거리
  * 분기 명령어 바로 다음 위치를 기준으로 한 부호 있는 변위.
  * 부록 A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * conditional branch instruction
  * 조건 분기 명령어
  * beq 또는 ble 명령어.
  * 부록 A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * branch instruction
  * 분기 명령어
  * `branch(d)`: 프로그램 카운터를 pc에서 pc+1+d로 옮긴다. 나머지 구성 요소는 그대로다.
  * 부록 A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * compilation with two distances
  * 거리를 인자로 받는 조건식 컴파일
  * `cbexp(b,d1,d0)`: b를 위한 코드로, 제어가 코드 끝에서 d1 또는 d0만큼 떨어진 곳에 이른다.
  * 부록 A.2 · [§A.2.1](appendix-a2/index.html#app-a2-s1)
*
  * contract of compiled Boolean expressions
  * 조건식 코드의 계약
  * K가 놓인 어느 위치에서 시작해도 스택과 상태를 유지하면서 $`\mathit{pc}+|K|+\mathrm{sel}(B(b,\sigma),d_1,d_0)`에 도달한다(정의 A.2.1).
  * 부록 A.2 · [§A.2.2](appendix-a2/index.html#app-a2-s2)
*
  * true exit / false exit
  * 참 출구 / 거짓 출구
  * pc에 놓인 블록 K의 두 목적지 pc+|K|+d1과 pc+|K|+d0.
  * 부록 A.2 · [§A.2.2](appendix-a2/index.html#app-a2-s2)
*
  * backward branch
  * 뒤로 가는 분기
  * 변위가 음수인 분기 명령어. 컴파일된 모든 반복문의 끝에 놓인다.
  * 부록 A.3 · [§A.3.1](appendix-a3/index.html#app-a3-s1)
*
  * contract of compiled commands
  * 명령 코드의 계약
  * 모든 $`\sigma\vdash c\Downarrow\sigma'`과 at(C,pc,K)를 만족하는 모든 C, pc, S에 대해 $`C\vdash\langle\mathit{pc},S,\sigma\rangle\to^*\langle\mathit{pc}+|K|,S,\sigma'\rangle`이 성립한다(정의 A.3.1).
  * 부록 A.3 · [§A.3.2](appendix-a3/index.html#app-a3-s2)
*
  * layout of a compiled command
  * 명령 컴파일의 배치
  * 코드 블록의 위치를 기준으로 각 부분이 시작하는 곳. 반복문에서 검사는 pc, 본체는 pc+|Kb|, 후방 분기는 pc+|Kb|+|K1|, 끝은 pc+|Kb|+|K1|+1에 놓인다.
  * 부록 A.3 · [§A.3.1](appendix-a3/index.html#app-a3-s1)
*
  * terminates / diverges / goes wrong (machine)
  * 정상 종료 / 발산 / 오류로 멈춤
  * 컴파일된 프로그램의 세 가지 동작(B.9).
  * 부록 A.3 · [B.9](machine-card/index.html#machine-b9)
*
  * test (of a conditional or loop)
  * 검사 코드
  * 컴파일된 분기나 반복문 맨 앞에 놓이는 가드의 코드 cbexp(b,0,|K1|+1).
  * 부록 A.3 · [§A.3.1](appendix-a3/index.html#app-a3-s1)
*
  * abstract evaluation
  * 추상 평가
  * eval♯(e, A)와 B♯(b, A). 모든 피연산자를 알면 계산한 값, 그 외에는 ⊤을 얻는다.
  * 부록 A.4 · [§A.4.2](appendix-a4/index.html#app-a4-s2)
*
  * abstract state
  * 추상 상태
  * 이름에서 추상 값으로 가는 함수로, 유한 개의 예외를 제외하면 값이 ⊤이다. \{x ↦ 7\}처럼 항목을 나열해 적으며, \{\}는 항목이 없는 경우다.
  * 부록 A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * abstract transfer
  * 추상 전이
  * c에 대한 재귀로 정의한 f♯\_c : Σ♯ → Σ♯(정의 A.4.6).
  * 부록 A.4 · [§A.4.2](appendix-a4/index.html#app-a4-s2)
*
  * abstract value
  * 추상 값
  * 정수 또는 ⊤. ⊤은 ‘알 수 없음’으로 읽는다.
  * 부록 A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * analysis soundness
  * 분석 건전성
  * 정리 A.4.8. 전달 결과가 입력 추상 상태로 표현되는 상태에서 시작한 실행의 모든 최종 상태를 나타낸다.
  * 부록 A.4 · [§A.4.3](appendix-a4/index.html#app-a4-s3)
*
  * concretization
  * 구체화
  * γ(A)는 A의 모든 항목 x ↦ n에 대해 $`\sigma(x)=n`을 만족하는 상태 $`\sigma`의 집합이다.
  * 부록 A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * describes (an abstract state describes a state)
  * 기술하다
  * $`\sigma\in\gamma(A)`이면 추상 상태 $`A`가 상태 $`\sigma`를 나타낸다.
  * 부록 A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * entry (of an abstract state)
  * 항목
  * A(x) = n이고 n이 정수인 쌍 x ↦ n.
  * 부록 A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * join
  * 이음
  * 이름마다 a = a'이면 a ⊔ a' = a이고, 아니면 결과가 ⊤이다. 추상 상태의 합류는 공통 항목을 남기며, 두 상태의 최소 상계다.
  * 부록 A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * precision order
  * 정밀도 순서
  * 한 추상 상태가 다른 추상 상태의 모든 항목을 포함하면 앞의 상태가 뒤의 상태 이하이다. 위로 갈수록 정보가 줄어든다. 알려진 정수는 ‘알 수 없음’보다 아래에 있고, 빈 추상 상태가 최대 원소다.
  * 부록 A.4 · [§A.4.1](appendix-a4/index.html#app-a4-s1)
*
  * constant folding
  * 상수 접기
  * 피연산자가 리터럴인 연산을 컴파일 시점에 계산하는 것.
  * 부록 A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * constant propagation
  * 상수 전파
  * 변수를 읽는 식을 추상 상태가 그 변수에 기록한 리터럴로 바꾸는 것.
  * 부록 A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * program transformation
  * 프로그램 변환
  * 각 프로그램을 다른 프로그램으로 보내는 함수.
  * 부록 A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * simplifying constructor
  * 단순화 생성자
  * 부분을 조합해 식, 가드, 명령을 만들면서 상수인 부분을 단순화하는 함수. 어떤 상태에서든 원래의 값을 보존한다.
  * 부록 A.5 · [§A.5.1](appendix-a5/index.html#app-a5-s1)
*
  * loop-head state
  * 루프 머리 추상 상태
  * 반복 가드를 검사할 때마다 그때의 상태를 나타내는 추상 상태 `f♯_W(A)`.
  * 부록 A.5 · [§A.5.2](appendix-a5/index.html#app-a5-s2)
*
  * bounded iteration
  * 제한 반복
  * `iter(F,D,n,X)`: `F(X) ⊆ X`가 될 때까지 `F`를 적용하고, 연료를 다 쓰면 대체 집합을 반환한다.
  * 부록 A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * dead variable
  * 죽은 변수
  * `live(c,L)`에 속하지 않는 이름.
  * 부록 A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * fallback set
  * 대체 집합
  * 연료를 다 썼을 때 반환하는 집합 `D`.
  * 부록 A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * fuel
  * 연료
  * 반복 횟수에 상한을 두는 자연수 `n`.
  * 부록 A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * live variable
  * 생존 변수
  * `live(c,L)`에 속하는 이름. `c` 실행 전 그 이름의 값이 `c` 실행 후 `L`에 속한 이름의 값에 영향을 줄 수 있다.
  * 부록 A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * liveness transfer
  * 생존 전달 함수
  * `live(c,L)`: `c`를 실행한 뒤 `L`을 관찰할 때 `c`의 실행 직전에 필요한 이름의 집합.
  * 부록 A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * loop head
  * 루프 머리
  * 반복 가드를 검사하기 직전의 지점.
  * 부록 A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * observed set
  * 관찰 집합
  * 명령 실행 뒤 읽는 이름의 집합 `L`.
  * 부록 A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * pre-fixed point
  * 전고정점
  * `F(H) ⊆ H`를 만족하는 집합 `H`. CS에서는 ‘pre-fixpoint’로도 적으며, Leroy의 강의에서는 같은 부등식을 ‘후고정점’이라고 부른다.
  * 부록 A.6 · [§A.6.2](appendix-a6/index.html#app-a6-s2)
*
  * read names
  * 읽는 변수
  * `RV(c)`: 명령의 식과 가드에 등장하는 이름. 대입 대상은 제외한다.
  * 부록 A.6 · [§A.6.1](appendix-a6/index.html#app-a6-s1)
*
  * dead assignment
  * 죽은 대입
  * `elim(x := e, L)`에서 `x ∉ L`인 대입
  * 부록 A.7 · [§A.7.1](appendix-a7/index.html#app-a7-s1)
*
  * dead-assignment elimination
  * 죽은 대입 제거
  * 죽은 대입을 skip으로 바꾸는 변환 `elim(c, L)`(정의 A.7.1)
  * 부록 A.7 · [§A.7.1](appendix-a7/index.html#app-a7-s1)
*
  * total function
  * 전체 함수
  * 정의역의 모든 원소에 정의된 함수.
  * 1장 · [§1.1](chapter-01/index.html#ch01-s1)
*
  * witness
  * 증인
  * 존재 명제를 성립시키는 대상을 말한다. 예를 들어 호어 삼중항이 타당하지 않음을 보이는 상태가 있다.
  * 10장 · [§10.3](chapter-10/index.html#ch10-s3)
*
  * node
  * 노드
  * 트리나 그래프의 위치. 유도 트리에서 규칙을 적용한 한 지점이 그 예다.
  * 4장 · [연습문제](chapter-04/index.html#ch04-s4)
*
  * oracle
  * 오라클
  * 단언 사이의 함의가 타당한지와 같은 질의에 답한다고 가정하는 절차.
  * 12장 · [§12.7](chapter-12/index.html#ch12-s7)
:::

# 2부 · 함수와 타입
%%%
tag := "glossary-part-2"
number := false
%%%

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * environment
  * 환경
  * 변수 이름을 값에 대응시킨 것. CEK 기계는 클로저를 호출할 때 저장해 둔 바인딩을 사용한다. [§31.2](chapter-31/index.html#ch31-s2)의 의미 환경은 각 변수에 그 타입의 의미에 속하는 원소를 배정한다.
  * 16장 · [§16.3](chapter-16/index.html#ch16-s3)
*
  * closure (of a function)
  * 클로저
  * 함수 추상화와 나중에 호출할 때 쓰려고 보존한 환경의 쌍.
  * 16장 · [§16.3](chapter-16/index.html#ch16-s3)
*
  * abstraction
  * 람다 추상
  * `λx.t`, 매개변수가 `x`이고 본체가 `t`인 함수
  * 14장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * alpha-equivalence
  * 알파 동치
  * 매개변수와 그 매개변수가 바인딩하는 출현의 이름을 함께 바꾸어 얻는 항 사이의 관계
  * 14장 · [§14.1](chapter-14/index.html#ch14-s1)
*
  * application
  * 적용
  * `t1 t2`, 함수 항을 인자에 적용한 것
  * 14장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * body
  * 본체
  * 추상화의 매개변수 범위에 있는 항 또는 반복할 때마다 실행하는 명령.
  * 14장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * bound occurrence
  * 묶인 출현
  * 같은 이름을 가진 매개변수의 추상화 본체 안에 있는 출현
  * 14장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * capture
  * 포획
  * 삽입한 항의 자유 출현이 대상 항의 추상화에 바인딩되는 현상
  * 14장 · [§14.2](chapter-14/index.html#ch14-s2)
*
  * capture-avoiding substitution
  * 포획 회피 치환
  * `[x ↦ s]t`: `x`의 자유 출현을 `s`로 바꾼다. 삽입할 항의 자유 변수를 포획할 매개변수가 있다면 이름을 바꾼다.
  * 14장 · [§14.2](chapter-14/index.html#ch14-s2)
*
  * closed term
  * 닫힌 항
  * 자유 변수가 없는 항
  * 14장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * fresh variable
  * 새 변수
  * 주어진 항 어디에도 출현하지 않고 주어진 변수들과도 다른 변수
  * 14장 · [§14.1](chapter-14/index.html#ch14-s1)
*
  * parameter
  * 매개변수
  * 추상화가 바인딩하는 변수.
  * 14장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * size of a term
  * 항의 크기
  * 구문 트리의 노드 수
  * 14장 · [§14.1](chapter-14/index.html#ch14-s1)
*
  * term
  * 항
  * 타입 없는 람다 계산법의 변수, 추상화, 적용 가운데 하나.
  * 14장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * call by name
  * 이름 호출
  * 피연산자를 평가하지 않은 채 치환하는 전략
  * 15장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * call by value
  * 값 호출
  * 피연산자가 값일 때만 해당 레덱스를 축약하는 전략
  * 15장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * computation rule / congruence rule
  * 계산 규칙 / 합동 규칙
  * 평가 전제가 없는 평가 규칙 / 평가 전제가 있는 평가 규칙
  * 15장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * contract (a redex)
  * (레덱스를) 축약하다
  * `(λx.t₁₂) t₂`를 `[x ↦ t₂]t₁₂`로 바꾸는 것
  * 15장 · [§15.2](chapter-15/index.html#ch15-s2)
*
  * determinacy of one-step evaluation
  * 한 걸음 평가의 결정성
  * 주어진 전략에서 각 항의 다음 항은 많아야 하나다.
  * 15장 · [§15.3](chapter-15/index.html#ch15-s3)
*
  * evaluation strategy
  * 평가 전략
  * 다음으로 축약할 레덱스를 정하는 한 걸음 규칙들의 집합
  * 15장 · [§15.2](chapter-15/index.html#ch15-s2)
*
  * confluence
  * 합류성
  * 축약 관계를 고정하면 같은 항에서 출발하는 임의의 두 유한 경로의 끝을 공통 항으로 더 축약할 수 있다.
  * 15장 · [§15.5](chapter-15/index.html#ch15-s5)
*
  * weak / strong normalization
  * 약정규화 / 강정규화
  * 주어진 관계에서 정규형에 도달하는 축약이 존재함 / 모든 축약 경로가 유한함.
  * 15장 · [§15.7](chapter-15/index.html#ch15-s7)
*
  * normal form
  * 정규형
  * 한 걸음도 내디딜 수 없는 항
  * 15장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * operator / operand
  * 연산자 / 피연산자
  * 적용 `t₁ t₂`에서 항 `t₁` / 항 `t₂`
  * 15장 · [§15.2](chapter-15/index.html#ch15-s2)
*
  * redex
  * 레덱스
  * `(λx.t12) t2` 형태의 항
  * 15장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * value
  * 값
  * 카드에서 제시하는 값의 형태 중 하나를 따르는 항
  * 15장 · [C.1](lambda-card/index.html#lambda-c1)
*
  * diamond property
  * 다이아몬드 성질
  * `t`가 한 걸음에 `t₁` 또는 `t₂`로 축약되면, 두 항 모두 한 걸음에 공통 항 `u`로 축약된다.
  * 15장 · [§15.5](chapter-15/index.html#ch15-s5)
*
  * parallel reduction
  * 병렬 축약
  * `t`에 이미 있는 레덱스의 임의의 부분집합을 동시에 축약하는 한 걸음 관계 `t ⇉ t'`.
  * 15장 · [§15.6](chapter-15/index.html#ch15-s6)
*
  * complete development
  * 완전 전개
  * `t`에 이미 있는 모든 레덱스를 한꺼번에 축약해 얻는 항 `t*`.
  * 15장 · [§15.6](chapter-15/index.html#ch15-s6)
*
  * continuation
  * 연속
  * CEK 기계가 보관하는, 처리를 기다리는 평가 문맥 프레임(`halt`, `arg`, `fn`)을 안쪽부터 쌓은 스택.
  * 16장 · [§16.5](chapter-16/index.html#ch16-s5)
*
  * frame
  * 프레임
  * 평가 문맥이나 연속 스택에서 처리를 기다리는 기본 층 하나.
  * 16장 · [§16.5](chapter-16/index.html#ch16-s5)
*
  * unloading
  * 펼쳐 읽기
  * 미뤄 둔 치환을 모두 수행하여 클로저, 연속, CEK 상태를 항이나 평가 문맥으로 되돌려 읽는 것.
  * 16장 · [§16.6](chapter-16/index.html#ch16-s6)
*
  * static / dynamic scoping
  * 정적 / 동적 유효 범위
  * 함수의 자유 변수를 함수가 정의된 환경(클로저)에서 찾는 방식과 호출 지점의 호출자 환경에서 찾는 방식.
  * 16장 · [§16.7](chapter-16/index.html#ch16-s7)
*
  * static semantics / dynamic semantics
  * 정적 의미론 / 동적 의미론
  * 타입 규칙처럼 실행에 앞서 항을 분류하는 규칙 / 항이 실행 중 어떻게 동작하는지 기술하는 규칙.
  * 17장 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * canonical form
  * 정준형
  * 주어진 타입의 값이 취할 수 있는 형태.
  * 17장 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * evaluation derivation
  * 평가 유도
  * 평가 규칙을 사용한 한 걸음 `t → t'`의 유도.
  * 17장 · [§17.2](chapter-17/index.html#ch17-s1)
*
  * inversion of typing
  * 타입 판단의 역전
  * 타입 판단을 만들어 낼 수 있는 전제를 알아내는 것. 예를 들어 17장에서 조건식의 타입을 유도하려면 가드가 Bool 타입이고 두 분기가 결과 타입이어야 한다.
  * 17장 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * numeric value
  * 수 값
  * `0` 또는 수 값 `nv`에 대한 `succ nv`.
  * 17장 · [§17.2](chapter-17/index.html#ch17-s1)
*
  * preservation
  * 보존
  * 타입이 `T`인 항을 한 걸음 평가하면 타입이 `T`인 항을 얻는다.
  * 17장 · [§17.4](chapter-17/index.html#ch17-s3)
*
  * progress (of a typed term)
  * 진행
  * 타입이 있는 닫힌 항은 값이거나 한 걸음 진행할 수 있다.
  * 17장 · [§17.4](chapter-17/index.html#ch17-s3)
*
  * safety table
  * 안전성 표
  * 구문 요소의 묶음마다 정준형, 진행의 경우, 보존의 경우를 한 행에 모은 C.8의 표.
  * 17장 · [§17.5](chapter-17/index.html#ch17-s4)
*
  * stuck term
  * 막힌 항
  * 값이 아닌 닫힌 정규형.
  * 17장 · [§17.2](chapter-17/index.html#ch17-s1)
*
  * type safety
  * 타입 안전성
  * 타입이 있는 닫힌 프로그램의 실행에서 각 단계의 항은 값이거나 한 걸음 진행할 수 있다. 참조가 있으면 빈 저장소에서 시작해 매 걸음 현재 저장소를 사용한다. [C.8](lambda-card/index.html#lambda-c8)을 보라.
  * 17장 · [§17.5](chapter-17/index.html#ch17-s4)
*
  * typing judgment
  * 타입 판단
  * 타입 규칙으로 정의하는 `Γ | Σ ⊢ t : T`
  * 17장 · [C.2](lambda-card/index.html#lambda-c2)
*
  * well-typed term
  * 타입이 있는 항
  * 어떤 타입 `T`에 대해 `⊢ t : T`인 항 `t`.
  * 17장 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * permutation (of a context)
  * 순열 (문맥의)
  * 같은 바인딩을 다른 순서로 나열한 문맥
  * 18장 · [§18.2](chapter-18/index.html#ch18-s2)
*
  * substitution lemma (typing)
  * 타입 보존 항 치환 보조정리
  * 정리 18.11. `Γ,x:S ⊢ t:T`와 `Γ ⊢ s:S`로부터 `Γ ⊢ [x↦s]t:T`를 얻는다.
  * 18장 · [§18.3](chapter-18/index.html#ch18-s3)
*
  * typing context
  * 타입 문맥
  * 서로 다른 변수의 바인딩 `x:T`로 이루어진 유한열
  * 18장 · [§18.1](chapter-18/index.html#ch18-s1)
*
  * weakening
  * 약화
  * 새 변수의 바인딩을 추가해도 타입 판단이 보존된다.
  * 18장 · [§18.2](chapter-18/index.html#ch18-s2)
*
  * codomain (of a function type)
  * 공역
  * `T_1 → T_2`에서 `T_2`
  * 19장 · [§19.1](chapter-19/index.html#ch19-s1)
*
  * domain (of a function type)
  * 정의역
  * `T_1 → T_2`에서 `T_1`
  * 19장 · [§19.1](chapter-19/index.html#ch19-s1)
*
  * case term / branch
  * case 항 / 가지
  * `case t0 of inl x1 ⇒ t1 | inr x2 ⇒ t2`. 두 분기는 `t1`과 `t2`다.
  * 20장 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * Curry–Howard correspondence
  * 커리–하워드 대응
  * 타입을 명제로, 유도를 증명으로, 항을 증명의 기록으로 읽는 대응
  * 20장 · [§20.5](chapter-20/index.html#ch20-s4)
*
  * empty type
  * 빈 타입
  * `Empty`는 닫힌 값이 없는 타입이다. `abort_T t`로 제거한다(Curry–Howard 대응에서 거짓을 나타낸다).
  * 20장 · [§20.5](chapter-20/index.html#ch20-s4)
*
  * injection
  * 주입
  * 두 주입 형태 `inl t as T`, `inr t as T`
  * 20장 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * left / right summand
  * 왼쪽 / 오른쪽 합항
  * `T1 + T2`에서 왼쪽의 `T1` / 오른쪽의 `T2`
  * 20장 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * pair / component
  * 쌍 / 성분
  * `{t1,t2}`. 첫째 성분은 `t1`이고 둘째 성분은 `t2`다.
  * 20장 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * product type
  * 곱 타입
  * `T1 × T2`, 쌍의 타입
  * 20장 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * projection
  * 사영
  * 두 사영 `t.1`, `t.2`
  * 20장 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * sum type
  * 합 타입
  * `T1 + T2`, `T1`이나 `T2` 타입의 항에 태그를 붙인 값의 타입
  * 20장 · [§20.3](chapter-20/index.html#ch20-s2)
*
  * algebraic data type
  * 대수적 데이터 타입
  * 곱, 합, `μ`로 만든 재귀 데이터 타입. 생성자에는 주입과 `fold`를, `match`에는 `unfold`와 `case`를 사용한다.
  * 21장 · [§21.7](chapter-21/index.html#ch21-s7)
*
  * iso-recursive / equi-recursive
  * 동형 재귀 / 동치 재귀
  * `μX.T`와 그 펼침 `[X↦μX.T]T`를 명시적인 `fold`와 `unfold`를 통한 동형으로 보는 관례와 정규 트리로서 같은 타입으로 보는 관례
  * 21장 · [§21.5](chapter-21/index.html#ch21-s5)
*
  * recursive type
  * 재귀 타입
  * `μX.T`, 자신을 참조할 수 있도록 `X`를 바인딩하는 타입
  * 21장 · [§21.5](chapter-21/index.html#ch21-s5)
*
  * checker
  * 타입 검사기
  * 주석 달린 항에 적용하는 정의 22.1의 함수 `check`
  * 22장 · [§22.2](chapter-22/index.html#ch22-s1)
*
  * constraint set
  * 제약 집합
  * 타입 사이의 등식으로 이루어진 유한 집합
  * 22장 · [C.5](lambda-card/index.html#lambda-c5)
*
  * degree (of a constraint set)
  * 차수
  * (타입 변수 수, 전체 크기)라는 쌍을 사전식 순서로 비교한다.
  * 22장 · [§22.4](chapter-22/index.html#ch22-s3)
*
  * more general
  * 더 일반적인
  * `σ ⊑ σ'`: 어떤 `γ`에 대해 `σ' = γ ∘ σ`가 성립한다.
  * 22장 · [C.5](lambda-card/index.html#lambda-c5)
*
  * occurs check
  * 출현 검사
  * `unify`에서 `X`를 `T`에 바인딩하기 전에 수행하는 검사 `X ∉ FV(T)`
  * 22장 · [C.5](lambda-card/index.html#lambda-c5)
*
  * principal type
  * 주 타입
  * 주 해의 타입. 그 타입에 치환을 적용하여 해당 항의 모든 타입을 얻을 수 있다.
  * 22장 · [§22.5](chapter-22/index.html#ch22-s4)
*
  * principal unifier
  * 주 단일화자
  * 같은 제약 집합의 모든 단일화자보다 일반적인 단일화자(`⊑`)
  * 22장 · [C.5](lambda-card/index.html#lambda-c5)
*
  * size (of a type)
  * 크기
  * 타입의 노드 수
  * 22장 · [§22.4](chapter-22/index.html#ch22-s3)
*
  * type substitution
  * 타입 치환
  * 타입 변수에서 타입으로 가는 유한 사상. 모든 변수에 동시에 적용한다.
  * 22장 · [C.5](lambda-card/index.html#lambda-c5)
*
  * type variable
  * 타입 변수
  * `X, Y, Z`: C.4′(21장)에서는 `μ`가 바인딩하는 변수, C.5에서는 추론으로 결정할 미지의 타입, C.7(26장)에서는 ∀, ∃, 타입 추상화, 패키지 풀기가 바인딩하는 변수.
  * 21장 · [C.4′](lambda-card/index.html#lambda-c4p)
*
  * unification
  * 단일화
  * 제약 집합의 주 단일화자를 계산하는 일. 주 단일화자가 없으면 실패한다.
  * 22장 · [§22.3](chapter-22/index.html#ch22-s2)
*
  * unifier
  * 단일화자
  * 제약 집합에 있는 모든 등식의 양변을 같게 만드는 치환
  * 22장 · [C.5](lambda-card/index.html#lambda-c5)
*
  * generalization
  * 일반화
  * let의 우변 타입에 나타나는 타입 변수에 양화하는 것
  * 23장 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * generalization condition
  * 일반화 조건
  * 양화되는 변수는 어느 것도 Γ에서 자유롭지 않다.
  * 23장 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * instance (of a scheme)
  * 인스턴스
  * 스킴 `∀X1…Xn.T`의 인스턴스 `[X1↦S1,…,Xn↦Sn]T`
  * 23장 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * let-polymorphism
  * let 다형성
  * let으로 바인딩한 변수를 타입 스킴의 여러 인스턴스로 쓰는 것
  * 23장 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * quantified variable
  * 양화 변수
  * 스킴 `∀X1…Xn.T`에서 양화된 `Xi` 중 하나
  * 23장 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * type scheme
  * 타입 스킴
  * `∀X1…Xn.T`. 문맥에만 등장한다.
  * 23장 · [§23.2](chapter-23/index.html#ch23-s2)
*
  * algorithmic subtyping
  * 알고리즘적 서브타이핑
  * 명시적인 S-Refl이나 S-Trans 규칙을 쓰지 않는 구문 주도 부분타입 관계 `⊢_a S <: T`
  * 24장 · [§24.7](chapter-24/index.html#ch24-s7)
*
  * contravariant
  * 반변
  * `→`의 정의역처럼 부분타입 순서를 뒤집는 타입 위치(`S <: T ⇒ C[T] <: C[S]`)
  * 24장 · [§24.3](chapter-24/index.html#ch24-s3)
*
  * covariant
  * 공변
  * `→`의 공역이나 레코드 필드처럼 부분타입 순서를 보존하는 타입 위치(`S <: T ⇒ C[S] <: C[T]`)
  * 24장 · [§24.3](chapter-24/index.html#ch24-s3)
*
  * invariance (of Ref)
  * 불변성
  * `S <: T`와 `T <: S`가 모두 성립해야 `C[S]`와 `C[T]`를 관련짓는 타입 위치. 가변 참조 `Ref T`에는 이 조건이 필요하다.
  * 24장 · [§24.3](chapter-24/index.html#ch24-s3), [§24.6](chapter-24/index.html#ch24-s6)
*
  * record type
  * 레코드 타입
  * `{ℓ_i : T_i}`, 서로 다른 레이블을 가진 유한 개의 필드를 모은 것
  * 24장 · [§24.2](chapter-24/index.html#ch24-s2)
*
  * subsumption
  * 포섭
  * 타입 규칙 `T-Sub`. `Γ ⊢ t : S`와 `S <: T`가 성립하면 `Γ ⊢ t : T`가 성립한다.
  * 24장 · [§24.2](chapter-24/index.html#ch24-s2)
*
  * subtype
  * 하위 타입
  * `S <: T`에서 왼쪽의 `S`. `T` 타입을 요구하는 자리에 `S` 타입의 값을 안전하게 쓸 수 있다.
  * 24장 · [§24.1](chapter-24/index.html#ch24-s1)
*
  * subtyping
  * 서브타이핑
  * 안전한 대체 가능성에 따라 타입을 순서 짓는 관계 `S <: T`
  * 24장 · [§24.2](chapter-24/index.html#ch24-s2)
*
  * supertype
  * 상위 타입
  * `S <: T`에서 오른쪽의 `T`
  * 24장 · [§24.1](chapter-24/index.html#ch24-s1)
*
  * variance
  * 변성
  * 부분타입 관계에서 타입 생성자의 특정 위치가 보이는 성질. 공변, 반변, 불변이 있다.
  * 24장 · [§24.3](chapter-24/index.html#ch24-s3)
*
  * allocation
  * 할당
  * 아직 할당되지 않은 위치에 새 셀을 만드는 것(E-RefV)
  * 25장 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * cell
  * 셀
  * 저장소에서 한 위치에 대응하는 항목
  * 25장 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * location
  * 위치
  * 실행 중 사용하는 셀의 이름. 어떤 프로그램에도 나타나지 않는 값이다.
  * 25장 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * store (of a running term)
  * 저장소
  * 위치에서 값으로 가는 유한 사상 μ.
  * 25장 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * store update lemma
  * 저장소 갱신 보조정리
  * 보조정리 25.7. 셀의 타입에 맞는 값을 쓰면 저장소의 타입 판단이 보존된다.
  * 25장 · [§25.2](chapter-25/index.html#ch25-s2)
*
  * store typing
  * 저장소 타입
  * 각 위치를 그 내용물의 타입에 대응시키는 유한 사상 Σ
  * 25장 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * store weakening
  * 저장소 약화
  * 보조정리 25.6. 저장소 타입을 확장해도 타입 판단이 보존된다.
  * 25장 · [§25.2](chapter-25/index.html#ch25-s2)
*
  * value restriction
  * 값 제한
  * let의 우변이 값일 때에 한해 일반화한다.
  * 25장 · [§25.4](chapter-25/index.html#ch25-s4)
*
  * well-typed store
  * 타입이 맞는 저장소
  * `Γ | Σ ⊢ μ`: 두 정의역이 같고 저장된 각 값이 기록된 타입을 갖는다.
  * 25장 · [§25.1](chapter-25/index.html#ch25-s1)
*
  * abstract type
  * 추상 타입
  * 패키지를 푸는 본체 안의 타입 변수 `X`
  * 26장 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * client (of a package)
  * 클라이언트
  * 패키지를 푸는 항
  * 26장 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * escape condition
  * 탈출 조건
  * T-Unpack의 부수 조건 `X ∉ FV(T2)`
  * 26장 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * existential type
  * 존재 타입
  * `{∃X,T}`, 패키지의 타입
  * 26장 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * package
  * 패키지
  * `{*U,t} as {∃X,T}`, 표현 타입과 구현을 함께 담은 것
  * 26장 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * representation type
  * 표현 타입
  * 패키지 안에 감춘 타입 `U`
  * 26장 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * type abstraction
  * 타입 추상화
  * `λX.t`, `t`에 적힌 타입에서 타입 변수를 바인딩하는 항
  * 26장 · [§26.1](chapter-26/index.html#ch26-s1)
*
  * type application
  * 타입 적용
  * `t [T]`, 타입 인자를 제공하는 항
  * 26장 · [§26.1](chapter-26/index.html#ch26-s1)
*
  * type substitution lemma
  * 타입 치환 보조정리
  * 타입 유도 전반에서 타입 변수를 올바르게 구성된 타입으로 치환해도, 치환한 문맥 아래에서 판단이 보존된다.
  * 26장 · [§26.3](chapter-26/index.html#ch26-s3)
*
  * universal type
  * 전칭 타입
  * `∀X.T`, 타입 추상화의 타입
  * 26장 · [§26.1](chapter-26/index.html#ch26-s1)
*
  * unpacking
  * 패키지 열기
  * 패키지를 푸는 형태 `let {X,x} = t1 in t2`
  * 26장 · [§26.2](chapter-26/index.html#ch26-s2)
*
  * well-formed type
  * 정형 타입
  * 자유 타입 변수가 모두 Γ에 바인딩된 타입
  * 26장 · [C.7](lambda-card/index.html#lambda-c7)
*
  * exception
  * 예외
  * `raise v`로 시작하는 비지역적 제어 이전. `try … with`가 예외를 잡을 때까지 처리기 없는 바깥 프레임들을 걷어 낸다.
  * 27장 · [§27.1](chapter-27/index.html#ch27-s1)
*
  * handler
  * 처리기
  * `try t1 with t2`에서 `t1`이 값 `v`를 던질 때 호출하는 함수 `t2 : T_exn → T`
  * 27장 · [§27.2](chapter-27/index.html#ch27-s2)
*
  * uncaught exception
  * 잡히지 않은 예외
  * 값과 막힌 구성 어느 쪽에도 속하지 않는 종료 구성 `raise v`
  * 27장 · [§27.3](chapter-27/index.html#ch27-s3)
*
  * handler-free frame
  * 처리기 없는 프레임
  * `try □ with t2`를 제외한 한 층짜리 평가 문맥 `E_nf`. 예외가 전파될 때 버려진다.
  * 27장 · [§27.2](chapter-27/index.html#ch27-s2)
*
  * continuation-passing style (CPS)
  * 연속 전달 양식 (CPS)
  * 모든 함수가 남은 계산을 연속 매개변수 `k`로 명시적으로 받는 프로그램 형태
  * 27장 · [§27.5](chapter-27/index.html#ch27-s5)
*
  * answer type
  * 답 타입
  * CPS 변환에서 연속 `¬T = T → R`의 고정된 최종 결과 타입 `R`
  * 27장 · [§27.5](chapter-27/index.html#ch27-s5)
*
  * administrative step
  * 관리 걸음
  * 원본 계산에서 유래한 축약과 구별되는 축약. CPS 변환이 넣은 연속 람다를 베타 축약한다.
  * 27장 · [§27.6](chapter-27/index.html#ch27-s6)
*
  * first-class continuation
  * 일급 연속
  * `callcc`로 값으로 만들고 `throw`로 호출할 수 있는 연속
  * 27장 · [§27.7](chapter-27/index.html#ch27-s7)
*
  * structural rule
  * 구조 규칙
  * 가정의 순서를 바꾸거나 가정을 버리거나 복제하는 방법을 정하는 문맥 조작 규칙. 교환, 약화, 축약이 있다.
  * 28장 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * contraction
  * 축약 (구조 규칙)
  * 같은 문맥 가정을 여러 번 사용하는 것. 선형 타입 체계와 아핀 타입 체계 모두 금지한다.
  * 28장 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * substructural type system
  * 부분구조 타입 체계
  * 약화, 축약, 교환 중 하나 이상을 제한하는 타입 체계
  * 28장 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * linear type
  * 선형 타입
  * 값을 정확히 한 번 써야 하는 타입. 약화와 축약을 모두 금지한다.
  * 28장 · [§28.3](chapter-28/index.html#ch28-s3)
*
  * affine type
  * 아핀 타입
  * 값을 많아야 한 번 쓸 수 있는 타입. 약화는 허용하고 축약은 금지한다.
  * 28장 · [§28.2](chapter-28/index.html#ch28-s2)
*
  * context split
  * 문맥 분할
  * 하위 항들에 선형 자원을 나누어 주는 서로소 분할 `Γ = Γ1 ⊎ Γ2`
  * 28장 · [§28.3](chapter-28/index.html#ch28-s3)
*
  * tensor product
  * 텐서 곱
  * 곱셈적 쌍 타입 `T1 ⊗ T2`. 두 성분이 서로소인 문맥 부분을 각각 소비하며, `let ⟨x, y⟩ = t1 in t2`로 함께 제거한다.
  * 28장 · [§28.3](chapter-28/index.html#ch28-s3)
*
  * resource safety
  * 자원 안전성
  * 선형 자원 복제(해제 후 사용)와 암묵적 누수를 막는 정적 보장
  * 28장 · [§28.6](chapter-28/index.html#ch28-s6)
*
  * ownership / borrowing
  * 소유권 / 빌림
  * 단일 소유자의 이동 의미론(아핀 타입 규칙)에 일정 범위에서 임시로 쓰는 공유 참조 또는 배타 참조(`&T`, `&mut T`)를 결합한 방식
  * 28장 · [§28.8](chapter-28/index.html#ch28-s8)
*
  * freshness
  * 새 변수 조건
  * 새로 도입한 변수가 지정된 이름들과 겹치지 않아야 한다는 조건. 저장소의 새 위치에는 이미 할당된 위치와 겹치지 않는다는 조건을 적용한다.
  * 14장 · [§14.2](chapter-14/index.html#ch14-s2)
*
  * Further problem
  * 심화 문제
  * 장의 핵심 결과나 기법을 확장하는 추가 연습문제.
  * 14장 · [연습문제](chapter-14/index.html#ch14-s5)
*
  * Next.
  * 이어지는 내용.
  * 뒷 장들이 현재 장의 결과를 어떻게 쓰는지 미리 보여 주는 장 도입부의 안내.
  * 14장 · [14장](chapter-14/index.html#ch14)
*
  * Source sections
  * 원전 절
  * 인용한 원전의 관련 절을 나열한 카드로 가는 링크.
  * 14장 · [출처와 형식화](chapter-14/index.html#ch14-notes)
*
  * well-typed
  * 타입이 있는
  * 타입 규칙에 따라 타입을 갖는 성질.
  * 17장 · [§17.3](chapter-17/index.html#ch17-s2)
*
  * Peirce’s law
  * Peirce 법칙
  * 고전 논리의 원리 `((A → B) → A) → A`.
  * 20장 · [§20.6](chapter-20/index.html#ch20-s5)
*
  * reflexive–transitive closure
  * 반사적·추이적 닫힘
  * 주어진 관계를 0걸음 이상 적용하여 얻는 관계.
  * 15장 · [§15.5](chapter-15/index.html#ch15-s5)
*
  * inhabits
  * 원소
  * 항에 주어진 타입이 있으면 그 항은 그 타입의 거주자다.
  * 21장 · [§21.7](chapter-21/index.html#ch21-s7)
:::

# 3부 · 논리적 관계와 PCF
%%%
tag := "glossary-part-3"
number := false
%%%

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * full beta-reduction
  * 완전 베타 축약
  * 추상화 본체를 포함하여 항 어디에 있는 레덱스든 축약할 수 있는 한 걸음 관계 `t →_β t'`.
  * 15장 · [§15.5](chapter-15/index.html#ch15-s5); 30장 · [§30.2](chapter-30/index.html#ch30-s2)
*
  * neutral term
  * 중립 항
  * 람다 추상화와 구별되는 항. 순수 STLC에서는 변수나 적용이다. 적용에서 함수 위치에 놓아도 최상위에 새 레덱스가 생기지 않는다.
  * 30장 · [§30.2](chapter-30/index.html#ch30-s2)
*
  * reducibility candidate
  * 환원 가능성 후보
  * Girard의 닫힘 조건 세 가지를 만족하는 항의 집합. CR1은 강한 정규화, CR2는 축약에 대한 보존, CR3은 중립항의 약한 머리 확장이다.
  * 30장 · [§30.3](chapter-30/index.html#ch30-s3)
*
  * weak head expansion
  * 약한 머리 확장
  * 항 `t`가 중립항이고 `t`의 한 걸음 축약 결과 `t'`이 모두 `Red_T`에 속하면 `t`도 `Red_T`에 속한다(조건 CR3).
  * 30장 · [§30.4](chapter-30/index.html#ch30-s4)
*
  * reducible substitution
  * 환원 가능한 치환
  * 각 변수 `x : S ∈ Γ`를 항 `γ(x) ∈ Red_S`로 보내는 닫는 치환 `γ`.
  * 30장 · [§30.5](chapter-30/index.html#ch30-s5)
*
  * client body / counter context
  * 클라이언트 본문 / 카운터 문맥
  * 문맥 `Γ_ctr = start:X, tick:X→X, get:X→Nat`에서 타입을 갖는 항.
  * 31장 · [§31.2](chapter-31/index.html#ch31-s2)
*
  * client fragment
  * 클라이언트 조각
  * 타입은 `X | Nat | T→T`, 항은 변수, 추상화, 적용이다.
  * 31장 · [§31.2](chapter-31/index.html#ch31-s2)
*
  * client tree
  * 클라이언트 트리
  * done, adv, test로 만든 일차 클라이언트.
  * 31장 · [§31.1](chapter-31/index.html#ch31-s1)
*
  * counter observation
  * 관찰값
  * `obs(k,d)`: 클라이언트 트리가 한 원소를 받아 반환하는 수.
  * 31장 · [§31.1](chapter-31/index.html#ch31-s1)
*
  * fundamental theorem (of a logical relation)
  * 기본 정리
  * 타입이 있는 모든 항은 관련된 환경에서 자기 자신과 관련되거나(31장), 모든 가약 치환 아래에서 `Red_T`를 만족한다(30장). 36장 정리 36.6은 형식적 근사 관계의 기본 정리다(Cambridge 강의 노트에서는 기본 성질이라 부른다).
  * 30장 · [§30.5](chapter-30/index.html#ch30-s5); 31장 · [§31.3](chapter-31/index.html#ch31-s3)
*
  * logical relation
  * 논리 관계
  * 타입을 지표로 하는 술어(단항, 30장) 또는 이항 관계 `R_T`(31장)의 족. 함수가 관련된 인자를 관련된 결과로 보내도록 타입에 대한 재귀로 정의한다.
  * 30장 · [§30.3](chapter-30/index.html#ch30-s3); 31장 · [§31.3](chapter-31/index.html#ch31-s3)
*
  * meaning (of a type, of a term)
  * 의미
  * `⟦T⟧_A`는 타입에 대응하는 집합이고, `⟦t⟧_A ρ`는 환경에서 타입을 갖는 항이 나타내는 원소다. 34장부터 ⟦T⟧는 영역이고 ⟦t⟧ρ는 그 원소다(정의 34.7–34.8).
  * 31장 · [§31.2](chapter-31/index.html#ch31-s2)
*
  * related environments
  * 관계된 환경
  * 문맥의 모든 바인딩 `x:T`에 대해 `ρ(x) R_T ρ'(x)`가 성립한다.
  * 31장 · [§31.3](chapter-31/index.html#ch31-s3)
*
  * representation independence
  * 표현 독립성
  * 추상 타입의 두 구현 중 어느 쪽을 써도 각 클라이언트의 관찰 결과가 같다는 성질.
  * 31장 · [§31.4](chapter-31/index.html#ch31-s4)
*
  * endofunctor
  * 자기함자
  * 범주(여기서는 타입과 함수)에서 자기 자신으로 가는 함자 `F`. 타입에는 `A ↦ F A`, 함수에는 `h : A → B ↦ F h : F A → F B`를 적용하면서 항등과 합성을 보존한다.
  * 32장 · [§32.5](chapter-32/index.html#ch32-s4)
*
  * F-algebra
  * F-대수
  * 시그니처 `F`의 연산을 묶는 구조 사상 `α : F A → A`를 갖춘 대수의 바탕 `A`.
  * 32장 · [§32.5](chapter-32/index.html#ch32-s4)
*
  * fold fusion
  * 접기 융합
  * `h`가 대수 `O`에서 `O'`으로 가는 준동형이면 `h ∘ fold_O = fold_{O'}`이다. 따라서 폴드와 그 후처리를 한 번의 폴드로 합칠 수 있다.
  * 32장 · [§32.4](chapter-32/index.html#ch32-s3)
*
  * Lambek’s lemma
  * Lambek 보조정리
  * 초기 `F`-대수의 구조 사상 `in : F μF → μF`는 동형이고, 역은 `fold (F in)`이다.
  * 32장 · [§32.5](chapter-32/index.html#ch32-s4)
*
  * admissible property
  * 허용 성질
  * ⊥에서 성립하고 사슬에 대해 닫힌 성질.
  * 33장 · [§33.4](chapter-33/index.html#ch33-s3)
*
  * chain-closed property
  * 사슬 닫힌 성질
  * 증가열의 모든 원소에서 성립하면 그 증가열의 최소 상계에서도 성립하는 성질.
  * 33장 · [§33.4](chapter-33/index.html#ch33-s3)
*
  * continuous function
  * 연속 함수
  * 증가열의 최소 상계를 보존하는 단조 함수.
  * 33장 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * domain
  * 영역
  * 최소 원소가 있고 모든 증가열에 최소 상계가 있는 부분 순서.
  * 33장 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * flat domain
  * 평탄 영역
  * 집합의 모든 원소 아래에 ⊥을 추가하고 그 외에는 서로 다른 원소 사이에 순서 관계를 두지 않은 것. 예로 7장의 Σ\_⊥과 ℕ\_⊥을 들 수 있다.
  * 33장 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * function domain
  * 함수 영역
  * 두 영역 사이의 연속 함수를 점별 순서로 정렬한 것.
  * 33장 · [§33.3](chapter-33/index.html#ch33-s2)
*
  * monotone function
  * 단조 함수
  * d ⊑ d′ ⇒ f(d) ⊑ f(d′)을 만족하는 함수.
  * 33장 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * Scott induction (fixed-point induction)
  * Scott 귀납 (고정점 귀납)
  * 연속 함수 f가 보존하는 허용 성질은 lfp(f)에서도 성립한다.
  * 33장 · [§33.4](chapter-33/index.html#ch33-s3)
*
  * strict function
  * 엄격 함수
  * ⊥을 ⊥으로 보내는 함수. 이름은 7장의 엄격 확장에서 가져왔다.
  * 33장 · [§33.2](chapter-33/index.html#ch33-s1)
*
  * numeral
  * 수 항
  * 수 값 n̄. `0`에 `succ` 연산을 n번 적용한 값이다.
  * 34장 · [§34.1](chapter-34/index.html#ch34-s1)
*
  * PCF
  * PCF
  * 불리언 값, 자연수, 함수를 갖춘 타입 언어. 이름 호출 평가와 재귀 연산자 `fix`를 사용한다.
  * 34장 · [§34.1](chapter-34/index.html#ch34-s1)
*
  * recursion operator
  * 재귀 연산자
  * 항을 만드는 연산자 `fix`. 값 호출 작은걸음은 [§21.3](chapter-21/index.html#ch21-s3), 이름 호출 큰걸음과 최소 고정점은 [§34.1](chapter-34/index.html#ch34-s1)에서 다룬다.
  * 21장 · [§21.3](chapter-21/index.html#ch21-s3)
*
  * soundness of evaluation
  * 평가의 건전성
  * `t ⇓ v`이면 `⟦t⟧ = ⟦v⟧`이다(정리 34.11).
  * 34장 · [§34.4](chapter-34/index.html#ch34-s4)
*
  * unfolding equation
  * 펼침 등식
  * 재귀 항의 의미는 펼친 항의 의미와 같다.
  * 34장 · [§34.4](chapter-34/index.html#ch34-s4)
*
  * closure under evaluation
  * 평가에 대한 닫힘
  * `t`의 모든 값이 `t'`의 값이면, `t`를 형식적으로 근사하는 모든 원소가 `t'`도 형식적으로 근사한다.
  * 35장 · [§35.3](chapter-35/index.html#ch35-s3)
*
  * computational adequacy
  * 계산적 적절성
  * 기저 타입의 닫힌 항이 수나 참·거짓을 나타내면, 그 항을 평가해 해당 값을 얻을 수 있다.
  * 35장 · [§35.1](chapter-35/index.html#ch35-s1)
*
  * formal approximation relation
  * 형식 근사 관계
  * `d ◁_T t`는 ‘`d`가 `t`를 형식적으로 근사한다’고 읽는다. ⟦T⟧의 원소와 타입 `T`의 닫힌 항을 잇는 관계로, `T`에 대한 재귀로 정의한다.
  * 35장 · [§35.2](chapter-35/index.html#ch35-s2)
*
  * ground type
  * 기저 타입
  * Nat 타입 또는 Bool 타입.
  * 35장 · [§35.1](chapter-35/index.html#ch35-s1)
*
  * related pair
  * 관계된 쌍
  * `d ◁_T u`를 만족하는 쌍 `(d, u)`.
  * 35장 · [§35.2](chapter-35/index.html#ch35-s2)
*
  * closing substitution
  * 닫는 치환
  * 문맥의 각 변수에 지정된 타입의 닫힌 항을 하나씩 대응시킨 것.
  * 30장 · [§30.5](chapter-30/index.html#ch30-s5); 36장 · [§36.2](chapter-36/index.html#ch36-s1)
*
  * related environment and substitution
  * 관계된 환경과 치환
  * 문맥의 모든 변수 `x_i`에 대해 `ρ(x_i) ◁_{T_i} u_i`가 성립한다.
  * 36장 · [§36.2](chapter-36/index.html#ch36-s1)
*
  * contextual equivalence
  * 문맥 동치
  * 같은 PCF 타입의 두 닫힌 항이 타입이 있는 모든 기저 결과 타입의 닫는 문맥에서 같은 기저 관찰값을 준다.
  * 37장 · [§37.4](chapter-37/index.html#ch37-s4)
*
  * full abstraction
  * 완전 추상화
  * 선택한 관찰 아래에서 두 항의 표시가 같은 것과 문맥적으로 동치인 것이 정확히 일치한다는 성질. 34장의 PCF 모델에서는 표시의 같음이 문맥 동치를 함의한다.
  * 37장 · [§37.5](chapter-37/index.html#ch37-s5)
*
  * parallel or
  * 병렬 논리합
  * 두 인자 중 하나가 참이면 다른 쪽이 정의되지 않아도 참을 반환하는 불 함수.
  * 37장 · [§37.5](chapter-37/index.html#ch37-s5)
*
  * simulation
  * 모의
  * 한 체계의 동작을 다른 체계의 동작과 맞추는 관계 또는 증명.
  * 31장 · [§31.1](chapter-31/index.html#ch31-s1)
:::
