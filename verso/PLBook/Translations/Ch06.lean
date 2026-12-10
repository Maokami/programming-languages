-- English SHA-256: 1b69732eed573d95dcb30f6f8262854a7a19877b2c7b606557e01359a967f17a
-- Terminology SHA-256: 4fbc21643750802a56cbc950eb3c5fe4b4c7460464ef92cbb0fe2cc66ca2374d
import PLBook.Disclosure
import PLBook.IMP.Paths

open Verso.Genre Manual

#doc (Manual) "종료하는 실행의 동치" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

2장은 종료하는 실행을 트리로 나타낸다. 5장은 skip에서 끝나는 경로로 나타낸다. 순차 합성에서 트리는 피연산자마다 자식을 하나씩 두는 반면, 경로는 첫째 피연산자가 실행되는 동안 둘째 피연산자를 잔여 명령에 남겨 둔다. 두 그림을 맞추려면 더 큰 명령 안에서 한 명령을 실행하는 것에 관한 보조정리가 필요하다.

# 순차 합성 안의 경로
%%%
tag := "ch06-s1"
%%%

2장 정의 2.1의 판단과 5장 §5.2를 사용한다. 순차 합성의 오른쪽 명령은 고정하고 왼쪽에는 구멍을 남긴다. 구멍을 나머지 명령 $`c`로 채우면 $`c;k`가 된다. 이 구멍이 있는 순차 합성을 접미사 $`k`를 가진 *순차 합성 문맥*이라 한다. 이 장에서 $`k`는 A.5처럼 가드가 선택한 가지가 아니라 임의의 명령이다. 경로를 따라 모든 명령에 이 연산을 적용하되 상태는 그대로 두는 것을 *경로 올리기*라 한다.

아주 작은 궤적으로, 상태 `σ`에서 `σ₁ = σ[x ↦ 2]`의 skip으로 가는 대입 `x := 2`를 보자. 접미사는 `y := x`로 고정한다. 올리면 결합된 명령의 전이가 하나 생기고, 그 목표는 상태 `σ₁`에서의 `skip; y := x`이다. 서로 다른 이름 `x`와 `y`에 대해, 이 시점의 증명은 `y`가 *예전* 값을 가진다는 것을 아직 알고 있다. 올려진 경로에서는 접미사의 전이를 하나도 쓰지 않았다. skip이 제거된 뒤에야 다음 대입이 이미 갱신된 `x`를 읽는다.

*보조정리 6.1 (올리기).* $`\left\langle {c,\sigma} \right\rangle\rightarrow^{n}\left\langle {c',\sigma'} \right\rangle`이면 다음이 성립한다.

$$`\left\langle {c\ \text{;}\ k,\sigma} \right\rangle\rightarrow^{n}\left\langle {c'\ \text{;}\ k,\sigma'} \right\rangle.`

*증명.* 경로를 따라 각 구성의 명령을 접미사 $`k`를 가진 순차 합성으로 바꾼다. 원래의 각 간선은 5장 정의 5.1의 올리기 규칙에 의해 정확히 하나의 간선이 된다. $`n = 0`이면 변환된 양 끝점이 일치한다. 이 구성은 모든 중간 상태를 보존한다. $`\square`

특히 $`c' = \mathsf{skip}`이면 올려진 경로의 마지막 구성에는 *여전히 접미사가 들어 있다*. $`\left\langle {\mathsf{skip}\text{;}\ k,\sigma'} \right\rangle`에서 $`\left\langle {k,\sigma'} \right\rangle`로 한 걸음 더 나아간다. 이 걸음을 잊으면 끝점을 이을 수 없는 경로 조각이 된다.

이 구성은 이어 붙이기와 어울린다. 앞부분의 계산이 어떤 잔여 `c'`와 상태 `σ₁`에서 두 경로로 나뉘었다면, 두 경로를 따로 올려도 `σ₁`에서 같은 절단점 `c'; k`를 얻는다. 거기서 이어 붙이면 올려진 전체 경로가 된다. 이 관찰 덕분에 독자는 편한 중간 계산에서 걸음을 묶을 수 있고, 묶음마다 접미사의 동작을 다시 찾아낼 필요가 없다. 이는 규칙의 비대칭도 설명한다. 5장 정의 5.1에는 왼쪽 명령이 끝나지 않은 동안 오른쪽 명령의 걸음을 올리는 규칙이 없으므로, 순차 합성 문맥에서 바뀌는 명령은 항상 왼쪽이다.

# 실행 트리에서 경로로
%%%
tag := "ch06-s2"
%%%

*정리 6.2 (종료하는 실행의 동치).* 모든 $`c,\sigma,\sigma'`에 대해, $`\sigma \vdash c \Downarrow \sigma'`이 성립하는 것과 $`\left\langle {c,\sigma} \right\rangle\rightarrow^{*}\left\langle {\mathsf{skip},\sigma'} \right\rangle`이 성립하는 것은 동치이다.

정방향은 주어진 실행 유도에 대한 귀납법으로 증명한다. $`D:\sigma\vdash c\Downarrow\sigma'`에 대한 귀납 성질은 다음과 같다.

$$`P(D)\coloneqq\langle c,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle.`

skip에서는 간선이 없는 경로를 택한다. 대입에서는 갱신 걸음 하나를 택한다. 조건문에서는 선택된 가지의 걸음을 택하고, 가지의 귀납가정이 주는 경로를 이어 붙인다.

*순차 합성의 경우.*

1. $`P(D):\langle c_1;c_2,\sigma\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`을 보여야 한다. $`D:\sigma\vdash(c_1;c_2)\Downarrow\sigma'`의 마지막 규칙이 $`D_1:\sigma\vdash c_1\Downarrow\sigma_1`과 $`D_2:\sigma_1\vdash c_2\Downarrow\sigma'`을 준다. 귀납가정은 $`P(D_1):\langle c_1,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle`과 $`P(D_2):\langle c_2,\sigma_1\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이다.
2. 5장 보조정리 5.3에 따라 이 경로들의 길이 $`i,j`를 택한다. 첫째 경로에 접미사 $`c_2`로 보조정리 6.1을 적용한다. 이는 $`i`걸음 만에 $`\langle\mathsf{skip};c_2,\sigma_1\rangle`에 이른다.
3. 맨 앞의 skip을 버린다. 이는 한 걸음으로 $`\langle c_2,\sigma_1\rangle`에 이르며, 이것이 둘째 가정의 정확한 시작 구성이다.
4. 둘째 경로를 이어 붙인다. 결과 경로는 다음과 같다.

$$`\langle c_1;c_2,\sigma\rangle\to^i\langle\mathsf{skip};c_2,\sigma_1\rangle
\to\langle c_2,\sigma_1\rangle\to^j\langle\mathsf{skip},\sigma'\rangle.`

길이는 $`i+1+j`이다. 보조정리 5.3이 필요한 유한 경로를 준다. $`c_1`이 이미 skip이면 $`i=0`이고, skip을 버리는 간선은 여전히 필요하다.

*반복문의 경우.* 가드가 거짓이면 skip으로 나가는 간선을 택한다. 가드가 참이면, 반복문을 $`W`, 그 본체를 $`a`, 본체의 결과를 $`\sigma_1`이라 쓴다. 작은걸음 반복 규칙은 먼저 $`\left\langle {a\ \text{;}\ W,\sigma} \right\rangle`로 간다. 본체의 귀납가정을 그 문맥으로 올리고, $`\sigma_1`에서 skip을 버린 다음, $`\sigma_1`에서 시작하는 반복문의 귀납가정을 이어 붙인다. 두 가정은 $`\langle a,\sigma\rangle\to^*\langle\mathsf{skip},\sigma_1\rangle`과 $`\langle W,\sigma_1\rangle\to^*\langle\mathsf{skip},\sigma'\rangle`이다. 두 가정이 모두 자식 유도에 관한 것이므로 귀납법은 정당하다. 이로써 정방향이 증명된다.

예로 `x = 0`인 상태에서 `while x < 1 do x := x + 1`을 쓴다. 이 반복문을 $`W`, 대입을 $`a`, $`\sigma_1=\sigma[x\mapsto1]`이라 쓴다. 네 간선은 다음과 같다.

$$`\langle W,\sigma\rangle\to\langle a;W,\sigma\rangle\to\langle\mathsf{skip};W,\sigma_1\rangle
\to\langle W,\sigma_1\rangle\to\langle\mathsf{skip},\sigma_1\rangle.`

# 경로에서 실행 트리로
%%%
tag := "ch06-s3"
%%%

역방향은 경로 길이에 대한 귀납법으로 증명한다. 5장 보조정리 5.3에 따라 각 유한 경로는 어떤 길이 $`j`를 가진다. 귀납 성질은 다음과 같다.

$$`Q(j)\coloneqq\forall c,\sigma,\sigma',\quad
\langle c,\sigma\rangle\to^j\langle\mathsf{skip},\sigma'\rangle\ \Longrightarrow\ \sigma\vdash c\Downarrow\sigma'.`

더 짧은 경로에 가정을 적용하려면, 복원한 실행을 간선 하나만큼 거꾸로 확장해야 한다.

*보조정리 6.3 (한 걸음 앞의 실행).* $`\left\langle {c,\sigma} \right\rangle\rightarrow\left\langle {d,\sigma_1} \right\rangle`이고 $`\sigma_1 \vdash d \Downarrow \sigma'`이면 $`\sigma \vdash c \Downarrow \sigma'`이다.

*증명.* 임의의 최종 상태 $`\sigma'`을 허용하면서 걸음의 유도에 대해 귀납한다. $`\langle c,\sigma\rangle`에서 $`\langle d,\sigma_1\rangle`로 가는 간선에 대해 성질은 $`\forall \sigma',\ (\sigma_1\vdash d\Downarrow\sigma')\Rightarrow(\sigma\vdash c\Downarrow\sigma')`이다. 대입에서는 잔여 명령이 skip이므로 역전으로 $`\sigma' = \sigma_1`을 얻는다. 대입 규칙이 결과를 준다. 끝난 왼쪽 skip을 버리는 경우에는 순차 합성 규칙으로 skip 유도를 앞에 붙인다. 조건문에서는 이미 알려진 검사와 가지의 유도를 쓴다. 거짓 가드로 반복문을 빠져나가는 경우에는 skip에 역전을 쓰고 반복문 종료 규칙을 쓴다.

참 가드로 반복문이 한 걸음 나아가는 경우 잔여 명령은 본체 다음에 반복문이 오는 것이다. 이것의 큰걸음 순차 합성을 역전시켜 중간 상태, 본체 유도, 반복문 유도를 복원한다. 정확히 이것들을 반복문 반복 규칙의 전제로 쓴다.

마지막으로 걸음이 올려진 것이라 하자. $`c=c_1;k`, $`d=c_1';k`이고 전제는 $`\left\langle {c_1,\sigma} \right\rangle\rightarrow\left\langle {c_1',\sigma_1} \right\rangle`이다. 주어진 $`c_1'\ \text{;}\ k`의 실행을 역전시키면 어떤 $`\sigma_2`에 대해 $`\sigma_1 \vdash c_1' \Downarrow \sigma_2`와 $`\sigma_2 \vdash k \Downarrow \sigma'`을 얻는다. 전제의 가정은 $`\forall \sigma',\ (\sigma_1\vdash c_1'\Downarrow\sigma')\Rightarrow(\sigma\vdash c_1\Downarrow\sigma')`이다. 이를 $`\sigma_2`에 적용하면 $`\sigma \vdash c_1 \Downarrow \sigma_2`를 얻는다. 이 실행을 $`\sigma_2`에서의 접미사와 합친다. 이 경우들이 작은걸음 규칙을 모두 다룬다. $`\square`

정리 6.2를 마치면 다음과 같다. 길이가 0이면 양 끝점이 일치한다. 즉 $`c=\mathsf{skip}`이고 $`\sigma=\sigma'`이다. skip 규칙이 필요한 실행을 준다. 길이가 $`j+1`이면 첫 간선이 $`\langle d,\sigma_1\rangle`에 이른다고 하자. 나머지 경로의 길이는 $`j`이고 $`\langle\mathsf{skip},\sigma'\rangle`에서 끝난다. $`d,\sigma_1,\sigma'`에 $`Q(j)`를 적용하면 $`\sigma_1\vdash d\Downarrow\sigma'`을 얻는다. 그러면 보조정리 6.3이 $`\sigma\vdash c\Downarrow\sigma'`을 준다. $`\square`

방금 계산한 경로를 거꾸로 따라가 보자. 마지막 구성에서는 skip 규칙이 최종 상태까지의 실행을 증명한다. 그 앞의 걸음은 가드가 거짓인 반복문에서 왔다. skip의 실행을 역전시키면 시작 상태와 최종 상태가 같음을 알 수 있으므로, 반복문 종료 규칙이 직전 구성의 실행을 증명한다. 그 앞의 skip 제거는 skip 규칙을 왼쪽 자식으로 하는 순차 합성 실행을 만들어 되돌린다. 이 단계에서 갱신된 상태의 `skip; W`에 대한 큰걸음 트리가 있다. 올려진 대입 걸음을 되돌리면 이것을 예전 상태의 `(x := x + 1); W`에 대한 트리로 바꾸어야 한다.

방금 말한 두 상태가 바로 보조정리 6.3이 구성과 임의의 *공통* 최종 상태에 관한 것인 이유이다. 기존 순차 합성 트리를 역전시키면 특정한 중간 상태를 얻는다. 이 예에서는 왼쪽 skip이 그 중간 상태를 갱신된 상태로 강제한다. 거기서 끝나는 대입 규칙을 붙이고, 오른쪽 부분트리는 보존하며, 순차 합성을 다시 만든다. 마지막으로 처음의 참 가드를 써서 반복문 반복 규칙을 복원한다. 거꾸로 가는 각 단계는 같은 최종 목표를 가진 새 유도를 만들며, 대입이 수행한 상태 갱신의 역을 요구하는 단계는 없다.

# 끝점이 기록하는 것
%%%
tag := "ch06-s4"
%%%

이 정리는 가능한 *종료 최종 상태*를 식별한다. 유도의 높이를 경로의 길이와 동일시하지는 않는다. 대입 두 개가 이어진 경우 두 잎의 높이는 모두 0이고 순차 합성 트리의 높이는 1이다(2장 §2.4). 경로의 길이는 3이다. 두 번의 쓰기와 skip의 제거이다. 또 종료하는 실행이 없을 때 이 정리만으로 무한 경로가 만들어지지도 않는다. 5장은 특정 프로그램에 대해 명시적인 무한 경로의 증거를 제시했다.

끝점 정리는 끝점만으로 서술된 사실을 옮길 수 있다. 예를 들어 같은 시작 구성에서 skip으로 가는 두 작은걸음 경로가 각각 상태 `σ'`과 `σ''`에서 끝난다고 하자. 역방향 함의는 같은 명령과 시작 상태에 대한 두 유도를 준다. 3장의 결정성에 의해 `σ' = σ''`이다. 이는 *종료 결과*의 유일성에 대한 다른 증명이다. 이것이 첫 작은 걸음의 유일성까지 함의하지는 않는다. 다른 전이 체계는 두 경로로 갈라졌다가 나중에 다시 만날 수 있다. 두 경로가 같은 종료 상태를 가지는 동안에도 시작 구성은 후속 구성을 둘 가질 수 있다.

# 연습문제
%%%
tag := "ch06-s5"
number := false
%%%

*6.1.* 순차 합성된 두 대입의 작은 걸음 수를 세어라. 대응하는 큰걸음 트리의 크기를 규칙 적용 횟수로 세어 답하라.

*6.2.* 보조정리 6.3의 참 반복문 경우에서, 큰걸음 규칙에 필요한 세 전제를 그 상태와 함께 써라.

*6.3.* 어떤 올리기 보조정리가 $`\left\langle {a,\sigma} \right\rangle\rightarrow^{n}\left\langle {\mathsf{skip},\sigma'} \right\rangle`이면 $`\left\langle {a\ \text{;}\ k,\sigma} \right\rangle\rightarrow^{n}\left\langle {k,\sigma'} \right\rangle`이라고 주장한다. $`n = 0`에서 이를 반박하고 진술을 바로잡아라.

*더 나아간 문제.* 대입 전이를 새 잔여 명령 `pending(x,v)`를 거치는 두 전이로 바꾼다. 첫째는 식을 현재 상태에서 평가하여 정수값 `v`를 기록하고, 둘째는 `v`를 쓰고 skip으로 간다. 반복문이 없는 원천 명령에 대해, 이 정제가 종료 최종 상태를 보존함을 보이고 경로 길이의 변화를 계산하라.

::::proofExercise
$`c_1;c_2`의 실행 트리가 주어졌을 때 그 작은걸음 경로를 구성하라. 중간 상태는 그 경로의 어디에 나타나는가?

:::disclosure
증명 개요

트리에서는 실행 유도에 대해 귀납한다. skip에서 끝나는 경로에서는 그 길이에 대해 귀납하며, 보조정리 6.3으로 첫 간선 이전의 실행을 복원한다.
:::
::::

# 세미나 읽기
%%%
tag := "ch06-s6"
number := false
%%%

*정의 · 10분.* 중간 상태 $`\sigma_1`을 가진 순차 합성 트리를 그려라. 그 옆에 길이가 $`i,j`인 유한 경로 두 개를 놓아라.

*공동 증명 · 30분.* 간선이 두 개인 경로에 대해, 이어서 모든 유한 경로에 대해 보조정리 6.1(올리기)을 증명하라. 참가자 한 명에게 순차 합성 경우의 두 경로를 연결하고 추가된 간선에 이름을 붙이게 하라.

*증명 검토 · 20분.* 올려진 걸음에 대한 역방향을 복원하라. 길이가 0인 경로의 경우를 확인하고, 이 정리가 끝점에 대해 무엇을 확립하는지 말하라.

*진행자 힌트.* 한 구성에서 접미사를 가리고, 왼쪽 걸음을 수행한 뒤 접미사를 되돌려라. 마지막 잔여를 둘째 경로의 원하는 시작과 비교하라.

# 해답과 더 읽을거리
%%%
tag := "ch06-s7"
number := false
%%%

*6.1.* 각 대입은 간선 하나이다. 그 사이에서 skip을 버리는 간선이 하나 더 있어 간선은 세 개이다. 트리에는 대입 규칙 적용이 두 번, 순차 합성 규칙 적용이 한 번 있다. 여기서는 두 수가 모두 3이다. `skip; skip`에서는 간선이 하나면 충분하지만 실행 트리에는 여전히 규칙 적용이 세 번 있다.

*6.2.* $`\sigma`에서 가드가 성립하고, 본체가 $`\sigma`에서 $`\sigma_1`까지 실행되며, 반복문이 $`\sigma_1`에서 $`\sigma'`까지 실행된다. 가드는 걸음에서 온다. 두 실행 유도와 $`\sigma_1`은 잔여 순차 합성의 역전에서 온다.

*6.3.* $`a = \mathsf{skip}`, $`\sigma = \sigma'`로 놓는다. 간선이 없는 경로는 $`\mathsf{skip}\text{;}\ k`를 구문적으로 그대로 둔다. 올바른 결론은 $`n`개의 간선으로 $`\mathsf{skip}\text{;}\ k`에 이르거나 $`n + 1`개의 간선으로 $`k`에 이른다는 것이다.

*더 나아간 문제.* `⟨x := e,σ⟩`에서 갱신된 상태의 skip으로 가던 옛 대입 간선을 `⟨pending(x,eval(e,σ)),σ⟩`로 가는 간선과 원래 끝점으로 가는 또 다른 간선으로 바꾼다. 새 구문은 원천 프로그램에서 쓸 수 없고, 그 유일한 규칙은 보류된 갱신을 수행하는 것이다. 순차 합성 안에서는 첫째 간선을 올리고 이어서 둘째 간선을 같은 왼쪽 피연산자 문맥으로 올린다. 어떤 규칙도 그 둘 사이에 무관한 접미사가 실행되도록 허용하지 않는다. 조건 선택과 skip 제거는 원래의 간선을 유지한다.

종료하는 옛 경로를 따라가며 바로 이 대입 간선들을, 둘러싼 순차 합성을 통해 올려진 것까지 포함하여 교체한다. 반대 방향에서는, 활성 위치에 있는 도달 가능한 pending 명령의 모든 출현이 직전의 식 평가에서 비롯되었고 다음에 반드시 그 쓰기를 수행한다. 이런 쌍을 각각 옛 간선 하나로 묶는다. 이는 같은 두 끝점을 주며 양방향의 보존을 확립한다. 원래 경로의 길이가 `i`이고 대입을 `j`번 실행하면, 정제된 경로의 길이는 `i + j`이다. 선택된 가지의 대입만 센다. 선택되지 않은 가지에 구문적으로 있는 대입은 0으로 센다.

*더 읽을거리 · 걸음 세기.* 정방향 구성은 존재 증명 외에 비용 점화식도 준다. 큰걸음 유도에, 구성으로 얻은 작은걸음 경로의 길이를 대응시킨다. 길이는 skip에서 0이고 대입에서 1이다. 조건문에서는 선택된 가지의 길이에 1을 더한다. 순차 합성에서는 두 자식 유도의 길이에 skip을 버리는 한 걸음을 더한다. 빠져나가는 반복문에는 가드 걸음 하나를 계상한다. 반복하는 반복문에는 가드 걸음, 본체 경로, skip을 버리는 걸음, 재귀적으로 구성한 반복문 경로를 계상한다. 이 양들은 모두 *유한한 부분유도*로 계산되므로 점화식은 정초되어 있다.

중간 관찰을 의미 있게 하려면 경로가 무엇을 드러내는지 지정해야 한다. 모든 대입이 대입된 정수를 출력한다고 하자. 출력을 지우면 프로그램 `skip`과 `x := x`는 같은 상태를 보존한다. 출력된 수를 기록하는 관찰자는 둘을 구별할 수 있다. 두 의미론에서 이런 관찰의 동치를 복원하려면, 대응하는 출력을 싣는 큰걸음 판단과 강화된 대응 정리의 증명이 필요하다. skip에서 상태가 일치하는 것만으로도 현재의 정리에는 충분한데, 그 결론이 종료와 그 결과 상태만 묻기 때문이다.

# 출처와 형식화
%%%
tag := "ch06-notes"
number := false
%%%

Leroy는 이 IMP 규칙들에 대해 두 함의를 증명하며, 역방향 함의의 핵심 단계가 보조정리 6.3이다. Nipkow와 Klein은 그들의 전이 규칙에 대해 같은 끝점 동치를 증명한다. [출처와 증명 참고문헌](imp-card/index.html#imp-sources) · [Concrete Semantics, §7.3.1](https://concrete-semantics.org/concrete-semantics.pdf)

* *보조정리 6.1.* 이 책에서 정식화했다. Lean으로 검사됨([`liftLength`](lean/Paths.html#liftLength) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
* *정리 6.2.* 출처: Leroy의 IMP, 실행과 전이의 대응. CS 따름정리 7.16에 해당한다. Lean으로 검사됨([`terminatingEquivalence`](lean/Paths.html#terminatingEquivalence) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
* *보조정리 6.3.* 출처: Leroy의 IMP, 전이 앞의 실행. Lean으로 검사됨([`executionBeforeStep`](lean/Paths.html#executionBeforeStep) · [IMP 카드 참고문헌](imp-card/index.html#imp-sources)).
