# PLBook 서술 표준 (Style Guide)

이 문서는 PL 교과서의 모든 원고 집필·개정·한국어 번역·Lean 형식화에 적용하는 공식 서술 표준이다. 영어 정본(`verso/PLBook/ChNN.lean`)과 한국어 출판 정본(`verso/PLBook/Translations/ChNN.lean`) 양쪽에 공통 적용한다.

> **1–2장 정렬 원칙**: 1–2장의 **주제·정리·학습 순서·내용은 100% 유지**하되, 세 줄 안내 카드·단일 번호 체계·개념 대조표·링크·Lean 4 형식화 카드 및 상단 메타 줄 표준에 맞춰 정렬한다. 이 표준은 책 서문, 부 도입 페이지, 1장부터 전 장에 공통 적용한다.

---

## 요약: 6대 핵심 원칙

| # | 원칙 | 핵심 요구사항 |
|---|---|---|
| 1 | **3단계 지도** | 책 서문(의미론 3갈래 지도) → 부 도입 페이지 → 장 첫머리 3줄 위치 박스 |
| 2 | **수학 교과서 고정 6단 구조** | 동기 → 직관·예시 → 정식 번호 정의 → 정리·증명 전략 개요 → 단계별 증명 → 범위·반례·다음 장 다리 |
| 3 | **핵심 개념의 `Further reading` 추방 금지** | 합동성, Big↔Small 대비, 의미론 분류, 한 걸음 결정성 등 핵심 개념은 반드시 본문 수록 |
| 4 | **단일 번호 체계 + 개념 쌍 대조표 의무화** | `Definition / Example / Lemma / Theorem / Corollary` 단일 연번 + 핵심 대조표 필수 |
| 5 | **한국어 정본 단일화와 자연스러운 수학 문체** | `Translations/` 단일 정본(`Ko/` 단계적 정리), 직역 배제, 논리량·방향 100% 보존 |
| 6 | **Lean 검증·웹 노출 기준** | 1부 의미론 핵심 100% 검증(4장 한 걸음 결정성 포함), 2부 핵심 단계적 확대, 수학 본문 독립 유지 + 정리별 접이식 `Lean 4 형식화` 카드·장 상단 Lean 4 메타 줄 전면 노출 |

---

## 원칙 1. 3단계 지도 (Three-Level Navigation Map)

독학하는 독자와 60분 스터디 발표자 모두 현재 장이 전체 책에서 어떤 역할을 하는지 잃지 않도록 세 층위의 지도를 제공한다.

### 1.1 레벨 1 · 책 서문 (`verso/PLBook.lean`, `verso/PLBook/Translations/home.html`)
- 서문 본문 첫머리에는 3줄 안내 카드를 넣지 않고, 도입 문단들이 끊김 없이 이어지도록 서술한다.
- **의미론 3갈래 지도**를 서문에 명시한다:
  - **실행(운영) 의미론** (*Operational semantics*): 프로그램이 *어떻게* 단계별로 또는 한 번에 계산되는가? (Big-Step, Small-Step, CEK)
  - **표시 의미론** (*Denotational semantics*): 프로그램이 *어떤 수학적 대상(함수·영역 원소)*을 뜻하는가?
  - **공리적 의미론** (*Axiomatic semantics*): 프로그램이 만족하는 *사전·사후 조건 논리 명세*는 무엇인가? (Hoare 논리, `wp`/VCG)
- 1–2장 완료 독자가 큰 그림을 잡을 수 있게 부별 질문, 대상 언어(IMP → CBV 람다 → PCF), 부록(컴파일러·정적 분석)과 `lean4-compiler-verification` 연계 경로를 안내한다.

### 1.2 레벨 2 · 부 도입 페이지 (1부·2부·3부·부록)
각 부의 시작에 1페이지 분량의 도입 페이지를 두고 다음 네 항목을 포함한다.
1. 이 부가 답하려는 중심 질문 1–3개
2. 이 부의 대상 언어와 참조 카드 링크(`imp-card`, `lambda-card`, `machine-card`)
3. 장 간 의존 관계표(또는 간단한 흐름도)
4. 반복되는 대표 증명 기법(예: 1부는 구조적 귀납·유도 귀납·고정점 귀납, 2부는 타입 유도 귀납·정준형·치환 보조정리, 3부는 논리 관계·Scott 귀납)

### 1.3 레벨 3 · 장 첫머리 3줄 안내 카드 (`:::chapterGuide`) + 조용한 Lean 4 메타 줄
1장부터 모든 본편 장과 부록 장의 서두(제목 직후, 첫 절 직전)에 일반 인용구(`>`) 대신 전용 `:::chapterGuide` 블록(`<aside class="chapter-guide">`)으로 3줄 안내 카드를 둔다. Lean으로 검증된 정리가 있는 장에는 그 바로 아래에 한 줄 **Lean 4 메타 줄**을 둔다.

**영어 정본 예시 (Verso 본문 형식)**:
```markdown
:::chapterGuide
*In this chapter.* Part 1 · operational semantics · big-step branch. This is the last big-step chapter before the small-step chapters.

*Limit of Chapter 2.* $`\Downarrow` is a relation defined by six inference rules. Nothing so far guarantees that a command and an initial state have at most one final state.

*Next.* We prove determinacy but not totality; the small-step chapters follow a run one transition at a time.
:::

*Lean 4* · [Determinacy.lean](lean/Determinacy.html) (9 declarations; derivation induction is built into Lean)
```

**한국어 정본 예시**:
```markdown
:::chapterGuide
*이 장에서.* 1부 · 운영적 의미론 · 큰걸음 갈래. 작은걸음 장들에 앞서는 마지막 큰걸음 장이다.

*2장의 한계.* $`\Downarrow`는 여섯 추론 규칙으로 정의한 관계다. 하나의 명령과 초기 상태에 최종 상태가 많아야 하나라는 보장은 아직 없다.

*이어지는 내용.* 이 장은 결정성을 증명하지만 전체성은 증명하지 않는다. 작은걸음 장에서는 실행을 전이 하나씩 따라간다.
:::

*Lean 4* · [Determinacy.lean](lean/Determinacy.html) (9개 선언; 유도에 대한 귀납 원리는 Lean 내장)
```

**라벨 통일 규약**:
- 1행: 영문 `*In this chapter.*` / 한국어 `*이 장에서.*` (부 도입은 `*In this part.*` / `*이 부에서.*`)
- 2행: 선수 지식을 밝힐 때는 `*Prerequisites.*` / `*선수 지식.*`, 목표는 `*Goal.*` / `*이 장의 목표.*`, 직전 장의 한계를 짚을 때는 `*Limit of Chapter N.*` / `*N장의 한계.*`
- 3행: 영문 `*Next.*` / 한국어 `*이어지는 내용.*`

**체크리스트**:
- [ ] `>` 인용구 대신 `:::chapterGuide`를 쓰고, 세 줄 모두 1–2문장 이내로 간결하게 작성했는가?
- [ ] 번역투(`지도 위치.`, `앞선 전제.`, `다음 장과의 연결.`) 없이 통일된 라벨을 썼는가?
- [ ] 앞 장 번호와 다음 장 번호가 현재 목차의 장 번호와 일치하는가?
- [ ] 1–2장의 기존 주제·정리·학습 순서를 보존하면서 3줄 안내 카드와 장 상단 Lean 4 메타 줄을 일관되게 배치했는가?

---

## 원칙 2. 수학 교과서 고정 6단 구조

모든 장의 핵심 전개(및 주요 정리 절)는 다음 여섯 단계를 순서대로 밟는다. 독자가 "왜 이걸 정의하는가"를 모른 채 기호 벽에 부딪히거나, "이 증명 단계가 어디서 나왔는가"를 추측하지 않게 하는 것이 목적이다.

### 6단 흐름

1. **동기 (Motivation)**
   - 구체적인 프로그램 조각, 컴파일러 변환, 타입 오류, 또는 앞 장의 미해결 질문으로 장을 연다.
   - 추상적 선언으로 시작하지 않는다.
2. **직관과 구체적 예시 (Intuition & Concrete Example)**
   - 일반 정의나 정리를 제시하기 **전에** 손으로 끝까지 계산할 수 있는 구체적 예를 최소 하나 둔다.
   - 유도 트리, 상태 변화표, 전이 경로, 타입 유도 등 시각적 계산을 생략하지 않는다.
3. **정식 번호 정의 (Numbered Formal Definition)**
   - 구문, 판단, 추론 규칙, 관계, 보조 함수를 번호 붙은 `*Definition N.k (...).*`로 선언한다.
   - 처음 쓰는 모든 용어와 기호는 그 자리에서 정의하거나 해당 언어 카드 절을 명시적으로 링크한다.
4. **정리 진술과 증명 전략 개요 (Theorem Statement & Proof Strategy Overview)**
   - 양화 범위($\forall, \exists$), 전제, 결론, 증명 방향을 빠짐없이 적은 `*Lemma N.k*` 또는 `*Theorem N.k*`를 진술한다.
   - 본격 증명 직전에 3–5줄짜리 **증명 전략 개요**를 둔다: *귀납 대상이 무엇인가(구문 vs 유도 vs 길이 vs 타입), 왜 단순 귀납이 실패하고 어떤 일반화(양화사 위치 등)가 필요한가*를 먼저 밝힌다.
5. **단계별 증명 (Step-by-Step Proof)**
   - 귀납 성질 $P(\cdot)$와 각 경우의 귀납가정을 말로 뭉뚱그리지 않고 **수식으로 명시**한다.
   - 칠판 발표와 독학에서 그대로 따라 쓸 수 있도록 번호 매긴 단계(`1.`, `2.`, `3.`, ...)로 전개하고, 증명이 끝나면 `$\square$`로 닫는다.
   - 앞 장의 정의·보조정리를 쓰는 단계마다 번호 링크를 붙인다.
6. **범위·반례·다음 장 다리 (Scope, Counterexamples & Bridge)**
   - 정리가 **말하지 않는 것**(전제를 하나 뺐을 때의 반례, 비종료·비결정성·관찰 범위의 한계)을 구체적 반례와 함께 명시한다.
   - 이 한계가 다음 장의 질문으로 어떻게 이어지는지 1문단으로 다리를 놓는다.

### 장 끝 보조 절 구성 (기존 저장소 구조 유지)

본문 6단 전개 뒤에 오는 네 보조 절은 기존 저장소 및 번역 자동화 규약(`docs/korean-translation.ko.md`)과 일치시킨다.

| 영어 절 제목 | 한국어 절 제목 | 역할 |
|---|---|---|
| `Exercises` | `연습문제` | 독자·스터디원이 직접 풀 계산·반례·증명 문제 + `proofExercise` / `disclosure` 힌트 |
| `Reading for the Seminar` | `세미나 읽기` | 60분 스터디 시간 배분(정의 10분 · 공동 증명 30분 · 검토 20분)과 진행자 힌트 |
| `Solutions and Further Reading` | `해답과 더 읽을거리` | 연습문제 해답 + **비핵심** 심화 읽기(원전 비교, 역사적 맥락, 선택 확장) |
| `Sources and Formalization` | `출처와 형식화` | 정의 출처, 정리 번호별 원전 대응표 및 Lean 검사 상태 링크 |

**체크리스트**:
- [ ] 일반 정의·정리 앞에 구체적 계산 예시가 있는가?
- [ ] 증명 시작 전에 귀납 대상과 일반화 이유를 설명하는 전략 개요가 있는가?
- [ ] 귀납 성질과 귀납가정이 모두 수식으로 적혀 있는가?
- [ ] 정리가 적용되지 않는 반례·한계와 다음 장 연결 문단이 있는가?

---

## 원칙 3. 핵심 개념의 `Further reading` 추방 금지

60분 분량 제약을 의식해 교과서 핵심 개념까지 `Further reading`으로 밀어내지 않는다. **교과서 본문 완결성**을 우선하고, 세미나 시간 조절은 `Reading for the Seminar`의 칠판 지정 범위로 관리한다.

### 본문 필수 수록 vs `Further reading` 허용 구분

| 구분 | 반드시 본문에 수록 (추방 금지) | `Further reading`에 허용 |
|---|---|---|
| **의미론 분류·지도** | 실행·표시·공리적 의미론의 삼분 구도와 대응(서문·1부 도입·3·9·10·13장) | 역사적 기원, 문헌별 명칭 변천 |
| **실행 의미론 대비** | Big-Step vs Small-Step의 관찰 차이(비종료·중간 상태·진행·결정성, 4–5장) | 변형 규칙(예: 조건식 단락 평가 변형) 비교 |
| **합동성 (Congruence)** | 프로그램 동치의 전 문맥 합동성(순차 양쪽·조건 분기·루프 본문 치환, 6장) | 국소 관찰자 동치(특정 변수 집합만 관찰 등) 변형 |
| **증명 핵심 보조정리** | 한 걸음 결정성(4장), 비타입 합류성 직관(15장), 단일화 신선성(22장) | 대체 증명 기법(예: 다른 원전의 동치 증명 방식 소개) |
| **언어 기능 핵심** | CEK/클로저(16장), `fix`/ADT(21장) | 본편 밖 고급 확장(동시성, 의존 타입, 효과 핸들러 연구 문헌 포인터) |

**규칙**:
- 대표 정리의 증명이나 다음 장의 이해에 필요한 개념·보조정리를 `Further reading`이나 연습문제 해답에만 숨기지 않는다.
- 60분 스터디에서 시간이 모자라면 본문에서 개념을 빼는 대신, `Reading for the Seminar`에서 “칠판에서 증명할 핵심 1–2경우”를 명시하고 나머지는 독학 읽기로 지정한다.

---

## 원칙 4. 전 장 통합 단일 번호 체계 + 개념 쌍 대조표 의무화

### 4.1 전 장 통합 단일 번호 체계

장 `N` 안의 모든 번호 붙은 수학 블록은 **하나의 연속 카운터** `N.1, N.2, N.3, ...`를 공유하며, 허용하는 결과 종류는 다음 **다섯 가지**로 통일한다.

| 영어 표기 | 한국어 표기 | 사용 기준 |
|---|---|---|
| `Definition N.k` | `정의 N.k` | 구문, 판단, 규칙, 관계, 연산의 정식 정의 |
| `Example N.k` | `예 N.k` | 번호로 재참조할 가치가 있는 대표 계산·반례·구성 |
| `Lemma N.k` | `보조정리 N.k` | 주 정리를 증명하거나 장의 핵심 도구를 세우는 중간 결과 |
| `Theorem N.k` | `정리 N.k` | 장의 대표 결과 또는 독립적으로 반복 인용되는 주요 결과 |
| `Corollary N.k` | `따름정리 N.k` | 직전 정리·보조정리에서 짧은 추론으로 바로 얻는 결과 |

**`Proposition` 통폐합 규칙**:
- 전 장(1–2장 정렬 포함)과 모든 신규 장에서는 `Proposition`을 새로 쓰지 않는다. 주 정리의 디딤돌이면 `Lemma`, 독립된 주요 명제면 `Theorem`으로 분류해 위계를 단순화한다.
- 1–2장도 `1.1, 1.2, ...` 및 `2.1, 2.2, ...` 단일 연번과 5종 체계(`Definition / Example / Lemma / Theorem / Corollary`)로 정렬하며, 기존 독자 북마크와 피드백 앵커는 `verso/passages.py`의 별칭 매핑으로 호환성을 유지한다.
- `verso/translation.py`의 `RESULT` 검사 로직은 전 장의 번역 정합성을 검증한다.

**표기 예시 (영어 / 한국어 1:1 대응)**:
```markdown
*Definition 6.1 (Program equivalence).* ...
*Example 6.2 (Redundant assignment).* ...
*Theorem 6.3 (Loop unfolding).* ...
*Lemma 6.4 (Congruence for loop bodies).* ...
*Theorem 6.5 (Congruence of program equivalence).* ...
*Corollary 6.6 (Substitution inside any context).* ...
```
```markdown
*정의 6.1 (프로그램 동치).* ...
*예 6.2 (불필요한 대입).* ...
*정리 6.3 (루프 펼침).* ...
*보조정리 6.4 (루프 본문에 대한 합동성).* ...
*정리 6.5 (프로그램 동치의 합동성).* ...
*따름정리 6.6 (임의 문맥 안의 치환).* ...
```

### 4.2 개념 쌍 대조표 의무화

서로 대칭이거나 독자가 혼동하기 쉬운 개념 쌍(또는 삼중 대조)이 등장하는 장에서는 **본문에 마크다운(Verso `:::table +header`) 대조표를 의무 수록**한다.

**필수 대조표 목록**:

| 장 | 대조 대상 | 비교 축(최소 열 구성) |
|---|---|---|
| 1장 | 표시적(`eval` 함수) vs 운영적 큰걸음(`⇓` 추론 규칙) | 대상의 종류, 정의 방식, 합성 방식, 존재성·유일성, 주된 증명 기법 |
| 3장 | 구조적 귀납 vs 유도(규칙) 귀납 | 귀납 대상, 귀납가정 형태, while 루프에서 통하는지 여부 |
| 3·9·10·13장 | 실행 의미론 vs 표시 의미론 vs 공리적 의미론 | 핵심 질문, 대상 수학 객체, 비종료 표현, 대표 정리 |
| 4–5장 | Big-Step vs Small-Step 의미론 | 판단 꼴, 중간 상태 관찰, 무한 실행 표현, 결정성·진행 성질 |
| 10–12장 | 부분 정확성 vs 전체 정확성 | Hoare 표기, 비종료 허용 여부, while 규칙(불변식 vs 불변식+변량) |
| 15장 | 값 호출(CBV) vs 이름 호출(CBN) | 인자 평가 시점, 종료성 차이($(\lambda x.1)\,\Omega$), 공유·부수효과 영향 |
| 16장 | 치환 모델 vs 환경·클로저·CEK 기계 | 변수 바인딩 표현, 함수 값 형태, 다음 계산 위치(평가 문맥 vs 연속 스택) |
| 17·19장 | 진행(Progress) vs 보존(Preservation) | 전제, 결론, 막힘(stuck) 배제에서의 역할 |
| 21장 | 등재귀(Equi-recursive) vs 동형재귀(Iso-recursive) | 타입 동치성, `fold`/`unfold` 구문 필요 여부, 타입 검사 난이도 |
| 27장 | 단항 논리 관계 vs 이항 논리 관계 | 관계의 항수(1개 항 vs 2개 항), 목표 성질(강정규화 vs 표현 독립성/동치) |
| 30–33장 | 건전성 vs 계산적 적절성 vs 완전 추상화 | 함의 방향(실행→의미 / 의미→실행 / 문맥 동치⇔의미 동치), PCF 성립 여부 |

---

## 원칙 5. 한국어 정본 단일화와 자연스러운 수학 교과서 문체

### 5.1 한국어 정본 단일화
- **단일 출판 정본**: 모든 출판용 한국어 원고는 `verso/PLBook/Translations/ChNN.lean`에 둔다(서문은 `verso/PLBook/Translations/home.html`).
- **아카이브 `verso/PLBook/Ko/` 보존**:
  - `verso/PLBook/Ko/`의 파일은 초기 스터디 아카이브이며 신규 수정 대상이 아니다.
  - 모든 출판용 한국어 원고와 부 도입(`Part1Intro.lean`, `Part2Intro.lean`)은 `verso/PLBook/Translations/`에서 관리한다.
- **지문·자동 검사 동기화**: 영어 정본이 바뀌면 대응하는 `Translations/ChNN.lean`을 대조 갱신하고, 파일 첫 두 줄의 `-- English SHA-256`과 `-- Terminology SHA-256` 지문을 `python3 verso/translation.py --check N`으로 검증한다.

### 5.2 용어 단일 출처(SSOT)
- `verso/PLBook/Glossary.lean`과 `verso/term-evidence.json`을 영한 용어의 단일 원본으로 삼는다.
- 장마다 핵심 기술 용어가 처음 나올 때는 `한국어(English)`로 병기하고(예: `*구조적 귀납법*(structural induction)`), 이후 같은 개념에는 반드시 하나의 한국어 표기만 쓴다.
- 금지 변형(예: `귀납 가설` → `귀납가정`, `시작 대수` → `초기 대수`, `적합성` → `적절성`, `완전 추상성` → `완전 추상화`, `지수 객체` → `지수 대상`)은 `term-evidence.json`에 등록해 자동 검사로 차단한다.

### 5.3 자연스러운 한국어 수학 교과서 문체 기준

1. **논리량과 방향의 100% 보존**:
   - `for all`(모든), `there exists`(존재한다), `at most one`(많아야 하나), `if and only if`(~일 때, 그리고 오직 그 때에만 / ~와 동치이다)를 생략하거나 약화하지 않는다.
   - 특히 건전성(주어진 유도로부터 성질 도출)과 완전성(성질로부터 유도 구성)의 방향을 절대 뒤바꾸지 않는다.
2. **직역체·영어 수동태·물주 구문 배제**:
   - 무생물 주어("~이 우리에게 ~을 준다", "이 정리는 ~에 의해 증명된다") 대신 자연스러운 능동·한국어 수학 문체("~에서 ~을 얻는다", "이 정리는 ~로 증명한다")를 쓴다.
3. **어미 일관성**:
   - 정의·정리·증명·설명은 간결한 해라체(`~이다`, `~한다`, `~하자`, `~보라`)로 통일한다.
4. **수식·코드 보호**:
   - Verso 수식(`` $`...` ``, `` $$`...` ``) 안의 기호·주석과 코드 블록은 영어 정본과 동일하게 유지한다(`verso/translation.py` 자동 검증 대상).

**문체 개선 예시 (Before / After)**:

| 항목 | 피해야 할 직역체 (Before) | 권장하는 한국어 수학 문체 (After) |
|---|---|---|
| 물주 구문 | "이 보조정리는 우리에게 두 중간 상태가 같다는 것을 준다." | "이 보조정리로부터 두 중간 상태가 같음을 얻는다." |
| 영어 수동태 | "결정성은 유도 트리에 대한 귀납에 의해 증명된다." | "결정성은 유도 귀납으로 증명한다." |
| 긴 관계절 | "어떤 상태로부터 종료하는 실행을 가지지 않는 명령은 쌍을 기여하지 않는다." | "어떤 초기 상태에서 종료 실행이 없는 명령은 상태 쌍을 하나도 만들지 않는다." |
| 양화사 모호화 | "같은 상태에서 실행하면 최종 상태가 같다." | "모든 명령 $c$와 상태 $\sigma, \sigma', \sigma''$에 대해, $\sigma \vdash c \Downarrow \sigma'$이고 $\sigma \vdash c \Downarrow \sigma''$이면 $\sigma' = \sigma''$이다." |

---

## 원칙 6. Lean 검증 기준

### 6.1 검사 상태 4단계 분류 (전 장 의무 표기)

모든 번호 붙은 `Lemma`, `Theorem`, `Corollary`는 장 끝 `Sources and Formalization` (`출처와 형식화`) 절에 아래 네 상태 중 하나를 반드시 적고, Lean으로 검사된 항목은 해당 Lean 선언과 언어 카드 참조 절로 직접 연결한다.

| 영어 표기 | 한국어 표기 | 부여 기준 |
|---|---|---|
| `Checked in Lean` | `Lean으로 검사됨` | 이 저장소의 Lean 모듈에 `sorry`·미승인 공리 없이 본문 진술과 일치하는 증명이 빌드 통과 |
| `Selected cases checked in Lean` | `일부 경우만 Lean으로 검사됨` | 정리의 지정된 일부 경우만 Lean에 증명됨(범위를 명시) |
| `Externally checked` | `외부에서 검사됨` | 원전 저장소(리비전 고정)의 선언과 진술이 일치함이 확인됨 |
| `Paper proof only` | `종이 증명만` | 본문 종이 증명만 제공(해당 절 링크 명시) |

### 6.2 부별 Lean 검증 목표

1. **1부 (1–13장 · 의미론 핵심 100% Lean 검증)**:
   - 1부의 모든 핵심 정리와 보조정리는 `verso/PLBook/IMP/` 모듈에서 **100% `Checked in Lean`**을 유지한다.
   - 4장 한 걸음 결정성(`IMP/Paths.lean`), 6장 전 문맥 합동성(`IMP/Equivalence.lean`), 12장 `wp`·VCG(`IMP/Hoare.lean`)까지 모두 기계 검증을 포함한다.
2. **2부 (14–26장 · 공유 람다 모듈 검증 확대)**:
   - 공유 람다 모듈(`verso/PLBook/Lambda/`: `CEK.lean`, `ArithSafety.lean`, `STLC.lean` 등)에서 핵심 장의 기계 검증을 유지·확대한다.
   - 아직 Lean 모듈이 없는 장·정리는 `Paper proof only`로 투명하게 표기한다.
3. **3부 (27–33장) 및 부록 A (A.1–A.7)**:
   - **3부**: **27장(표현 독립성)**과 **28장(`IMP/Fold.lean` 초기 대수)**의 Lean 검증 자산을 무회귀 유지한다.
   - **부록 A (A.1–A.7)**: Leroy 포트 대응(`Externally checked`) 및 자체 다리 보조정리 표기를 유지하고, 심화 기계 검증은 `lean4-compiler-verification`과 연계한다.

### 6.3 수학 본문 독립 유지와 웹페이지 Lean 4 형식화 노출 원칙
비-Lean 독자를 위해 수학 본문 산문은 독립적으로 완결되게 유지하되, 이 책이 보유한 Lean 4 기계 검증 자산을 웹페이지에 전면 노출한다.

1. **수학 본문 산문의 독립성**:
   - 본문 산문과 종이 증명 자체는 Lean 문법이나 Lean 식별자 읽기를 전제하지 않고 완결되게 서술한다.
   - 본문 정리를 실제로 검증하지 않는 장식용(비검증) Lean 코드 블록은 넣지 않는다.
2. **장 상단 Lean 4 메타 줄**:
   - 각 장 첫머리의 `:::chapterGuide` 바로 아래에 장당 한 곳만 조용한 메타 줄을 둔다(예: `*Lean 4* · [Arithmetic.lean](lean/Arithmetic.html) (4개 정리)` / `*Lean 4* · [Arithmetic.lean](lean/Arithmetic.html) (4 theorems)`).
   - 형식화가 빠진 정리가 있는 장에서만 예외를 괄호 안에 짧게 밝힌다(예: `5개 선언; 정리 4.19와 4.21은 종이 증명`).
3. **정리별 접이식 `Lean 4 형식화` 카드 (`:::disclosure`)**:
   - Lean 4로 실제 검증된 핵심 정리·보조정리·따름정리·예제 바로 아래에 접이식 `:::disclosure` 카드를 배치한다(기본 접힘 상태이므로 비-Lean 독자의 읽기 흐름을 끊지 않는다).
   - 제목 규약 (반복적인 `(Checked in Lean)` / `(Lean으로 검사됨)` 문구는 붙이지 않는다):
     - 영문: `Lean 4 formalization · <선언명>`
     - 한국어: `Lean 4 형식화 · <선언명>`
   - 카드 본문 3요소:
     1) 해당 모듈(`PLBook/IMP/*.lean` 등)의 **실제 컴파일 검증되는 정리 시그니처** 코드 블록(Verso `InlineLean`의 ```` ```signature ```` 블록 사용)
     2) 증명 전략 1–2문장 요약
     3) 구문 강조된 Lean 소스 페이지의 해당 선언 앵커 링크(예: `[View full proof in Determinacy.lean](lean/Determinacy.html#deterministic)` / `[Determinacy.lean에서 전체 증명 보기](lean/Determinacy.html#deterministic)`)
   - 장 끝 `Sources and Formalization` (`출처와 형식화`)에서는 매 항목마다 `Checked in Lean` / `Lean으로 검사됨`을 반복하지 않고 간결한 매핑 표기(`Lean: [...]`)를 쓰며, 형식화가 없는 항목에만 예외 상태(`Paper proof only` / `종이 증명만` 등)를 명시한다.
   - 영문 정본과 한국어 정본은 `:::disclosure` 개수·위치·시그니처 블록·링크·문단 구조를 1:1 정확히 일치시켜 `translation.py` 및 `check_study.py`의 `passage parity` 검사를 통과해야 한다.
4. **기계 검증 무결성**:
   - Lean 검증 PR은 `sorry`·`admit`·미승인 공리가 없음을 `#print axioms`로 확인하고, 저장소 검증 명령(`scripts/verify.sh`, `verso/build_site.py`, `verso/check_study.py`, `verso/check_translation.py`, `verso/check_licenses.py`)을 모두 통과해야 한다.

---

## 부록. 장 집필·개정 PR 검토 체크리스트

장 원고를 작성·개정·번역할 때 작성자와 검토자는 아래 항목을 모두 확인한다.

- [ ] **제약 준수**: 1–2장의 기존 주제·정리·학습 순서를 보존했으며, 장 번호와 파일·태그가 현재 목차와 일치하는가?
- [ ] **3단계 지도**: 장 첫머리 세 줄 안내 카드(`:::chapterGuide`)와 Lean 4 메타 줄이 있으며 앞/뒤 장 연결이 정확한가?
- [ ] **6단 구조**: 동기 → 구체적 예시 → 정식 번호 정의 → 정리·증명 전략 개요 → 수식 기반 단계별 증명 → 범위·반례·다음 장 다리가 빠짐없이 갖춰졌는가?
- [ ] **추방 금지**: 합동성, 의미론 대비, 증명 핵심 보조정리가 `Further reading`이나 해답에만 숨겨져 있지 않은가?
- [ ] **번호·대조표**: `Definition / Example / Lemma / Theorem / Corollary` 단일 연번을 쓰고(`Proposition` 신규 미사용), 해당 장의 필수 개념 쌍 대조표가 본문에 들어 있는가?
- [ ] **한국어 정본·문체**: `verso/PLBook/Translations/ChNN.lean`에 작성되었고, 용어집(`Glossary.lean` / `term-evidence.json`) 금지 변형이 없으며, 양화사·함의 방향이 원문과 일치하는 자연스러운 한국어인가?
- [ ] **Lean 검증·웹 노출·출처**: 모든 번호 붙은 정리의 검사 상태가 `Sources and Formalization`에 적혀 있고, 1부 핵심 정리는 100% `Checked in Lean`(4장 한 걸음 결정성 포함)을 만족하며, 수학 본문은 독립 유지되면서 검증된 정리 바로 아래 접이식 `Lean 4 형식화` 카드(실제 컴파일 시그니처 + 전략 요약 + 소스 링크)와 상단 메타 줄이 영·한 1:1로 배치되었는가?
- [ ] **자동 검증**: 로컬 검증 스크립트와 GitHub CI(**Textbook verification**)가 모두 통과했는가?
