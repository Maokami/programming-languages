# 프로그래밍 언어 이론 스터디

프로그램을 실행하기 전에, 그 프로그램에 대해 무엇을 어떤 가정 아래 믿을 수 있을까? 이 스터디는 작은 언어에 정확한 수학적 정의를 주고, 그 위에서 프로그램에 관한 주장을 증명하며 이 물음에 답한다.

영어 교재는 정규 32회와 조건부 6회로 구성한다. 1부(1–21회)는 IMP의 의미론, 컴파일러 정확성과 정적 분석을 다룬다. 2부(22–32회)는 함수와 타입, 3부(33–38회)는 논리 관계와 PCF를 다룬다. [확정 커리큘럼과 회차별 원전](docs/curriculum.ko.md)

각 장은 예제에서 시작한다. 증명을 직접 구성하는 문제와 힌트는 장 끝 연습문제에, 정리별 출처는 ‘Sources and Formalization’에 있다. 세 언어 카드에는 정의와 규칙을, 영어–한국어 용어집에는 토론에 쓸 대응어와 처음 정의한 절을 모았다. [교재 원고](verso/PLBook.lean) · [용어집](verso/PLBook/Glossary.lean)

[공개 교재](https://maokami.github.io/programming-languages/) · [스터디원 이용 안내](docs/reader-guide.ko.md) · [교재 시리즈 포털](https://maokami.github.io/)

PDF 다운로드(최신 릴리스): **한국어판** — [전체 교재](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-book-ko.pdf) · [1부](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part1-ko.pdf) · [2부](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part2-ko.pdf) · [3부](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part3-ko.pdf) · [부록 A](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-appendix-a-ko.pdf) / **English** — [Full book](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-book-en.pdf) · [Part 1](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part1-en.pdf) · [Part 2](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part2-en.pdf) · [Part 3](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part3-en.pdf) · [Appendix A](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-appendix-a-en.pdf)

영어 38장을 기준으로 한국어 번역을 한 장씩 검토해 공개합니다. [한국어판 읽기와 번역 절차](docs/korean-translation.ko.md) [질문하기](https://github.com/Maokami/programming-languages/issues/new?template=question.md) · [정정 제안](https://github.com/Maokami/programming-languages/issues/new?template=correction.md) · [직접 PR로 고치기](docs/feedback-maintenance.ko.md#사람이-직접-고치는-경우)

Actions나 Claude 사용량에 도달하면 [수동 검토·결제·재개 안내](docs/review-recovery.ko.md)를 이용하세요.

## 빌드

```sh
cd verso
python3 build_site.py
python3 -m http.server 8042 --bind 127.0.0.1 --directory site/html-multi
```

로컬 브라우저에서 [교재 첫 화면](http://127.0.0.1:8042/)을 연다. 버전과 개별 장 검사 방법은 [Verso 빌드 안내](verso/README.md)에 있다.

## Reading with the seminar

Open **Exercises** to try the chapter’s proof or calculation. Expand a hint when you need it.
Chapters 1–12, 16–20, 22, 24, and 29 also include a **Lean workbook**. Chapters 1–6 use learner sheets
assembled from a pinned IMP lab revision. Chapters 7–12, 16–20, 22, 24, and 29
import the textbook's `PLBook` modules in the book's Lean Playground. Use the editor's download option
to keep a copy of your proof.

Open **Reading for the Seminar** for the session agenda, outstanding questions
and meeting briefs. Solutions and source notes have separate disclosures. Direct
section links open the referenced material, and printing includes the chapter text.

Use **Ask a question** or **Suggest a correction** to submit feedback through GitHub Issues.
Read approved notes under **Public questions in this chapter** at the end of the chapter.
Selecting a passage attaches the quote and section to a question or correction;
the correction also records the manuscript revision. Comments may be in Korean
or English. Saved passages are private to the current browser on each host.

[Textbook on GitHub Pages](https://maokami.github.io/programming-languages/) ·
[Textbook Series Portal](https://maokami.github.io/) ·
[PDF downloads (Full book)](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-book-en.pdf) ([Part 1](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part1-en.pdf) · [Part 2](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part2-en.pdf) · [Part 3](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-part3-en.pdf) · [Appendix A](https://github.com/Maokami/programming-languages/releases/download/pdf-latest/pl-appendix-a-en.pdf)) ·
[Reader discussions](https://github.com/Maokami/programming-languages/discussions)

The Pages workflow rebuilds the English edition when book sources change on
`main`. GitHub Pages is the maintained textbook site; the existing
Sites copy is left unchanged and its automatic synchronization is disabled.
To resolve a correction, review the proposed manuscript PR and merge it after
checks pass, or comment with the reason and close the PR. Automation links the
decision and publication status back to the original reader discussion or issue.

### Presenter briefs and editing

**Seminar reading brief** checks for new feedback on Thursday at 09:13 KST.
Maintainers can also run it for a chosen session before a meeting. It reads the
chapter source, groups open questions and suggests up to three topics in Korean.
Actionable results become issues labeled `seminar agenda`. Configure the Actions
secret `ANTHROPIC_API_KEY` for this repository. The primary Claude session has
a ten-minute workflow timeout, a ten-turn limit and a USD 0.50 CLI budget.

**Reader correction review** is a manual, read-only Claude Haiku workflow for an
open issue labeled `textbook feedback`. It stages one suggested response for a
maintainer and skips unrelated issues before model inference. It uses the same
repository secret and USD 0.50 CLI budget as the reading brief. The companion
workbook audits changed labs on the first and sixteenth of each month.

For an optional Copilot second opinion, use the official Copilot CLI locally
with `--model auto`. Its availability is independent of the scheduled workflows.

### Continuous reader feedback

Repository housekeeping is summarized in the [Issue/PR maintenance dashboard](https://github.com/Maokami/programming-languages/issues/27).
The separate continuous triage workflow recommends next actions and closure/duplicate candidates;
it does not close issues or merge PRs. See the [maintenance guide](docs/maintenance-triage.ko.md).

Labeled corrections trigger manuscript review after a short batching
delay. Closing or merging a proposal checks the waiting queue. Daily review at
09:37 KST remains as a fallback. Bot notifications do not trigger review. The AI
prepares a bounded manuscript PR for the maintainer; it never merges its own work.
Check that **Textbook verification** passed on the current commit. If the proposal
changes `verso/PLBook/Translations/Ch*.lean`, get an **Approve** review from code
owner `@Maokami` before merging. Use **Merge** to accept the proposal, or leave a
reason and use **Comment and close pull request**. Source threads link to the
decision, and publication is reported only after a successful GitHub Pages deployment.
[Review queue](https://github.com/Maokami/programming-languages/pulls?q=is%3Apr+is%3Aopen+label%3A%22reader+proposal%22)
· [관리자 운영 안내](docs/feedback-maintenance.ko.md)

## 라이선스

- **글** (영어 원고와 한국어판의 산문·수식·연습문제·그림, 용어집, 언어 카드, 특강 슬라이드의 내용, `docs/`·`feedback/`·`curriculum.typ`·`README.md`·`AGENTS.md`·`verso/*.md` 같은 문서, `verso/term-evidence.json`·`verso/static/study-threads.json` 같은 원고 데이터): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). 전문은 [`LICENSE-CONTENT`](LICENSE-CONTENT)에 있다.
- **코드** (원고의 모든 Lean 코드 블록, `verso/PLBook/IMP/`의 Lean 모듈, `verso/`의 Python·Lean 실행 파일과 Verso 확장(`PLBook/Disclosure.lean` 등), 직접 작성한 `ts/`의 TypeScript 원본과 `verso/static/`의 JS·CSS, `scripts/`, `tests/`, `reader-intake/` Worker, `.github/`의 workflow와 gh-aw 원본, `style.typ`): [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0). 전문은 [`LICENSE`](LICENSE)에 있다.
- **경계는 경로보다 구성 요소가 정한다.** `.lean` 원고 파일에는 글과 코드가 함께 있다. ```` ```lean ```` 블록은 연습문제 안에 있어도 Apache-2.0이고, 그 밖의 산문·수식은 CC BY 4.0이다. 원고 파일을 통째로 복제하거나 배포할 때는 두 고지를 함께 유지한다.
- **제3자 자료**는 원래 라이선스를 유지하며, 위 두 라이선스가 적용되지 않는다.
  - `verso/PLBook/IMP/Language.lean`과 사이트의 `lean/Language.html`: [Leroy 컴파일러 검증 강좌의 Lean 포트](https://github.com/leanprover/LeroyCompilerVerificationCourse/tree/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01)에서 옮긴 정의. LGPL-2.1이며 전문은 [`verso/PLBook/IMP/LICENSE.md`](verso/PLBook/IMP/LICENSE.md)에 있다.
  - 사이트와 특강 슬라이드가 함께 배포하는 라이브러리와 글꼴: KaTeX(코드 MIT, 글꼴 SIL OFL 1.1), reveal.js(MIT), highlight.js(BSD-3-Clause), Marked(MIT), Popper·Tippy.js(MIT), elasticlunr·fuzzysort(MIT), W3C combobox 예제(W3C 라이선스), Verso·VersoSlides·illuminate·Lean 4 `Std.Format` 이식(Apache-2.0), reset.css(퍼블릭 도메인), Source Sans Pro·JuliaMono·Pretendard(SIL OFL 1.1). 파일별 저작권 고지와 라이선스 전문은 [`verso/static/THIRD-PARTY-NOTICES.txt`](verso/static/THIRD-PARTY-NOTICES.txt)에 있고, 사이트의 `static/THIRD-PARTY-NOTICES.txt`로 함께 배포된다. `python3 verso/check_licenses.py`가 빌드된 사이트의 모든 파일이 고지에 대응하는지 검사한다.
  - 본문이 인용하는 교재와 강의 노트(Pierce _TAPL_, Nipkow·Klein _Concrete Semantics_, Reynolds, Winskel, Cambridge _Denotational Semantics_ 노트, Pfenning 강의 노트, _The Hitchhiker’s Guide to Logical Verification_ 등)는 서지 인용과 링크로만 참조하며 이 저장소에 포함하지 않는다.
- **기여**: 기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다. 인용한 제3자 자료는 출처와 원래 라이선스를 밝히며, 그 자료는 반영되어도 원래 라이선스를 유지한다.
- 재사용할 때의 표기 예: “Programming Languages”, HyperAccel PL Study Group, https://maokami.github.io/programming-languages/, CC BY 4.0. 바꾼 내용이 있으면 함께 밝힌다.

Text is licensed under CC BY 4.0 and code under Apache-2.0; third-party material keeps its own license (see `verso/static/THIRD-PARTY-NOTICES.txt`). By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.
