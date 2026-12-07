# 프로그래밍 언어 이론 스터디

프로그램을 실행하기 전에, 그 프로그램에 대해 무엇을 어떤 가정 아래 믿을 수 있을까? 이 스터디는 작은 언어에 정확한 수학적 정의를 주고, 그 위에서 프로그램에 관한 주장을 증명하며 이 물음에 답한다.

영어 교재는 정규 32회와 조건부 6회로 구성한다. 1부(1–21회)는 IMP의 의미론, 컴파일러 정확성과 정적 분석을 다룬다. 2부(22–32회)는 함수와 타입, 3부(33–38회)는 논리 관계와 PCF를 다룬다. [확정 커리큘럼과 회차별 원전](docs/curriculum.ko.md)

각 장은 예제에서 시작한다. 증명을 직접 구성하는 문제와 힌트는 장 끝 연습문제에, 정리별 출처는 ‘Sources and Formalization’에 있다. 세 언어 카드에는 정의와 규칙을, 영어–한국어 용어집에는 토론에 쓸 대응어와 처음 정의한 절을 모았다. [교재 원고](verso/PLBook.lean) · [용어집](verso/PLBook/Glossary.lean)

[공개 교재](https://maokami.github.io/programming-languages/) · [스터디원 이용 안내](docs/reader-guide.ko.md)

영어 38장을 기준으로 한국어 번역을 한 장씩 검토해 공개합니다. [한국어판 읽기와 번역 절차](docs/korean-translation.ko.md) [질문하기](https://github.com/Maokami/programming-languages/discussions/categories/q-a) · [정정 제안](https://github.com/Maokami/programming-languages/issues/new?template=correction.md) · [직접 PR로 고치기](docs/feedback-maintenance.ko.md#사람이-직접-고치는-경우)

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
Sessions 1–3 also include a **Lean workbook**. The editor loads the matching learner sheet and
its IMP definitions from one pinned workbook revision into Lean 4.35.0. Use
the editor's download option to keep a proof. Choose **Open project workspace** for
multi-file development, repository tests and later labs with additional dependencies.
Only self-contained exercises with a tested playground project get an inline editor.

Open **Reading for the Seminar** for the session agenda, outstanding questions
and meeting briefs. Solutions and source notes have separate disclosures. Direct
section links open the referenced material, and printing includes the chapter text.

Use **Ask a question** to start a Q&A, or expand **Reader questions and discussion** to read and reply.
Selecting a passage attaches the quote and section to a question or correction;
the correction also records the manuscript revision. Comments may be in Korean
or English. Saved passages are private to the current browser on each host.

[Textbook on GitHub Pages](https://maokami.github.io/programming-languages/) ·
[Reader discussions](https://github.com/Maokami/programming-languages/discussions)

The Pages workflow rebuilds the English edition when book sources change on
`curriculum-v1.2`. GitHub Pages is the maintained textbook site; the existing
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

본문은 [CC BY 4.0](LICENSE-CONTENT), 코드는 [Apache-2.0](LICENSE)이다. 파일이나 절에 따로 적은 경우와 아래 제3자 자료는 예외다.

| 라이선스 | 경로 |
|---|---|
| CC BY 4.0 (본문) | `verso/PLBook/` 원고의 산문·수식·연습문제·그림(영어 정본, `Translations/`와 `Ko/`의 한국어 번역, 용어집, 언어 카드), `verso/static/slides/s*/index.html`의 특강 슬라이드 내용, `docs/`, `feedback/`, `curriculum.typ`, `README.md`, `AGENTS.md`, `verso/*.md` 같은 문서, 원고와 함께 쓰는 데이터(`verso/term-evidence.json`, `verso/static/study-threads.json`) |
| Apache-2.0 (코드) | 원고 안 Lean 코드 블록, `verso/PLBook/IMP/`의 Lean 모듈(아래 예외 제외), `verso/*.py`·`verso/*.lean`·Verso 확장, 직접 작성한 `verso/static/`의 JS·CSS, `scripts/`, `tests/`, `reader-intake/` Worker, `.github/`의 workflow·스크립트·템플릿, `style.typ` |

제3자 자료는 원래 라이선스를 유지한다.

| 경로 | 출처 | 라이선스 |
|---|---|---|
| `verso/PLBook/IMP/Language.lean` | [Leroy 컴파일러 검증 강좌의 Lean 포트](https://github.com/leanprover/LeroyCompilerVerificationCourse/tree/a2730e7f9228b9d7ecf4510f1f8652f2cae7ba01) `Imp.lean`·`Sequences.lean`의 정의 | LGPL-2.1, [`verso/PLBook/IMP/LICENSE.md`](verso/PLBook/IMP/LICENSE.md) |
| `verso/static/marked.min.js`, `verso/static/slides/lib/marked.min.js` | [marked](https://github.com/markedjs/marked) 11.1.1 | MIT, [`verso/static/marked-LICENSE.md`](verso/static/marked-LICENSE.md) |
| `verso/static/slides/lib/reveal.js/`(`plugin/highlight/`, `dist/theme/fonts/` 제외), `verso/static/slides/s*/talk-kit/theme.css` | [reveal.js](https://github.com/hakimel/reveal.js) 5.2.0 | MIT, `verso/static/slides/s*/talk-kit/licenses/revealjs-LICENSE.txt` |
| `verso/static/slides/lib/reveal.js/plugin/highlight/`, `verso/static/slides/lib/github.css`, `monokai.css` | [highlight.js](https://github.com/highlightjs/highlight.js)와 그 테마 | BSD-3-Clause |
| `verso/static/slides/lib/katex/` (글꼴 포함) | [KaTeX](https://github.com/KaTeX/KaTeX) | MIT |
| `verso/static/slides/lib/tippy.js`, `tippy-border.css`, `popper.js` | [Tippy.js](https://github.com/atomiks/tippyjs), [Popper](https://github.com/floating-ui/floating-ui) 2.11.8 | MIT |
| `verso/static/slides/lib/`의 나머지 JS·CSS | [Verso](https://github.com/leanprover/verso), [VersoSlides](https://github.com/leanprover/verso-slides), [illuminate](https://github.com/leanprover/illuminate)의 웹 자산 | Apache-2.0 |
| `verso/static/slides/lib/reveal.js/dist/reset.css` | [Eric Meyer reset](http://meyerweb.com/eric/tools/css/reset/) | 퍼블릭 도메인 |
| `verso/static/slides/lib/reveal.js/dist/theme/fonts/source-sans-pro/` | [Source Sans Pro](https://github.com/adobe-fonts/source-sans) | SIL OFL 1.1, 같은 폴더의 `LICENSE` |
| `verso/static/slides/s*/talk-kit/fonts/` | [JuliaMono](https://github.com/cormullion/juliamono), [Pretendard](https://github.com/orioncactus/pretendard) | SIL OFL 1.1, `talk-kit/licenses/` |

본문이 인용하는 교재와 강의 노트(Pierce _TAPL_, Nipkow·Klein _Concrete Semantics_, Reynolds, Winskel, Cambridge _Denotational Semantics_ 노트, Pfenning 강의 노트, _The Hitchhiker’s Guide to Logical Verification_ 등)는 서지 인용과 링크로만 참조하며 이 저장소에 포함하지 않는다. 각 저작권은 원저자에게 있다.

**기여도 같은 조건으로 받는다(inbound = outbound).** 정정 이슈·PR, Discussions 댓글, 사이트의 독자 제출(reader intake), AI가 만든 PR을 포함해 이 저장소에 반영되는 기여는 본문이면 CC BY 4.0, 코드면 Apache-2.0으로 제공하는 것으로 본다.

재사용할 때의 표기 예: “Programming Languages”, HyperAccel PL Study Group, https://maokami.github.io/programming-languages/, CC BY 4.0. 바꾼 내용이 있으면 함께 밝힌다.

Text is licensed under CC BY 4.0 and code under Apache-2.0; third-party material keeps its own license. Contributions are accepted under the same terms.
