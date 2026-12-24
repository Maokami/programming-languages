# 독자 의견에서 교재 개정까지

독자 질문과 정정은 GitHub Issues에서 처리합니다. [사이트 접수](reader-intake.ko.md)를 활성화하면 **Ask a question**과 **Suggest a correction**은 모두 교재에서 작성하고 제출합니다. 교재 접수 봇 명의로 공개 `textbook feedback` Issue가 생성되며 종류, 원문 인용, 장·절 링크와 원고 리비전이 함께 전달됩니다. 접수 Worker 미설정, 부록, JavaScript 비활성 환경에서도 질문·정정은 종류별 공개 GitHub Issue 양식으로 이어집니다. 장 전체 자유 댓글은 기존 GitHub Discussion에서 이어집니다.

## 자동 검토

- **Continuous reader feedback**는 아래 사건이 생기면 검토를 시작합니다. 매일 00:26 UTC (09:26 KST) 예약도 대기열을 다시 확인합니다. 예약 실행은 지연되거나 누락될 수 있습니다. Actions의 **Run workflow**로 수동 실행할 수도 있습니다.
- 열린 `textbook feedback` Issue가 생성·재개되거나 제목·본문이 수정될 때, 해당 라벨이 붙을 때, 사람이 댓글을 작성·수정·삭제할 때 실행합니다. PR 댓글, 관련 없는 라벨, 닫힌 Issue와 봇 알림은 제외합니다.
- 승인된 사이트 접수 앱이 만들거나 해당 라벨을 붙인 열린 의견도 같은 대기열을 깨웁니다. 예약과 관리자 수동 실행에서도 대기열을 확인합니다. 독자 본문은 검토 입력입니다.
- 관련 사건은 약 60초 기다린 뒤 최신 내용으로 수집합니다. 한 실행이 끝날 때까지 다음 실행은 대기하며, 연속 사건은 가장 최근 대기 실행으로 모입니다. 진행 중인 AI 검토는 새 댓글 때문에 취소하지 않습니다. GitHub 대기열에 따라 시작은 더 늦어질 수 있습니다.
- 한 번에 한 장에서 최대 세 건을 검토합니다. 같은 문단의 질문은 PR 하나로 묶고 출처·기여자·검토 키와 JSON은 각각 남깁니다. 검토 기록이나 신뢰한 제안에 이미 포함된 입력은 다시 제안하지 않습니다. 사람의 본문이나 댓글이 달라지면 새 키로 확인합니다.
- 사람이나 봇이 같은 장의 영어 또는 한국어 원고를 수정하는 PR을 열어 두면 실행 요약에 `chapter_busy`와 해당 번호를 표시합니다. 장 표시가 없거나 제목·본문의 장 링크와 세션이 서로 다른 직접 제보는 원고 PR이 열려 있는 동안 기다렸다가 한 건씩 처리합니다. 사이트 접수 앱이 작성한 글은 마지막 세션 정보를 따릅니다. 대기 중에는 공개 메모 판정과 유료 호출을 생략하며, 다른 장은 계속 제안합니다. 사람이 연 PR을 닫은 뒤에는 다음 예약 실행이나 **Run workflow**로 다시 확인합니다. 접수 조회에 실패하면 `incomplete`를 기록합니다.
- 관리자가 AI 제안 PR을 Merge하거나 Close하면 결정 알림 작업이 끝난 뒤 대기 의견을 다시 확인합니다. 성공한 결정 작업의 저장소·원래 사건·닫힌 봇 PR을 확인하며, AI 실행 뒤의 일반 후속 검사나 게시 알림으로는 이 재검토를 시작하지 않습니다. 따라서 자동화끼리 서로를 반복 호출하지 않습니다.
- AI는 커리큘럼, 현재 장과 해설을 대조합니다. 원고를 바꾸는 제안뿐 아니라 이미 반영됨/추가 토론 필요 판단도 근거와 함께 `feedback/reviews/`에 기록합니다.
- AI의 쓰기 범위는 장 원고·용어집·언어 카드와 검토 기록입니다. 정의/증명 모듈, 워크플로, 비밀, 배포 설정은 바꿀 수 없고, 직접 merge할 권한을 주지 않습니다.
- 격리된 임시 작업 공간에서는 파일 검사·편집·로컬 Git 명령을 실행할 수 있습니다. 저장소에 쓰는 권한은 별도 `safe_outputs` 작업에만 있으며, 허용 경로·파일 수·패치 크기를 검사한 PR 생성으로 제한합니다. AI의 GitHub 조회 도구는 읽기 전용입니다.
- **Seminar reading brief**는 목요일 01:09 UTC (10:09 KST)에 승인된 최신 공개 메모를 바탕으로 발표용 초안을 만듭니다. 수동 실행은 승인된 이전 메모도 확인합니다. 이미 초안이 링크한 원 글은 건너뜁니다. **Reader correction review**는 수동 답변 초안 도구이며 교재 수정 파이프라인과 별개입니다.

**Continuous issue and PR triage**는 매일 01:40 UTC (10:40 KST), **Continuous Korean translation**은 매일 03:30 UTC (12:30 KST)에 예약돼 있습니다.

## 사람이 직접 고치는 경우

1. `python3 scripts/reader_feedback.py --queue`로 정정의 리비전 키와 원문 URL을 확인합니다. #27 사실 댓글의 미답 질문 표에서 일반 Q&A를 확인해 답글을 남기고, 원고 수정이 필요하면 원래 댓글 영구 링크를 포함한 정정 Issue를 엽니다. 1장의 관리자 승인 원고는 원래 댓글과 대조한 파일에서 직접 검토합니다.
2. 원고와 함께 `feedback/reviews/<key>.json`을 제출합니다. 기존 1장 기록을 예로 삼아 `key`, `source_url`, `contributor`, `disposition`, `reason_ko`, `sections`, `validation`, `target`을 작성합니다. `contributor`는 GitHub에 직접 올린 글이면 `@login`, 사이트 의견 창에 이름을 남긴 글이면 `Credit:`의 정제된 표시 이름, 이름이 없는 접수 봇 글이면 `null`(교재에 ‘익명 독자’ / ‘Anonymous reader’로 표시)로 기록합니다. `target`은 해당 판에 존재하는 `chapter-NN/#문단ID`입니다. 영문 문단의 ID가 바뀌면 `target`에 새 문단을 지정하고 기존 공개 ID는 한 기록의 `previous_anchors`에 한 번만 넣습니다. 절 제목은 넣지 않습니다. 같은 문단을 다시 개정할 때는 직전 문단 ID를 기록하면 기존 별칭과 기여가 최종 문단에 이어집니다. 영어 장이나 부록 원고를 수정한 모든 PR의 전체 검사에서는 검토 기록 변경 여부와 관계없이 `TRANSLATION_BASE`와 HEAD의 공통 조상 원고를 렌더링해 두 언어에서 기존 주소가 빠지거나 중복되면 실패합니다. 변경 종류는 `change`, 원고 유지 결정은 `no-change`, 추가 토론은 `needs-discussion`입니다.

## 질문자 표기와 미해결 질문 메모

- **본문 기여 표기 및 독자 기여 장:** `feedback/reviews/*.json` 중 `disposition`이 `change`인 기록은 사이트 빌드(`verso/review_index.py`)가 대상 문단(또는 절) 바로 아래에 짧은 기여 표기(질문자 + 원 글 링크)를 자동으로 붙이고, 책 끝 **독자 기여** 장(`ko/contributions/index.html`, 영문 `contributions/index.html`)에 질문자·장·절·원 글 링크 목록으로 모읍니다. `no-change`·`needs-discussion` 기록은 문단 기여 표기와 독자 기여 장에 넣지 않습니다.
- **답변을 마친 공개 Issue**는 1–37장과 부록 A.1–A.7의 양쪽 판에서 같은 `target`에 **완료됨** 카드로 표시합니다. 원고를 고친 `change`와 답변만 하는 `no-change`(입력 시 `no_change`도 허용) 모두 검토 기록 PR을 병합해야 합니다. Issue에 답글만 쓰거나 닫으면 교재로 복사되지 않습니다. `needs-discussion`에는 완료 카드를 만들지 않습니다.
  - #198 검토 기록처럼 `public_question`에 접수 당시 `note_hash`와 제목 `title`(120자), 질문 요지 `excerpt`(240자), 필요한 경우 인용 `quote`(500자)를 평문으로 씁니다. `note_hash`는 `scripts/reader_feedback.py`의 `note_content_hash(title, body)`로 계산합니다. 같은 Issue를 재검토하면 이전 기록에서 공개 질문·답변 필드를 옮겨 한 건만 남깁니다. PR 번호를 알면 `pr`에 양의 정수로 씁니다. 생략하면 동기화가 신뢰된 봇의 제안 표식에서 번호를 하나로 특정할 때만 링크합니다.
  - 검토 사유 `reason_ko`와 별도로 최상위 `answer_ko`, `answer_en`에 예시로 시작하는 짧은 능동문 2–4개를 한 줄로 씁니다. `public_question`과 양쪽 언어의 답변이 모두 필요합니다. 검증은 공개 라벨이 붙은 Issue를 해결하는 새 기록에 세 필드를 요구합니다. 원고를 고치지 않아도 질문자가 읽던 판의 문단을 지정합니다. 게시 확인 후 **Reader feedback checks and decisions**가 배포된 검토 기록을 읽고 Issue의 공개 라벨과 승인 이력, 원문 해시를 다시 확인한 뒤 기존 봇 댓글에 답변, 문단과 PR 링크를 넣습니다. `no-change`는 원래의 수동 종료 정책을 유지합니다.
  - 로컬 미리보기는 저장한 문안을 사용합니다. Pages는 공개 승인과 제목·본문 해시를 다시 대조합니다. `open-notes.json`의 `notes`에는 검토 중인 글만, `resolved`에는 승인된 검토 키와 PR 번호만 둡니다. 실제 질문·답변은 `reader-notes.json`과 HTML에 들어갑니다. 라벨 회수나 원문 수정으로 승인이 만료되면 다시 동기화합니다. API 장애로 승인을 확인할 수 없으면 해당 빌드에서 Issue 카드를 숨깁니다. 복구 후 **Sync open reader notes**를 수동 실행할 수 있습니다.
- **기존 Q&A의 공개 카드**는 관리자가 승인한 평문을 `feedback/discussion-notes.json`에 버전 관리합니다. #67·#68의 질문, 인용, 채택 답변과 원문 링크가 승인된 Issue 메모와 같은 문단 카드에 표시됩니다. 문단을 확인할 수 없는 글은 장 하단 목록에서 읽을 수 있습니다. 원 글을 숨기거나 삭제할 때 매니페스트에서 그 항목도 제거하고 교재를 다시 게시합니다. 채택 답변만 철회할 때는 해당 `verifiedAnswer`를 지웁니다.

- **미해결 질문 본문 메모:** 아직 본문이 바뀌지 않은 열린 `textbook feedback` 이슈는 **AI 검토(`Continuous reader feedback`)가 교재에 관한 정상 질문·정정으로 판정해 `reader note: public` 라벨을 붙이고, 후속 동기화 작업이 그 판정 리비전의 제목·본문 해시를 검증·서명한 뒤**에만 본문 메모로 공개합니다(관리자가 직접 `reader note: public` 라벨을 붙인 경우도 허용하며, 접수 봇 등 비신뢰 봇이 붙인 라벨이나 `UnlabeledEvent`로 제거된 뒤 비신뢰 행위자가 다시 붙인 라벨은 허용하지 않습니다).
  - **리비전·범위 고정:** `Continuous reader feedback`의 신뢰된 `pre-activation` 단계가 수집한 항목 목록과 각 이슈의 제목·본문 해시(`note_hash`)를 불변 artifact(`reader-feedback-intake`)로 남깁니다. 실행 완료 뒤 `sync-open-notes.yml`은 이 실행의 판정 대상에 포함되고, 실행 시작(`run_started_at`/수집 시각) 이후 수정이 없으며, 현재 제목·본문 해시가 수집 당시 해시와 일치하는 이슈에만 신뢰된 봇 승인 서명(`<!-- reader-note-approval: <sha256> -->`)을 남깁니다. 수집 뒤 원문이 바뀌었거나 판정 범위를 벗어난 이슈에는 서명을 남기지 않습니다. 완료 이벤트가 누락되어도 기존 동기화나 15분 주기 실행이 신뢰된 검토 실행의 artifact를 찾아 서명합니다. 최근 미서명 봇 라벨은 복구를 위해 30분 동안 유지할 수 있으며, 그동안 이슈는 공개되지 않습니다. 승인 시점 이후 수정은 유예 없이 무효화합니다. 유예가 끝난 미승인 라벨은 다음 동기화에서 회수합니다.
  - **비공개·회수 조건:** 표식이 없거나 승인 서명이 없는 AI 라벨 이슈, 스팸·무관 라벨(`invalid`, `wontfix`, `duplicate`, `spam`, `off-topic`)이나 `[Synthetic]` 제목, `reader note: public` 부여 시각 이후 제목·본문이 수정(`edited`)된 이슈는 재판정되어 새로 승인되기 전까지 공개 목록에서 제외하고 만료된 `reader note: public` 라벨을 정리합니다.
  - **렌더링·배포:** 공개 조건을 만족하고 본문에 문단 앵커 URL(`#chNN...` 또는 `#app-aK...`)이 있는 항목은 해당 문단 아래에 기본 접힘 메모("검토 중" / "Under review", 질문 요약, 질문자, 원 글 링크)로 표시합니다. 클라이언트에서 GitHub API를 직접 호출하지 않으며, 이슈 변경(수정·닫힘·재개·라벨 변경·삭제·이전) 또는 `Continuous reader feedback` 완료(`workflow_run`) 시 `.github/workflows/sync-open-notes.yml`이 `scripts/sync_open_notes.py --include-resolved --check-event --revoke-stale-labels --intake-snapshot ...`로 승인 대조·만료 라벨 정리 뒤 스냅샷이 바뀐 경우에만 `Publish textbook`(`pages.yml`, `reason=open-notes`)을 실행합니다. 봇이 요청한 재빌드도 `release.json` 확인이 성공하면 후속 워크플로가 배포 리비전의 답변 댓글을 갱신합니다. `pages.yml`은 읽기 전용으로 최신 승인 이슈를 재시도 수집해 평문 정제·HTML 이스케이프한 뒤 정적 HTML과 `open-notes.json`에 반영하며, API 일시 장애나 응답 JSON/필드 오류, 주소를 붙일 수 없는 이전 앵커가 있어도 원고 게시를 막지 않고 안전하게 폴백·건너뜁니다. 해결된 공개 질문은 검토 중 목록에서 빠지고 같은 문단에서 답변을 볼 수 있습니다.
  - **병합 전 라벨 준비 및 기존 열린 이슈 안내:** 저장소에 `reader note: public` 라벨이 아직 없다면 병합 전에 관리자가 한 번 생성해 둡니다(`gh label create "reader note: public" --description "Approved open reader feedback shown as an inline book memo" --color 0e8a16`). 이미 검토가 끝난 기존 열린 이슈(예: `#156`, `#157`)는 리비전이 바뀌지 않으면 자동 검토 대기열에 다시 올라가지 않으므로, 병합 뒤 본문 메모로 바로 표시하려면 관리자가 해당 이슈에 `reader note: public` 라벨을 직접 붙입니다.
3. PR에는 원문 링크와 실제 검사를 적고, 관리자가 `reader proposal` 라벨을 부여합니다. 같은 저장소의 권한 있는 기여자 PR은 검토 중부터 연결됩니다. 외부 fork의 검토 기록은 병합 뒤 연결됩니다. 독자는 원래 Issue 또는 Discussion에서 결정을 확인하고, 교재에서 개정된 문단을 열 수 있습니다.
4. 자동 검토가 대기 중이면 [한도와 복구 안내](review-recovery.ko.md)를 확인합니다. 병합된 기록은 다음 검토에서 같은 입력의 중복 제안을 막습니다.

## 관리자의 승인·거부

[검토 대기 목록](https://github.com/Maokami/programming-languages/pulls?q=is%3Apr+is%3Aopen+label%3A%22reader+proposal%22)을 엽니다. 각 장의 **의견과 원고 이력**에서는 해당 장의 요청과 검토 결과를 확인할 수 있습니다.

1. PR의 원래 의견 링크, 판단 근거, **Files changed**를 확인합니다.
2. **Textbook verification** 검사가 초록색인지 확인합니다. 전체 Lean/Verso 빌드와 학습 링크를 검사하며, Actions artifact `reader-preview-N`에 생성 HTML을 제공합니다. 실패하면 merge하지 말고 수정 요청을 남깁니다.
3. 사람 PR과 독자 제안 PR은 관리자가 **Merge pull request** 또는 **Squash and merge**를 선택해 병합합니다. `verso/PLBook/Translations/Ch*.lean`을 변경하는 PR에는 [CODEOWNERS](../.github/CODEOWNERS)에 지정된 `@Maokami`의 **Approve**가 필요합니다. 변경 내용을 갱신해 기존 승인이 무효화되면 다시 승인합니다. `@Maokami`가 직접 연 PR은 자신이 승인할 수 없으므로, 현재 규칙에서는 **Textbook verification** 성공을 확인한 뒤 관리자 예외(admin bypass)로 병합합니다. GitHub Pages 빌드·게시는 병합 뒤 시작됩니다. [GitHub의 필수 리뷰와 관리자 예외](https://docs.github.com/en/pull-requests/how-tos/review-pull-requests/approving-a-pull-request-with-required-reviews)
4. **거부:** PR 댓글에 이유를 쓰고 **Comment and close pull request**를 누릅니다. 사유 없이 Close만 해도 거부되지만 이유를 권장합니다. 원래 Issue/Discussion에는 결정 기록 링크가 갱신됩니다. 원래 독자의 글은 자동으로 닫거나 삭제하지 않습니다.
5. **다시 논의:** 거부한 PR을 Reopen하거나 원래 의견에 새로운 설명을 추가합니다. 새로운 사람의 댓글/본문 변경은 다음 자동 검토 대상입니다.

제안 생성, 승인, 거부, GitHub Pages 게시 완료를 구분해 원래 글의 봇 댓글 하나를 갱신합니다. 승인만으로 게시 완료라고 표시하지 않습니다. **Chapter review decisions**에는 거부/승인한 PR도 남습니다.

GitHub가 기존 Discussion 댓글의 수정을 권한 오류로 거절하면 새 상태를 원래 글의 답글로 남깁니다. 이 경우 이전 알림은 이력으로 보존하며 가장 최근 답글이 현재 상태입니다. 같은 상태는 반복 게시하지 않고, 관련 없는 재배포의 리비전 변경만으로 답글을 늘리지 않습니다. 수정·답글 작성이 모두 거절되거나 다른 API 오류가 나면 작업을 실패로 표시하고 실제 오류 메시지를 남깁니다.

신뢰된 후속 작업은 같은 저장소의 열린 자동 생성 독자 의견 PR에서 `change`로 기록된 Issue를 찾아 본문 끝의 관리 블록에 `Closes #번호`를 넣습니다. `no-change`·`needs-discussion` 기록, Discussion, 본문에 출처로만 언급된 Issue는 블록에 넣지 않습니다. 관리자가 PR을 기본 브랜치에 병합하면 GitHub가 연결된 Issue를 닫습니다. Pages 게시는 보통 몇 분 뒤 끝나며 그동안 원래 글의 댓글에는 게시 대기 상태가 표시됩니다. 게시가 실패하고 수정된 교재를 볼 수 없으면 원래 Issue에서 **Reopen issue**를 눌러 다시 열 수 있습니다.

정정 요청 일부만 해결한 경우, 병합 전에 PR 본문 편집에서 `<!-- reader-closes:start -->`부터 `<!-- reader-closes:end -->`까지의 블록 전체를 지웁니다. 바로 앞의 별도 주석 `<!-- reader-closes:managed -->`는 남겨야 후속 작업이 블록을 다시 추가하지 않습니다. 본문의 다른 위치에 해당 Issue의 closing keyword가 있으면 지우고, 출처를 남기려면 `Refs #번호`를 씁니다.

사람이 작성한 교재 PR이나 게시를 확인한 뒤 이슈를 닫고 싶은 제안은 `Refs #번호`로 출처를 남기고, 전체 요청을 해결한 경우 관리자가 열린 Issue에 `close after publication` 라벨을 붙일 수 있습니다. 승인한 PR의 커밋이 성공한 Pages 게시에 포함되고, 배포된 해당 Issue의 검토 기록이 모두 `change`이고 현재 제목·본문·사람이 쓴 댓글이 검토 당시와 일치할 때만 닫습니다. 이미 닫혔거나 병합 뒤 다시 열린 Issue는 이 경로에서 닫지 않습니다. 아직 해결되지 않은 부분을 댓글로 남겨 새 검토를 요청하세요.

AI가 PR 본문의 연결 표식을 빠뜨린 경우에도, 변경된 `feedback/reviews/<key>.json`을 데이터로 읽어 원래 의견과 연결하고 중복 검토를 막습니다. 파일명과 키가 같은지, 출처가 이 저장소의 Issue/Discussion인지 검증하며 PR 코드를 실행하지 않습니다.

전용 GitHub App이 연 PR에는 일반 `pull_request` CI가 자동으로 시작됩니다. App 설정이 빠져 기본 Actions 토큰으로 연 PR의 일반 CI는 실행 승인을 기다릴 수 있습니다. **Reader feedback checks and decisions**는 AI 실행 완료 뒤 **Textbook verification**으로 해당 PR 커밋을 검사하며, 사람의 PR 업데이트에도 다시 검사합니다. CI 실행 승인과 교재 변경의 Merge 승인은 별개의 절차입니다. 다른 검사가 승인 대기 중이면 이름과 대상을 확인하고, 동일 변경에 대한 검증 없이 생략하지 마세요. PR 코드는 읽기 전용 빌드 작업에서만 실행하고, 알림/검사 상태 쓰기는 신뢰된 기본 브랜치의 별도 작업에서 수행합니다.

동일 커밋의 빌드가 실행 중이면 중복 빌드를 만들지 않습니다. 실패한 빌드는 새 독자 댓글만으로 반복 재시도하지 않습니다. 수정 커밋을 올리거나, **Reader feedback checks and decisions → Run workflow**로 재시도할 수 있습니다.

## 운영과 확인

관리자가 승인한 1장 검토 원고는 `feedback/submissions/chapter01-review.ko.md`에 보관합니다. **Publish approved Chapter 1 feedback → Run workflow**는 이 원고만 Discussion #1에 `github-actions[bot]` 명의로 게시하며, 관리자 요청 게시물임을 표시합니다. 같은 원고가 이미 있으면 중복 댓글을 만들지 않습니다. 게시 뒤 기존 **Continuous reader feedback**를 명시적으로 요청합니다. Actions 토큰으로 작성한 댓글은 일반 이벤트를 다시 발생시키지 않기 때문입니다.

의견 수집에서는 Discussion #1의 해당 봇 댓글이 기본 브랜치의 승인 원고와 정확히 일치하는 경우만 예외적으로 읽습니다. 다른 봇 알림, 표식만 복사한 글, 다른 토론에 올린 글은 이 예외에 포함하지 않습니다. 원고의 변경도 관리자 검토를 거쳐야 하며, AI 수정 제안 워크플로에는 이 경로의 쓰기를 허용하지 않습니다. 이 게시 경로는 ChatGPT GitHub 연결의 권한을 변경하거나 개인 토큰을 저장하지 않습니다.

Issue·PR의 해결 후보, 중복, 승인 대기와 운영 장애는 별도의 [정리 현황 #27](https://github.com/Maokami/programming-languages/issues/27)에서 확인합니다. 이 자동화는 원고 수정이나 항목 종료를 수행하지 않습니다. [실행 조건과 관리자 결정 방법](maintenance-triage.ko.md)을 참고하세요.

AI 실행에는 저장소 secret `ANTHROPIC_API_KEY`가 필요합니다. PR 생성은 [전용 GitHub App 설정](#github-app-설정)의 설치 권한을 사용합니다. 기본 Actions 토큰을 사용하는 경로에는 **Actions → General → Workflow permissions → Allow GitHub Actions to create and approve pull requests** 설정이 필요합니다. 개인 토큰을 원고나 사이트에 넣지 않습니다.

AI 실행 상한은 20분, 35턴, 160 AIC, 주 세션 USD 2입니다. gh-aw의 별도 위협 검사 비용과 GitHub Actions 사용량까지 포함한 총비용 상한은 아닙니다. 선택할 수 있는 의견이 없으면 AI를 호출하지 않습니다. 워크플로 파일을 변경할 때는 `gh aw` v1.2.2로 다시 컴파일합니다.

정상 운영 확인은 **Continuous reader feedback → Run workflow → smoke_test=true**로 할 수 있습니다. 교재 대신 검사용 JSON 하나만 담은 `[Smoke test]` PR을 만듭니다. `Textbook verification` 성공을 확인하고 **merge하지 말고 Close**합니다. 이 검사는 실제 독자 글에 알림을 쓰지 않습니다.

PR 생성 권한이 없으면 gh-aw 1.2.2는 `fallback-as-issue: false`에도 대체 Issue를 만들고 실행을 초록색으로 끝낼 수 있습니다. 따라서 후속 검사는 이를 실패로 표시하고, 열린 대체 Issue가 있는 동안 일반 AI 검토를 멈춰 중복 비용과 알림을 방지합니다. 해당 토큰의 PR 생성 권한을 복구한 뒤 `smoke_test=true`로 재검증하고 기존 대체 Issue를 닫아야 일반 검토가 재개됩니다. 시험용 제안은 병합하지 않습니다.

실패한 AI 실행은 성공한 검토로 처리하지 않으므로 실패 대기 시간 뒤 재시도합니다. 빌드가 실패한 PR은 검사 로그를 보고 수정합니다. API 실패는 빈 의견 목록으로 숨기지 않고 실패로 표시합니다. 기존 원고 수정 검토의 초록색 결과만 보고 AI가 실행됐다고 판단하지 말고 `agent` 작업이 실제 실행됐는지 확인합니다.

자동 검사 통과는 수학적·교육적 타당성의 최종 승인이 아닙니다. 그 판단은 관리자가 PR에서 합니다.

## 교재 게시 위치

운영 교재는 [GitHub Pages](https://maokami.github.io/programming-languages/)입니다. 관리자가 승인한 변경의 빌드가 성공하면 자동 게시됩니다.

관리자의 요청에 따라 **승인된 PL 교재 Sites 동기화** 예약은 비활성화했습니다. 기존 ChatGPT Site와 소스는 그대로 보존하며, 이후 교재 개정은 GitHub Pages에만 게시합니다.

## PR 연결 표식

자동 검토는 다음 두 줄을 접수 항목마다 PR 본문에 넣는다. KEY는 접수한 리비전의 지문, KIND는 issue 또는 discussion, NUMBER는 원래 글 번호다. gh-aw가 워크플로 프롬프트의 HTML 주석을 제거하므로 에이전트는 이 문서의 원본에서 형식을 읽는다.

```html
<!-- reader-feedback: KEY -->
<!-- reader-source: KIND:NUMBER -->
```

## PR 보완 요청

관리자 PR 댓글의 `/revise 수정할 내용` 또는 현재 커밋에 대한 **Request changes**로 AI에게 같은 PR의 보완을 맡길 수 있습니다. 일반 PR 댓글을 독자 의견으로 수집하는 경로와 별개입니다. 지원 PR·실행 조건·실패 시 처리·승인과 게시의 구분은 [PR 보완 안내](pr-revisions.ko.md)를 따릅니다.

## GitHub App 설정

1. 관리자 계정에 전용 GitHub App을 만들고 Webhook을 끕니다. 아래 권한을 지정하고 **Only select repositories**로 이 저장소 하나에 설치합니다.
2. App 설정 URL 끝의 slug에 `[bot]`을 붙여 저장소가 신뢰하는 로그인 `maokami-pl-textbook[bot]`과 대조합니다. 다르면 실제 slug로 신뢰 목록과 병합·dispatch 검사를 고친 PR을 먼저 기본 브랜치에 병합합니다.
3. 기본 브랜치가 실제 App을 신뢰하는지 확인한 뒤 저장소 **Settings → Secrets and variables → Actions**에서 repository variable `TEXTBOOK_APP_CLIENT_ID`에 Client ID를, repository secret `TEXTBOOK_APP_PRIVATE_KEY`에 PEM 키 전체를 줄바꿈과 함께 등록합니다.

| 저장소 권한 | 수준 | 사용처 |
|---|---|---|
| Contents | 읽기·쓰기 | 번역·독자 의견 PR 생성, 번역 병합 |
| Pull requests | 읽기·쓰기 | PR 생성과 라벨 |
| Actions | 읽기·쓰기 | 사람 PR 사건의 triage 요청 |
| Metadata | 읽기(자동) | 저장소 식별 |
| Workflows 및 기타 권한 | 접근 없음 | 추가 권한 불필요 |

둘 중 하나라도 비면 발급 단계를 건너뛰고 `github-actions[bot]`이 PR을 만듭니다. 둘 다 등록했는데 발급이 실패하면 해당 job이 실패하고 PR 생성·병합·triage 요청이 중단됩니다. 발급된 App의 slug가 다르면 번역 병합과 triage 요청은 **Verify GitHub App identity**에서 중단됩니다. PR 생성 경로에는 이 검사가 없어 다른 App이 연 PR에 교재 검증이 붙지 않을 수 있습니다. 다음 독자 의견 처리 때 같은 의견으로 PR을 다시 만들 수도 있습니다.

설정 후 위 smoke 시험에서는 App 작성 PR의 `pull_request` 검사와 후속 교재 검사가 자동 시작되는지 봅니다. 키를 교체할 때는 새 키 생성 → repository secret 교체 → 다음 App 발급 성공 확인 → App 설정에서 이전 키 삭제 순으로 진행합니다.
