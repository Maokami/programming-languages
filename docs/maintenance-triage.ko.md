# Issue·PR 정리 현황

**Continuous issue and PR triage**는 [관리자용 현황 Issue #27](https://github.com/Maokami/programming-languages/issues/27) 하나를 갱신합니다.
교재 수정안을 만드는 **Continuous reader feedback**와 역할이 다릅니다.

**Refresh repository status**는 같은 Issue의 **자동 현황 · AI 없이 갱신** 댓글 하나를 유지합니다. 열린 항목, 최근 병합 PR, 열린 Issue에 연결된 병합 PR, 최신 AI 작업의 실제 실행 여부를 GitHub API로 확인합니다. AI 키나 잔액이 없어도 동작합니다. Issue·PR 변경과 검사·게시·AI 작업 완료 때 갱신하며 매시간 43분에도 재확인합니다. 내용이 같으면 댓글을 다시 쓰지 않습니다. #27 자체의 변경은 사실 댓글 쓰기를 건너뜁니다. Q&A와 댓글 사건도 사실 목록을 갱신합니다. 열린 질문 중 채택된 답과 작성자 외 사람의 답글이 모두 없는 질문을 표시합니다.

사람이 PR을 열거나 다시 열거나 닫거나 초안과 검토 가능 상태 사이에서 전환하면 [AI 정리를 요청합니다](#언제-실행하나요). 커밋 추가와 진행 중인 검사는 사실 댓글에 반영하며, 다음 AI 검토가 최신 커밋을 확인합니다.

본문 첫 줄의 한국 표준시(KST)는 AI에 전달한 목록을 확인한 시각입니다. 본문에는 결정할 항목과 다음 행동을 정리합니다. 자동 현황 댓글에는 열린 항목과 현재 커밋의 교재 검사 결과를 표시합니다. GitHub의 커밋 상태와 체크 실행을 함께 조회합니다. 현재 상태는 자동 현황 댓글의 확인 시점과 함께 읽으세요. 연결 PR의 병합은 요청 전체 해결을 보장하지 않으므로, 집계는 해결 범위·게시 여부를 확인할 후보로만 표시합니다. 일반 인프라 PR은 전체 요청을 해결했을 때 `Closes #번호`, 일부만 다뤘을 때 `Refs #번호`를 본문에 씁니다.

자동 생성 독자 의견 PR에서는 후속 작업이 `change` 검토 기록의 Issue를 `Closes #번호`로 연결합니다. 기본 브랜치에 병합하면 연결된 Issue가 닫히고 Pages 게시는 보통 몇 분 뒤에 끝납니다. 부분 해결이면 병합 전에 [관리 블록을 지우고 별도 주석을 남깁니다](feedback-maintenance.ko.md#관리자의-승인거부). 게시가 실패하면 원래 Issue의 **Reopen issue**로 다시 열 수 있습니다. 게시 성공 뒤에 닫을 열린 Issue에는 `close after publication` 라벨을 사용합니다.

## 무엇을 정리하나요?

- 열린 Issue와 PR의 목적, 진행 상태, 막힌 이유와 다음 행동을 한국어로 요약합니다.
- 해결 근거가 있는 Issue, 중복 가능성이 있는 글, 추가 설명이 필요한 요청을 구분합니다.
- PR은 현재 커밋의 검사 결과와 리뷰를 확인해 관리자의 검토 순서를 제안합니다.
- 최근 갱신된 닫힌 PR 20개를 참고하고, 필요하면 원래 의견에 연결된 과거 PR도 읽습니다. 저장소 전체 이력을 모두 검증했다고 주장하지 않습니다.
- gh-aw가 관리하는 진단 기록은 일반적인 오래된 Issue와 구분합니다. 예를 들어 #6 Detection Runs는 자동 정리 대상으로 추천하지 않습니다.

## 언제 실행하나요?

사람이 Issue를 만들거나 수정·재개·종료하거나 라벨을 변경할 때, Issue/PR 대화 댓글을 작성·수정·삭제할 때 실행합니다. 교재 게시나 독자 의견 후속 검사가 성공하면 최신 상태를 재확인합니다.

PR 상태 변경에서는 **PR activity**(`pull_request`, 권한·비밀값 없음)가 끝난 뒤 **Queue maintenance after PR changes**가 기본 브랜치 정의로 실행됩니다. `pr_event` 작업이 API로 PR을 다시 찾아, 실행 직전에 PR이 열리거나 닫히거나 다시 열리거나 초안·검토 가능 상태가 바뀌었고 실행을 일으킨 계정이 `User`일 때만 기본 브랜치의 **Continuous issue and PR triage**를 요청합니다. 같은 상태 변경은 한 PR activity 실행만 전달합니다. PR activity 후속 완료와 부적격 봇 사건은 실행별 동시성 그룹을 사용하므로 대기 중인 App 요청을 교체하지 않습니다. 봇이나 App이 일으킨 PR 사건, 처음 기여하는 포크 PR의 승인 전 사건, 병합 충돌이 있는 PR의 사건은 이 요청을 건너뛰며 매일 예약 실행이 따라잡습니다.

2026-12-03 기준 triage 요청에는 전용 GitHub App 토큰을 사용합니다. 현재 설정은 **Settings → Secrets and variables → Actions**의 Variables에서 `TEXTBOOK_APP_CLIENT_ID`, Secrets에서 `TEXTBOOK_APP_PRIVATE_KEY`가 등록됐는지 확인합니다. App 토큰이 요청한 triage가 끝나면 **Verify maintenance dashboard publication**이 이어집니다. 같은 저장소에서 성공한 triage의 AI 작업이 실제로 실행됐으면 #27에 해당 실행의 게시 기록이 있는지 확인합니다. [PR 사건](https://github.com/Maokami/programming-languages/actions/runs/47054231838) · [App의 triage 실행](https://github.com/Maokami/programming-languages/actions/runs/47054252757) · [후속 게시 확인](https://github.com/Maokami/programming-languages/actions/runs/47055030942)

App 변수나 시크릿이 빠져 있으면 기본 Actions 토큰으로 triage를 요청하며, 이 경우 triage 뒤 게시 확인은 자동으로 이어지지 않습니다.

전용 App(`maokami-pl-textbook[bot]`)이 요청한 triage도 현재 기본 브랜치 HEAD의 6시간 이내 첫 시도가 인프라 준비 단계에서 실패하면 보정기가 한 번 재시도합니다. 자동 재시도 자격이 있는 dispatch 주체는 이 App과 `github-actions[bot]`입니다. 보정 요청 상한은 각 복구 조건을 충족하는 `github-actions[bot]`의 모든 `workflow_dispatch` 실행을 셉니다. 다른 워크플로가 기본 Actions 토큰으로 보낸 요청도 포함됩니다. [자동 보정 조건](review-recovery.ko.md#자동-보정-확인)

매일 **10:17 KST (01:17 UTC)**에도 확인하며, Actions에서 수동 실행할 수 있습니다. PR의 인라인 리뷰처럼 별도로 연결하지 않은 사건은 이 재확인에서 반영됩니다. 예약 실행은 지연되거나 누락될 수 있습니다.

AI 단계에 도달한 자동 정리는 **UTC 하루 12회**까지 실행합니다. 사람의 Issue·댓글·PR 변경이나 push에서 이어진 자동 정리도 이 횟수에 포함합니다. 상한에 도달하면 그런 사건의 AI 정리도 다음 UTC 날까지 보류하지만, #27의 **자동 현황 · AI 없이 갱신** 댓글에 있는 사실 표는 계속 갱신합니다. 급하면 **Continuous issue and PR triage → Run workflow**로 직접 실행하세요. 사람의 직접 실행과 수동 재실행은 일일 횟수에서 제외합니다.

연속 사건은 모아서 처리하고, 현황을 만드는 작업은 한 번에 하나만 실행합니다. 열린 항목의 내용·댓글·리뷰·현재 커밋 검사와 최근 닫힌 PR이 그대로라면 AI를 호출하지 않습니다. 현황 Issue 자체의 변경과 봇의 댓글은 직접 재실행을 일으키지 않습니다. 성공적으로 게시된 현황의 스냅샷 표식으로 중복 검토를 방지합니다.

## 관리자는 어떻게 결정하나요?

현황의 링크로 원래 글을 열어 근거를 확인한 뒤 **Close/Reopen** 또는 **Merge**를 선택합니다. 필요한 경우 원래 글에 사유를 남깁니다. 현황의 체크 표시나 댓글만으로 작업이 실행되지는 않습니다.

AI는 원래 Issue·PR을 닫거나 병합하지 않고 라벨·담당자·원고를 변경하지 않습니다. 쓰기 권한은 지정된 현황 Issue의 본문 갱신으로 제한합니다. 원래 글과 관리자 댓글은 보존합니다. 현황 본문은 다음 실행에서 교체되므로 관리자 메모는 댓글에 남기세요.

현황 Issue를 Close하면 이후 AI 갱신을 멈춥니다. Reopen 후 **Continuous issue and PR triage → Run workflow**로 재개할 수 있습니다. 워크플로 자체를 비활성화하면 사건 확인 작업도 멈춥니다.

## 검증과 비용

AI 작업은 읽기 전용 GitHub 도구로 근거를 확인하며 PR 코드를 내려받아 실행하지 않습니다. PR 사건을 받아 재검토를 요청하는 작업에도 체크아웃·AI 비밀 키를 두지 않습니다.

한 실행의 주 AI 세션은 USD 1, 24턴, 12분으로 제한합니다. 별도 위협 검사와 Actions 사용량을 포함한 총비용 상한은 아닙니다. 현황에 실제로 확인한 근거와 확인하지 못한 부분을 적으며, 자동 검사 성공을 수학적·편집상 승인으로 해석하지 않습니다.

사람이 직접 시작하거나 예약으로 시작해 AI가 실행된 경우에는 별도의 **Verify maintenance dashboard publication** 작업이 현황 본문의 **검토 기록** 링크에 해당 실행과 스냅샷이 기록됐는지도 확인합니다. 갱신이 생략되면 원래 AI 실행이 초록색이어도 이 검사는 실패합니다. 같은 목록이라 AI를 생략한 실행에는 게시를 요구하지 않습니다.

사람의 PR 사건으로 App이 triage를 요청하면 완료 후 **Verify maintenance dashboard publication**이 게시를 확인합니다. App 설정이 빠져 기본 Actions 토큰으로 요청하면 후속 검사가 생략됩니다. 이때는 #27 본문의 검토 기록 링크에서 게시 여부를 확인하세요.
