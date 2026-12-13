# 자동 검토가 멈췄을 때

정정 Issue, 원래 토론 댓글, 제안 PR은 GitHub에 남습니다. 관리자는 모델과 Actions를 모두 사용할 수 없는 동안에도 아래 명령으로 같은 대기열을 읽을 수 있습니다. 저장소 루트에서 GitHub CLI에 로그인한 상태로 실행합니다.

```sh
python3 scripts/reader_feedback.py --queue
```

각 항목의 `url`을 열어 원문을 읽습니다. `approved_file`이 있으면 대기열에서 원본 댓글과 대조한 저장소 원고입니다. 해당 리비전에서 파일의 SHA-256이 `file_sha256`과 같은지 확인합니다. 이미 사람이 작업 중인 변경안은 [열린 검토 PR](https://github.com/Maokami/programming-languages/pulls?q=is%3Apr+is%3Aopen+label%3A%22reader+proposal%22)에서 확인합니다. 원고 수정과 검토 기록은 [공통 PR 절차](feedback-maintenance.ko.md#사람이-직접-고치는-경우)를 따릅니다. 로컬의 `bash scripts/verify.sh`는 결제나 Actions dispatch 없이 같은 검사를 실행합니다. 생성된 교재의 브라우저 검사도 실행하려면 Linux에서 Chrome으로 `python3 scripts/check_reader_browser.py`를 실행합니다. Mac에서는 `python3 scripts/check_reader_browser.py --serve`가 출력한 주소를 cmux 브라우저에서 열어 `document.body.dataset.readerTest`가 `passed`인지 확인합니다. 필요한 도구는 저장소에 고정한 Lean/Lake, Python 3과 PyYAML, Node.js, GitHub CLI와 gh-aw v1.2.2입니다.

## 어디에서 멈췄는지 확인하기

| 관찰 | 관리자가 선택할 수 있는 경로 |
|---|---|
| GitHub 작업이 대기 중이거나 job을 하나도 시작하지 못함 | 실행의 annotation, [GitHub Status](https://www.githubstatus.com/), 동시 실행 중인 작업을 확인합니다. 이 공개 저장소의 표준 호스팅 러너 시간은 무료입니다. 계정의 결제 보류, 유료 러너, artifact/cache 저장 공간, 예산 중단은 [Billing & licensing](https://github.com/settings/billing)에서 구분합니다. 실제로 유료 사용이 차단됐다면 결제 수단과 해당 제품의 예산을 조정할 수 있습니다. 동시성·플랫폼 제한에는 대기 또는 지원 요청이 맞습니다. [공식 과금 기준](https://docs.github.com/en/billing/concepts/product-billing/github-actions) · [Actions 제한](https://docs.github.com/en/actions/reference/limits) |
| Claude API에서 429 또는 일시적 529 발생 | 429에서는 응답의 `retry-after`를 따르고 요청 빈도와 동시성을 낮춥니다. 529는 서비스 과부하이므로 복구 뒤 다시 시도합니다. API 크레딧 구매만으로 두 제한이 즉시 풀리지는 않습니다. [API 제한](https://platform.claude.com/docs/en/api/rate-limits) · [오류 코드](https://platform.claude.com/docs/en/api/errors) |
| Claude API의 잔액 또는 지출 한도 부족 | [Claude Console Billing](https://platform.claude.com/settings/billing)에서 해당 조직의 잔액을 확인하고 관리자가 크레딧을 구매할 수 있습니다. 조직·워크스페이스 spend limit에 걸렸다면 Console의 Limits도 확인합니다. 자동 충전은 별도 선택입니다. 키 오류나 권한 오류는 자격 증명과 조직을 먼저 확인합니다. [API 결제 안내](https://support.claude.com/en/articles/8977456-how-do-i-pay-for-my-claude-api-usage) |
| 로컬 Claude Code에서 구독 한도 도달 | [Claude Usage](https://claude.ai/settings/usage)에서 재설정 시각을 확인합니다. 기다리거나 사람이 직접 검토할 수 있습니다. 즉시 Claude를 계속 써야 한다면 지원되는 플랜에서 usage credits를 켜고 월 지출 한도를 정하거나, Claude Code에서 명시적으로 Console API 결제를 선택합니다. gh-aw는 저장소의 API 키로 실행됩니다. 구독의 추가 사용량 결제는 그 API 키의 잔액을 충전하지 않습니다. [구독 추가 사용량](https://support.claude.com/en/articles/12429409-manage-usage-credits-for-paid-claude-plans) · [Claude Code 결제 선택](https://support.claude.com/en/articles/11145838-use-claude-code-with-your-pro-max-or-ultra-plan) |
| 모델은 실행됐으나 글을 읽지 못했거나 PR이 생성되지 않음 | gh-aw 실행의 `agent`, `safe_outputs`, `conclusion`을 확인합니다. `DIFC-FILTERED`, `report_incomplete`, `missing_terminal_safe_output`은 그 자체로 사용량 소진을 뜻하지 않습니다. 원문 권한·승인 원고·출력 경로를 확인하거나 수동 대기열에서 처리합니다. |

## 비용을 들이지 않고 대기하거나 다시 시작하기

여섯 AI 워크플로(`korean-translation`, `maintenance-triage`, `pr-revision`, `reader-correction`, `reader-feedback`, `seminar-brief`)가 `scripts/review_capacity.py`를 실행합니다. API 키가 없거나 저장소 Actions 변수 `TEXTBOOK_AI_MODE`가 `manual`이면 모델 호출을 건너뛰고 작업 요약에 수동 경로를 남깁니다. 독자 검토에서는 보류된 글의 링크와 리비전 키를 모델 없이 표시합니다. GitHub API 조회가 실패하면 원래 Issue 목록으로 연결합니다. 기본값은 `auto`입니다. **Refresh repository status**의 보정기도 `TEXTBOOK_AI_MODE`와 API 키 설정 여부(`HAS_KEY`)를 전달받습니다.

실행 이력을 50건씩 읽어 같은 워크플로·커밋에서 최근 24시간 이내에 시작한 실패를 확인하면 자동 사건은 대기합니다. agent의 러너 준비 또는 컨테이너 다운로드 단계만 실패한 경우는 보류에서 제외합니다. 관리자의 명시적인 재시도와 PR 수정 요청은 기존 절차로 처리합니다. 이것은 저장소의 재시도 간격입니다. 실제 서비스의 한도 재설정 시각은 각 대시보드에 표시됩니다. GitHub 자체가 작업을 시작할 수 없으면 이 요약도 생성될 수 없으므로 위 CLI나 원래 GitHub 글을 사용합니다.

자동 실행 상한은 매일 00:00 UTC에 갱신됩니다. 상한에 도달하거나 이력을 확인할 수 없으면 작업 요약의 수동 경로를 사용합니다. 아래 **Run workflow**는 관리자가 직접 시작하는 실행이며 하루 상한에 포함되지 않습니다.

- 한국어 번역은 하루 6회입니다. **Continuous Korean translation → Run workflow**를 선택하거나 [번역 대기열과 로컬 절차](korean-translation.ko.md)를 따릅니다.
- 독자 의견은 하루 6회입니다. **Continuous reader feedback → Run workflow**를 선택하거나 위 CLI로 읽은 대기열을 직접 검토합니다.
- 현황 정리(triage)는 하루 12회입니다. **Continuous issue and PR triage → Run workflow**를 선택하거나 작업 요약에서 관리 대시보드와 열린 제안 PR을 확인합니다.

복구 후 관리자는 `TEXTBOOK_AI_MODE`를 `auto`로 되돌리고 필요한 워크플로 하나를 **Run workflow**로 실행할 수 있습니다. 사람이 요청한 실행은 실패 대기 시간을 건너뜁니다. 상태가 자동으로 유료 자격 증명으로 전환되지는 않습니다. 원래 피드백에 대한 검토·PR, 정확한 PR head의 검사, 병합 후 배포와 문단 링크를 순서대로 확인합니다. 로컬 빌드는 미리보기를 제공하며 GitHub의 필수 검사나 Pages 게시 완료를 대신 기록하지 않습니다.

## 미리보기 artifact 다운로드가 403일 때

먼저 artifact가 만료됐는지와 실패한 연결 단계를 구분합니다. PR #36 검토 환경에서는 GitHub API가 유효한 다운로드 주소를 `302`로 반환했고 artifact도 만료되지 않았습니다. 하지만 `productionresultssa19.blob.core.windows.net:443`으로 연결하는 프록시의 CONNECT 응답이 `403`이었으며, 본문은 `Cloudflare egress requires HTTP inspection`이었습니다. Azure 저장소의 HTTP 응답을 받기 전의 차단이므로 GitHub 저장소 권한이나 API 토큰을 바꾸어 해결할 문제가 아닙니다.

이 오류는 환경의 네트워크 검사 경로를 관리하는 플랫폼 운영자에게 문의합니다. 발생 시각, 대상 호스트와 포트, 위 오류 문구, 환경 식별자를 전달하되 토큰과 서명된 다운로드 URL은 공유하지 않습니다. 환경이 ‘제한 없음’으로 표시돼도 플랫폼의 HTTP 검사 요구가 없어지는 것은 아닙니다. 프록시나 TLS 검증을 끄지 않습니다.

artifact를 받지 못해도 검토할 소스에서 동일한 빌드 명령으로 미리보기를 만들 수 있습니다. [elan](https://github.com/leanprover/elan#installation)으로 Lean/Lake를 설치하면 `verso/lean-toolchain`에 고정된 버전을 사용합니다. Python 3과 PyYAML, Node.js 및 브라우저 검사에 필요한 Chrome/Chromium도 준비합니다. 원래 작업 디렉터리를 보존하려면 별도 worktree를 사용합니다. 아래의 `36`은 검토할 PR 번호로 바꿉니다.

```sh
git fetch origin pull/36/head
git worktree add --detach ../textbook-preview FETCH_HEAD
cd ../textbook-preview
git rev-parse HEAD
python3 verso/build_site.py
python3 verso/check_study.py
python3 scripts/check_reader_browser.py
python3 -m http.server 3000 --bind 127.0.0.1 --directory verso/site/html-multi
```

출력된 커밋이 검토할 PR의 head와 같은지 확인한 뒤 `http://127.0.0.1:3000/chapter-01/`을 엽니다. 원격 환경에서 사용자에게 공유할 때는 그 환경의 인증된 HTTP 미리보기 기능을 사용합니다. 이 방법은 다운로드 차단의 해제나 GitHub CI 성공을 대신하지 않으며, GitHub Pages에 미승인 원고를 게시하지도 않습니다.

## 필수 검사 적용

`main`에는 Settings → Branches의 classic branch protection이 적용됩니다. 필수 검사 **Textbook verification**은 non-strict로 설정되어 있어 병합 전에 PR 브랜치를 기본 브랜치의 최신 상태로 갱신할 의무는 없습니다. CODEOWNERS가 지정된 파일을 수정하면 코드 소유자의 승인이 필요하고, 승인 뒤 변경 내용을 갱신하면 오래된 승인은 무효화됩니다. 관리자에게는 보호 규칙을 강제하지 않습니다(`enforce_admins=false`). 현재 head의 검사 결과를 확인한 뒤 PR 유형에 맞는 승인 절차를 따릅니다. [사람 PR과 독자 제안](feedback-maintenance.ko.md#관리자의-승인거부) · [자동 번역 PR](korean-translation.ko.md) · [GitHub 보호 브랜치](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches)

2026-12-03 기준 저장소의 브랜치 Rulesets 목록은 비어 있습니다. 현재 목록은 **Settings → Rules → Rulesets**에서 확인합니다. 워크플로는 `pull_request_target`을 쓰지 않으며, 템플릿 drift 검사(`check_template_drift.py --strict`)가 이 트리거를 거부합니다. PR 사건은 권한·비밀값이 없는 **PR activity**가 기록하고, 권한이 필요한 후속(**Queue maintenance after PR changes**, **Refresh repository status**, **Reader feedback checks and decisions**, **Merge reviewed Korean translation**)은 그 완료를 `workflow_run`으로 받아 기본 브랜치 정의로 실행합니다. 각 후속의 `pr_event` 작업은 PR activity가 만든 데이터를 읽지 않고, API로 실행과 PR을 다시 읽어 출처가 맞는 PR 하나만 넘깁니다. `PR activity`는 필수 검사로 지정하지 않습니다.

## 자동 보정 확인

**Refresh repository status**는 Issue·PR·Discussion 사건, 지정 워크플로의 완료, 시간별 예약에서 기본 브랜치 상태를 확인합니다. 최근 성공 Pages 배포 뒤 게시 대상이 바뀌었고 HEAD가 10분 이상 지났으면 게시를 요청합니다. 대기 장이 있고 열린 번역 PR이 모두 intake의 자동 교체 조건(낡은 단일 장 봇 초안, 사람 활동 없음, 최근 24시간 상한 이내)을 만족하거나 열린 번역 PR이 없을 때, 영어 장·한국어 원고·용어 파일의 지문이 마지막 번역 실행과 다르거나 그 뒤 번역 PR 또는 봇의 차단 Issue가 닫히면 번역을 요청합니다. 낡은 초안의 교체 상한이 풀리거나 조회·닫기 실패가 해소되어 선택할 장이 생기면, 같은 기준 커밋에서도 보정기가 번역을 다시 요청합니다. 번역 실행이 진행 중이면 기다리고, 현재 후보 중 가장 최근 PR이 열린 뒤 같은 기준 커밋에 접수된 봇 번역 요청이 3건이면 보류합니다. 신뢰하는 봇 PR의 교재 검사 상태가 10분 이상 빠져 있으면 후속 검사를 요청합니다. 실패 상태가 기록된 PR은 자동으로 다시 빌드하지 않습니다. 중단된 pending의 실행이 삭제돼 404가 되면 다시 검증할 수 있습니다. API 오류는 해당 대상의 요약에 남기며, 다른 대상의 복구는 계속합니다.

번역 실행 이력이 없거나 마지막 번역 실행 이후 입력 지문이 바뀌면, push로 시작한 실행이 목록에 나타날 시간을 주기 위해 기본 브랜치 HEAD의 커밋 시각부터 10분을 기다립니다. 입력 지문이 같고 마지막 실행 이후 번역 차단 Issue나 번역 PR이 닫혔으면 유예 중에도 즉시 번역을 요청할 수 있습니다. 보류가 해소된 기존 초안의 대체 요청 시점은 기존 요청 상한과 용량 조건으로 판단합니다.

기준 브랜치로 향하던 독자 제안 PR(같은 저장소의 봇·협업자 제안, 병합된 포크 제안 등 신뢰 제안)이 닫힌 지 10분이 지나고 7일이 넘지 않았으면, 닫힌 뒤 성공한 **Recover PR #번호 follow-up** 실행이 없을 때 **Reader feedback checks and decisions**를 그 PR 번호로 한 번 요청합니다. PR activity 신호가 빠졌을 때(포크 실행 승인 대기, 병합 충돌, 신호 실패) 알림과 독자 의견 대기열 재개를 맞추기 위한 것입니다. 알림은 같은 댓글을 갱신합니다. 대기열은 같은 저장소의 신뢰 제안이 닫힌 뒤에만 재개할 수 있습니다. 병합된 포크 제안은 알림을 갱신하는 대상입니다. 같은 PR의 복구가 세 번 실패하면 멈춥니다. 복구 요청은 `pr_head`(head 저장소:브랜치)를 함께 보내 같은 PR의 PR activity 후속과 같은 동시성 그룹에서 차례로 실행됩니다. 뒤에 도는 실행은 앞 실행이 남긴 알림 표지와 대기열 실행을 보고 다시 하지 않습니다. PR 번호별로 직렬화한 재개 작업은 기본 브랜치의 독자 의견 예약·수동 실행과 해당 닫기 시각의 커밋 상태(`Reader feedback queue`)를 다시 확인합니다. 요청 직전에 `pending`, 수락 뒤에 `success`를 기록합니다. 명확한 HTTP 4xx 거절이면 재시도하고, 응답이 유실되면 중복 요청을 막기 위해 `pending`을 유지합니다. 같은 그룹에서 대기 중인 실행은 새 실행이 오면 취소되며, 취소된 복구는 실패 기록으로 세어 다음 보정에서 다시 시도합니다. 이 복구 실행은 번역 병합을 깨우지 않습니다.

**Refresh repository status**는 Issue 댓글, Discussion, 포크의 PR activity처럼 누구나 만들 수 있는 사건으로도 깨어납니다. 같은 저장소의 워크플로 완료도 공개 사건에서 시작했을 수 있습니다(공개 댓글이나 포크 PR 상태 변경이 깨운 triage, Issue가 깨운 **Continuous reader feedback**과 그 후속). 실행의 저장소만으로는 연쇄의 출발점을 알 수 없으므로, 보정기는 매시 예약 실행과 수동 실행에서만 번역 병합과 열린 봇 PR 검증 복구(검증 성공을 기록하면 병합을 깨웁니다)를 요청합니다(`merge_wakeup`). 번역 병합의 빠른 경로는 **Merge reviewed Korean translation** 자체의 트리거가 맡습니다. 현황판 갱신과 닫힌 PR 복구는 모든 사건에서 그대로 실행됩니다.

독자가 연 Issue나 댓글(비소유자의 `/revise` 포함)에서 시작한 일반 독자 후속은 **Reader feedback notices (public event)**라는 제목으로 제안 알림만 처리합니다. 열린 번역 PR의 검증을 복구하거나 병합 작업을 깨우지 않습니다. 소유자가 독자의 실행을 다시 실행해도 이 규칙이 적용됩니다. 원래 실행과 재실행의 주체가 모두 소유자이거나 push·예약·수동 dispatch에서 시작한 일반 후속은 기존 검증 경로를 사용합니다.

열린 PR의 재개 신호를 놓치면, 이전 검증이 실패한 PR은 매시 보정으로 다시 검증되지 않습니다(보정기는 실패 상태를 재시도하지 않습니다). 관리자가 **Reader feedback checks and decisions**를 `retry_failed=true`로 수동 실행하면 다시 검증합니다.

현재 기본 브랜치 끝 SHA에서 Pages 봇 요청 또는 검증 보정 배치가 세 번 실패·취소되면 해당 자동 요청을 보류합니다. 검증 한도는 배치 전체에 적용되므로 같은 base에서 새 PR head도 보류될 수 있습니다. 원인을 확인한 관리자는 Pages 또는 후속 검증을 직접 실행할 수 있습니다. Ready 상태인 번역 봇 PR에서 현재 head의 관리자 승인과 최신 교재 검사 성공을 확인하고, 상태 목록의 작성자가 Actions 봇이면 누락된 병합 호출을 다시 요청합니다. 같은 base와 검토 상태에서는 10분 간격으로 최대 세 번입니다. 번역 workflow의 기본 역할 검사는 유지하고, 보정·병합 후속에 필요한 Actions 봇과 전용 App 로그인을 번역 활성화 목록에 둡니다.

취소된 번역 실행은 대기열을 확인했다는 기록에서 제외합니다. 관리자 취소와 대기열 교체 취소 모두 다음 적격 사건에서 자동 요청이 다시 나갈 수 있습니다. 최근 조회 이력에서 현재 기본 브랜치 SHA의 봇 요청이 연속 취소 구간에 세 건 있으면 자동 재요청을 보류합니다.

**Refresh repository status**를 깨우는 워크플로 완료 이벤트는 **PR activity**(포크 PR 포함), **Publish textbook**, **Reader feedback checks and decisions**, **Feedback automation tests**, **Continuous reader feedback**, **Continuous Korean translation**, **Continuous issue and PR triage**, **Seminar reading brief**에서 옵니다. **Continuous PR revision**과 **Reader correction review**는 이 완료 이벤트에는 포함되지 않습니다.

보정기가 실행되면 자동 모드에서 독자 의견·번역·현황 정리와 세미나의 기본 브랜치 실행 이력을 조회합니다. 자동 사건으로 현재 HEAD에서 시작한 6시간 이내 첫 시도가 인프라 준비 단계에서 실패했을 때만 전체 실행을 한 번 재시도합니다. `workflow_dispatch`로 시작한 실행은 `github-actions[bot]` 또는 전용 GitHub App `maokami-pl-textbook[bot]`이 요청한 경우에만 자동 재시도 대상입니다. 보정 요청 상한은 각 복구 조건을 충족하는 `github-actions[bot]`의 모든 `workflow_dispatch` 실행을 셉니다. 번역 병합 후속 작업과 검증 후 병합 요청처럼 다른 워크플로가 기본 Actions 토큰으로 보낸 요청도 포함됩니다. 용량·대기열·중복 검사를 처음부터 다시 거칩니다. 사람의 수동 실행이나 개별 수정 요청은 관리자가 재시도합니다. 러너를 배정받지 못해 실패 단계 자체가 없는 경우에는 관리자가 원인을 확인합니다.

2026-12-03 기준 저장소 변수 `RECONCILE_DRY_RUN`은 설정되어 있지 않습니다. 현재 값은 **Settings → Secrets and variables → Actions → Variables**에서 확인합니다. 변수가 비어 있으면 사건과 매시간 43분 예약으로 시작한 보정은 조건을 충족할 때 실제로 재실행(rerun)하거나 워크플로를 요청(dispatch)합니다. **Refresh repository status → Run workflow**에서 수동 실행할 때는 `dry_run=true`가 기본이어서 보정 결정을 요약에만 기록합니다.

모든 보정을 미리보기로 전환하려면 위 저장소 변수를 `RECONCILE_DRY_RUN=true`로 설정합니다. 변수를 삭제하거나 `false`로 바꾸면 사건과 예약에서 실제 보정이 재개됩니다. 수동으로 실제 보정을 실행하려면 저장소 변수가 `true`가 아닌 상태에서 `dry_run=false`를 선택합니다. 사실 댓글 갱신은 별도 job이어서 보정의 미리보기 중에도 실행됩니다. 예약 실행은 지연되거나 누락될 수 있습니다.

## GitHub App 토큰 발급 실패

PR이 생기지 않거나 번역 병합·triage 요청이 중단됐다면 해당 job에서 토큰 발급 단계를 확인합니다. 생략됐다면 variable 또는 secret이 비어 기본 토큰을 사용합니다. 발급 단계가 실패했다면 repository variable의 Client ID, repository secret의 PEM 본문과 줄바꿈, App의 설치 저장소, 승인된 권한 순으로 확인합니다. 키를 교체하려면 새 키로 secret을 갱신하고 다음 발급 성공을 확인한 뒤 이전 키를 폐기합니다. 필요한 권한은 [GitHub App 설정](feedback-maintenance.ko.md#github-app-설정)에 있습니다.

<!-- item225 hosted smoke test 2 -->
