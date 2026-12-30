# 교재 사이트 접수 운영

## 준비와 전환

1. GitHub 계정 **Settings → Developer settings → GitHub Apps → New GitHub App**에서 접수 전용 앱을 만듭니다. **Webhook → Active**를 해제하고 **Repository permissions → Issues → Read & write**만 부여합니다. 필수 **Metadata → Read-only**는 자동으로 표시됩니다. **Where can this GitHub App be installed? → Only on this account**를 선택합니다. **Install App → Only select repositories**에서 `Maokami/programming-languages`에만 설치합니다. 설치 설정 URL의 숫자는 installation ID, 앱 설정의 **Client ID**는 client ID, GitHub App URL의 마지막 경로는 app slug입니다. **Private keys → Generate a private key**로 전용 키를 발급합니다. [GitHub App 등록](https://docs.github.com/en/apps/creating-github-apps/registering-a-github-app/registering-a-github-app) · [설치 토큰 권한 범위](https://docs.github.com/en/apps/creating-github-apps/authenticating-with-a-github-app/authenticating-as-a-github-app-installation)
2. Cloudflare **Turnstile → Add widget**에서 **Managed**를 선택하고 **Hostname Management**에 `maokami.github.io`를 추가합니다. **Pre-clearance**는 끕니다. **Site Key**는 Pages에서 공개하고 **Secret Key**는 Worker에 등록합니다. [Turnstile 위젯 설정](https://developers.cloudflare.com/turnstile/get-started/widget-management/dashboard/)
3. Cloudflare **Compute → Workers & Pages**에서 대상 계정의 **Workers Free**를 확인하고, 계정 담당자가 검토한 커밋에서 아래 명령으로 배포합니다. 처음 쓰는 계정은 **Workers & Pages → Your subdomain**에서 `workers.dev` 이름을 등록합니다. 배포에는 SQLite Durable Object가 포함됩니다. [Wrangler 배포](https://developers.cloudflare.com/workers/wrangler/commands/#deploy) · [workers.dev](https://developers.cloudflare.com/workers/configuration/routing/workers-dev/)

   ```sh
   cd reader-intake
   npx --yes wrangler@4.171.0 login
   npx --yes wrangler@4.171.0 deploy
   ```

4. **Workers & Pages → pl-reader-intake → Settings → Variables and Secrets**에 `GITHUB_APP_CLIENT_ID`, `GITHUB_INSTALLATION_ID`, `GITHUB_APP_SLUG`를 **Text**로, `TURNSTILE_SECRET`, `GITHUB_APP_PRIVATE_KEY`를 **Secret**으로 등록합니다. GitHub 키가 `BEGIN RSA PRIVATE KEY` 형식이면 소유자 기기에서 `umask 077`을 적용하고 `openssl pkcs8 -topk8 -nocrypt -in downloaded.pem -out reader-app.pkcs8.pem`으로 변환한 뒤 해당 Secret에 입력합니다. 비밀은 채팅, Git 저장소, Pages 변수 밖에서 관리합니다. [Workers Secrets](https://developers.cloudflare.com/workers/configuration/secrets/)
5. PR 병합 후 Pages의 `release.json`과 1장의 `reader-location.json`에 배포 대상 SHA가 나오는지 확인합니다. 공개 활성화 변수는 비워 둡니다. 담당자가 Chrome DevTools **Network → Override content**로 게시된 장의 HTML 응답을 자기 브라우저에서 덮어씁니다. `<aside class="study"`에 `data-intake-endpoint="https://pl-reader-intake.<계정 서브도메인>.workers.dev/submit"`와 `data-intake-sitekey="<Site Key>"`를 추가하고 새로고침합니다. `[Synthetic]` 제목으로 제출해 Issue 번호·앱 작성자·라벨·장·언어·리비전·원문 링크를 확인합니다. 합성 Issue는 예약 검토 전에 닫고 Overrides를 끕니다.
6. 저장소 **Settings → Secrets and variables → Actions → Variables**에 `READER_INTAKE_ENDPOINT`와 `READER_INTAKE_SITEKEY`를 모두 설정합니다. **Actions → Publish textbook → Run workflow**를 `main`에서 실행하고 **Verify the served textbook revision** 성공을 확인합니다. 공개 사이트의 지원 언어와 모바일에서 합성 접수를 실행해 같은 페이지의 접수 번호, 중복 없는 Issue, 원문 위치를 확인한 뒤 합성 Issue를 닫습니다.

공개 폼을 중단하려면 Pages의 두 변수를 제거하고 다시 게시합니다. 이미 열린 탭이 결과를 재확인할 수 있도록 Worker와 SQLite Durable Object는 유지합니다. GitHub의 응답을 잃으면 같은 요청으로 재확인할 때 동일 앱이 작성한 Issue를 최근 목록에서 찾습니다. 조회 범위를 벗어나거나 확인할 수 없으면 결과 불명으로 남기며 운영자가 앱 작성자·제목·시간으로 확인합니다. 원문 위치 검사에서 접수가 거절됐으면 같은 ID에 미전송 결과를 보존합니다. 새 판의 같은 문단에서 재확인하면 초안을 편집하고 현재 인용과 위치를 확인해 새 요청으로 제출할 수 있습니다.

### 책에 표시할 이름 (`credit`)

사이트 의견 창은 선택 입력 **책에 표시할 이름**(영문: **Name to credit in the book**)과 공개 안내("입력한 이름은 책에 공개됩니다. 비워 두면 ‘익명 독자’로 표시됩니다.")를 함께 제공합니다.

- 요청 JSON의 선택 필드 `credit`은 최대 40자(유니코드 코드 포인트 기준)까지 허용합니다.
- Worker(`reader-intake/worker.mjs`)는 제어·서식 문자와 마크다운/HTML 특수문자(`< > [ ] \` * _ ~ \ | ! #`)를 무력화하고, URL·도메인 링크, `@` 멘션(이메일 포함), `#번호` 이슈 자동링크가 들어 있으면 `400`으로 차단합니다.
- 정제 결과가 비어 있지 않을 때만 Issue 본문 끝 표식(`<!-- reader-intake: ... -->`) 바로 앞에 `Credit: <이름>` 줄을 추가합니다. 비어 있거나 `credit` 필드가 없는 기존 요청·공유 교재 요청은 `Credit:` 줄을 넣지 않고 기존 본문 형식과 요청 지문을 그대로 유지합니다.

## 다른 교재와 공유

이 Worker, Turnstile 위젯, 접수 앱 `maokami-pl-reader-intake`는 `maokami.github.io`의 다른 교재와 함께 쓴다. 교재 목록은 `reader-intake/worker.mjs`의 `BOOKS`다. 요청에 `book`이 없으면 이 교재로 처리하므로 기존 화면과 영수증은 그대로다. 교재마다 Durable Object를 따로 써서 접수 기록과 분·일 상한이 섞이지 않는다. 설치 토큰은 요청한 교재의 저장소와 Issues 권한으로만 발급한다.

새 교재를 추가할 때는 세 가지만 한다.

1. GitHub **Settings → Applications → maokami-pl-reader-intake → Configure → Repository access**에서 그 교재 저장소를 추가한다. installation ID는 바뀌지 않는다.
2. `BOOKS`에 한 줄을 넣는다: 저장소, Pages 경로, 장 번호 필드와 형식, Issue 제목 이름, Issue 주소 공개 여부(private 저장소는 `false`), 본문 형식, Durable Object 이름. 테스트에 그 교재의 접수 경로를 추가하고, 검토한 커밋에서 `npx --yes wrangler@4.171.0 deploy`로 다시 배포한다. 새 비밀값과 Turnstile 설정은 필요 없다(같은 호스트).
3. 그 교재 저장소의 Actions 변수 `READER_INTAKE_ENDPOINT`와 `READER_INTAKE_SITEKEY`에 이 교재와 같은 값을 넣고 Pages를 다시 게시한다. 교재 사이트는 요청에 `book`과 장 번호 필드를 보내고, 장마다 `reader-location.json`을 게시해야 한다.

현재 공유 교재(이 교재를 포함한 6권): `Maokami/programming-languages`(`/programming-languages/`, `session` 01–38 및 부록 `A1`–`A7` / `appendix-a1`–`appendix-a7`), `Maokami/lean4-compiler-verification`(`/lean4-compiler-verification/`, 장 `chapter` 00–10, 공개 Q&A/Issue 주소 반환), `Maokami/lean4-dependent-types`(`/lean4-dependent-types/`, 장 `chapter` 01–11, 이 교재와 같은 본문 형식), `Maokami/pl-deep-book`(`/pl-deep-book/`, 공개 장 ID 및 `workbook-*`), `Maokami/vliw-compiler-book`(`/vliw-compiler-book/`), `Maokami/ctic-lean`(`/ctic-lean/`).

의존 타입 교재의 10장 원고 PR을 병합하기 전에, 이 변경이 병합된 PL 커밋에서 위 명령으로 공유 Worker `pl-reader-intake` 배포를 완료하고 Cloudflare **Deployments**에서 새 버전이 운영 트래픽을 받는지 확인합니다. 10장 원고 PR이 `main`에 병합되면 **Publish textbook**이 자동으로 시작됩니다.

10장과 11장은 각 장의 한영판을 함께 게시합니다. Worker는 요청 언어와 장의 `reader-location.json`에서 리비전과 문단 앵커가 모두 일치하는 경우에 접수합니다. 두 주소가 안내 페이지만 제공하는 동안에는 둘 다 접수할 수 없습니다. 10장 본문을 게시하면 10장부터 접수할 수 있고, 11장 본문을 게시하면 두 장 모두 접수할 수 있습니다.

각 장을 게시한 뒤 의존 타입 교재의 `release.json`과 영문 `chapter-NN/reader-location.json`, 한국어 `ko/chapter-NN/reader-location.json`의 리비전을 배포 대상 SHA와 대조합니다. 각 위치 파일의 문단 앵커가 해당 언어의 본문에 있는지 확인합니다. 운영 합성 접수는 승인 후 위 절차에 따라 해당 장의 Issue와 접수 번호를 확인하고 합성 Issue를 닫습니다.

《프로그램을 읽는 수학》(Maokami/pl-deep-book)은 `chapter`에 공개 장 ID를 보낸다. 허용 범위는 `w01`–`w08`, `m2-1`–`m2-4`, `m3-1`–`m3-6`, `m4-1`–`m4-5`, `m5-1`–`m5-6`, `m6-1`–`m6-3`, `m7-1`–`m7-3`, `m8-1`–`m8-2`, `tb-1`–`tb-6`이다. 예를 들어 한국어 `w01`은 `/pl-deep-book/ko/chapter-w01/reader-location.json`을 사용하고, 영어는 `/ko`를 생략한다. 접수 번호와 공개 Issue 링크를 반환한다.

## 무료 한도와 관측

| 기능 | 호출 또는 저장량 | 공개 무료 한도 |
| --- | --- | --- |
| Worker | 접수 또는 상태 재확인마다 POST 1회, CORS 캐시 미적중 시 OPTIONS 1회. 통과한 POST당 Siteverify와 Durable Object를 각각 최대 1회 호출 | 계정 100,000 요청/일, 10ms CPU/호출, 외부 하위 요청 50회/호출 |
| Turnstile | 위젯 1개, 시도마다 서버 확인 최대 1회 | 위젯 20개/계정, 호스트 10개/위젯, 챌린지·확인 횟수 무제한 |
| SQLite Durable Object | 정상 접수당 원문 위치 조회 1회, GitHub 토큰 발급 1회, Issue 쓰기 1회. 확인된 번호 재조회는 외부 호출 없이 반환. 결과 불명은 토큰 발급과 Issue 목록 조회 각 1회 | 100,000 요청/일, 13,000 GB-s/일, 5백만 행 읽기/일, 10만 행 쓰기/일, SQLite 총 5 GB |
| GitHub | 신규 처리 최대 5회/분·40회/UTC일, 결과 불명 조회 최대 120회/UTC일. 설치 토큰 발급을 포함해 최대 320 요청/일 | 설치 토큰 기본 5,000 요청/시간, 보조 콘텐츠 생성 일반 상한 80회/분·500회/시간. 엔드포인트의 별도 제한과 더 이른 제한 적용 가능 |

IP당 8회/분의 근사 제한은 Cloudflare 위치별입니다. Durable Object의 분·일 제한은 접수 경로 전체에 적용합니다. 정상 접수 시 예약, 분·일 카운터와 확인 영수증에 각 1행과 인덱스를 씁니다. SQLite에 남기는 값은 요청 ID, 내용 해시, 첫 처리 시각, 확인된 Issue 번호 또는 원문 위치 거절 상태입니다.

2026-12-05 조회 기준 기존 `textbook feedback` 라벨 공개 Issue는 7건입니다. 운영 예산으로 하루 제출 20회와 재확인 5회를 가정하면 Worker는 최대 50회, Turnstile·Durable Object는 최대 25회씩, GitHub는 최대 50회 호출합니다. 40건을 매일 보존하고 접수당 SQLite 저장·인덱스에 1 KiB를 잡으면 연 약 15 MB입니다. 실제 계정 여유, 공개 접수량, 호출당 CPU와 저장량은 미측정입니다. 계정 담당자는 **Workers & Pages → Overview / Metrics**, **Durable Objects**, **Turnstile Analytics**에서 기존 사용량과 함께 확인합니다.

[Workers 한도](https://developers.cloudflare.com/workers/platform/limits/) · [Durable Objects 한도](https://developers.cloudflare.com/durable-objects/platform/pricing/) · [Turnstile 플랜](https://developers.cloudflare.com/turnstile/plans/) · [GitHub REST API 한도](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api)
