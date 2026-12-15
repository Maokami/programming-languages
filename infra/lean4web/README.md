# PLBook `lean4web` 배포 키트 (OCI Always Free · DuckDNS + Caddy · ARM64)

이 디렉터리는 교과서(`Maokami/programming-languages`)의 `PLBook.IMP.*`, `PLBook.Lambda.*`, `PLBook.Category.*` 등 모든 형식화 Lean 4 모듈을 자체 호스팅 `lean4web` Playground로 실행하기 위한 재현 가능한 배포 키트입니다.

> **기본 배포 구성**
> - **호스팅:** Oracle Cloud Always Free `VM.Standard.A1.Flex` (Ubuntu 24.04 ARM64, PAYG 전환 + Always Free 한도 내 월 0원 운영)
> - **도메인·HTTPS:** 무료 **DuckDNS** (`<subdomain>.duckdns.org`) + **Caddy** 자동 Let's Encrypt HTTPS/WSS (보유 도메인 불필요, 고정 주소 유지)
> - **경량 빌드:** 업스트림 `Projects/MathlibDemo` 대신 격리된 `PROJECTS_BASE_PATH=Projects-PLBook`를 사용해 **Mathlib 없이** Lean 4 코어(`verso/lean-toolchain`)만으로 몇 초 안에 `.olean`을 사전 빌드
> - **보안·안정성:** 모든 사용자 Lean 세션은 **`bubblewrap`(`bwrap`) 샌드박스** 안에서 실행(`NO_BWRAP` 금지), 비루트 전용 사용자(`lean4web`), `systemd` 메모리·CPU·프로세스 제한, 스테이징 기반 안전한 자동 갱신(`update-plbook.sh`)

---

## 구성 파일

| 파일 | 역할 |
| --- | --- |
| `setup.sh` | Node.js 24, `bubblewrap`(Ubuntu 24.04 AppArmor 프로필 포함), `elan`, `lean4web`, `PLBook` `.olean`, `systemd` 서비스/타이머, Caddy(DuckDNS 도메인 자동 HTTPS) 일괄 설치 |
| `update-plbook.sh` | `main` 브랜치의 `verso/PLBook/{IMP,Lambda,Category,...}/*.lean` 및 `verso/lean-toolchain` 변경을 감지해 전 모듈을 스테이징 빌드 후 안전하게 교체 |
| `lean4web.service` | 비루트 실행 + `MemoryMax=8G`, `CPUQuota=300%`, `TasksMax=256`, `ProtectSystem=strict` 적용 `systemd` 유닛 |
| `lean4web-update.service` / `.timer` | 매일 `PLBook` `.olean`을 자동 동기화·재빌드하는 `systemd` 타이머 |
| `Caddyfile.template` | DuckDNS 도메인 대상 자동 HTTPS(Let's Encrypt), WebSocket(WSS) 프록시, 기본 보안 헤더 및 요청 크기 제한(`2MB`) |

---

## 1. OCI 계정 준비 및 Always Free ARM64 VM 생성

1. **PAYG(Pay As You Go) 전환 권장 (Always Free 한도 내 월 0원)**
   - OCI 신규 Free Tier 계정 생성 후 결제 계정을 PAYG로 전환해도 Always Free 한도(**Ampere A1 합계 4 OCPU / 24 GB RAM / 200 GB Block Volume, Outbound 10 TB/월**) 안에서만 사용하면 **월 0원**으로 운영됩니다.
   - PAYG 전환을 권장하는 이유: (1) Ampere A1 재고 부족(`Out of host capacity`) 해소, (2) 무료 계정의 유휴 인스턴스 자동 회수(reclamation) 방지.
   - 안전장치로 OCI 콘솔 **Billing & Cost Management → Budgets**에 월 `$1` 초과 알림을 걸어 두는 것을 권장합니다.
2. **Compute Instance 생성**
   - **Shape:** `VM.Standard.A1.Flex` (Ampere ARM64) — 권장 **2~4 OCPU / 12~24 GB RAM**
   - **Image:** Ubuntu 24.04 Minimal 또는 Standard (`aarch64`)
   - **Boot Volume:** 50~100 GB (Always Free 200 GB 한도 내)
   - **SSH 키:** 본인 공개키 등록, 공인 IP(Public IPv4) 할당 확인
3. **OCI 방화벽(VCN Security List + Ubuntu OS 방화벽 80/443 개방)**
   - **VCN Security List(또는 NSG) Ingress 규칙:**
     - Source `0.0.0.0/0`, TCP `22`(SSH), `80`(HTTP / Let's Encrypt ACME), `443`(HTTPS / WSS) 허용
   - **Ubuntu OS 내부 방화벽 (OCI 기본 이미지 주의):**
     - OCI 공식 Ubuntu 이미지는 OS 내부 `iptables`가 `80`/`443`을 기본 차단합니다. VM에 SSH 접속 후 아래를 실행하세요.
     ```bash
     # OCI 기본 iptables 사용 시 (Ubuntu 기본값)
     sudo iptables -I INPUT 6 -m state --state NEW -p tcp --dport 80 -j ACCEPT
     sudo iptables -I INPUT 6 -m state --state NEW -p tcp --dport 443 -j ACCEPT
     sudo netfilter-persistent save

     # ufw를 활성화해 둔 경우에만 추가 실행
     # sudo ufw allow 80/tcp && sudo ufw allow 443/tcp
     ```

---

## 2. DuckDNS 무료 도메인 발급 (30초)

1. [https://www.duckdns.org](https://www.duckdns.org)에서 **GitHub 계정으로 로그인**합니다.
2. 원하는 서브도메인(예: `plbook-lean`)을 생성하면 `plbook-lean.duckdns.org`가 즉시 발급됩니다.
3. 해당 항목의 `current ip` 칸에 **OCI VM 공인 IPv4**를 입력하고 `update ip`를 클릭합니다.
   - OCI VM 공인 IP는 고정(또는 Reserved IP 할당 가능)이므로 한 번만 등록하면 됩니다.
4. DNS 반영 확인:
   ```bash
   dig +short plbook-lean.duckdns.org
   ```

> *(선택 대안)* 80/443 외부 개방 없이 **Cloudflare Tunnel**을 쓰고 싶다면 아래 3단계에서 `USE_CADDY=false`로 설치한 뒤 `cloudflared`로 `http://127.0.0.1:8080`을 연결하면 됩니다.

---

## 3. 설치 및 실행

OCI VM에 SSH로 접속한 뒤 저장소를 클론하고 `setup.sh`를 실행합니다.

### 기본 설치 (DuckDNS + Caddy 자동 HTTPS/WSS)
```bash
git clone https://github.com/Maokami/programming-languages.git
cd programming-languages
sudo DUCKDNS_SUBDOMAIN=plbook-lean bash infra/lean4web/setup.sh
```
*(또는 전체 도메인을 직접 지정: `sudo PLAYGROUND_DOMAIN=plbook-lean.duckdns.org bash infra/lean4web/setup.sh`)*

### 대안 설치 (Cloudflare Tunnel 등 외부 프록시 사용 시)
```bash
git clone https://github.com/Maokami/programming-languages.git
cd programming-languages
sudo USE_CADDY=false bash infra/lean4web/setup.sh
```

---

## 4. 설치 검증

```bash
# 1) 로컬 헬스 체크
curl -fsS http://127.0.0.1:8080/health

# 2) PLBook 프로젝트 등록 확인
curl -fsS http://127.0.0.1:8080/api/projects | jq .

# 3) 외부 HTTPS / Let's Encrypt 인증서 확인
curl -fsS https://plbook-lean.duckdns.org/health

# 4) 서비스 로그 및 타이머 확인
sudo journalctl -u lean4web -n 50 --no-pager
sudo systemctl list-timers lean4web-update.timer
```

브라우저에서 아래 URL을 열어 `import PLBook.IMP.Language`가 오류 없이 검사되고 Infoview에 목표 상태가 표시되는지 확인합니다:
```text
https://plbook-lean.duckdns.org/#project=PLBook&url=https%3A%2F%2Fraw.githubusercontent.com%2FMaokami%2Fprogramming-languages%2Fmain%2Fverso%2FPLBook%2FIMP%2FArithmetic.lean
```

---

## 5. 교과서 사이트에 Playground 버튼 활성화

서버 검증이 끝나면 두 가지 중 한 가지 방법으로 교과서 사이트의 **`Lean 파일 열기 ↗` / `Open Lean file ↗`** 및 **`Lean 작업 공간 열기 ↗` / `Open Lean workspace ↗`** 버튼을 켤 수 있습니다.

1. **권장 (코드 변경 없음):** GitHub 저장소 **Settings → Secrets and variables → Actions → Variables**에서 `LEAN_PLAYGROUND_URL` 변수에 `https://plbook-lean.duckdns.org`를 등록한 뒤, `Publish textbook` 워크플로우를 실행합니다.
2. **정적 설정 파일:** `verso/lean-playground.json`의 `"playground_url"`을 `"https://plbook-lean.duckdns.org"`으로 변경해 PR로 반영합니다.

`LEAN_PLAYGROUND_URL`을 비워 두면 교과서 사이트는 깨진 링크를 노출하지 않고 정적 코드 뷰어 + GitHub Codespaces 버튼만으로 동작합니다.

---

## 6. 추후 `picluster` (ARM64 Linux) 이전 시 재사용

이 배포 키트(`setup.sh`, `update-plbook.sh`, `lean4web.service`, `Caddyfile.template`)는 특정 클라우드에 종속되지 않은 표준 **ARM64 Ubuntu/Debian Linux** 구성입니다. 추후 자체 `picluster` ARM64 노드로 이전할 때도 그대로 재사용할 수 있습니다.

1. `picluster` ARM64 노드(Ubuntu 24.04)에서 동일한 명령으로 설치:
   ```bash
   sudo DUCKDNS_SUBDOMAIN=plbook-lean bash infra/lean4web/setup.sh
   ```
2. DuckDNS 대시보드에서 `plbook-lean.duckdns.org`의 IP만 새 공인 IP(공유기 80/443 포트포워딩)로 변경합니다.
   - 교과서의 `LEAN_PLAYGROUND_URL`(`https://plbook-lean.duckdns.org`)은 **주소 변경 없이 그대로 유지**됩니다.
   - 가정/동적 IP 환경이라면 DuckDNS 토큰으로 5분 주기 IP 갱신 cron을 추가합니다:
     ```cron
     */5 * * * * curl -fsS "https://www.duckdns.org/update?domains=plbook-lean&token=<DUCKDNS_TOKEN>&ip=" >/dev/null 2>&1
     ```
   - 80/443 포트포워딩이 어려운 환경이라면 `USE_CADDY=false` + Cloudflare Tunnel로도 바로 전환할 수 있습니다.

---

## 7. 운영 및 유지보수

### 수동 즉시 갱신 및 기존 VM 스크립트 업그레이드
이미 설치된 OCI VM에 최신 `update-plbook.sh` 변경 사항(전 모듈 확장 등)을 반영하려면 먼저 저장소를 pull한 뒤 `/opt/lean4web/update-plbook.sh`를 갱신하고 재빌드합니다.
```bash
sudo -u lean4web git -C /opt/lean4web/programming-languages pull --ff-only origin main
sudo install -o lean4web -g lean4web -m 0755 /opt/lean4web/programming-languages/infra/lean4web/update-plbook.sh /opt/lean4web/update-plbook.sh
sudo -u lean4web /opt/lean4web/update-plbook.sh --force
```
- `update-plbook.sh`는 `Projects-PLBook` 바깥의 임시 스테이징 디렉터리에서 `lake build`가 완전히 성공한 뒤에만 `Projects-PLBook/PLBook`을 원자적으로 교체하므로, 빌드 중 미완성 프로젝트가 `/api/projects`에 노출되지 않으며 오류가 발생해도 실행 중인 Playground는 중단되지 않습니다.

### `cron` 대안 (`systemd` timer 대신 사용 시)
`systemd` 타이머(`lean4web-update.timer`)가 기본 활성화됩니다. `cron`을 선호하면 타이머를 비활성화한 뒤 `sudo -u lean4web crontab -e`에 아래를 추가하세요.
```cron
15 4 * * * /opt/lean4web/update-plbook.sh >> /opt/lean4web/update-plbook.log 2>&1
```

### 리소스 제한 조정
4 OCPU / 24 GB RAM 환경이라면 `/etc/systemd/system/lean4web.service.d/override.conf`로 여유 있게 늘릴 수 있습니다.
```ini
[Service]
MemoryHigh=12G
MemoryMax=16G
CPUQuota=350%
TasksMax=512
```
변경 후 `sudo systemctl daemon-reload && sudo systemctl restart lean4web`를 실행합니다.

### 트러블슈팅
- **`bwrap: setting up uid map: Permission denied` (Ubuntu 24.04):**
  Ubuntu 24.04의 `kernel.apparmor_restrict_unprivileged_userns=1` 정책 때문입니다. `setup.sh`가 `/etc/apparmor.d/bwrap` 프로필을 자동 설치·로드합니다. 문제가 지속되면 `sudo apparmor_parser -r /etc/apparmor.d/bwrap` 후 `sudo -u lean4web bwrap --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 --unshare-user -- /bin/true`로 검증하세요.
- **요청 폭주/남용 방어:**
  `Caddyfile.template`은 요청 본문 크기 제한(`2MB`)과 장기 WebSocket 타임아웃을 기본 포함합니다. 필요 시 호스트 `nftables`/OCI NSG 연결 제한 또는 앞단 프록시 Rate Limiting을 추가하세요.
