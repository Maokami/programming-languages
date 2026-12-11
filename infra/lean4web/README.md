# PLBook `lean4web` 배포 키트 (Oracle Cloud Always Free · ARM64)

이 디렉터리는 교과서(`Maokami/programming-languages`)의 `PLBook.IMP.*` Lean 4 모듈을 자체 호스팅 `lean4web` Playground로 실행하기 위한 재현 가능한 배포 키트입니다.

> **설계 원칙**
> - 업스트림 `lean4web`의 기본 `Projects/MathlibDemo` 대신 격리된 `PROJECTS_BASE_PATH=Projects-PLBook`를 사용하므로 **Mathlib 다운로드 없이** Lean 4 코어(`verso/lean-toolchain`)만으로 몇 초 안에 `.olean`을 사전 빌드합니다.
> - 모든 사용자 Lean 세션은 **`bubblewrap`(`bwrap`) 샌드박스** 안에서 실행됩니다(`NO_BWRAP` 사용 금지).
> - 비루트 전용 사용자(`lean4web`), `systemd` 메모리·CPU·프로세스 제한, 스테이징 기반 안전한 자동 갱신(`update-plbook.sh`)을 기본 제공합니다.

---

## 구성 파일

| 파일 | 역할 |
| --- | --- |
| `setup.sh` | Node.js 24, `bubblewrap`(Ubuntu 24.04 AppArmor 프로필 포함), `elan`, `lean4web`, `PLBook` `.olean`, `systemd` 서비스/타이머, Caddy 일괄 설치 |
| `update-plbook.sh` | `main` 브랜치의 `verso/PLBook/IMP/*.lean` 및 `verso/lean-toolchain` 변경을 감지해 스테이징 빌드 후 안전하게 교체 |
| `lean4web.service` | 비루트 실행 + `MemoryMax=8G`, `CPUQuota=300%`, `TasksMax=256`, `ProtectSystem=strict` 적용 `systemd` 유닛 |
| `lean4web-update.service` / `.timer` | 매일 `PLBook` `.olean`을 자동 동기화·재빌드하는 `systemd` 타이머 |
| `Caddyfile.template` | 자동 HTTPS(Let's Encrypt), WebSocket 프록시, 기본 보안 헤더 및 요청 크기 제한(`2MB`) 설정 |

---

## 1. OCI Always Free VM 생성 체크리스트

1. **Compute Instance 생성**
   - **Shape:** `VM.Standard.A1.Flex` (Ampere ARM64) — Always Free 한도(최대 4 OCPU / 24 GB RAM) 내에서 **2~4 OCPU, 12~24 GB RAM** 권장
   - **Image:** Ubuntu 24.04 Minimal 또는 Standard (`aarch64`)
   - **Boot Volume:** 50~100 GB (기본 47 GB도 동작하지만 툴체인·로그 여유 확보 권장)
   - **SSH 키:** 본인 공개키 등록
2. **네트워크 방화벽(VCN Security List / NSG Ingress 규칙)**
   - **Caddy 직접 HTTPS 사용 시:** TCP `22`(SSH), `80`(HTTP/ACME), `443`(HTTPS/WebSocket) 개방
   - **Cloudflare Tunnel 사용 시:** `80`/`443` 외부 개방 불필요(`22`만 필요)
3. **OCI Ubuntu 기본 `iptables` 주의**
   - OCI 공식 Ubuntu 이미지는 OS 내부 `iptables`가 `80`/`443`을 차단할 수 있습니다. Caddy를 직접 노출할 경우 VM에서 아래 명령으로 확인·허용하세요.
   ```bash
   sudo iptables -I INPUT 6 -m state --state NEW -p tcp --dport 80 -j ACCEPT
   sudo iptables -I INPUT 6 -m state --state NEW -p tcp --dport 443 -j ACCEPT
   sudo netfilter-persistent save
   ```

---

## 2. 도메인 연결 (2가지 선택지)

### 옵션 A · 도메인 DNS + Caddy 자동 HTTPS (권장)
1. DNS 관리 콘솔에서 서브도메인 A 레코드 추가:
   - 예: `lean.example.com` → `<OCI VM Public IP>`
2. 아래 3단계 설치 시 `PLAYGROUND_DOMAIN=lean.example.com` 전달.

### 옵션 B · Cloudflare Tunnel (포트 80/443 비공개)
1. 3단계 설치 시 `USE_CADDY=false`로 실행해 `lean4web`을 `127.0.0.1:8080`에만 바인딩.
2. VM에 `cloudflared`를 설치하고 Cloudflare Zero Trust 대시보드에서 Public Hostname(`lean.example.com`)의 Service를 `http://127.0.0.1:8080`으로 연결.
   - Cloudflare가 자동으로 TLS 및 WebSocket 프록시를 처리합니다.

---

## 3. 설치 및 실행

OCI VM에 SSH로 접속한 뒤 저장소를 받아 `setup.sh`를 실행합니다.

### 옵션 A (Caddy + 자동 HTTPS)
```bash
git clone https://github.com/Maokami/programming-languages.git
cd programming-languages
sudo PLAYGROUND_DOMAIN=lean.example.com bash infra/lean4web/setup.sh
```

### 옵션 B (Cloudflare Tunnel 등 외부 프록시 사용)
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

# 3) 외부 HTTPS 확인 (도메인 연결 후)
curl -fsS https://lean.example.com/health

# 4) 서비스 로그 및 타이머 확인
sudo journalctl -u lean4web -n 50 --no-pager
sudo systemctl list-timers lean4web-update.timer
```

브라우저에서 아래 URL을 열어 `import PLBook.IMP.Language`가 오류 없이 검사되고 Infoview에 목표 상태가 표시되는지 확인합니다:
```text
https://lean.example.com/#project=PLBook&url=https%3A%2F%2Fraw.githubusercontent.com%2FMaokami%2Fprogramming-languages%2Fmain%2Fverso%2FPLBook%2FIMP%2FArithmetic.lean
```

---

## 5. 교과서 사이트에 Playground 버튼 활성화

OCI 서버 검증이 끝나면 두 가지 중 한 가지 방법으로 교과서 사이트의 **`Playground에서 실행 ↗` / `Run in Playground ↗`** 버튼을 켤 수 있습니다.

1. **권장 (코드 변경 없음):** GitHub 저장소 **Settings → Secrets and variables → Actions → Variables**에서 `LEAN_PLAYGROUND_URL` 변수에 `https://lean.example.com`을 설정한 뒤, `Publish textbook` 워크플로우를 실행합니다.
2. **정적 설정 파일:** `verso/lean-playground.json`의 `"playground_url"`을 `"https://lean.example.com"`으로 변경해 PR로 반영합니다.

`LEAN_PLAYGROUND_URL`을 비워 두면 교과서 사이트는 깨진 링크를 노출하지 않고 정적 코드 뷰어 + GitHub Codespaces 버튼만으로 동작합니다.

---

## 6. 운영 및 유지보수

### 수동 즉시 갱신
```bash
sudo -u lean4web /opt/lean4web/update-plbook.sh --force
```
- `update-plbook.sh`는 임시 스테이징 디렉터리에서 `lake build`가 완전히 성공한 뒤에만 `Projects-PLBook/PLBook`을 교체하므로, 빌드 오류가 발생해도 실행 중인 Playground는 중단되지 않습니다.

### `cron` 대안 (systemd timer 대신 사용 시)
`systemd` 타이머(`lean4web-update.timer`)가 기본 활성화됩니다. 만약 `cron`을 선호한다면 `lean4web-update.timer`를 비활성화한 뒤 `sudo -u lean4web crontab -e`에 아래를 추가하세요.
```cron
15 4 * * * /opt/lean4web/update-plbook.sh >> /opt/lean4web/update-plbook.log 2>&1
```

### 리소스 제한 조정
VM이 4 OCPU / 24 GB RAM이라면 `/etc/systemd/system/lean4web.service.d/override.conf`로 여유 있게 늘릴 수 있습니다.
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
  Ubuntu 24.04의 `kernel.apparmor_restrict_unprivileged_userns=1` 정책 때문입니다. `setup.sh`가 `/etc/apparmor.d/bwrap` 프로필을 자동 설치·로드합니다. 문제가 지속되면 `sudo apparmor_parser -r /etc/apparmor.d/bwrap` 후 `sudo -u lean4web bwrap --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --unshare-user -- /bin/true`로 검증하세요.
- **요청 폭주/남용 방어:**
  Cloudflare 프록시(WAF/Rate Limiting) 또는 호스트 `nftables` 연결 제한을 앞단에 두는 것을 권장합니다. `Caddyfile.template`은 요청 본문 크기 제한(`2MB`)과 장기 WebSocket 타임아웃을 기본 포함합니다.
