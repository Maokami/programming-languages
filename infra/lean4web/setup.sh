#!/usr/bin/env bash
set -euo pipefail

# Provision lean4web + PLBook on ARM64/AMD64 Ubuntu 24.04 (OCI Always Free or picluster).
# Default HTTPS mode: DuckDNS (<subdomain>.duckdns.org) + Caddy automatic Let's Encrypt HTTPS/WSS.
# Usage:
#   sudo PLAYGROUND_DOMAIN=plbook-lean.duckdns.org bash infra/lean4web/setup.sh
#   sudo DUCKDNS_SUBDOMAIN=plbook-lean bash infra/lean4web/setup.sh
#   sudo USE_CADDY=false bash infra/lean4web/setup.sh   # e.g., Cloudflare Tunnel

if [[ "$(id -u)" -ne 0 ]]; then
  echo "Run this script as root (e.g., sudo -E bash infra/lean4web/setup.sh)." >&2
  exit 1
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN4WEB_USER="${LEAN4WEB_USER:-lean4web}"
INSTALL_DIR="${INSTALL_DIR:-/opt/lean4web}"
PL_REPO_URL="${PL_REPO_URL:-https://github.com/Maokami/programming-languages.git}"
PL_REPO_BRANCH="${PL_REPO_BRANCH:-main}"
LEAN4WEB_REPO_URL="${LEAN4WEB_REPO_URL:-https://github.com/leanprover-community/lean4web.git}"
LEAN4WEB_REF="${LEAN4WEB_REF:-main}"
LEAN4WEB_PORT="${LEAN4WEB_PORT:-8080}"
DUCKDNS_SUBDOMAIN="${DUCKDNS_SUBDOMAIN:-}"
PLAYGROUND_DOMAIN="${PLAYGROUND_DOMAIN:-}"
if [[ -z "$PLAYGROUND_DOMAIN" && -n "$DUCKDNS_SUBDOMAIN" ]]; then
  PLAYGROUND_DOMAIN="${DUCKDNS_SUBDOMAIN%.duckdns.org}.duckdns.org"
fi
USE_CADDY="${USE_CADDY:-true}"

export DEBIAN_FRONTEND=noninteractive

echo "[1/8] Installing system dependencies (bubblewrap, git, curl, python3, jq)..."
apt-get update -y
apt-get install -y --no-install-recommends \
  bubblewrap \
  ca-certificates \
  curl \
  git \
  gnupg \
  jq \
  python3 \
  xz-utils \
  zstd

echo "[2/8] Ensuring Node.js 24.x (required by lean4web)..."
need_node="true"
if command -v node >/dev/null 2>&1; then
  node_major="$(node -p 'process.versions.node.split(".")[0]' || echo 0)"
  if (( node_major >= 24 )); then
    need_node="false"
  fi
fi
if [[ "$need_node" == "true" ]]; then
  curl -fsSL https://deb.nodesource.com/setup_24.x | bash -
  apt-get install -y --no-install-recommends nodejs
fi
node -v
npm -v

echo "[3/8] Configuring Ubuntu 24.04 AppArmor profile for unprivileged bubblewrap..."
if [[ -d /etc/apparmor.d ]] && command -v apparmor_parser >/dev/null 2>&1; then
  cat > /etc/apparmor.d/bwrap <<'EOF'
abi <abi/4.0>,
include <tunables/global>

profile bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,
  include if exists <local/bwrap>
}
EOF
  apparmor_parser -r /etc/apparmor.d/bwrap || true
fi

echo "[4/8] Creating dedicated non-root user ($LEAN4WEB_USER) and workspace ($INSTALL_DIR)..."
if ! id -u "$LEAN4WEB_USER" >/dev/null 2>&1; then
  useradd --system --create-home --home-dir "$INSTALL_DIR" --shell /bin/bash "$LEAN4WEB_USER"
fi
mkdir -p "$INSTALL_DIR"
chown -R "$LEAN4WEB_USER:$LEAN4WEB_USER" "$INSTALL_DIR"

echo "[5/8] Verifying bubblewrap sandbox as $LEAN4WEB_USER..."
su - "$LEAN4WEB_USER" -c 'bwrap --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 --unshare-user -- /bin/true'

echo "[6/8] Cloning repositories, installing elan, and prebuilding PLBook .olean files..."
install -o "$LEAN4WEB_USER" -g "$LEAN4WEB_USER" -m 0755 \
  "$SCRIPT_DIR/update-plbook.sh" "$INSTALL_DIR/update-plbook.sh"

su - "$LEAN4WEB_USER" -c "
  set -euo pipefail
  export ELAN_HOME='$INSTALL_DIR/.elan'
  export PATH=\"\$ELAN_HOME/bin:\$PATH\"

  if [[ ! -d '$INSTALL_DIR/programming-languages/.git' ]]; then
    git clone --branch '$PL_REPO_BRANCH' '$PL_REPO_URL' '$INSTALL_DIR/programming-languages'
  else
    git -C '$INSTALL_DIR/programming-languages' fetch origin '$PL_REPO_BRANCH'
    git -C '$INSTALL_DIR/programming-languages' checkout '$PL_REPO_BRANCH'
    git -C '$INSTALL_DIR/programming-languages' reset --hard 'origin/$PL_REPO_BRANCH'
  fi

  if [[ ! -d '$INSTALL_DIR/lean4web/.git' ]]; then
    git clone --branch '$LEAN4WEB_REF' '$LEAN4WEB_REPO_URL' '$INSTALL_DIR/lean4web'
  else
    git -C '$INSTALL_DIR/lean4web' fetch origin '$LEAN4WEB_REF'
    git -C '$INSTALL_DIR/lean4web' checkout '$LEAN4WEB_REF'
    git -C '$INSTALL_DIR/lean4web' reset --hard 'origin/$LEAN4WEB_REF'
  fi

  TOOLCHAIN=\"\$(tr -d '[:space:]' < '$INSTALL_DIR/programming-languages/verso/lean-toolchain')\"
  if ! command -v elan >/dev/null 2>&1; then
    curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain \"\$TOOLCHAIN\" --no-modify-path
  fi
  elan toolchain install \"\$TOOLCHAIN\"

  INSTALL_DIR='$INSTALL_DIR' PL_REPO_BRANCH='$PL_REPO_BRANCH' '$INSTALL_DIR/update-plbook.sh' --no-fetch --force

  cd '$INSTALL_DIR/lean4web'
  npm ci
  PROJECTS_BASE_PATH=Projects-PLBook npm run build:client
"

echo "[7/8] Installing systemd service and auto-update timer..."
sed \
  -e "s|__LEAN4WEB_USER__|$LEAN4WEB_USER|g" \
  -e "s|__INSTALL_DIR__|$INSTALL_DIR|g" \
  -e "s|__LEAN4WEB_PORT__|$LEAN4WEB_PORT|g" \
  "$SCRIPT_DIR/lean4web.service" > /etc/systemd/system/lean4web.service

sed \
  -e "s|__LEAN4WEB_USER__|$LEAN4WEB_USER|g" \
  -e "s|__INSTALL_DIR__|$INSTALL_DIR|g" \
  -e "s|__PL_REPO_BRANCH__|$PL_REPO_BRANCH|g" \
  "$SCRIPT_DIR/lean4web-update.service" > /etc/systemd/system/lean4web-update.service

install -m 0644 "$SCRIPT_DIR/lean4web-update.timer" /etc/systemd/system/lean4web-update.timer

systemctl daemon-reload
systemctl enable --now lean4web.service
systemctl enable --now lean4web-update.timer

echo "[8/8] Reverse proxy (Caddy) setup..."
if [[ "$USE_CADDY" == "true" && -n "$PLAYGROUND_DOMAIN" ]]; then
  if ! command -v caddy >/dev/null 2>&1; then
    apt-get install -y --no-install-recommends debian-keyring debian-archive-keyring apt-transport-https
    curl -1sLf 'https://dl.cloudsmith.io/public/caddy/stable/gpg.key' \
      | gpg --dearmor --yes -o /usr/share/keyrings/caddy-stable-archive-keyring.gpg
    curl -1sLf 'https://dl.cloudsmith.io/public/caddy/stable/debian.deb.txt' \
      | tee /etc/apt/sources.list.d/caddy-stable.list >/dev/null
    apt-get update -y
    apt-get install -y --no-install-recommends caddy
  fi
  mkdir -p /var/log/caddy
  chown -R caddy:caddy /var/log/caddy
  sed \
    -e "s|__PLAYGROUND_DOMAIN__|$PLAYGROUND_DOMAIN|g" \
    -e "s|__LEAN4WEB_PORT__|$LEAN4WEB_PORT|g" \
    "$SCRIPT_DIR/Caddyfile.template" > /etc/caddy/Caddyfile
  runuser -u caddy -- caddy validate --config /etc/caddy/Caddyfile
  chown -R caddy:caddy /var/log/caddy
  systemctl enable --now caddy
  systemctl reload caddy
else
  echo "Skipping Caddy configuration (set PLAYGROUND_DOMAIN=<subdomain>.duckdns.org or DUCKDNS_SUBDOMAIN=<subdomain> with USE_CADDY=true to enable)."
fi

echo "Checking local health endpoint..."
for attempt in $(seq 1 15); do
  if curl -fsS "http://127.0.0.1:${LEAN4WEB_PORT}/health" >/dev/null 2>&1; then
    echo "lean4web is healthy on http://127.0.0.1:${LEAN4WEB_PORT}"
    exit 0
  fi
  sleep 2
done

echo "Warning: lean4web did not respond on http://127.0.0.1:${LEAN4WEB_PORT}/health yet; inspect with: journalctl -u lean4web -n 50" >&2
exit 1
