#!/usr/bin/env bash
set -euo pipefail

# Sync PLBook.IMP modules from Maokami/programming-languages into lean4web's
# Projects-PLBook/PLBook project and prebuild .olean artifacts safely via staging.

INSTALL_DIR="${INSTALL_DIR:-/opt/lean4web}"
PL_REPO_DIR="${PL_REPO_DIR:-$INSTALL_DIR/programming-languages}"
PL_REPO_BRANCH="${PL_REPO_BRANCH:-main}"
LEAN4WEB_DIR="${LEAN4WEB_DIR:-$INSTALL_DIR/lean4web}"
PROJECTS_DIR="${PROJECTS_DIR:-$LEAN4WEB_DIR/Projects-PLBook}"
PROJECT_NAME="${PROJECT_NAME:-PLBook}"
ELAN_HOME="${ELAN_HOME:-$INSTALL_DIR/.elan}"

export ELAN_HOME
export PATH="$ELAN_HOME/bin:$PATH"

NO_FETCH="false"
FORCE_BUILD="false"
for arg in "$@"; do
  case "$arg" in
    --no-fetch) NO_FETCH="true" ;;
    --force) FORCE_BUILD="true" ;;
    *)
      echo "Unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

if [[ ! -e "$PL_REPO_DIR/.git" ]]; then
  echo "Missing textbook repository checkout: $PL_REPO_DIR" >&2
  exit 1
fi

PREV_SHA="$(git -C "$PL_REPO_DIR" rev-parse HEAD)"
if [[ "$NO_FETCH" != "true" ]]; then
  git -C "$PL_REPO_DIR" fetch --quiet origin "$PL_REPO_BRANCH"
  git -C "$PL_REPO_DIR" checkout --quiet "$PL_REPO_BRANCH"
  git -C "$PL_REPO_DIR" reset --quiet --hard "origin/$PL_REPO_BRANCH"
fi
CURR_SHA="$(git -C "$PL_REPO_DIR" rev-parse HEAD)"

TARGET_DIR="$PROJECTS_DIR/$PROJECT_NAME"
STAMP_FILE="$TARGET_DIR/.plbook-source-sha"

if [[ "$FORCE_BUILD" != "true" && -f "$STAMP_FILE" ]]; then
  BUILT_SHA="$(tr -d '[:space:]' < "$STAMP_FILE")"
  if [[ "$BUILT_SHA" == "$CURR_SHA" ]] || (
    git -C "$PL_REPO_DIR" cat-file -e "$BUILT_SHA^{commit}" 2>/dev/null &&
    git -C "$PL_REPO_DIR" diff --quiet "$BUILT_SHA" "$CURR_SHA" -- verso/lean-toolchain verso/PLBook/IMP
  ); then
    echo "PLBook Lean modules are already up to date ($CURR_SHA); skipping rebuild."
    exit 0
  fi
fi

TOOLCHAIN_FILE="$PL_REPO_DIR/verso/lean-toolchain"
IMP_SRC_DIR="$PL_REPO_DIR/verso/PLBook/IMP"
if [[ ! -f "$TOOLCHAIN_FILE" || ! -d "$IMP_SRC_DIR" ]]; then
  echo "Missing verso/lean-toolchain or verso/PLBook/IMP in $PL_REPO_DIR" >&2
  exit 1
fi

TOOLCHAIN="$(tr -d '[:space:]' < "$TOOLCHAIN_FILE")"
elan toolchain install "$TOOLCHAIN"

mkdir -p "$PROJECTS_DIR"
STAGING_DIR="$(mktemp -d "$PROJECTS_DIR/.${PROJECT_NAME}.staging.XXXXXX")"
BACKUP_DIR=""

cleanup() {
  if [[ -n "$STAGING_DIR" && -d "$STAGING_DIR" ]]; then
    rm -rf "$STAGING_DIR"
  fi
  if [[ -n "$BACKUP_DIR" && -d "$BACKUP_DIR" && ! -d "$TARGET_DIR" ]]; then
    mv "$BACKUP_DIR" "$TARGET_DIR"
  fi
}
trap cleanup EXIT

cp "$TOOLCHAIN_FILE" "$STAGING_DIR/lean-toolchain"
mkdir -p "$STAGING_DIR/PLBook/IMP"

mapfile -t imp_files < <(find "$IMP_SRC_DIR" -maxdepth 1 -name '*.lean' -printf '%f\n' | sort)
if (( ${#imp_files[@]} == 0 )); then
  echo "No .lean files found under $IMP_SRC_DIR" >&2
  exit 1
fi

for f in "${imp_files[@]}"; do
  cp "$IMP_SRC_DIR/$f" "$STAGING_DIR/PLBook/IMP/$f"
done

cat > "$STAGING_DIR/lakefile.toml" <<'EOF'
name = "PLBook"
defaultTargets = ["PLBook"]

[[lean_lib]]
name = "PLBook"
EOF

{
  for f in "${imp_files[@]}"; do
    mod="${f%.lean}"
    printf 'import PLBook.IMP.%s\n' "$mod"
  done
} > "$STAGING_DIR/PLBook.lean"

# Generate leanweb-config.json listing all IMP modules as examples.
python3 - "$STAGING_DIR/leanweb-config.json" "${imp_files[@]}" <<'PY'
import json
import sys
from pathlib import Path

out = Path(sys.argv[1])
files = sys.argv[2:]
examples = [
    {"file": f"PLBook/IMP/{name}", "name": f"PLBook.IMP.{name[:-5]}"}
    for name in files
]
config = {
    "name": "PLBook (_LeanVers_)",
    "default": True,
    "hidden": False,
    "sortOrder": 0,
    "examples": examples,
}
out.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

cat > "$STAGING_DIR/leanweb-build.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
EOF
chmod +x "$STAGING_DIR/leanweb-build.sh"

echo "Building staged $PROJECT_NAME ($TOOLCHAIN) at $CURR_SHA..."
(cd "$STAGING_DIR" && lake build)
printf '%s\n' "$CURR_SHA" > "$STAGING_DIR/.plbook-source-sha"

# Swap staged build into place only after lake build succeeds.
if [[ -d "$TARGET_DIR" ]]; then
  BACKUP_DIR="${TARGET_DIR}.prev.$$"
  mv "$TARGET_DIR" "$BACKUP_DIR"
fi
mv "$STAGING_DIR" "$TARGET_DIR"
STAGING_DIR=""
if [[ -n "$BACKUP_DIR" && -d "$BACKUP_DIR" ]]; then
  rm -rf "$BACKUP_DIR"
  BACKUP_DIR=""
fi

echo "Updated $TARGET_DIR to $CURR_SHA (previous: $PREV_SHA)."
