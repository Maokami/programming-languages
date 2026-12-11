#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLCHAIN_FILE="$REPO_ROOT/verso/lean-toolchain"

if [[ ! -f "$TOOLCHAIN_FILE" ]]; then
  echo "Missing toolchain file: $TOOLCHAIN_FILE" >&2
  exit 1
fi

TOOLCHAIN="$(tr -d '[:space:]' < "$TOOLCHAIN_FILE")"
export PATH="$HOME/.elan/bin:$PATH"

if ! command -v elan >/dev/null 2>&1; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "$TOOLCHAIN" --no-modify-path
fi

for profile in "$HOME/.bashrc" "$HOME/.profile"; do
  if [[ -f "$profile" ]] && ! grep -Fq '.elan/bin' "$profile"; then
    printf '\nexport PATH="$HOME/.elan/bin:$PATH"\n' >> "$profile"
  fi
done

elan toolchain install "$TOOLCHAIN"

mapfile -t imp_targets < <(
  find "$REPO_ROOT/verso/PLBook/IMP" -maxdepth 1 -name '*.lean' -printf 'PLBook.IMP.%f\n' \
    | sed 's/\.lean$//' | sort
)

if (( ${#imp_targets[@]} > 0 )); then
  (cd "$REPO_ROOT/verso" && lake build "${imp_targets[@]}")
fi
