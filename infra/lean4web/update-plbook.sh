#!/usr/bin/env bash
set -euo pipefail

# Sync all formalization Lean modules under verso/PLBook/ (IMP, Lambda, Category, etc.,
# excluding Verso manuscript chapters and translation folders) from Maokami/programming-languages
# into lean4web's Projects-PLBook/PLBook project and prebuild .olean artifacts safely via staging.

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

TOOLCHAIN_FILE="$PL_REPO_DIR/verso/lean-toolchain"
PLBOOK_SRC_DIR="$PL_REPO_DIR/verso/PLBook"
if [[ ! -f "$TOOLCHAIN_FILE" || ! -d "$PLBOOK_SRC_DIR" ]]; then
  echo "Missing verso/lean-toolchain or verso/PLBook in $PL_REPO_DIR" >&2
  exit 1
fi

# Discover all Lean formalization subdirectories under verso/PLBook (exclude Verso manuscript prose/translations).
mapfile -t module_files < <(
  python3 - "$PLBOOK_SRC_DIR" <<'PY'
import sys
from pathlib import Path

root = Path(sys.argv[1])
excluded_dirs = {"Translations", "Ko"}
part_order = {"IMP": 0, "Lambda": 1, "Category": 2}

subdirs = [
    d for d in root.iterdir()
    if d.is_dir() and d.name not in excluded_dirs and not d.name.startswith(".")
]
subdirs.sort(key=lambda d: (part_order.get(d.name, 99), d.name))

for subdir in subdirs:
    for path in sorted(subdir.rglob("*.lean")):
        if path.name.startswith(("Ch", "AppA")):
            continue
        print(path.relative_to(root).as_posix())
PY
)

if (( ${#module_files[@]} == 0 )); then
  echo "No formalization .lean files found under $PLBOOK_SRC_DIR" >&2
  exit 1
fi

mapfile -t watch_dirs < <(
  printf '%s\n' "${module_files[@]}" | awk -F/ '{print "verso/PLBook/" $1}' | sort -u
)

MANIFEST_SIG="$(
  python3 - "${module_files[@]}" <<'PY'
import hashlib, sys
mods = sys.argv[1:]
digest = hashlib.sha256("\n".join(mods).encode("utf-8")).hexdigest()[:16]
print(f"modules={len(mods)}:{digest}")
PY
)"

TARGET_DIR="$PROJECTS_DIR/$PROJECT_NAME"
STAMP_FILE="$TARGET_DIR/.plbook-source-sha"

if [[ "$FORCE_BUILD" != "true" && -f "$STAMP_FILE" ]]; then
  BUILT_SHA="$(sed -n '1p' "$STAMP_FILE" | tr -d '[:space:]')"
  BUILT_SIG="$(sed -n '2p' "$STAMP_FILE" | tr -d '[:space:]')"
  if [[ "$BUILT_SIG" == "$MANIFEST_SIG" ]] && (
    [[ "$BUILT_SHA" == "$CURR_SHA" ]] || (
      git -C "$PL_REPO_DIR" cat-file -e "$BUILT_SHA^{commit}" 2>/dev/null &&
      git -C "$PL_REPO_DIR" diff --quiet "$BUILT_SHA" "$CURR_SHA" -- verso/lean-toolchain "${watch_dirs[@]}"
    )
  ); then
    echo "PLBook Lean modules are already up to date ($CURR_SHA, $MANIFEST_SIG); skipping rebuild."
    exit 0
  fi
fi

TOOLCHAIN="$(tr -d '[:space:]' < "$TOOLCHAIN_FILE")"
elan toolchain install "$TOOLCHAIN"

# Keep staging outside PROJECTS_DIR (on the same filesystem) so lean4web's /api/projects
# never observes an incomplete staging folder while lake build is running.
mkdir -p "$PROJECTS_DIR"
STAGING_PARENT="$(dirname "$PROJECTS_DIR")"
STAGING_DIR="$(mktemp -d "$STAGING_PARENT/.${PROJECT_NAME}.staging.XXXXXX")"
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

for rel in "${module_files[@]}"; do
  dest="$STAGING_DIR/PLBook/$rel"
  mkdir -p "$(dirname "$dest")"
  cp "$PLBOOK_SRC_DIR/$rel" "$dest"
done

cat > "$STAGING_DIR/lakefile.toml" <<'EOF'
name = "PLBook"
defaultTargets = ["PLBook"]

[[lean_lib]]
name = "PLBook"
EOF

{
  for rel in "${module_files[@]}"; do
    mod="${rel%.lean}"
    mod="${mod//\//.}"
    printf 'import PLBook.%s\n' "$mod"
  done
} > "$STAGING_DIR/PLBook.lean"

cat > "$STAGING_DIR/leanweb-build.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
EOF
chmod +x "$STAGING_DIR/leanweb-build.sh"

echo "Building staged $PROJECT_NAME ($TOOLCHAIN, ${#module_files[@]} modules) at $CURR_SHA..."
(cd "$STAGING_DIR" && lake build)

# Generate leanweb-config.json only after lake build succeeds, aligned with lean/index.html Part grouping.
python3 - "$STAGING_DIR/leanweb-config.json" "${module_files[@]}" <<'PY'
import json
import sys
from pathlib import Path

out = Path(sys.argv[1])
files = sys.argv[2:]
part3_overrides = {"IMP/Fold.lean"}
group_order = {
    "Part 1 · IMP": 0,
    "Part 2 · Lambda": 1,
    "Part 3 · Logical Relations & Algebras": 2,
}
dir_labels = {
    "IMP": "Part 1 · IMP",
    "Lambda": "Part 2 · Lambda",
    "Category": "Part 3 · Logical Relations & Algebras",
}
entries = []
for rel in files:
    parts = Path(rel).with_suffix("").parts
    group = "Part 3 · Logical Relations & Algebras" if rel in part3_overrides else dir_labels.get(parts[0], parts[0])
    mod = ".".join(parts)
    entries.append((
        group_order.get(group, 99),
        rel,
        {
            "file": f"PLBook/{rel}",
            "name": f"{group} / {parts[-1]} (PLBook.{mod})",
        },
    ))
entries.sort(key=lambda item: (item[0], item[1]))
examples = [item[2] for item in entries]

config = {
    "name": "PLBook (_LeanVers_)",
    "default": True,
    "hidden": False,
    "sortOrder": 0,
    "examples": examples,
}
out.write_text(json.dumps(config, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
PY

printf '%s\n%s\n' "$CURR_SHA" "$MANIFEST_SIG" > "$STAGING_DIR/.plbook-source-sha"

# Swap staged build into place atomically only after lake build and config generation succeed.
if [[ -d "$TARGET_DIR" ]]; then
  BACKUP_DIR="${STAGING_PARENT}/.${PROJECT_NAME}.prev.$$"
  mv "$TARGET_DIR" "$BACKUP_DIR"
fi
mv "$STAGING_DIR" "$TARGET_DIR"
STAGING_DIR=""
if [[ -n "$BACKUP_DIR" && -d "$BACKUP_DIR" ]]; then
  rm -rf "$BACKUP_DIR"
  BACKUP_DIR=""
fi

echo "Updated $TARGET_DIR to $CURR_SHA ($MANIFEST_SIG; previous: $PREV_SHA)."
