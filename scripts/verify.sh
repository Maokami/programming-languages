#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
TEXTBOOK_RS_BIN="${TEXTBOOK_RS:-$(command -v textbook-rs || true)}"
if [[ -z "$TEXTBOOK_RS_BIN" && -x "../textbook-template/tools/textbook-rs/target/release/textbook-rs" ]]; then
  TEXTBOOK_RS_BIN="../textbook-template/tools/textbook-rs/target/release/textbook-rs"
fi
python3 -IB .github/check_template_drift.py --strict
if [[ -n "$TEXTBOOK_RS_BIN" ]]; then
  "$TEXTBOOK_RS_BIN" check-drift --root . --strict
  "$TEXTBOOK_RS_BIN" check-translation --root .
fi
tsc --noEmit -p tsconfig.json
node ts/build.ts --check
python3 -m unittest discover -s tests
node --test tests/*.test.ts
python3 verso/check_translation.py
python3 verso/translation.py
for asset in composer historical-redirects reader ui-next term-popover study study-math workbook korean-search lean-playground; do
  node --check "verso/static/$asset.js"
done
for module in workbook-drafts workbook-views; do
  node --check "verso/static/$module.mjs"
done
node --check "reader-intake/worker.mjs"
python3 scripts/check_workflow_locks.py
if [[ "${1:-}" == "--automation-only" ]]; then
  exit 0
fi
python3 verso/build_site.py
python3 tests/check_directives.py
python3 scripts/check_book_workbooks.py
python3 verso/check_study.py
python3 scripts/check_section_refs.py --html-root verso/site/html-multi
if [[ -n "$TEXTBOOK_RS_BIN" ]]; then
  "$TEXTBOOK_RS_BIN" check-refs --root . --html-root verso/site/html-multi
fi
python3 verso/check_licenses.py
