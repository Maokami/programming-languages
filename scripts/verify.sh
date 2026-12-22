#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -m unittest discover -s tests
node --test tests/reader-intake.test.mjs tests/historical-redirects.test.mjs
python3 verso/check_translation.py
python3 verso/translation.py
for asset in composer historical-redirects reader study study-math workbook korean-search lean-playground; do
  node --check "verso/static/$asset.js"
done
for module in workbook-drafts workbook-views; do
  node --check "verso/static/$module.mjs"
done
python3 scripts/check_workflow_locks.py
if [[ "${1:-}" == "--automation-only" ]]; then
  exit 0
fi
python3 verso/build_site.py
(
  cd verso
  for chapter in {07..12}; do
    lake env lean "workbooks/chapter-${chapter}.lean"
  done
)
python3 verso/check_study.py
python3 scripts/check_section_refs.py --html-root verso/site/html-multi
python3 verso/check_licenses.py
