"""Compile chapter workbooks, allowing only the intended sorry warnings."""
import json
from pathlib import Path
import subprocess
import sys

VERSO = Path(__file__).resolve().parents[1] / "verso"


sys.path.insert(0, str(VERSO))
from study import BOOK_WORKBOOK_CHAPTERS


def main():
    for chapter in BOOK_WORKBOOK_CHAPTERS:
        starter = f"workbooks/chapter-{chapter:02}.lean"
        result = subprocess.run(
            ["lake", "env", "lean", "--json", starter],
            cwd=VERSO, stdout=subprocess.PIPE, text=True,
        )
        unexpected = False
        for line in result.stdout.splitlines():
            if not line.strip():
                continue
            diagnostic = json.loads(line)
            print(f"{starter}: {diagnostic['severity']}: {diagnostic['data']}")
            unexpected |= diagnostic["severity"] == "error" or (
                diagnostic["severity"] == "warning" and diagnostic.get("kind") != "hasSorry"
            )
        if result.returncode or unexpected:
            print(f"{starter}: Lean compilation or diagnostics check failed", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
