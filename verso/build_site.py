"""Build the English textbook and its navigation in site/html-multi."""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from editions import titles, update_pages
from korean_site import publish
from lean_sources import write_lean_sources
from study import finish_chapters

ROOT = Path(__file__).resolve().parent
LICENSE_URL = ("https://github.com/Maokami/programming-languages/blob/curriculum-v1.2/"
               "README.md#%EB%9D%BC%EC%9D%B4%EC%84%A0%EC%8A%A4")
LICENSE_NOTICE = {
    "en": "Text and figures: CC BY 4.0 · Code: Apache-2.0 · Third-party material keeps"
          " its own license. Contributions are accepted under the same terms.",
    "ko": "본문·그림: CC BY 4.0 · 코드: Apache-2.0 · 제3자 자료는 원래 라이선스를 따릅니다."
          " 정정과 기여도 같은 조건으로 받습니다.",
}
LICENSE_LINK = {"en": "License details", "ko": "라이선스 안내"}


def license_footer(language):
    return (f'<footer class="license-notice" lang="{language}"><p>{LICENSE_NOTICE[language]}'
            f' <a href="{LICENSE_URL}">{LICENSE_LINK[language]}</a></p></footer>')


def source_commit():
    try:
        commit = subprocess.check_output(
            ["git", "rev-parse", "--verify", "HEAD^{commit}"],
            cwd=ROOT, stderr=subprocess.DEVNULL, text=True,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        commit = ""
    if re.fullmatch(r"[0-9a-f]{40}", commit):
        return commit
    print("Warning: book source commit unavailable; recording unknown", file=sys.stderr)
    return "unknown"


def build():
    commit = source_commit()
    site = ROOT / "site"
    site.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "+PLBook"], cwd=ROOT, check=True)
    with TemporaryDirectory(dir=site) as work:
        out = Path(work)
        subprocess.run(["lake", "env", "lean", "--run", "Main.lean", "--output", str(out)],
                       cwd=ROOT, check=True)
        stage = out / "html-multi"
        for page in [stage / "index.html", *stage.glob("*/index.html")]:
            text = page.read_text().replace(', minimum-scale=1, maximum-scale=1', '')
            external = "https://cdn.jsdelivr.net/npm/marked@11.1.1/marked.min.js"
            if external in text:
                text = re.sub(r'<script src="' + re.escape(external) + r'"[^>]*>',
                                       '<script src="static/marked.min.js">', text)
            page.write_text(text)
        update_pages(stage)
        publish(stage, out)
        finish_chapters(stage, titles())
        write_lean_sources(stage)
        (stage / "release.json").write_text(
            json.dumps({"source_commit": commit}) + "\n", encoding="utf-8"
        )
        meta = f'<meta name="book-source-commit" content="{commit}">'
        for page in stage.rglob("*.html"):
            html = page.read_text(encoding="utf-8")
            if "</head>" in html:
                html = html.replace("</head>", f"{meta}</head>", 1)
            else:
                # Korean translation waiting pages omit the head tags.
                html = html.replace("<title>", f"{meta}<title>", 1)
            if "</main>" in html:
                language = "ko" if page.relative_to(stage).parts[0] == "ko" else "en"
                head, tail = html.rsplit("</main>", 1)
                html = head + license_footer(language) + "</main>" + tail
            page.write_text(html, encoding="utf-8")
        destination = site / "html-multi"
        if destination.exists():
            destination.rename(out / "previous")
        stage.rename(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=["en"], default="en")
    parser.parse_args()
    build()
