"""Collect open textbook feedback issues into a sanitized static-site open-notes snapshot.

Reader text is untrusted data. Only open `textbook feedback` issues that are not
pull requests, synthetic probes, spam/excluded labels, or already resolved by a
merged `change` review record are included. All text is plain-text sanitized here
and HTML-escaped again when rendered by Verso.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import time
import unicodedata
from urllib.error import URLError
from urllib.request import Request, urlopen

from reader_feedback import REPO, current_source_url, pages, resolve_contributor

ROOT = Path(__file__).resolve().parents[1]
REVIEWS_DIR = ROOT / 'feedback/reviews'
DEFAULT_OUTPUT = ROOT / 'feedback/open-notes.json'
FEEDBACK_LABEL = 'textbook feedback'
EXCLUDED_LABELS = frozenset({'invalid', 'wontfix', 'duplicate', 'spam', 'off-topic'})
MAX_TITLE_LENGTH = 120
MAX_EXCERPT_LENGTH = 240

ISSUE_URL = re.compile(r'^https://github\.com/' + re.escape(REPO) + r'/issues/([1-9][0-9]*)$')
ANCHOR_URL = re.compile(
    r'https://maokami\.github\.io/(?:programming-languages|pl-semantics-seminar)/'
    r'(ko/)?(?:chapter-(0[1-9]|[12][0-9]|3[0-8])/#(ch\2(?:-[a-z0-9]+)*)'
    r'|appendix-(a[1-7])/#(app-\4(?:-[a-z0-9]+)*))'
)
TITLE_PREFIX = re.compile(r'^\[(?:Session\s+\d{1,2}|Chapter\s+\d{1,2}|Appendix\s+A\.[1-7])\]\s*', re.I)
METADATA_LINE = re.compile(
    r'^(?:Session|Chapter|Edition|Revision|Passage|Book-Source-Commit|Kind|Credit):', re.I
)
HTML_COMMENT = re.compile(r'<!--.*?-->', re.S)
BOOK_URL_LINE = re.compile(r'^https://maokami\.github\.io/\S+$')
SYNTHETIC = re.compile(r'\[synthetic\]', re.I)


def clean_plain_text(raw, limit):
    if not isinstance(raw, str):
        return ''
    text = re.sub(r'[\r\n\t]+', ' ', raw)
    text = ''.join(ch for ch in text if unicodedata.category(ch) not in ('Cc', 'Cf'))
    text = re.sub(r'\s+', ' ', text).strip()
    if len(text) > limit:
        text = text[: max(1, limit - 1)].rstrip() + '…'
    return text


def extract_anchor(body):
    if not isinstance(body, str) or not body:
        return None
    matches = list(ANCHOR_URL.finditer(body))
    if not matches:
        return None
    # Prefer passage-level anchors (#chNN-...-p-... or #app-aK-...-p-...) over section-only links.
    chosen = next((m for m in matches if '-p-' in (m[3] or m[5])), matches[0])
    edition = 'ko' if chosen[1] else 'en'
    if chosen[2] is not None:
        return int(chosen[2]), edition, chosen[3]
    return chosen[4].upper(), edition, chosen[5]


def extract_excerpt(body):
    if not isinstance(body, str) or not body:
        return ''
    cleaned = HTML_COMMENT.sub('', body)
    kept = []
    for line in cleaned.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith('>') or METADATA_LINE.match(stripped) or BOOK_URL_LINE.match(stripped):
            continue
        kept.append(stripped)
    return clean_plain_text(' '.join(kept), MAX_EXCERPT_LENGTH)


REVIEW_TARGET = re.compile(
    r'(?:ko/)?(?:chapter-(0[1-9]|[12][0-9]|3[0-8])/#(ch[0-9]{2}(?:-[a-z0-9]+)*)'
    r'|appendix-(a[1-7])/#(app-a[1-7](?:-[a-z0-9]+)*))'
)


def review_index_state(reviews_directory=REVIEWS_DIR):
    resolved = set()
    aliases = {}
    directory = Path(reviews_directory)
    if not directory.is_dir():
        return resolved, aliases
    for path in sorted(directory.glob('*.json')):
        record = json.loads(path.read_text(encoding='utf-8'))
        if record.get('smoke_test'):
            continue
        if record.get('disposition') == 'change':
            url = current_source_url(record.get('source_url') or '')
            match = ISSUE_URL.fullmatch(url)
            if match:
                resolved.add(int(match[1]))
        target = REVIEW_TARGET.fullmatch(record.get('target') or '')
        if target:
            unit = int(target[1]) if target[1] is not None else target[3].upper()
            current_anchor = target[2] if target[1] is not None else target[4]
            for old in record.get('previous_anchors') or ():
                if isinstance(old, str):
                    aliases[(unit, old)] = current_anchor
    return resolved, aliases


def resolved_issue_numbers(reviews_directory=REVIEWS_DIR):
    return review_index_state(reviews_directory)[0]


def issue_labels(issue):
    return {(label.get('name') or '').strip().lower() for label in issue.get('labels', [])}


def build_open_notes(issues, *, reviews_directory=REVIEWS_DIR):
    resolved, aliases = review_index_state(reviews_directory)
    notes = []
    seen = set()
    for issue in issues:
        if 'pull_request' in issue or issue.get('state') != 'open':
            continue
        labels = issue_labels(issue)
        if FEEDBACK_LABEL not in labels or (labels & EXCLUDED_LABELS):
            continue
        raw_title = issue.get('title') or ''
        if SYNTHETIC.search(raw_title):
            continue
        number = issue.get('number')
        url = issue.get('html_url') or ''
        if not isinstance(number, int) or number <= 0 or number in resolved or number in seen:
            continue
        url_match = ISSUE_URL.fullmatch(url)
        if not url_match or int(url_match[1]) != number:
            continue
        located = extract_anchor(issue.get('body') or '')
        if located is None:
            continue
        chapter, edition, anchor = located
        anchor = aliases.get((chapter, anchor), anchor)
        title = clean_plain_text(TITLE_PREFIX.sub('', raw_title), MAX_TITLE_LENGTH)
        if not title:
            title = clean_plain_text(raw_title, MAX_TITLE_LENGTH)
        excerpt = extract_excerpt(issue.get('body') or '')
        notes.append({
            'number': number,
            'url': url,
            'chapter': chapter,
            'edition': edition,
            'anchor': anchor,
            'contributor': resolve_contributor(issue),
            'title': title,
            'excerpt': excerpt,
            'status': 'under_review',
        })
        seen.add(number)
    notes.sort(key=lambda n: (
        (1, int(n['chapter'][1:])) if isinstance(n['chapter'], str) else (0, n['chapter']),
        n['anchor'], n['number'],
    ))
    return {'schema_version': 1, 'notes': notes}


def event_qualifies(event_name, event):
    """Decide whether an Actions event can change the public open-notes snapshot."""
    if event_name == 'workflow_dispatch':
        return True
    if event_name != 'issues':
        return False
    issue = event.get('issue') or {}
    if 'pull_request' in issue:
        return False
    if SYNTHETIC.search(issue.get('title') or ''):
        return False
    action = event.get('action')
    labels = issue_labels(issue)
    if action in ('labeled', 'unlabeled'):
        changed = ((event.get('label') or {}).get('name') or '').strip().lower()
        return changed == FEEDBACK_LABEL or changed in EXCLUDED_LABELS or FEEDBACK_LABEL in labels
    if FEEDBACK_LABEL not in labels:
        return False
    if action in ('opened', 'closed', 'reopened', 'deleted', 'transferred'):
        return True
    if action == 'edited':
        return bool({'title', 'body'} & set((event.get('changes') or {}).keys()))
    return False


def fetch_published(url):
    request = Request(url, headers={'Cache-Control': 'no-cache', 'User-Agent': 'pl-open-notes-sync'})
    try:
        with urlopen(request, timeout=10) as response:
            if response.status != 200:
                return None
            return json.loads(response.read().decode('utf-8'))
    except (URLError, OSError, ValueError):
        return None


def collect_open_notes(*, reviews_directory=REVIEWS_DIR, attempts=3, sleep=time.sleep):
    last_error = None
    for attempt in range(1, max(1, attempts) + 1):
        try:
            issues = pages(f'repos/{REPO}/issues?state=open&labels=textbook%20feedback')
            return build_open_notes(issues, reviews_directory=reviews_directory)
        except (subprocess.CalledProcessError, RuntimeError, OSError) as exc:
            last_error = exc
            if attempt < attempts:
                sleep(2 * attempt)
    raise last_error


def write_github_output(values):
    output_path = os.environ.get('GITHUB_OUTPUT')
    if not output_path:
        return
    with open(output_path, 'a', encoding='utf-8') as out:
        for key, value in values.items():
            out.write(f'{key}={value}\n')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Write open-notes JSON to this path')
    parser.add_argument('--check-event', action='store_true',
                        help='Skip API collection when the GitHub event cannot affect open notes')
    parser.add_argument('--check-published', help='Compare against the published open-notes.json URL')
    parser.add_argument('--allow-api-failure', action='store_true',
                        help='Fall back to an empty open-notes snapshot on GitHub API failure so builds proceed')
    args = parser.parse_args(argv)

    if args.check_event:
        event_name = os.environ.get('GITHUB_EVENT_NAME', 'workflow_dispatch')
        event_path = os.environ.get('GITHUB_EVENT_PATH')
        event = json.loads(Path(event_path).read_text(encoding='utf-8')) if event_path else {}
        if not event_qualifies(event_name, event):
            write_github_output({'changed': 'false', 'eligible': 'false'})
            print(json.dumps({'eligible': False, 'changed': False}))
            return

    try:
        snapshot = collect_open_notes()
    except (subprocess.CalledProcessError, RuntimeError, OSError) as exc:
        if not args.allow_api_failure:
            raise
        print(f'::warning::Open reader notes collection failed ({exc}); continuing build with an empty notes list.')
        snapshot = {'schema_version': 1, 'notes': []}

    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(snapshot, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')

    changed = True
    if args.check_published:
        published = fetch_published(args.check_published)
        changed = published != snapshot
    write_github_output({'changed': str(changed).lower(), 'eligible': 'true', 'count': str(len(snapshot['notes']))})
    print(json.dumps({'eligible': True, 'changed': changed, 'count': len(snapshot['notes'])}))


if __name__ == '__main__':
    main()
