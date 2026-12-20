"""Supply bounded, approved reader questions to the seminar agent."""
import json
import os
import re
from datetime import datetime, timedelta, timezone
from pathlib import Path

from reader_feedback import (
    LEGACY_URL,
    LOOKUP_ERRORS,
    REPO,
    REPO_URL,
    automation_author,
    pages,
)
from sync_open_notes import (
    MAX_EXCERPT_LENGTH,
    MAX_TITLE_LENGTH,
    approval_state,
    build_open_notes,
    clean_plain_text,
    fetch_open_feedback_issues,
    parse_timestamp,
    write_github_output,
)

MAX_QUESTIONS = 12
SOURCE_LINK = re.compile(r'(?:' + re.escape(REPO_URL) + '|' + re.escape(LEGACY_URL) + r')issues/([1-9][0-9]*)\b', re.IGNORECASE)
MARKUP = re.compile(r'!?\[([^\]\n]*)\]\([^\n]*?\)|<[^>]*>|(?:https?://|www\.)[^\s]+', re.IGNORECASE)


def plain_text(text, limit):
    return clean_plain_text(MARKUP.sub(lambda m: m[1] or '', text), limit)


def recent_question(issue, since):
    approved_at, _, _, _ = approval_state(issue)
    return any(date is not None and date >= since for date in (approved_at, parse_timestamp(issue.get('created_at'))))


def collect(since):
    issues = fetch_open_feedback_issues()
    if since is not None:
        issues = [issue for issue in issues if recent_question(issue, since)]
    notes = build_open_notes(issues)['notes']
    if not notes:
        return []
    previous = pages(f'repos/{REPO}/issues?state=all&labels=seminar%20agenda')
    covered = {int(number) for issue in previous
               if 'pull_request' not in issue and automation_author(issue)
               and (issue.get('title') or '').startswith('[Seminar brief] ')
               for number in SOURCE_LINK.findall(issue.get('body') or '')}
    return [{'url': note['url'], 'chapter': note['chapter'], 'edition': note['edition'], 'anchor': note['anchor'],
             'title': plain_text(note['title'], MAX_TITLE_LENGTH),
             'excerpt': plain_text(note['excerpt'], MAX_EXCERPT_LENGTH)}
            for note in notes if note['number'] not in covered][:MAX_QUESTIONS]


def main():
    since = None if os.environ.get('GITHUB_EVENT_NAME') == 'workflow_dispatch' else (
        datetime.now(timezone.utc) - timedelta(days=7))
    items = []
    try:
        items = collect(since)
        mode = 'brief' if items else 'noop'
    except LOOKUP_ERRORS as exc:
        mode = 'incomplete'
        print(f'::warning::Seminar intake lookup failed ({type(exc).__name__}). Check API access and availability.')
    write_github_output({'mode': mode, 'items': json.dumps(items, ensure_ascii=False)})
    if summary_path := os.environ.get('GITHUB_STEP_SUMMARY'):
        with Path(summary_path).open('a', encoding='utf-8') as summary:
            print(f'Seminar intake: `{mode}` · {len(items)} approved source(s)', file=summary)


if __name__ == '__main__':
    main()
