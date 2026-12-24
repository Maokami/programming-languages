import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "verso"))

import reader_feedback
import sync_open_notes as notes_sync
import review_index


def sample_issue(number=156, *, approved_at="2026-12-17T01:00:00Z", approved_actor=None,
                 last_edited_at=None, renamed_at=None, timeline_events=None,
                 comments=None, stamp_hash="auto", stamp_at=None, stamp_actor=None, **overrides):
    marker = "<!-- reader-intake: " + ("a" * 43) + " -->"
    labels = overrides.pop("labels", None)
    if labels is None:
        labels = [{"name": "textbook feedback"}]
        if approved_at is not None:
            labels.append({"name": "reader note: public"})
    actor = approved_actor if approved_actor is not None else {
        "login": "github-actions", "__typename": "Bot",
    }
    events = list(timeline_events) if timeline_events is not None else []
    if timeline_events is None:
        if approved_at is not None:
            events.append({
                "__typename": "LabeledEvent",
                "createdAt": approved_at,
                "label": {"name": "reader note: public"},
                "actor": actor,
            })
        if renamed_at is not None:
            events.append({
                "__typename": "RenamedTitleEvent",
                "createdAt": renamed_at,
                "actor": {"login": "alice", "__typename": "User"},
            })
    body = overrides.pop("body", (
        "구체구문과 추상구문 그림을 보강하면 좋겠습니다.\n\n"
        "> 괄호를 포함해 우리가 적는 문자들이 구체 구문이다.\n\n"
        "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n\n"
        "Session: 01\n\nEdition: ko\n\nRevision: " + ("a" * 40) + "\n\n"
        "Kind: question\n\n" + marker
    ))
    title = overrides.pop("title", "[Session 01] 건의")
    if comments is None:
        issue_comments = []
        is_bot_actor = (actor.get("type", actor.get("__typename")) == "Bot"
                        or (actor.get("login") or "").endswith("[bot]"))
        if approved_at is not None and is_bot_actor and stamp_hash is not None:
            resolved_hash = reader_feedback.note_content_hash(title, body) if stamp_hash == "auto" else stamp_hash
            ts = stamp_at or approved_at
            s_actor = stamp_actor if stamp_actor is not None else {"login": "github-actions", "__typename": "Bot"}
            issue_comments.append({
                "databaseId": 9000 + number,
                "body": f"<!-- reader-note-approval: {resolved_hash} -->\n<!-- reader-note-run: 100 -->\nApproved.",
                "createdAt": ts,
                "updatedAt": ts,
                "author": s_actor,
            })
    else:
        issue_comments = list(comments)
    base = {
        "number": number,
        "state": "open",
        "title": title,
        "html_url": f"https://github.com/Maokami/programming-languages/issues/{number}",
        "user": {"login": "maokami-pl-reader-intake[bot]", "type": "Bot"},
        "labels": labels,
        "created_at": "2026-12-17T00:34:40Z",
        "last_edited_at": last_edited_at,
        "timeline_events": events,
        "comments": issue_comments,
        "body": body,
    }
    base.update(overrides)
    return base


class OpenNotesSyncTests(unittest.TestCase):
    def test_malformed_graphql_response_falls_back_for_pages_and_reports_incomplete_for_seminar(self):
        from functools import partial

        import seminar_intake

        malformed = (
            None,
            {'data': None},
            {'data': {'repository': {'issues': {'nodes': [], 'pageInfo': None}}}},
            {'data': {'repository': {'issues': {
                'nodes': [{'timelineItems': {'nodes': 42}}],
                'pageInfo': {'hasNextPage': False},
            }}}},
        )
        for response in malformed:
            with self.subTest(response=response), TemporaryDirectory() as tmp:
                dest = Path(tmp) / 'open-notes.json'
                output = Path(tmp) / 'output'
                collect = partial(notes_sync.collect_open_notes, sleep=lambda _: None)
                with patch.dict(notes_sync.os.environ, {'GITHUB_OUTPUT': str(output)}, clear=True), \
                        patch.object(notes_sync, 'api', return_value=response) as read, \
                        patch.object(notes_sync, 'collect_open_notes', collect):
                    notes_sync.main(['--output', str(dest), '--allow-api-failure'])
                    self.assertEqual(read.call_count, 3)
                    self.assertEqual(json.loads(dest.read_text()), {'schema_version': 1, 'notes': []})
                    seminar_intake.main()
                    self.assertIn('mode=incomplete', output.read_text().splitlines())


    def test_extracts_valid_open_issues_and_filters_spam_closed_synthetic_and_resolved(self):
        with TemporaryDirectory() as tmp:
            reviews = Path(tmp)
            # Issue #61 is already resolved with disposition=change in feedback/reviews.
            (reviews / ("1" * 64 + ".json")).write_text(json.dumps({
                "key": "1" * 64,
                "source_url": "https://github.com/Maokami/programming-languages/issues/61",
                "contributor": "@Maokami",
                "disposition": "change",
                "target": "ko/chapter-01/#ch01-s1-p-definition-1-1",
                "previous_anchors": ["ch01-s1-p-legacyalias1"],
            }), encoding="utf-8")
            # Issue #83 has disposition=no-change (still open -> still allowed if approved & open).
            (reviews / ("2" * 64 + ".json")).write_text(json.dumps({
                "key": "2" * 64,
                "source_url": "https://github.com/Maokami/programming-languages/issues/83",
                "contributor": "@Maokami",
                "disposition": "no-change",
                "target": "ko/chapter-01/#ch01-s1-p-definition-1-1",
            }), encoding="utf-8")

            marker = "<!-- reader-intake: " + ("b" * 43) + " -->"
            issues = [
                sample_issue(156),  # Approved anonymous web intake -> included
                sample_issue(157, title="[Session 01] 이름 있는 질문", body=(
                    "설명이 궁금합니다.\n\n"
                    "https://maokami.github.io/programming-languages/chapter-01/#ch01-s1-p-definition-1-1\n\n"
                    "Session: 01\n\nEdition: en\n\nRevision: " + ("a" * 40) + "\n\n"
                    "Kind: question\n\nCredit: 홍길동 (KAIST)\n\n" + marker
                )),
                sample_issue(158, title="[Session 01] GitHub 직접 질문",
                             user={"login": "alice", "type": "User"}),
                sample_issue(167, title="[Session 01] 옛 별칭 링크 질문", body=(
                    "옛 링크로 연 질문입니다.\n\n"
                    "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-legacyalias1\n"
                )),
                sample_issue(61, title="[Session 01] 이미 해결됨"),  # resolved change -> excluded
                sample_issue(159, labels=[{"name": "textbook feedback"}, {"name": "reader note: public"}, {"name": "invalid"}]),  # spam/invalid -> excluded
                sample_issue(160, labels=[{"name": "textbook feedback"}, {"name": "reader note: public"}, {"name": "wontfix"}]),  # excluded
                sample_issue(161, labels=[{"name": "textbook feedback"}, {"name": "reader note: public"}, {"name": "duplicate"}]),  # excluded
                sample_issue(162, title="[Session 01] [Synthetic] test"),  # synthetic -> excluded
                sample_issue(163, pull_request={}),  # PR -> excluded
                sample_issue(164, state="closed"),  # closed -> excluded
                sample_issue(165, body="No passage URL here"),  # no anchor -> excluded
                sample_issue(166, labels=[{"name": "reader note: public"}]),  # missing textbook feedback label -> excluded
                sample_issue(168, approved_at=None),  # missing reader note: public approval -> excluded
            ]
            result = notes_sync.build_open_notes(issues, reviews_directory=reviews)
            self.assertEqual(result["schema_version"], 1)
            by_num = {n["number"]: n for n in result["notes"]}
            self.assertEqual(sorted(by_num), [156, 157, 158, 167])
            self.assertEqual(by_num[167]["anchor"], "ch01-s1-p-definition-1-1")
            self.assertIsNone(by_num[156]["contributor"])
            self.assertEqual(by_num[156]["title"], "건의")
            self.assertIn("구체구문과 추상구문", by_num[156]["excerpt"])
            self.assertNotIn("Session: 01", by_num[156]["excerpt"])
            self.assertNotIn("> 괄호를", by_num[156]["excerpt"])
            self.assertEqual(by_num[157]["contributor"], "홍길동 (KAIST)")
            self.assertEqual(by_num[157]["edition"], "en")
            self.assertEqual(by_num[158]["contributor"], "@alice")
            # S3: build_open_notes emits valid issue created_at and drops invalid/fullwidth timestamps (F6).
            self.assertEqual(by_num[156]["created_at"], "2026-12-17T00:34:40Z")

    def test_created_at_validation_rejects_fullwidth_and_invalid_calendar_dates(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reviews = root / "reviews"
            reviews.mkdir()
            notes_path = root / "open-notes.json"
            bad_dates = [
                "２０２６-12-17T00:34:40Z",
                "2026-13-45T00:00:00Z",
                "2026-02-30T10:00:00Z",
                "2026-12-17T00:34:40",
                '2026-12-17T00:34:40Z" onclick="alert(1)',
            ]
            # Producer (sync_open_notes) rejects invalid created_at values.
            for idx, bad in enumerate(bad_dates, start=500):
                res = notes_sync.build_open_notes([sample_issue(idx, created_at=bad)], reviews_directory=reviews)
                self.assertEqual(len(res["notes"]), 1)
                self.assertNotIn("created_at", res["notes"][0], bad)

            # Consumer (review_index.load_open_notes) also strictly validates created_at (F6, M5).
            payload = {
                "schema_version": 1,
                "notes": [
                    {
                        "number": 600,
                        "url": "https://github.com/Maokami/programming-languages/issues/600",
                        "chapter": 1,
                        "edition": "ko",
                        "anchor": "ch01-s1-p-definition-1-1",
                        "contributor": "@alice",
                        "title": "Valid date",
                        "excerpt": "Body",
                        "created_at": "2026-12-17T00:34:40Z",
                        "status": "under_review",
                    },
                    *[
                        {
                            "number": 601 + i,
                            "url": f"https://github.com/Maokami/programming-languages/issues/{601 + i}",
                            "chapter": 1,
                            "edition": "ko",
                            "anchor": "ch01-s1-p-definition-1-1",
                            "contributor": "@alice",
                            "title": f"Bad date {i}",
                            "excerpt": "Body",
                            "created_at": bad,
                            "status": "under_review",
                        }
                        for i, bad in enumerate(bad_dates)
                    ],
                ],
            }
            notes_path.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
            loaded = {n["number"]: n for n in review_index.load_open_notes(notes_path, reviews_directory=reviews)}
            self.assertEqual(loaded[600]["created_at"], "2026-12-17T00:34:40Z")
            for i, bad in enumerate(bad_dates):
                self.assertNotIn("created_at", loaded[601 + i], bad)
            # S3: without created_at, item subtitle shows issue number without repeating status badge text.
            html_out = review_index.render_open_notes_block("ch01-s1-p-definition-1-1", [loaded[601]], ko=True)
            self.assertIn('<span class="reader-note-time">#601</span>', html_out)
            self.assertNotIn("검토 중 · #601", html_out)

    def test_approval_gate_rejects_unapproved_edited_and_untrusted_labels(self):
        with TemporaryDirectory() as tmp:
            reviews = Path(tmp)
            issues = [
                # Valid: edited BEFORE approval.
                sample_issue(201, last_edited_at="2026-12-17T00:50:00Z", renamed_at="2026-12-17T00:55:00Z",
                             approved_at="2026-12-17T01:00:00Z"),
                # Valid: edited then re-approved later (with fresh approval stamp at T=01:10).
                sample_issue(202, last_edited_at="2026-12-17T01:05:00Z", stamp_at="2026-12-17T01:10:00Z", timeline_events=[
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:00:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:10:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                ]),
                # Valid: approved by dedicated textbook app or maintainer User (maintainer needs no bot stamp).
                sample_issue(203, approved_actor={"login": "maokami-pl-textbook", "__typename": "Bot"}),
                sample_issue(204, approved_actor={"login": "Maokami", "__typename": "User"}, comments=[]),
                # Valid (F5): removed then freshly re-added by trusted bot with updated stamp.
                sample_issue(205, stamp_at="2026-12-17T01:15:00Z", timeline_events=[
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:00:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                    {"__typename": "UnlabeledEvent", "createdAt": "2026-12-17T01:05:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "Maokami", "__typename": "User"}},
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:15:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                ]),
                # Rejected: unapproved (no label).
                sample_issue(210, approved_at=None),
                # Rejected: body edited AFTER approval.
                sample_issue(211, approved_at="2026-12-17T01:00:00Z", last_edited_at="2026-12-17T01:00:01Z"),
                # Rejected: body edited at exact same second as approval (fail closed).
                sample_issue(212, approved_at="2026-12-17T01:00:00Z", last_edited_at="2026-12-17T01:00:00Z"),
                # Rejected: title renamed AFTER approval.
                sample_issue(213, approved_at="2026-12-17T01:00:00Z", renamed_at="2026-12-17T01:02:00Z"),
                # Rejected: intake bot cannot self-approve.
                sample_issue(214, approved_actor={"login": "maokami-pl-reader-intake", "__typename": "Bot"}),
                # Rejected: unknown bot or deleted/null actor cannot approve.
                sample_issue(215, approved_actor={"login": "other-bot", "__typename": "Bot"}),
                sample_issue(216, approved_actor={}),
                # Rejected: has label but no LabeledEvent in timeline (fail closed).
                sample_issue(217, timeline_events=[]),
                # Rejected: malformed or timezone-naive last_edited_at fails closed.
                sample_issue(218, last_edited_at="not-a-timestamp"),
                sample_issue(219, last_edited_at="2026-12-17T00:00:00"),
                # Rejected: malformed RenamedTitleEvent timestamp fails closed.
                sample_issue(220, timeline_events=[
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:00:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                    {"__typename": "RenamedTitleEvent", "createdAt": "bad-date"},
                ]),
                # Rejected (M2): bot label without revision-bound approval stamp.
                sample_issue(221, stamp_hash=None),
                # Rejected (M2): bot label with mismatched content hash stamp.
                sample_issue(222, stamp_hash="0" * 64),
                # Rejected (M2): forged approval stamp authored by a human user.
                sample_issue(223, stamp_actor={"login": "attacker", "__typename": "User"}),
                # Rejected (F5): trusted label (T1) -> UnlabeledEvent (T2) -> untrusted re-add (T3).
                sample_issue(224, timeline_events=[
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:00:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                    {"__typename": "UnlabeledEvent", "createdAt": "2026-12-17T01:05:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "Maokami", "__typename": "User"}},
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:10:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "maokami-pl-reader-intake", "__typename": "Bot"}},
                ]),
            ]
            result = notes_sync.build_open_notes(issues, reviews_directory=reviews)
            self.assertEqual([n["number"] for n in result["notes"]], [201, 202, 203, 204, 205])
            # Stale approvals (edited, unstamped, mismatched, or invalidated by UnlabeledEvent) are flagged for revocation.
            stale = notes_sync.stale_approved_issues(issues)
            self.assertEqual(stale, [211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224])

    def test_event_qualification_covers_approval_labels_edits_and_reader_feedback_run(self):
        bot = {"login": "maokami-pl-reader-intake[bot]", "type": "Bot"}
        approved_issue = sample_issue(156)
        unapproved_issue = sample_issue(156, approved_at=None)
        self.assertTrue(notes_sync.event_qualifies("workflow_dispatch", {}))
        # Unapproved newly opened or edited issues cannot change public open notes.
        self.assertFalse(notes_sync.event_qualifies("issues", {"action": "opened", "sender": bot, "issue": unapproved_issue}))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "edited", "issue": unapproved_issue, "changes": {"body": {"from": "old"}},
        }))
        # Approved issues qualify on lifecycle changes and title/body edits.
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "opened", "sender": bot, "issue": approved_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "closed", "issue": approved_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "reopened", "issue": approved_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "deleted", "issue": approved_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "transferred", "issue": approved_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "edited", "issue": approved_issue, "changes": {"body": {"from": "old"}},
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "edited", "issue": approved_issue, "changes": {"milestone": {}},
        }))
        # Adding/removing the public approval label or excluded/feedback labels on approved issues qualifies.
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "labeled", "issue": approved_issue, "label": {"name": "reader note: public"},
        }))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "unlabeled", "issue": unapproved_issue, "label": {"name": "reader note: public"},
        }))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "unlabeled", "issue": dict(approved_issue, labels=[{"name": "reader note: public"}]),
            "label": {"name": "textbook feedback"},
        }))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "labeled", "issue": approved_issue, "label": {"name": "invalid"},
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "labeled", "issue": unapproved_issue, "label": {"name": "textbook feedback"},
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "opened", "issue": dict(approved_issue, labels=[]),
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "opened", "issue": dict(approved_issue, pull_request={}),
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "opened", "issue": dict(approved_issue, title="[Session 01] [Synthetic] probe"),
        }))
        # Completed Continuous reader feedback workflow_run on main wakes sync (handles GITHUB_TOKEN labeling).
        good_run = {
            "workflow_run": {
                "path": ".github/workflows/reader-feedback.lock.yml",
                "head_branch": "main",
                "head_repository": {"full_name": notes_sync.REPO},
                "conclusion": "success",
            }
        }
        self.assertTrue(notes_sync.event_qualifies("workflow_run", good_run))
        for field, bad_val in (
            ("path", ".github/workflows/pages.yml"),
            ("head_branch", "topic"),
            ("head_repository", {"full_name": "other/fork"}),
            ("conclusion", "failure"),
        ):
            bad_run = {"workflow_run": dict(good_run["workflow_run"], **{field: bad_val})}
            self.assertFalse(notes_sync.event_qualifies("workflow_run", bad_run), f"should reject {field}={bad_val}")

    def test_synthetic_issues_qualify_for_withdrawal(self):
        synthetic_issue = sample_issue(title="[Session 01] [Synthetic] probe")
        for action in ("closed", "deleted", "transferred"):
            with self.subTest(action=action):
                self.assertTrue(notes_sync.event_qualifies("issues", {
                    "action": action, "issue": synthetic_issue,
                }))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "unlabeled",
            "issue": dict(synthetic_issue, labels=[{"name": "textbook feedback"}]),
            "label": {"name": "reader note: public"},
        }))

        for action in ("opened", "reopened", "labeled"):
            with self.subTest(action=action):
                self.assertFalse(notes_sync.event_qualifies("issues", {
                    "action": action, "issue": synthetic_issue,
                    "label": {"name": "reader note: public"},
                }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "edited", "issue": synthetic_issue, "changes": {"milestone": {}},
        }))

    def test_cli_detects_withdrawal_after_synthetic_title_edit(self):
        original = sample_issue()
        renamed = sample_issue(title="[Synthetic] " + original["title"])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            event_file = root / "event.json"
            out_file = root / "github_output.txt"
            published = notes_sync.build_open_notes([original], reviews_directory=root)
            self.assertEqual([note["number"] for note in published["notes"]], [original["number"]])
            self.assertTrue(notes_sync.approval_valid(renamed))
            computed = notes_sync.build_open_notes([renamed], reviews_directory=root)
            self.assertEqual(computed["notes"], [])

            for title_change in ({"from": original["title"]}, {}):
                with self.subTest(title_change=title_change):
                    event_file.write_text(json.dumps({
                        "action": "edited", "issue": renamed, "changes": {"title": title_change},
                    }), encoding="utf-8")
                    out_file.write_text("", encoding="utf-8")
                    with patch.dict(notes_sync.os.environ, {
                        "GITHUB_EVENT_NAME": "issues",
                        "GITHUB_EVENT_PATH": str(event_file),
                        "GITHUB_OUTPUT": str(out_file),
                    }), patch.object(notes_sync, "collect_open_notes", return_value=computed), \
                            patch.object(notes_sync, "fetch_published", return_value=published):
                        notes_sync.main(["--check-event", "--check-published", "https://example.invalid/open-notes.json"])
                    outputs = dict(line.split("=", 1) for line in out_file.read_text(encoding="utf-8").splitlines())
                    self.assertEqual(outputs, {"eligible": "true", "changed": "true", "count": "0"})

    def test_rendering_escapes_html_defaults_collapsed_and_hides_when_resolved(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reviews = root / "reviews"
            reviews.mkdir()
            notes_path = root / "open-notes.json"
            payload = {
                "schema_version": 1,
                "notes": [
                    {
                        "number": 156,
                        "url": "https://github.com/Maokami/programming-languages/issues/156",
                        "chapter": 1,
                        "edition": "ko",
                        "anchor": "ch01-s1-p-definition-1-1",
                        "contributor": None,
                        "title": '<script>alert("xss")</script> 질문',
                        "excerpt": '본문에 <img src=x onerror=alert(1)> 가 있나요?',
                        "created_at": "2026-12-17T00:34:40Z",
                        "status": "under_review",
                    },
                    {
                        "number": 159,
                        "url": "https://github.com/Maokami/programming-languages/issues/159",
                        "chapter": 1,
                        "edition": "ko",
                        "anchor": "ch01-s1-p-definition-1-1",
                        "contributor": "홍길동 (KAIST)",
                        "title": "같은 문단의 두 번째 질문",
                        "excerpt": "연산자 우선순위 예시도 추가할 수 있을까요?",
                        "status": "under_review",
                    },
                    {
                        "number": 157,
                        "url": "https://github.com/Maokami/programming-languages/issues/157",
                        "chapter": 1,
                        "edition": "en",
                        "anchor": "ch01-s1-p-movedhash1234",
                        "contributor": "@alice",
                        "title": "Moved paragraph note",
                        "excerpt": "Falls back to section heading safely.",
                        "status": "under_review",
                    },
                ],
            }
            notes_path.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
            page = (
                '<!doctype html><html lang="ko"><body><main><section>'
                '<h2 id="ch01-s1">1.1. 문법</h2>'
                '<p id="ch01-s1-p-definition-1-1" data-passage>정의 1.1 본문</p>'
                '</section></main></body></html>'
            )

            ko_rendered = review_index.chapter_open_notes(
                page, 1, ko=True, notes_path=notes_path, discussions_path=notes_path.with_name("discussions.json"),
                reviews_directory=reviews
            )
            en_rendered = review_index.chapter_open_notes(
                page, 1, ko=False, notes_path=notes_path, discussions_path=notes_path.with_name("discussions.json"),
                reviews_directory=reviews
            )

            # F2 + S4: wrapper uses <div> (no duplicate <aside> landmarks) and server HTML
            # renders the card open without `hidden` so readers without JS can read every note
            # and original link; reader.js collapses cards on startup.
            self.assertIn(
                '<div class="reader-notes" data-notes-for="ch01-s1-p-definition-1-1" data-note-count="2">',
                ko_rendered,
            )
            self.assertNotIn('<aside class="reader-notes"', ko_rendered)
            self.assertIn('class="reader-note-marker" hidden', ko_rendered)
            self.assertIn('aria-expanded="true"', ko_rendered)
            self.assertIn('aria-controls="reader-note-card-ch01-s1-p-definition-1-1"', ko_rendered)
            self.assertIn(
                'id="reader-note-card-ch01-s1-p-definition-1-1" role="region" aria-label="독자 질문 목록">',
                ko_rendered,
            )
            self.assertNotIn(' hidden>', ko_rendered)
            self.assertIn('class="reader-note-close"', ko_rendered)
            # Multiple questions on the same paragraph show count badge and list both items.
            self.assertIn('<span class="reader-note-count" aria-hidden="true">2</span>', ko_rendered)
            self.assertIn('data-issue="156"', ko_rendered)
            self.assertIn('data-issue="159"', ko_rendered)
            self.assertIn("홍길동 (KAIST)", ko_rendered)
            # Optional created_at renders a semantic <time> element.
            self.assertIn('<time class="reader-note-time" datetime="2026-12-17T00:34:40Z">', ko_rendered)
            # Status badge, contributor, and link present in both KO and EN.
            self.assertIn("검토 중", ko_rendered)
            self.assertIn("익명 독자", ko_rendered)
            self.assertIn("원 글 보기 (#156)", ko_rendered)
            self.assertIn("Under review", en_rendered)
            self.assertIn("Anonymous reader", en_rendered)
            self.assertIn("View original (#156)", en_rendered)
            # Strict HTML escaping prevents XSS.
            self.assertNotIn("<script>", ko_rendered)
            self.assertNotIn("<img ", ko_rendered)
            self.assertIn("&lt;script&gt;", ko_rendered)
            self.assertIn("&lt;img src=x onerror=alert(1)&gt;", ko_rendered)
            # Missing paragraph anchor falls back gracefully to section heading #ch01-s1.
            self.assertIn('data-notes-for="ch01-s1" data-note-count="1"', ko_rendered)
            self.assertIn("@alice", ko_rendered)

            # Once issue #156 is recorded as disposition=change, its open note disappears
            # while #159 on the same paragraph remains with count=1!
            (reviews / ("a" * 64 + ".json")).write_text(json.dumps({
                "key": "a" * 64,
                "source_url": "https://github.com/Maokami/programming-languages/issues/156",
                "contributor": None,
                "disposition": "change",
                "target": "ko/chapter-01/#ch01-s1-p-definition-1-1",
            }), encoding="utf-8")
            after_fix = review_index.chapter_open_notes(
                page, 1, ko=True, notes_path=notes_path, discussions_path=notes_path.with_name("discussions.json"),
                reviews_directory=reviews
            )
            self.assertNotIn('data-issue="156"', after_fix)
            self.assertIn('data-notes-for="ch01-s1-p-definition-1-1" data-note-count="1"', after_fix)
            self.assertIn('data-issue="159"', after_fix)
            self.assertIn('data-issue="157"', after_fix)

    def test_side_note_assets_provide_accessibility_escape_and_print_hiding(self):
        css = (ROOT / "verso/static/reader.css").read_text(encoding="utf-8")
        js = (ROOT / "verso/static/reader.js").read_text(encoding="utf-8")
        build_py = (ROOT / "verso/build_site.py").read_text(encoding="utf-8")
        self.assertIn(".reader-note-marker", css)
        self.assertIn(".reader-note-card", css)
        self.assertIn(".reader-notes.is-side", css)
        self.assertIn(".reader-note-card[hidden]", css)
        self.assertIn("document.documentElement.classList.add('js')", build_py)
        self.assertIn("outline-color: var(--textbook-link)", css)
        self.assertIn("@media print", css)
        self.assertIn(".reader-notes", css.split("@media print")[-1])
        self.assertIn("reader-note-marker", js)
        self.assertIn("dialog[open]", js)
        self.assertIn("defaultPrevented", js)
        self.assertIn("aria-expanded", js)
        self.assertIn("Escape", js)

    def test_cli_skips_ineligible_event_and_diffs_published_snapshot(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            event_file = root / "event.json"
            out_file = root / "github_output.txt"
            snapshot_file = root / "open-notes.json"

            # Ineligible event exits without calling GitHub API.
            event_file.write_text(json.dumps({
                "action": "opened", "issue": {"number": 1, "labels": [], "title": "Other"},
            }), encoding="utf-8")
            with patch.dict(notes_sync.os.environ, {
                "GITHUB_EVENT_NAME": "issues",
                "GITHUB_EVENT_PATH": str(event_file),
                "GITHUB_OUTPUT": str(out_file),
            }), patch.object(notes_sync, "collect_open_notes") as collect:
                notes_sync.main(["--check-event"])
                collect.assert_not_called()
            self.assertIn("changed=false", out_file.read_text(encoding="utf-8"))

            # Eligible event with identical published snapshot reports changed=false.
            computed = {"schema_version": 1, "notes": []}
            out_file.write_text("", encoding="utf-8")
            with patch.dict(notes_sync.os.environ, {
                "GITHUB_EVENT_NAME": "workflow_dispatch",
                "GITHUB_EVENT_PATH": "",
                "GITHUB_OUTPUT": str(out_file),
            }), patch.object(notes_sync, "collect_open_notes", return_value=computed), \
                    patch.object(notes_sync, "fetch_published", return_value=computed):
                notes_sync.main(["--check-event", "--check-published", "https://example.invalid/open-notes.json",
                                 "--output", str(snapshot_file)])
            self.assertIn("changed=false", out_file.read_text(encoding="utf-8"))
            self.assertEqual(json.loads(snapshot_file.read_text(encoding="utf-8")), computed)

            # Different published snapshot (e.g. 404 -> None) reports changed=true.
            out_file.write_text("", encoding="utf-8")
            with patch.dict(notes_sync.os.environ, {
                "GITHUB_EVENT_NAME": "workflow_dispatch",
                "GITHUB_EVENT_PATH": "",
                "GITHUB_OUTPUT": str(out_file),
            }), patch.object(notes_sync, "collect_open_notes", return_value=computed), \
                    patch.object(notes_sync, "fetch_published", return_value=None):
                notes_sync.main(["--check-event", "--check-published", "https://example.invalid/open-notes.json"])
            self.assertIn("changed=true", out_file.read_text(encoding="utf-8"))

    def test_closed_issue_lookup_failure_is_not_an_empty_resolution_snapshot(self):
        with patch.object(notes_sync, 'fetch_open_feedback_issues', return_value=[sample_issue(1)]), \
                patch.object(notes_sync, 'fetch_feedback_issues', side_effect=RuntimeError('closed lookup')) as fetch:
            with self.assertRaisesRegex(RuntimeError, 'closed lookup'):
                notes_sync.collect_open_notes(attempts=2, sleep=lambda _: None, include_resolved=True)
        self.assertEqual(fetch.call_count, 2)

    def test_api_retries_and_allow_api_failure_degrades_gracefully(self):
        import subprocess
        with TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "open-notes.json"
            err = subprocess.CalledProcessError(1, ["gh", "api"], stderr="HTTP 502")
            # Retries transient failures and succeeds on the third attempt.
            with patch.object(notes_sync, "fetch_open_feedback_issues", side_effect=[err, err, []]) as fetch_mock:
                result = notes_sync.collect_open_notes(attempts=3, sleep=lambda _: None)
            self.assertEqual(result, {"schema_version": 1, "notes": []})
            self.assertEqual(fetch_mock.call_count, 3)

            # With --allow-api-failure, persistent failure (including malformed JSON ValueError and KeyError)
            # falls back to empty snapshot instead of failing build (F4).
            for exc in (err, ValueError("malformed json"), KeyError("repository")):
                with self.subTest(exc=type(exc).__name__), patch.dict(notes_sync.os.environ, {}, clear=True):
                    with patch.object(notes_sync, "collect_open_notes", side_effect=exc):
                        notes_sync.main(["--output", str(out_path), "--allow-api-failure"])
                    self.assertEqual(json.loads(out_path.read_text(encoding="utf-8")), {"schema_version": 1, "notes": []})
                    with patch.object(notes_sync, "collect_open_notes", side_effect=exc), \
                            self.assertRaises(type(exc)):
                        notes_sync.main(["--output", str(out_path)])

    def test_m2_and_f2_workflow_run_reconcile_binds_revision_hash_run_start_and_scope(self):
        import subprocess
        # Scenario: Continuous reader feedback run 999 starts at 10:00:00Z, collects intake at 10:00:10Z.
        clean_body = (
            "정의 1.1의 전제가 궁금합니다.\n\n"
            "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n"
        )
        spam_body = (
            "BUY CHEAP CRYPTO NOW\n\n"
            "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n"
        )
        h400 = reader_feedback.note_content_hash("[Session 01] 정상 질문", clean_body)
        h401 = reader_feedback.note_content_hash("[Session 01] 수정 전 질문", clean_body)
        h402 = reader_feedback.note_content_hash("[Session 01] 되돌린 질문", clean_body)

        # #400: valid — edited BEFORE run start, matches intake hash, labeled by run 999 -> gets stamped & published!
        i400 = sample_issue(
            400, title="[Session 01] 정상 질문", body=clean_body,
            last_edited_at="2026-12-17T09:55:00Z", approved_at="2026-12-17T10:05:00Z", stamp_hash=None,
        )
        # #401 (M2 attack): edited AFTER intake snapshot and BEFORE label (10:02 < 10:05) -> hash differs -> REJECTED & revoked!
        i401 = sample_issue(
            401, title="[Session 01] 수정 전 질문", body=spam_body,
            last_edited_at="2026-12-17T10:02:00Z", approved_at="2026-12-17T10:05:00Z", stamp_hash=None,
        )
        # #402 (M2 oracle): edited AFTER run_started_at (10:02 >= 10:00) even if content matches H402 -> REJECTED & revoked!
        i402 = sample_issue(
            402, title="[Session 01] 되돌린 질문", body=clean_body,
            last_edited_at="2026-12-17T10:02:00Z", approved_at="2026-12-17T10:05:00Z", stamp_hash=None,
        )
        # #403 (M2 hash-only oracle): even with null last_edited_at (e.g. clock skew), hash mismatch -> REJECTED & revoked!
        i403 = sample_issue(
            403, title="[Session 01] 해시 불일치 질문", body=spam_body,
            last_edited_at=None, approved_at="2026-12-17T10:05:00Z", stamp_hash=None,
        )
        # #405 (F2 prompt-injection attack): AI labeled an issue NOT in run 999's intake snapshot -> REJECTED & revoked!
        i405 = sample_issue(
            405, title="[Session 01] 범위 밖 스팸", body=spam_body,
            approved_at="2026-12-17T10:05:00Z", stamp_hash=None,
        )
        intake_snapshot = {
            "run_id": "999",
            "collected_at": "2026-12-17T10:00:10Z",
            "items": [
                {"kind": "issue", "number": 400, "note_hash": h400},
                {"kind": "issue", "number": 401, "note_hash": h401},
                {"kind": "issue", "number": 402, "note_hash": h402},
                {"kind": "issue", "number": 403, "note_hash": h401},
            ],
        }
        wf_event = {
            "workflow_run": {
                "id": 999,
                "path": ".github/workflows/reader-feedback.lock.yml",
                "head_branch": "main",
                "head_repository": {"full_name": notes_sync.REPO},
                "conclusion": "success",
                "run_started_at": "2026-12-17T10:00:00Z",
            }
        }
        stamped = []
        revoked = []

        def fake_api(path, payload=None, **kwargs):
            if "/runs?" in path:
                return {"workflow_runs": []}
            if path.endswith("/comments") and payload is not None:
                stamped.append((path, payload["body"]))
                return {
                    "id": 77001,
                    "body": payload["body"],
                    "created_at": "2026-12-17T10:06:00Z",
                    "updated_at": "2026-12-17T10:06:00Z",
                }
            raise AssertionError(f"Unexpected api call: {path}")

        def fake_run(cmd, **kwargs):
            if cmd[:2] == ["gh", "api"] and "--method" in cmd and "DELETE" in cmd:
                revoked.append(cmd[2])
                return subprocess.CompletedProcess(cmd, 0, "", "")
            raise AssertionError(f"Unexpected subprocess call: {cmd}")

        # An unrelated no-op completion arrived before the matching run could stamp.
        with TemporaryDirectory() as tmp, \
                patch.object(notes_sync, "fetch_open_feedback_issues", return_value=[i400]), \
                patch.object(notes_sync, "datetime", wraps=notes_sync.datetime) as clock, \
                patch.object(notes_sync, "api", side_effect=fake_api), \
                patch.object(notes_sync, "revoke_public_note_label") as revoke:
            clock.now.return_value = notes_sync.parse_timestamp("2026-12-17T10:06:00Z")
            pending = notes_sync.collect_open_notes(reviews_directory=Path(tmp), revoke_stale=True)
            self.assertEqual(pending["notes"], [])
            revoke.assert_not_called()
            # A post-label edit invalidates immediately even within the grace period.
            with patch.object(notes_sync, "fetch_open_feedback_issues", return_value=[
                dict(i400, last_edited_at="2026-12-17T10:05:30Z"),
            ]):
                edited = notes_sync.collect_open_notes(reviews_directory=Path(tmp), revoke_stale=True)
                self.assertEqual(edited["notes"], [])
                revoke.assert_called_once_with(400)
            revoke.reset_mock()
            clock.now.return_value = notes_sync.parse_timestamp("2026-12-17T10:35:00Z")
            notes_sync.collect_open_notes(reviews_directory=Path(tmp), revoke_stale=True)
            revoke.assert_called_once_with(400)

        with TemporaryDirectory() as tmp, \
                patch.object(notes_sync, "fetch_open_feedback_issues", return_value=[i400, i401, i402, i403, i405]), \
                patch.object(notes_sync, "api", side_effect=fake_api), \
                patch.object(notes_sync.subprocess, "run", side_effect=fake_run):
            result = notes_sync.collect_open_notes(
                reviews_directory=Path(tmp),
                revoke_stale=True,
                workflow_run=wf_event["workflow_run"],
                intake_snapshot=intake_snapshot,
            )

        self.assertEqual([n["number"] for n in result["notes"]], [400])
        self.assertEqual(len(stamped), 1)
        self.assertEqual(stamped[0][0], f"repos/{notes_sync.REPO}/issues/400/comments")
        self.assertIn(f"<!-- reader-note-approval: {h400} -->", stamped[0][1])
        self.assertIn("<!-- reader-note-run: 999 -->", stamped[0][1])
        self.assertFalse(notes_sync.approval_valid(dict(i400, title="Edited after the stamp")))
        # All 4 unsafe issues (#401, #402, #403 hash-only, #405 out of scope) had labels revoked.
        self.assertEqual(sorted(revoked), [
            f"repos/{notes_sync.REPO}/issues/401/labels/reader%20note%3A%20public",
            f"repos/{notes_sync.REPO}/issues/402/labels/reader%20note%3A%20public",
            f"repos/{notes_sync.REPO}/issues/403/labels/reader%20note%3A%20public",
            f"repos/{notes_sync.REPO}/issues/405/labels/reader%20note%3A%20public",
        ])

        # When the matching completion is absent, an unrelated sync can still
        # find the approved run, without treating a fork's matching hash as proof.
        pending_issue = dict(i400, comments=[])
        trusted_run = dict(wf_event["workflow_run"], updated_at="2026-12-17T10:05:30Z")
        fork_run = dict(trusted_run, id=998, head_repository={"full_name": "reader/fork"})
        earlier_run = dict(trusted_run, id=997, updated_at="2026-12-17T10:04:30Z")
        stamped.clear()
        with TemporaryDirectory() as tmp, \
                patch.object(notes_sync, "fetch_open_feedback_issues", return_value=[pending_issue]), \
                patch.object(notes_sync, "datetime", wraps=notes_sync.datetime) as clock, \
                patch.object(notes_sync, "api", side_effect=lambda path, payload=None, **kwargs:
                             {"workflow_runs": [fork_run, earlier_run, trusted_run]}
                             if "/runs?" in path else fake_api(path, payload)), \
                patch.object(notes_sync.subprocess, "run") as download, \
                patch.object(notes_sync, "revoke_public_note_label") as revoke:
            # Scheduled delivery can also be late enough to miss the grace period.
            clock.now.return_value = notes_sync.parse_timestamp("2026-12-17T11:00:00Z")
            tmp_path = Path(tmp)
            event_file, output_file = tmp_path / "event.json", tmp_path / "notes.json"
            opened = {"action": "opened", "issue": {"title": "New question", "labels": []}}
            self.assertFalse(notes_sync.event_qualifies("issues", opened))
            event_file.write_text(json.dumps(opened))

            def write_intake(command, **kwargs):
                self.assertEqual(command[:4], ["gh", "run", "download", "999"])
                (Path(command[-1]) / "reader-feedback-intake.json").write_text(json.dumps(intake_snapshot))

            download.side_effect = write_intake
            with patch.dict(notes_sync.os.environ, {"GITHUB_EVENT_NAME": "issues",
                            "GITHUB_EVENT_PATH": str(event_file), "GITHUB_OUTPUT": str(tmp_path / "output")}):
                notes_sync.main(["--check-event", "--revoke-stale-labels", "--output", str(output_file)])
            result = json.loads(output_file.read_text())
            self.assertEqual([n["number"] for n in result["notes"]], [400])
            self.assertEqual(len(stamped), 1)
            revoke.assert_not_called()

        # Mismatched run_id in intake snapshot fails closed (stamps nothing and revokes unstamped bot labels).
        i400_fresh = sample_issue(
            400, title="[Session 01] 정상 질문", body=clean_body,
            last_edited_at="2026-12-17T09:55:00Z", approved_at="2026-12-17T10:05:00Z", stamp_hash=None,
        )
        stamped.clear()
        revoked.clear()
        with TemporaryDirectory() as tmp, \
                patch.object(notes_sync, "fetch_open_feedback_issues", return_value=[i400_fresh]), \
                patch.object(notes_sync, "api", side_effect=fake_api), \
                patch.object(notes_sync.subprocess, "run", side_effect=fake_run):
            result_bad_run = notes_sync.collect_open_notes(
                reviews_directory=Path(tmp),
                revoke_stale=True,
                workflow_run=wf_event["workflow_run"],
                intake_snapshot=dict(intake_snapshot, run_id="888"),
            )
        self.assertEqual(result_bad_run["notes"], [])
        self.assertEqual(stamped, [])
        self.assertEqual(revoked, [f"repos/{notes_sync.REPO}/issues/400/labels/reader%20note%3A%20public"])

        # Re-approval updates existing bot stamp comment in place via PATCH, and CLI loads --intake-snapshot.
        i400_re = sample_issue(
            400, title="[Session 01] 정상 질문", body=clean_body,
            last_edited_at="2026-12-17T09:55:00Z", approved_at="2026-12-17T10:05:00Z",
            stamp_hash="0" * 64, stamp_at="2026-12-17T09:00:00Z",
        )
        patched = []

        def fake_patch_run(cmd, **kwargs):
            if "--method" in cmd and "PATCH" in cmd:
                patched.append((cmd[2], json.loads(kwargs["input"])["body"]))
                return subprocess.CompletedProcess(
                    cmd, 0,
                    json.dumps({"id": 9400, "updated_at": "2026-12-17T10:06:00Z"}),
                    "",
                )
            raise AssertionError(f"Unexpected subprocess call: {cmd}")

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            event_file = root / "event.json"
            intake_file = root / "intake.json"
            out_file = root / "output.txt"
            snap_out = root / "open-notes.json"
            event_file.write_text(json.dumps(wf_event), encoding="utf-8")
            intake_file.write_text(json.dumps(intake_snapshot), encoding="utf-8")
            with patch.dict(notes_sync.os.environ, {
                "GITHUB_EVENT_NAME": "workflow_run",
                "GITHUB_EVENT_PATH": str(event_file),
                "GITHUB_OUTPUT": str(out_file),
            }), patch.object(notes_sync, "fetch_open_feedback_issues", return_value=[i400_re]), \
                    patch.object(notes_sync.subprocess, "run", side_effect=fake_patch_run):
                notes_sync.main([
                    "--check-event", "--revoke-stale-labels",
                    "--intake-snapshot", str(intake_file),
                    "--output", str(snap_out),
                ])
            self.assertEqual(len(patched), 1)
            self.assertEqual(patched[0][0], f"repos/{notes_sync.REPO}/issues/comments/9400")
            self.assertIn(f"<!-- reader-note-approval: {h400} -->", patched[0][1])
            written = json.loads(snap_out.read_text(encoding="utf-8"))
            self.assertEqual([n["number"] for n in written["notes"]], [400])

    def test_direct_intake_snapshot_rejects_missing_collection_or_label_outside_run(self):
        issue = sample_issue(901, approved_at="2026-12-17T10:05:00Z", stamp_hash=None)
        run = {"id": 999, "run_started_at": "2026-12-17T10:00:00Z", "updated_at": "2026-12-17T10:06:00Z"}
        snapshot = {"run_id": "999", "collected_at": "2026-12-17T10:00:10Z",
                    "items": [{"kind": "issue", "number": 901,
                               "note_hash": reader_feedback.note_content_hash(issue["title"], issue["body"])}]}
        for candidate_run, artifact in (
            (dict(run, updated_at="2026-12-17T10:04:00Z"), snapshot),
            (run, dict(snapshot, collected_at="2026-12-17T10:05:30Z")),
            (run, dict(snapshot, collected_at=None)),
        ):
            with self.subTest(run=candidate_run, collected=artifact["collected_at"]), \
                    patch.object(notes_sync, "stamp_public_note_approval") as stamp:
                notes_sync.reconcile_workflow_run_approvals([issue], candidate_run, artifact)
                stamp.assert_not_called()

        with patch.object(notes_sync, "stamp_public_note_approval") as stamp:
            notes_sync.reconcile_workflow_run_approvals([issue], run, snapshot)
            stamp.assert_called_once()

    def test_revoke_does_not_drop_unstamped_label_when_history_is_incomplete(self):
        issue = sample_issue(901, approved_at="2026-12-17T10:05:00Z", stamp_hash=None)
        run = {"id": 999, "path": notes_sync.READER_FEEDBACK_WORKFLOW_PATH, "head_branch": "main",
               "head_repository": {"full_name": notes_sync.REPO}, "conclusion": "success",
               "run_started_at": "2026-12-17T10:00:00Z", "updated_at": "2026-12-17T10:06:00Z"}
        with patch.object(notes_sync, "fetch_open_feedback_issues", return_value=[issue]), \
                patch.object(notes_sync, "datetime", wraps=notes_sync.datetime) as clock, \
                patch.object(notes_sync, "revoke_public_note_label") as revoke:
            clock.now.return_value = notes_sync.parse_timestamp("2026-12-17T11:00:00Z")
            with patch.object(notes_sync, "api", side_effect=OSError("history unavailable")):
                self.assertEqual(notes_sync.collect_open_notes(revoke_stale=True)["notes"], [])
                revoke.assert_not_called()
            with patch.object(notes_sync, "api", return_value={"workflow_runs": [run]}), \
                    patch.object(notes_sync.subprocess, "run", side_effect=OSError("download unavailable")):
                self.assertEqual(notes_sync.collect_open_notes(revoke_stale=True)["notes"], [])
                revoke.assert_not_called()
            with patch.object(notes_sync, "APPROVAL_HISTORY_PAGES", 2), \
                    patch.object(notes_sync, "APPROVAL_HISTORY_PAGE_SIZE", 1), \
                    patch.object(notes_sync, "api", return_value={"workflow_runs": [dict(run, id=0)]}) as history:
                self.assertEqual(notes_sync.collect_open_notes(revoke_stale=True)["notes"], [])
                self.assertEqual(history.call_count, 2)
                revoke.assert_not_called()

    def test_graphql_collection_and_stale_label_revocation(self):
        import subprocess
        body_301 = (
            "정의가 궁금합니다.\n\n"
            "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n"
        )
        body_303 = (
            "이전 페이지에 라벨 이벤트가 있습니다.\n\n"
            "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n"
        )
        hash_301 = reader_feedback.note_content_hash("[Session 01] 승인된 질문", body_301)
        hash_303 = reader_feedback.note_content_hash("[Session 01] 긴 타임라인 승인 질문", body_303)
        gql_page = {
            "data": {
                "repository": {
                    "issues": {
                        "pageInfo": {"hasNextPage": False, "endCursor": None},
                        "nodes": [
                            {
                                "number": 301,
                                "state": "OPEN",
                                "title": "[Session 01] 승인된 질문",
                                "url": "https://github.com/Maokami/programming-languages/issues/301",
                                "body": body_301,
                                "createdAt": "2026-12-17T01:45:00Z",
                                "lastEditedAt": None,
                                "author": {"login": "alice", "__typename": "User"},
                                "labels": {"nodes": [{"name": "textbook feedback"}, {"name": "reader note: public"}]},
                                "comments": {
                                    "pageInfo": {"hasPreviousPage": False, "startCursor": None},
                                    "nodes": [
                                        {
                                            "databaseId": 9301,
                                            "body": f"<!-- reader-note-approval: {hash_301} -->\n<!-- reader-note-run: 10 -->",
                                            "createdAt": "2026-12-17T02:00:05Z",
                                            "updatedAt": "2026-12-17T02:00:05Z",
                                            "author": {"login": "github-actions", "__typename": "Bot"},
                                        }
                                    ],
                                },
                                "timelineItems": {
                                    "pageInfo": {"hasPreviousPage": False, "startCursor": None},
                                    "nodes": [
                                        {
                                            "__typename": "LabeledEvent",
                                            "createdAt": "2026-12-17T02:00:00Z",
                                            "label": {"name": "reader note: public"},
                                            "actor": {"login": "github-actions", "__typename": "Bot"},
                                        }
                                    ],
                                },
                            },
                            {
                                "number": 302,
                                "state": "OPEN",
                                "title": "[Session 01] 승인 뒤 수정됨",
                                "url": "https://github.com/Maokami/programming-languages/issues/302",
                                "body": (
                                    "수정된 본문입니다.\n\n"
                                    "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n"
                                ),
                                "lastEditedAt": "2026-12-17T02:05:00Z",
                                "author": {"login": "bob", "__typename": "User"},
                                "labels": {"nodes": [{"name": "textbook feedback"}, {"name": "reader note: public"}]},
                                "comments": {"pageInfo": {"hasPreviousPage": False, "startCursor": None}, "nodes": []},
                                "timelineItems": {
                                    "pageInfo": {"hasPreviousPage": False, "startCursor": None},
                                    "nodes": [
                                        {
                                            "__typename": "LabeledEvent",
                                            "createdAt": "2026-12-17T02:00:00Z",
                                            "label": {"name": "reader note: public"},
                                            "actor": {"login": "github-actions", "__typename": "Bot"},
                                        }
                                    ],
                                },
                            },
                            {
                                "number": 303,
                                "state": "OPEN",
                                "title": "[Session 01] 긴 타임라인 승인 질문",
                                "url": "https://github.com/Maokami/programming-languages/issues/303",
                                "body": body_303,
                                "lastEditedAt": None,
                                "author": {"login": "maokami-pl-reader-intake", "__typename": "Bot"},
                                "labels": {"nodes": [{"name": "textbook feedback"}, {"name": "reader note: public"}]},
                                "comments": {
                                    "pageInfo": {"hasPreviousPage": False, "startCursor": None},
                                    "nodes": [
                                        {
                                            "databaseId": 9303,
                                            "body": f"<!-- reader-note-approval: {hash_303} -->\n<!-- reader-note-run: 10 -->",
                                            "createdAt": "2026-12-17T01:00:05Z",
                                            "updatedAt": "2026-12-17T01:00:05Z",
                                            "author": {"login": "github-actions", "__typename": "Bot"},
                                        }
                                    ],
                                },
                                "timelineItems": {
                                    "pageInfo": {"hasPreviousPage": True, "startCursor": "CUR1"},
                                    "nodes": [],
                                },
                            },
                        ],
                    }
                }
            }
        }
        prev_timeline = {
            "data": {
                "repository": {
                    "issue": {
                        "timelineItems": {
                            "pageInfo": {"hasPreviousPage": False, "startCursor": None},
                            "nodes": [
                                {
                                    "__typename": "LabeledEvent",
                                    "createdAt": "2026-12-17T01:00:00Z",
                                    "label": {"name": "reader note: public"},
                                    "actor": {"login": "github-actions", "__typename": "Bot"},
                                }
                            ],
                        }
                    }
                }
            }
        }
        revoked = []

        def fake_api(path, payload=None):
            self.assertEqual(path, "graphql")
            if "before:" in payload["query"]:
                self.assertEqual(payload["variables"]["n"], 303)
                self.assertEqual(payload["variables"]["before"], "CUR1")
                return prev_timeline
            return gql_page

        def fake_run(cmd, **kwargs):
            revoked.append(cmd)
            if "issues/302/labels/" in cmd[2]:
                # Simulate already-removed 404 tolerance on second call.
                if len(revoked) > 1:
                    raise subprocess.CalledProcessError(1, cmd, stderr="HTTP 404")
                return subprocess.CompletedProcess(cmd, 0, "", "")
            raise AssertionError(f"Unexpected command: {cmd}")

        with TemporaryDirectory() as tmp, \
                patch.object(notes_sync, "api", side_effect=fake_api), \
                patch.object(notes_sync.subprocess, "run", side_effect=fake_run):
            snapshot = notes_sync.collect_open_notes(reviews_directory=Path(tmp), revoke_stale=True)
            self.assertEqual([n["number"] for n in snapshot["notes"]], [301, 303])
            self.assertEqual(snapshot["notes"][0]["contributor"], "@alice")
            self.assertEqual(snapshot["notes"][0]["created_at"], "2026-12-17T01:45:00Z")
            self.assertIsNone(snapshot["notes"][1]["contributor"])
            self.assertEqual(len(revoked), 1)
            self.assertIn("issues/302/labels/reader%20note%3A%20public", revoked[0][2])
            # Second revocation tolerates HTTP 404 without raising.
            notes_sync.revoke_public_note_label(302)
            # Non-404 errors raise from revoke_public_note_label, while collect_open_notes logs warning and still drops note.
            err500 = subprocess.CalledProcessError(1, ["gh", "api"], stderr="HTTP 500")
            with patch.object(notes_sync.subprocess, "run", side_effect=err500):
                with self.assertRaises(subprocess.CalledProcessError):
                    notes_sync.revoke_public_note_label(302)
                snapshot2 = notes_sync.collect_open_notes(reviews_directory=Path(tmp), revoke_stale=True)
            self.assertEqual([n["number"] for n in snapshot2["notes"]], [301, 303])
            # GraphQL errors surface cleanly and exhaust retries.
            with patch.object(notes_sync, "api", return_value={"errors": [{"message": "boom"}]}), \
                    self.assertRaises(RuntimeError):
                notes_sync.collect_open_notes(attempts=2, sleep=lambda _: None)

    def test_workflows_enforce_ai_approval_gate_and_safe_rebuilds(self):
        sync_yml = (ROOT / ".github/workflows/sync-open-notes.yml").read_text(encoding="utf-8")
        pages_yml = (ROOT / ".github/workflows/pages.yml").read_text(encoding="utf-8")
        rf_md = (ROOT / ".github/workflows/reader-feedback.md").read_text(encoding="utf-8")
        rf_lock = (ROOT / ".github/workflows/reader-feedback.lock.yml").read_text(encoding="utf-8")
        self.assertIn("deleted", sync_yml)
        self.assertIn("transferred", sync_yml)
        self.assertIn("workflow_run:", sync_yml)
        self.assertNotIn("\nconcurrency:", sync_yml)
        self.assertIn("\n    concurrency:", sync_yml)
        self.assertIn("schedule:", sync_yml)
        self.assertTrue(notes_sync.event_qualifies("schedule", {}))
        self.assertIn("Continuous reader feedback", sync_yml)
        self.assertIn("reader-feedback-intake", sync_yml)
        self.assertIn("--intake-snapshot", sync_yml)
        self.assertIn("--revoke-stale-labels", sync_yml)
        self.assertIn("-f reason=open-notes", sync_yml)
        self.assertIn("reason:", pages_yml)
        self.assertNotIn("github.event.inputs.reason != 'open-notes'", pages_yml)
        self.assertIn("--include-resolved", sync_yml)
        self.assertIn("--include-resolved", pages_yml)
        self.assertIn("--allow-api-failure", pages_yml)
        self.assertNotIn("--revoke-stale-labels", pages_yml)
        self.assertIn("add-labels:", rf_md)
        self.assertIn("remove-labels:", rf_md)
        self.assertIn("reader note: public", rf_md)
        self.assertIn("INTAKE_SNAPSHOT_PATH", rf_md)
        self.assertIn("reader-feedback-intake", rf_md)
        self.assertIn("reader note: public", rf_lock)
        self.assertIn("reader-feedback-intake", rf_lock)


class ResolvedIssueTests(unittest.TestCase):
    def test_earlier_answer_moves_with_later_correction(self):
        prefix = 'ch01-s2-p-'
        older, old, new = (prefix + suffix for suffix in ('older', 'old', 'new'))
        published_old, published_current = (prefix + suffix for suffix in ('ed78e72e004e', '22f20afb9a33'))
        for repeat_older in (False, True):
            with self.subTest(repeat_older=repeat_older), TemporaryDirectory() as tmp:
                reviews = Path(tmp)
                later_aliases = [old, published_current]
                if repeat_older:
                    later_aliases.append(older)
                for number, anchor, aliases in ((1, old, [older]), (2, new, later_aliases), (3, published_old, [])):
                    key = str(number) * 64
                    record = dict(key=key, source_url=f'{review_index.REPO}/issues/{number}',
                                  disposition='change', contributor=f'Reader {number}',
                                  previous_anchors=aliases, target='chapter-01/#' + anchor)
                    if number != 2:
                        record.update(public_question=dict(note_hash='a'*64, title=f'Question {number}', excerpt='Why?'),
                                      answer_ko=f'x가 {number}이라고 합시다. 그러면 x+4는 {number+4}입니다.',
                                      answer_en=f'Take x = {number}. Then x+4 is {number+4}.')
                    (reviews / (key + '.json')).write_text(json.dumps(record))
                for ko in (False, True):
                    page = f'<p id="{new}" data-passage>New</p>'
                    page, listing = review_index.chapter_reviews(page, 1, ko, directory=reviews)
                    page = review_index.chapter_open_notes(
                        page, 1, ko, notes_path=reviews / 'absent.json', reviews_directory=reviews,
                    )
                    for alias in (older, old, published_old, published_current):
                        self.assertEqual(page.count(f'id="{alias}" data-current-passage="{new}"'), 1)
                    self.assertEqual(listing.count(f'/#{new}"'), 3)
                    self.assertEqual(page.count(f'data-credit-for="{new}"'), 1)
                    for number in (1, 2, 3):
                        self.assertEqual(page.count(f'class="credit-author">Reader {number}</span>'), 1)
                    self.assertEqual(page.count(f'data-notes-for="{new}" data-note-count="2"'), 1)
                    for number in (1, 3):
                        answer = f'그러면 x+4는 {number+4}입니다.' if ko else f'Then x+4 is {number+4}.'
                        self.assertEqual(page.count(answer), 1)

    def test_new_public_resolution_requires_bilingual_projection(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            base_record = root / '1.json'
            new_record = root / '2.json'
            legacy = dict(source_url=sample_issue(1)['html_url'], disposition='change')
            base_record.write_text(json.dumps(legacy))
            new_record.write_text(json.dumps(dict(legacy, source_url=sample_issue(2)['html_url'])))
            with patch.object(notes_sync.subprocess, 'check_output', return_value='2.json\0') as diff, \
                    patch.object(notes_sync, 'api', return_value=sample_issue(2)) as lookup:
                with self.assertRaisesRegex(ValueError, 'Missing public reader fields'):
                    notes_sync.validate_new_public_resolutions('main', root)
                self.assertIn('--diff-filter=A', diff.call_args.args[0])
                lookup.assert_called_once_with(f'repos/{notes_sync.REPO}/issues/2')
                lookup.return_value = dict(sample_issue(2), labels=[])
                notes_sync.validate_new_public_resolutions('main', root)
                new_record.write_text(json.dumps(dict(legacy, disposition='needs-discussion')))
                lookup.reset_mock()
                notes_sync.validate_new_public_resolutions('main', root)
                lookup.assert_not_called()

    def test_approved_no_change_in_appendix_and_withdrawal(self):
        issue = sample_issue(701, state='closed')
        issue['comments'].append({'author': {'login': 'github-actions', '__typename': 'Bot'},
                                  'body': '<!-- reader-proposal: 702 -->'})
        key = 'e' * 64
        record = dict(key=key, source_url=issue['html_url'], contributor=None, disposition='no_change',
                      target='appendix-a7/#app-a7-p-old', reason_ko='내부 기록',
                      public_question=dict(note_hash=reader_feedback.note_content_hash(issue['title'], issue['body']),
                                           title='A <question>', excerpt='Why?', quote='x < 3'),
                      answer_ko='x가 2라고 합시다. 그러면 x < 3입니다.',
                      answer_en='Take x = 2. Then x < 3 holds.')
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reviews = root / 'reviews'
            reviews.mkdir()
            path = reviews / (key + '.json')
            path.write_text(json.dumps(record))
            notes = root / 'open.json'
            page = ('<p id="app-a7-p-new" data-passage>Text'
                    '<span id="app-a7-p-old" data-current-passage="app-a7-p-new"></span></p>')

            def render(row, ko=True):
                snapshot = notes_sync.build_open_notes([row], reviews_directory=reviews, include_resolved=True)
                self.assertEqual(snapshot['notes'], [])
                notes.write_text(json.dumps(snapshot))
                return review_index.chapter_open_notes(page, 'A7', ko, notes_path=notes, reviews_directory=reviews)

            for state in ('closed', 'open'):
                for ko in (False, True):
                    built = render(dict(issue, state=state), ko)
                    self.assertIn('data-notes-for="app-a7-p-new"', built)
                    self.assertIn('완료됨' if ko else 'Resolved', built)
                    self.assertIn('A &lt;question&gt;', built)
                    self.assertIn('그러면 x &lt; 3입니다.' if ko else 'Then x &lt; 3 holds.', built)
                    self.assertIn('/pull/702', built)
                    self.assertNotIn('내부 기록', built)
            for withdrawn in (dict(issue, title='Updated'), dict(issue, labels=[]), dict(issue, timeline_events=[]),
                              dict(issue, labels=issue['labels'] + [{'name': 'invalid'}])):
                self.assertEqual(render(withdrawn), page)
            for omitted in ('answer_ko', 'answer_en', 'public_question'):
                path.write_text(json.dumps({k: v for k, v in record.items() if k != omitted}))
                with self.subTest(omitted=omitted), self.assertRaises(ValueError):
                    review_index.load_records(reviews)
            for invalid in (dict(answer_en=''), dict(answer_en='See PR.'), dict(disposition='needs-discussion'),
                            dict(public_question=dict(record['public_question'], pr='bad'))):
                path.write_text(json.dumps(dict(record, **invalid)))
                with self.assertRaises(ValueError):
                    review_index.load_records(reviews)


if __name__ == "__main__":
    unittest.main()
