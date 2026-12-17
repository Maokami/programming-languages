import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "verso"))

import sync_open_notes as notes_sync
import review_index


def sample_issue(number=156, *, approved_at="2026-12-17T01:00:00Z", approved_actor=None,
                 last_edited_at=None, renamed_at=None, timeline_events=None, **overrides):
    marker = "<!-- reader-intake: " + ("a" * 43) + " -->"
    labels = overrides.pop("labels", None)
    if labels is None:
        labels = [{"name": "textbook feedback"}]
        if approved_at is not None:
            labels.append({"name": "reader note: public"})
    events = list(timeline_events) if timeline_events is not None else []
    if timeline_events is None:
        if approved_at is not None:
            actor = approved_actor if approved_actor is not None else {
                "login": "github-actions", "__typename": "Bot",
            }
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
    base = {
        "number": number,
        "state": "open",
        "title": "[Session 01] 건의",
        "html_url": f"https://github.com/Maokami/programming-languages/issues/{number}",
        "user": {"login": "maokami-pl-reader-intake[bot]", "type": "Bot"},
        "labels": labels,
        "last_edited_at": last_edited_at,
        "timeline_events": events,
        "body": (
            "구체구문과 추상구문 그림을 보강하면 좋겠습니다.\n\n"
            "> 괄호를 포함해 우리가 적는 문자들이 구체 구문이다.\n\n"
            "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n\n"
            "Session: 01\n\nEdition: ko\n\nRevision: " + ("a" * 40) + "\n\n"
            "Kind: question\n\n" + marker
        ),
    }
    base.update(overrides)
    return base


class OpenNotesSyncTests(unittest.TestCase):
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

    def test_approval_gate_rejects_unapproved_edited_and_untrusted_labels(self):
        with TemporaryDirectory() as tmp:
            reviews = Path(tmp)
            issues = [
                # Valid: edited BEFORE approval.
                sample_issue(201, last_edited_at="2026-12-17T00:50:00Z", renamed_at="2026-12-17T00:55:00Z",
                             approved_at="2026-12-17T01:00:00Z"),
                # Valid: edited then re-approved later.
                sample_issue(202, last_edited_at="2026-12-17T01:05:00Z", timeline_events=[
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:00:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                    {"__typename": "LabeledEvent", "createdAt": "2026-12-17T01:10:00Z",
                     "label": {"name": "reader note: public"},
                     "actor": {"login": "github-actions", "__typename": "Bot"}},
                ]),
                # Valid: approved by dedicated textbook app or maintainer User.
                sample_issue(203, approved_actor={"login": "maokami-pl-textbook", "__typename": "Bot"}),
                sample_issue(204, approved_actor={"login": "Maokami", "__typename": "User"}),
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
            ]
            result = notes_sync.build_open_notes(issues, reviews_directory=reviews)
            self.assertEqual([n["number"] for n in result["notes"]], [201, 202, 203, 204])
            # Stale approvals (edited after approval or untrusted/missing approval event) are flagged for revocation.
            stale = notes_sync.stale_approved_issues(issues)
            self.assertEqual(stale, [211, 212, 213, 214, 215, 216, 217, 218, 219, 220])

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
                page, 1, ko=True, notes_path=notes_path, reviews_directory=reviews
            )
            en_rendered = review_index.chapter_open_notes(
                page, 1, ko=False, notes_path=notes_path, reviews_directory=reviews
            )

            # Default collapsed (<details class="reader-note"...> without open attribute).
            self.assertIn('<details class="reader-note" data-issue="156">', ko_rendered)
            self.assertNotIn('<details class="reader-note" data-issue="156" open', ko_rendered)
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
            self.assertIn('data-notes-for="ch01-s1"', ko_rendered)
            self.assertIn("@alice", ko_rendered)

            # Once issue #156 is recorded as disposition=change, its open note disappears!
            (reviews / ("a" * 64 + ".json")).write_text(json.dumps({
                "key": "a" * 64,
                "source_url": "https://github.com/Maokami/programming-languages/issues/156",
                "contributor": None,
                "disposition": "change",
                "target": "ko/chapter-01/#ch01-s1-p-definition-1-1",
            }), encoding="utf-8")
            after_fix = review_index.chapter_open_notes(
                page, 1, ko=True, notes_path=notes_path, reviews_directory=reviews
            )
            self.assertNotIn('data-issue="156"', after_fix)
            self.assertIn('data-issue="157"', after_fix)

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

            # With --allow-api-failure, persistent failure falls back to empty snapshot instead of failing build.
            with patch.object(notes_sync, "collect_open_notes", side_effect=err):
                notes_sync.main(["--output", str(out_path), "--allow-api-failure"])
            self.assertEqual(json.loads(out_path.read_text(encoding="utf-8")), {"schema_version": 1, "notes": []})

            # Without --allow-api-failure, persistent failure still raises loudly.
            with patch.object(notes_sync, "collect_open_notes", side_effect=err), \
                    self.assertRaises(subprocess.CalledProcessError):
                notes_sync.main(["--output", str(out_path)])

    def test_graphql_collection_and_stale_label_revocation(self):
        import subprocess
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
                                "body": (
                                    "정의가 궁금합니다.\n\n"
                                    "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n"
                                ),
                                "lastEditedAt": None,
                                "author": {"login": "alice", "__typename": "User"},
                                "labels": {"nodes": [{"name": "textbook feedback"}, {"name": "reader note: public"}]},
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
                                "body": (
                                    "이전 페이지에 라벨 이벤트가 있습니다.\n\n"
                                    "https://maokami.github.io/programming-languages/ko/chapter-01/#ch01-s1-p-definition-1-1\n"
                                ),
                                "lastEditedAt": None,
                                "author": {"login": "maokami-pl-reader-intake", "__typename": "Bot"},
                                "labels": {"nodes": [{"name": "textbook feedback"}, {"name": "reader note: public"}]},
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
        self.assertIn("Continuous reader feedback", sync_yml)
        self.assertIn("--revoke-stale-labels", sync_yml)
        self.assertIn("-f reason=open-notes", sync_yml)
        self.assertIn("reason:", pages_yml)
        self.assertIn("github.event.inputs.reason != 'open-notes'", pages_yml)
        self.assertIn("--allow-api-failure", pages_yml)
        self.assertNotIn("--revoke-stale-labels", pages_yml)
        self.assertIn("add-labels:", rf_md)
        self.assertIn("remove-labels:", rf_md)
        self.assertIn("reader note: public", rf_md)
        self.assertIn("reader note: public", rf_lock)


if __name__ == "__main__":
    unittest.main()
