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


def sample_issue(number=156, **overrides):
    marker = "<!-- reader-intake: " + ("a" * 43) + " -->"
    base = {
        "number": number,
        "state": "open",
        "title": "[Session 01] 건의",
        "html_url": f"https://github.com/Maokami/programming-languages/issues/{number}",
        "user": {"login": "maokami-pl-reader-intake[bot]", "type": "Bot"},
        "labels": [{"name": "textbook feedback"}],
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
            # Issue #83 has disposition=no-change (still open -> still allowed if open).
            (reviews / ("2" * 64 + ".json")).write_text(json.dumps({
                "key": "2" * 64,
                "source_url": "https://github.com/Maokami/programming-languages/issues/83",
                "contributor": "@Maokami",
                "disposition": "no-change",
                "target": "ko/chapter-01/#ch01-s1-p-definition-1-1",
            }), encoding="utf-8")

            marker = "<!-- reader-intake: " + ("b" * 43) + " -->"
            issues = [
                sample_issue(156),  # Anonymous web intake -> included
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
                sample_issue(159, labels=[{"name": "textbook feedback"}, {"name": "invalid"}]),  # spam/invalid -> excluded
                sample_issue(160, labels=[{"name": "textbook feedback"}, {"name": "wontfix"}]),  # excluded
                sample_issue(161, labels=[{"name": "textbook feedback"}, {"name": "duplicate"}]),  # excluded
                sample_issue(162, title="[Session 01] [Synthetic] test"),  # synthetic -> excluded
                sample_issue(163, pull_request={}),  # PR -> excluded
                sample_issue(164, state="closed"),  # closed -> excluded
                sample_issue(165, body="No passage URL here"),  # no anchor -> excluded
                sample_issue(166, labels=[]),  # missing textbook feedback label -> excluded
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

    def test_event_qualification_covers_bot_opened_and_label_transitions(self):
        bot = {"login": "maokami-pl-reader-intake[bot]", "type": "Bot"}
        base_issue = sample_issue(156)
        self.assertTrue(notes_sync.event_qualifies("workflow_dispatch", {}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "opened", "sender": bot, "issue": base_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "closed", "issue": base_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "reopened", "issue": base_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "deleted", "issue": base_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {"action": "transferred", "issue": base_issue}))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "edited", "issue": base_issue, "changes": {"body": {"from": "old"}},
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "edited", "issue": base_issue, "changes": {"milestone": {}},
        }))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "unlabeled", "issue": dict(base_issue, labels=[]), "label": {"name": "textbook feedback"},
        }))
        self.assertTrue(notes_sync.event_qualifies("issues", {
            "action": "labeled", "issue": base_issue, "label": {"name": "invalid"},
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "opened", "issue": dict(base_issue, labels=[]),
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "opened", "issue": dict(base_issue, pull_request={}),
        }))
        self.assertFalse(notes_sync.event_qualifies("issues", {
            "action": "opened", "issue": dict(base_issue, title="[Session 01] [Synthetic] probe"),
        }))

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
            with patch.object(notes_sync, "pages", side_effect=[err, err, []]) as pages_mock:
                result = notes_sync.collect_open_notes(attempts=3, sleep=lambda _: None)
            self.assertEqual(result, {"schema_version": 1, "notes": []})
            self.assertEqual(pages_mock.call_count, 3)

            # With --allow-api-failure, persistent failure falls back to empty snapshot instead of failing build.
            with patch.object(notes_sync, "collect_open_notes", side_effect=err):
                notes_sync.main(["--output", str(out_path), "--allow-api-failure"])
            self.assertEqual(json.loads(out_path.read_text(encoding="utf-8")), {"schema_version": 1, "notes": []})

            # Without --allow-api-failure, persistent failure still raises loudly.
            with patch.object(notes_sync, "collect_open_notes", side_effect=err), \
                    self.assertRaises(subprocess.CalledProcessError):
                notes_sync.main(["--output", str(out_path)])

    def test_workflows_handle_deleted_transferred_and_skip_chain_for_open_notes(self):
        sync_yml = (ROOT / ".github/workflows/sync-open-notes.yml").read_text(encoding="utf-8")
        pages_yml = (ROOT / ".github/workflows/pages.yml").read_text(encoding="utf-8")
        self.assertIn("deleted", sync_yml)
        self.assertIn("transferred", sync_yml)
        self.assertIn("-f reason=open-notes", sync_yml)
        self.assertIn("reason:", pages_yml)
        self.assertIn("github.event.inputs.reason != 'open-notes'", pages_yml)
        self.assertIn("--allow-api-failure", pages_yml)


if __name__ == "__main__":
    unittest.main()
