#!/usr/bin/env python3
"""Unit tests for the GitHub-native soft claim / lease system (tools/leases.py).

Covers lease parsing, expiry calculation, TTL clamping, active-lease filtering,
duplicate / open-PR collision detection, already-solved detection, and the
expire-or-solved selection used by the scheduled workflow.

  python tests/test_leases.py
"""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest
from datetime import datetime, timedelta, timezone

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import leases as L  # noqa: E402


NOW = datetime(2026, 11, 30, 5, 0, 0, tzinfo=timezone.utc)


def ts(minutes: int = 0) -> datetime:
    return NOW + timedelta(minutes=minutes)


def meta(pid: str = "PHYS-0001", ttl: int = 120, claimed: datetime = NOW, **extra) -> dict:
    expires = extra.pop("expires_at", None)
    data = {
        "problem_id": pid,
        "ttl_minutes": ttl,
        "claimed_at": L.format_utc(claimed),
        "expires_at": L.format_utc(expires if expires is not None else L.compute_expiry(claimed, ttl)),
        "note": extra.pop("note", ""),
    }
    data.update(extra)
    return data


def issue(pid: str = "PHYS-0001", author: str = "alice", number: int = 10, **kw) -> L.LeaseIssue:
    claimed = kw.pop("claimed_at", NOW)
    ttl = kw.pop("ttl_minutes", 120)
    body_meta = meta(pid, ttl, claimed, **{k: kw[k] for k in ("expires_at", "note") if k in kw})
    for k in ("expires_at", "note"):
        kw.pop(k, None)
    return L.LeaseIssue(
        number=number,
        title=f"[LEASE] {pid}",
        body=L.format_lease_body(pid, ttl, claimed, note=body_meta.get("note") or ""),
        url=f"https://github.com/Okidoki9903/unsolved-science/issues/{number}",
        author=author,
        created_at=L.format_utc(claimed),
        metadata=body_meta,
    )


def pr(pid: str = "CS-0001", number: int = 640, title: str | None = None,
       author: str = "bob", head_ref: str = "", filenames: list[str] | None = None) -> L.OpenPR:
    return L.OpenPR(
        number=number,
        title=title if title is not None else f"[{pid}] Solution: a short summary of the result",
        url=f"https://github.com/Okidoki9903/unsolved-science/pull/{number}",
        author=author,
        head_ref=head_ref,
        filenames=filenames or [],
    )


class TtlAndExpiryTests(unittest.TestCase):
    def test_clamp_ttl_default_on_garbage(self) -> None:
        self.assertEqual(L.clamp_ttl(None), L.DEFAULT_TTL_MINUTES)
        self.assertEqual(L.clamp_ttl("nope"), L.DEFAULT_TTL_MINUTES)
        self.assertEqual(L.clamp_ttl(""), L.DEFAULT_TTL_MINUTES)

    def test_clamp_ttl_bounds(self) -> None:
        self.assertEqual(L.clamp_ttl(0), L.MIN_TTL_MINUTES)
        self.assertEqual(L.clamp_ttl(-15), L.MIN_TTL_MINUTES)
        self.assertEqual(L.clamp_ttl(1), 1)
        self.assertEqual(L.clamp_ttl(120), 120)
        self.assertEqual(L.clamp_ttl(360), 360)
        self.assertEqual(L.clamp_ttl(361), L.MAX_TTL_MINUTES)
        self.assertEqual(L.clamp_ttl(9999), L.MAX_TTL_MINUTES)
        self.assertEqual(L.clamp_ttl(90.9), 90)

    def test_compute_expiry_uses_clamped_ttl(self) -> None:
        self.assertEqual(L.compute_expiry(NOW, 120), ts(120))
        self.assertEqual(L.compute_expiry(NOW, 9999), ts(L.MAX_TTL_MINUTES))
        self.assertEqual(L.compute_expiry(NOW, -5), ts(L.MIN_TTL_MINUTES))

    def test_format_and_parse_utc_roundtrip(self) -> None:
        self.assertEqual(L.format_utc(NOW), "2026-11-30T05:00:00Z")
        self.assertEqual(L.parse_utc("2026-11-30T05:00:00Z"), NOW)
        self.assertEqual(L.parse_utc("2026-11-30T05:00:00+00:00"), NOW)
        self.assertEqual(L.parse_utc("2026-11-30T00:00:00-05:00"), NOW)
        naive = datetime(2026, 11, 30, 5, 0, 0)
        self.assertEqual(L.parse_utc("2026-11-30T05:00:00"), NOW)
        self.assertEqual(L.format_utc(naive), "2026-11-30T05:00:00Z")
        self.assertIsNone(L.parse_utc(""))
        self.assertIsNone(L.parse_utc("not-a-date"))

    def test_is_expired_at_or_after_expires_at(self) -> None:
        lease = meta(expires_at=ts(120))
        self.assertFalse(L.is_expired(lease, ts(119)))
        self.assertFalse(L.is_expired(lease, ts(120) - timedelta(seconds=1)))
        self.assertTrue(L.is_expired(lease, ts(120)))
        self.assertTrue(L.is_expired(lease, ts(121)))
        self.assertTrue(L.is_expired({"expires_at": "bogus"}, NOW))
        self.assertTrue(L.is_expired({}, NOW))

    def test_minutes_left_never_negative(self) -> None:
        lease = meta(expires_at=ts(45))
        self.assertEqual(L.minutes_left(lease, NOW), 45)
        self.assertEqual(L.minutes_left(lease, ts(45)), 0)
        self.assertEqual(L.minutes_left(lease, ts(90)), 0)


class ParseAndFormatTests(unittest.TestCase):
    def test_title_roundtrip(self) -> None:
        self.assertEqual(L.lease_title("phys-0001"), "[LEASE] PHYS-0001")
        self.assertEqual(L.parse_lease_title("[LEASE] PHYS-0001"), "PHYS-0001")
        self.assertEqual(L.parse_lease_title("[lease] arxm-30045 extra"), "ARXM-30045")
        self.assertIsNone(L.parse_lease_title("[ARXM-30045] Solution: not a lease"))
        self.assertIsNone(L.parse_lease_title("LEASE PHYS-0001"))
        with self.assertRaises(ValueError):
            L.lease_title("not-an-id")

    def test_normalize_problem_id(self) -> None:
        self.assertEqual(L.normalize_problem_id("phys-0001"), "PHYS-0001")
        self.assertEqual(L.normalize_problem_id("MATH-10500"), "MATH-10500")
        self.assertIsNone(L.normalize_problem_id("PHYS-1"))
        self.assertIsNone(L.normalize_problem_id("NOTANID"))
        self.assertIsNone(L.normalize_problem_id(""))

    def test_format_body_roundtrip(self) -> None:
        body = L.format_lease_body("PHYS-0001", ttl_minutes=90, claimed_at=NOW, note="trying Lean 4")
        parsed = L.parse_lease_body(body, title="[LEASE] PHYS-0001")
        self.assertIsNotNone(parsed)
        assert parsed is not None
        self.assertEqual(parsed["problem_id"], "PHYS-0001")
        self.assertEqual(parsed["ttl_minutes"], 90)
        self.assertEqual(parsed["claimed_at"], "2026-11-30T05:00:00Z")
        self.assertEqual(parsed["expires_at"], "2026-11-30T06:30:00Z")
        self.assertEqual(parsed["note"], "trying Lean 4")
        self.assertIn("soft lease", body.lower())
        self.assertIn("python tools/unsolved.py release PHYS-0001", body)

    def test_format_body_omits_empty_note_and_clamps_ttl(self) -> None:
        body = L.format_lease_body("CS-0001", ttl_minutes=10_000, claimed_at=NOW)
        parsed = L.parse_lease_body(body)
        assert parsed is not None
        self.assertEqual(parsed["ttl_minutes"], L.MAX_TTL_MINUTES)
        self.assertEqual(parsed["expires_at"], L.format_utc(ts(L.MAX_TTL_MINUTES)))
        self.assertEqual(parsed["note"], "")
        self.assertNotIn('"note"', body)

    def test_parse_body_recovers_id_from_title_when_json_missing(self) -> None:
        parsed = L.parse_lease_body(
            "just a free-form comment, no json",
            title="[LEASE] HLTH-0001",
            created_at="2026-11-30T05:00:00Z",
        )
        assert parsed is not None
        self.assertEqual(parsed["problem_id"], "HLTH-0001")
        self.assertEqual(parsed["ttl_minutes"], L.DEFAULT_TTL_MINUTES)
        self.assertEqual(parsed["expires_at"], L.format_utc(ts(L.DEFAULT_TTL_MINUTES)))

    def test_parse_body_falls_back_when_expires_at_missing(self) -> None:
        raw = json.dumps({"problem_id": "CS-0001", "ttl_minutes": 60, "claimed_at": "2026-11-30T05:00:00Z"})
        parsed = L.parse_lease_body(f"```json\n{raw}\n```")
        assert parsed is not None
        self.assertEqual(parsed["expires_at"], "2026-11-30T06:00:00Z")

    def test_parse_body_returns_none_without_any_id(self) -> None:
        self.assertIsNone(L.parse_lease_body("hello world", title="not a lease"))
        self.assertIsNone(L.parse_lease_body("", title=""))

    def test_parse_body_accepts_plus_00_00_and_surrounding_text(self) -> None:
        raw = {
            "problem_id": "ARXM-30045",
            "ttl_minutes": 30,
            "claimed_at": "2026-11-30T05:00:00+00:00",
            "expires_at": "2026-11-30T05:30:00+00:00",
            "note": "formalizing",
        }
        body = "Preamble.\n\n```\n" + json.dumps(raw) + "\n```\n\nThanks."
        parsed = L.parse_lease_body(body)
        assert parsed is not None
        self.assertEqual(parsed["problem_id"], "ARXM-30045")
        self.assertEqual(parsed["expires_at"], "2026-11-30T05:30:00Z")
        self.assertEqual(parsed["note"], "formalizing")


class ActiveLeaseFilterTests(unittest.TestCase):
    def test_active_leases_drop_expired_and_keep_live(self) -> None:
        live = issue("PHYS-0001", number=1, ttl_minutes=120)
        dead = issue("CS-0001", number=2, ttl_minutes=30, claimed_at=NOW - timedelta(hours=3))
        other_live = issue("HLTH-0001", number=3, ttl_minutes=15)
        result = L.active_leases([live, dead, other_live], now=NOW)
        self.assertEqual([i.problem_id for i in result], ["PHYS-0001", "HLTH-0001"])
        self.assertNotIn(2, [i.number for i in result])

    def test_expired_or_solved_leases_reasons(self) -> None:
        live = issue("PHYS-0001", number=1, ttl_minutes=120)
        expired = issue("CS-0001", number=2, expires_at=ts(-1))
        solved_live = issue("MAT-0001", number=3, ttl_minutes=120)
        pairs = L.expired_or_solved_leases(
            [live, expired, solved_live], now=NOW, solved_ids=["MAT-0001", "mat-0001"]
        )
        reasons = {issue.number: reason for issue, reason in pairs}
        self.assertEqual(reasons, {2: "expired", 3: "solved"})
        self.assertNotIn(1, reasons)

    def test_solved_takes_priority_over_expired(self) -> None:
        both = issue("MAT-0001", number=9, expires_at=ts(-5))
        pairs = L.expired_or_solved_leases([both], now=NOW, solved_ids=["MAT-0001"])
        self.assertEqual(pairs[0][1], "solved")


class OpenPrCollisionTests(unittest.TestCase):
    def test_extract_id_from_conventional_title(self) -> None:
        self.assertEqual(
            L.extract_problem_id_from_pr("[ARXM-30045] Solution: polytopes"),
            "ARXM-30045",
        )
        self.assertEqual(
            L.extract_problem_id_from_pr("[phys-0001] Milestone: a smaller case"),
            "PHYS-0001",
        )

    def test_extract_id_from_submit_and_graveyard_branches(self) -> None:
        self.assertEqual(
            L.extract_problem_id_from_pr("WIP", head_ref="submit/cs-0001-alice-rank"),
            "CS-0001",
        )
        self.assertEqual(
            L.extract_problem_id_from_pr("notes", head_ref="graveyard/PHYS-0001-bob-failed"),
            "PHYS-0001",
        )
        self.assertIsNone(L.extract_problem_id_from_pr("docs", head_ref="feat/soft-claim-lease"))

    def test_extract_id_from_submission_paths(self) -> None:
        self.assertEqual(
            L.extract_problem_id_from_pr(
                "add a file",
                filenames=["submissions/solutions/FORM-21605/alice-proof.json",
                           "submissions/solutions/FORM-21605/artifacts/Proof.lean"],
            ),
            "FORM-21605",
        )
        self.assertEqual(
            L.extract_problem_id_from_pr(
                "dead end",
                filenames=["submissions/graveyard/ASTR-10052/bob-amp.json"],
            ),
            "ASTR-10052",
        )
        self.assertIsNone(
            L.extract_problem_id_from_pr("docs", filenames=["CONTRIBUTING.md", "tools/leases.py"])
        )

    def test_title_wins_over_branch(self) -> None:
        self.assertEqual(
            L.extract_problem_id_from_pr(
                "[CS-0001] Solution: x",
                head_ref="submit/phys-0001-alice-oops",
            ),
            "CS-0001",
        )

    def test_iso_8601_in_body_is_not_treated_as_an_id(self) -> None:
        self.assertIsNone(
            L.extract_problem_id_from_pr(
                "Docs: mention ISO-8601 timestamps",
                head_ref="docs/timestamps",
            )
        )


class ClaimDecisionTests(unittest.TestCase):
    def test_clear_problem_is_claimable(self) -> None:
        decision = L.evaluate_claim("PHYS-0001", caller="carol", now=NOW)
        self.assertEqual(decision.action, "claim")
        self.assertFalse(decision.reasons)
        self.assertFalse(decision.already_solved)

    def test_invalid_id_is_blocked(self) -> None:
        decision = L.evaluate_claim("nope")
        self.assertEqual(decision.action, "blocked")
        self.assertTrue(decision.reasons)

    def test_already_solved_blocks_without_force(self) -> None:
        decision = L.evaluate_claim("PHYS-0001", solved_ids=["PHYS-0001"], caller="carol", now=NOW)
        self.assertEqual(decision.action, "blocked")
        self.assertTrue(decision.already_solved)
        self.assertTrue(any("merged solution" in r for r in decision.reasons))

    def test_already_solved_allowed_with_force(self) -> None:
        decision = L.evaluate_claim(
            "PHYS-0001", solved_ids=["PHYS-0001"], caller="carol", force=True, now=NOW
        )
        self.assertEqual(decision.action, "claim")
        self.assertTrue(decision.already_solved)

    def test_active_foreign_lease_blocks_without_force(self) -> None:
        foreign = issue("PHYS-0001", author="alice", number=11)
        decision = L.evaluate_claim(
            "PHYS-0001", leases=[foreign], caller="carol", now=NOW
        )
        self.assertEqual(decision.action, "blocked")
        self.assertEqual([i.author for i in decision.other_leases], ["alice"])
        self.assertTrue(any("active soft lease" in r for r in decision.reasons))

    def test_expired_foreign_lease_is_ignored(self) -> None:
        stale = issue("PHYS-0001", author="alice", number=11, claimed_at=NOW - timedelta(hours=5))
        decision = L.evaluate_claim("PHYS-0001", leases=[stale], caller="carol", now=NOW)
        self.assertEqual(decision.action, "claim")
        self.assertFalse(decision.other_leases)

    def test_own_active_lease_is_already_yours(self) -> None:
        mine = issue("PHYS-0001", author="carol", number=12)
        decision = L.evaluate_claim("PHYS-0001", leases=[mine], caller="carol", now=NOW)
        self.assertEqual(decision.action, "already_yours")
        self.assertIs(decision.own_lease, mine)
        # even --force should not open a second lease for the same caller
        forced = L.evaluate_claim(
            "PHYS-0001", leases=[mine], caller="carol", force=True, now=NOW
        )
        self.assertEqual(forced.action, "already_yours")

    def test_open_pr_blocks_without_force(self) -> None:
        open_pr = pr("CS-0001", number=640)
        decision = L.evaluate_claim("CS-0001", open_prs=[open_pr], caller="carol", now=NOW)
        self.assertEqual(decision.action, "blocked")
        self.assertEqual(decision.open_prs[0].number, 640)
        self.assertTrue(any("open pull request" in r for r in decision.reasons))
        forced = L.evaluate_claim(
            "CS-0001", open_prs=[open_pr], caller="carol", force=True, now=NOW
        )
        self.assertEqual(forced.action, "claim")

    def test_unrelated_lease_or_pr_does_not_block(self) -> None:
        decision = L.evaluate_claim(
            "PHYS-0001",
            leases=[issue("CS-0001", author="alice")],
            open_prs=[pr("HLTH-0001")],
            solved_ids=["MAT-0001"],
            caller="carol",
            now=NOW,
        )
        self.assertEqual(decision.action, "claim")

    def test_combined_reasons_surface_together(self) -> None:
        decision = L.evaluate_claim(
            "PHYS-0001",
            solved_ids=["PHYS-0001"],
            leases=[issue("PHYS-0001", author="alice")],
            open_prs=[pr("PHYS-0001", number=99, title="[PHYS-0001] Milestone: mid")],
            caller="carol",
            now=NOW,
        )
        self.assertEqual(decision.action, "blocked")
        self.assertEqual(len(decision.reasons), 3)


class InflightListTests(unittest.TestCase):
    def test_json_ready_list_dedupes_problem_ids(self) -> None:
        items = L.inflight_items(
            [issue("PHYS-0001", number=1), issue("CS-0001", number=2, claimed_at=NOW - timedelta(hours=5))],
            [pr("PHYS-0001", number=700), pr("HLTH-0001", number=701)],
            now=NOW,
        )
        ids = L.inflight_problem_ids(items)
        self.assertEqual(ids, ["HLTH-0001", "PHYS-0001"])
        kinds = {(it["problem_id"], it["kind"]) for it in items}
        self.assertEqual(kinds, {("PHYS-0001", "lease"), ("PHYS-0001", "open_pr"), ("HLTH-0001", "open_pr")})
        # expired CS-0001 lease must not appear
        self.assertFalse(any(it["problem_id"] == "CS-0001" for it in items))

    def test_filter_by_problem_id(self) -> None:
        items = L.inflight_items(
            [issue("PHYS-0001", number=1), issue("CS-0001", number=2)],
            [pr("PHYS-0001"), pr("CS-0001")],
            problem_id="phys-0001",
            now=NOW,
        )
        self.assertTrue(items)
        self.assertTrue(all(it["problem_id"] == "PHYS-0001" for it in items))

    def test_empty_when_nothing_matches(self) -> None:
        items = L.inflight_items([], [], problem_id="PHYS-0001", now=NOW)
        self.assertEqual(items, [])
        self.assertEqual(L.inflight_problem_ids(items), [])


class MergedSolutionDetectionTests(unittest.TestCase):
    def test_only_contribution_type_solution_counts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            folder = root / "submissions" / "solutions" / "PHYS-0001"
            folder.mkdir(parents=True)
            (folder / "alice-sol.json").write_text(json.dumps({
                "problem_id": "PHYS-0001",
                "contribution_type": "solution",
            }))
            (folder / "bob-ms.json").write_text(json.dumps({
                "problem_id": "PHYS-0001",
                "contribution_type": "milestone",
            }))
            audit_dir = root / "submissions" / "solutions" / "MATH-10500"
            audit_dir.mkdir(parents=True)
            (audit_dir / "carol-audit.json").write_text(json.dumps({
                "problem_id": "MATH-10500",
                "contribution_type": "spec_audit",
            }))
            (folder / "broken.json").write_text("not-json")
            solved = L.merged_solution_ids(root)
            self.assertEqual(solved, {"PHYS-0001"})

    def test_empty_tree_is_empty_set(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(L.merged_solution_ids(pathlib.Path(tmp)), set())


class IssueFromRawTests(unittest.TestCase):
    def test_skips_pull_requests_and_unparseable_issues(self) -> None:
        self.assertIsNone(L.issue_from_raw({"number": 1, "title": "[LEASE] PHYS-0001", "pull_request": {"url": "x"}}))
        self.assertIsNone(L.issue_from_raw({"number": 2, "title": "Random issue", "body": ""}))

    def test_parses_github_rest_shape(self) -> None:
        raw = {
            "number": 42,
            "title": "[LEASE] PHYS-0001",
            "body": L.format_lease_body("PHYS-0001", 120, NOW, note="hi"),
            "html_url": "https://github.com/Okidoki9903/unsolved-science/issues/42",
            "user": {"login": "alice"},
            "created_at": "2026-11-30T05:00:00Z",
        }
        parsed = L.issue_from_raw(raw)
        assert parsed is not None
        self.assertEqual(parsed.number, 42)
        self.assertEqual(parsed.author, "alice")
        self.assertEqual(parsed.problem_id, "PHYS-0001")
        self.assertEqual(parsed.expires_at, "2026-11-30T07:00:00Z")

    def test_pr_from_raw_uses_title_and_head_ref(self) -> None:
        raw = {
            "number": 640,
            "title": "[CS-0001] Solution: hello",
            "html_url": "https://github.com/Okidoki9903/unsolved-science/pull/640",
            "user": {"login": "bob"},
            "head": {"ref": "submit/cs-0001-bob-hello"},
        }
        parsed = L.pr_from_raw(raw)
        self.assertEqual(parsed.problem_id, "CS-0001")
        self.assertEqual(parsed.author, "bob")
        self.assertEqual(parsed.head_ref, "submit/cs-0001-bob-hello")


if __name__ == "__main__":
    unittest.main()
