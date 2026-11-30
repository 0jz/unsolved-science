#!/usr/bin/env python3
"""Tests for attribution verification (audit #7 / AP-3)."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))
import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402
import verify_submissions as vs  # noqa: E402


class AttributionGuardTests(unittest.TestCase):
    def test_verify_submissions_rejects_mismatched_pr_author(self) -> None:
        r = sl.Result(
            path="submissions/solutions/MATH-10170/terencetao-fake.json",
            data={"problem_id": "MATH-10170", "contribution_type": "solution", "github_handle": "TerenceTao"},
        )
        vs.apply_attribution_guard([r], "mallory")
        self.assertFalse(r.ok)
        self.assertTrue(any("attribution mismatch" in e for e in r.errors), r.errors)

    def test_verify_submissions_allows_case_insensitive_match(self) -> None:
        r = sl.Result(
            path="submissions/solutions/MATH-10170/alice-ok.json",
            data={"problem_id": "MATH-10170", "contribution_type": "solution", "github_handle": "Alice"},
        )
        vs.apply_attribution_guard([r], "alice")
        self.assertTrue(r.ok, r.errors)

    def test_mismatched_or_unverified_attribution_gets_unattributed_zero_points(self) -> None:
        r_mismatch = sl.Result(
            path="submissions/solutions/MATH-10170/terencetao-fake.json",
            data={
                "problem_id": "MATH-10170",
                "contribution_type": "solution",
                "github_handle": "TerenceTao",
                "pr_author": "mallory",
                "models_or_engines": ["test"],
                "summary": "Spoofed handle submission.",
                "date": "2026-11-30",
            },
            submission_sha256="a" * 64,
        )
        r_unverified = sl.Result(
            path="submissions/solutions/MATH-10170/someone-flag.json",
            data={
                "problem_id": "MATH-10170",
                "contribution_type": "spec_audit",
                "github_handle": "SomePerson",
                "attribution_verified": False,
                "models_or_engines": ["test"],
                "summary": "Explicitly unverified attribution.",
                "date": "2026-11-30",
            },
            submission_sha256="b" * 64,
        )
        r_valid = sl.Result(
            path="submissions/solutions/MATH-10170/alice-ok.json",
            data={
                "problem_id": "MATH-10170",
                "contribution_type": "spec_audit",
                "github_handle": "Alice",
                "pr_author": "alice",
                "models_or_engines": ["test"],
                "summary": "Valid matched attribution.",
                "date": "2026-11-30",
            },
            submission_sha256="c" * 64,
        )
        entries = bc.contributor_entries([r_mismatch, r_unverified, r_valid], bc.Signer())
        by_handle = {e["handle"]: e for e in entries}
        self.assertNotIn("TerenceTao", by_handle)
        self.assertNotIn("SomePerson", by_handle)
        self.assertIn("unattributed", by_handle)
        self.assertEqual(by_handle["unattributed"]["points"], 0)
        self.assertIsNone(by_handle["unattributed"]["avatar_url"])
        self.assertEqual(by_handle["unattributed"]["badge"], "Unattributed")
        self.assertEqual(by_handle["Alice"]["points"], sl.POINTS["spec_audit"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
