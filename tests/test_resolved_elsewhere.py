#!/usr/bin/env python3
"""Tests for resolved_elsewhere catalog triage and new-claim guard (audit item 12)."""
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


class ResolvedElsewhereTests(unittest.TestCase):
    def test_wiki_recently_solved_block_marked_resolved_elsewhere(self) -> None:
        cat = sl.catalog()
        for num in range(10488, 10534):
            pid = f"MATH-{num}"
            self.assertIn(pid, cat)
            prob = cat[pid]
            self.assertEqual(prob.get("status"), "resolved_elsewhere", pid)
            meta = prob.get("resolved_elsewhere")
            self.assertIsInstance(meta, dict, pid)
            for key in ("reason", "source", "marked_on"):
                self.assertTrue(meta.get(key), f"{pid} missing resolved_elsewhere.{key}")

    def test_known_proof_title_entries_marked_resolved_elsewhere(self) -> None:
        cat = sl.catalog()
        for pid in ("FORM-21984", "FORM-21985", "FORM-21995", "FORM-22091"):
            self.assertEqual(cat[pid].get("status"), "resolved_elsewhere", pid)

    def test_progress_counts_resolved_elsewhere_outside_open(self) -> None:
        summary = bc.progress_summary([], [])
        # 2 external Lean resolutions (MATH-10361, MATH-10362) + 134 resolved_elsewhere = 136
        self.assertEqual(summary["solved_externally"], 136)
        self.assertEqual(summary["evidence_ladder"]["resolved_elsewhere"], 136)
        self.assertEqual(
            sum(summary["evidence_ladder"].values()),
            summary["total_problems"],
        )

    def test_new_solution_claim_on_resolved_elsewhere_is_refused(self) -> None:
        res = sl.Result(
            path="submissions/solutions/MATH-10488/alice-fake-claim.json",
            ok=True,
            data={
                "problem_id": "MATH-10488",
                "contribution_type": "solution",
                "github_handle": "alice",
                "date": "2026-12-01",
                "summary": "synthetic test",
                "models_or_engines": ["lean4"],
            },
        )
        vs.apply_claim_guard([res], base=None)
        self.assertFalse(res.ok)
        self.assertTrue(any("resolved_elsewhere" in e for e in res.errors), res.errors)

    def test_spec_audit_on_resolved_elsewhere_still_allowed(self) -> None:
        res = sl.Result(
            path="submissions/solutions/MATH-10488/alice-audit.json",
            ok=True,
            data={
                "problem_id": "MATH-10488",
                "contribution_type": "spec_audit",
                "github_handle": "alice",
                "date": "2026-12-01",
                "summary": "synthetic audit",
                "spec_issue": "Note that MATH-10488 was already disproved externally.",
                "models_or_engines": ["human"],
            },
        )
        vs.apply_claim_guard([res], base=None)
        self.assertFalse(any("resolved_elsewhere" in e for e in res.errors), res.errors)


if __name__ == "__main__":
    unittest.main()
