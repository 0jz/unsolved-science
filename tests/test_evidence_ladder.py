#!/usr/bin/env python3
"""Tests for the canonical evidence ladder (audit item 8)."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402


class EvidenceLadderUnitTests(unittest.TestCase):
    def test_canonical_ladder_order_and_labels(self) -> None:
        self.assertEqual(
            sl.EVIDENCE_LADDER,
            (
                "machine_checked_solution",
                "machine_checked_partial",
                "formalized_known_result",
                "milestone",
                "claimed_unverified",
                "open",
                "resolved_elsewhere",
            ),
        )
        for level in sl.EVIDENCE_LADDER:
            self.assertIn(level, sl.EVIDENCE_LABELS)
            self.assertTrue(sl.EVIDENCE_LABELS[level])

    def test_evidence_level_for_mapping(self) -> None:
        base_sol = {"contribution_type": "solution"}
        self.assertEqual(sl.evidence_level_for(base_sol, kind="lean4"), "machine_checked_solution")
        self.assertEqual(sl.evidence_level_for(base_sol, kind="machine"), "machine_checked_solution")
        self.assertEqual(sl.evidence_level_for(base_sol, kind=None), "claimed_unverified")

        base_mile = {"contribution_type": "milestone"}
        self.assertEqual(sl.evidence_level_for(base_mile, kind="lean4"), "milestone")
        self.assertEqual(sl.evidence_level_for(base_mile, kind="machine"), "milestone")

        self.assertEqual(sl.evidence_level_for({"contribution_type": "spec_audit"}), "open")
        self.assertEqual(sl.evidence_level_for({"contribution_type": "dead_end"}), "open")

        # Triage overrides
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "solution", "triage": {"status": "supporting_lemmas"}},
                kind="lean4",
            ),
            "machine_checked_partial",
        )
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "solution", "triage": {"status": "partial_progress"}},
                kind="lean4",
            ),
            "machine_checked_partial",
        )
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "solution", "triage": {"status": "supporting_lemmas"}},
                kind=None,
            ),
            "claimed_unverified",
        )
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "solution", "triage": {"status": "formalized_known_result"}},
                kind="lean4",
            ),
            "formalized_known_result",
        )
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "milestone", "triage": {"status": "formalized_known_result"}},
                kind="machine",
            ),
            "formalized_known_result",
        )
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "solution", "triage": {"status": "dev_set_benchmark"}},
                kind="machine",
            ),
            "milestone",
        )
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "solution"},
                kind="machine",
                report={"claim_type": "dev_set_benchmark"},
            ),
            "milestone",
        )
        self.assertEqual(
            sl.evidence_level_for(
                {"contribution_type": "solution", "triage": {"status": "retracted"}},
                kind="lean4",
            ),
            "claimed_unverified",
        )

    def test_verified_showcase_emits_evidence_ladder(self) -> None:
        payload = bc.verified_showcase()
        self.assertEqual(tuple(payload["evidence_ladder"]), sl.EVIDENCE_LADDER)
        ev_counts = payload["evidence_counts"]
        self.assertEqual(sum(ev_counts.values()), payload["counts"]["total"])
        allowed_reviews = {"independent", "disputed", "self_documented", "unreviewed"}
        for entry in payload["entries"]:
            self.assertIn(entry["evidence_level"], sl.EVIDENCE_LADDER, entry)
            self.assertIn(entry["statement_review"], allowed_reviews, entry)

    def test_progress_summary_emits_canonical_ladder(self) -> None:
        # Synthetic minimal valid results covering every ladder rung
        def _res(pid: str, ctype: str, path: str, triage_status: str | None = None) -> sl.Result:
            data = {
                "problem_id": pid,
                "contribution_type": ctype,
                "github_handle": "alice",
                "date": "2026-11-30",
                "summary": "synthetic",
                "models_or_engines": ["lean4"],
            }
            if triage_status:
                data["triage"] = {"status": triage_status, "reason": "audit", "source": "test"}
            return sl.Result(path=path, ok=True, data=data, verifier_report={"ok": True})

        valid = [
            _res("CS-0001", "solution", "submissions/solutions/CS-0001/a.json"),
            _res("PHYS-0001", "solution", "submissions/solutions/PHYS-0001/b.json", "supporting_lemmas"),
            _res("PHYS-0002", "solution", "submissions/solutions/PHYS-0002/c.json", "formalized_known_result"),
            _res("HLTH-0001", "milestone", "submissions/solutions/HLTH-0001/d.json", "dev_set_benchmark"),
        ]
        summary = bc.progress_summary(valid, [])
        ladder = summary["evidence_ladder"]
        self.assertEqual(tuple(ladder.keys()), sl.EVIDENCE_LADDER)
        self.assertEqual(sum(ladder.values()), summary["total_problems"])
        self.assertEqual(ladder["machine_checked_solution"], 1)
        self.assertEqual(ladder["machine_checked_partial"], 1)
        self.assertEqual(ladder["formalized_known_result"], 1)
        self.assertEqual(ladder["milestone"], 1)

    def test_frontend_hooks_present(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        styles = (ROOT / "web" / "assets" / "styles.css").read_text(encoding="utf-8")
        self.assertIn("function vfEvidenceLevel(", app)
        self.assertIn("function vfEvidenceBadge(", app)
        self.assertIn("function setVfEvidence(", app)
        self.assertIn("vf_ev_machine_checked_solution", app)
        self.assertIn("vf_ev_machine_checked_partial", app)
        self.assertIn("vf_ev_formalized_known_result", app)
        self.assertIn(".vf-ev-machine_checked_partial", styles)
        self.assertIn(".vf-ev-formalized_known_result", styles)


if __name__ == "__main__":
    unittest.main()
