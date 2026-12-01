#!/usr/bin/env python3
"""Tests for independent statement reviews and reviewer registry (Phase 4.2)."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402


class StatementReviewTests(unittest.TestCase):
    def test_statement_reviews_and_reviewers_json_exist_and_valid(self) -> None:
        sr = json.loads((ROOT / "web" / "data" / "statement_reviews.json").read_text(encoding="utf-8"))
        self.assertIsInstance(sr.get("reviews"), list)
        self.assertTrue(sr.get("note"))

        rr = json.loads((ROOT / "web" / "data" / "reviewers.json").read_text(encoding="utf-8"))
        self.assertIsInstance(rr.get("reviewers"), list)
        self.assertIn("conflict_of_interest", rr.get("policy", {}))

        audit_doc = ROOT / "audits" / "2026-11-30-statement-fidelity-audit.md"
        self.assertTrue(audit_doc.is_file())

    def test_self_review_is_ignored(self) -> None:
        reviews = {
            "submissions/solutions/MATH-1/alice-proof.json": [
                {"submission_path": "submissions/solutions/MATH-1/alice-proof.json", "reviewer": "Alice", "verdict": "faithful"}
            ]
        }
        status = bc.resolve_statement_review(
            "submissions/solutions/MATH-1/alice-proof.json",
            "alice",
            reviews,
            {},
        )
        self.assertEqual(status, "unreviewed")

    def test_independent_review_and_dispute_precedence(self) -> None:
        path = "submissions/solutions/MATH-1/alice-proof.json"
        ok_reviews = {
            path: [{"submission_path": path, "reviewer": "bob", "verdict": "faithful"}]
        }
        self.assertEqual(bc.resolve_statement_review(path, "alice", ok_reviews, {}), "independent")

        disputed_reviews = {
            path: [
                {"submission_path": path, "reviewer": "bob", "verdict": "faithful"},
                {"submission_path": path, "reviewer": "carol", "verdict": "not_faithful"},
            ]
        }
        self.assertEqual(bc.resolve_statement_review(path, "alice", disputed_reviews, {}), "disputed")

    def test_self_documented_fallback(self) -> None:
        path = "submissions/solutions/MATH-1/alice-proof.json"
        self.assertEqual(
            bc.resolve_statement_review(path, "alice", {}, {"statement_fidelity": {"matches_catalog": True}}),
            "self_documented",
        )


if __name__ == "__main__":
    unittest.main()
