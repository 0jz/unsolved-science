#!/usr/bin/env python3
"""Unit tests for multi-tier credibility ranking (T0–T5)."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import compute_tiers as ct  # noqa: E402
import submission_lib as sl  # noqa: E402


GOOD_WRITEUP = """
# Problem Statement
We study a sharp energy inequality for spherical walls in PHYS-0005.

## Method
Using an explicit radial functional in Lean 4, we establish the lower bound.

## Limitations and Scope
This proof covers only the smooth spherical special case and does not settle the general problem.

## Reproduction
```bash
python tools/lean_check.py Proof.lean
```

## References
- [1] https://arxiv.org/abs/2401.00001
"""

OVERCLAIM_WRITEUP = """
# Problem Statement
We study a special case of PHYS-0005.

## Method
We construct a short Lean 4 identity and completely solve the open problem.

## Limitations
Scope note included here, yet we claim full solution to PHYS-0005.

## Reproduction
```bash
python tools/lean_check.py Proof.lean
```

## References
- https://arxiv.org/abs/2401.00001
"""


class MultiTierRankingTests(unittest.TestCase):
    def test_tiers_json_config_loads_exact_multipliers(self) -> None:
        cfg = ct.load_tier_config()
        expected = {"T0": 0.0, "T1": 1.0, "T2": 1.5, "T3": 2.0, "T4": 3.0, "T5": 4.0}
        for tid, mult in expected.items():
            self.assertIn(tid, cfg)
            self.assertEqual(float(cfg[tid]["multiplier"]), mult, tid)

    def test_orcid_checksum_and_rate_limit_fallback(self) -> None:
        # Real ISO 7064 Mod 11-2 valid ORCIDs (including check digit 'X')
        self.assertTrue(ct.validate_orcid_checksum("0000-0002-1825-0097"))
        self.assertTrue(ct.validate_orcid_checksum("0000-0001-5109-3700"))
        self.assertTrue(ct.validate_orcid_checksum("0000-0002-1694-233X"))
        # Wrong check digit / bad format
        self.assertFalse(ct.validate_orcid_checksum("0000-0002-1825-0098"))
        self.assertFalse(ct.validate_orcid_checksum("0000-0002-1825-009"))
        self.assertFalse(ct.validate_orcid_checksum("not-an-orcid"))

        # Graceful skip on HTTP 429 rate limit
        ok_429, msg_429 = ct.check_orcid(
            "0000-0002-1825-0097",
            offline=False,
            fetcher=lambda _u, _a: (429, "rate limited"),
        )
        self.assertTrue(ok_429, msg_429)
        self.assertIn("429", msg_429)

        # HTTP 404 rejects non-existent ORCID
        ok_404, _ = ct.check_orcid(
            "0000-0002-1825-0097",
            offline=False,
            fetcher=lambda _u, _a: (404, "not found"),
        )
        self.assertFalse(ok_404)

    def test_fake_doi_rejected_and_matching_doi_accepted(self) -> None:
        for fake in ("10.1234/fake-paper", "10.0000/test", "not-a-doi", ""):
            ok, _ = ct.check_doi(fake, expected_title="Spherical Wall Bound", offline=False)
            self.assertFalse(ok, fake)

        # Resolving 404 fails
        ok_404, _ = ct.check_doi(
            "10.5281/zenodo.99999999",
            expected_title="Spherical Wall Bound",
            offline=False,
            fetcher=lambda _u, _a: (404, "not found"),
        )
        self.assertFalse(ok_404)

        # Resolving 200 with unrelated title/author fails
        ok_mismatch, _ = ct.check_doi(
            "10.5281/zenodo.24686487",
            expected_title="Spherical Wall Bound",
            expected_author="alice",
            offline=False,
            fetcher=lambda _u, _a: (200, json.dumps({"title": "Unrelated Gardening Notes", "author": [{"family": "Bob"}]})),
        )
        self.assertFalse(ok_mismatch)

        # Resolving 200 with matching title passes
        ok_match, _ = ct.check_doi(
            "10.5281/zenodo.24686487",
            expected_title="Spherical Wall Bound",
            expected_author="alice",
            offline=False,
            fetcher=lambda _u, _a: (200, json.dumps({"title": "Sharp Spherical Wall Bound in Lean 4", "author": [{"family": "Alice"}]})),
        )
        self.assertTrue(ok_match)

    def test_overclaim_blocks_t2_but_never_lowers_below_t1(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sub_dir = pathlib.Path(td)
            art = sub_dir / "artifacts"
            art.mkdir()
            (art / "overclaim.md").write_text(OVERCLAIM_WRITEUP, encoding="utf-8")
            sub_path = sub_dir / "alice-test.json"
            data = {
                "problem_id": "PHYS-0005",
                "contribution_type": "milestone",
                "milestone_id": "PHYS-0005.M1",
                "github_handle": "alice",
                "paper": "artifacts/overclaim.md",
                "triage": {"status": "partial_progress", "reason": "partial", "source": "test"},
            }
            info = ct.compute_submission_tier(sub_path, data, kind="lean4", offline=True)
            self.assertEqual(info["tier"], "T1")
            self.assertEqual(info["multiplier"], 1.0)
            self.assertFalse(info["checks"]["paper_checklist"]["no_overclaim"])

    def test_self_review_and_unregistered_reviewer_rejected_full_ladder_t0_to_t5(self) -> None:
        with tempfile.TemporaryDirectory(dir=ROOT / "submissions" / "solutions") as td:
            sub_dir = pathlib.Path(td)
            art = sub_dir / "artifacts"
            art.mkdir()
            (art / "Proof.lean").write_text("theorem ok : 1 + 1 = 2 := rfl\n", encoding="utf-8")
            (art / "paper.md").write_text(GOOD_WRITEUP, encoding="utf-8")
            sub_path = sub_dir / "alice-full.json"
            sub_rel = sub_path.relative_to(ROOT).as_posix()

            base = {
                "schema_version": "1.0",
                "problem_id": "PHYS-0005",
                "contribution_type": "solution",
                "github_handle": "alice",
                "models_or_engines": ["lean4"],
                "summary": "Spherical wall energy inequality in Lean 4.",
                "date": "2026-12-01",
                "proof_file": "artifacts/Proof.lean",
            }
            # T0 (unverified solution)
            t0 = ct.compute_submission_tier(sub_path, base, kind=None, offline=True)
            self.assertEqual((t0["tier"], t0["multiplier"]), ("T0", 0.0))

            # T1 (machine-verified only)
            t1 = ct.compute_submission_tier(sub_path, base, kind="lean4", offline=True)
            self.assertEqual((t1["tier"], t1["multiplier"]), ("T1", 1.0))

            # T2 (+ documented write-up)
            d2 = {**base, "paper": "artifacts/paper.md"}
            t2 = ct.compute_submission_tier(sub_path, d2, kind="lean4", offline=True)
            self.assertEqual((t2["tier"], t2["multiplier"]), ("T2", 1.5))

            # T3 (+ valid ORCID)
            d3 = {**d2, "orcid": "0000-0002-1825-0097"}
            t3 = ct.compute_submission_tier(sub_path, d3, kind="lean4", offline=True)
            self.assertEqual((t3["tier"], t3["multiplier"]), ("T3", 2.0))

            # Self-review must NOT grant T4
            self_reviews = {sub_rel: [{"submission_path": sub_rel, "reviewer": "Alice", "verdict": "faithful"}]}
            t3_self = ct.compute_submission_tier(
                sub_path, d3, kind="lean4", reviews_by_path=self_reviews,
                registered_reviewers=frozenset({"alice", "bob"}), offline=True,
            )
            self.assertEqual(t3_self["tier"], "T3")

            # Unregistered reviewer must NOT grant T4
            unreg_reviews = {sub_rel: [{"submission_path": sub_rel, "reviewer": "stranger", "verdict": "faithful"}]}
            t3_unreg = ct.compute_submission_tier(
                sub_path, d3, kind="lean4", reviews_by_path=unreg_reviews,
                registered_reviewers=frozenset({"bob"}), offline=True,
            )
            self.assertEqual(t3_unreg["tier"], "T3")

            # Registered independent reviewer grants T4 (3.0x)
            good_reviews = {sub_rel: [{"submission_path": sub_rel, "reviewer": "bob", "verdict": "faithful"}]}
            t4 = ct.compute_submission_tier(
                sub_path, d3, kind="lean4", reviews_by_path=good_reviews,
                registered_reviewers=frozenset({"bob"}), offline=True,
            )
            self.assertEqual((t4["tier"], t4["multiplier"]), ("T4", 3.0))

            # T5 (+ verified DOI from registry or doi.org match) -> 4.0x
            d5 = {**d3, "doi": "10.5281/zenodo.24686487"}
            t5 = ct.compute_submission_tier(
                sub_path, d5, kind="lean4", problem_title="Spherical wall bound",
                reviews_by_path=good_reviews, registered_reviewers=frozenset({"bob"}),
                known_dois={sub_rel: "10.5281/zenodo.24686487"}, offline=True,
            )
            self.assertEqual((t5["tier"], t5["multiplier"]), ("T5", 4.0))

            # Verify leaderboard points = base * multiplier (T2 -> 500 * 1.5 = 750)
            res_t2 = sl.Result(path=sub_rel, ok=True, data=d2, submission_sha256="b" * 64)
            people = bc.contributor_entries([res_t2], bc.Signer())
            self.assertEqual(len(people), 1)
            self.assertEqual(people[0]["points"], 750)
            self.assertEqual(people[0]["highest_tier"], "T2")

    def test_ui_and_docs_expose_tiers_and_filters(self) -> None:
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        self.assertIn("function credibilityTierBadge(", app)
        self.assertIn("T2+ only", app)
        self.assertIn("T4+ only", app)
        meth = (ROOT / "web" / "methodology" / "index.html").read_text(encoding="utf-8")
        self.assertIn("Multi-Tier Credibility Ranking", meth)
        self.assertIn("web/data/tiers.json", meth)
        self.assertIn("tiers.json", (ROOT / "web" / "agent.txt").read_text(encoding="utf-8"))
        self.assertIn("tiers.json", (ROOT / "web" / "llms.txt").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
