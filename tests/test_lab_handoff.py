#!/usr/bin/env python3
"""Unit tests for Block 5 lab-partner handoff and lab_confirmation upgrade path."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "cellgemma"))

import build_community as bc
import export_handoff as eh
import submission_lib as sl


def _card() -> dict:
    return {
        "prediction": "Lithium 1 mM alters GSK3B-regulated transcriptional targets >= 1.5x at 24h.",
        "falsification_criterion": "Fold change < 1.2x vs vehicle across n=3 biological replicates.",
        "minimal_protocol": "Treat primary human cells with 1 mM LiCl vs vehicle for 24h; bulk RNA-seq.",
    }


def _cell_response_block() -> dict:
    return {
        "model_id": "google/cellgemma-e4b",
        "model_revision": "6212145e0131d3744171739ea5232afc6aaa7c76",
        "cell_system": "Human primary neurons",
        "perturbation_type": "small_molecule",
        "perturbation": "lithium 1 mM",
        "artifact_hashes": {"prompt.txt": "a" * 64, "raw_output.txt": "b" * 64},
        "command": "python scripts/cellgemma/run_prediction.py --input fixture.json",
    }


class LabHandoffAndUpgradeTests(unittest.TestCase):
    def test_confirmation_against_cardless_cell_response_prediction_fails(self) -> None:
        pid = "BIO-10014"
        prob_dir = ROOT / "submissions" / "solutions" / pid
        created = not prob_dir.exists()
        pred_path = prob_dir / "alice-ci-cardless-cr.json"
        conf_path = prob_dir / "lab-ci-cardless-conf.json"
        try:
            prob_dir.mkdir(parents=True, exist_ok=True)
            pred_path.write_text(
                json.dumps({
                    "schema_version": "1.0",
                    "problem_id": pid,
                    "contribution_type": "cell_response_prediction",
                    "github_handle": "alice-ci",
                    "models_or_engines": ["google/cellgemma-e4b"],
                    "summary": "Cardless in-silico prediction fixture.",
                    "date": "2026-12-01",
                    "cell_response": _cell_response_block(),
                }),
                encoding="utf-8",
            )
            conf_path.write_text(
                json.dumps({
                    "schema_version": "1.0",
                    "problem_id": pid,
                    "contribution_type": "lab_confirmation",
                    "github_handle": "lab-ci",
                    "models_or_engines": ["bench"],
                    "summary": "Attempting to confirm a card-less cell_response_prediction.",
                    "date": "2026-12-01",
                    "lab_confirmation": {
                        "outcome": "confirmed",
                        "evidence_doi": "10.5281/zenodo.99999999",
                        "lab_or_authors": "Independent Validation Lab",
                        "prediction_ref": f"{pid}/alice-ci-cardless-cr",
                    },
                }),
                encoding="utf-8",
            )
            res = sl.check_submission(conf_path, lambda _: None, run_verifiers=False)
            self.assertFalse(res.ok, "Confirmation against card-less cell_response_prediction must fail")
            self.assertTrue(any("prediction_card" in e for e in res.errors), res.errors)
        finally:
            pred_path.unlink(missing_ok=True)
            conf_path.unlink(missing_ok=True)
            if created and prob_dir.exists() and not any(prob_dir.iterdir()):
                prob_dir.rmdir()

    def test_confirmation_against_card_bearing_cell_response_succeeds_and_bumps_track(self) -> None:
        pid = "BIO-10014"
        prob_dir = ROOT / "submissions" / "solutions" / pid
        created = not prob_dir.exists()
        pred_path = prob_dir / "alice-ci-cardbearing-cr.json"
        conf_path = prob_dir / "lab-ci-cardbearing-conf.json"
        try:
            prob_dir.mkdir(parents=True, exist_ok=True)
            pred_data = {
                "schema_version": "1.0",
                "problem_id": pid,
                "contribution_type": "cell_response_prediction",
                "github_handle": "alice-ci",
                "models_or_engines": ["google/cellgemma-e4b"],
                "summary": "Card-bearing in-silico prediction fixture.",
                "date": "2026-12-01",
                "cell_response": _cell_response_block(),
                "prediction_card": _card(),
            }
            conf_data = {
                "schema_version": "1.0",
                "problem_id": pid,
                "contribution_type": "lab_confirmation",
                "github_handle": "lab-ci",
                "models_or_engines": ["bench"],
                "summary": "Bench RNA-seq confirmed the card-bearing prediction.",
                "date": "2026-12-01",
                "lab_confirmation": {
                    "outcome": "confirmed",
                    "evidence_doi": "10.5281/zenodo.99999999",
                    "lab_or_authors": "Independent Validation Lab",
                    "prediction_ref": f"{pid}/alice-ci-cardbearing-cr",
                },
            }
            pred_path.write_text(json.dumps(pred_data), encoding="utf-8")
            conf_path.write_text(json.dumps(conf_data), encoding="utf-8")

            res = sl.check_submission(conf_path, lambda _: None, run_verifiers=False)
            self.assertTrue(res.ok, f"Expected card-bearing confirmation to pass, errors={res.errors}")

            # Verify empirical track bumps status & counts with co-credit and does NOT mark solved.
            r_pred = sl.Result(path=sl.rel(pred_path), ok=True, data=pred_data)
            r_conf = sl.Result(path=sl.rel(conf_path), ok=True, data=conf_data)
            emp = bc.empirical_track([r_pred, r_conf])
            self.assertEqual(emp["counts"]["predictions"], 1)
            self.assertEqual(emp["counts"]["confirmations"], 1)
            self.assertEqual(emp["counts"]["experimentally_confirmed"], 1)
            self.assertNotIn("solved", emp["counts"])
            self.assertEqual(emp["problems"][0]["empirical_status"], "experimentally_confirmed")
            self.assertEqual(
                emp["confirmations"][0]["credit"],
                "Predicted by alice-ci · Confirmed by Independent Validation Lab",
            )
        finally:
            pred_path.unlink(missing_ok=True)
            conf_path.unlink(missing_ok=True)
            if created and prob_dir.exists() and not any(prob_dir.iterdir()):
                prob_dir.rmdir()

    def test_handoff_bundle_has_protocol_hashes_license_and_no_clinical_use_claims(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = pathlib.Path(tmp)
            sol_dir = tmp_path / "submissions" / "solutions" / "BIO-10014"
            sol_dir.mkdir(parents=True)
            (sol_dir / "alice-lithium.json").write_text(
                json.dumps({
                    "schema_version": "1.0",
                    "problem_id": "BIO-10014",
                    "contribution_type": "cell_response_prediction",
                    "github_handle": "alice",
                    "models_or_engines": ["google/cellgemma-e4b"],
                    "summary": "In-silico lithium response prediction with card.",
                    "date": "2026-12-01",
                    "cell_response": _cell_response_block(),
                    "prediction_card": _card(),
                }),
                encoding="utf-8",
            )
            seed = tmp_path / "seed.json"
            seed.write_text(
                json.dumps({
                    "candidates": [{
                        "problem_id": "BIO-10014",
                        "target": "lithium",
                        "assay_type": "bulk RNA-seq",
                        "cost_class": "primary_cells",
                        "reason": "Empirical small-molecule drug mechanism problem.",
                        "source": 'Catalog quote: "lithium, thalidomide, and ketamine"',
                    }]
                }),
                encoding="utf-8",
            )
            export_data = eh.build_export_from_submissions(tmp_path / "submissions", seed_path=seed)
            out = eh.extract_handoff_bundles(
                export_data,
                problem_id="BIO-10014",
                cost_class="primary_cells",
                assay="RNA-seq",
                status="wet_lab_ready",
            )

        self.assertEqual(out["count"], 1)
        bundle = out["bundles"][0]
        self.assertEqual(bundle["problem_id"], "BIO-10014")
        self.assertEqual(bundle["cost_class"], "primary_cells")
        self.assertIn("LICENSE-DATA", bundle["license_data"])
        self.assertEqual(len(bundle["prediction_cards"]), 1)
        card = bundle["prediction_cards"][0]
        self.assertIn("minimal_protocol", card)
        self.assertIn("falsification_criterion", card)
        self.assertEqual(card["artifact_hashes"]["prompt.txt"], "a" * 64)
        self.assertIn("run_prediction.py", card["command"])

        serialized = json.dumps(out).lower()
        self.assertIn("not for clinical use", serialized)
        self.assertIn("not lab results", serialized)
        self.assertNotIn("approved for clinical use", serialized)
        self.assertNotIn("ready for patients", serialized)

    def test_contributing_has_for_experimental_labs_subsection(self) -> None:
        text = (ROOT / "CONTRIBUTING.md").read_text(encoding="utf-8")
        self.assertIn("### For experimental labs", text)
        self.assertIn("--type lab_confirmation", text)
        self.assertIn("wetlab_export.json", text)
        self.assertIn("LICENSE-DATA", text)
        self.assertIn("partially_confirmed", text)
        self.assertIn("not for clinical use", text.lower())


if __name__ == "__main__":
    unittest.main(verbosity=2)
