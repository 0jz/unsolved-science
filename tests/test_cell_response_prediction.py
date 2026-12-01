#!/usr/bin/env python3
"""Unit tests for Block 1: cell_response_prediction schema, provenance, hashes,
output shape, honesty label, empirical_track status, points, and ref integrity."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import unittest
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import cell_response_check as crc  # noqa: E402
import submission_lib as sl  # noqa: E402
import verify_submissions as vs  # noqa: E402

SCHEMA = sl.load_schema("submission.schema.json")
PID = "HLTH-20770"
HANDLE = "crptestalice"
LAB_HANDLE = "crptestlab"
PINNED_REV = "6212145e0131d3744171739ea5232afc6aaa7c76"
FAKE_WEIGHT_SHA = "a" * 64


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _card(**overrides: Any) -> dict[str, Any]:
    card = {
        "prediction": "Pretreating primary OPCs with compound X raises MBP+ differentiation >= 2x vs vehicle at day 14.",
        "falsification_criterion": "If day-14 MBP+ cell fraction is not significantly above vehicle (p >= 0.05 or fold-change < 1.2), prediction is refuted.",
        "minimal_protocol": "Primary human OPC culture treated with compound X vs vehicle, n>=3 wells, MBP immunofluorescence at day 14.",
    }
    card.update(overrides)
    return card


class CellResponsePredictionTests(unittest.TestCase):
    def setUp(self) -> None:
        self.created_files: list[pathlib.Path] = []
        self.created_dirs: list[pathlib.Path] = []

    def tearDown(self) -> None:
        for p in reversed(self.created_files):
            p.unlink(missing_ok=True)
        for d in sorted(self.created_dirs, key=lambda x: len(x.parts), reverse=True):
            if d.is_dir() and not any(d.iterdir()):
                d.rmdir()

    def _write_fixture(
        self,
        slug: str = "cellgemma-valid",
        *,
        stage1_text: str = "+GPNMB +HLA-A -MYC +CD274 -MKI67\n",
        stage2_obj: dict[str, Any] | None = None,
        override_crp: dict[str, Any] | None = None,
        extra_top: dict[str, Any] | None = None,
        override_stage1_sha: str | None = None,
    ) -> tuple[pathlib.Path, dict[str, Any]]:
        pdir = sl.SOLUTIONS_DIR / PID
        art_dir = pdir / "artifacts" / f"{HANDLE}-{slug}"
        art_dir.mkdir(parents=True, exist_ok=True)
        self.created_dirs.extend([art_dir, pdir / "artifacts", pdir])

        base_file = art_dir / "baseline_genes.txt"
        base_file.write_text("ACTB GAPDH EEF1A1 RPLP0 B2M MALAT1\n", encoding="utf-8")
        self.created_files.append(base_file)

        s1_file = art_dir / "stage1_residual_genes.txt"
        s1_bytes = stage1_text.encode("utf-8")
        s1_file.write_bytes(s1_bytes)
        self.created_files.append(s1_file)

        outputs: dict[str, Any] = {
            "stage1_residual_genes_file": f"artifacts/{HANDLE}-{slug}/stage1_residual_genes.txt",
            "stage1_residual_genes_sha256": override_stage1_sha or _sha(s1_bytes),
        }
        if stage2_obj is not None:
            s2_file = art_dir / "stage2_expression.json"
            s2_bytes = (json.dumps(stage2_obj, indent=2) + "\n").encode("utf-8")
            s2_file.write_bytes(s2_bytes)
            self.created_files.append(s2_file)
            outputs["stage2_expression_file"] = f"artifacts/{HANDLE}-{slug}/stage2_expression.json"
            outputs["stage2_expression_sha256"] = _sha(s2_bytes)

        crp: dict[str, Any] = {
            "model_id": "google/cellgemma-e4b",
            "revision": PINNED_REV,
            "license": "Apache-2.0",
            "weights": [
                {"path": "model-00001-of-00003.safetensors", "sha256": FAKE_WEIGHT_SHA},
                {"path": "decoders/tahoe/model.safetensors", "sha256": "b" * 64},
            ],
            "decoder_name": "tahoe",
            "decoder_rationale": "Small-molecule human cell-line perturbation matching Tahoe assay normalization.",
            "cell": {
                "line_or_type": "Human OPC baseline profile",
                "source": "Synthetic unit-test ranked top-1000 gene list",
                "baseline_genes_file": f"artifacts/{HANDLE}-{slug}/baseline_genes.txt",
            },
            "perturbation": {
                "kind": "small_molecule",
                "drug_name": "Panobinostat",
                "smiles": "Cc1[nH]c2ccccc2c1CCNCc1ccc(/C=C/C(=O)NO)cc1",
                "dose": "0.5 uM",
            },
            "sampling": {
                "do_sample": True,
                "temperature": 0.7,
                "max_new_tokens": 8192,
                "seed": 42,
            },
            "command": "python scripts/cellgemma/run_prediction.py --decoder tahoe --seed 42 --smiles 'Cc1...' --dose '0.5 uM'",
            "environment": {
                "python_version": "3.12.7",
                "requirements": "scripts/cellgemma/requirements.txt",
                "hardware": "NVIDIA RTX 4090 24GB",
                "dtype": "bfloat16",
            },
            "outputs": outputs,
            "honesty_label": crc.HONESTY_LABEL,
        }
        if override_crp:
            crp.update(override_crp)

        entry: dict[str, Any] = {
            "schema_version": "1.0",
            "problem_id": PID,
            "contribution_type": "cell_response_prediction",
            "github_handle": HANDLE,
            "models_or_engines": ["google/cellgemma-e4b"],
            "summary": "Synthetic unit-test CellGemma residual DEG prediction (computational prediction, not a lab result).",
            "date": "2026-12-01",
            "cell_response_prediction": crp,
        }
        if extra_top:
            entry.update(extra_top)

        sub_path = pdir / f"{HANDLE}-{slug}.json"
        sub_path.write_text(json.dumps(entry, indent=2) + "\n", encoding="utf-8")
        self.created_files.append(sub_path)
        return sub_path, entry

    def test_valid_fixture_with_stage1_and_stage2_passes(self) -> None:
        sub_path, _ = self._write_fixture(
            "valid-both",
            stage2_obj={
                "genes": ["GPNMB", "HLA-A", "MYC"],
                "predicted_expression": [4.2, 3.8, 1.1],
                "lfc": [2.1, 0.9, -1.4],
            },
        )
        res = sl.check_submission(sub_path, lambda _pid: None)
        self.assertTrue(res.ok, res.errors)
        self.assertTrue(any("computational prediction, not a lab result" in h.lower() for h in res.human_review))

    def test_rejects_mutable_revision_missing_seed_missing_smiles_bad_hash_and_prose(self) -> None:
        # 1. Mutable revision ("main")
        p1, _ = self._write_fixture("bad-rev", override_crp={"revision": "main"})
        self.assertFalse(sl.check_submission(p1, lambda _pid: None).ok)

        # 2. Missing seed
        p2, _ = self._write_fixture(
            "no-seed",
            override_crp={"sampling": {"do_sample": True, "temperature": 0.7, "max_new_tokens": 128}},
        )
        self.assertFalse(sl.check_submission(p2, lambda _pid: None).ok)

        # 3. Missing SMILES for small_molecule
        p3, _ = self._write_fixture(
            "no-smiles",
            override_crp={"perturbation": {"kind": "small_molecule", "drug_name": "Panobinostat", "dose": "0.5 uM"}},
        )
        res3 = sl.check_submission(p3, lambda _pid: None)
        self.assertFalse(res3.ok)
        self.assertTrue(any("smiles" in e.lower() for e in res3.errors), res3.errors)

        # 4. Bad weight hash
        p4, _ = self._write_fixture(
            "bad-hash",
            override_crp={"weights": [{"path": "model.safetensors", "sha256": "not-hex"}]},
        )
        self.assertFalse(sl.check_submission(p4, lambda _pid: None).ok)

        # 5. Artifact hash mismatch
        p5, _ = self._write_fixture("sha-mismatch", override_stage1_sha="0" * 64)
        res5 = sl.check_submission(p5, lambda _pid: None)
        self.assertFalse(res5.ok)
        self.assertTrue(any("mismatch" in e.lower() for e in res5.errors), res5.errors)

        # 6. Path traversal
        p6, _ = self._write_fixture(
            "path-escape",
            override_crp={
                "cell": {
                    "line_or_type": "OPC",
                    "source": "test",
                    "baseline_genes_file": "artifacts/../../README.md",
                }
            },
        )
        self.assertFalse(sl.check_submission(p6, lambda _pid: None).ok)

        # 7. Prose output instead of +GENE/-GENE tokens
        p7, _ = self._write_fixture(
            "prose-out",
            stage1_text="The drug increases GPNMB expression significantly in treated cells.\n",
        )
        res7 = sl.check_submission(p7, lambda _pid: None)
        self.assertFalse(res7.ok)
        self.assertTrue(any("residual gene tokens" in e.lower() for e in res7.errors), res7.errors)

        # 8. Missing/wrong honesty label
        p8, _ = self._write_fixture("bad-honesty", override_crp={"honesty_label": "Confirmed cure"})
        self.assertFalse(sl.check_submission(p8, lambda _pid: None).ok)

        # 9. 4-bit dtype without benchmark caveat in summary
        p9, _ = self._write_fixture(
            "bad-4bit",
            override_crp={
                "environment": {
                    "python_version": "3.12.7",
                    "requirements": "scripts/cellgemma/requirements.txt",
                    "hardware": "T4 16GB",
                    "dtype": "4bit",
                }
            },
        )
        res9 = sl.check_submission(p9, lambda _pid: None)
        self.assertFalse(res9.ok)
        self.assertTrue(any("4-bit" in e or "4bit" in e for e in res9.errors), res9.errors)

    def test_points_and_empirical_status_progression_without_double_counting(self) -> None:
        # Existing POINTS unchanged + cell_response_prediction = 30
        self.assertEqual(sl.POINTS["solution"], 500)
        self.assertEqual(sl.POINTS["milestone"], 150)
        self.assertEqual(sl.POINTS["lab_confirmation"], 150)
        self.assertEqual(sl.POINTS["wet_lab_prediction"], 80)
        self.assertEqual(sl.POINTS["spec_audit"], 50)
        self.assertEqual(sl.POINTS["reduction"], 40)
        self.assertEqual(sl.POINTS["cell_response_prediction"], 30)
        self.assertEqual(sl.POINTS["dead_end"], 20)
        self.assertEqual(sl.POINTS["replication"], 40)

        # Card-less cell_response_prediction -> computational_candidates (NOT wet_lab_ready), 30 pts, 0 solved
        p_alone, d_alone = self._write_fixture("alone")
        r_alone = sl.Result(path=sl.rel(p_alone), ok=True, data=d_alone)
        emp = bc.empirical_track([r_alone])
        self.assertEqual(emp["counts"]["computational_candidates"], 1)
        self.assertEqual(emp["counts"]["wet_lab_ready"], 0)
        self.assertEqual(emp["counts"]["computational_predictions"], 1)
        self.assertEqual(emp["problems"][0]["empirical_status"], "computational_candidates")
        self.assertEqual(bc.progress_summary([r_alone], [])["solved"], 0)
        people = bc.contributor_entries([r_alone], bc.Signer())
        self.assertEqual(people[0]["points"], 30)

        # Attached complete prediction_card -> wet_lab_ready, points stay 30 (never 30+80), 0 solved
        p_card, d_card = self._write_fixture("with-card", extra_top={"prediction_card": _card()})
        r_card = sl.Result(path=sl.rel(p_card), ok=True, data=d_card)
        emp_card = bc.empirical_track([r_card])
        self.assertEqual(emp_card["counts"]["wet_lab_ready"], 1)
        self.assertEqual(emp_card["problems"][0]["empirical_status"], "wet_lab_ready")
        self.assertEqual(bc.contributor_entries([r_card], bc.Signer())[0]["points"], 30)
        self.assertEqual(bc.progress_summary([r_card], [])["solved"], 0)

        # Separate wet_lab_prediction linked via computational_support_ref -> validates & scores 30 + 80
        wl_path = sl.SOLUTIONS_DIR / PID / f"{HANDLE}-linked-card.json"
        wl_data = {
            "schema_version": "1.0",
            "problem_id": PID,
            "contribution_type": "wet_lab_prediction",
            "github_handle": HANDLE,
            "models_or_engines": ["google/cellgemma-e4b"],
            "summary": "Bench-ready Testable Prediction Card linked to computational support.",
            "date": "2026-12-01",
            "prediction_card": _card(computational_support_ref=f"{PID}/{HANDLE}-alone"),
        }
        wl_path.write_text(json.dumps(wl_data, indent=2) + "\n", encoding="utf-8")
        self.created_files.append(wl_path)
        res_wl = sl.check_submission(wl_path, lambda _pid: None)
        self.assertTrue(res_wl.ok, res_wl.errors)
        r_wl = sl.Result(path=sl.rel(wl_path), ok=True, data=wl_data)
        self.assertEqual(bc.contributor_entries([r_alone, r_wl], bc.Signer())[0]["points"], 110)

    def test_lab_confirmation_rejects_cardless_and_accepts_card_bearing_cell_response(self) -> None:
        p_alone, _ = self._write_fixture("ref-cardless")
        p_card, _ = self._write_fixture("ref-with-card", extra_top={"prediction_card": _card()})

        def _make_conf(slug: str, ref: str) -> pathlib.Path:
            cpath = sl.SOLUTIONS_DIR / PID / f"{LAB_HANDLE}-{slug}.json"
            cpath.write_text(json.dumps({
                "schema_version": "1.0",
                "problem_id": PID,
                "contribution_type": "lab_confirmation",
                "github_handle": LAB_HANDLE,
                "models_or_engines": ["wet-lab"],
                "summary": "Independent experimental test of the prediction card.",
                "date": "2026-12-01",
                "lab_confirmation": {
                    "outcome": "confirmed",
                    "evidence_doi": "10.5281/zenodo.24686487",
                    "lab_or_authors": "Independent Lab",
                    "prediction_ref": ref,
                },
            }, indent=2) + "\n", encoding="utf-8")
            self.created_files.append(cpath)
            return cpath

        c_bad = _make_conf("bad-ref", f"{PID}/{p_alone.stem}")
        res_bad = sl.check_submission(c_bad, lambda _pid: None)
        self.assertFalse(res_bad.ok)
        self.assertTrue(any("prediction_card" in e for e in res_bad.errors), res_bad.errors)

        c_ok = _make_conf("ok-ref", f"{PID}/{p_card.stem}")
        res_ok = sl.check_submission(c_ok, lambda _pid: None)
        self.assertTrue(res_ok.ok, res_ok.errors)

    def test_submission_pr_editing_web_data_fails(self) -> None:
        bad = vs.check_no_web_data_in_submission_pr([
            f"submissions/solutions/{PID}/{HANDLE}-x.json",
            "web/data/empirical_track.json",
        ])
        self.assertEqual(len(bad), 1)
        self.assertFalse(bad[0].ok)

    def test_all_existing_submissions_still_validate(self) -> None:
        failed = []
        for path in sl.all_submission_files():
            if path.parent.parent.name != "solutions":
                continue
            data = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                errs = sl.validate_schema(data, SCHEMA)
                if errs:
                    failed.append(f"{sl.rel(path)}: {errs[:2]}")
        self.assertEqual(failed, [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
