#!/usr/bin/env python3
"""Unit tests for Block 3 strict wet-lab candidate readiness criteria and seed table."""
from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.submission_lib import catalog
from tools.wetlab_readiness import (
    COST_CLASSES,
    SEED_PATH,
    evaluate_wetlab_candidate,
    load_and_validate_seed,
)


def _emp_problem(
    pid: str,
    title: str,
    statement: str,
    domain: str = "Life Sciences",
    tier: str = "tier3_hybrid_lab",
    adapter: str = "protocol_peer_review",
) -> dict:
    return {
        "id": pid,
        "title": title,
        "domain": domain,
        "field": "Biology",
        "status": "open",
        "statement": statement,
        "verification": {"tier": tier, "adapter": adapter},
    }


class WetLabReadinessTests(unittest.TestCase):
    def test_rejects_soc_hybrid_lab_fixture(self) -> None:
        prob = _emp_problem(
            "SOC-9001",
            "Social trust interventions in urban neighborhoods",
            "How do community micro-grants alter long-term neighborhood civic trust and gene expression proxies in surveys?",
            domain="Social Sciences",
        )
        row = {
            "problem_id": "SOC-9001",
            "target": "civic trust",
            "assay_type": "bulk RNA-seq",
            "cost_class": "clinical_cohort",
            "reason": "Empirical hybrid-lab tag present on sociology entry.",
            "source": 'Catalog SOC-9001 statement: "alter long-term neighborhood civic trust"',
        }
        errs = evaluate_wetlab_candidate(prob, row)
        self.assertTrue(errs, "SOC hybrid-lab fixture must be rejected")
        self.assertTrue(any("criterion 2" in e for e in errs), errs)

    def test_rejects_chemistry_dft_fixture(self) -> None:
        prob = _emp_problem(
            "CHEM-9001",
            "Universal DFT exchange-correlation functional for transition metals",
            "Design an analytical density functional satisfying exact physical constraints on transition-metal reaction energies.",
            domain="Physical Sciences",
        )
        row = {
            "problem_id": "CHEM-9001",
            "target": "transition-metal exchange-correlation",
            "assay_type": "mass spectrometry",
            "cost_class": "benchtop_cell_line",
            "reason": "Attempts to tag a DFT chemistry problem as a wet-lab cellular candidate.",
            "source": 'Catalog CHEM-9001 statement: "density functional satisfying exact physical constraints"',
        }
        errs = evaluate_wetlab_candidate(prob, row)
        self.assertTrue(errs, "Chemistry DFT fixture must be rejected")
        self.assertTrue(any("criterion 2" in e for e in errs), errs)

    def test_rejects_bare_open_question_in_cardiology_fixture(self) -> None:
        prob = _emp_problem(
            "HLTH-9001",
            "Open questions in cardiology",
            "Open question in cardiology.",
            domain="Health Sciences",
        )
        row = {
            "problem_id": "HLTH-9001",
            "target": "cardiology",
            "assay_type": "flow cytometry",
            "cost_class": "clinical_cohort",
            "reason": "Broad disease-care placeholder without a specific molecular target.",
            "source": 'Catalog HLTH-9001 statement: "Open question in cardiology."',
        }
        errs = evaluate_wetlab_candidate(prob, row)
        self.assertTrue(errs, "Bare open-question cardiology fixture must be rejected")
        self.assertTrue(any("criterion 2" in e for e in errs), errs)

    def test_rejects_hype_and_non_empirical_fixtures(self) -> None:
        prob = _emp_problem(
            "BIO-9002",
            "Modulation of GPNMB surface expression in human thyroid carcinoma cells",
            "Identify genetic or small-molecule perturbations that increase GPNMB surface antigen expression on human B-CPAP thyroid carcinoma cells.",
            tier="tier2_benchmark",
            adapter="exact_numeric",
        )
        row = {
            "problem_id": "BIO-9002",
            "target": "GPNMB surface antigen",
            "assay_type": "flow cytometry for surface GPNMB",
            "cost_class": "benchtop_cell_line",
            "reason": "CellGemma-ready and experimentally confirmed cellular surface antigen modulation problem.",
            "source": 'Catalog BIO-9002 statement: "increase GPNMB surface antigen expression on human B-CPAP"',
        }
        errs = evaluate_wetlab_candidate(prob, row)
        self.assertTrue(any("criterion 1" in e for e in errs), errs)
        self.assertTrue(any("criterion 7" in e for e in errs), errs)

    def test_accepts_well_specified_human_cell_line_gene_assay_fixture(self) -> None:
        prob = _emp_problem(
            "BIO-9003",
            "Modulation of CD274 (PD-L1) surface expression in human K562 cells",
            "Identify CRISPR knockouts or small molecules that alter CD274 (PD-L1) surface antigen expression in human K562 cells under interferon-gamma stimulation.",
        )
        row = {
            "problem_id": "BIO-9003",
            "target": "CD274 (PD-L1) surface antigen in human K562 cells",
            "assay_type": "flow cytometry and bulk RNA-seq in K562 cells with vehicle/non-targeting controls",
            "cost_class": "benchtop_cell_line",
            "cost_justification": "Immortalized human K562 cell line with standard flow cytometry and RNA-seq readouts.",
            "reason": "Empirical cellular perturbation question naming a concrete human cell line (K562) and surface antigen (CD274) informable by perturbation-transcriptome modeling.",
            "source": 'Catalog BIO-9003 statement: "alter CD274 (PD-L1) surface antigen expression in human K562 cells"',
        }
        errs = evaluate_wetlab_candidate(prob, row)
        self.assertEqual(errs, [], f"Expected valid fixture to pass, got: {errs}")

    def test_checked_in_seed_exists_in_catalog_and_passes_criteria(self) -> None:
        cat = catalog()
        rows, errs = load_and_validate_seed(SEED_PATH, cat=cat)
        self.assertEqual(errs, [], f"Seed validation errors: {errs}")
        for row in rows:
            pid = row["problem_id"]
            self.assertIn(pid, cat)
            self.assertIn(row["cost_class"], COST_CLASSES)
            # Formal status must never be elevated to solved or verified_in_silico
            self.assertNotIn(cat[pid].get("status"), ("solved", "verified_in_silico"))

    def test_empty_seed_set_is_allowed_without_crash(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            empty_seed = pathlib.Path(tmp) / "empty_seed.json"
            empty_seed.write_text(
                json.dumps({"schema_version": "1.0", "candidates": []}),
                encoding="utf-8",
            )
            rows, errs = load_and_validate_seed(empty_seed, cat={})
            self.assertEqual(rows, [])
            self.assertEqual(errs, [])

    def test_cli_check_passes_on_repo_seed(self) -> None:
        res = subprocess.run(
            [sys.executable, str(ROOT / "tools" / "wetlab_readiness.py"), "--check"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        self.assertIn("OK:", res.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
