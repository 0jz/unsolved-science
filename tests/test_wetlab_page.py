#!/usr/bin/env python3
"""Unit tests for Block 4 (/wet-lab/ page and deploy-generated wetlab_export.json)."""
from __future__ import annotations

import json
import pathlib
import re
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "tools"))

import build_community as bc
import submission_lib as sl

ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
ISO_UTC_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")


def _result(path: str, data: dict) -> sl.Result:
    r = sl.Result(path=path)
    r.ok = True
    r.data = data
    return r


class WetLabPageAndExportTests(unittest.TestCase):
    def test_empty_submissions_yields_zeros_and_fresh_iso_timestamps(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing_seed = pathlib.Path(tmp) / "does_not_exist.json"
            emp = bc.empirical_track([])
            exp = bc.wetlab_export([], empirical=emp, seed_path=missing_seed)

        self.assertRegex(emp["updated_at"], ISO_DATE_RE)
        self.assertNotEqual(emp["updated_at"], "2026-11-28")
        self.assertRegex(exp["generated_at"], ISO_UTC_RE)
        self.assertIn("not lab results", exp["note"].lower())
        self.assertIn("not for clinical use", exp["note"].lower())
        self.assertEqual(exp["counts"]["candidates"], 0)
        self.assertEqual(exp["counts"]["cell_response_predictions"], 0)
        self.assertEqual(exp["counts"]["predictions"], 0)
        self.assertEqual(exp["counts"]["confirmations"], 0)
        self.assertEqual(exp["counts"]["experimentally_confirmed"], 0)
        self.assertEqual(exp["candidates"], [])

    def test_fixture_prediction_and_cell_response_never_become_confirmed_without_lab_confirmation(self) -> None:
        cr_sub = _result(
            "submissions/solutions/BIO-10014/alice-lithium-cellgemma.json",
            {
                "schema_version": "1.0",
                "problem_id": "BIO-10014",
                "contribution_type": "cell_response_prediction",
                "github_handle": "alice",
                "models_or_engines": ["google/cellgemma-e4b"],
                "summary": "Claiming experimentally confirmed in summary must never bump status.",
                "date": "2026-12-01",
                "cell_response": {
                    "model_id": "google/cellgemma-e4b",
                    "model_revision": "6212145e0131d3744171739ea5232afc6aaa7c76",
                    "cell_system": "Human primary neurons",
                    "perturbation_type": "small_molecule",
                    "perturbation": "lithium 1 mM",
                    "artifact_hashes": {"prompt.txt": "a" * 64, "raw_output.txt": "b" * 64},
                    "command": "python scripts/cellgemma/run_prediction.py --input fixture.json",
                },
            },
        )
        wl_sub = _result(
            "submissions/solutions/BIO-10014/bob-lithium-card.json",
            {
                "schema_version": "1.0",
                "problem_id": "BIO-10014",
                "contribution_type": "wet_lab_prediction",
                "github_handle": "bob",
                "models_or_engines": ["human"],
                "summary": "Testable RNA-seq prediction card for lithium response.",
                "date": "2026-12-01",
                "prediction_card": {
                    "prediction": "Lithium 1 mM upregulates GSK3B downstream targets >= 1.5x at 24h.",
                    "falsification_criterion": "Fold change < 1.2x vs vehicle across n=3 biological replicates.",
                    "minimal_protocol": "Treat primary human cells with 1 mM LiCl vs vehicle for 24h and run bulk RNA-seq.",
                },
            },
        )

        with tempfile.TemporaryDirectory() as tmp:
            seed_file = pathlib.Path(tmp) / "seed.json"
            seed_file.write_text(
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
            emp = bc.empirical_track([cr_sub, wl_sub])
            exp = bc.wetlab_export([cr_sub, wl_sub], empirical=emp, seed_path=seed_file)

        self.assertEqual(exp["counts"]["candidates"], 1)
        self.assertEqual(exp["counts"]["cell_response_predictions"], 1)
        self.assertEqual(exp["counts"]["predictions"], 1)
        self.assertEqual(exp["counts"]["confirmations"], 0)
        self.assertEqual(exp["counts"]["wet_lab_ready"], 1)
        self.assertEqual(exp["counts"]["experimentally_confirmed"], 0)
        self.assertEqual(exp["counts"]["experimentally_refuted"], 0)
        self.assertNotIn("solved", exp["counts"])
        cand = exp["candidates"][0]
        self.assertEqual(cand["problem_id"], "BIO-10014")
        self.assertEqual(cand["empirical_status"], "wet_lab_ready")
        self.assertEqual(len(cand["cell_response_predictions"]), 1)
        self.assertEqual(cand["cell_response_predictions"][0]["model_id"], "google/cellgemma-e4b")
        self.assertEqual(len(exp["predictions"]), 1)
        self.assertEqual(exp["predictions"][0]["cost_class"], "primary_cells")

    def test_wetlab_page_nav_headers_readme_and_honest_copy(self) -> None:
        html = (ROOT / "web" / "wet-lab" / "index.html").read_text(encoding="utf-8")
        app = (ROOT / "web" / "assets" / "app.js").read_text(encoding="utf-8")
        readme = (ROOT / "web" / "data" / "README.md").read_text(encoding="utf-8")
        headers = (ROOT / "web" / "_headers").read_text(encoding="utf-8")
        sitemap = (ROOT / "web" / "sitemap.xml").read_text(encoding="utf-8")

        self.assertIn('data-page="wet-lab"', html)
        self.assertIn('href="https://unsolvedscience.org/wet-lab/"', html)
        self.assertIn("<noscript>", html)
        self.assertIn("not lab results", html.lower())
        self.assertIn("/data/wetlab_export.json", html)
        self.assertNotIn("cdn.jsdelivr", html.lower())
        self.assertNotIn("unpkg.com", html.lower())

        self.assertIn("renderWetLab", app)
        self.assertIn('wetlab: "/wet-lab/"', app)
        self.assertIn("/problems/#wet-lab", app)
        self.assertIn("/how-it-works/#wet-lab", app)
        self.assertIn("No merged testable prediction or lab confirmation yet.", app)
        self.assertIn("https://huggingface.co/google/cellgemma-e4b", app)

        self.assertIn("web/data/wetlab_export.json", readme)
        self.assertIn("/data/*", headers)
        self.assertIn("Access-Control-Allow-Origin: *", headers)
        self.assertIn("https://unsolvedscience.org/wet-lab/", sitemap)


if __name__ == "__main__":
    unittest.main(verbosity=2)
