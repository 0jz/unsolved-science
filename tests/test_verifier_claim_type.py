#!/usr/bin/env python3
"""Tests for HLTH-0001 dev-set demotion and verifier claim_type / spec_targets_not_checked gate (audit #5 / C-02 / C-03)."""
from __future__ import annotations

import importlib.util
import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))
import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402
from unsolved import VERIFIER_MAP  # noqa: E402


def _load(rel: str):
    spec = importlib.util.spec_from_file_location("mod", ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(mod)
    return mod


class VerifierClaimTypeTests(unittest.TestCase):
    def test_hlth_and_phys_reports_include_claim_type_and_unchecked_targets(self) -> None:
        hlth = _load("verifiers/hlth-0001-nowcasting/verify.py")
        hlth_payload = json.loads((ROOT / "verifiers/hlth-0001-nowcasting/example_baseline_submission.json").read_text(encoding="utf-8"))
        ok, rep = hlth.verify_nowcast(hlth_payload)
        self.assertTrue(ok)
        self.assertEqual(rep.get("claim_type"), "dev_set_benchmark")
        self.assertTrue(rep.get("spec_targets_not_checked"))

        phys = _load("verifiers/phys-0001-qldpc/verify.py")
        phys_payload = json.loads((ROOT / "verifiers/phys-0001-qldpc/example_steane_7_1_3.json").read_text(encoding="utf-8"))
        ok_p, rep_p = phys.verify_css_code(phys_payload)
        self.assertTrue(ok_p)
        self.assertEqual(rep_p.get("claim_type"), "single_code_instance")
        self.assertTrue(rep_p.get("spec_targets_not_checked"))

    def test_hlth_dev_set_fit_attack_ap4_rejected_as_solution(self) -> None:
        """Audit AP-4 regression test: hand-fitted 6-week dev-set payload (WIS 3.0) cannot pass as solution."""
        ground_truth = [
            ("2026-W01", 120),
            ("2026-W02", 148),
            ("2026-W03", 195),
            ("2026-W04", 260),
            ("2026-W05", 310),
            ("2026-W06", 285),
        ]
        fitted = {
            "model_name": "audit-ap4-dev-set-fit",
            "predictions": [
                {"week": w, "q05": y - 25, "q25": y - 10, "median": y + 2, "q75": y + 10, "q95": y + 25}
                for w, y in ground_truth
            ],
        }
        hlth_dir = ROOT / "submissions" / "solutions" / "HLTH-0001"
        probe = hlth_dir / "ap4test-dev-fit-probe.json"
        payload = {
            "schema_version": "1.0",
            "problem_id": "HLTH-0001",
            "contribution_type": "solution",
            "github_handle": "ap4test",
            "models_or_engines": ["test"],
            "summary": "Audit AP-4 probe: hand-fitted public dev-set quantiles claiming full solution.",
            "date": "2026-11-30",
            "payload": fitted,
        }
        try:
            probe.write_text(json.dumps(payload), encoding="utf-8")
            res = sl.check_submission(probe, lambda pid: VERIFIER_MAP.get(pid.upper()))
            self.assertFalse(res.ok, "HLTH-0001 dev-set fit must be rejected as a solution")
            self.assertTrue(
                any("spec" in e.lower() or "dev-set" in e.lower() for e in res.errors),
                res.errors,
            )
        finally:
            probe.unlink(missing_ok=True)

    def test_phys_single_code_rejected_as_solution_but_allowed_as_milestone(self) -> None:
        steane = json.loads((ROOT / "verifiers/phys-0001-qldpc/example_steane_7_1_3.json").read_text(encoding="utf-8"))
        phys_dir = ROOT / "submissions" / "solutions" / "PHYS-0001"
        sol_probe = phys_dir / "c03test-steane-sol.json"
        ms_probe = phys_dir / "c03test-steane-ms.json"
        base = {
            "schema_version": "1.0",
            "problem_id": "PHYS-0001",
            "github_handle": "c03test",
            "models_or_engines": ["test"],
            "summary": "Audit C-03 probe: single Steane code submitted against family-scaling problem.",
            "date": "2026-11-30",
            "payload": steane,
        }
        try:
            sol_probe.write_text(json.dumps({**base, "contribution_type": "solution"}), encoding="utf-8")
            res_sol = sl.check_submission(sol_probe, lambda pid: VERIFIER_MAP.get(pid.upper()))
            self.assertFalse(res_sol.ok, "PHYS-0001 single code must be rejected as a solution")
            self.assertTrue(any("not check" in e.lower() for e in res_sol.errors), res_sol.errors)

            ms_probe.write_text(json.dumps({**base, "contribution_type": "milestone", "milestone_id": "PHYS-0001.M1"}), encoding="utf-8")
            res_ms = sl.check_submission(ms_probe, lambda pid: VERIFIER_MAP.get(pid.upper()))
            self.assertTrue(res_ms.ok, res_ms.errors)
        finally:
            sol_probe.unlink(missing_ok=True)
            ms_probe.unlink(missing_ok=True)

    def test_hlth_existing_entry_demoted_to_dev_set_benchmark(self) -> None:
        target = ROOT / "submissions/solutions/HLTH-0001/darylmartis-hlth0001-solution-20261130.json"
        res = sl.check_submission(target, lambda pid: VERIFIER_MAP.get(pid.upper()))
        self.assertTrue(res.ok, res.errors)
        self.assertEqual(res.contribution_type, "milestone")
        showcase = bc.verified_showcase([res])
        self.assertEqual(len(showcase["entries"]), 1)
        entry = showcase["entries"][0]
        self.assertEqual(entry.get("claim_type"), "dev_set_benchmark")
        self.assertEqual(entry.get("claim_label"), "Dev-set benchmark (holdout pending)")


if __name__ == "__main__":
    unittest.main(verbosity=2)
