#!/usr/bin/env python3
"""One-click Mathlib4 upstream prep: filters, hygiene, and issue URL (no auto-open)."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock
from urllib.parse import parse_qs, urlparse

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import mathlib_prep as mp  # noqa: E402

READY_LEAN = """\
import Mathlib.Data.Nat.Basic

/-!
# Test module

A tiny self-contained formalization used by unit tests.
-/

namespace TestModule

/-- Addition is commutative on a two-point example. -/
theorem add_comm_zero (n : Nat) : n + 0 = n := by
  simp

end TestModule
"""

SORRY_LEAN = """\
import Mathlib

/-!
A proof that is not finished.
-/

theorem unfinished : 1 = 1 := by
  sorry
"""

NO_HEADER_LEAN = """\
import Mathlib.Data.Nat.Basic

theorem add_comm_zero (n : Nat) : n + 0 = n := by
  simp
"""


def _write_entry(root: Path, problem_id: str, source: str, name: str = "Demo.lean") -> dict:
    proof = root / "submissions" / "solutions" / problem_id / "artifacts" / "demo" / name
    proof.parent.mkdir(parents=True, exist_ok=True)
    proof.write_text(source, encoding="utf-8")
    rel = proof.relative_to(root).as_posix()
    return {
        "problem_id": problem_id,
        "title": f"{problem_id} title",
        "handle": "tester",
        "date": "2026-11-30",
        "summary": "Unit-test fixture.",
        "kind": "lean4",
        "proof_path": rel,
        "proof_url": "https://github.com/Okidoki9903/unsolved-science/blob/main/" + rel,
        "submission_url": "https://github.com/Okidoki9903/unsolved-science/blob/main/x.json",
        "problem_path": f"/problems/#{problem_id}",
    }


class HygieneFilterTests(unittest.TestCase):
    def test_ready_proof_is_accepted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = _write_entry(root, "ARXM-39999", READY_LEAN * 3, "ReadyProof.lean")
            report = mp.inspect_proof(root, entry)
        self.assertTrue(report["hygiene"]["static_ok"])
        self.assertTrue(report["hygiene"]["has_mathlib_import"])
        self.assertTrue(report["hygiene"]["has_module_doc"])
        self.assertTrue(report["ready"], report)
        self.assertEqual(report["status"], "ready")
        self.assertGreater(report["line_count"], 40)

    def test_sorry_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = _write_entry(root, "ARXM-38888", SORRY_LEAN * 8, "SorryProof.lean")
            report = mp.inspect_proof(root, entry)
        self.assertFalse(report["ready"])
        self.assertEqual(report["status"], "static-fail")
        self.assertTrue(any("sorry" in r for r in report["reasons"]))

    def test_missing_module_header_is_not_ready(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = _write_entry(root, "ARXM-37777", (NO_HEADER_LEAN + "\n") * 20, "NoHeader.lean")
            report = mp.inspect_proof(root, entry)
        self.assertTrue(report["ok"])
        self.assertFalse(report["ready"])
        self.assertEqual(report["status"], "needs-hygiene")
        self.assertTrue(any("module header" in r for r in report["reasons"]))

    def test_too_small_is_not_ready(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = _write_entry(root, "ARXM-36666", READY_LEAN, "Tiny.lean")
            report = mp.inspect_proof(root, entry)
        self.assertTrue(report["ok"])
        self.assertFalse(report["ready"])
        self.assertEqual(report["status"], "too-small")


class IssueLinkTests(unittest.TestCase):
    def test_prefilled_url_targets_mathlib4_issues_and_is_not_auto_opened(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = _write_entry(root, "ARXM-30034", READY_LEAN * 3, "HutnikProblem.lean")
            report = mp.inspect_proof(root, entry)
            url = mp.issue_url(report)
            src = Path(mp.__file__).read_text(encoding="utf-8")
        self.assertTrue(url.startswith("https://github.com/leanprover-community/mathlib4/issues/new?"))
        parsed = urlparse(url)
        query = parse_qs(parsed.query)
        self.assertIn("ARXM-30034", query["title"][0])
        self.assertIn("Unsolved Science", query["title"][0])
        body = query["body"][0]
        self.assertIn("opening a mathlib4 pr automatically", body.lower())
        self.assertIn("https://unsolvedscience.org/verified/", body)
        self.assertIn(MATHLIB := "leanprover-community/mathlib4", url)
        # Guardrail: the prep script must never call the GitHub issues API.
        self.assertNotIn("api.github.com/repos/leanprover-community/mathlib4/issues", src)
        self.assertNotIn("issues.post", src.lower())
        self.assertIn("never opens a GitHub issue or pull request on mathlib4", src)

    def test_write_pack_and_main_do_not_touch_mathlib_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            entry = _write_entry(root, "ARXM-35555", READY_LEAN * 3, "ReadyProof.lean")
            _write_feed(root, [entry])
            out = Path(tmp) / "out"
            def boom(*_a, **_k):
                raise AssertionError("mathlib prep must not make network calls")
            with mock.patch("mathlib_prep.load_verified_lean_entries", return_value=[entry]):
                with mock.patch("urllib.request.urlopen", boom):
                    code = mp.main(["--root", str(root), "--output-dir", str(out)])
            self.assertEqual(code, 0)
            self.assertTrue((out / "mathlib-candidates.md").is_file())
            md = (out / "mathlib-candidates.md").read_text(encoding="utf-8")
            self.assertIn("does not** open an issue", md.replace("\n", " ") + md)
            self.assertIn("mathlib4/issues/new", md)
            self.assertTrue((out / "lean" / "ARXM-35555-ReadyProof.lean").is_file())
            payload = json.loads((out / "mathlib-candidates.json").read_text(encoding="utf-8"))
            self.assertEqual(payload["counts"]["ready"], 1)
            self.assertIn("Open a pre-filled mathlib4 issue", md)


def _write_feed(root: Path, entries: list[dict]) -> None:
    path = root / "web" / "data" / "verified.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps({"updated_at": "2026-11-30", "note": "test", "counts": {}, "entries": entries}, indent=2)
        + "\n",
        encoding="utf-8",
    )


class LiveCatalogTests(unittest.TestCase):
    def test_known_clean_catalog_proof_is_ready(self) -> None:
        reports = mp.evaluate_candidates(ROOT)
        by_id = {r["problem_id"]: r for r in reports}
        self.assertIn("ARXM-30034", by_id)
        self.assertTrue(by_id["ARXM-30034"]["ready"], by_id["ARXM-30034"])
        ready = [r for r in reports if r.get("ready")]
        self.assertGreaterEqual(len(ready), 1)
        self.assertTrue(all(r["line_count"] <= mp.MAX_READY_LINES for r in ready))
        self.assertTrue(all(r["hygiene"]["static_ok"] for r in ready))
        self.assertTrue(all(r["hygiene"]["has_mathlib_import"] for r in ready))


if __name__ == "__main__":
    unittest.main()
