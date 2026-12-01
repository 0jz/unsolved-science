#!/usr/bin/env python3
"""Lean 4 integration tests: library data, problem matching (Python == JS), static proof gate,
submission pipeline. No network and no Lean toolchain needed (compile runs in lean-verify.yml).

  python tests/test_lean_integration.py
"""
from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import lean_check  # noqa: E402
import lean_libraries as leanlib  # noqa: E402
import submission_lib as sl  # noqa: E402
from unsolved import load_all_problems  # noqa: E402

PIL_REPOS = ["lean-geometry-pde", "lean-quantum-mechanics", "lean-kerr-wave-decay", "lean-kerr-metric", "lean-kerr-stability",
             "lean-mass-gap", "lean-classical-mechanics", "lean-thermodynamics-statmech", "lean-fluid-dynamics", "lean-cosmology",
             "lean-condensed-matter", "lean-standard-model", "lean-electromagnetism"]


def ids(problem_id: str) -> list[str]:
    prob = next(p for p in load_all_problems() if p["id"] == problem_id)
    return [lib["id"] for lib in leanlib.matches(prob)]


class LibraryData(unittest.TestCase):
    def test_data_is_built_from_script(self) -> None:
        before = (ROOT / "web/data/lean-libraries.json").read_bytes()
        subprocess.run([sys.executable, "scripts/build_lean_libraries.py"], cwd=ROOT, check=True, capture_output=True)
        self.assertEqual(before, (ROOT / "web/data/lean-libraries.json").read_bytes(), "run scripts/build_lean_libraries.py")

    def test_libraries_well_formed(self) -> None:
        doc = leanlib.load()
        seen = set()
        for lib in doc["libraries"]:
            self.assertNotIn(lib["id"], seen)
            seen.add(lib["id"])
            self.assertRegex(lib["repo"], r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
            for k in ("name", "license", "group", "credit", "maturity", "scope", "status", "quickstart", "match"):
                self.assertTrue(lib.get(k), f"{lib['id']}.{k}")
        for core in ("mathlib4", "physlib", "cslib", "physics-in-lean"):
            self.assertIn(core, seen)

    def test_physics_in_lean_complete_and_credited(self) -> None:
        doc = leanlib.load()
        for name in PIL_REPOS:
            lib = leanlib.by_id(name)
            self.assertIsNotNone(lib, name)
            self.assertEqual(lib["repo"], f"https://github.com/richardsondx/{name}")
            self.assertEqual(lib["license"], "MIT")
            self.assertIn("Richardson Dackam", lib["credit"])
        self.assertIn("Richardson Dackam", doc["credits"])


class Matching(unittest.TestCase):
    def test_flagship_mappings(self) -> None:
        self.assertIn("lean-quantum-mechanics", ids("PHYS-0002"))
        self.assertIn("physlib", ids("PHYS-0002"))
        self.assertIn("lean-mass-gap", ids("PHYS-10002"))
        self.assertIn("lean-fluid-dynamics", ids("PHYS-10002"))
        for lib in ("lean-kerr-wave-decay", "lean-kerr-stability", "lean-kerr-metric"):
            self.assertIn(lib, ids("PHYS-0006"))
        self.assertIn("QECLean", ids("PHYS-0001"))
        self.assertIn("lean-cosmology", ids("PHYS-0003"))
        self.assertIn("lean-standard-model", ids("PHYS-0004"))
        self.assertIn("cslib-frontier", ids("CS-10001"))
        self.assertIn("mathlib4", ids("CS-0001"))
        self.assertIn("fqchem", ids("CHEM-0001"))

    def test_honest_when_no_lean(self) -> None:
        prob = next(p for p in load_all_problems() if p["id"] == "BIO-0001")
        self.assertEqual(leanlib.matches(prob), [])
        self.assertIsNotNone(leanlib.domain_note(prob))

    def test_python_and_js_agree(self) -> None:
        node = shutil.which("node")
        if not node:
            self.skipTest("node not installed")
        js = (ROOT / "web/assets/app.js").read_text(encoding="utf-8")
        start = js.index("const PIL_URL")
        end = js.index("const LEAN_MATURITY")
        sample = [p for p in load_all_problems()][::37]
        harness = ("const state = {leanLibs: " + (ROOT / "web/data/lean-libraries.json").read_text(encoding="utf-8") + "};\n"
                   + js[start:end] + "\nconst P = " + json.dumps(sample) + ";\n"
                   "process.stdout.write(JSON.stringify(P.map(p => leanMatches(p).map(l => l.id))));")
        import tempfile
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False, encoding="utf-8") as fh:
            fh.write(harness)
        try:
            out = subprocess.run([node, fh.name], capture_output=True, text=True, check=True).stdout
        finally:
            os.unlink(fh.name)
        js_ids = json.loads(out)
        py_ids = [[lib["id"] for lib in leanlib.matches(p)] for p in sample]
        self.assertEqual(js_ids, py_ids)


class StaticGate(unittest.TestCase):
    def scan(self, path: pathlib.Path) -> lean_check.LeanResult:
        return lean_check.check_file(path, static_only=True)

    def test_examples_pass_static(self) -> None:
        for f in (ROOT / "formal/examples").glob("*.lean"):
            self.assertTrue(self.scan(f).ok, f)

    def test_bad_files_rejected_statically(self) -> None:
        for name in (
            "Sorry", "Admit", "CustomAxiom", "NativeDecide", "ExitEarly", "FakeAuditLine",
            "RunCmd", "Eval", "Initialize", "BuiltinInitialize", "Macro", "Elab", "Syntax",
            "Extern", "ImplementedBy", "Unsafe", "IOProcess", "IOFS", "OpenIO",
            "SetOptionDisableCheck",
            "Opaque", "VacuousHypothesis", "VacuousConclusion", "AuditTrivial",
            "TautologySelf", "TautologyRefl", "FalseImplies",
        ):
            r = self.scan(ROOT / f"formal/selftest/should_fail/{name}.lean")
            self.assertFalse(r.ok, name)

    def test_rce_set_option_variants_rejected(self) -> None:
        cases = [
            "set_option debug.skipKernelTC true\ntheorem t : 1 + 1 = 2 := rfl\n",
            "set_option warn.sorry false\ntheorem t : 1 + 1 = 2 := rfl\n",
            "set_option sorryAsError false\ntheorem t : 1 + 1 = 2 := rfl\n",
            "set_option Elab.async true\ntheorem t : 1 + 1 = 2 := rfl\n",
            "set_option linter.all false\ntheorem t : 1 + 1 = 2 := rfl\n",
            "open Lean IO\ntheorem t : 1 + 1 = 2 := rfl\n",
            "open scoped IO.FS\ntheorem t : 1 + 1 = 2 := rfl\n",
            "local macro \"x\" : tactic => `(tactic| rfl)\ntheorem t : 1 + 1 = 2 := rfl\n",
        ]
        tmp = ROOT / "formal" / "selftest" / "_tmp_rce_variant.lean"
        try:
            for src in cases:
                tmp.write_text(src, encoding="utf-8")
                r = self.scan(tmp)
                self.assertFalse(r.ok, f"should reject: {src!r}")
        finally:
            tmp.unlink(missing_ok=True)

    def test_benign_set_options_still_pass(self) -> None:
        tmp = ROOT / "formal" / "selftest" / "_tmp_benign_opt.lean"
        try:
            tmp.write_text(
                "set_option maxHeartbeats 400000 in\n"
                "set_option maxRecDepth 2000 in\n"
                "theorem t : 1 + 1 = 2 := rfl\n",
                encoding="utf-8",
            )
            r = self.scan(tmp)
            self.assertTrue(r.ok, r.errors)
        finally:
            tmp.unlink(missing_ok=True)

    def test_audit_ap1_trivial_proof_rejected_end_to_end(self) -> None:
        """Regression test for audit #4 / AP-1: `theorem audit_trivial : True := trivial` must fail."""
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Trivial.lean"
            p.write_text("theorem audit_trivial : True := trivial\n", encoding="utf-8")
            res = sl.Result(path="submissions/solutions/MATH-10362/audit-trivial.json")
            os.environ["UNSOLVED_LEAN_STATIC_ONLY"] = "1"
            try:
                sl._check_lean_proof(p, res, "MATH-10362", {"id": "MATH-10362", "title": "Riemann hypothesis"})
            finally:
                os.environ.pop("UNSOLVED_LEAN_STATIC_ONLY", None)
            self.assertFalse(res.ok, "trivial True proof must be rejected")
            self.assertTrue(any("vacuous" in e.lower() for e in res.errors), res.errors)

    def test_empty_lean_file_without_theorems_rejected(self) -> None:
        tmp = ROOT / "formal" / "selftest" / "_tmp_no_thm.lean"
        try:
            tmp.write_text("def helper (n : Nat) : Nat := n + 1\n", encoding="utf-8")
            r = self.scan(tmp)
            self.assertFalse(r.ok)
            self.assertTrue(any("no `theorem` or `lemma`" in e for e in r.errors), r.errors)
        finally:
            tmp.unlink(missing_ok=True)

    def test_catalog_objects_enforced_when_pinned(self) -> None:
        import tempfile
        prob = {
            "id": "MATH-99999",
            "title": "Riemann Zeta Non-Trivial Zeros",
            "formal_statement": "theorem riemann_hypothesis : ∀ s : Complex, riemannZeta s = 0 → s.re = 1 / 2",
        }
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Unrelated.lean"
            p.write_text("theorem unrelated (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n", encoding="utf-8")
            res = sl.Result(path="submissions/solutions/MATH-99999/test-unrelated.json")
            os.environ["UNSOLVED_LEAN_STATIC_ONLY"] = "1"
            try:
                sl._check_lean_proof(p, res, "MATH-99999", prob)
            finally:
                os.environ.pop("UNSOLVED_LEAN_STATIC_ONLY", None)
            self.assertFalse(res.ok, "proof missing pinned catalog objects must fail")
            self.assertTrue(any("riemannZeta" in e for e in res.errors), res.errors)

    def test_all_existing_lean_files_pass_static_and_vacuity_gate(self) -> None:
        bad = []
        for f in lean_check.all_lean():
            r = self.scan(f)
            if not r.ok:
                bad.append((r.path, r.errors))
        self.assertEqual(bad, [], f"existing Lean files failed static/vacuity gate: {bad[:5]}")

    def test_false_prop_type_ascription_in_proof_body_is_not_a_vacuous_hypothesis(self) -> None:
        """FORM-20305 / Linz15 regression: `exact absurd (hN : (0 : I) = 1) zero_ne_one` is a use, not an assumption."""
        import tempfile
        src = (
            "theorem mul_e_lt_one (hU : IsUninorm U e) (hS : IsTConorm S) (N : Nat) : mul S N e < 1 := by\n"
            "  rcases Nat.eq_zero_or_pos N with rfl | h\n"
            "  · exact absurd (hN : (0 : I) = 1) zero_ne_one\n"
        )
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Ascription.lean"
            p.write_text(src, encoding="utf-8")
            r = self.scan(p)
        self.assertTrue(r.ok, r.errors)

    def test_false_prop_binder_in_statement_is_still_vacuous(self) -> None:
        import tempfile
        src = (
            "theorem bad (hN : (0 : Nat) = 1) (N : Nat) : N + 0 = N := by\n"
            "  exact absurd hN (by omega) (by omega)\n"
        )
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "BadBinder.lean"
            p.write_text(src, encoding="utf-8")
            r = self.scan(p)
        self.assertFalse(r.ok)
        self.assertTrue(any("vacuous hypothesis" in e for e in r.errors), r.errors)

    def test_comments_and_strings_ignored(self) -> None:
        code = lean_check.strip_comments_and_strings('-- sorry\n/- admit /- nested sorry -/ -/\ndef s := "sorry"\ntheorem h\' : True := trivial\n')
        self.assertNotIn("sorry", code)
        self.assertNotIn("admit", code)
        self.assertIn("theorem h'", code)

    def test_imports_whitelisted(self) -> None:
        tmp = ROOT / "formal" / "selftest" / "_tmp_import.lean"
        try:
            tmp.write_text("import Mathlib.Tactic\nimport EvilPkg.Backdoor\ntheorem t : True := trivial\n", encoding="utf-8")
            r = self.scan(tmp)
            self.assertFalse(r.ok)
            self.assertTrue(any("EvilPkg" in e for e in r.errors))
        finally:
            tmp.unlink(missing_ok=True)


class SandboxAndKernelRecheck(unittest.TestCase):
    def test_docker_sandbox_cmd_is_network_isolated_readonly_and_secret_free(self) -> None:
        tc = pathlib.Path("/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0")
        wd = pathlib.Path("/tmp/unsolved-lean-abc")
        fd = pathlib.Path("/home/runner/work/unsolved-science/formal")
        cmd = lean_check.build_docker_sandbox_cmd(
            toolchain_dir=tc,
            work_dir=wd,
            lean_exe=str(tc / "bin" / "lean"),
            lean_args=[f"--root={wd}", "-o", str(wd / "Submission.olean"), str(wd / "Submission.lean")],
            lean_path="/home/runner/work/unsolved-science/formal/.lake/packages/mathlib/.lake/build/lib/lean",
            formal_dir=fd,
            uid_gid="1001:123",
        )
        self.assertEqual(cmd[:3], ["docker", "run", "--rm"])
        self.assertIn("--network=none", cmd)
        self.assertIn("--read-only", cmd)
        self.assertIn("--cap-drop=ALL", cmd)
        self.assertIn("--security-opt=no-new-privileges", cmd)
        self.assertIn(f"{tc}:{tc}:ro", cmd)
        self.assertIn(f"{fd}:{fd}:ro", cmd)
        self.assertIn(f"{wd}:{wd}:rw", cmd)
        joined = " ".join(cmd)
        self.assertNotIn("GITHUB_TOKEN", joined)
        self.assertNotIn("ACTIONS_RUNTIME_TOKEN", joined)

    def test_clean_host_env_strips_ci_secrets(self) -> None:
        old = os.environ.get("GITHUB_TOKEN")
        os.environ["GITHUB_TOKEN"] = "ghs_secret_token"
        try:
            env = lean_check._clean_host_env("/tmp/lean")
            self.assertNotIn("GITHUB_TOKEN", env)
            self.assertEqual(env["LEAN_PATH"], "/tmp/lean")
        finally:
            if old is None:
                os.environ.pop("GITHUB_TOKEN", None)
            else:
                os.environ["GITHUB_TOKEN"] = old


class SubmissionPipeline(unittest.TestCase):
    def _submit(self, proof: str) -> sl.Result:
        d = ROOT / "submissions/solutions/PHYS-0002"
        if d.exists():
            self.skipTest("real PHYS-0002 submissions exist; not touching them")
        art = d / "artifacts" / "lean-ci-test-proof"
        art.mkdir(parents=True, exist_ok=True)
        (art / "Proof.lean").write_text(proof, encoding="utf-8")
        f = d / "lean-ci-test-proof.json"
        f.write_text(json.dumps({"schema_version": "1.0", "problem_id": "PHYS-0002", "contribution_type": "solution", "github_handle": "lean-ci-test", "models_or_engines": ["test"],
                                 "summary": "Temporary Lean pipeline test, safe to delete.", "date": "2026-11-29",
                                 "proof_file": "artifacts/lean-ci-test-proof/Proof.lean"}), encoding="utf-8")
        try:
            os.environ["UNSOLVED_LEAN_STATIC_ONLY"] = "1"
            return sl.check_submission(f, lambda pid: None, run_verifiers=False)
        finally:
            os.environ.pop("UNSOLVED_LEAN_STATIC_ONLY", None)
            shutil.rmtree(d)

    def test_sorry_proof_rejected(self) -> None:
        res = self._submit("theorem t : 1 = 2 := by sorry\n")
        self.assertTrue(any("Lean proof rejected" in e and "sorry" in e for e in res.errors), res.errors)

    def test_clean_proof_flows_to_review(self) -> None:
        res = self._submit("theorem t : 1 + 1 = 2 := rfl\n")
        self.assertFalse(any("Lean proof rejected" in e for e in res.errors), res.errors)
        self.assertTrue(any("faithfully formalizes PHYS-0002" in h for h in res.human_review), res.human_review)


if __name__ == "__main__":
    unittest.main(verbosity=2)
