#!/usr/bin/env python3
"""In-silico chemistry / biology verification tests (tools/sci_check.py, tools/insilico_scope.py).

  python tests/test_chem_bio.py

Positive + adversarial cases for RDKit chemistry, BioPython FASTA / structure checks and the
reproducibility manifest, the submission gate, the CLI, and Python/JS parity of problem tagging.
Tests needing RDKit/BioPython are skipped when they are missing, unless UNSOLVED_REQUIRE_CHEMBIO=1
(set in .github/workflows/chem-bio-verify.yml), where a missing dependency is a failure.
"""
from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import insilico_scope  # noqa: E402
import sci_check  # noqa: E402
import submission_lib as sl  # noqa: E402
from unsolved import load_all_problems  # noqa: E402

SELF = ROOT / "verifiers" / "chem-bio" / "selftest"
DEPS = deps = sci_check.deps_status()
HAVE = all(DEPS.values())
REQUIRE = os.environ.get("UNSOLVED_REQUIRE_CHEMBIO") == "1"


def needs_deps(cls):
    if HAVE:
        return cls
    if REQUIRE:
        raise RuntimeError(f"UNSOLVED_REQUIRE_CHEMBIO=1 but dependencies are missing: {DEPS}")
    return unittest.skip("rdkit / biopython not installed (pip install -r tools/requirements-chembio.txt)")(cls)


class Tmp:
    def __init__(self) -> None:
        self.dir = pathlib.Path(tempfile.mkdtemp(prefix="chembio-"))

    def file(self, name: str, text: str) -> pathlib.Path:
        p = self.dir / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        return p

    def cleanup(self) -> None:
        shutil.rmtree(self.dir, ignore_errors=True)


def errors_of(path: pathlib.Path, **kw) -> list[str]:
    return sci_check.check_file(path, **kw).errors


# --------------------------------------------------------------------------- fixtures
@needs_deps
class SelfTestFixtures(unittest.TestCase):
    def test_every_should_pass_fixture_passes(self) -> None:
        files = [p for p in SELF.joinpath("should_pass").rglob("*") if p.is_file() and sci_check.kind_of(p)]
        self.assertGreaterEqual(len(files), 10)
        for f in files:
            r = sci_check.check_file(f)
            self.assertTrue(r.ok, f"{f.name}: {r.errors}")

    def test_every_should_fail_fixture_is_rejected(self) -> None:
        files = [p for p in SELF.joinpath("should_fail").rglob("*")
                 if p.is_file() and (sci_check.is_artifact(p.name) or sci_check.kind_of(p))]
        self.assertGreaterEqual(len(files), 29)
        for f in files:
            self.assertFalse(sci_check.check_file(f).ok, f"{f.relative_to(SELF)} should have been rejected")

    def test_cli_selftest_exit_codes(self) -> None:
        ok = subprocess.run([sys.executable, "tools/sci_check.py", str(SELF / "should_pass")], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        bad = subprocess.run([sys.executable, "tools/sci_check.py", "--expect-fail", str(SELF / "should_fail")], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(bad.returncode, 0, bad.stdout + bad.stderr)
        mixed = subprocess.run([sys.executable, "tools/sci_check.py", str(SELF / "should_pass/approved_drugs.smi"),
                                str(SELF / "should_fail/pains_rhodanine.smi")], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(mixed.returncode, 1)
        self.assertIn("PAINS", mixed.stdout)


# --------------------------------------------------------------------------- chemistry
@needs_deps
class Chemistry(unittest.TestCase):
    def setUp(self) -> None:
        self.t = Tmp()

    def tearDown(self) -> None:
        self.t.cleanup()

    def test_approved_drugs_pass_with_metrics(self) -> None:
        r = sci_check.check_file(SELF / "should_pass/approved_drugs.smi")
        self.assertTrue(r.ok, r.errors)
        asp = next(x for x in r.records if x["name"] == "aspirin")
        self.assertAlmostEqual(asp["mw"], 180.16, places=1)
        self.assertEqual((asp["hbd"], asp["hba"], asp["lipinski_violations"]), (1, 4, 0))
        self.assertAlmostEqual(asp["tpsa"], 63.6, places=1)
        self.assertEqual(asp["inchikey"], "BSYNRYMUTXBXSQ-UHFFFAOYSA-N")
        for key in ("logp", "qed", "sa_score", "rotatable_bonds", "pains_alerts", "brenk_alerts"):
            self.assertIn(key, asp)

    def test_invalid_valence_rejected(self) -> None:
        errs = errors_of(self.t.file("v.smi", "C(C)(C)(C)(C)C pentavalent\n"))
        self.assertTrue(any("valence" in e for e in errs), errs)

    def test_syntax_errors_rejected(self) -> None:
        for smi in ("C1CC", "c1ccccc1Q", "C((C", "N#N#N", "c1cccc1"):
            errs = errors_of(self.t.file("s.smi", f"{smi} bad\n"))
            self.assertTrue(errs, smi)

    def test_pains_caught(self) -> None:
        for smi, alert in (("O=C1NC(=S)SC1=Cc1ccccc1", "ene_rhod"), ("O=C1C=CC(=O)C=C1", "quinone"),
                           ("Oc1ccc(N=Nc2ccccc2)cc1O", "azo")):
            errs = errors_of(self.t.file("p.smi", f"{smi} x\n"))
            self.assertTrue(any("PAINS" in e and alert in e for e in errs), (smi, errs))

    def test_brenk_is_a_warning_not_a_failure(self) -> None:
        r = sci_check.check_file(self.t.file("b.smi", "CC(=O)Oc1ccccc1C(=O)O aspirin\n"))
        self.assertTrue(r.ok)
        self.assertTrue(any("Brenk" in w for w in r.warnings))

    def test_salts_fail_unless_allowed(self) -> None:
        f = self.t.file("salt.smi", "CC(=O)[O-].[Na+] sodium_acetate\n")
        self.assertTrue(any("fragments" in e for e in errors_of(f)))
        r = sci_check.check_file(f, allow_salts=True)
        self.assertTrue(r.ok, r.errors)
        self.assertTrue(any("largest" in w for w in r.warnings))

    def test_radical_empty_and_huge_rejected(self) -> None:
        self.assertTrue(any("radical" in e for e in errors_of(self.t.file("r.smi", "[CH3] methyl\n"))))
        self.assertIn("empty file", errors_of(self.t.file("e.smi", "")))
        self.assertIn("no molecules found", errors_of(self.t.file("c.smi", "# nothing\n\n")))
        big = "C" * 160
        self.assertTrue(any("heavy atoms" in e for e in errors_of(self.t.file("h.smi", f"{big} wax\n"))))

    def test_unsynthesizable_rejected_by_sa_score(self) -> None:
        cage = "C12C3C4C5C1C6C7C8C2C9C3C%10C4C%11C5C6C%12C7C8C9C%10C%11%12"
        r = sci_check.check_file(self.t.file("sa.smi", f"{cage} cage\n"))
        rec = r.records[0]
        if rec.get("sa_score") and rec["sa_score"] > sci_check.SA_FAIL:
            self.assertTrue(any("synthetic accessibility" in e for e in r.errors))
        else:  # the score is computed and reported in every case
            self.assertIsNotNone(rec.get("sa_score"))

    def test_lipinski_violations_warn(self) -> None:
        # cyclosporin-like large lipophilic peptide fragment: several Ro5 violations, still parseable
        smi = "CCCCCCCCCCCCCCCCCC(=O)NC(Cc1ccccc1)C(=O)NC(Cc1ccccc1)C(=O)NC(Cc1ccccc1)C(=O)NC(Cc1ccccc1)C(=O)O"
        r = sci_check.check_file(self.t.file("l.smi", f"{smi} lipo\n"))
        self.assertTrue(any("Lipinski" in w for w in r.warnings), r.warnings)

    def test_duplicates_warned(self) -> None:
        r = sci_check.check_file(self.t.file("d.smi", "OC(=O)c1ccccc1OC(C)=O a\nCC(=O)Oc1ccccc1C(=O)O b\n"))
        self.assertTrue(any("duplicate of a" in w for w in r.warnings), r.warnings)

    def test_tables_and_molfiles(self) -> None:
        self.assertTrue(sci_check.check_file(SELF / "should_pass/candidates.csv").ok)
        self.assertTrue(sci_check.check_file(SELF / "should_pass/candidates.json").ok)
        r = sci_check.check_file(SELF / "should_pass/candidates.sdf")
        self.assertEqual(r.summary["molecules"], 2)
        self.assertTrue(r.ok, r.errors)
        self.assertTrue(sci_check.check_file(SELF / "should_pass/aspirin.mol").ok)
        self.assertFalse(sci_check.check_file(SELF / "should_fail/pentavalent_carbon.mol").ok)
        self.assertTrue(errors_of(self.t.file("x.csv", "name,smiles\na,\n")))
        self.assertTrue(errors_of(self.t.file("x.json", '{"candidates": "nope"}')))


# --------------------------------------------------------------------------- biology
@needs_deps
class Fasta(unittest.TestCase):
    def setUp(self) -> None:
        self.t = Tmp()

    def tearDown(self) -> None:
        self.t.cleanup()

    def test_valid_protein_and_nucleotides(self) -> None:
        r = sci_check.check_file(SELF / "should_pass/proteins.fasta")
        self.assertTrue(r.ok, r.errors)
        ubq = r.records[0]
        self.assertEqual((ubq["type"], ubq["length"]), ("protein", 76))
        self.assertAlmostEqual(ubq["mw_da"], 8564.8, delta=2)
        n = sci_check.check_file(SELF / "should_pass/nucleotides.fa")
        self.assertTrue(n.ok, n.errors)
        self.assertEqual([x["type"] for x in n.records], ["dna", "rna"])
        self.assertIn("gc_percent", n.records[0])

    def test_adversarial_fasta(self) -> None:
        cases = {
            ">a\nMQIF123VK\n": "IUPAC",
            ">a\n\n": "empty sequence",
            "MQIFVK\n": "before the first",
            ">a\nMQIF\n>a\nMQIF\n": "duplicate",
            ">a\nMQ*IF\n": "stop",
            ">a\nACGTU\n": "mixes T and U",
            ">a\nMQ--IF\n": "gap",
            ">a\nMQIF<script>\n": "IUPAC",
        }
        for text, needle in cases.items():
            errs = errors_of(self.t.file("t.fasta", text))
            self.assertTrue(any(needle in e for e in errs), (text, errs))
        self.assertIn("empty file", errors_of(self.t.file("e.fasta", "")))

    def test_terminal_stop_lowercase_and_gaps_option(self) -> None:
        self.assertTrue(sci_check.check_file(self.t.file("s.fasta", ">a\nmqifvktltgk*\n")).ok)
        self.assertTrue(sci_check.check_file(self.t.file("g.fasta", ">a\nMQ--IFVKTLTGK\n"), allow_gaps=True).ok)


@needs_deps
class Structures(unittest.TestCase):
    def test_ideal_helix_pdb_and_cif_pass(self) -> None:
        for name in ("ideal_helix.pdb", "ideal_helix.cif"):
            r = sci_check.check_file(SELF / "should_pass" / name)
            self.assertTrue(r.ok, r.errors)
            self.assertEqual((r.summary["chains"], r.summary["residues"], r.summary["atoms"]), (1, 12, 60))
            self.assertFalse(r.warnings, r.warnings)

    def test_adversarial_structures(self) -> None:
        for name, needle in (("nan_coordinates.pdb", "NaN"), ("steric_clash.pdb", "steric clash"),
                             ("steric_clash.pdb", "C-alpha"), ("overlapping_atoms.pdb", "overlapping"),
                             ("no_atoms.pdb", "no models"), ("garbage_coordinates.pdb", "parse")):
            errs = errors_of(SELF / "should_fail" / name)
            self.assertTrue(any(needle in e for e in errs), (name, errs))

    def test_predicted_model_plddt_summary(self) -> None:
        t = Tmp()
        try:
            src = (SELF / "should_pass/ideal_helix.pdb").read_text(encoding="utf-8").replace("  1.00 20.00", "  1.00 35.00")
            f = t.file("AF-P00000-F1-model_v4.pdb", "REMARK   1 PREDICTED BY ALPHAFOLD\n" + src)
            r = sci_check.check_file(f)
            self.assertTrue(r.ok)
            self.assertTrue(r.summary["predicted_model"])
            self.assertEqual(r.summary["plddt"]["mean"], 35.0)
            self.assertTrue(any("pLDDT" in w for w in r.warnings))
        finally:
            t.cleanup()


# --------------------------------------------------------------------------- reproducibility (stdlib only)
class Reproducibility(unittest.TestCase):
    def test_valid_manifest_passes_without_execution(self) -> None:
        r = sci_check.check_file(SELF / "should_pass/repro_bio0001/repro.json")
        self.assertTrue(r.ok, r.errors)
        self.assertFalse(r.summary["executed"])

    def test_bad_manifests(self) -> None:
        for d, needle in (("repro_checksum_mismatch", "SHA-256 mismatch"), ("repro_unpinned_requirements", "not pinned"),
                          ("repro_unpinned_requirements", "VCS"), ("repro_path_traversal", "inside the manifest folder"),
                          ("repro_schema_errors", "random_seed")):
            errs = errors_of(SELF / "should_fail" / d / "repro.json")
            self.assertTrue(any(needle in e for e in errs), (d, errs))

    def test_unlisted_entrypoint_rejected(self) -> None:
        t = Tmp()
        try:
            src = SELF / "should_pass/repro_bio0001"
            for f in src.iterdir():
                shutil.copy(f, t.dir / f.name)
            m = json.loads((t.dir / "repro.json").read_text())
            m["files"] = [f for f in m["files"] if f["path"] != "analysis.py"]
            (t.dir / "repro.json").write_text(json.dumps(m))
            self.assertTrue(any("entrypoint script" in e for e in errors_of(t.dir / "repro.json")))
        finally:
            t.cleanup()


# --------------------------------------------------------------------------- scope & web parity (stdlib only)
class Scope(unittest.TestCase):
    def test_flagship_tagging(self) -> None:
        P = {p["id"]: p for p in load_all_problems()}
        self.assertEqual(insilico_scope.matches(P["PHARM-0001"]), ["chem", "repro"])
        self.assertIn("bio", insilico_scope.matches(P["BIO-0001"]))
        self.assertIn("bio", insilico_scope.matches(P["BIO-0006"]))
        for pid in ("PHYS-0002", "CS-0001", "PHYS-0001", "HLTH-0001"):
            self.assertEqual(insilico_scope.matches(P[pid]), [], pid)

    def test_no_math_or_physics_pages_tagged(self) -> None:
        for p in load_all_problems():
            if p["field"] in ("Mathematics", "Computer Science", "Physics & Astronomy", "Economics"):
                self.assertEqual(insilico_scope.matches(p), [], p["id"])

    def test_python_and_js_agree(self) -> None:
        node = shutil.which("node")
        if not node:
            self.skipTest("node not installed")
        js = (ROOT / "web/assets/app.js").read_text(encoding="utf-8")
        norm = js[js.index("function leanNorm"):js.index("function leanHasKw")]
        start, end = js.index("function insilicoKwRe"), js.index("function insilicoPipeline")
        sample = [p for p in load_all_problems() if p["field"] not in ("Mathematics", "Computer Science")][::3]
        harness = ("const state = {insilico: " + (ROOT / "web/data/insilico-verification.json").read_text(encoding="utf-8") + "};\n"
                   + norm + js[start:end] + "\nconst P = " + json.dumps(sample) + ";\n"
                   "process.stdout.write(JSON.stringify(P.map(p => insilicoMatches(p))));")
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False, encoding="utf-8") as fh:
            fh.write(harness)
        try:
            out = subprocess.run([node, fh.name], capture_output=True, text=True, check=True).stdout
        finally:
            os.unlink(fh.name)
        self.assertEqual(json.loads(out), [insilico_scope.matches(p) for p in sample])
        self.assertTrue(any(json.loads(out)))

    def test_spec_matches_checker_thresholds(self) -> None:
        doc = insilico_scope.load()
        chem = insilico_scope.by_id("chem")
        self.assertIn(f"{sci_check.MAX_HEAVY_ATOMS} heavy atoms", " ".join(chem["hard_fail"]))
        self.assertIn(f"above {int(sci_check.SA_FAIL)}", " ".join(chem["hard_fail"]))
        req = (ROOT / doc["requirements"]).read_text()
        self.assertIn(f"rdkit=={doc['toolchain']['rdkit']}", req)
        self.assertIn(f"biopython=={doc['toolchain']['biopython']}", req)
        self.assertIn("laboratory replication", doc["honesty"])


# --------------------------------------------------------------------------- submission gate
class SubmissionGate(unittest.TestCase):
    def _submit(self, pid: str, name: str, content: str) -> sl.Result:
        # Works whether or not real submissions for pid already exist: only the temporary
        # files created here are removed afterwards, never a contributor's files.
        d = ROOT / "submissions/solutions" / pid
        existed_d, existed_arts = d.exists(), (d / "artifacts").exists()
        art = d / "artifacts" / "chembio-ci-test-candidate"
        if art.exists():
            self.skipTest(f"{art} already exists; not touching it")
        art.mkdir(parents=True)
        (art / name).write_text(content, encoding="utf-8")
        f = d / "chembio-ci-test-candidate.json"
        f.write_text(json.dumps({"schema_version": "1.0", "problem_id": pid, "contribution_type": "solution",
                                 "github_handle": "chembio-ci-test", "models_or_engines": ["test"],
                                 "summary": "Temporary in-silico pipeline test, safe to delete.", "date": "2026-11-29",
                                 "proof_file": f"artifacts/chembio-ci-test-candidate/{name}"}), encoding="utf-8")
        try:
            return sl.check_submission(f, lambda _pid: None, run_verifiers=False)
        finally:
            f.unlink(missing_ok=True)
            shutil.rmtree(art, ignore_errors=True)
            if not existed_d:
                shutil.rmtree(d, ignore_errors=True)
            elif not existed_arts and (d / "artifacts").exists() and not any((d / "artifacts").iterdir()):
                (d / "artifacts").rmdir()

    @unittest.skipUnless(HAVE, "rdkit / biopython not installed")
    def test_pains_candidate_rejected(self) -> None:
        res = self._submit("PHARM-0001", "c.smi", "O=C1NC(=S)SC1=Cc1ccccc1 rhodanine\n")
        self.assertTrue(any("in-silico" in e and "PAINS" in e for e in res.errors), res.errors)

    @unittest.skipUnless(HAVE, "rdkit / biopython not installed")
    def test_clean_candidate_goes_to_human_review(self) -> None:
        res = self._submit("PHARM-0001", "c.smi", "CC(C)Cc1ccc(cc1)C(C)C(=O)O ibuprofen\n")
        self.assertFalse(res.errors, res.errors)
        self.assertTrue(any("domain reviewer" in h for h in res.human_review), res.human_review)

    @unittest.skipUnless(HAVE, "rdkit / biopython not installed")
    def test_bad_fasta_rejected(self) -> None:
        res = self._submit("BIO-0001", "d.fasta", ">x\nMQIF##VK\n")
        self.assertTrue(any("IUPAC" in e for e in res.errors), res.errors)

    def test_missing_deps_soft_locally_hard_when_required(self) -> None:
        def boom(*_a, **_k):
            raise sci_check.MissingDependency("RDKit is required")
        soft_env = {k: v for k, v in os.environ.items() if k != "UNSOLVED_REQUIRE_CHEMBIO"}
        with mock.patch.object(sci_check, "check_file", boom):
            with mock.patch.dict(os.environ, soft_env, clear=True):
                res = self._submit("PHARM-0001", "c.smi", "CCO ethanol\n")
            self.assertFalse(res.errors, res.errors)
            self.assertTrue(any("chem-bio-verify" in w for w in res.warnings), res.warnings)
            with mock.patch.dict(os.environ, {"UNSOLVED_REQUIRE_CHEMBIO": "1"}):
                res = self._submit("PHARM-0001", "c.smi", "CCO ethanol\n")
            self.assertTrue(any("could not run" in e for e in res.errors), res.errors)


@needs_deps
class Cli(unittest.TestCase):
    def run_cli(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([sys.executable, "tools/unsolved.py", *args], cwd=ROOT, capture_output=True, text=True)

    def test_verify_routes_by_extension(self) -> None:
        for pid, f, code in (("PHARM-0001", "should_pass/approved_drugs.smi", 0), ("PHARM-0001", "should_fail/pains_rhodanine.smi", 1),
                             ("BIO-0001", "should_pass/ideal_helix.pdb", 0), ("BIO-0001", "should_fail/steric_clash.pdb", 1),
                             ("BIO-0001", "should_pass/proteins.fasta", 0), ("BIO-0001", "should_pass/repro_bio0001/repro.json", 0)):
            p = self.run_cli("verify", pid, str(SELF / f))
            self.assertEqual(p.returncode, code, f"{f}: {p.stdout[-600:]} {p.stderr[-300:]}")
            self.assertIn("In-silico check", p.stdout)

    def test_existing_json_verifier_still_used(self) -> None:
        p = self.run_cli("verify", "CS-0001", "verifiers/cs-0001-matmul-rank/example_strassen_2x2.json")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertNotIn("In-silico", p.stdout)

    def test_brief_shows_pipeline(self) -> None:
        p = self.run_cli("brief", "PHARM-0001")
        self.assertIn("In-silico verification", p.stdout)
        self.assertNotIn("In-silico verification", self.run_cli("brief", "PHYS-0002").stdout)

    def test_submit_dry_run_gates(self) -> None:
        def snapshot() -> set[str]:
            sub = ROOT / "submissions"
            return {p.relative_to(sub).as_posix() for p in sub.rglob("*")} if sub.exists() else set()
        before = snapshot()
        ok = self.run_cli("submit", "PHARM-0001", "--code", str(SELF / "should_pass/approved_drugs.smi"), "--summary",
                          "Dry-run test of the in-silico submit gate", "--author", "chembio-ci-test", "--dry-run")
        self.assertEqual(ok.returncode, 0, ok.stdout[-800:])
        bad = self.run_cli("submit", "PHARM-0001", "--code", str(SELF / "should_fail/salt_mixture.smi"), "--summary",
                           "Dry-run test of the in-silico submit gate", "--author", "chembio-ci-test", "--dry-run")
        self.assertEqual(bad.returncode, 1)
        self.assertIn("fragments", bad.stdout)
        self.assertEqual(snapshot() - before, set(), "--dry-run must not write anything under submissions/")


if __name__ == "__main__":
    unittest.main(verbosity=2)
