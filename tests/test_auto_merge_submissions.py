#!/usr/bin/env python3
"""Unit tests for the auto-merge eligibility guards (no network)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
import auto_merge_submissions as am  # noqa: E402


def _file(path: str, status: str = "added", sha: str = "abc") -> dict:
    return {"filename": path, "status": status, "sha": sha}


def _pr(**overrides) -> dict:
    data = {
        "number": 42,
        "state": "open",
        "draft": False,
        "locked": False,
        "mergeable": True,
        "mergeable_state": "clean",
        "title": "Add MATH-10170 proof",
        "user": {"login": "alice"},
        "base": {"ref": "main"},
        "head": {"sha": "deadbeef"},
    }
    data.update(overrides)
    return data


def _check(name: str, conclusion: str = "success", status: str = "completed", id_: int = 1) -> dict:
    return {"name": name, "conclusion": conclusion, "status": status, "id": id_}


def _green_checks(*extra: dict) -> list[dict]:
    return [
        _check("validate-and-verify", id_=10),
        *extra,
    ]


SAFE_PY = '''\
"""A tiny helper used by the verifier."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def score(xs):
    return sum(xs)

def main():
    out = ROOT / "result.txt"
    out.write_text("ok\\n", encoding="utf-8")
'''

SAFE_LEAN = """
theorem two_plus_two : 2 + 2 = 4 := by
  native_decide -- this comment should be ignored
  -- axiom Nat
  -- sorry
  rfl
"""

# The comment-stripped version of SAFE_LEAN must not contain native_decide.
SAFE_LEAN_CLEAN = """
theorem two_plus_two : 2 + 2 = 4 := by
  rfl
"""

SAFE_JSON = """
{
  "problem_id": "MATH-10170",
  "contribution_type": "spec_audit",
  "summary": "already known result"
}
"""


class PathGuardTests(unittest.TestCase):
    def test_valid_solution_and_graveyard_paths(self) -> None:
        good = [
            "submissions/solutions/MATH-10170/alice-solution.json",
            "submissions/solutions/MATH-10170/artifacts/proof.lean",
            "submissions/graveyard/ARXM-30144/alice-dead-end.json",
            "submissions/graveyard/CS-0001/artifacts/notes.md",
            "submissions/solutions/PHYS-0005/artifacts/nested/verify.py",
        ]
        for path in good:
            self.assertTrue(am.allowed_submission_path(path), path)

    def test_rejects_core_infra_and_escape_paths(self) -> None:
        bad = [
            ".github/workflows/verify-pr.yml",
            "scripts/verify_submissions.py",
            "tools/unsolved.py",
            "web/index.html",
            "README.md",
            "submissions/README.md",
            "submissions/solutions/README.md",
            "submissions/solutions/MATH-10170",
            "submissions/other/MATH-10170/file.json",
            "submissions/solutions/../tools/evil.py",
            "submissions/solutions/MATH-10170/../../tools/evil.py",
            "/submissions/solutions/MATH-10170/x.json",
            "submissions\\solutions\\MATH-10170\\x.json",
            "submissions/solutions/not-an-id/x.json",
            "artifacts/foo.py",
        ]
        for path in bad:
            self.assertFalse(am.allowed_submission_path(path), path)


class FileListTests(unittest.TestCase):
    def test_safe_spec_audit_is_eligible(self) -> None:
        files = [
            _file("submissions/solutions/MATH-10500/0jz-solution.json"),
            _file("submissions/solutions/MATH-10500/artifacts/check.py"),
        ]
        self.assertTrue(am.evaluate_files(files))

    def test_safe_graveyard_is_eligible(self) -> None:
        files = [_file("submissions/graveyard/PHYS-0001/alice-dead-end.json")]
        self.assertTrue(am.evaluate_files(files))

    def test_safe_lean_submission_is_eligible(self) -> None:
        files = [
            _file("submissions/solutions/ARXM-30144/alice-solution.json"),
            _file("submissions/solutions/ARXM-30144/artifacts/Proof.lean"),
        ]
        self.assertTrue(am.evaluate_files(files))
        self.assertTrue(am.has_lean_files(files))

    def test_modified_existing_file_is_rejected(self) -> None:
        files = [_file("submissions/solutions/MATH-10170/alice-solution.json", status="modified")]
        decision = am.evaluate_files(files)
        self.assertFalse(decision)
        self.assertIn("modified", decision.reason)

    def test_deleted_file_is_rejected(self) -> None:
        files = [_file("submissions/solutions/MATH-10170/old.json", status="removed")]
        decision = am.evaluate_files(files)
        self.assertFalse(decision)
        self.assertIn("removed", decision.reason)

    def test_core_infra_is_rejected(self) -> None:
        files = [
            _file("submissions/solutions/MATH-10170/alice-solution.json"),
            _file(".github/workflows/auto-merge.yml"),
        ]
        decision = am.evaluate_files(files)
        self.assertFalse(decision)
        self.assertIn(".github/workflows/auto-merge.yml", decision.reason)

    def test_empty_and_renamed_are_rejected(self) -> None:
        self.assertFalse(am.evaluate_files([]))
        decision = am.evaluate_files([
            _file("submissions/solutions/MATH-10170/new.json", status="renamed"),
        ])
        self.assertFalse(decision)


class CheckGuardTests(unittest.TestCase):
    def test_green_plain_pr_is_eligible(self) -> None:
        decision = am.evaluate_checks(_green_checks(), has_lean=False, requires_chembio=False)
        self.assertTrue(decision)

    def test_lean_pr_requires_lean_verify_success(self) -> None:
        missing = am.evaluate_checks(_green_checks(), has_lean=True, requires_chembio=False)
        self.assertFalse(missing)
        self.assertIn("lean-verify", missing.reason)
        ok = am.evaluate_checks(
            _green_checks(_check("lean-verify", id_=11)),
            has_lean=True,
            requires_chembio=False,
        )
        self.assertTrue(ok)

    def test_chembio_required_or_present_must_succeed(self) -> None:
        missing = am.evaluate_checks(_green_checks(), has_lean=False, requires_chembio=True)
        self.assertFalse(missing)
        present_failed = am.evaluate_checks(
            _green_checks(_check("chem-bio-verify", conclusion="failure", id_=12)),
            has_lean=False,
            requires_chembio=False,
        )
        self.assertFalse(present_failed)
        ok = am.evaluate_checks(
            _green_checks(_check("chem-bio-verify", id_=12)),
            has_lean=False,
            requires_chembio=True,
        )
        self.assertTrue(ok)

    def test_failed_cancelled_timeout_queued_in_progress_rejected(self) -> None:
        cases = [
            _check("validate-and-verify", conclusion="failure", id_=1),
            _check("validate-and-verify", conclusion="cancelled", id_=1),
            _check("validate-and-verify", conclusion="timed_out", id_=1),
            _check("validate-and-verify", status="queued", conclusion="", id_=1),
            _check("validate-and-verify", status="in_progress", conclusion="", id_=1),
            _check("some-other-check", conclusion="failure", id_=99),
        ]
        for run in cases:
            decision = am.evaluate_checks([run, _check("validate-and-verify", id_=10)] if run["name"] != "validate-and-verify" else [run],
                                          has_lean=False, requires_chembio=False)
            # The first five replace validate-and-verify; the last keeps it and adds a failure.
            if run["name"] == "validate-and-verify":
                decision = am.evaluate_checks([run], has_lean=False, requires_chembio=False)
            self.assertFalse(decision, run)

    def test_latest_check_run_wins_over_a_previous_failure(self) -> None:
        runs = [
            _check("validate-and-verify", conclusion="failure", id_=1),
            _check("validate-and-verify", conclusion="success", id_=2),
        ]
        self.assertTrue(am.evaluate_checks(runs, has_lean=False, requires_chembio=False))

    def test_artifacts_folder_requires_chembio(self) -> None:
        files = [_file("submissions/solutions/CHEM-10008/artifacts/mol.sdf")]
        self.assertTrue(am.requires_chem_bio_check(files))
        json_only = [_file("submissions/solutions/MATH-10170/alice-solution.json")]
        self.assertFalse(am.requires_chem_bio_check(json_only))


class SafetyScanTests(unittest.TestCase):
    def test_safe_python_json_and_commented_lean_pass(self) -> None:
        files = [
            (_file("submissions/solutions/MATH-10170/alice-solution.json"), SAFE_JSON),
            (_file("submissions/solutions/MATH-10170/artifacts/helper.py"), SAFE_PY),
            (_file("submissions/solutions/MATH-10170/artifacts/Proof.lean"), SAFE_LEAN_CLEAN),
        ]
        self.assertTrue(am.evaluate_file_contents(files))
        # Comments mentioning sorry/axiom/native_decide are ignored.
        lean_with_comments = (
            "theorem t : True := by\n"
            "  -- sorry\n"
            "  /- axiom Nat -/\n"
            "  -- native_decide\n"
            "  trivial\n"
        )
        self.assertEqual(am.scan_text_safety("Proof.lean", lean_with_comments), [])

    def test_unsafe_python_is_rejected(self) -> None:
        cases = {
            "subprocess": "import subprocess\nsubprocess.run(['ls'])\n",
            "eval(": "print(eval('1+1'))\n",
            "os.system": "import os\nos.system('rm -rf /')\n",
        }
        for label, src in cases.items():
            reasons = am.scan_text_safety("submissions/solutions/MATH-10170/artifacts/x.py", src)
            self.assertTrue(any(label in r for r in reasons), (label, reasons))

    def test_secret_like_tokens_are_rejected(self) -> None:
        secrets = [
            "token = 'ghp_" + ("a" * 36) + "'\n",
            "token = 'github_pat_" + ("b" * 22) + "'\n",
            "token = 'sk-" + ("c" * 20) + "'\n",
            "key = 'AKIA" + ("D" * 16) + "'\n",
            "-----BEGIN RSA PRIVATE KEY-----\nMIIEowIBAAK\n",
        ]
        for src in secrets:
            reasons = am.scan_text_safety("submissions/solutions/MATH-10170/artifacts/notes.md", src)
            self.assertTrue(reasons, src)

    def test_shell_script_is_rejected(self) -> None:
        reasons = am.scan_text_safety("submissions/solutions/MATH-10170/artifacts/run.sh", "echo hi\n")
        self.assertTrue(any("shell" in r for r in reasons), reasons)
        reasons = am.scan_text_safety("submissions/solutions/MATH-10170/artifacts/run.py", "#!/bin/bash\necho hi\n")
        self.assertTrue(any("shebang" in r for r in reasons), reasons)

    def test_lean_sorry_and_axiom_are_rejected(self) -> None:
        sorry_src = "theorem t : True := by\n  sorry\n"
        axiom_src = "axiom magic : True\n"
        admit_src = "theorem t : True := by\n  admit\n"
        decide_src = "theorem t : 1 + 1 = 2 := by\n  native_decide\n"
        for src, needle in (
            (sorry_src, "sorry"),
            (axiom_src, "axiom"),
            (admit_src, "admit"),
            (decide_src, "native_decide"),
        ):
            reasons = am.scan_text_safety("Proof.lean", src)
            self.assertTrue(any(needle in r for r in reasons), (needle, reasons))

    def test_parent_directory_writes_are_rejected(self) -> None:
        src = "from pathlib import Path\nPath('../escape.txt').write_text('x')\n"
        reasons = am.scan_text_safety("submissions/solutions/MATH-10170/artifacts/x.py", src)
        self.assertTrue(any("outside" in r for r in reasons), reasons)


class PrStateAndEligibilityTests(unittest.TestCase):
    def test_open_mergeable_pr_passes_state_guard(self) -> None:
        self.assertTrue(am.evaluate_pr_state(_pr()))

    def test_draft_closed_conflicted_behind_rejected(self) -> None:
        self.assertFalse(am.evaluate_pr_state(_pr(draft=True)))
        self.assertFalse(am.evaluate_pr_state(_pr(state="closed")))
        self.assertFalse(am.evaluate_pr_state(_pr(mergeable=False, mergeable_state="dirty")))
        self.assertFalse(am.evaluate_pr_state(_pr(mergeable=True, mergeable_state="behind")))
        self.assertFalse(am.evaluate_pr_state(_pr(mergeable=None, mergeable_state="unknown")))
        self.assertFalse(am.evaluate_pr_state(_pr(base={"ref": "dev"})))

    def test_full_eligibility_for_safe_lean_pr(self) -> None:
        files = [
            _file("submissions/solutions/ARXM-30144/alice-solution.json"),
            _file("submissions/solutions/ARXM-30144/artifacts/Proof.lean"),
        ]
        contents = [
            (files[0], SAFE_JSON),
            (files[1], "theorem t : True := by\n  trivial\n"),
        ]
        checks = _green_checks(_check("lean-verify", id_=11), _check("chem-bio-verify", id_=12))
        decision = am.evaluate_eligibility(_pr(), files, checks, contents)
        self.assertTrue(decision, decision.reason)

    def test_full_eligibility_rejects_unsafe_or_incomplete(self) -> None:
        files = [_file("submissions/solutions/MATH-10170/artifacts/x.py")]
        contents = [(files[0], "import subprocess\n")]
        checks = _green_checks(_check("chem-bio-verify", id_=12))
        decision = am.evaluate_eligibility(_pr(), files, checks, contents)
        self.assertFalse(decision)
        self.assertIn("subprocess", decision.reason)

        decision = am.evaluate_eligibility(
            _pr(),
            [_file(".github/workflows/verify-pr.yml")],
            checks,
            [],
        )
        self.assertFalse(decision)

        decision = am.evaluate_eligibility(
            _pr(),
            [_file("submissions/solutions/MATH-10170/alice-solution.json")],
            [_check("validate-and-verify", status="in_progress", conclusion="")],
            [(_file("submissions/solutions/MATH-10170/alice-solution.json"), SAFE_JSON)],
        )
        self.assertFalse(decision)
        self.assertIn("in_progress", decision.reason)


class ThankYouAndTitleTests(unittest.TestCase):
    def test_squash_title_includes_number(self) -> None:
        self.assertEqual(am.squash_title(_pr()), "Add MATH-10170 proof (#42)")
        self.assertEqual(am.squash_title(_pr(title="Add MATH-10170 proof (#42)")), "Add MATH-10170 proof (#42)")

    def test_thank_you_marker_and_dedup(self) -> None:
        body = am.thank_you_body(_pr())
        self.assertIn("@alice", body)
        self.assertIn(am.MARKER, body)
        self.assertTrue(am.already_thanked([{"body": body, "user": {"login": "github-actions[bot]"}}]))
        self.assertFalse(am.already_thanked([{"body": "looks good", "user": {"login": "bob"}}]))


class ChemBioPathTests(unittest.TestCase):
    def test_repro_manifest_requires_chembio(self) -> None:
        self.assertTrue(am.requires_chem_bio_check([
            _file("submissions/solutions/CHEM-10008/repro.json"),
        ]))
        self.assertTrue(am.requires_chem_bio_check([
            _file("submissions/solutions/CHEM-10008/bundle.repro.json"),
        ]))


if __name__ == "__main__":
    unittest.main()
