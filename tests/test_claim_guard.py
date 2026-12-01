#!/usr/bin/env python3
"""Tests for the friendly first-verified-wins claim guard (tools/claim_guard.py).

Unit checks on claim_guard.check plus one end-to-end run of scripts/verify_submissions.py
in explicit-file mode on temporary files (removed afterwards).

  python tests/test_claim_guard.py
"""
from __future__ import annotations

import json
import pathlib
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import claim_guard as cg  # noqa: E402

PASSED: list[str] = []
FAILED: list[str] = []


def check(cond: bool, label: str) -> None:
    (PASSED if cond else FAILED).append(label)
    print(("PASS " if cond else "FAIL ") + label, flush=True)


def ms(handle: str, mid: str = "TST-0001.M1", **extra) -> dict:
    d = {"problem_id": mid.split(".")[0], "contribution_type": "milestone", "milestone_id": mid, "github_handle": handle}
    d.update(extra)
    return d


def audit(handle: str, pid: str, loophole: str, **extra) -> dict:
    d = {"problem_id": pid, "contribution_type": "spec_audit", "github_handle": handle,
         "spec_issue": {"loophole": loophole, "proposed_fix": "x" * 30}}
    d.update(extra)
    return d


def main() -> int:
    PASSED.clear()
    FAILED.clear()
    P = "submissions/solutions/TST-0001/"
    FIRST = P + "alice-first.json"
    existing = [(FIRST, ms("alice"))]

    # ---- milestones / solutions
    err, rev = cg.check(P + "bob-second.json", ms("bob"), existing)
    check(len(err) == 1 and "already claimed by " + FIRST in err[0], "second claim on the same milestone fails")
    check("Thank you @bob" in err[0] and "replication_of" in err[0] and "supersedes" in err[0] and "next open milestone" in err[0],
          "message is warm and offers replication / supersede / next milestone")
    err, rev = cg.check(P + "bob-second.json", ms("bob", "TST-0001.M2"), existing)
    check(not err and not rev, "a different milestone of the same problem passes")
    err, rev = cg.check(P + "bob-rep.json", ms("bob", replication_of="TST-0001/alice-first"), existing)
    check(not err and rev and "replication" in rev[0], "replication_of an existing claim passes, flagged for review")
    err, rev = cg.check(P + "bob-better.json", ms("bob", supersedes="alice-first"), existing)
    check(not err and rev and "supersede" in rev[0], "supersedes an existing claim passes, maintainer compares metrics")
    err, _ = cg.check(P + "bob-x.json", ms("bob", supersedes="TST-0001/nobody-here"), existing)
    check(any("does not match a merged submission" in e for e in err), "supersedes pointing at nothing fails clearly")
    err, _ = cg.check(P + "carol.json", ms("carol"), existing + [(P + "bob-rep.json", ms("bob", replication_of="TST-0001/alice-first"))])
    check(len(err) == 1 and FIRST in err[0], "a replication does not become the claim holder")
    sol = {"problem_id": "TST-0001", "contribution_type": "solution", "github_handle": "dan"}
    err, _ = cg.check(P + "dan-sol.json", sol, existing)
    check(not err, "first solution of a problem passes even when a milestone exists")
    err, _ = cg.check(P + "erin-sol.json", dict(sol, github_handle="erin"), existing + [(P + "dan-sol.json", sol)])
    check(err and "TST-0001 was already claimed" in err[0], "second solution of the same problem fails")
    err, _ = cg.check("submissions/solutions/TST-0002/bob-m1.json", ms("bob", "TST-0002.M1"), existing)
    check(not err, "same milestone number on another problem passes")

    # ---- spec audits
    A1 = "submissions/solutions/TST-0003/alice-audit.json"
    aud = [(A1, audit("alice", "TST-0003", "The verifier reads the weight limit from the payload, so any code passes."))]
    err, _ = cg.check("submissions/solutions/TST-0004/bob-audit.json", audit("bob", "TST-0004", "Different problem loophole text here."), aud)
    check(not err, "spec audit of a different problem passes")
    err, _ = cg.check("submissions/solutions/TST-0003/bob-audit.json", audit("bob", "TST-0003", "Rate target is never checked by the verifier at all."), aud)
    check(err and "acknowledges" in err[0] and "TST-0003/alice-audit" in err[0], "second audit of a problem must acknowledge earlier audits")
    err, _ = cg.check("submissions/solutions/TST-0003/bob-audit.json",
                      audit("bob", "TST-0003", "Rate target is never checked by the verifier at all.", acknowledges=["TST-0003/alice-audit"]), aud)
    check(not err, "acknowledged audit with a different loophole passes")
    err, _ = cg.check("submissions/solutions/TST-0003/bob-audit.json",
                      audit("bob", "TST-0003", "The verifier reads the weight limit from the payload, so any code passes!",
                            acknowledges=["TST-0003/alice-audit"]), aud)
    check(err and "already documented" in err[0], "near-identical loophole is flagged as a duplicate, politely")

    # ---- end to end: verify_submissions.py explicit mode on temporary files
    pid = "CS-0001"
    folder = ROOT / "submissions/solutions" / pid
    created_dir = not folder.exists()
    strassen = json.loads((ROOT / "verifiers/cs-0001-matmul-rank/example_strassen_2x2.json").read_text())
    base = {"schema_version": "1.0", "problem_id": pid, "contribution_type": "milestone", "milestone_id": "CS-0001.M2",
            "models_or_engines": ["claim-guard-test"], "summary": "Temporary claim-guard test submission, safe to delete.",
            "date": "2026-11-29"}
    first = folder / "cg-alice-first.json"
    second = folder / "cg-bob-second.json"
    rep = folder / "cg-carol-replication.json"
    try:
        folder.mkdir(parents=True, exist_ok=True)
        first.write_text(json.dumps(dict(base, github_handle="cg-alice", payload=strassen)))
        swapped = dict(strassen, name="Strassen with a different label")
        second.write_text(json.dumps(dict(base, github_handle="cg-bob", payload=swapped)))
        rep.write_text(json.dumps(dict(base, github_handle="cg-carol", payload=dict(strassen, name="replication run"),
                                       replication_of="CS-0001/cg-alice-first")))
        r = subprocess.run([sys.executable, "scripts/verify_submissions.py", str(second)], cwd=ROOT, capture_output=True, text=True)
        check(r.returncode == 1 and "CS-0001.M2 was already claimed" in r.stdout, "CI fails a second CS-0001.M2 claim with the friendly message")
        r = subprocess.run([sys.executable, "scripts/verify_submissions.py", str(rep)], cwd=ROOT, capture_output=True, text=True)
        check(r.returncode == 0 and "independent replication" in r.stdout, "CI accepts a declared independent replication")
        r = subprocess.run([sys.executable, "scripts/verify_submissions.py"], cwd=ROOT, capture_output=True, text=True)
        check("already claimed" not in r.stdout, "full-repository mode never re-judges merged history")
    finally:
        for p in (first, second, rep):
            p.unlink(missing_ok=True)
        if created_dir and folder.exists() and not any(folder.iterdir()):
            shutil.rmtree(folder)

    print(f"\n{len(PASSED)} passed, {len(FAILED)} failed")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
