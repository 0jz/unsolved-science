#!/usr/bin/env python3
"""Tests for `python tools/unsolved.py submit` (no network, leaves the repo unchanged).

Covers: solution mode, dead-end mode, verifier gate (+ --draft override), --dry-run,
the no-`gh` fallback (git push + pre-filled compare URL), and the full --open-pr flow
against a local bare "upstream" with a fake `gh` (direct push and fork paths).
Only file:// git URLs are allowed during the run, so nothing can reach GitHub.

  python tests/test_autosubmit.py
"""
from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PY = sys.executable
PASSED: list[str] = []
FAILED: list[str] = []
TMP = pathlib.Path(tempfile.mkdtemp(prefix="unsolved-autosubmit-"))
UP = TMP / "upstream.git"
FORK = TMP / "fork.git"
GHLOG = TMP / "gh.log"
FAKE_GH = TMP / "gh"
HANDLE = "e2e-autosubmit"
CREATED_BRANCHES: list[str] = []

FAKE_GH.write_text(f"""#!{PY}
import json, os, subprocess, sys
a = sys.argv[1:]
open({str(GHLOG)!r}, "a").write(json.dumps(a) + "\\n")
if a[:2] == ["auth", "status"]:
    sys.exit(0 if os.environ.get("FAKE_GH_AUTH", "1") == "1" else 1)
if a[:1] == ["api"] and a[1].startswith("repos/"):
    print(os.environ.get("FAKE_GH_PUSH", "true")); sys.exit(0)
if a[:2] == ["api", "user"]:
    print("fake-contributor"); sys.exit(0)
if a[:2] == ["repo", "fork"]:
    name = a[a.index("--remote-name") + 1]
    subprocess.run(["git", "remote", "add", name, {str(FORK)!r}], check=True); sys.exit(0)
if a[:2] == ["pr", "create"]:
    body = open(a[a.index("--body-file") + 1]).read()
    open({str(GHLOG)!r}, "a").write(json.dumps({{"body": body}}) + "\\n")
    print("https://github.com/Okidoki9903/unsolved-science/pull/999"); sys.exit(0)
sys.exit(1)
""")
FAKE_GH.chmod(0o755)


def check(cond: bool, label: str) -> None:
    (PASSED if cond else FAILED).append(label)
    print(("PASS " if cond else "FAIL ") + label, flush=True)


def git(*a: str, cwd: pathlib.Path = ROOT) -> str:
    return subprocess.run(["git", *a], cwd=cwd, capture_output=True, text=True, check=True).stdout.strip()


def submit(*args: str, gh: str | None = str(FAKE_GH), **env: str) -> subprocess.CompletedProcess:
    e = {**os.environ, "UNSOLVED_UPSTREAM_URL": str(UP), "UNSOLVED_GH": gh or "", "GIT_ALLOW_PROTOCOL": "file",
         "GIT_AUTHOR_NAME": HANDLE, "GIT_AUTHOR_EMAIL": f"{HANDLE}@users.noreply.github.com",
         "GIT_COMMITTER_NAME": HANDLE, "GIT_COMMITTER_EMAIL": f"{HANDLE}@users.noreply.github.com", **env}
    return subprocess.run([PY, "tools/unsolved.py", "submit", *args, "--author", HANDLE], cwd=ROOT,
                          capture_output=True, text=True, env=e)


def gh_calls() -> list:
    return [json.loads(l) for l in GHLOG.read_text().splitlines()] if GHLOG.exists() else []


def cleanup_files() -> None:
    for base in ("solutions", "graveyard"):
        for pid_dir in (ROOT / "submissions" / base).glob("*"):
            if not pid_dir.is_dir():
                continue
            for f in list(pid_dir.glob(f"{HANDLE}-*.json")):
                f.unlink()
            art = pid_dir / "artifacts"
            for d in list(art.glob(f"{HANDLE}-*")) if art.exists() else []:
                shutil.rmtree(d)
            for d in (art, pid_dir):
                try:
                    d.rmdir()
                except OSError:
                    pass


def main() -> int:
    status_before = git("status", "--porcelain")
    head_before = git("rev-parse", "HEAD")
    branch_before = git("rev-parse", "--abbrev-ref", "HEAD")
    subprocess.run(["git", "init", "--quiet", "--bare", str(UP)], check=True)
    subprocess.run(["git", "init", "--quiet", "--bare", str(FORK)], check=True)
    git("push", "--quiet", str(UP), "HEAD:refs/heads/main")
    strassen = ROOT / "verifiers" / "cs-0001-matmul-rank" / "example_strassen_2x2.json"
    bogus = TMP / "bogus.json"
    bad = json.loads(strassen.read_text())
    key = next(k for k, v in bad.items() if isinstance(v, list))
    bad[key] = bad[key][:-1]
    bogus.write_text(json.dumps(bad))
    code = TMP / "reproduce.py"
    code.write_text("print('reproduction script')\n")
    try:
        # 1. dry-run solution (machine verifier, milestone) writes nothing
        r = submit("CS-0001", "--type", "milestone", "--milestone-id", "CS-0001.M1", "--payload", str(strassen),
                   "--summary", "Rank-7 Strassen decomposition re-verified exactly over Q", "--agent", "test-agent", "--dry-run")
        check(r.returncode == 0 and "[PASS]" in r.stdout and "[dry-run]" in r.stdout, "dry-run milestone: verifier passes, plan printed")
        check("vs current record:" in r.stdout and "delta +0" in r.stdout, "dry-run shows score delta vs current record")
        check(not list((ROOT / "submissions/solutions").glob(f"*/{HANDLE}-*.json")), "dry-run leaves no files behind")
        check(git("status", "--porcelain") == status_before, "dry-run leaves git status unchanged")

        # 2. verifier gate: a 'solution' that only matches the record is refused, nothing pushed
        r = submit("CS-0001", "--payload", str(strassen), "--summary", "Claiming a record with the known rank-7 algorithm",
                   "--open-pr", "--slug", "gate")
        check(r.returncode == 1 and "Verification FAILED" in r.stdout and "nothing pushed" in r.stdout, "gate: non-record solution refused")
        check("submit/cs-0001-e2e-autosubmit-gate" not in git("branch", "--list", "submit/*"), "gate: no branch created")
        cleanup_files()

        # 3. verifier gate with a broken payload
        r = submit("CS-0001", "--type", "milestone", "--milestone-id", "CS-0001.M1", "--payload", str(bogus),
                   "--summary", "Broken decomposition that should be rejected", "--dry-run")
        check(r.returncode == 1 and "[FAIL]" in r.stdout, "gate: invalid payload rejected by the real verifier")
        check(not list((ROOT / "submissions/solutions").glob(f"*/{HANDLE}-*.json")), "gate dry-run cleans its file")

        # 4. no gh -> fallback with exact git push + pre-filled compare URL
        GHLOG.unlink(missing_ok=True)
        r = submit("PHYS-0005", "--dead-end", "--method", "Pure Alcubierre top-hat shape function at subluminal speed",
                   "--why-failed", "Eulerian energy density is negative wherever df/dr is nonzero, so the WEC fails.",
                   "--open-pr", "--slug", "fallback", gh=None)
        br = f"graveyard/phys-0005-{HANDLE}-fallback"
        CREATED_BRANCHES.append(br)
        check(r.returncode == 0 and f"git push <your-fork-remote> {br}" in r.stdout, "fallback: exact git push command printed")
        check("https://github.com/Okidoki9903/unsolved-science/compare/main...YOUR_GITHUB_USER:" in r.stdout
              and "expand=1&title=" in r.stdout, "fallback: pre-filled compare/PR URL printed")
        files = git("diff", "--name-only", f"{br}~1", br).splitlines()
        check(files == [f"submissions/graveyard/PHYS-0005/{HANDLE}-fallback.json"], "fallback: local branch commit contains ONLY the new file")
        check(not GHLOG.exists(), "fallback: gh never called")
        cleanup_files()

        # 5. full --open-pr, contributor with push rights (direct push to upstream)
        GHLOG.unlink(missing_ok=True)
        r = submit("PHYS-0005", "--payload", str(strassen), "--code", str(code),
                   "--summary", "Candidate positive-energy warp metric family with reproduction script",
                   "--agent", "test-agent", "--notes", "compute: 2 CPU hours", "--open-pr", "--slug", "direct")
        br = f"submit/phys-0005-{HANDLE}-direct"
        CREATED_BRANCHES.append(br)
        check(r.returncode == 0 and "Pull request opened: https://github.com/" in r.stdout, "open-pr (push rights): PR opened")
        remote_files = git("diff", "--name-only", "main", br, cwd=UP).splitlines()
        check(sorted(remote_files) == sorted([f"submissions/solutions/PHYS-0005/{HANDLE}-direct.json",
                                               f"submissions/solutions/PHYS-0005/artifacts/{HANDLE}-direct/reproduce.py"]),
              "open-pr: pushed branch has only the submission + its artifact")
        calls = gh_calls()
        pr = next((c for c in calls if isinstance(c, list) and c[:2] == ["pr", "create"]), [])
        body = next((c["body"] for c in calls if isinstance(c, dict)), "")
        check("--head" in pr and pr[pr.index("--head") + 1] == br and "--draft" not in pr, "open-pr: gh pr create targets main with the branch")
        check("## Checklist (all PRs)" in body and "compute: 2 CPU hours" in body and "Local verification" in body,
              "open-pr: PR body follows the template with verification + notes")
        check(git("rev-parse", "HEAD") == head_before and git("rev-parse", "--abbrev-ref", "HEAD") == branch_before,
              "open-pr: current branch and HEAD untouched")
        cleanup_files()

        # 6. no push rights -> fork, push to fork, PR head owner:branch
        GHLOG.unlink(missing_ok=True)
        r = submit("PHYS-0005", "--dead-end", "--method", "Natario zero-expansion warp drive with positive density",
                   "--why-failed", "Natario metrics still require negative energy density in the shell for any v_s.",
                   "--open-pr", "--slug", "fork", FAKE_GH_PUSH="false")
        br = f"graveyard/phys-0005-{HANDLE}-fork"
        CREATED_BRANCHES.append(br)
        pr = next((c for c in gh_calls() if isinstance(c, list) and c[:2] == ["pr", "create"]), [])
        check(r.returncode == 0 and "your fork fake-contributor/" in r.stdout, "fork path: pushed to fork")
        check(git("rev-parse", "--verify", br, cwd=FORK) != "", "fork path: branch exists on the fork")
        check(pr and pr[pr.index("--head") + 1] == f"fake-contributor:{br}", "fork path: PR head is fork-owner:branch")

        # 7. --draft lets an unverifiable claim through as a draft PR
        GHLOG.unlink(missing_ok=True)
        r = submit("CS-0001", "--payload", str(bogus), "--summary", "Manual-review claim that fails the verifier",
                   "--open-pr", "--draft", "--slug", "draft")
        CREATED_BRANCHES.append(f"submit/cs-0001-{HANDLE}-draft")
        pr = next((c for c in gh_calls() if isinstance(c, list) and c[:2] == ["pr", "create"]), [])
        check(r.returncode == 0 and "--draft" in pr, "--draft: failing submission opened as draft PR")
        cleanup_files()

        # 8. legacy commands still work
        r = subprocess.run([PY, "tools/unsolved.py", "check"], cwd=ROOT, capture_output=True, text=True)
        check(r.returncode == 0, "check (all submissions) still passes")
        r = subprocess.run([PY, "tools/unsolved.py", "brief", "PHYS-0005"], cwd=ROOT, capture_output=True, text=True)
        check("HOW TO SUBMIT" in r.stdout and "submit PHYS-0005 --dead-end" in r.stdout and "--open-pr" in r.stdout,
              "brief includes the one-command submit instructions")
    finally:
        cleanup_files()
        for b in CREATED_BRANCHES:
            subprocess.run(["git", "branch", "-D", b], cwd=ROOT, capture_output=True)
        subprocess.run(["git", "remote", "remove", "unsolved-fork"], cwd=ROOT, capture_output=True)
        shutil.rmtree(TMP, ignore_errors=True)
    check(git("status", "--porcelain") == status_before, "repo left exactly as found")
    print(f"\n{len(PASSED)} passed, {len(FAILED)} failed")
    return 0 if not FAILED else 1


if __name__ == "__main__":
    sys.exit(main())
