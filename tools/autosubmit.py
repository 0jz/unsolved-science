#!/usr/bin/env python3
"""One-command autonomous submission: build file -> verify -> branch -> commit -> push -> PR.

Used by `python tools/unsolved.py submit <ID> ...`. Standard library only.

Git safety: the contribution commit is built with a temporary index on top of the
upstream `main`, so your working tree, index and current branch are never touched and
ONLY the new submission files end up in the commit.

Environment overrides (tests / mirrors):
  UNSOLVED_UPSTREAM_REPO  owner/name on GitHub (default Okidoki9903/unsolved-science)
  UNSOLVED_UPSTREAM_URL   git URL used to fetch main and push when you have write access
  UNSOLVED_GH             path of the gh executable (default: gh on PATH; empty = pretend missing)
"""
from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import urllib.parse
from typing import Any

import submission_lib as sl

ROOT = sl.ROOT
DEFAULT_REPO = "Okidoki9903/unsolved-science"


def upstream_repo() -> str:
    return os.environ.get("UNSOLVED_UPSTREAM_REPO", DEFAULT_REPO)


def upstream_url() -> str:
    return os.environ.get("UNSOLVED_UPSTREAM_URL", f"https://github.com/{upstream_repo()}.git")


def _git(*args: str, env: dict[str, str] | None = None, check: bool = True, input_: str | None = None) -> str:
    proc = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True,
                          env={**os.environ, **(env or {})}, input=input_)
    if check and proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {proc.stderr.strip() or proc.stdout.strip()}")
    return proc.stdout.strip()


def gh_path() -> str | None:
    override = os.environ.get("UNSOLVED_GH")
    if override is not None:
        return override if override and pathlib.Path(override).exists() else None
    return shutil.which("gh")


def _gh(gh: str, *args: str, check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run([gh, *args], cwd=ROOT, capture_output=True, text=True)
    if check and proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args)} failed: {proc.stderr.strip() or proc.stdout.strip()}")
    return proc


def gh_ready(gh: str | None) -> bool:
    return bool(gh) and _gh(gh, "auth", "status", check=False).returncode == 0


# --------------------------------------------------------------------------- PR text
LABELS = {"dead_end": "Dead end", "solution": "Solution", "milestone": "Milestone",
          "spec_audit": "Spec audit", "reduction": "Reduction",
          "wet_lab_prediction": "Testable prediction", "lab_confirmation": "Lab confirmation"}


def pr_title(entry: dict[str, Any]) -> str:
    what = entry.get("summary") or entry.get("approach") or ""
    t = f"[{entry['problem_id']}] {LABELS[entry['contribution_type']]}: {what}"
    return t if len(t) <= 110 else t[:107].rstrip() + "..."


def pr_body(entry: dict[str, Any], files: list[str], res: "sl.Result", notes: str = "", unverified: bool = False) -> str:
    ctype = entry["contribution_type"]
    x = lambda ok: "x" if ok else " "  # noqa: E731
    verdict = "PASS" if res.ok else "FAIL (draft, needs manual review)"
    summary = entry.get("summary") or f"**Approach:** {entry.get('approach', '')}\n\n**Why it fails:** {entry.get('reason', '')}"
    lines = [
        "<!-- Opened automatically by `python tools/unsolved.py submit`. -->",
        "",
        "## Contribution",
        "",
        f"- **Type:** {ctype}",
        f"- **Problem:** {entry['problem_id']}" + (f" ({entry['milestone_id']})" if entry.get("milestone_id") else ""),
        f"- **Submission file:** {', '.join('`' + f + '`' for f in files)}",
        f"- **Models / engines used:** {', '.join(entry.get('models_or_engines', []))}"
        + (f" · agent: {entry['agent']}" if entry.get("agent") else ""),
        "",
        "### Summary",
        summary,
        "",
        "### Local verification",
        f"- Result: **{verdict}**",
    ]
    if res.verifier_script:
        lines.append(f"- Verifier: `{res.verifier_script}` (sha256 `{(res.verifier_sha256 or '')[:16]}`)")
    if res.payload_sha256:
        lines.append(f"- Payload sha256: `{res.payload_sha256}`")
    for h in res.human_review:
        lines.append(f"- Needs human review: {h}")
    for e in res.errors:
        lines.append(f"- Error: {e}")
    if res.verifier_report:
        lines += ["", "<details><summary>Verifier report</summary>", "", "```json",
                  json.dumps(res.verifier_report, indent=2, ensure_ascii=False)[:5000], "```", "", "</details>"]
    lines += [
        "",
        "## Checklist (all PRs)",
        "",
        "- [x] The file was created with `python tools/unsolved.py submit`.",
        f"- [{x(res.ok)}] `python tools/unsolved.py check <my file>` passes locally.",
        "- [x] I only used my public GitHub handle (no real name, email or other personal data).",
        "- [x] I read the problem's brief (`python tools/unsolved.py brief <ID>`) and its known dead ends.",
        "- [x] This PR does not modify `verifiers/`, `tools/`, `scripts/`, `schemas/` or `.github/`.",
    ]
    if ctype in ("solution", "milestone"):
        lines += ["", "### Solution / milestone",
                  f"- [{x(res.ok)}] The verifier input is in `payload` (or a `.json` `artifact_file`) and the registered verifier accepts it.",
                  "- [x] I did not exploit an underspecified definition (anti-loophole rule)."]
    if ctype == "wet_lab_prediction":
        card = entry.get("prediction_card") or {}
        lines += ["", "### Testable Prediction Card",
                  f"- [x] `prediction`: {card.get('prediction', '')}",
                  f"- [x] `falsification_criterion`: {card.get('falsification_criterion', '')}",
                  f"- [x] `minimal_protocol`: {card.get('minimal_protocol', '')}",
                  "- [x] This is a testable hypothesis, not a formal solution."]
    if ctype == "lab_confirmation":
        conf = entry.get("lab_confirmation") or {}
        evidence = conf.get("evidence_doi") or conf.get("evidence_url") or ""
        lines += ["", "### Lab confirmation",
                  f"- [x] `outcome`: {conf.get('outcome', '')}",
                  f"- [x] `prediction_ref`: {conf.get('prediction_ref', '')}",
                  f"- [x] `lab_or_authors`: {conf.get('lab_or_authors', '')}",
                  f"- [x] Evidence: {evidence}",
                  "- [x] This records experimental confirmation or refutation and co-credits the prediction author; it does not change formal solved status."]
    if ctype == "dead_end":
        lines += ["", "### Dead end", "- [x] `reason` gives the exact reason the approach fails."]
    default_note = "UNVERIFIED: submitted with --draft for manual review." if unverified else "None."
    lines += ["", "## Notes for the maintainer", notes or default_note]
    return "\n".join(lines) + "\n"


def compare_url(branch: str, head_owner: str | None, entry: dict[str, Any], body: str) -> str:
    head = f"{head_owner}:{branch}" if head_owner else branch
    q = urllib.parse.urlencode({"expand": "1", "title": pr_title(entry), "body": body[:4000]})
    return f"https://github.com/{upstream_repo()}/compare/main...{urllib.parse.quote(head, safe=':/')}?{q}"


# --------------------------------------------------------------------------- git
def build_commit(files: list[pathlib.Path], message: str) -> tuple[str, str]:
    """Commit `files` on top of upstream main without touching the working tree. Returns (sha, base)."""
    _git("fetch", "--quiet", upstream_url(), "main")
    base = _git("rev-parse", "FETCH_HEAD")
    with tempfile.TemporaryDirectory() as tmp:
        env = {"GIT_INDEX_FILE": str(pathlib.Path(tmp) / "index")}
        _git("read-tree", base, env=env)
        for f in files:
            blob = _git("hash-object", "-w", str(f))
            _git("update-index", "--add", "--cacheinfo", f"100644,{blob},{sl.rel(f)}", env=env)
        tree = _git("write-tree", env=env)
    sha = _git("commit-tree", tree, "-p", base, input_=message + "\n")
    return sha, base


def fallback(branch: str, entry: dict[str, Any], body: str, why: str) -> None:
    print(f"\n{why}")
    print("Finish in two steps (nothing else to edit):")
    print(f"  1. git push <your-fork-remote> {branch}")
    print(f"     (no fork yet? https://github.com/{upstream_repo()}/fork · with write access: git push origin {branch})")
    print("  2. Open the pre-filled PR page (replace YOUR_GITHUB_USER with the fork owner):")
    print(f"     {compare_url(branch, 'YOUR_GITHUB_USER', entry, body)}")
    print(f"     same-repo branch: {compare_url(branch, None, entry, body)}")
    print("Tip: install GitHub CLI (https://cli.github.com) + `gh auth login` and this step becomes automatic.")


def open_pr(entry: dict[str, Any], files: list[pathlib.Path], branch: str, res: "sl.Result",
            notes: str, draft: bool) -> int:
    rel_files = [sl.rel(f) for f in files]
    body = pr_body(entry, rel_files, res, notes, unverified=draft and not res.ok)
    title = pr_title(entry)
    try:
        sha, base = build_commit(files, title)
    except RuntimeError as exc:
        print(f"Could not build the commit: {exc}")
        if "identity" in str(exc) or "email" in str(exc):
            print("Set an anonymous git identity once, e.g.:\n"
                  "  git config user.name <github-handle>\n"
                  "  git config user.email <github-handle>@users.noreply.github.com")
        return 1
    _git("branch", "-f", branch, sha)
    print(f"Committed {len(files)} file(s) on local branch {branch} ({sha[:10]}, on top of upstream main {base[:10]})")
    print("Your working tree and current branch were not touched.")

    gh = gh_path()
    if not gh_ready(gh):
        fallback(branch, entry, body, "`gh` is not installed or not logged in, so the PR was not opened automatically.")
        return 0

    perm = _gh(gh, "api", f"repos/{upstream_repo()}", "--jq", ".permissions.push", check=False)
    can_push = perm.returncode == 0 and perm.stdout.strip() == "true"
    head_owner = None
    repo_name = upstream_repo().split("/")[1]
    try:
        if can_push:
            _git("push", upstream_url(), f"{sha}:refs/heads/{branch}")
            print(f"Pushed {branch} to {upstream_repo()}")
        else:
            login = _gh(gh, "api", "user", "--jq", ".login").stdout.strip()
            remote = "unsolved-fork"
            if remote not in _git("remote").split():
                _gh(gh, "repo", "fork", upstream_repo(), "--clone=false", "--remote", "--remote-name", remote, check=False)
            if remote not in _git("remote").split():
                _git("remote", "add", remote, f"https://github.com/{login}/{repo_name}.git")
            _git("push", "--force", remote, f"{sha}:refs/heads/{branch}")
            head_owner = login
            print(f"Pushed {branch} to your fork {login}/{repo_name}")
    except RuntimeError as exc:
        fallback(branch, entry, body, f"Push failed: {exc}")
        return 1

    with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False, encoding="utf-8") as fh:
        fh.write(body)
        body_file = fh.name
    args = ["pr", "create", "--repo", upstream_repo(), "--base", "main",
            "--head", f"{head_owner}:{branch}" if head_owner else branch,
            "--title", title, "--body-file", body_file]
    if draft and not res.ok:
        args.append("--draft")
    proc = _gh(gh, *args, check=False)
    os.unlink(body_file)
    if proc.returncode != 0:
        print(f"gh pr create failed: {proc.stderr.strip()}")
        print(f"Open it here instead: {compare_url(branch, head_owner, entry, body)}")
        return 1
    out = proc.stdout.strip().splitlines()
    print(f"Pull request opened: {out[-1] if out else '(see GitHub)'}")
    print("CI re-runs the same verifier on the PR; once a maintainer merges it, the leaderboard / Graveyard update.")
    return 0
