#!/usr/bin/env python3
"""Prepare a one-click Mathlib4 upstream pack for clean Lean 4 verified proofs.

Scans merged Lean 4 entries in the /verified showcase, filters for proofs that
are statically clean (no sorry / admit / custom axiom), of a reasonable size,
and passing basic Mathlib hygiene (module header, imports, docstrings). It
writes a summary, copies the `.lean` files, and prints a pre-filled
`leanprover-community/mathlib4` issue URL.

This script never opens a GitHub issue or pull request on mathlib4. A human
clicks the generated link to start the discussion.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import sys
from pathlib import Path
from typing import Any
from urllib.parse import quote

ROOT_DEFAULT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT_DEFAULT / "scripts"))
sys.path.insert(0, str(ROOT_DEFAULT / "tools"))

import lean_check as lc  # noqa: E402

SITE = "https://unsolvedscience.org"
VERIFIED_URL = f"{SITE}/verified/"
REPO_URL = "https://github.com/Okidoki9903/unsolved-science"
MATHLIB_ISSUES_NEW = "https://github.com/leanprover-community/mathlib4/issues/new"
MATHLIB_ZULIP = "https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4"
PREP_WORKFLOW_URL = f"{REPO_URL}/actions/workflows/mathlib-prep.yml"
BLOB_BASE = f"{REPO_URL}/blob/main/"

MIN_READY_LINES = 40
MAX_READY_LINES = 800
MAX_COPY_LINES = 4000
PASCAL_RE = re.compile(r"^[A-Z][A-Za-z0-9]+(?:/[A-Z][A-Za-z0-9]+)*\.lean$")
DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial|scoped)[ \t]+)*"
    r"(theorem|lemma|def|instance|structure|class|inductive|abbrev)\b"
)


class MathlibPrepError(Exception):
    """User-facing failure while preparing a Mathlib pack."""


def load_verified_lean_entries(root: Path) -> list[dict[str, Any]]:
    try:
        import build_community as bc
    except ImportError:
        bc = None
    entries: list[dict[str, Any]] = []
    if bc is not None and root.resolve() == Path(bc.ROOT).resolve():
        payload = bc.verified_showcase()
        entries = list(payload.get("entries") or [])
    else:
        feed = root / "web" / "data" / "verified.json"
        if feed.is_file():
            payload = json.loads(feed.read_text(encoding="utf-8"))
            entries = list(payload.get("entries") or [])
    return [e for e in entries if e.get("kind") == "lean4" and e.get("proof_path")]


def _has_module_doc(src: str) -> bool:
    # A module header is `/-! ... -/` before the first declaration (imports may precede it).
    header = src
    first = DECL_RE.search(src)
    if first:
        header = src[: first.start()]
    return "/-!" in header


def _has_inline_doc(src: str) -> bool:
    return bool(re.search(r"/--", src)) or "/-!" in src


def _pascal_filename(path: Path) -> bool:
    return bool(PASCAL_RE.match(path.name))


def inspect_proof(root: Path, entry: dict[str, Any]) -> dict[str, Any]:
    rel = str(entry["proof_path"])
    path = root / rel
    result: dict[str, Any] = {
        "problem_id": entry.get("problem_id"),
        "title": entry.get("title") or entry.get("problem_id"),
        "handle": entry.get("handle") or "",
        "date": entry.get("date") or "",
        "domain": entry.get("domain") or "",
        "field": entry.get("field") or "",
        "summary": (entry.get("summary") or "").strip(),
        "proof_path": rel,
        "proof_url": entry.get("proof_url") or (BLOB_BASE + rel),
        "submission_url": entry.get("submission_url"),
        "problem_path": entry.get("problem_path") or f"/problems/#{entry.get('problem_id')}",
        "kind": "lean4",
        "ok": False,
        "ready": False,
        "status": "rejected",
        "reasons": [],
        "hygiene": {},
        "score": 0,
        "line_count": 0,
        "imports": [],
        "declarations": 0,
    }
    if not path.is_file():
        result["reasons"].append(f"proof file missing: {rel}")
        return result
    try:
        src = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        result["reasons"].append("proof file is not UTF-8 text")
        return result

    lines = src.splitlines()
    result["line_count"] = len(lines)
    scan = lc.LeanResult(path=rel)
    lc.static_scan(path, scan)
    result["hygiene"]["static_ok"] = bool(scan.ok)
    if not scan.ok:
        result["reasons"].extend(scan.errors)
        result["status"] = "static-fail"
        return result

    code = lc.strip_comments_and_strings(src)
    imports = lc.imports_of(code)
    result["imports"] = imports
    result["declarations"] = len(DECL_RE.findall(code))
    has_mathlib = any(mod.split(".")[0] == "Mathlib" for mod in imports)
    has_module_doc = _has_module_doc(src)
    has_docs = _has_inline_doc(src)
    pascal = _pascal_filename(path)
    result["hygiene"].update(
        {
            "has_mathlib_import": has_mathlib,
            "has_module_doc": has_module_doc,
            "has_docstrings": has_docs,
            "pascal_filename": pascal,
            "has_declarations": result["declarations"] > 0,
        }
    )

    score = 50
    if has_mathlib:
        score += 100
    else:
        result["reasons"].append("does not import Mathlib (will need an import/port pass)")
        score -= 20
    if has_module_doc:
        score += 40
    else:
        result["reasons"].append("missing `/-!` module header")
        score -= 15
    if has_docs:
        score += 10
    if pascal:
        score += 10
    else:
        result["reasons"].append(f"filename `{path.name}` is not PascalCase (Mathlib convention)")
    if result["declarations"]:
        score += min(result["declarations"], 20)
    else:
        result["reasons"].append("no theorem/lemma/def declarations found")
        result["status"] = "no-declarations"
        result["score"] = score
        return result

    n = result["line_count"]
    if n < MIN_READY_LINES:
        result["reasons"].append(f"too short to upstream as a Mathlib module ({n} lines; min {MIN_READY_LINES})")
        result["status"] = "too-small"
        result["score"] = score
        result["ok"] = True
        return result
    if n > MAX_READY_LINES:
        result["reasons"].append(
            f"large for a first Mathlib PR ({n} lines; ready cap {MAX_READY_LINES}) — split or discuss first"
        )
        result["status"] = "oversized"
        score -= 30
        result["score"] = score
        result["ok"] = True
        return result
    if MIN_READY_LINES <= n <= 600:
        score += 30
    else:
        score += 10

    result["score"] = score
    result["ok"] = True
    result["ready"] = has_mathlib and has_module_doc
    result["status"] = "ready" if result["ready"] else "needs-hygiene"
    return result


def evaluate_candidates(root: Path, entries: list[dict[str, Any]] | None = None) -> list[dict[str, Any]]:
    rows = entries if entries is not None else load_verified_lean_entries(root)
    reports = [inspect_proof(root, e) for e in rows]
    reports.sort(key=lambda r: (-int(r.get("score") or 0), r.get("line_count") or 0, r.get("problem_id") or ""))
    return reports


def issue_title(report: dict[str, Any]) -> str:
    pid = report["problem_id"]
    title = report.get("title") or pid
    # Keep titles short for the GitHub new-issue form.
    short = title if len(title) < 80 else title[:77] + "..."
    return f"Upstream candidate from Unsolved Science: {pid} — {short}"


def issue_body(report: dict[str, Any]) -> str:
    reasons = report.get("reasons") or []
    hygiene = report.get("hygiene") or {}
    checks = [
        f"- Static scan (no `sorry` / `admit` / custom `axiom`): {'yes' if hygiene.get('static_ok') else 'no'}",
        f"- Imports Mathlib: {'yes' if hygiene.get('has_mathlib_import') else 'no'}",
        f"- Module header (`/-!`): {'yes' if hygiene.get('has_module_doc') else 'no'}",
        f"- Docstrings: {'yes' if hygiene.get('has_docstrings') else 'no'}",
        f"- PascalCase filename: {'yes' if hygiene.get('pascal_filename') else 'no'}",
        f"- Declarations: {report.get('declarations', 0)}",
        f"- Lines: {report.get('line_count', 0)}",
    ]
    notes = "\n".join(f"- {r}" for r in reasons) or "- None."
    summary = report.get("summary") or "(see the proof file)"
    return "\n".join(
        [
            "## Upstream proposal from Unsolved Science",
            "",
            f"- **Problem:** `{report['problem_id']}` — {report.get('title') or report['problem_id']}",
            f"- **Verified at:** {VERIFIED_URL}",
            f"- **Proof (GitHub):** {report.get('proof_url')}",
            f"- **Contributor:** @{report.get('handle')}",
            f"- **Catalog problem:** {SITE}{report.get('problem_path')}",
            "",
            "This Lean 4 proof is in the public Unsolved Science catalog. It passed a static "
            "scan with no `sorry`, `admit`, or custom `axiom`. We are **not** opening a mathlib4 "
            "PR automatically — this issue is a human-reviewed proposal so a maintainer can "
            "advise on module path and style.",
            "",
            "### Summary",
            "",
            summary,
            "",
            "### Hygiene",
            "",
            *checks,
            "",
            "### Notes",
            "",
            notes,
            "",
            "### Suggested next step",
            "",
            "If this looks appropriate for mathlib4, please say so here (or on Zulip) and we will "
            "open a carefully styled PR. The formatted `.lean` file is also available as an "
            f"artifact of the [Mathlib prep workflow]({PREP_WORKFLOW_URL}).",
            "",
            f"Zulip (mathlib4): {MATHLIB_ZULIP}",
        ]
    )


def issue_url(report: dict[str, Any]) -> str:
    title = quote(issue_title(report), safe="")
    body = quote(issue_body(report), safe="")
    url = f"{MATHLIB_ISSUES_NEW}?title={title}&body={body}"
    # GitHub forms start to 414 if the URL is enormous; keep a shorter fallback.
    if len(url) > 7000:
        short = quote(
            issue_body(report).split("### Summary")[0]
            + f"### Proof\n\n{report.get('proof_url')}\n",
            safe="",
        )
        url = f"{MATHLIB_ISSUES_NEW}?title={title}&body={short}"
    return url


def write_pack(root: Path, reports: list[dict[str, Any]], output_dir: Path) -> dict[str, Any]:
    output_dir.mkdir(parents=True, exist_ok=True)
    ready = [r for r in reports if r.get("ready")]
    considered = [r for r in reports if r.get("ok")]
    files: list[str] = []

    lean_dir = output_dir / "lean"
    if lean_dir.exists():
        shutil.rmtree(lean_dir)
    lean_dir.mkdir()
    for report in ready:
        src = root / report["proof_path"]
        dest = lean_dir / f"{report['problem_id']}-{src.name}"
        if report["line_count"] <= MAX_COPY_LINES and src.is_file():
            shutil.copyfile(src, dest)
            files.append(str(dest.relative_to(output_dir)))

    payload = {
        "note": (
            "One-click Mathlib4 upstream pack. Nothing is filed on "
            "leanprover-community/mathlib4 automatically — open the issue URL to start a discussion."
        ),
        "zulip": MATHLIB_ZULIP,
        "workflow": PREP_WORKFLOW_URL,
        "counts": {
            "scanned": len(reports),
            "ready": len(ready),
            "considered": len(considered),
        },
        "candidates": reports,
    }
    (output_dir / "mathlib-candidates.json").write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (output_dir / "mathlib-candidates.md").write_text(render_markdown(ready, reports), encoding="utf-8")
    files.extend(["mathlib-candidates.json", "mathlib-candidates.md"])
    primary = ready[0] if ready else None
    return {
        "output_dir": str(output_dir),
        "files": files,
        "ready": ready,
        "reports": reports,
        "primary": primary,
        "primary_issue_url": issue_url(primary) if primary else None,
    }


def render_markdown(ready: list[dict[str, Any]], reports: list[dict[str, Any]]) -> str:
    lines = [
        "# Mathlib4 one-click upstream pack",
        "",
        "This pack **does not** open an issue or PR on `leanprover-community/mathlib4`.",
        "Click one of the links below to start a human review.",
        "",
        f"- Zulip (mathlib4): {MATHLIB_ZULIP}",
        f"- Workflow: {PREP_WORKFLOW_URL}",
        "",
        f"Scanned {len(reports)} Lean 4 verified proofs; {len(ready)} ready for a first discussion.",
        "",
        "## Ready (click to open a pre-filled mathlib4 issue)",
        "",
    ]
    if not ready:
        lines.append("No ready candidates in this run (see the notes below).")
        lines.append("")
    for i, report in enumerate(ready, 1):
        url = issue_url(report)
        report["issue_url"] = url
        lines.append(
            f"{i}. **{report['problem_id']}** — {report.get('title')} "
            f"({report['line_count']} lines, score {report['score']}, @{report.get('handle')})"
        )
        lines.append(f"   - Proof: {report.get('proof_url')}")
        lines.append(f"   - [Open a pre-filled mathlib4 issue]({url})")
        lines.append("")
    other = [r for r in reports if not r.get("ready")]
    if other:
        lines.append("## Not ready yet")
        lines.append("")
        for report in other[:25]:
            why = "; ".join(report.get("reasons") or [report.get("status") or "n/a"])
            lines.append(
                f"- `{report.get('problem_id')}` ({report.get('line_count', 0)} lines, "
                f"{report.get('status')}): {why}"
            )
        lines.append("")
    return "\n".join(lines) + "\n"


def append_github_summary(pack: dict[str, Any]) -> None:
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not path:
        return
    ready = pack.get("ready") or []
    lines = [
        "## Mathlib4 one-click prep",
        "",
        "No issue or PR was opened on `leanprover-community/mathlib4`. "
        "Click a link below when you want to start the discussion.",
        "",
    ]
    if pack.get("primary_issue_url"):
        primary = pack["primary"]
        lines.append(
            f"**Top candidate:** `{primary['problem_id']}` ({primary['line_count']} lines) — "
            f"[Open a pre-filled mathlib4 issue]({pack['primary_issue_url']})"
        )
        lines.append("")
    if ready:
        lines.append("| Problem | Lines | Contributor | One-click |")
        lines.append("| --- | ---: | --- | --- |")
        for report in ready:
            url = report.get("issue_url") or issue_url(report)
            lines.append(
                f"| `{report['problem_id']}` | {report['line_count']} | @{report.get('handle')} | "
                f"[Open issue]({url}) |"
            )
        lines.append("")
    else:
        lines.append("No ready candidates in this run.")
        lines.append("")
    lines.append(f"Zulip: {MATHLIB_ZULIP}")
    Path(path).open("a", encoding="utf-8").write("\n".join(lines) + "\n")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Prepare a one-click Mathlib4 upstream pack for clean Lean 4 verified proofs."
    )
    parser.add_argument("--problem-id", help="Only evaluate this verified problem ID")
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path("mathlib-prep-out"),
        help="Directory for the markdown summary, JSON, and copied .lean files",
    )
    parser.add_argument("--root", type=Path, default=ROOT_DEFAULT)
    parser.add_argument("--limit", type=int, default=0, help="Optional cap on ready candidates (0 = no cap)")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    root = args.root.resolve()
    output_dir = args.output_dir if args.output_dir.is_absolute() else (Path.cwd() / args.output_dir)
    try:
        entries = load_verified_lean_entries(root)
        if args.problem_id:
            wanted = args.problem_id.strip()
            entries = [e for e in entries if e.get("problem_id") == wanted]
            if not entries:
                raise MathlibPrepError(f"{wanted} is not a Lean 4 entry in the verified showcase.")
        reports = evaluate_candidates(root, entries)
        if args.limit and args.limit > 0:
            kept = 0
            trimmed = []
            for report in reports:
                if report.get("ready"):
                    kept += 1
                    if kept > args.limit:
                        report = dict(report)
                        report["ready"] = False
                        report["status"] = "deferred"
                        report.setdefault("reasons", []).append(f"omitted by --limit {args.limit}")
                trimmed.append(report)
            reports = trimmed
        pack = write_pack(root, reports, output_dir)
        ready = pack["ready"]
        print(f"Scanned {len(reports)} Lean 4 verified proof(s); {len(ready)} ready for Mathlib discussion.")
        if pack.get("primary_issue_url"):
            primary = pack["primary"]
            print(f"Top candidate: {primary['problem_id']} ({primary['line_count']} lines)")
            print(f"One-click Mathlib4 issue: {pack['primary_issue_url']}")
        else:
            print("No ready candidate. See mathlib-candidates.md for notes.")
        print(f"Wrote {output_dir / 'mathlib-candidates.md'}")
        append_github_summary(pack)
        return 0
    except MathlibPrepError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
