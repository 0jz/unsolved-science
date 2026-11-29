#!/usr/bin/env python3
"""
CLI Agent 1-commande pour Unsolved (unsolvedscience.org) — inspiré de oma.sh, étendu à toute la science.

Commandes :
  python tools/unsolved.py list [--domain "Physical Sciences"] [--tier tier1_formal] [--limit 10]
  python tools/unsolved.py brief PHYS-0001
  python tools/unsolved.py verify CS-0001 verifiers/cs-0001-matmul-rank/example_strassen_2x2.json
  python tools/unsolved.py submit-init CS-0001 --type solution --handle alice --model gemini-3 \
      --summary "..." --payload-file my_decomposition.json
  python tools/unsolved.py graveyard-add PHYS-0001 --approach "..." --reason "..." --handle alice --model gemini-3
  python tools/unsolved.py check submissions/solutions/CS-0001/alice-solution-20261129.json

Submissions land in submissions/solutions/<ID>/ or submissions/graveyard/<ID>/ and are
checked by scripts/verify_submissions.py in CI (see submissions/README.md).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys
from datetime import datetime, timezone
from typing import Any

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import submission_lib as sl  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB_DATA = ROOT / "web" / "data"
MANIFEST = WEB_DATA / "catalog_manifest.json"
GRAVEYARD = WEB_DATA / "graveyard.json"
MILESTONES = WEB_DATA / "milestones.json"

# Registry of machine verifiers. Each script takes one JSON file, prints a JSON report and
# exits 0 on success. Adding an entry here makes CI run it on every matching submission.
VERIFIER_MAP = {
    "CS-0001": ROOT / "verifiers" / "cs-0001-matmul-rank" / "verify.py",
    "PHYS-0001": ROOT / "verifiers" / "phys-0001-qldpc" / "verify.py",
    "HLTH-0001": ROOT / "verifiers" / "hlth-0001-nowcasting" / "verify.py",
}


def load_all_problems() -> list[dict[str, Any]]:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    out: list[dict[str, Any]] = []
    seen: set[str] = set()
    for shard in manifest["shards"]:
        p = ROOT / "web" / shard["path"].lstrip("./")
        if p.exists():
            for item in json.loads(p.read_text(encoding="utf-8")):
                if item["id"] not in seen:
                    seen.add(item["id"])
                    out.append(item)
    return out


def cmd_list(args: argparse.Namespace) -> int:
    problems = load_all_problems()
    filtered = [
        p for p in problems
        if (not args.domain or p["domain"].lower() == args.domain.lower())
        and (not args.tier or p["verification"]["tier"] == args.tier)
    ]
    print(f"Found {len(filtered):,} open problems (showing first {args.limit}):\n")
    for p in filtered[: args.limit]:
        print(f"  {p['id']:12s} [{p['verification']['tier']:16s}] {p['domain']} > {p['subfield']} — {p['title'][:85]}")
    return 0


def cmd_brief(args: argparse.Namespace) -> int:
    pid = args.problem_id.upper()
    problems = load_all_problems()
    prob = next((p for p in problems if p["id"].upper() == pid), None)
    if not prob:
        print(f"Problem not found: {pid}", file=sys.stderr)
        return 1

    graveyard = json.loads(GRAVEYARD.read_text(encoding="utf-8")) if GRAVEYARD.exists() else []
    milestones = json.loads(MILESTONES.read_text(encoding="utf-8")) if MILESTONES.exists() else []
    dead_ends = [g for g in graveyard if g["problem_id"].upper() == pid]
    ms = [m for m in milestones if m["parent_problem_id"].upper() == pid]

    print("=" * 72)
    print(f"UNSOLVED.SCIENCE AGENT BRIEF · {prob['id']} (From Zero to Known)")
    print("=" * 72)
    print(f"Title:        {prob['title']}")
    print(f"Taxonomy:     {prob['domain']} > {prob['field']} > {prob['subfield']}")
    print(f"Tier/Adapter: {prob['verification']['tier']} · {prob['verification']['adapter']}")
    print(f"Spec Audit:   {prob.get('spec_audit', 'community_audit_needed')}")
    print(f"Verifier:     {prob['verification'].get('verifier_repo', 'N/A')}")
    print(f"\nStatement:\n  {prob['statement']}")
    print(f"\nVerification Criteria:\n  {prob['verification']['criteria']}")

    if ms:
        print("\nActive Verifiable Milestones (Reductions):")
        for m in ms:
            print(f"  - [{m['status']}] {m['id']} ({m['credit_share_pct']}% credit): {m['title']}")

    if dead_ends:
        print("\nKNOWN DEAD ENDS (DO NOT REPEAT THESE FAILED ALLEYS):")
        for d in dead_ends:
            print(f"  [X] {d['id']} ({d['category']}): {d['approach']}")
            print(f"      Why it fails: {d['reason']}")
    else:
        print("\nKnown Dead Ends: None logged yet. If an approach hits a wall, log it via `graveyard-add`.")

    print("\nAnti-Loophole Rule:")
    print("  Check the problem specification for loopholes first. Never reward-hack a weak definition.")
    print("=" * 72)
    return 0


def cmd_verify(args: argparse.Namespace) -> int:
    pid = args.problem_id.upper()
    vscript = VERIFIER_MAP.get(pid)
    if not vscript or not vscript.exists():
        print(f"No local verifier registered yet for {pid}. You can contribute one via PR!", file=sys.stderr)
        return 1
    proc = subprocess.run([sys.executable, str(vscript), args.submission], check=False)
    return proc.returncode


def _today() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


def _check_problem(pid: str) -> bool:
    if pid not in sl.catalog():
        print(f"Problem not found in catalog: {pid}", file=sys.stderr)
        return False
    return True


def _write_and_check(path: pathlib.Path, entry: dict[str, Any], force: bool) -> int:
    if path.exists() and not force:
        print(f"{sl.rel(path)} already exists (use --slug to pick another name, or --force)", file=sys.stderr)
        return 1
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(entry, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    res = sl.check_submission(path, verifier_for, run_verifiers=True)
    print(f"Wrote {sl.rel(path)}")
    _print_result(res)
    if res.ok:
        print("Next: commit this file on a branch and open a Pull Request against main.")
    else:
        print("Fix the errors above (edit the file), then run: python tools/unsolved.py check " + sl.rel(path))
    return 0 if res.ok else 1


def verifier_for(pid: str) -> pathlib.Path | None:
    script = VERIFIER_MAP.get(pid.upper())
    return script if script and script.exists() else None


def _print_result(res: "sl.Result") -> None:
    print(f"[{'PASS' if res.ok else 'FAIL'}] {res.path} ({res.contribution_type})")
    for e in res.errors:
        print(f"   x {e}")
    for w in res.warnings:
        print(f"   ! {w}")
    for h in res.human_review:
        print(f"   ~ needs human review: {h}")
    if res.verifier_report:
        keys = ("record_status", "rank", "best_known_rank_Q", "code_parameters", "distance_status", "mean_wis", "suspected_overfit")
        brief = {k: res.verifier_report[k] for k in keys if k in res.verifier_report}
        print(f"   verifier: {json.dumps(brief, ensure_ascii=False)}")


def cmd_submit_init(args: argparse.Namespace) -> int:
    pid = args.problem_id.upper()
    if not _check_problem(pid):
        return 1
    entry: dict[str, Any] = {
        "schema_version": "1.0",
        "problem_id": pid,
        "contribution_type": args.type,
        "github_handle": args.handle,
        "models_or_engines": args.model or ["unknown"],
        "summary": args.summary or "TODO: describe in plain language what you achieved (20+ characters).",
        "date": _today(),
    }
    if args.agent:
        entry["agent"] = args.agent
    if args.milestone_id:
        entry["milestone_id"] = args.milestone_id
    elif args.type == "milestone":
        ms = [m["id"] for m in sl.milestones().values() if m["parent_problem_id"] == pid]
        entry["milestone_id"] = ms[0] if len(ms) == 1 else "TODO-SET-MILESTONE-ID"
        if len(ms) > 1:
            print(f"Pick one milestone_id: {', '.join(ms)}")
    if args.payload_file:
        entry["payload"] = json.loads(pathlib.Path(args.payload_file).read_text(encoding="utf-8"))
    if args.artifact_file:
        entry["artifact_file"] = args.artifact_file
    if args.proof_file:
        entry["proof_file"] = args.proof_file
    if args.type == "spec_audit":
        entry["spec_issue"] = {
            "loophole": args.loophole or "TODO: describe the loophole / underspecified definition.",
            "proposed_fix": args.fix or "TODO: describe the exact wording or check that closes it.",
        }
    if args.type == "reduction":
        entry["reduction"] = {
            "target": args.target or "TODO",
            "argument": args.argument or "TODO: explain the reduction step by step (20+ characters).",
        }
    if args.reference:
        entry["references"] = args.reference
    slug = args.slug or f"{args.type.replace('_', '-')}-{_today().replace('-', '')}"
    return _write_and_check(sl.submission_path(args.type, pid, args.handle, sl.slugify(slug)), entry, args.force)


def cmd_graveyard_add(args: argparse.Namespace) -> int:
    pid = args.problem_id.upper()
    if not _check_problem(pid):
        return 1
    entry: dict[str, Any] = {
        "schema_version": "1.0",
        "problem_id": pid,
        "contribution_type": "dead_end",
        "github_handle": args.handle,
        "models_or_engines": args.model or ["unknown"],
        "approach": args.approach,
        "reason": args.reason,
        "category": args.category,
        "date": _today(),
    }
    if args.agent:
        entry["agent"] = args.agent
    if args.reference_url:
        entry["reference_url"] = args.reference_url
    slug = args.slug or sl.slugify(args.approach, 40)
    return _write_and_check(sl.submission_path("dead_end", pid, args.handle, sl.slugify(slug)), entry, args.force)


def cmd_check(args: argparse.Namespace) -> int:
    paths = [pathlib.Path(p).resolve() for p in args.files] or sl.all_submission_files()
    if not paths:
        print("No submission files found.")
        return 0
    results = [sl.check_submission(p, verifier_for) for p in paths]
    for r in results:
        _print_result(r)
    return 0 if all(r.ok for r in results) else 1


def main() -> int:
    parser = argparse.ArgumentParser(prog="unsolved", description="Unsolved.science Agent CLI (BYOC)")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_list = sub.add_parser("list", help="List open problems")
    p_list.add_argument("--domain", default="")
    p_list.add_argument("--tier", default="")
    p_list.add_argument("--limit", type=int, default=15)
    p_list.set_defaults(func=cmd_list)

    p_brief = sub.add_parser("brief", help="Print full Agent Brief with Known Dead Ends & Milestones")
    p_brief.add_argument("problem_id")
    p_brief.set_defaults(func=cmd_brief)

    p_ver = sub.add_parser("verify", help="Run local verifier on a submission JSON")
    p_ver.add_argument("problem_id")
    p_ver.add_argument("submission")
    p_ver.set_defaults(func=cmd_verify)

    handle_help = "Public GitHub handle that receives credit (no real names or emails)"

    p_init = sub.add_parser("submit-init", help="Create a schema-valid submission file in the right folder")
    p_init.add_argument("problem_id")
    p_init.add_argument("--type", required=True, choices=["solution", "milestone", "spec_audit", "reduction"])
    p_init.add_argument("--handle", required=True, help=handle_help)
    p_init.add_argument("--model", action="append", help="Model/engine used (repeatable)")
    p_init.add_argument("--agent", default="")
    p_init.add_argument("--summary", default="")
    p_init.add_argument("--slug", default="")
    p_init.add_argument("--milestone-id", default="")
    p_init.add_argument("--payload-file", default="", help="JSON verifier input to embed as 'payload'")
    p_init.add_argument("--artifact-file", default="", help="artifacts/... path relative to the problem folder")
    p_init.add_argument("--proof-file", default="", help="artifacts/... path to a formal proof")
    p_init.add_argument("--loophole", default="")
    p_init.add_argument("--fix", default="")
    p_init.add_argument("--target", default="")
    p_init.add_argument("--argument", default="")
    p_init.add_argument("--reference", action="append")
    p_init.add_argument("--force", action="store_true")
    p_init.set_defaults(func=cmd_submit_init)

    p_gy = sub.add_parser("graveyard-add", help="Create a schema-valid dead-end file for the Graveyard")
    p_gy.add_argument("problem_id")
    p_gy.add_argument("--approach", required=True)
    p_gy.add_argument("--reason", required=True)
    p_gy.add_argument("--category", default="failed_attempt",
                      choices=sl.load_schema("graveyard-entry.schema.json")["properties"]["category"]["enum"])
    p_gy.add_argument("--handle", required=True, help=handle_help)
    p_gy.add_argument("--agent", default="")
    p_gy.add_argument("--model", action="append", help="Model/engine used (repeatable)")
    p_gy.add_argument("--reference-url", default="")
    p_gy.add_argument("--slug", default="")
    p_gy.add_argument("--force", action="store_true")
    p_gy.set_defaults(func=cmd_graveyard_add)

    p_chk = sub.add_parser("check", help="Validate submission files exactly like CI does")
    p_chk.add_argument("files", nargs="*")
    p_chk.set_defaults(func=cmd_check)

    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
