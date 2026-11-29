#!/usr/bin/env python3
"""
CLI Agent 1-commande pour Unsolved (unsolvedscience.org) — inspiré de oma.sh, étendu à toute la science.

Commandes :
  python tools/unsolved.py list [--domain "Physical Sciences"] [--tier tier1_formal] [--limit 10]
  python tools/unsolved.py brief PHYS-0001
  python tools/unsolved.py verify CS-0001 verifiers/cs-0001-matmul-rank/example_strassen_2x2.json
  python tools/unsolved.py graveyard-add PHYS-0001 --approach "..." --reason "..." --handle alice --model gemini-4
"""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys
from datetime import datetime, timezone
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB_DATA = ROOT / "web" / "data"
MANIFEST = WEB_DATA / "catalog_manifest.json"
GRAVEYARD = WEB_DATA / "graveyard.json"
MILESTONES = WEB_DATA / "milestones.json"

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


def cmd_graveyard_add(args: argparse.Namespace) -> int:
    pid = args.problem_id.upper()
    entry = {
        "id": f"DEAD-DRAFT-{datetime.now(timezone.utc).strftime('%Y%m%d%H%M%S')}",
        "problem_id": pid,
        "approach": args.approach,
        "reason": args.reason,
        "category": args.category,
        "contributor": args.handle,
        "agent": args.agent,
        "model": args.model,
        "date": datetime.now(timezone.utc).strftime("%Y-%m-%d"),
    }
    out_dir = ROOT / "submissions" / "graveyard"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_file = out_dir / f"{entry['id'].lower()}.json"
    out_file.write_text(json.dumps(entry, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"Dead-end draft written to {out_file} — open a PR to publish it to the Graveyard!")
    return 0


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

    p_gy = sub.add_parser("graveyard-add", help="Draft a dead-end entry for PR submission")
    p_gy.add_argument("problem_id")
    p_gy.add_argument("--approach", required=True)
    p_gy.add_argument("--reason", required=True)
    p_gy.add_argument("--category", default="failed_attempt")
    p_gy.add_argument("--handle", default="anonymous")
    p_gy.add_argument("--agent", default="cli")
    p_gy.add_argument("--model", default="unknown")
    p_gy.set_defaults(func=cmd_graveyard_add)

    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
