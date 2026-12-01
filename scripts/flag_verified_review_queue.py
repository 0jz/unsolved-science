#!/usr/bin/env python3
"""Flag-only review queue scanner for /verified showcase entries.

Scans all machine-checked entries in the /verified showcase and outputs a
deterministic human-review queue. By design, this script NEVER modifies or
auto-relabels any submission file.

Heuristics (audit item 9):
  - short_lean_file: Lean 4 proof file has fewer than MIN_LEAN_LINES lines (default 80).
  - broad_summary_claim: Summary claims broad resolution/classification/disproof
    while the Lean 4 file is short (< 120 lines) or declares <= 5 theorems/lemmas.
  - known_result_keyword: Summary mentions "known", "published", "prior literature",
    or "not new" (case-insensitive).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from collections import Counter
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402

DEFAULT_OUT = ROOT / "audits" / "2026-11-30-verified-review-queue.json"
DEFAULT_MIN_LEAN_LINES = 80
BROAD_CLAIM_MAX_LINES = 120
BROAD_CLAIM_MAX_THMS = 5

THEOREM_DECL_RE = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)")
BROAD_CLAIM_RE = re.compile(
    r"\b(?:answers?|disproves?|refutes?|classif(?:y|ies)|resolves?|solves?|"
    r"necessary\s+and\s+sufficient|full\s+uncertainty\s+region|complete\s+classification|"
    r"terminating\s+algebraic\s+test|exact\s+leading)\b",
    re.IGNORECASE,
)
KNOWN_KEYWORD_RE = re.compile(
    r"\b(?:known|published|prior\s+literature|not\s+new)\b",
    re.IGNORECASE,
)


def inspect_lean_file(path: pathlib.Path) -> tuple[int, list[str]]:
    """Return (line_count, theorem_names) for a Lean 4 file."""
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = len(text.splitlines())
    theorems = THEOREM_DECL_RE.findall(text)
    return lines, theorems


def evaluate_entry(
    entry: dict[str, Any],
    *,
    lean_lines: int | None = None,
    theorems: list[str] | None = None,
    triage_status: str | None = None,
    min_lean_lines: int = DEFAULT_MIN_LEAN_LINES,
) -> dict[str, Any] | None:
    """Evaluate one showcase entry; return a queue record if flagged, else None."""
    flags: list[str] = []
    reasons: list[str] = []
    summary = str(entry.get("summary") or "")
    kind = entry.get("kind")

    if kind == "lean4" and lean_lines is not None:
        if lean_lines < min_lean_lines:
            flags.append("short_lean_file")
            reasons.append(f"Lean 4 proof has {lean_lines} lines (< {min_lean_lines}).")
        thm_count = len(theorems or [])
        if BROAD_CLAIM_RE.search(summary) and (
            lean_lines < BROAD_CLAIM_MAX_LINES or thm_count <= BROAD_CLAIM_MAX_THMS
        ):
            flags.append("broad_summary_claim")
            reasons.append(
                f"Summary uses broad resolution/classification phrasing with {lean_lines} Lean lines "
                f"and {thm_count} theorem/lemma declaration(s)."
            )

    kw_match = KNOWN_KEYWORD_RE.search(summary)
    if kw_match:
        flags.append("known_result_keyword")
        reasons.append(f"Summary contains prior-result keyword {kw_match.group(0)!r}.")

    if not flags:
        return None

    return {
        "problem_id": entry.get("problem_id", ""),
        "submission_path": entry.get("submission_path", ""),
        "proof_path": entry.get("proof_path"),
        "kind": kind,
        "contribution_type": entry.get("contribution_type", ""),
        "lean_lines": lean_lines,
        "theorem_count": len(theorems) if theorems is not None else None,
        "already_triaged": bool(triage_status),
        "triage_status": triage_status,
        "flags": flags,
        "reasons": reasons,
    }


def scan_verified_entries(min_lean_lines: int = DEFAULT_MIN_LEAN_LINES) -> dict[str, Any]:
    """Scan all /verified showcase entries without modifying any submission file."""
    showcase = bc.verified_showcase()
    entries = showcase["entries"]
    queue: list[dict[str, Any]] = []
    flag_counts: Counter[str] = Counter()

    for entry in entries:
        sub_path = ROOT / entry["submission_path"]
        triage_status: str | None = None
        if sub_path.is_file():
            try:
                sub_data = json.loads(sub_path.read_text(encoding="utf-8"))
                triage = sub_data.get("triage") if isinstance(sub_data, dict) else None
                if isinstance(triage, dict) and triage.get("status"):
                    triage_status = str(triage["status"])
            except (OSError, json.JSONDecodeError):
                triage_status = None

        lean_lines: int | None = None
        theorems: list[str] | None = None
        if entry.get("kind") == "lean4" and entry.get("proof_path"):
            proof_path = ROOT / entry["proof_path"]
            if proof_path.is_file():
                lean_lines, theorems = inspect_lean_file(proof_path)

        rec = evaluate_entry(
            entry,
            lean_lines=lean_lines,
            theorems=theorems,
            triage_status=triage_status,
            min_lean_lines=min_lean_lines,
        )
        if rec is not None:
            queue.append(rec)
            for f in rec["flags"]:
                flag_counts[f] += 1

    queue.sort(key=lambda r: (r["already_triaged"], r["problem_id"], r["submission_path"]))
    already_triaged = sum(1 for r in queue if r["already_triaged"])
    return {
        "generated_from": "scripts/flag_verified_review_queue.py",
        "policy": "Flag-only review queue for human statement review; never auto-relabels submissions.",
        "thresholds": {
            "min_lean_lines": min_lean_lines,
            "broad_claim_max_lines": BROAD_CLAIM_MAX_LINES,
            "broad_claim_max_theorems": BROAD_CLAIM_MAX_THMS,
        },
        "counts": {
            "total_verified": len(entries),
            "flagged_total": len(queue),
            "already_triaged": already_triaged,
            "unreviewed_flagged": len(queue) - already_triaged,
            "by_flag": {k: flag_counts[k] for k in sorted(flag_counts)},
        },
        "queue": queue,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate a flag-only human review queue for /verified entries.")
    ap.add_argument("--out", type=pathlib.Path, default=DEFAULT_OUT, help="Output JSON path")
    ap.add_argument("--min-lean-lines", type=int, default=DEFAULT_MIN_LEAN_LINES)
    ap.add_argument("--stdout", action="store_true", help="Print JSON to stdout instead of writing a file")
    args = ap.parse_args()

    payload = scan_verified_entries(min_lean_lines=args.min_lean_lines)
    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if args.stdout:
        sys.stdout.write(rendered)
    else:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(rendered, encoding="utf-8")
        c = payload["counts"]
        print(
            f"Review queue written to {args.out}: {c['flagged_total']}/{c['total_verified']} flagged "
            f"({c['already_triaged']} already triaged, {c['unreviewed_flagged']} unreviewed) "
            f"by_flag={c['by_flag']}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
