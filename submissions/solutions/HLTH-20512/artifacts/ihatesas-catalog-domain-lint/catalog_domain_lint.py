#!/usr/bin/env python3
"""Per-domain catalog lint: how many entries carry a provenance line instead of a problem?

Run from the repository root:

    python3 catalog_domain_lint.py
    python3 catalog_domain_lint.py --json catalog_domain_lint_results.json

For every shard in web/data/catalog_manifest.json it reports the number of statements that match
the OpenAlex provenance template

    "Peer-reviewed open frontier (YEAR, N citations) in FIELD. Ready for anti-loophole
     formalization, benchmarking, or verifiable breakthroughs."

and lists the entries that do NOT match, so the formalised part of each domain is visible.
Stdlib only; reads nothing outside the repository.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re

PROVENANCE = re.compile(
    r"^Peer-reviewed open frontier \(\d{4},\s*[\d,]+ citations\) in .+?\.\s*"
    r"Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs\.?$",
    re.S,
)


def find_root() -> pathlib.Path:
    for start in (pathlib.Path.cwd(), pathlib.Path(__file__).resolve().parent):
        for p in [start, *start.parents]:
            if (p / "web" / "data" / "catalog_manifest.json").is_file():
                return p
    raise SystemExit("repository root not found (run from the unsolved-science checkout)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    root = find_root()
    manifest = json.loads((root / "web" / "data" / "catalog_manifest.json").read_text(encoding="utf-8"))

    domains, total, total_prov = {}, 0, 0
    for shard in manifest["shards"]:
        entries = json.loads((root / "web" / shard["path"].lstrip("./")).read_text(encoding="utf-8"))
        provenance = [e["id"] for e in entries if PROVENANCE.match((e.get("statement") or "").strip())]
        others = [e["id"] for e in entries if e["id"] not in set(provenance)]
        domains[shard["domain"]] = {
            "entries": len(entries),
            "provenance_statements": len(provenance),
            "share": round(len(provenance) / max(1, len(entries)), 4),
            "non_provenance_entries": others,
        }
        total += len(entries)
        total_prov += len(provenance)

    result = {
        "catalog_entries": total,
        "catalog_provenance_statements": total_prov,
        "catalog_share": round(total_prov / max(1, total), 4),
        "domains": domains,
        "template": "Peer-reviewed open frontier (YEAR, N citations) in FIELD. Ready for anti-loophole "
                    "formalization, benchmarking, or verifiable breakthroughs.",
    }
    text = json.dumps(result, indent=2, ensure_ascii=False)
    print(text)
    if args.json:
        pathlib.Path(args.json).write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
