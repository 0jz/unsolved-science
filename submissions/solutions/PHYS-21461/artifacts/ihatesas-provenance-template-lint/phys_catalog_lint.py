#!/usr/bin/env python3
"""Catalog-integrity lint for the Physical Sciences shard.

Run from the repository root:

    python3 phys_catalog_lint.py            # prints JSON results
    python3 phys_catalog_lint.py --json out.json

It measures four things that the ingestion pipeline currently does not check:

1. provenance_template   statements of the form
                         "Peer-reviewed open frontier (YEAR, N citations) in FIELD. Ready for
                          anti-loophole formalization, benchmarking, or verifiable breakthroughs."
                         -- i.e. an OpenAlex provenance line, not a problem statement.
2. identical_statements  entries whose statements are byte-identical once the (YEAR, N citations)
                         parenthetical is removed (the same sentence reused for many papers).
3. pending_verifiers     entries whose verification.verifier_repo names a path that does not exist
                         in the repository (all "verifiers/pending/..." paths).
4. near_duplicates       pairs of entries whose statements have token Jaccard >= 0.90 after
                         normalisation, i.e. the same proposition filed under two ids.

No third-party dependencies; stdlib only.
"""
from __future__ import annotations

import argparse
import collections
import itertools
import json
import pathlib
import re

SHARD = "web/data/shards/physical-sciences.json"


def find_root() -> pathlib.Path:
    """Locate the repository root whether this file sits in submissions/... or in a scratch dir."""
    for start in (pathlib.Path.cwd(), pathlib.Path(__file__).resolve().parent):
        for p in [start, *start.parents]:
            if (p / "web" / "data" / "catalog_manifest.json").is_file():
                return p
    return pathlib.Path(__file__).resolve().parents[5]


ROOT = find_root()

PROVENANCE = re.compile(
    r"^Peer-reviewed open frontier \(\d{4},\s*[\d,]+ citations\) in .+?\.\s*"
    r"Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs\.?$",
    re.S,
)
PAREN = re.compile(r"\((?:19|20)\d{2},\s*[\d,]+ citations\)")
MARKUP = re.compile(r"\{\{|\}\}|\[\[|\]\]|<ref")


def tokens(text: str) -> set[str]:
    clean = re.sub(r"[^a-z0-9 ]", " ", (text or "").lower())
    return {w for w in clean.split() if len(w) > 3}


def load(shard: str) -> list[dict]:
    path = ROOT / shard
    if not path.exists():
        raise SystemExit(f"shard not found: {path} (run from the repository root)")
    return json.loads(path.read_text(encoding="utf-8"))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", default=SHARD)
    ap.add_argument("--json", default="")
    args = ap.parse_args()

    entries = load(args.shard)
    by_id = {e["id"]: e for e in entries}

    provenance = [e["id"] for e in entries if PROVENANCE.match((e.get("statement") or "").strip())]

    stripped: dict[str, list[str]] = collections.defaultdict(list)
    for e in entries:
        s = PAREN.sub("(YEAR, N citations)", (e.get("statement") or "").strip())
        stripped[s].append(e["id"])
    identical = {s: ids for s, ids in stripped.items() if len(ids) > 1}
    biggest = max(identical.items(), key=lambda kv: len(kv[1])) if identical else ("", [])

    pending = [e["id"] for e in entries
               if "pending" in str((e.get("verification") or {}).get("verifier_repo", ""))]

    groups: dict[str, list[dict]] = collections.defaultdict(list)
    for e in entries:
        groups[" ".join(sorted(tokens(e.get("statement")))[:6])].append(e)
    pairs = []
    for items in groups.values():
        if len(items) > 1:
            for a, b in itertools.combinations(items, 2):
                ta, tb = tokens(a.get("statement")), tokens(b.get("statement"))
                j = len(ta & tb) / max(1, len(ta | tb))
                if j >= 0.90:
                    pairs.append({"jaccard": round(j, 3), "a": a["id"], "b": b["id"]})
    pairs.sort(key=lambda p: -p["jaccard"])

    markup = [e["id"] for e in entries
              if MARKUP.search((e.get("statement") or "") + (e.get("title") or ""))]

    verifier_dirs = sorted(p.name for p in (ROOT / "verifiers").glob("*") if p.is_dir()) \
        if (ROOT / "verifiers").is_dir() else []

    result = {
        "shard": args.shard,
        "entries": len(entries),
        "provenance_template": {
            "count": len(provenance),
            "share_of_shard": round(len(provenance) / max(1, len(entries)), 4),
            "examples": provenance[:10],
            "example_statement": by_id[provenance[0]]["statement"] if provenance else "",
        },
        "identical_statements": {
            "groups": len(identical),
            "entries_involved": sum(len(v) for v in identical.values()),
            "largest_group": {"size": len(biggest[1]), "statement": biggest[0][:160], "ids": biggest[1][:12]},
        },
        "pending_verifiers": {
            "count": len(pending),
            "share_of_shard": round(len(pending) / max(1, len(entries)), 4),
            "verifier_dirs_in_repo": verifier_dirs,
        },
        "near_duplicates": {"pairs_at_or_above_0_90": len(pairs), "first": pairs[:10]},
        "unparsed_markup": {"count": len(markup), "ids": markup[:10]},
    }

    text = json.dumps(result, indent=2, ensure_ascii=False)
    print(text)
    if args.json:
        pathlib.Path(args.json).write_text(text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
