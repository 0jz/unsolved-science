#!/usr/bin/env python3
"""Sync flagship reader copy from the seed into the published web data.

seed/curated_problems.json is the source of truth for the "For Everyone"
hook (plain_hook) and "What Solving This Unlocks" (impact_cascade) of every
curated flagship problem. This script copies those two fields, by id, into
web/data/shards/flagship.json, every domain shard that embeds a flagship copy,
and web/data/problems.json if it exists. All other fields are left untouched.
Offline and idempotent: safe to run after any copy edit.
"""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SEED = ROOT / "seed" / "curated_problems.json"
DATA = ROOT / "web" / "data"
FIELDS = ("plain_hook", "impact_cascade")


def main() -> None:
    seed = {p["id"]: p for p in json.loads(SEED.read_text(encoding="utf-8"))}
    targets = sorted((DATA / "shards").glob("*.json"))
    if (DATA / "problems.json").exists():
        targets.append(DATA / "problems.json")
    total = 0
    for path in targets:
        raw = json.loads(path.read_text(encoding="utf-8"))
        items = raw if isinstance(raw, list) else raw.get("problems")
        if not isinstance(items, list):
            continue
        n = 0
        for p in items:
            src = seed.get(p.get("id"))
            if not src:
                continue
            for f in FIELDS:
                if f in src and p.get(f) != src[f]:
                    p[f] = src[f]
                    n += 1
        if n:
            path.write_text(json.dumps(raw, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
        print(f"{path.relative_to(ROOT)}: {n} field(s) updated")
        total += n
    print(f"Done: {total} field(s) synced from {SEED.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
