#!/usr/bin/env python3
"""Exact verifier for snake-in-the-box witnesses (proposed for MATH-10247).

A snake in the n-dimensional hypercube Q_n is an induced path: the vertices are
distinct and two of them are adjacent in Q_n if and only if they are consecutive.
Its length is the number of edges.

Input JSON: {"n": 3, "vertices": [0, 1, 3, 7, 6]}   (vertices are n-bit integers)
Exit code 0 = valid snake, 1 = rejected. Standard library only.

record_status compares with the longest lengths listed at
https://www.minortriad.com/snake/ (read 2026-11-30).
"""
from __future__ import annotations

import json
import pathlib
import sys

# n: longest listed length. For n <= 8 the page reports these as proven maximal.
LISTED = {1: 1, 2: 2, 3: 4, 4: 7, 5: 13, 6: 26, 7: 50, 8: 98,
          9: 191, 10: 379, 11: 750, 12: 1480, 13: 2946}
PROVEN_MAX_N = 8
MAX_N = 16


def verify(payload: object) -> tuple[bool, dict]:
    def fail(msg: str) -> tuple[bool, dict]:
        return False, {"problem_id": "MATH-10247", "verified": False, "error": msg}

    if not isinstance(payload, dict):
        return fail("payload must be a JSON object")
    n, v = payload.get("n"), payload.get("vertices")
    if type(n) is not int or not 1 <= n <= MAX_N:
        return fail(f"n must be an integer between 1 and {MAX_N}")
    if not isinstance(v, list) or not v or len(v) > 1 << n:
        return fail("vertices must be a non-empty list with at most 2^n entries")
    if any(type(x) is not int or not 0 <= x < 1 << n for x in v):
        return fail("every vertex must be an integer in [0, 2^n)")
    pos = {x: i for i, x in enumerate(v)}
    if len(pos) != len(v):
        return fail("repeated vertex")
    for i, x in enumerate(v):
        found = sorted(pos[x ^ (1 << b)] for b in range(n) if x ^ (1 << b) in pos)
        expected = [j for j in (i - 1, i + 1) if 0 <= j < len(v)]
        if found != expected:
            return fail(f"not an induced path at position {i}: neighbours {found}, expected {expected}")
    length = len(v) - 1
    listed = LISTED.get(n)
    if listed is None:
        status = "no_benchmark_on_file"
    elif length > listed:
        status = "new_record"
    elif length == listed:
        status = "matches_best_known"
    else:
        status = "baseline_valid"
    return True, {"problem_id": "MATH-10247", "verified": True, "n": n, "length": length,
                  "listed_length": listed, "listed_is_proven_maximum": n <= PROVEN_MAX_N,
                  "record_status": status}


def main() -> int:
    if len(sys.argv) != 2:
        print("Usage: python verify_snake.py <witness.json>")
        return 2
    try:
        payload = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(json.dumps({"problem_id": "MATH-10247", "verified": False, "error": f"cannot read input: {exc}"}))
        return 1
    ok, report = verify(payload)
    print(json.dumps(report, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
