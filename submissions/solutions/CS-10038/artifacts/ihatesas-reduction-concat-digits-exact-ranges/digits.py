#!/usr/bin/env python3
"""CS-10038: n such that the concatenation of n and n^2 in base b uses at most
k distinct characters.

Two things are computed here:

1. An exact enumeration below a bound, for several (b, k).  Every n is tested
   with integer arithmetic only (digits of n and of n^2 in base b, union size).

2. An infinite family.  For any base b >= 2 and any m >= 0, n = b^m has
   n = 1 followed by m zeros and n^2 = b^(2m) = 1 followed by 2m zeros, so the
   concatenation uses exactly the two characters {0, 1}.  Hence for every
   k >= 2 the solution set is infinite in every base, and the question is only
   about completeness beyond the enumerated range.  For k = 1 the only
   solution is n = 1 (proof in the submission text).

    python3 digits.py [N]      # default 2,000,000, base 10 and base 2/3
"""
from __future__ import annotations

import json
import sys


def digit_set(x: int, b: int) -> set[int]:
    s = set()
    while True:
        s.add(x % b)
        x //= b
        if x == 0:
            return s


def count_solutions(n_max: int, b: int, k: int) -> list[int]:
    sols = []
    for n in range(1, n_max + 1):
        if len(digit_set(n, b) | digit_set(n * n, b)) <= k:
            sols.append(n)
    return sols


def main() -> int:
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
    plan = [(10, 1), (10, 2), (10, 3), (2, 2), (2, 3), (3, 2)]
    out = {"n_max": n_max, "cases": []}

    for b, k in plan:
        sols = count_solutions(n_max, b, k)
        rec = {
            "base": b,
            "k": k,
            "count": len(sols),
            "first": sols[:12],
            "last": sols[-5:] if sols else [],
        }
        out["cases"].append(rec)
        print(f"base {b:2d}, k={k}: {len(sols):6d} solutions in 1..{n_max:,}  "
              f"first={sols[:8]}")

    # powers of the base: always solutions for k >= 2, checked explicitly.
    checks = []
    for b in (2, 3, 10):
        for m in range(0, 12):
            n = b**m
            ok = len(digit_set(n, b) | digit_set(n * n, b)) <= 2
            checks.append({"base": b, "m": m, "n_ok": ok})
    print(f"b^m family: {sum(c['n_ok'] for c in checks)}/{len(checks)} verified "
          f"with at most 2 distinct digits")
    out["power_family_checks"] = len(checks)
    out["power_family_all_ok"] = all(c["n_ok"] for c in checks)

    # k = 1: exhaustive below the bound must return only n = 1.
    k1 = next(c for c in out["cases"] if c["base"] == 10 and c["k"] == 1)
    out["k1_only_n1"] = k1["first"] == [1] and k1["count"] == 1

    with open("digits_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("wrote digits_results.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
