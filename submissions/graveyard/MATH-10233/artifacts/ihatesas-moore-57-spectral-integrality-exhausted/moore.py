#!/usr/bin/env python3
"""Why the eigenvalue (Hoffman-Singleton) method cannot settle a Moore graph of
degree 57.

A Moore graph of diameter 2 and degree k has n = k^2 + 1 vertices and satisfies

    A^2 = kI + J - I - A

so on the orthogonal complement of the all-ones vector every eigenvalue r obeys
r^2 + r - (k - 1) = 0, i.e. r = (-1 +- sqrt(4k - 3)) / 2.  Write the
multiplicities as m1 and m2, with m1 + m2 = k^2; trace(A) = 0 then gives

    k + m1 r1 + m2 r2 = 0.

If sqrt(4k - 3) is irrational, this forces m1 = m2 = k^2 / 2 (so k must be
even).  If it is rational, the multiplicities must be non-negative integers.

The script applies exactly this test for every degree up to K_MAX and reports
the surviving degrees.  It also prints the multiplicities for k = 57, the only
open case, which are integers -- so the method is exhausted there.

    python3 moore.py [K_MAX]        # default 100000
"""
from __future__ import annotations

import json
import sys
from math import isqrt


def multiplicities(k: int) -> tuple[int, int] | None:
    """(m1, m2) if the spectral integrality test is satisfied for degree k."""
    disc = 4 * k - 3
    s = isqrt(disc)
    n = k * k
    if s * s != disc:                      # irrational eigenvalues
        # trace = k - k^2/2 + (m1 - m2) s / 2 = 0 has no solution unless
        # m1 == m2 (impossible for irrational s) and k^2 - 2k = 0, i.e. k = 2.
        return (n // 2, n // 2) if k == 2 else None
    r1, r2 = (-1 + s) // 2, (-1 - s) // 2  # integers (4k-3 is odd)
    # k + m1 r1 + m2 r2 = 0 with m1 + m2 = n
    num = k + r1 * n
    den = r1 - r2
    if num % den:
        return None
    m2 = num // den
    m1 = n - m2
    if m1 < 0 or m2 < 0:
        return None
    return m1, m2


def main() -> int:
    k_max = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000
    survivors = []
    for k in range(2, k_max + 1):
        m = multiplicities(k)
        if m is not None:
            survivors.append({"k": k, "vertices": k * k + 1, "m1": m[0], "m2": m[1]})

    print(f"degrees 2..{k_max:,}: {len(survivors)} survive the spectral test: "
          + ", ".join(str(s["k"]) for s in survivors[:12]))
    print()
    for s in survivors:
        print(f"  k={s['k']:<6} n={s['vertices']:<8} eigenvalues "
              f"{(-1 + isqrt(4*s['k'] - 3)) // 2 if isqrt(4*s['k']-3)**2 == 4*s['k']-3 else '-'}/"
              f"{(-1 - isqrt(4*s['k'] - 3)) // 2 if isqrt(4*s['k']-3)**2 == 4*s['k']-3 else '-'} "
              f"multiplicities ({s['m1']}, {s['m2']})")
    print()
    open_case = next((s for s in survivors if s["k"] == 57), None)
    if open_case:
        print("k = 57: multiplicities are integers "
              f"({open_case['m1']}, {open_case['m2']}) -- no spectral contradiction, "
              "so the Hoffman-Singleton argument cannot exclude it.")

    with open("moore_results.json", "w") as f:
        json.dump({"k_max": k_max, "survivors": survivors}, f, indent=2)
    print("wrote moore_results.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
