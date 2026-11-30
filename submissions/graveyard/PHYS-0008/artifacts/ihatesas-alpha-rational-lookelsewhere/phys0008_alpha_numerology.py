#!/usr/bin/env python3
"""PHYS-0008: how many simple rationals match alpha^-1 to CODATA precision?

CODATA 2022 gives alpha^-1 = 137.035999177(21), i.e. a 1-sigma window of
+/- 2.1e-8.  A recurring "explanation" of the fine-structure constant is a
short closed form, most simply a rational p/q.  This script counts exactly how
many rationals p/q with q <= Q fall inside that window, using integer
arithmetic only (no floating point), for Q = 10^2 ... 10^7.

Counting argument: for each q the window has width 4.2e-8, so about 4.2e-8 * q
integers p land in it; summing over q <= Q gives ~ 2.1e-8 * Q^2 hits.  The exact
enumeration below replaces the estimate.

Consequence: with denominators up to 10^6 there are of order 10^4 rationals that
reproduce the measured value to its full quoted precision, and the simplest one
needs a denominator of a few thousand.  A closed form that hits the digits is
therefore not evidence of a derivation: the target has ~8 significant digits,
and a search over ~10^4 candidates finds a match with probability ~1.  Matching
CODATA is at most ~14 bits of agreement, the information in a 4-digit integer.

Run:  python phys0008_alpha_numerology.py [--json out.json]
"""
from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction


TARGET_NUM = 137_035_999_177      # alpha^-1 * 10^9  (CODATA 2022 central value)
SCALE = 10**9
SIGMA_NUM = 21                    # +- 21e-9, the quoted 1-sigma uncertainty


def hits(q_max: int) -> int:
    """Count p/q with 1 <= q <= q_max and |p/q - alpha^-1| < 2.1e-8, exactly."""
    count = 0
    num, den = TARGET_NUM, SCALE
    for q in range(1, q_max + 1):
        p0 = (num * q) // den
        for p in (p0, p0 + 1):
            if abs(p * SCALE - num * q) < SIGMA_NUM * q:
                count += 1
    return count


def best_rational(q_max: int) -> tuple[int, int, float]:
    """Smallest-denominator p/q inside the window, by continued fractions."""
    x = Fraction(TARGET_NUM, SCALE)
    eps = Fraction(SIGMA_NUM, SCALE)
    # convergents of the continued fraction give the best approximations
    p_prev, p_cur = 1, int(x)
    q_prev, q_cur = 0, 1
    best = None
    a = x
    for _ in range(64):
        frac = a - int(a)
        cand = Fraction(p_cur, q_cur)
        if abs(cand - x) < eps and q_cur <= q_max:
            best = (p_cur, q_cur, float(abs(cand - x)))
            break
        if frac == 0:
            break
        a = 1 / frac
        p_prev, p_cur = p_cur, int(a) * p_cur + p_prev
        q_prev, q_cur = q_cur, int(a) * q_cur + q_prev
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    out = {"problem_id": "PHYS-0008",
           "target": "alpha^-1 = 137.035999177(21)",
           "window_half_width": 2.1e-8,
           "rationals_in_window": {}}
    for q_max in (10**2, 10**3, 10**4, 10**5, 10**6, 10**7):
        n = hits(q_max)
        out["rationals_in_window"][str(q_max)] = n
        print(f"q <= {q_max:>9,}: {n:>8,} rationals inside the CODATA 1-sigma window")

    b = best_rational(10**7)
    if b:
        out["simplest_rational"] = {"p": b[0], "q": b[1], "abs_error": b[2]}
        print(f"smallest denominator with a hit: {b[0]}/{b[1]} "
              f"(error {b[2]:.3e}, denominator {b[1]})")

    out["look_elsewhere_bits"] = math.log2(max(1, out["rationals_in_window"]["1000000"]))
    print(f"log2(number of q<=10^6 rationals in the window) = "
          f"{out['look_elsewhere_bits']:.1f} bits")
    out["conclusion"] = ("a p/q closed form matching the CODATA digits is one of ~10^4 "
                         "equally good rationals; the match carries ~14 bits and is not "
                         "evidence for a derivation")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(out, fh, indent=1)
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
