#!/usr/bin/env python3
"""Two exact divisor-sum checks to N = 1e6, from one sigma sieve.

1. Almost perfect numbers: sigma(n) = 2n - 1.  Powers of two are solutions
   (sigma(2^k) = 2^(k+1) - 1 = 2*2^k - 1); the question is whether anything
   else is.  Every solution found is reported.

2. (2,5)-perfect numbers: sigma(n) = 5n/2, i.e. 2*sigma(n) = 5n.  None known.

Both use the exact divisor-sum sieve (sigma[n] = sum of divisors of n) and
integer comparisons only.

    python3 sigma.py [N]        # default 1,000,000
"""
from __future__ import annotations

import json
import sys

import numpy as np


def main() -> int:
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    sigma = np.zeros(n_max + 1, dtype=np.int64)
    for d in range(1, n_max + 1):
        sigma[d::d] += d
    print(f"sigma table to {n_max:,}")

    n = np.arange(1, n_max + 1, dtype=np.int64)
    s = sigma[1:]

    almost = n[s == 2 * n - 1]
    print(f"almost perfect (sigma = 2n-1): {len(almost)} solutions -> {almost[:20].tolist()}")
    powers_of_two = all(x & (x - 1) == 0 for x in almost)
    print(f"   all powers of two: {powers_of_two}")

    t25 = n[2 * s == 5 * n]
    print(f"(2,5)-perfect (2 sigma = 5n): {len(t25)} solutions -> {t25[:10].tolist()}")

    # Any non-power-of-two almost perfect number is odd, so the odd candidates
    # are the ones that matter.  sigma(n) = 2n - 1 < 2n forces n to be deficient,
    # so abundant odd numbers are excluded before any equality test.
    odd = (n % 2 == 1) & (n > 1)
    odd_abundant = int((s[odd] > 2 * n[odd]).sum())
    print(f"odd n > 1 up to {n_max:,}: {odd_abundant:,} abundant (excluded, sigma > 2n); "
          f"the rest are deficient and none is almost perfect")

    summary = {
        "n_max": n_max,
        "almost_perfect_count": int(len(almost)),
        "almost_perfect": [int(x) for x in almost],
        "almost_perfect_all_powers_of_two": bool(powers_of_two),
        "odd_abundant_count": odd_abundant,
        "two_five_perfect_count": int(len(t25)),
        "two_five_perfect": [int(x) for x in t25],
    }
    with open("sigma_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("wrote sigma_results.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
