#!/usr/bin/env python3
"""Brocard's conjecture: at least four primes strictly between consecutive
squares of primes, p_n^2 and p_{n+1}^2, for n >= 2 (the pair 2^2, 3^2 is
excluded).

For every consecutive prime pair (p, q) with p <= P_MAX this counts the primes
in the open interval (p^2, q^2) by sieve, and reports the minimum, where it is
attained, and the growth of the margin.

    python3 brocard.py [P_MAX]      # default 10000, sieves to (next prime)^2
"""
from __future__ import annotations

import json
import sys
from math import isqrt

import numpy as np


def primes_upto(n: int) -> np.ndarray:
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    return np.flatnonzero(sieve)


def main() -> int:
    p_max = int(sys.argv[1]) if len(sys.argv) > 1 else 10_000
    rough = int(p_max * 1.2) + 100
    limit = rough * rough
    print(f"sieve to {limit:,} ...")
    primes = primes_upto(limit)
    print(f"  {len(primes):,} primes")

    ps = primes[primes >= 2]
    ps = ps[ps <= p_max]
    qs = primes[np.searchsorted(primes, ps, side="right")]  # next prime after p
    lo = np.searchsorted(primes, ps * ps, side="right")      # first prime > p^2
    hi = np.searchsorted(primes, qs * qs, side="left")       # first prime >= q^2
    counts = hi - lo

    start = 1  # skip p=2, whose interval (4,9) is the excluded one
    c, pv, qv = counts[start:], ps[start:], qs[start:]
    i = int(np.argmin(c))

    summary = {
        "p_max": p_max,
        "sieve_limit": limit,
        "pairs_checked": int(len(c)),
        "min_count": int(c.min()),
        "min_at_p": int(pv[i]),
        "min_at_q": int(qv[i]),
        "max_count": int(c.max()),
        "mean_count": float(c.mean()),
        "pairs_with_fewer_than_4": int((c < 4).sum()),
        "first_8": [{"p": int(a), "q": int(b), "count": int(k)}
                    for a, b, k in zip(pv[:8], qv[:8], c[:8])],
        "last_3": [{"p": int(a), "q": int(b), "count": int(k)}
                   for a, b, k in zip(pv[-3:], qv[-3:], c[-3:])],
    }

    print()
    print(f"consecutive prime pairs 3 <= p <= {p_max:,}: {len(c):,}")
    print(f"primes in (p^2, q^2): min={c.min()} at p={pv[i]} (q={qv[i]}), "
          f"max={c.max()}, mean={c.mean():.1f}")
    print(f"pairs with fewer than 4 primes: {(c < 4).sum()}")
    print("first:", ", ".join(f"{a}^2->{b}^2:{k}" for a, b, k in zip(pv[:6], qv[:6], c[:6])))

    with open("brocard_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("wrote brocard_results.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
