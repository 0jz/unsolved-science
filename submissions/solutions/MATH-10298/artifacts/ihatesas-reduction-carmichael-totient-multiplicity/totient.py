#!/usr/bin/env python3
"""Two exact totient checks.

1. Lehmer's totient problem: is there a composite n with phi(n) | n - 1?
   Primes satisfy it trivially, so only composites are tested, for n <= M.

2. Carmichael's totient conjecture: does every value of phi occur at least twice?
   A finite sieve can only see preimages up to its bound, so the check is made
   rigorous: if phi(m) = v <= N then m <= v * (m/phi(m)) and
   m/phi(m) <= e^gamma log log m + 3/log log m (Rosser-Schoenfeld, m >= 3),
   which for M = 1e7 is at most 5.3 (see the printed constant).  Hence every m
   with phi(m) <= N = 1e6 satisfies m <= 5.3e6 < M, so a sieve to M sees every
   preimage of every value v <= N, and counting multiplicities over n <= M is
   a complete test for those values.

    python3 totient.py [N] [M]      # defaults 1e6 and 1e7
"""
from __future__ import annotations

import json
import math
import sys
from math import isqrt

import numpy as np

EULER_GAMMA = 0.5772156649015329


def main() -> int:
    n_test = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    m_max = int(sys.argv[2]) if len(sys.argv) > 2 else 10_000_000

    # --- primality (numpy sieve) ---
    sieve = np.ones(m_max + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, isqrt(m_max) + 1):
        if sieve[i]:
            sieve[i * i :: i] = False
    primes = np.flatnonzero(sieve)
    print(f"sieve to {m_max:,}: {len(primes):,} primes")

    # --- phi by multiplicative sieve ---
    phi = np.arange(m_max + 1, dtype=np.int64)
    for p in primes:
        phi[p::p] -= phi[p::p] // p
    print("phi computed")

    # --- rigour of the Carmichael bound ---
    ll = math.log(math.log(m_max))
    bound = EULER_GAMMA and (math.exp(EULER_GAMMA) * ll + 3 / ll)
    needed = n_test * bound
    print(f"max m/phi(m) for m <= {m_max:,}: {bound:.3f} -> every m with "
          f"phi(m) <= {n_test:,} is <= {needed:,.0f} (<= {m_max:,}: {needed <= m_max})")
    assert needed <= m_max, "increase M so that all preimages are inside the sieve"

    # --- Lehmer: composite n with phi(n) | n - 1 ---
    n = np.arange(4, m_max + 1, dtype=np.int64)
    composite = ~sieve[4:]
    hits = n[composite & ((n - 1) % phi[4:] == 0)]
    print(f"Lehmer: {len(hits)} composite n <= {m_max:,} with phi(n) | n-1 "
          f"({int(composite.sum()):,} tested)")

    # --- Carmichael: values v <= N with exactly one preimage ---
    counts = np.bincount(phi[1:], minlength=m_max + 1)   # include n = 1: phi(1) = 1
    window = counts[: n_test + 1]
    uniq = np.flatnonzero(window == 1)
    print(f"Carmichael: {len(uniq)} values v <= {n_test:,} with exactly one preimage")
    print(f"            minimum multiplicity = {int(window[window > 0].min())}")

    summary = {
        "n_test": n_test,
        "sieve_max": m_max,
        "max_m_over_phi": bound,
        "preimage_bound": needed,
        "primes_in_range": int(len(primes)),
        "lehmer_composites_tested": int(composite.sum()),
        "lehmer_counterexamples": [int(x) for x in hits[:10]],
        "carmichael_unique_values": int(len(uniq)),
        "carmichael_first_unique": [int(x) for x in uniq[:10]],
        "carmichael_min_multiplicity": int(window[window > 0].min()),
    }
    with open("totient_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("wrote totient_results.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
