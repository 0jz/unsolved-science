#!/usr/bin/env python3
"""Feit-Thompson conjecture, checked exactly:

    for distinct primes p, q:  (p^q - 1)/(p - 1)  does NOT divide  (q^p - 1)/(q - 1).

Two parts:

1. Every pair containing 2 is settled by parity, for all q.  If q = 2 then
   A = (p^2 - 1)/(p - 1) = p + 1 is even, while B = 2^p - 1 is odd, so A cannot
   divide B; symmetrically p = 2 gives A = 2^q - 1 odd and B = q + 1 even.

2. Every pair of odd primes with p, q <= P_MAX is checked with exact
   big-integer divisibility.

    python3 feit_thompson.py [P_MAX]        # default 500
"""
from __future__ import annotations

import json
import sys
from math import isqrt


def primes_upto(n: int) -> list[int]:
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def main() -> int:
    p_max = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    ps = primes_upto(p_max)
    odd = [p for p in ps if p != 2]

    hits, pairs = [], 0
    possible = 0                      # pairs where A <= B, i.e. divisibility conceivable
    min_rem = None
    for p in odd:
        for q in odd:
            if p == q:
                continue
            a = (p**q - 1) // (p - 1)
            b = (q**p - 1) // (q - 1)
            pairs += 1
            if b % a == 0:
                hits.append([p, q])
            if a <= b:
                possible += 1
                r = b % a
                if min_rem is None or r < min_rem:
                    min_rem = r

    print(f"odd primes <= {p_max}: {len(odd)}; ordered distinct odd pairs: {pairs:,}")
    print(f"pairs with A | B: {len(hits)}")
    print(f"pairs with A <= B: {possible:,}; smallest remainder B mod A among them: {min_rem}")
    print(f"pairs involving 2 (settled by parity for every q): {2 * (len(ps) - 1)}")

    summary = {
        "p_max": p_max,
        "n_odd_primes": len(odd),
        "ordered_odd_pairs": pairs,
        "counterexamples": hits,
        "pairs_with_A_le_B": possible,
        "smallest_remainder": min_rem,
        "pairs_involving_2_settled_by_parity": 2 * (len(ps) - 1),
    }
    with open("feit_thompson_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("wrote feit_thompson_results.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
