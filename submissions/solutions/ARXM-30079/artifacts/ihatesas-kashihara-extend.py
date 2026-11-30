#!/usr/bin/env python3
"""
ARXM-30079 / Kashihara's problem #30 on OEIS A001292.

A001292 = concatenations of cyclic permutations of 1..m, sorted numerically.
Block m has exactly m terms and m(m+1)/2 terms exist with block <= m, so
a(100128) is the last term of block m = 447 (447*448/2 = 100128) - the exact
endpoint of the published confirmation (Ripa, arXiv:2205.10163).

This script
  1. regenerates blocks of the sequence and validates against the OEIS b-file,
  2. applies the mod-9 theorem (m = 2,3,5,6 mod 9 -> all terms have digit sum
     divisible by 3 but not 9, hence are not perfect powers),
  3. runs an exact perfect-power test on the remaining terms: t = r^q for a
     prime exponent q <= log2(t), with gmpy2.iroot (integer roots only, no
     floating point), and reports any hit.

Usage:
  python extend.py --validate
  python extend.py --from 448 --to 500
"""
from __future__ import annotations

import argparse
import json
import sys
import time

import gmpy2

# prime exponents that can occur: q <= log2(t), and t has at most ~1400 digits
MAX_Q_BITS = 1 << 14


def sieve(n: int) -> list[int]:
    bs = bytearray([1]) * (n + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if bs[i]:
            bs[i * i :: i] = bytearray(len(bs[i * i :: i]))
    return [i for i in range(n + 1) if bs[i]]


PRIMES = sieve(MAX_Q_BITS)
PRIMES = [q for q in PRIMES if q >= 2]


def block(m: int) -> list[int]:
    """All m cyclic concatenations of 1..m, sorted ascending.

    Rotations act on the list 1..m (OEIS form), not on the digit string: for
    m >= 10 the two differ, and string rotation produces spurious terms with a
    dropped leading zero (e.g. '0111234567891' instead of a(56)).
    """
    items = [str(i) for i in range(1, m + 1)]
    terms = {int("".join(items[j:] + items[:j])) for j in range(m)}
    assert len(terms) == m, (m, len(terms))
    return sorted(terms)


def mod9_class(m: int) -> int:
    """Digit sum of the block-m concatenation mod 9 (digit position is irrelevant)."""
    return sum(range(1, m + 1)) % 9


def perfect_power(t: int):
    """Exact test: t = r^q for some integer r >= 2 and prime q >= 2."""
    if t < 4:
        return None
    bits = t.bit_length()
    for q in PRIMES:
        if q > bits:
            break
        r, exact = gmpy2.iroot(t, q)
        if exact:
            return {"exponent": q, "root_digits": len(str(r))}
    return None


def validate(path: str) -> dict:
    """Regenerate the first terms and compare with the OEIS b-file exactly."""
    want = {}
    with open(path) as fh:
        for line in fh:
            parts = line.split()
            if len(parts) == 2:
                want[int(parts[0])] = int(parts[1])
    n_max = max(want)
    got = []
    m = 1
    while len(got) < n_max:
        got.extend(block(m))
        m += 1
    got = got[:n_max]
    mismatches = [(i + 1, got[i], want[i + 1]) for i in range(n_max) if got[i] != want[i + 1]]
    return {"terms_compared": n_max, "mismatches": mismatches[:5],
            "match": not mismatches, "blocks_used": m - 1}


def scan(m0: int, m1: int, verbose: bool = True) -> dict:
    t0 = time.time()
    stats = {"blocks": [m0, m1], "terms": 0, "eliminated_by_mod9": 0,
             "tested": 0, "perfect_powers": [], "exponent_histogram": {},
             "max_digits": 0}
    for m in range(m0, m1 + 1):
        r9 = mod9_class(m)
        terms = block(m)
        stats["terms"] += len(terms)
        stats["max_digits"] = max(stats["max_digits"], len(str(terms[-1])))
        if r9 in (3, 6):
            # digit sum == 0 mod 3, but not 0 mod 9 -> exactly one factor 3
            stats["eliminated_by_mod9"] += len(terms)
            continue
        for t in terms:
            # cross-check the theorem itself: t mod 9 must be 0 or 1
            assert t % 9 == r9 % 9 and t % 9 in (0, 1), (m, t % 9)
            stats["tested"] += 1
            hit = perfect_power(t)
            if hit:
                stats["perfect_powers"].append({"m": m, "t_digits": len(str(t)), **hit})
        if verbose:
            print(f"  m={m} (mod9={r9}) tested={stats['tested']} "
                  f"hits={len(stats['perfect_powers'])} {time.time()-t0:.1f}s", flush=True)
    stats["seconds"] = round(time.time() - t0, 2)
    return stats


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--validate", action="store_true")
    ap.add_argument("--b", default="/tmp/b001292.txt")
    ap.add_argument("--from", dest="m0", type=int, default=448)
    ap.add_argument("--to", dest="m1", type=int, default=460)
    ap.add_argument("--out", default="kashihara_report.json")
    a = ap.parse_args()
    if a.validate:
        print(json.dumps(validate(a.b), indent=1))
    else:
        rep = scan(a.m0, a.m1)
        with open(a.out, "w") as fh:
            json.dump(rep, fh, indent=1)
        print(json.dumps({k: rep[k] for k in
                          ("blocks", "terms", "eliminated_by_mod9", "tested",
                           "perfect_powers", "max_digits", "seconds")}, indent=1))
