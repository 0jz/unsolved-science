#!/usr/bin/env python3
"""
Brocard's problem (MATH-10391): n! + 1 = m^2.

Exact search with a sound modular filter.

Why the filter is sound
-----------------------
If n! + 1 = m^2 then n! + 1 is a square, hence a quadratic residue modulo every
prime p. Pick primes p > N >= n. Then p does not divide n!, so n! mod p is
computed exactly by the running product, and (n! + 1) mod p != 0. If that value
is a non-residue mod p, n is excluded - no approximation, no probabilistic test.

Every survivor of all primes is then checked exactly with integer arithmetic
(math.isqrt), so a reported bound is a proof for n <= N, not a heuristic.

Usage:
  python brocard_filter.py --bound 1000000 --primes 24
  python brocard_filter.py --check 4 5 7          # exact check of single n
"""
from __future__ import annotations

import argparse
import json
import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_above(n: int, count: int) -> list[int]:
    out: list[int] = []
    cand = n + 1
    while len(out) < count:
        if is_prime(cand):
            out.append(cand)
        cand += 1
    return out


def residue_table(p: int) -> bytearray:
    """qr[v] == 1 iff v is a quadratic residue mod p (0 counts as a residue)."""
    qr = bytearray(p)
    qr[0] = 1
    for i in range(1, (p + 1) // 2):
        qr[i * i % p] = 1
    return qr


def screen(bound: int, n_primes: int, verbose: bool = True) -> dict:
    t0 = time.time()
    ps = primes_above(bound, n_primes)
    assert all(p > bound for p in ps), "primes must exceed the bound"
    alive = bytearray([1]) * (bound + 1)  # alive[n] = 1 -> not yet excluded
    alive[0] = 0
    killed_by = {}
    for idx, p in enumerate(ps):
        qr = residue_table(p)
        f = 1 % p
        for n in range(1, bound + 1):
            f = f * n % p
            if alive[n] and not qr[(f + 1) % p]:
                alive[n] = 0
                killed_by[n] = ps[idx]
        if verbose:
            print(f"  prime {p}: survivors {sum(alive)}  ({time.time() - t0:.1f}s)", flush=True)
    survivors = [n for n in range(1, bound + 1) if alive[n]]
    exact = []
    for n in survivors:
        v = math.factorial(n) + 1
        r = math.isqrt(v)
        exact.append({"n": n, "square": r * r == v, "m": r if r * r == v else None})
    return {
        "bound": bound,
        "primes": ps,
        "survivors_after_filter": survivors,
        "exact_checks": exact,
        "solutions_found": [e["n"] for e in exact if e["square"]],
        "seconds": round(time.time() - t0, 2),
    }


def check_one(n: int) -> dict:
    v = math.factorial(n) + 1
    r = math.isqrt(v)
    return {"n": n, "m": r if r * r == v else None, "square": r * r == v,
            "digits": len(str(v))}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--bound", type=int, default=100_000)
    ap.add_argument("--primes", type=int, default=24)
    ap.add_argument("--check", type=int, nargs="*")
    ap.add_argument("--out", default="brocard_report.json")
    args = ap.parse_args()

    if args.check:
        print(json.dumps([check_one(n) for n in args.check], indent=1))
    else:
        rep = screen(args.bound, args.primes)
        with open(args.out, "w") as fh:
            json.dump(rep, fh, indent=1)
        print(json.dumps({k: rep[k] for k in
                          ("bound", "primes", "survivors_after_filter",
                           "solutions_found", "seconds")}, indent=1))
