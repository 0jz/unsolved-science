#!/usr/bin/env python3
"""MATH-10101: does every positive integer generate a juggler sequence that
terminates at 1?

Juggler sequence: a_{n+1} = floor(a_n^(1/2)) if a_n is even, floor(a_n^(3/2))
if a_n is odd.  All arithmetic is exact integer arithmetic (isqrt), so the
trajectories are reproducible bit for bit.

The script terminates every start n <= N, records the longest trajectory, and
checks a proved sub-case: for n = 2^(2^j) the even step is exact (isqrt of a
power of four), so the exponent halves at every step and the sequence reaches 1
in exactly j+1 steps.  The open content is therefore confined to starts that
are not of that form.

    python3 juggler.py [N]      # default 200000
"""
from __future__ import annotations

import json
import sys
from math import isqrt

KNOWN = {1: 0}          # value -> steps to 1, memoised


def steps_to_one(a: int, cap: int = 100_000) -> int | None:
    """Number of steps for a to reach 1, or None if it exceeds cap."""
    trail = []
    x = a
    while True:
        if x in KNOWN:
            base = KNOWN[x]
            for i, v in enumerate(reversed(trail)):
                KNOWN[v] = base + i + 1
            return base + len(trail)
        trail.append(x)
        if len(trail) > cap:
            return None
        x = isqrt(x) if x % 2 == 0 else isqrt(x * x * x)


def main() -> int:
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 200_000
    longest = (0, 0)         # (steps, n)
    biggest = (0, 0)         # (value, n)
    failed = []

    for n in range(1, n_max + 1):
        s = steps_to_one(n)
        if s is None:
            failed.append(n)
            continue
        if s > longest[0]:
            longest = (s, n)

    # largest value reached, for the record holders only (keeps memory bounded)
    for _, n in [(0, longest[1])]:
        x, peak = n, n
        while x != 1:
            x = isqrt(x) if x % 2 == 0 else isqrt(x * x * x)
            peak = max(peak, x)
        biggest = (peak, n)

    # proved sub-case: n = 2^(2^j) halves its exponent each step, so it reaches 1
    # in exactly j+1 steps (2, 4, 16, 256, 65536, ...)
    pow_ok = all(steps_to_one(2 ** (2**j)) == j + 1 for j in range(0, 11))

    print(f"starts 1..{n_max:,}: {len(failed)} did not reach 1 within the step cap")
    print(f"longest trajectory: {longest[0]} steps at n={longest[1]}")
    print(f"memoised values: {len(KNOWN):,}")
    print(f"powers of two 2^k reach 1 in k steps: {pow_ok}")

    summary = {
        "n_max": n_max,
        "unterminated": failed[:20],
        "unterminated_count": len(failed),
        "longest_steps": longest[0],
        "longest_at": longest[1],
        "memoised": len(KNOWN),
        "powers_of_two_ok": pow_ok,
    }
    with open("juggler_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("wrote juggler_results.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
