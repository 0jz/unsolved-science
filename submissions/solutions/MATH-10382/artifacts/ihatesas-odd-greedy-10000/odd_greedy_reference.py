#!/usr/bin/env python3
"""Independent reference implementation of the distinct-denominator odd greedy algorithm.

For x = a/b in lowest terms with b odd and 0 < a < b, repeatedly subtract the
largest unit fraction 1/n with n odd, n not used before, and 1/n <= x.  The
implementation follows that definition literally: it keeps every chosen
denominator in a set and, when the greedy candidate is already used, scans
upward by 2 to the next unused odd denominator.  It also asserts the proved
lemma that the chosen denominators are strictly increasing, so a run that
violates the lemma aborts instead of silently producing a different expansion.

Usage:
    python3 odd_greedy_reference.py [B]        # sweep all reduced a/b, b odd <= B
    python3 odd_greedy_reference.py --one a b  # one fraction, print its length

B=999 gives 202,660 fractions and maximum length 27 at 881/937, matching the
public b<10,000 report and the independent C+GMP sweep.  The b < 10,000 sweep
(20,263,332 fractions, maximum length 32, exactly four 32-term cases) was run
with odd_greedy_fast.c, which uses the proved monotone rule instead of the
used-set; the count and maximum agree, and the literal C used-set program
(odd_greedy_usedset.c) supplies the matching b<=999 length histogram.

Public report: https://erdosproblemaday.com/day/282-odd-greedy-after-the-factorial-runs-out
"""
from math import gcd
import sys


def odd_greedy(a: int, b: int, cap: int = 10000) -> list[int]:
    used: set[int] = set()
    terms: list[int] = []
    while a:
        n = -(-b // a)  # ceil(b/a)
        if n % 2 == 0:
            n += 1
        while n in used:
            n += 2
        used.add(n)
        terms.append(n)
        a, b = a * n - b, b * n
        g = gcd(a, b)
        a //= g
        b //= g
        if len(terms) > cap:
            raise RuntimeError(f"step cap exceeded at {a}/{b}")
    # Proved in the submission: each chosen denominator is larger than the
    # previous one, so the used-set never blocks the natural candidate after
    # the first repeat opportunity; this assertion checks the proof in practice.
    assert all(x < y for x, y in zip(terms, terms[1:])), terms
    return terms


def sweep(B: int) -> tuple[int, tuple[int, int, int]]:
    count = 0
    best = (0, 0, 0)
    for b in range(3, B + 1, 2):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            t = odd_greedy(a, b)
            count += 1
            if len(t) > best[0]:
                best = (len(t), a, b)
    return count, best


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--one":
        a, b = int(sys.argv[2]), int(sys.argv[3])
        t = odd_greedy(a, b)
        print(f"{a}/{b}: {len(t)} terms, max denominator {max(t)}")
    else:
        B = int(sys.argv[1]) if len(sys.argv) > 1 else 999
        count, (length, a, b) = sweep(B)
        print(f"B={B} fractions={count} max_length={length} at {a}/{b}")
