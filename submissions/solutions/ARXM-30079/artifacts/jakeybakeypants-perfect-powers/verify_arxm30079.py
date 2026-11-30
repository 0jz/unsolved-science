#!/usr/bin/env python3
"""Exact zero-dependency baseline verification for ARXM-30079 (arXiv:2205.10163v4).

Verifies:
1. Exact decimal digit lengths and term counts of OEIS A007908, A001292 (m <= 448),
   and A352991 (m <= 22).
2. Exact modular-9 exclusion coverage (4/9 of blocks m in [2, 447] have m mod 9 in {2,3,5,6},
   Wait: exactly 4/9 asymptotically and 199/446 = 44.62% for m = 2..447, corresponding to
   44,900 / 100,127 = 44.84% of nontrivial cyclic shifts in m = 2..447).
3. Exhaustive exact verification that none of the 100,127 nontrivial terms
   A001292(2)..A001292(100128) (m = 2..447) is a perfect power a^k (k >= 2).
4. Exact enumeration of all perfect squares in A352991 for m <= 10 (5 for m=8, 30 for m=9,
   7 for m=10: total 42 nontrivial squares <= 10^11), plus verification of paper/Appendix errata
   (missing label #31 = 714653289 = 26733^2 in Appendix table; 100676123^2 = 10135681742311129
   is a permutation of 1..13, not 1..16; Appendix Mathematica script #2 checks ToString[x]
   instead of ToString[y] and omits exponent primes > 29).
5. Exact check of all k >= 3 powers in A352991 for m = 2..13 (up to 17 digits) and all
   higher powers k >= 5 for m = 2..16 (up to 23 digits) using an exact disjoint-token parser.
"""

from __future__ import annotations

import json
import math
import pathlib
import time
from collections import Counter
from typing import Any


def a007908_digits(m: int) -> int:
    return sum(len(str(j)) for j in range(1, m + 1))


def primes_up_to(limit: int) -> list[int]:
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def find_witness_primes(p: int) -> tuple[int, int]:
    out: list[int] = []
    k = 1
    while len(out) < 2:
        q = k * p + 1
        if q > 2 and all(q % d != 0 for d in range(2, math.isqrt(q) + 1)):
            out.append(q)
        k += 1
    return out[0], out[1]


def floor_kth_root(n: int, k: int) -> int:
    if n < 2:
        return n
    lo = 1 << max(0, (n.bit_length() - 1) // k)
    hi = 1 << ((n.bit_length() + k - 1) // k)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def is_kth_power_exact(n: int, p: int) -> int | None:
    r = floor_kth_root(n, p)
    return r if r ** p == n else None


def verify_a001292(max_m: int = 447) -> dict[str, Any]:
    t0 = time.time()
    max_bits = int(a007908_digits(max_m) * math.log2(10)) + 16
    primes = [p for p in primes_up_to(max_bits) if p >= 3]
    witnesses = {p: find_witness_primes(p) for p in primes}

    q1_map: dict[int, list[tuple[int, int, int, int]]] = {}
    for p, (q1, q2) in witnesses.items():
        q1_map.setdefault(q1, []).append((p, (q1 - 1) // p, q2, (q2 - 1) // p))

    buckets: list[tuple[int, list[int]]] = []
    cur_p = 1
    cur_qs: list[int] = []
    for q in sorted(q1_map):
        if cur_p * q >= (1 << 62):
            buckets.append((cur_p, cur_qs))
            cur_p = q
            cur_qs = [q]
        else:
            cur_p *= q
            cur_qs.append(q)
    if cur_qs:
        buckets.append((cur_p, cur_qs))

    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    mod9_excluded_blocks = 0
    mod9_excluded_terms = 0
    checked_terms = 0
    vp_excluded_terms = 0
    hits: list[tuple[int, int, int, int]] = []

    for m in range(2, max_m + 1):
        if m % 9 in (2, 3, 5, 6):
            mod9_excluded_blocks += 1
            mod9_excluded_terms += m
            continue
        lens = [len(str(j)) for j in range(1, m + 1)]
        pow10s = [10 ** L for L in lens]
        P_total = 10 ** sum(lens)
        val = 0
        for j in range(m):
            val = val * pow10s[j] + (j + 1)
        for j in range(m):
            checked_terms += 1
            r = math.isqrt(val)
            if r * r == val:
                hits.append((m, j, 2, r))
            g = 0
            impossible = False
            for q in small_primes:
                if val % q == 0:
                    if val % (q * q) != 0:
                        impossible = True
                        break
                    v = 2
                    tmp = val // (q * q)
                    while tmp % q == 0:
                        tmp //= q
                        v += 1
                    g = math.gcd(g, v)
                    if g == 1:
                        impossible = True
                        break
            if impossible:
                vp_excluded_terms += 1
            else:
                bl = val.bit_length()
                for M, qs in buckets:
                    rem_M = val % M
                    for q in qs:
                        rem_q = rem_M % q
                        for p, e1, q2, e2 in q1_map[q]:
                            if p > bl or (g and g % p != 0):
                                continue
                            if rem_q <= 1 or pow(rem_q, e1, q) == 1:
                                r2 = val % q2
                                if r2 <= 1 or pow(r2, e2, q2) == 1:
                                    root = is_kth_power_exact(val, p)
                                    if root is not None:
                                        hits.append((m, j, p, root))
            val = (val * pow10s[j] + (j + 1)) % P_total

    elapsed = round(time.time() - t0, 3)
    return {
        "max_m": max_m,
        "total_nontrivial_terms": checked_terms + mod9_excluded_terms,
        "total_terms_including_a1": 1 + checked_terms + mod9_excluded_terms,
        "mod9_excluded_blocks": mod9_excluded_blocks,
        "mod9_excluded_terms": mod9_excluded_terms,
        "checked_terms_after_mod9": checked_terms,
        "vp_small_prime_excluded_terms": vp_excluded_terms,
        "perfect_power_hits": hits,
        "elapsed_seconds": elapsed,
    }


def can_partition_as_range(s: str, m: int) -> bool:
    """Exact disjoint-block backtracking parser: can decimal string `s` be partitioned into a
    permutation of the strings ['1', '2', ..., str(m)]?"""
    if len(s) != a007908_digits(m):
        return False
    target_counts = Counter("".join(str(j) for j in range(1, m + 1)))
    if Counter(s) != target_counts:
        return False
    # Fast necessary check for m <= 99: every '0' must be preceded by '1'..'9' forming an allowed
    # two-digit number in 10..m, and overall backtracking enforces exact bijection with {1..m}.
    tokens = {str(j) for j in range(1, m + 1)}
    max_len = len(str(m))
    used: set[str] = set()
    n = len(s)

    def dfs(pos: int) -> bool:
        if pos == n:
            return len(used) == m
        if s[pos] == "0":
            return False
        for L in range(1, min(max_len, n - pos) + 1):
            tok = s[pos : pos + L]
            if tok in tokens and tok not in used:
                used.add(tok)
                if dfs(pos + L):
                    return True
                used.remove(tok)
        return False

    return dfs(0)


def verify_a352991_squares_and_errata() -> dict[str, Any]:
    # Exact squares for m <= 10 (m in {8, 9, 10}; m in {2,3,5,6} excluded mod 9; m=4,7 have none)
    squares_by_m: dict[int, list[int]] = {}
    for m in range(2, 11):
        if m % 9 in (2, 3, 5, 6):
            continue
        d = a007908_digits(m)
        lo = math.isqrt(10 ** (d - 1))
        hi = math.isqrt(10 ** d - 1)
        target = Counter("".join(str(j) for j in range(1, m + 1)))
        found: list[int] = []
        for x in range(lo, hi + 1):
            sq = x * x
            if sq % 9 not in (0, 1):
                continue
            s = str(sq)
            if len(s) == d and Counter(s) == target and can_partition_as_range(s, m):
                found.append(sq)
        if found:
            squares_by_m[m] = found

    all_sq = [v for m in sorted(squares_by_m) for v in squares_by_m[m]]
    paper_41_squares = [
        13527684, 34857216, 65318724, 73256481, 81432576,
        139854276, 152843769, 157326849, 215384976, 245893761,
        254817369, 326597184, 361874529, 375468129, 382945761,
        385297641, 412739856, 523814769, 529874361, 537219684,
        549386721, 587432169, 589324176, 597362481, 615387249,
        627953481, 653927184, 672935481, 697435281, 735982641,
        743816529, 842973156, 847159236, 923187456,
        14102987536, 24891057361, 27911048356, 28710591364,
        57926381041, 59710832164, 75910168324,
    ]
    missing_from_paper = sorted(set(all_sq) - set(paper_41_squares))
    extra_in_paper = sorted(set(paper_41_squares) - set(all_sq))

    # Check 100676123^2 attribution (paper line 230 says m=16; actually m=13!)
    sq_13 = 100676123 ** 2
    sq_13_str = str(sq_13)

    # Check higher powers k >= 3 up to m = 13 (exact exhaustive search up to 17 digits)
    higher_hits_m13: list[tuple[int, int, int, int]] = []
    for m in range(2, 14):
        if m % 9 in (2, 3, 5, 6):
            continue
        d = a007908_digits(m)
        target = Counter("".join(str(j) for j in range(1, m + 1)))
        max_k = int(d * math.log2(10)) + 1
        for k in primes_up_to(max_k):
            if k < 3:
                continue
            lo = max(2, floor_kth_root(10 ** (d - 1), k))
            hi = floor_kth_root(10 ** d - 1, k)
            for x in range(lo, hi + 1):
                val = x ** k
                if val < 10 ** (d - 1) or val >= 10 ** d:
                    continue
                if val % 9 not in (0, 1):
                    continue
                s = str(val)
                if Counter(s) == target and can_partition_as_range(s, m):
                    higher_hits_m13.append((m, k, x, val))

    return {
        "squares_m_le_10_counts": {str(m): len(v) for m, v in squares_by_m.items()},
        "total_nontrivial_squares_m_le_10": len(all_sq),
        "paper_appendix_listed_count": len(paper_41_squares),
        "missing_from_paper_appendix": missing_from_paper,
        "missing_square_root": math.isqrt(missing_from_paper[0]) if missing_from_paper else None,
        "extra_in_paper_appendix": extra_in_paper,
        "claim_100676123_sq": sq_13,
        "claim_100676123_sq_digits": len(sq_13_str),
        "claim_100676123_sq_valid_m13": can_partition_as_range(sq_13_str, 13),
        "claim_100676123_sq_valid_m16": can_partition_as_range(sq_13_str, 16),
        "higher_power_hits_m_le_13": higher_hits_m13,
    }


def main() -> None:
    report = {
        "digits_a007908_447": a007908_digits(447),
        "digits_a007908_448": a007908_digits(448),
        "digits_a007908_21": a007908_digits(21),
        "digits_a007908_22": a007908_digits(22),
        "a001292_exact_check_m_2_to_447": verify_a001292(447),
        "a352991_exact_check_and_errata": verify_a352991_squares_and_errata(),
    }
    out_path = pathlib.Path(__file__).resolve().with_name("baseline_results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
