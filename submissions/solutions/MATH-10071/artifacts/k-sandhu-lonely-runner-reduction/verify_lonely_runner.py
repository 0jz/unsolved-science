r"""
Independent exact-rational verification for MATH-10071
(The Lonely Runner Conjecture, Wills 1967 / Cusick 1973).

Verifies using exact `fractions.Fraction` arithmetic (zero floating-point error):
1. Sharpness of 1/(n+1) for standard speeds w = (1, 2, ..., n) for n = 1..12:
   t = 1/(n+1) achieves exact torus distance >= 1/(n+1) for all i, and attains equality 1/(n+1).
2. Explicit constructive rational lonely times for:
   - k = 3 (n = 2): all coprime pairs 1 <= a < b <= 40 via the exact 2-case formula.
   - k = 4, 5, 6, 7, 8 (n = 3..7): exact rational lonely times for benchmark & random distinct
     integer speed tuples (including extremal/hard tuples).
3. Nested-interval lacunary algorithm for w_{i+1} >= (2n/(n-1)) * w_i across n = 2..15,
   producing an explicit exact rational lonely time t > 0 with ||t * w_i|| >= 1/(n+1) for all i.
"""

from fractions import Fraction
import math
import random


def torus_dist(x: Fraction) -> Fraction:
    """Exact distance to the nearest integer: min({x}, 1 - {x})."""
    f = x - math.floor(x)
    return min(f, 1 - f)


def is_lonely(w: list[int], t: Fraction) -> bool:
    n = len(w)
    delta = Fraction(1, n + 1)
    return t > 0 and all(torus_dist(t * wi) >= delta for wi in w)


def verify_sharpness():
    for n in range(1, 13):
        w = list(range(1, n + 1))
        t = Fraction(1, n + 1)
        dists = [torus_dist(t * wi) for wi in w]
        assert min(dists) == Fraction(1, n + 1)
    print("[PASS] Sharpness: w = (1, ..., n) achieves exact min torus distance 1/(n+1) at t = 1/(n+1) for n = 1..12.")


def lonely_time_n2(a: int, b: int) -> Fraction:
    """Exact constructive formula for k = 3 (n = 2), 0 < a < b."""
    assert 0 < a < b
    if b < 2 * a:
        return Fraction(1, 3 * a)
    # Closed interval [b/(3a), 2b/(3a)] has length >= 2/3, so contains y with torus_dist(y) >= 1/3.
    u = Fraction(b, 3 * a)
    m = math.floor(u)
    if u <= m + Fraction(2, 3):
        y = max(u, m + Fraction(1, 3))
    else:
        y = m + 1 + Fraction(1, 3)
    return y / b


def verify_n2_exhaustive():
    count = 0
    for a in range(1, 41):
        for b in range(a + 1, 41):
            t = lonely_time_n2(a, b)
            assert is_lonely([a, b], t), f"Failed for ({a}, {b}) with t={t}"
            count += 1
    print(f"[PASS] k = 3 (n = 2): exact constructive formula verified on all {count} pairs 1 <= a < b <= 40.")


def lonely_time_lacunary(w: list[int]) -> Fraction:
    """Nested-interval constructive lonely time when w_{i+1} >= (2n/(n-1)) * w_i."""
    n = len(w)
    assert n >= 2
    delta = Fraction(1, n + 1)
    lo = delta / w[0]
    hi = (1 - delta) / w[0]
    for i in range(1, n):
        assert Fraction(w[i], w[i - 1]) >= Fraction(2 * n, n - 1)
        u = lo * w[i]
        v = hi * w[i]
        m = math.ceil(u - delta)
        lo_new = (m + delta) / w[i]
        hi_new = (m + 1 - delta) / w[i]
        assert lo <= lo_new <= hi_new <= hi
        lo, hi = lo_new, hi_new
    return lo


def verify_lacunary():
    for n in range(2, 16):
        ratio = math.ceil(2 * n / (n - 1))  # 4 for n=2, 3 for n>=3
        w = [ratio**i for i in range(n)]
        t = lonely_time_lacunary(w)
        assert is_lonely(w, t), f"Lacunary failed for n={n}, w={w}"
    print("[PASS] Lacunary nested-interval construction verified for all n = 2..15 (ratio = ceil(2n/(n-1))).")


def find_lonely_time_exact(w: list[int]) -> Fraction:
    """Exact interval-complement search over t in (0, 1) for integer speeds w."""
    n = len(w)
    delta = Fraction(1, n + 1)
    # Complement of union of bad open intervals ((m - delta)/wi, (m + delta)/wi) in [0, 1]
    bad = []
    for wi in w:
        for m in range(wi + 1):
            a = max(Fraction(0), (m - delta) / wi)
            b = min(Fraction(1), (m + delta) / wi)
            if a < b:
                bad.append((a, b))
    bad.sort()
    cur = Fraction(0)
    for a, b in bad:
        if cur < a:
            # Check midpoint or left endpoint a (closed good interval [cur, a])
            cand = (cur + a) / 2 if cur > 0 else a
            if is_lonely(w, cand):
                return cand
        if b > cur:
            cur = b
        if cur == a and is_lonely(w, a):
            return a
    # Check boundary points directly (exact endpoints of bad intervals)
    for a, b in bad:
        if a > 0 and is_lonely(w, a):
            return a
        if b < 1 and is_lonely(w, b):
            return b
    raise AssertionError(f"No lonely time found for w={w}")


def verify_small_k_benchmarks():
    benchmarks = [
        [1, 2, 3],
        [1, 3, 5],
        [2, 5, 11],
        [1, 2, 3, 4],
        [1, 3, 4, 7],
        [1, 2, 3, 4, 5],
        [1, 2, 4, 7, 11],
        [1, 2, 3, 4, 5, 6],
        [1, 2, 3, 5, 7, 11],
        [1, 2, 3, 4, 5, 6, 7],
        [1, 3, 4, 5, 9, 11, 13],
    ]
    rng = random.Random(20261130)
    for n in [3, 4, 5, 6]:
        for _ in range(5):
            benchmarks.append(sorted(rng.sample(range(1, 25), n)))
    for w in benchmarks:
        t = find_lonely_time_exact(w)
        assert is_lonely(w, t), f"Failed for {w}"
    print(f"[PASS] Exact rational lonely times found and verified for {len(benchmarks)} speed tuples (k = 4..8).")


if __name__ == "__main__":
    verify_sharpness()
    verify_n2_exhaustive()
    verify_lacunary()
    verify_small_k_benchmarks()
    print("ALL CHECKS PASSED.")
