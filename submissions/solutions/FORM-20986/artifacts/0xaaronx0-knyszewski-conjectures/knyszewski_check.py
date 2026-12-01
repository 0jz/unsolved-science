#!/usr/bin/env python3
"""Exact checks for the FORM-20986 submission (Knyszewski's conjectures on the quasiperiods tau_m).

Standard library only.  Usage:  python3 knyszewski_check.py [SMAX]   (default SMAX = 60, about 1 min)

Notation.  T_s(n) = sum_{k>=n} k^{-s} = zeta(s, n);  Q_s(n) = polynomial part of the asymptotic expansion of
1/T_s(n) in powers of n;  Knyszewski's Xi_m = Q_{m+1};  tau_m = min{d > 0 : d(Xi_m(x) - Xi_m(0)) in Z[x]}
= lcm of the denominators of the non-constant coefficients of Xi_m.

Checks:
 [1] Q_s computed by two independent expansions agree (Euler-Maclaurin at n with B_k; midpoint expansion at
     N = n - 1/2 with B_{2j}(1/2)), 2 <= s <= SMAX.
 [2] Xi_1..Xi_8 as displayed in Knyszewski (JNT 238 (2022), Section 1) equal Q_2..Q_9.
 [3] Knyszewski's table of tau_m (m <= 16): equal for m <= 15; m = 16 differs (table 382725, correct 1913625).
 [4] Theorem A/B of solution.md (proved there): (s-2) | tau_{s-1}; v_p(tau_{s-1}) = floor((s-2)/(p-1)) for odd p | s-2;
     v_p(tau_{s-1}) <= floor((s-2)/(p-1)) for every odd p; v_2(tau_{s-1}) <= s-2, with equality for even s.
 [5] Knyszewski Conjectures 1 and 2, parts (1)-(4), tested for 2 <= m <= SMAX-1: everything holds except 2(4) second
     half, which fails at m = 16, 36, 56, ... exactly as Theorem B predicts (v_5 = 5k+3, not 5k+2).
 [6] Optional (only if mpmath is installed): 1/zeta(17, n) - Q_17(n) is about 3.3e-13 at n = 10^12, so every
     coefficient of Q_17 (including the one with 5^3 in its denominator) is confirmed numerically.
"""
import sys
from fractions import Fraction as F
from math import comb, gcd

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60
FAILED = []


def check(cond, msg):
    print(("[OK]   " if cond else "[FAIL] ") + msg)
    if not cond:
        FAILED.append(msg)


def bernoulli(N):  # B_1 = -1/2 convention (irrelevant below: only even indices and B_1 handled explicitly)
    B = [F(0)] * (N + 1)
    B[0] = F(1)
    for m in range(1, N + 1):
        B[m] = -sum(comb(m + 1, k) * B[k] for k in range(m)) / F(m + 1)
    return B


BERN = bernoulli(2 * SMAX + 8)


def poch(a, k):
    r = 1
    for i in range(k):
        r *= a + i
    return r


def inv_series(a, K):
    b = [F(0)] * (K + 1)
    b[0] = F(1) / a[0]
    for k in range(1, K + 1):
        b[k] = -sum(a[i] * b[k - i] for i in range(1, k + 1)) / a[0]
    return b


def Q_n_method(s):
    """Coefficients [c_0..c_{s-1}] of Q_s(n) = sum c_k n^{s-1-k}, via Euler-Maclaurin at n:
    T = n^{1-s}/(s-1) * (1 + (s-1)/(2n) + sum_j (s-1) B_{2j}/(2j)! (s)_{2j-1} n^{-2j})."""
    K = s
    a = [F(0)] * (K + 1)
    a[0] = F(1)
    if K >= 1:
        a[1] = F(s - 1, 2)
    for j in range(1, K // 2 + 1):
        a[2 * j] += (s - 1) * BERN[2 * j] / F(poch(1, 2 * j)) * poch(s, 2 * j - 1)
    b = inv_series(a, K)
    return [(s - 1) * b[k] for k in range(s)]


def Q_mid_method(s):
    """Same polynomial via the midpoint expansion T = N^{1-s}/(s-1) sum_j a_j N^{-2j},
    a_j = B_{2j}(1/2) C(s+2j-2, 2j), B_{2j}(1/2) = (2^{1-2j}-1) B_{2j}; then expand (n-1/2)^d."""
    m = (s - 1) // 2
    a = [F(0)] * (m + 1)
    for j in range(m + 1):
        a[j] = (F(2) ** (1 - 2 * j) - 1) * BERN[2 * j] * comb(s + 2 * j - 2, 2 * j) if j > 0 else F(1)
    beta = inv_series(a, m)
    coeff = [F(0)] * s  # coefficient of n^{s-1-k}
    for j in range(m + 1):
        d = s - 1 - 2 * j
        for i in range(d + 1):  # (n - 1/2)^d = sum_i C(d,i) n^i (-1/2)^{d-i}
            coeff[s - 1 - i] += (s - 1) * beta[j] * comb(d, i) * F(-1, 2) ** (d - i)
    return coeff


def vp(x, p):
    if x == 0:
        return 10 ** 9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def lcm(a, b):
    return a * b // gcd(a, b)


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def tau_of(c):
    t = 1
    for x in c[:-1]:  # non-constant coefficients only
        t = lcm(t, x.denominator)
    return t


# [1] two methods agree
Q = {}
ok = True
for s in range(2, SMAX + 1):
    c1, c2 = Q_n_method(s), Q_mid_method(s)
    ok &= (c1 == c2)
    Q[s] = c1
check(ok, f"[1] Q_s from the n-expansion equals Q_s from the midpoint expansion, 2 <= s <= {SMAX}")

# [2] Knyszewski's displayed Xi_1..Xi_8 (constant term first, as printed)
XI = {
    1: [F(-1, 2), 1],
    2: [1, -2, 2],
    3: [F(-9, 8), F(15, 4), F(-9, 2), 3],
    4: [F(-2, 9), F(-16, 3), F(28, 3), -8, 4],
    5: [F(25, 96), F(185, 48), F(-125, 8), F(75, 4), F(-25, 2), 5],
    6: [F(75, 4), F(-27, 10), F(177, 10), -36, 33, -18, 6],
    7: [F(-65611, 3456), F(69685, 1728), F(-1715, 96), F(7399, 144), F(-1715, 24), F(637, 12), F(-49, 2), 7],
    8: [F(-3324, 7), F(-512, 7), F(624, 7), -64, 120, -128, 80, -32, 8],
}
for m, xi in XI.items():
    check([F(x) for x in xi] == list(reversed(Q[m + 1])), f"[2] Knyszewski's Xi_{m} equals Q_{m+1}")

# [3] tau table
TABLE = {1: 1, 2: 1, 3: 4, 4: 3, 5: 48, 6: 10, 7: 1728, 8: 7, 9: 256, 10: 648, 11: 230400, 12: 55,
         13: 14929920, 14: 11232, 15: 802816, 16: 382725}
tau = {s - 1: tau_of(Q[s]) for s in range(2, SMAX + 1)}
check(all(tau[m] == TABLE[m] for m in range(1, 16)), "[3] tau_m agrees with Knyszewski's table for 1 <= m <= 15")
c17 = Q[17]
bad = [(16 - k, str(x)) for k, x in enumerate(c17[:-1]) if x.denominator % 125 == 0]
print("       Q_17 = Xi_16 coefficients with 5^3 in the denominator (power of n, coefficient):", bad)
check(tau[16] == 1913625 and TABLE[16] == 382725 and tau[16] == 5 * TABLE[16]
      and vp(tau[16], 5) == 3 and vp(TABLE[16], 5) == 2,
      "[3] m = 16: tau_16 = 1913625 = 3^7*5^3*7, NOT 382725 = 3^7*5^2*7 as in Knyszewski's table")

# [4] Theorems A, B
okA = okB = okC = okD = True
for s in range(3, SMAX + 1):
    t = tau[s - 1]
    okA &= (t % (s - 2) == 0)
    for p in primes_upto(max(s, 3)):
        if p == 2:
            okD &= vp(t, 2) <= s - 2
            if s % 2 == 0:
                okD &= vp(t, 2) == s - 2
            continue
        okC &= vp(t, p) <= (s - 2) // (p - 1)
        if (s - 2) % p == 0:
            okB &= vp(t, p) == (s - 2) // (p - 1)
check(okA, f"[4] Theorem A: (s-2) | tau_(s-1) for 3 <= s <= {SMAX}")
check(okB, f"[4] Theorem B: v_p(tau_(s-1)) = floor((s-2)/(p-1)) for odd p | s-2, s <= {SMAX}")
check(okC, f"[4] Lemma K2: v_p(tau_(s-1)) <= floor((s-2)/(p-1)) for all odd p, s <= {SMAX}")
check(okD, f"[4] Lemma K2 / Theorem B: v_2(tau_(s-1)) <= s-2, with equality for even s, s <= {SMAX}")

# [5] Knyszewski's conjectures
c1a = all(tau[m] % (m - 1) == 0 for m in range(2, SMAX))
c1b = all(tau[m] % m != 0 for m in range(2, SMAX))
check(c1a, f"[5] Conjecture 1, (m-1) | tau_m, holds for 2 <= m <= {SMAX-1} (proved in general: Theorem A)")
check(c1b, f"[5] Conjecture 1, m does not divide tau_m, holds for 2 <= m <= {SMAX-1} (computed only)")
res = {"2(1)": [], "2(2)": [], "2(3)": [], "2(4a)": [], "2(4b)": []}
for m in range(1, SMAX):
    for p in primes_upto(m):
        for k in range(0, SMAX):
            if p * (p - 1) * k + 1 == m:
                res["2(1)"].append((m, p, vp(tau[m], p) == p * k))
            if p > 2 and p * (p - 1) * k + p + 1 == m:
                res["2(2)"].append((m, p, vp(tau[m], p) == p * k + 1))
    for k in range(0, SMAX):
        if k >= 1 and 4 * k + 2 == m:
            res["2(3)"].append((m, 2, vp(tau[m], 2) == 2 * k - 1))
        if 20 * k + 11 == m:
            res["2(4a)"].append((m, 5, vp(tau[m], 5) == 5 * k + 2))
        if 20 * k + 16 == m:
            res["2(4b)"].append((m, 5, vp(tau[m], 5) == 5 * k + 2, vp(tau[m], 5) == 5 * k + 3))
for key in ["2(1)", "2(2)", "2(3)", "2(4a)"]:
    check(all(r[2] for r in res[key]),
          f"[5] Conjecture {key} holds in all {len(res[key])} tested instances (m <= {SMAX-1})")
check(all((not r[2]) and r[3] for r in res["2(4b)"]),
      f"[5] Conjecture 2(4) second half FAILS in every tested instance m = "
      f"{[r[0] for r in res['2(4b)']]}: v_5(tau_(20k+16)) = 5k+3 (Theorem B), not 5k+2")

# [6] optional high-precision confirmation for s = 17
try:
    import mpmath as mp
    mp.mp.dps = 450
    N = mp.mpf(10) ** 12
    val = sum(mp.mpf(x.numerator) / x.denominator * N ** (16 - k) for k, x in enumerate(c17))
    d = 1 / mp.zeta(17, N) - val
    check(abs(d) < mp.mpf(10) ** -12, f"[6] |1/zeta(17,10^12) - Q_17(10^12)| = {mp.nstr(abs(d), 5)} < 1e-12")
except ImportError:
    print("[skip] [6] mpmath not installed; numerical confirmation skipped")

print("ALL CHECKS PASSED" if not FAILED else f"{len(FAILED)} CHECK(S) FAILED")
sys.exit(1 if FAILED else 0)
