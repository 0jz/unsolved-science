#!/usr/bin/env python3
"""
verify.py -- re-checks every computational claim of solution.md.

Interpreter: plain python3 (>= 3.8), standard library only (fractions, math).
All decisions are made with exact rational / integer arithmetic; no floating
point value decides anything (floats are only used for printing and for the
step sizes of search loops).

Sections 1-8 use one set of primitives (recurrence Bernoulli numbers, midpoint
expansion, Machin-enclosed pi).  Section 9 re-derives the enumerated results
with a second, independent set (Akiyama-Tanigawa Bernoulli numbers, 1/n
expansion, pi-free integer-point Euler-Maclaurin enclosure).  The analytic tail
constant K_s of Section 8 is only sample-checked by Section 9.

Notation (see solution.md):
  T_s(n) = sum_{k>=n} k^{-s},  R_s(n) = 1/T_s(n),  F_s(n) = floor(R_s(n)),
  N = n - 1/2,  x = 1/N^2.
  T_s(n) = N^{1-s}/(s-1) * ( sum_{j<p} a_j x^j + eta ),  a_j = B_{2j}(1/2) C(s+2j-2,2j),
  |eta| <= C_p x^p,  C_p = 2 zeta(2p) (s-1)_{2p} / (2 pi)^{2p}            (Lemma 1)
  1/(sum a_j y^j) = sum beta_j y^j,  e_j = (s-1) beta_j,
  R_s(n) ~ sum_j e_j N^{s-1-2j};  Q_s(n) = sum_{j<=m} e_j N^{s-1-2j}, m = floor((s-1)/2),
  rho_s = e_{m+1} (coefficient of N^{-k}, k = 1 for even s, k = 2 for odd s).
"""
import sys, time
from fractions import Fraction as F
from math import comb, gcd, isqrt
from functools import lru_cache

T0 = time.time()
NCHECK = 0
def check(cond, msg):
    global NCHECK
    if not cond:
        print("[FAIL]", msg); sys.exit(1)
    NCHECK += 1
    print("[OK]", msg, flush=True)

# ----------------------------------------------------------------------------
# 1. exact expansion
# ----------------------------------------------------------------------------
@lru_cache(None)
def bern_list(N):
    B = [F(0)] * (N + 1); B[0] = F(1)
    for m in range(1, N + 1):
        B[m] = -sum(comb(m + 1, k) * B[k] for k in range(m)) / F(m + 1)
    return tuple(B)
def B(m): return bern_list(max(m, 160))[m]
def Bhalf(m):                     # B_m(1/2)
    return F(0) if m % 2 else (F(2) ** (1 - m) - 1) * B(m)
def a_coef(s, j): return Bhalf(2 * j) * comb(s + 2 * j - 2, 2 * j)
@lru_cache(None)
def beta(s, J):
    a = [a_coef(s, j) for j in range(J + 1)]
    b = [F(1)] + [F(0)] * J
    for j in range(1, J + 1):
        b[j] = -sum(a[k] * b[j - k] for k in range(1, j + 1))
    return tuple(b)
def e_coef(s, J): return [(s - 1) * x for x in beta(s, J)]
@lru_cache(None)
def Qpoly(s):
    """coefficients (constant first) of Q_s(n) as a polynomial in n"""
    m = (s - 1) // 2; e = e_coef(s, m); q = [F(0)] * s
    for j in range(m + 1):
        d = s - 1 - 2 * j
        for i in range(d + 1):
            q[i] += e[j] * comb(d, i) * F(-1, 2) ** (d - i)
    return tuple(q)
def rho(s):
    m = (s - 1) // 2; return e_coef(s, m + 1)[m + 1]
def evalp(q, x):
    r = F(0)
    for c in reversed(q): r = r * x + c
    return r
def fl(x): return x.numerator // x.denominator
def factor(n):
    f = {}; p = 2
    while p * p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def isprime(n): return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))
def vp(q, p):
    q = F(q)
    if q == 0: return 10 ** 9
    a, b = q.numerator, q.denominator; v = 0
    while a % p == 0: a //= p; v += 1
    while b % p == 0: b //= p; v -= 1
    return v
def denom(q):
    D = 1
    for c in q: D = D * c.denominator // gcd(D, c.denominator)
    return D
def shift_ok(q, h, p=None):
    # Q(n+h)-Q(n) in Z (resp. Z_(p)) for all integers n  <=>  for n = 0..deg (Newton basis)
    for n in range(len(q)):
        d = evalp(q, n + h) - evalp(q, n)
        if (d.denominator != 1) if p is None else (vp(d, p) < 0): return False
    return True
def fp(q, p):
    f = 0
    while not shift_ok(q, p ** f, p): f += 1
    return f
@lru_cache(None)
def period(s):
    q = Qpoly(s); D = denom(q); M = 1
    for p in factor(D): M *= p ** fp(q, p)
    return D, M
def Lmin(s):
    q = Qpoly(s); D, M = period(s); l = 1
    while True:
        L = l * M; ok = True
        for b in range(s):     # coefficients are polynomials in b of degree < s
            for kk in range(1, s):
                c = sum(q[i] * comb(i, kk) * F(b) ** (i - kk) for i in range(kk, s)) * L ** kk
                if c.denominator != 1: ok = False; break
            if not ok: break
        if ok: return L
        l += 1

print("== Section 1: expansion coefficients")
# independent check: expand directly in powers of 1/n (Euler-Maclaurin at integer points)
def n_expansion(s, L):
    A = [F(0)] * (L + 1); A[0] = F(1, s - 1); A[1] = F(1, 2)
    for j in range(1, L // 2 + 1):
        r = 1
        for i in range(2 * j - 1): r *= s + i
        f = 1
        for i in range(2, 2 * j + 1): f *= i
        A[2 * j] = B(2 * j) * r / f
    c = [F(0)] * (L + 1); c[0] = 1 / A[0]
    for i in range(1, L + 1):
        c[i] = -sum(A[k] * c[i - k] for k in range(1, i + 1)) / A[0]
    return c          # 1/T ~ sum c_i n^{s-1-i}
ok = True
for s in range(2, 31):
    c = n_expansion(s, s + 2); q = Qpoly(s)
    ok &= all(c[i] == q[s - 1 - i] for i in range(s))
    if s % 2 == 0: ok &= (c[s] == rho(s))
    else: ok &= (c[s] == 0 and c[s + 1] == rho(s))
check(ok, "s<=30: Q_s from the midpoint (N=n-1/2) expansion equals the polynomial part of the 1/n expansion; "
          "c_s = rho_s (s even), c_s = 0 and c_{s+1} = rho_s (s odd)")
check(Qpoly(2) == (F(-1, 2), F(1)) and Qpoly(3) == (F(1), F(-2), F(2)) and rho(2) == F(1, 12) and rho(3) == F(-1, 6),
      "Q_2 = n-1/2, rho_2 = 1/12;  Q_3 = 2n^2-2n+1, rho_3 = -1/6  (recovers Lin: n-1 and 2n(n-1))")
check(Qpoly(6) == (F(25, 96), F(185, 48), F(-125, 8), F(75, 4), F(-25, 2), F(5)),
      "Q_6(n) = 5n^5 - 25/2 n^4 + 75/4 n^3 - 125/8 n^2 + 185/48 n + 25/96")
check(Qpoly(7) == (F(75, 4), F(-27, 10), F(177, 10), F(-36), F(33), F(-18), F(6)),
      "Q_7(n) = 6n^6 - 18n^5 + 33n^4 - 36n^3 + 177/10 n^2 - 27/10 n + 75/4")
check(Qpoly(8) == (F(-65611, 3456), F(69685, 1728), F(-1715, 96), F(7399, 144), F(-1715, 24), F(637, 12), F(-49, 2), F(7)),
      "Q_8(n) = 7n^7 - 49/2 n^6 + 637/12 n^5 - 1715/24 n^4 + 7399/144 n^3 - 1715/96 n^2 + 69685/1728 n - 65611/3456")
RHO = {4: F(-9, 16), 5: F(88, 27), 6: F(1625, 192), 7: F(-19377, 200), 8: F(-23764069, 103680),
       9: F(90304, 21), 10: F(9947691, 1024), 11: F(-6272105275, 23328), 12: F(-8174397636823, 13824000),
       13: F(1241340612, 55), 15: F(-330304268200781, 134784)}
check(all(rho(s) == v for s, v in RHO.items()), "values of rho_s for s = 4..13, 15")

print("== Section 2: denominators D_s, periods M_s, integer-coefficient moduli L_s")
TABLE = {2: (2, 1, 1), 3: (1, 1, 1), 4: (8, 4, 4), 5: (9, 3, 3), 6: (96, 48, 48), 7: (20, 5, 10),
         8: (3456, 1728, 1728), 9: (7, 7, 7), 10: (512, 256, 256), 11: (3888, 648, 648),
         12: (460800, 230400, 230400), 13: (330, 55, 55), 14: (29859840, 14929920, 14929920),
         15: (22464, 11232, 11232), 16: (1605632, 802816, 802816)}
for s, (D, M, L) in TABLE.items():
    Dc, Mc = period(s)
    check((Dc, Mc) == (D, M) and Lmin(s) == L and shift_ok(Qpoly(s), M) and (s < 3 or M % (s - 2) == 0),
          f"s={s}: D_s={D}, M_s={M}, L_s={L}; M_s is a period of Q_s mod 1; (s-2) | M_s")
# brute-force minimality of M_s: the set of integer periods is a subgroup of Z containing D_s, so the least
# period is the least divisor M of D_s with Q_s(n+M)-Q_s(n) in Z for all n (independent of the p-adic product formula)
def divisors(n):
    ds = set()
    for d in range(1, isqrt(n) + 1):
        if n % d == 0: ds.add(d); ds.add(n // d)
    return sorted(ds)
ok = True
for s in range(2, 17):
    q = Qpoly(s); D, M = period(s)
    ok &= (next(d for d in divisors(D) if shift_ok(q, d)) == M)
check(ok, "2<=s<=16: brute force over divisors of D_s confirms M_s = prod_p p^{f_p} is the least period of Q_s mod 1")
# integer values of Q_s
iv = {s: [b for b in range(period(s)[1]) if evalp(Qpoly(s), b).denominator == 1] for s in range(3, 14) if s != 12}
check(iv[3] == [0] and iv[9] == [3, 5] and all(iv[s] == [] for s in iv if s not in (3, 9)),
      "Q_s(n) in Z: always for s=3; iff n = 3,5 (mod 7) for s=9; never for s in {4,..,13}\\{3,9,12}")
iv12 = [b for b in range(0, 230400) if evalp(Qpoly(12), b).denominator == 1]
check(iv12 == [], "Q_12(n) is never an integer")

print("== Section 3: Theorem 3 (p-adic structure of the period) for 3 <= s <= 70")
ok = True; ok_ub = True; ok2 = True
for s in range(3, 71):
    q = Qpoly(s)
    for p in range(2, s + 1):
        if not isprime(p): continue
        f = fp(q, p)
        if (s - 2) % p == 0 and f != (s - 2) // (p - 1): ok = False; print("  mismatch", s, p, f)
        if p > 2 and f > (s - 2) // (p - 1): ok_ub = False
    if s % 2 == 0 and fp(q, 2) != s - 2: ok2 = False
    if period(s)[1] % (s - 2): ok = False
check(ok, "3<=s<=70: for every prime p | s-2, v_p(M_s) = floor((s-2)/(p-1)); hence (s-2) | M_s")
check(ok_ub, "3<=s<=70: for every odd prime p, v_p(M_s) <= floor((s-2)/(p-1))")
check(ok2, "4<=s<=70, s even: v_2(M_s) = s-2")
ok = True
for s in range(2, 61):
    J = (s + 1) // 2; b = beta(s, J)
    for j in range(J + 1):
        g = 4 ** j * b[j]
        if g.denominator % 2 == 0: ok = False
        if g.numerator % 2 != comb(s // 2 if s % 2 == 0 else (s - 1) // 2, j) % 2: ok = False
    if s % 2 == 0 and vp(b[s // 2], 2) != -s: ok = False
check(ok, "2<=s<=60: 4^j beta_j in Z_2 and 4^j beta_j = C(floor(s/2) or (s-1)/2, j) mod 2; v_2(beta_{s/2}) = -s (s even)")
ok = True
for s in range(3, 71):
    for p in range(3, s + 1):
        if not isprime(p) or (s - 2) % p: continue
        h = (p - 1) // 2; qs = (s - 2) // (p - 1); bb = beta(s, qs * h)
        if vp(bb[qs * h], p) != -qs: ok = False
        if (p ** qs * bb[qs * h] - 1) .numerator % p != 0: ok = False
check(ok, "3<=s<=70, odd p | s-2, q*=floor((s-2)/(p-1)): p^{q*} beta_{q* h} = 1 mod p (h=(p-1)/2)")

print("== Section 4: rho_s (first coefficient after the polynomial part)")
ok = all(rho(s) != 0 and (rho(s) > 0) == (((s - 1) // 2) % 2 == 0) for s in range(2, 101))
check(ok, "2<=s<=100: rho_s != 0 and sign(rho_s) = (-1)^floor((s-1)/2)")
ok = True
for s in range(2, 51):
    Db = 2 ** (s - 1)
    for p in range(3, s + 1):
        if isprime(p): Db *= p ** ((s - 1) // (p - 1))
    if Db % period(s)[0]: ok = False
check(ok, "2<=s<=50: D_s divides 2^{s-1} prod_{3<=p<=s} p^floor((s-1)/(p-1))")

# ----------------------------------------------------------------------------
# 2. rigorous enclosures
# ----------------------------------------------------------------------------
print("== Section 5: rigorous enclosures (exact rationals)")
def arctan_inv(q, terms):
    s = F(0)
    for i in range(terms): s += F((-1) ** i, (2 * i + 1) * q ** (2 * i + 1))
    nxt = F(1, (2 * terms + 1) * q ** (2 * terms + 1))
    t = s + (-1) ** terms * nxt
    return (min(s, t), max(s, t))
a5, a239 = arctan_inv(5, 30), arctan_inv(239, 12)
PI_LO, PI_HI = 16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]
check(PI_LO < PI_HI and PI_HI - PI_LO < F(1, 10 ** 40) and F(314159, 10 ** 5) < PI_LO,
      "pi enclosed by Machin's formula with alternating-series error bounds (width < 1e-40)")
def zeta_ub(sig): return 1 + F(1, 2 ** sig) + F(2, 2 ** sig) / (sig - 1)
def rising(a, m):
    r = 1
    for i in range(m): r *= a + i
    return r
def Cp_ub(s, p): return 2 * zeta_ub(2 * p) * rising(s - 1, 2 * p) / (2 * PI_LO) ** (2 * p)
def T_EM(s, N, p):
    x = 1 / (N * N); c = F(0); xp = F(1)
    for j in range(p): c += a_coef(s, j) * xp; xp *= x
    c = c / ((s - 1) * N ** (s - 1))
    rad = 2 * zeta_ub(2 * p) * rising(s, 2 * p - 1) / ((2 * PI_LO) ** (2 * p) * N ** (s + 2 * p - 1))
    return c, rad
def T_enclose(s, n, p, K0):
    K = max(n, K0); part = sum(F(1, k ** s) for k in range(n, K))
    c, r = T_EM(s, F(2 * K - 1, 2), p)
    return part + c - r, part + c + r
def floorR(s, n):
    for p, extra in ((10, 0), (16, 20), (24, 60), (40, 200)):
        lo, hi = T_enclose(s, n, p, max(n, 2 * s + 2 * p + extra))
        assert lo > 0
        Rlo, Rhi = 1 / hi, 1 / lo
        f = fl(Rlo)
        if Rhi < f + 1: return f
    raise RuntimeError(f"undecided s={s} n={n}")
check([floorR(2, n) for n in range(1, 40)] == [n - 1 for n in range(1, 40)], "F_2(n) = n-1 for n < 40 (Lin)")
check([floorR(3, n) for n in range(1, 40)] == [2 * n * (n - 1) for n in range(1, 40)], "F_3(n) = 2n(n-1) for n < 40 (Lin)")
# consistency of the enclosure with exact partial sums: T(n) - T(n+K) = sum_{n<=k<n+K} k^-s
lo1, hi1 = T_enclose(6, 50, 12, 50); lo2, hi2 = T_enclose(6, 60, 12, 60)
ps = sum(F(1, k ** 6) for k in range(50, 60))
check(lo1 - hi2 <= ps <= hi1 - lo2 and hi1 - lo1 < F(1, 10 ** 40),
      "EM enclosures are mutually consistent (T_6(50)-T_6(60) = exact partial sum) and tight")

def sharp_K(s, N1, p):
    m = (s - 1) // 2; mu = m + 1; assert p >= mu + 1
    x0 = 1 / (F(N1) ** 2); a = [a_coef(s, i) for i in range(p)]; b = beta(s, mu)
    gam = {k: sum(a[i] * b[k - i] for i in range(max(0, k - mu), min(p - 1, k) + 1)) for k in range(mu + 1, mu + p)}
    Cp = Cp_ub(s, p)
    num = sum(abs(gam[k]) * x0 ** (k - mu - 1) for k in gam) + \
          sum(abs(b[j]) * x0 ** j for j in range(mu + 1)) * Cp * x0 ** (p - mu - 1)
    den = 1 - sum(abs(a[i]) * x0 ** i for i in range(1, p)) - Cp * x0 ** p
    assert den > 0
    K = (s - 1) * num / den
    return F(-((-K.numerator * 1000) // K.denominator), 1000)     # rounded up

print("== Section 6: uniform bound of Lemma 2 / Theorem 2 (sanity: actual error <= bound)")
cU = 1 + PI_HI ** 2 / 3
ok = True; RAT = []
for s in range(2, 13):
    m = (s - 1) // 2; k = 2 * m + 3 - s
    sig0 = F(2 * s + 2 * m - 1, 2) / (2 * PI_LO)
    L0 = cU * sig0 ** 2; Cerr = 2 * (m + 3) * (s - 1) * L0 ** (m + 1)
    n0 = isqrt(fl(4 * L0) + 1) + 2
    for n in (n0, n0 + 7, 2 * n0 + 5):
        N = F(2 * n - 1, 2)
        if L0 / N ** 2 > F(1, 4): ok = False; continue
        lo, hi = T_enclose(s, n, 14, max(n, 60)); Q = evalp(Qpoly(s), n)
        err_hi = max(abs(1 / lo - Q), abs(1 / hi - Q)); err_lo = min(abs(1 / lo - Q), abs(1 / hi - Q))
        if err_hi > Cerr / N ** k: ok = False
        RAT.append((err_lo * N ** k / Cerr, err_hi * N ** k / Cerr))
check(ok, "2<=s<=12: |R_s(n)-Q_s(n)| <= 2(m+3)(s-1)Lambda_0^{m+1}/N^k at sample points with z<=1/4")
rmin_, rmax_ = min(a for a, b in RAT), max(b for a, b in RAT)
check(F(4, 10 ** 6) < rmin_ and rmax_ < F(6, 100),
      f"at these {len(RAT)} sample points the actual error |R_s-Q_s| is between {float(rmin_):.2e} and {float(rmax_):.2e} "
      f"times the uniform bound (i.e. within (4e-6, 6e-2))")

# ----------------------------------------------------------------------------
# 3. literature formulas
# ----------------------------------------------------------------------------
print("== Section 7: comparison with published formulas")
Q6 = Qpoly(6)
ok = True
for n in range(48, 48 * 6):
    t = n % 48
    base = 5 * F(n) ** 5 - F(25, 2) * n ** 4 + F(75, 4) * n ** 3 - F(125, 8) * n ** 2 + F(185, 48) * n
    v = base - F(5 * t, 48) - fl(F(35 - 5 * t, 48)) if n % 2 == 0 else base - F(5 * t + 18, 48) - fl(F(17 - 5 * t, 48))
    ok &= (v == fl(evalp(Q6, n)))
check(ok, "Hwang-Song Theorem 2.1 (s=6) right-hand side equals floor(Q_6(n)) for every residue mod 48")
pk = lambda k: 1274019840 * k ** 5 + 66355200 * k ** 4 + 2073600 * k ** 3 + 36000 * k ** 2 + 185 * k - 1
pk2 = lambda k: 1274019840 * k ** 5 + 199065600 * k ** 4 + 13132800 * k ** 3 + 453600 * k ** 2 + 7985 * k + 55
check(all(pk(k) == fl(evalp(Q6, 48 * k + 1)) and pk2(k) == fl(evalp(Q6, 48 * k + 2)) for k in range(0, 30)),
      "Hwang-Song's class polynomials for n=48m+1, 48m+2 equal floor(Q_6)")
P5 = [lambda k: 324 * k ** 4 - 216 * k ** 3 + 84 * k ** 2 - 16 * k - 1,
      lambda k: 324 * k ** 4 + 216 * k ** 3 + 84 * k ** 2 + 16 * k - 1,
      lambda k: 324 * k ** 4 + 648 * k ** 3 + 516 * k ** 2 + 192 * k + 26]
check(all(P5[n % 3](n // 3) == floorR(5, n) for n in range(4, 200)) and
      all(P5[n % 3](n // 3) != floorR(5, n) for n in (1, 2, 3)),
      "Hwang-Song/Xu formula for s=5 holds for 4 <= n < 200 and fails for n = 1,2,3")
def linli(n):
    m = (n + 1) // 2
    return 24 * m ** 3 - 18 * m ** 2 + fl(F(3 * (5 * m - 1), 2)) if n % 2 == 0 else 24 * m ** 3 - 54 * m ** 2 + fl(F(3 * (58 * m - 17), 4))
bad = [n for n in range(1, 200) if linli(n) != floorR(4, n)]
check(bad == list(range(5, 200, 4)) and floorR(4, 5) == 280 and linli(5) == 279,
      "s=4 formula as quoted in Hwang-Song's introduction fails exactly for n = 1 mod 4, n>=5 (n<200); e.g. F_4(5)=280, quoted 279")
def f4(n):
    m = (n + 1) // 2
    return 24 * m ** 3 - 18 * m ** 2 + fl(F(15 * m - 3, 2)) if n % 2 == 0 else 24 * m ** 3 - 54 * m ** 2 + fl(F(3 * (116 * m - 33), 8))
check(all(f4(n) == fl(evalp(Qpoly(4), n)) for n in range(1, 400)) and all(f4(n) == floorR(4, n) for n in range(2, 200)),
      "corrected s=4 formula (odd n=2m-1: 24m^3-54m^2+floor(3(116m-33)/8)) equals floor(Q_4) and F_4 for 2<=n<200")

# ----------------------------------------------------------------------------
# 4. complete determination of F_s(n) for all n >= 1
# ----------------------------------------------------------------------------
print("== Section 8: complete determination of F_s(n) for all n >= 1")
def analyze(s, full):
    """full=True: certify every n below the point beyond which no exception is possible
       (pure enumeration); full=False: enumeration up to n_A, then per residue class."""
    m = (s - 1) // 2; k = 2 * m + 3 - s
    q = Qpoly(s); D, M = period(s); rh = rho(s); assert rh != 0
    n1 = max(30, 3 * s); p = m + 4; N1 = F(2 * n1 - 1, 2)
    K = sharp_K(s, N1, p)                       # |R - Q - rho N^-k| <= K N^{-k-2} for N >= N1
    r = []
    for b in range(M):
        v = evalp(q, b) * D; assert v.denominator == 1; r.append(v.numerator % D)
    hs_of = lambda rb: 0 if rb > 0 else (-1 if rh < 0 else 0)
    floorQ = lambda n: fl(evalp(q, n))
    G = lambda n: fl(evalp(q, n) + rh / F(2 * n - 1, 2) ** k)
    def safe(N):    # beyond this N no class can misbehave in phase B
        d = K / N ** (k + 2)
        return abs(rh) / N ** k + d < F(1, 2) and d < F(1, 2 * D) and 3 * K / N ** 2 < abs(rh)
    nA = n1
    while not safe(F(2 * nA - 1, 2)): nA = max(nA + 1, int(nA * 1.05))
    if full:
        pos = [x for x in r if x > 0]
        gmin = F(min(pos), D) if rh < 0 else F(min(D - x for x in pos), D)
        nB = nA
        while abs(rh) / F(2 * nB - 1, 2) ** k + K / F(2 * nB - 1, 2) ** (k + 2) >= gmin: nB = int(nB * 1.02) + 1
        nend = nB
    else:
        nend = nA
    HS = []; X = []; und = 0
    for n in range(1, n1):
        f = floorR(s, n); d = f - floorQ(n)
        if d != hs_of(r[n % M]): HS.append((n, d))
        if f != G(n): X.append(n)
    rn, rd = rh.numerator, rh.denominator; Kn, Kd = K.numerator, K.denominator
    Ds = D * rd * Kn * 2 ** (k + 2); c2 = D * rn * 2 ** k * Kd
    for n in range(n1, nend):
        u = 2 * n - 1; rb = r[n % M]; uk2 = u ** (k + 2)
        Zs = rb * rd * Kd * uk2 + c2 * u * u; Den = D * rd * Kd * uk2
        lo = (Zs - Ds) // Den; hi = (Zs + Ds) // Den
        if lo == hi: d = lo
        else:
            und += 1; f = floorR(s, n); d = f - floorQ(n)
            if d != Zs // Den: X.append(n)
        if d != hs_of(rb): HS.append((n, d))
    nHS = len(HS); last = max([n for n, _ in HS] + [0])
    if not full:
        for b in range(M):
            rb = r[b]
            if rb == 0: continue
            if rh < 0:
                if 2 * rb >= D: continue
                Xc = abs(rh) * D / rb
            else:
                if 2 * (D - rb) >= D: continue
                Xc = rh * D / (D - rb)
            Nst = Xc if k == 1 else F(isqrt(Xc.numerator * Xc.denominator), Xc.denominator)
            nst = int(Nst + F(1, 2))
            cls = lambda n: n + ((b - n) % M)
            start = cls(nA)
            nn = start if nst < start else cls(max(nA, nst - 2 * M))
            def status(n):
                u = 2 * n - 1; z = F(rb, D) + rh * F(2, u) ** k; dl = K * F(2, u) ** (k + 2)
                if rh < 0:
                    if z + dl < 0: return 'exc'
                    if z - dl >= 0: return 'ok'
                else:
                    if z - dl >= 1: return 'exc'
                    if z + dl < 1: return 'ok'
                return 'und'
            n = nn
            if status(n) != 'exc':
                while n - M >= start and status(n - M) != 'exc': n -= M
            else:
                while status(n) == 'exc': n += M
            lastb = n - M if n - M >= start else None
            cnt = ((n - M) - start) // M + 1 if n - M >= start else 0
            while True:
                st = status(n); assert st != 'exc'
                if st == 'ok': break
                und += 1; f = floorR(s, n); d = f - floorQ(n)
                if d != hs_of(rb): lastb = n; cnt += 1
                if f != G(n): X.append(n)
                n += M
            if lastb is not None: last = max(last, lastb); nHS += cnt
    return dict(D=D, M=M, k=k, K=K, n1=n1, nA=nA, nend=nend, Nstar=last + 1, nHS=nHS,
                X=sorted(X), und=und, HS=HS if full else None, r=r)

CLAIM = {4: (2, 1, []), 5: (4, 3, [1, 4]), 6: (782, 51, [1, 2, 3, 4, 5]), 7: (25, 17, [1, 2, 3, 4, 5, 6, 7]),
         8: (791399, 2153, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 37, 39, 97]),
         9: (173, 89, None), 10: (4973591, 72933, None), 11: (12127, 1159, None), 13: (32620, 10096, None),
         12: (90826611147, 7604921, None), 15: (1105505, 95128, None)}
XCOUNT = {9: 18, 10: 109, 11: 57, 13: 196, 12: 315, 15: 665}
results = {}
for s in (4, 5, 6, 7, 8, 9, 11, 13, 10, 12, 15):
    t1 = time.time()
    modes = (False,) if s in (12, 15) else (True, False)
    for full in modes:
        res = analyze(s, full)
        Ns, nh, Xl = CLAIM[s]
        ok = res['Nstar'] == Ns and res['nHS'] == nh and (Xl is None or res['X'] == Xl) and \
             (s not in XCOUNT or len(res['X']) == XCOUNT[s])
        check(ok, f"s={s} ({'full enumeration' if full else 'per-class'}): F_s(n)=floor(Q_s(n)) [or Q_s-1/Q_s when Q_s in Z] "
                  f"for all n >= {res['Nstar']}, fails at n={res['Nstar']-1}; #failures={res['nHS']}; "
                  f"F_s(n)=floor(Q_s(n)+rho_s/N^{res['k']}) except |X_s|={len(res['X'])} values "
                  f"[K={float(res['K']):.4g}, n1={res['n1']}, nA={res['nA']}, enumerated to {res['nend']}, "
                  f"direct checks={res['und']}, {time.time()-t1:.1f}s]")
        results[(s, full)] = res

# data files for s = 6, 7, 8
import os
os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data"), exist_ok=True)
for s in (6, 7, 8):
    res = results[(s, True)]; D, M = res['D'], res['M']
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", f"s{s}.txt")
    with open(path, "w") as fh:
        fh.write(f"# s={s}: Q_s(n) coefficients (n^0 first): {[str(c) for c in Qpoly(s)]}\n")
        fh.write(f"# D_s={D}, M_s={M}, rho_s={rho(s)}, k={res['k']}\n")
        fh.write(f"# For n >= {res['Nstar']}: F_s(n) = Q_s(n) - r_b/D_s with b = n mod M_s (table below).\n")
        fh.write("# b r_b\n")
        for b in range(M): fh.write(f"{b} {res['r'][b]}\n")
        fh.write(f"# all n with F_s(n) != floor(Q_s(n)) (n < {res['Nstar']}), as 'n F_s(n)-floor(Q_s(n))':\n")
        for n, d in res['HS']: fh.write(f"{n} {d:+d}\n")
        fh.write(f"# X_s (n with F_s(n) != floor(Q_s(n)+rho_s/(n-1/2)^k)): {res['X']}\n")
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "Xs.txt"), "w") as fh:
    fh.write("# X_s = all n >= 1 with F_s(n) != floor(Q_s(n) + rho_s/(n-1/2)^k), k = 1 (s even), 2 (s odd)\n")
    for s in (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15):
        res = results[(s, False)]
        fh.write(f"s={s} N*={res['Nstar']} #X_s={len(res['X'])}: {res['X']}\n")
check(True, "wrote data/s6.txt, data/s7.txt, data/s8.txt, data/Xs.txt")
# the exceptions for s=6,7,8 all have F - floor(Q) = sign(rho)
ok = True
for s, n0 in ((6, 6), (7, 9), (8, 215)):
    HSl = results[(s, True)]['HS']
    ok &= all(d == (1 if rho(s) > 0 else -1) for n, d in HSl if n > n0)
    ok &= any(n == n0 and abs(d) >= 2 for n, d in HSl)
check(ok, "s=6,7,8: for n > 6, 9, 215 resp., every failure has F_s(n) - floor(Q_s(n)) = sign(rho_s); "
          "|F_s(n) - floor(Q_s(n))| >= 2 at n = 6, 9, 215 resp.")
# size of N*_s: leading-order prediction (|rho_s| D_s / r_min)^{1/k}, r_min = least relevant gap numerator
ok = True; txt = []
for s in (6, 7, 8, 9, 10, 11, 12, 13, 15):
    res = results[(s, False)]; D = res['D']; rh = rho(s); k = res['k']
    rmin = min(x for x in res['r'] if x > 0) if rh < 0 else min(D - x for x in res['r'] if x > 0)
    X = abs(rh) * D / rmin; Nst = F(2 * res['Nstar'] - 1, 2)          # compare N*-1/2 with X^{1/k}
    ok &= (F(95, 100) ** k * X < Nst ** k < F(1001, 1000) ** k * X)
    txt.append(f"{s}:{rmin}")
check(ok, "6<=s<=15 (s!=14): N*_s - 1/2 lies within a factor (0.95, 1.001) of (|rho_s| D_s / r_min)^{1/k}, "
          "r_min = min r_b (rho<0) or min (D_s - r_b) (rho>0); r_min by s: " + ", ".join(txt))

# ----------------------------------------------------------------------------
# 5. independent cross-check (shares no primitive with Sections 1-8 except exact Fraction arithmetic):
#    Bernoulli numbers by the Akiyama-Tanigawa algorithm, Q_s and rho_s from the 1/n expansion,
#    T_s(n) enclosed by the integer-point Euler-Maclaurin formula (no pi needed):
#    sum_{k>=K} k^-s = K^{1-s}/(s-1) + K^{-s}/2 + sum_{1<=j<q} B_{2j}/(2j)! (s)_{2j-1} K^{1-s-2j} + R,
#    |R| <= 2|B_{2q}|/(2q)! (s)_{2q-1} K^{1-s-2q}   (DLMF 2.10.1; |B_{2q} - B~_{2q}(x)| <= 2|B_{2q}|, f^{(2q)} > 0).
# ----------------------------------------------------------------------------
print("== Section 9: independent cross-check (different Bernoulli algorithm, different expansion, pi-free enclosure)")
def bern_AT(nmax):
    A = [F(0)] * (nmax + 1); out = []
    for mm in range(nmax + 1):
        A[mm] = F(1, mm + 1)
        for j in range(mm, 0, -1): A[j - 1] = j * (A[j - 1] - A[j])
        out.append(A[0])
    return out                                    # B_1 = +1/2 here; even indices are the standard B_{2j}
BAT = bern_AT(100)
FACT = [1]
for i in range(1, 110): FACT.append(FACT[-1] * i)
def poch(a, r):
    v = 1
    for i in range(r): v *= a + i
    return v
@lru_cache(None)
def exp_indep(s):
    L = s + 1
    A = [F(0)] * (L + 1); A[0] = F(1, s - 1); A[1] = F(1, 2)
    for j in range(1, L // 2 + 1): A[2 * j] = BAT[2 * j] * poch(s, 2 * j - 1) / FACT[2 * j]
    c = [F(0)] * (L + 1); c[0] = 1 / A[0]
    for i in range(1, L + 1): c[i] = -sum(A[t] * c[i - t] for t in range(1, i + 1)) / A[0]
    Q = tuple(c[s - 1 - i] for i in range(s))                       # coefficient of n^i
    rh = c[s] if s % 2 == 0 else c[s + 1]
    return Q, rh, (1 if s % 2 == 0 else 2)
def T_int(s, n, q, K0):
    K = max(n, K0); part = sum(F(1, kk ** s) for kk in range(n, K)); Kf = F(K)
    main = Kf ** (1 - s) / (s - 1) + Kf ** (-s) / 2
    for j in range(1, q): main += BAT[2 * j] * poch(s, 2 * j - 1) / FACT[2 * j] * Kf ** (1 - s - 2 * j)
    rad = 2 * abs(BAT[2 * q]) * poch(s, 2 * q - 1) / FACT[2 * q] * Kf ** (1 - s - 2 * q)
    return part + main - rad, part + main + rad
def floorR2(s, n):
    for q, K0 in ((8, 2 * s + 20), (14, 3 * s + 40), (24, 4 * s + 80), (40, 6 * s + 200)):
        lo, hi = T_int(s, n, q, K0); a, b = 1 / hi, 1 / lo; f = fl(a)
        if b < f + 1: return f
    raise RuntimeError(f"undecided (independent) s={s} n={n}")
def fQ2(s, n): return fl(evalp(exp_indep(s)[0], n))
def G2(s, n):
    Q, rh, k = exp_indep(s); return fl(evalp(Q, n) + rh / F(2 * n - 1, 2) ** k)
check(all(BAT[i] == B(i) for i in range(2, 101, 2)), "Akiyama-Tanigawa Bernoulli numbers agree with the recurrence, B_2..B_100")
check(all(exp_indep(s)[0] == Qpoly(s) and exp_indep(s)[1] == rho(s) for s in range(2, 31)),
      "2<=s<=30: Q_s and rho_s from the independent 1/n expansion agree with the midpoint construction")
check(all(floorR2(s, n) == floorR(s, n) for s in range(2, 17) for n in range(1, 61)),
      "2<=s<=16, 1<=n<=60: pi-free integer-point Euler-Maclaurin enclosure gives the same F_s(n) as the midpoint enclosure")
ok = True
for s in (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15):
    Ns = CLAIM[s][0]
    ok &= (floorR2(s, Ns - 1) != fQ2(s, Ns - 1)) and (floorR2(s, Ns) == fQ2(s, Ns))
check(ok, "independent enclosure: F_s(N*_s - 1) != floor(Q_s(N*_s - 1)) and F_s(N*_s) = floor(Q_s(N*_s)) for all 11 values of s")
for s in (4, 5, 6, 7, 9, 11, 13, 8):
    t1 = time.time(); res = results[(s, True)]; nend = res['nend']
    HS2 = []; X2 = []
    for n in range(1, nend):
        f = floorR2(s, n); d = f - fQ2(s, n)
        if d != 0: HS2.append((n, d))
        if f != G2(s, n): X2.append(n)
    check(HS2 == res['HS'] and X2 == [x for x in res['X'] if x < nend],
          f"s={s}: independent scan of every n < {nend} reproduces all {len(HS2)} failures (n, F-floor(Q)) and X_s∩[1,{nend}) "
          f"[{time.time()-t1:.1f}s]")
for s in (10, 12, 15):
    t1 = time.time(); res = results[(s, False)]; lim = 40000
    X2 = [n for n in range(1, lim) if floorR2(s, n) != G2(s, n)]
    big = [x for x in res['X'] if x >= lim]
    ok = X2 == [x for x in res['X'] if x < lim] and all(floorR2(s, x) != G2(s, x) for x in big)
    if s == 10: ok &= sum(1 for n in range(1, lim) if floorR2(s, n) != fQ2(s, n)) == \
                      sum(1 for n, d in results[(10, True)]['HS'] if n < lim)
    check(ok, f"s={s}: independent scan of n < {lim} reproduces X_s∩[1,{lim}); the {len(big)} larger elements of X_s "
              f"confirmed pointwise" + (" ; failure count below 40000 matches" if s == 10 else "") + f" [{time.time()-t1:.1f}s]")
# sanity check of the per-s tail constant K_s (Section 8) against the independent enclosure at sample points
ok = True
for s in (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15):
    res = results[(s, False)]; K = res['K']; k = res['k']; Q, rh, _ = exp_indep(s)
    for n in (res['n1'], 2 * res['n1'], 10 * res['n1'], 1000, 10 ** 5, 10 ** 7):
        lo, hi = T_int(s, n, 14, 3 * s + 40); N = F(2 * n - 1, 2); main = evalp(Q, n) + rh / N ** k
        ok &= max(abs(1 / lo - main), abs(1 / hi - main)) <= K / N ** (k + 2)
check(ok, "sample-point sanity check of the tail bound |R_s - Q_s - rho_s N^-k| <= K_s N^{-k-2} with the independent enclosure")

print(f"\n{NCHECK} checks, {time.time()-T0:.1f} s")
print("ALL CHECKS PASSED")
