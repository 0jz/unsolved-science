#!/usr/bin/env python3
"""Katai H_t counterexample (FORM-20768).

R(z) = exp(-2z/(1-z)) = sum t_n z^n,
f(z) = (1/(1-z)) * Int_0^1 phi(s) exp(-s(1+z)/(1-z)) ds,   phi(s) = s^M (1-s)^M, M = 6,
b_n = f_n (real, f = sum f_n z^n).  Claim: sum_v b_{v+l} t_v = 0 for every l >= 0.
"""
from fractions import Fraction as Fr
from math import comb, factorial
import sys

M = 6
VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 120


def t_coeffs(N):
    t = [Fr(1)]
    for n in range(1, N + 1):
        t.append(sum(Fr((-2) ** k, factorial(k)) * comb(n - 1, k - 1) for k in range(1, n + 1)))
    return t


def series_exp(N):
    u = [Fr(0)] + [Fr(-2)] * N          # u = -2z/(1-z)
    e = [Fr(1)] + [Fr(0)] * N
    for n in range(1, N + 1):
        e[n] = sum(k * u[k] * e[n - k] for k in range(1, n + 1)) / n
    return e


# 1 calibration
seq = [Fr(1)]
for _ in range(40):
    seq.append(2 * seq[-1])             # sigma^l(b) t = b_l - b_{l+1}/2 = 0 forces this
assert all(seq[l] - seq[l + 1] / 2 == 0 for l in range(40))
assert seq[40] == 2 ** 40               # grows: only b_0 = 0 is summable
b = [Fr(1, 2 ** v) for v in range(60)]
assert all(b[l] - 2 * b[l + 1] == 0 for l in range(55))   # R = 1-2z elementary solution
print("calibration (R=1-z/2: none; R=1-2z: elementary (1/2)^v): ok")

# 2 coefficients of R
T = t_coeffs(2 * VMAX + 5)
assert T[0] == 1 and T[:61] == series_exp(60)
assert all(abs(x) < 3 for x in T)       # bounded (analytically |t_n| <= e)
print("t_0 = 1; closed form == series of exp(-2z/(1-z)) for n<=60; |t_n|<3 on range: ok")

# 3 phi
phi = [Fr(0)] * (2 * M + 1)
for i in range(M + 1):
    phi[M + i] += comb(M, i) * (-1) ** i


def dpoly(p, j):
    for _ in range(j):
        p = [k * p[k] for k in range(1, len(p))]
    return p


for j in range(M):
    d = dpoly(phi[:], j)
    assert d[0] == 0 and sum(d) == 0
assert dpoly(phi[:], M)[0] != 0
assert all(sum(phi[k] * Fr(s, 20) ** k for k in range(len(phi))) >= 0 for s in range(21))
print("phi^(j)(0)=phi^(j)(1)=0 for j<%d, phi>=0 on grid: ok" % M)


# 4 f_n in Q + Q/e
def I(j):
    return (Fr(factorial(j)), -Fr(sum(factorial(j) // factorial(i) for i in range(j + 1))))


NMAX = 2 * VMAX + 2
Itab = [I(j) for j in range(2 * M + NMAX + 2)]


def a_n(n):
    if n == 0:
        c = {0: Fr(1)}
    else:
        c = {k: Fr((-2) ** k, factorial(k)) * comb(n - 1, k - 1) for k in range(1, n + 1)}
    A = B = Fr(0)
    for k, ck in c.items():
        for i, pi in enumerate(phi):
            if pi:
                A += ck * pi * Itab[k + i][0]
                B += ck * pi * Itab[k + i][1]
    return A, B


fA, fB = [], []
sA = sB = Fr(0)
for n in range(NMAX + 1):
    A, B = a_n(n)
    sA += A
    sB += B
    fA.append(sA)
    fB.append(sB)

K = 400                                  # 1/e = sum (-1)^k/k!, alternating: remainder <= next term
acc = Fr(0)
term = Fr(1)
for k in range(K):
    acc += term * (-1) ** k
    term /= (k + 1)
lo, hi = sorted([acc, acc + (-1) ** K * term])
assert hi - lo < Fr(1, 10 ** 800)


def enc(x, y):
    a, c = x + y * lo, x + y * hi
    return (min(a, c), max(a, c))


f0 = enc(fA[0], fB[0])
assert f0[0] > 0
print("f_0 > 0 (f nonzero): ok")

# 5 truncated pairings
res = {}
for l in (0, 1, 2, 5):
    row = []
    for V in (10, 20, 40, VMAX):
        X = sum(fA[v + l] * T[v] for v in range(V + 1))
        Y = sum(fB[v + l] * T[v] for v in range(V + 1))
        a, c = enc(X, Y)
        assert c - a < Fr(1, 10 ** 100)
        row.append(abs((a + c) / 2))
    res[l] = row
    print("l=%d |P_l(V)|, V=10,20,40,%d: %s" % (l, VMAX, ["%.2e" % float(x) for x in row]))
    assert row[-1] < row[1] and row[-1] < row[2]
print("all finite checks passed")
