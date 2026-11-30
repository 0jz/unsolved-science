#!/usr/bin/env python3
"""CS-0001 dead-end reproducer: the rank-48 4x4x4 scheme has no flips.

A flip (Kauers-Moosbauer flip graph) needs two rank-one terms u1(x)v1(x)w1 and u2(x)v2(x)w2 whose factors
in some slot are proportional. This script checks every pair of the 48 terms in every slot, exactly over Q
and after reduction mod 3, and also confirms the scheme computes 4x4 matrix multiplication exactly.

Input: any PLinOpt .sms triple (L, R, P) of a 4x4x4 rank-48 scheme, e.g. from
https://github.com/jgdumas/plinopt/tree/a539243938203fd1d2104a820930e8902df4aad7/data
  4x4x4_48_<variant>_L.sms  4x4x4_48_<variant>_R.sms  4x4x4_48_<variant>_P.sms
Checked on 2026-11-29 for the variants 201, 201-balanced, 202, 203, accurate, accurate_262, canonical, rational
and sparse (all: 0 identity errors, 0 proportional factor pairs over Q and over GF(3)), and on
https://github.com/gsidebottom/mat_mul/tree/main/schemes/4x4x4_48_201.

usage: python3 check_no_flips_48.py L.sms R.sms P.sms
Pure Python 3 standard library; no network access.
"""
import sys
from fractions import Fraction as F

n = 4


def read_sms(fn):
    out = []
    lines = [l for l in open(fn).read().split("\n") if not l.lstrip().startswith("#")]
    for line in lines[1:]:  # first non-comment line is the header "rows cols R"
        p = line.split()
        if len(p) != 3 or p[0] == "0":
            continue
        out.append((int(p[0]) - 1, int(p[1]) - 1, F(p[2])))
    return out


L, Rm, P = (read_sms(f) for f in sys.argv[1:4])
R = 1 + max(t for t, _, _ in L)
U = [[F(0)] * (n * n) for _ in range(R)]
V = [[F(0)] * (n * n) for _ in range(R)]
W = [[F(0)] * (n * n) for _ in range(R)]
for t, c, v in L: U[t][c] = v
for t, c, v in Rm: V[t][c] = v
for c, t, v in P: W[t][c] = v

# 1. exact correctness: sum_t U[t][a,b] V[t][c,d] W[t][e,f] == [a==e][b==c][d==f]
acc = {}
for t in range(R):
    us = [(x, U[t][x]) for x in range(n * n) if U[t][x]]
    vs = [(y, V[t][y]) for y in range(n * n) if V[t][y]]
    ws = [(z, W[t][z]) for z in range(n * n) if W[t][z]]
    for x, a in us:
        for y, b in vs:
            for z, c in ws:
                acc[(x, y, z)] = acc.get((x, y, z), 0) + a * b * c
target = {(i * n + j, j * n + l, i * n + l) for i in range(n) for j in range(n) for l in range(n)}
errors = sum(1 for k in set(acc) | target if acc.get(k, 0) != (1 if k in target else 0))
print(f"rank {R}; exact identity errors over Q: {errors}")


def proportional_q(u, v):
    lam = None
    for a, b in zip(u, v):
        if (a == 0) != (b == 0):
            return False
        if a:
            r = a / b
            if lam is None:
                lam = r
            elif r != lam:
                return False
    return lam is not None


def mod3(u):
    return tuple(x.numerator * pow(x.denominator, -1, 3) % 3 for x in u)


def proportional_3(u, v):
    a, b = mod3(u), mod3(v)
    if not any(a) or not any(b):
        return False
    return a == b or a == tuple((-x) % 3 for x in b)


slots = (U, V, W)
pairs = R * (R - 1) // 2 * 3
q = sum(proportional_q(slots[s][i], slots[s][j]) for i in range(R) for j in range(i + 1, R) for s in range(3))
g3 = sum(proportional_3(slots[s][i], slots[s][j]) for i in range(R) for j in range(i + 1, R) for s in range(3))
zero3 = sum(not any(mod3(slots[s][t])) for t in range(R) for s in range(3))
print(f"(term pair, slot) combinations checked: {pairs}")
print(f"proportional factor pairs over Q:     {q}")
print(f"proportional factor pairs over GF(3): {g3}   (factors vanishing mod 3: {zero3})")
print("=> no flip is available from this scheme over Q or GF(3)" if q == 0 and g3 == 0 else "=> flips exist")
