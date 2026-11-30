#!/usr/bin/env python3
"""Exact verification for FORM-20558 (Yuan--He--You, LAA 484 (2015) 1--12;
arXiv:1408.3457), Question 4.2 on j-primitive degrees of nonnegative tensors.

Definitions (paper, Section 2), for a nonnegative order-3 dimension-n tensor A:

    S_1(A,j)     = { u : a[u][j][j] > 0 }
    S_{k+1}(A,j) = { u : exists i2,i3 in S_k(A,j) with a[u][i2][i3] > 0 }
    gamma_j(A)   = least k with S_k(A,j) = [n]        (undefined otherwise)
    A primitive  <=> some r has M(A^r) > 0  <=>  all gamma_j exist.

Question 4.2 asks whether {gamma_1,...,gamma_n} is always an integer interval
[a,b].  This script checks, with exact integer arithmetic:

  (A) n=4: an explicit 7-entry tensor with (gamma_1,gamma_2,gamma_3,gamma_4)
      = (6,5,3,6), i.e. degree set {3,5,6}, which is not an interval.
      The degrees are recomputed twice: from the S_k recurrence, and from the
      paper's Definition 2.2 via exact integer matrices M(A^k) (no OR shortcut).
  (B) n=5..8: twin padding keeps the degree set equal to {3,5,6}, so there are
      counterexamples in every dimension >= 4.
  (C) n=3: an extremal tensor for r(3,3): non-primitive, 1-primitive, gamma_1=4.
  (D) --exhaustive: compiles enum3.c and reproduces the two finite sweeps
      (all 2^27 order-3 dimension-3 patterns: no interval violation;
       all 83,278,000 order-3 dimension-4 tensors with <= 6 nonzeros: none).

Run:  python3 verify.py            # fast, sections A-C
      python3 verify.py --exhaustive
"""
from __future__ import annotations

import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FAIL = []


def check(cond, msg):
    if cond:
        print("PASS", msg)
    else:
        print("FAIL", msg)
        FAIL.append(msg)


def tensor(n, entries):
    A = [[[0] * n for _ in range(n)] for _ in range(n)]
    for (u, i, j) in entries:
        A[u][i][j] = 1
    return A


def s_chain(n, entries, j, kmax=64):
    """Return (gamma_j or None, list of S_k sets) using the S_k recurrence."""
    A = tensor(n, entries)
    pairs = []
    for u in range(n):
        m = 0
        for i2 in range(n):
            for i3 in range(n):
                if A[u][i2][i3]:
                    m |= 1 << (i2 * n + i3)
        pairs.append(m)
    S = {u for u in range(n) if A[u][j][j]}
    chain = [sorted(S)]
    seen = {frozenset(S)}
    if len(S) == n:
        return 1, chain
    for k in range(2, kmax + 1):
        if not S:
            return None, chain
        q = 0
        for i2 in S:
            for i3 in S:
                q |= 1 << (i2 * n + i3)
        S = {u for u in range(n) if pairs[u] & q}
        chain.append(sorted(S))
        if len(S) == n:
            return k, chain
        fs = frozenset(S)
        if fs in seen:
            return None, chain  # a repeat can never reach [n]
        seen.add(fs)
    return None, chain


def gammas(n, entries):
    return [s_chain(n, entries, j)[0] for j in range(n)]


def is_interval(g):
    if any(x is None for x in g):
        return None
    vals = sorted(set(g))
    return vals == list(range(vals[0], vals[-1] + 1))


def exact_M(n, entries, kmax):
    """Exact integer M(A^k), k=1..kmax, by the paper's recursion
       M(A^{k+1})[u][j] = sum_{i2,i3} a[u][i2][i3] M(A^k)[i2][j] M(A^k)[i3][j]."""
    A = tensor(n, entries)
    M = [[A[u][j][j] for j in range(n)] for u in range(n)]
    out = [M]
    for _ in range(2, kmax + 1):
        Mn = [[0] * n for _ in range(n)]
        for u in range(n):
            for j in range(n):
                s = 0
                for i2 in range(n):
                    for i3 in range(n):
                        if A[u][i2][i3]:
                            s += M[i2][j] * M[i3][j]
                Mn[u][j] = s
        M = Mn
        out.append(M)
    return out


def gammas_from_M(n, entries, kmax=12):
    hist = exact_M(n, entries, kmax)
    g = []
    for j in range(n):
        g.append(next((k for k, Mk in enumerate(hist, start=1)
                       if all(Mk[u][j] > 0 for u in range(n))), None))
    return g, hist


def twin(entries, c, n):
    """Dimension n+1, new vertex n is a twin of vertex c: every entry is copied
       with any occurrence of c replaced by n (all eight combinations)."""
    new = set(entries)
    for (u, i, j) in entries:
        base = [u, i, j]
        for mask in itertools.product([0, 1], repeat=3):
            e = tuple((n if (mask[t] and base[t] == c) else base[t]) for t in range(3))
            new.add(e)
    return sorted(new)


# ---------------------------------------------------------------- (A) n = 4
W4 = [(0, 1, 1), (1, 0, 0), (1, 3, 3), (2, 2, 2), (2, 3, 0), (3, 1, 1), (3, 2, 2)]

print("== (A) order-3 dimension-4 witness: 7 nonzero entries ==")
g4 = gammas(4, W4)
print("   gamma_j from S_k recurrence:", g4)
check(g4 == [6, 5, 3, 6], "gamma = (6,5,3,6)")
check(sorted(set(g4)) == [3, 5, 6], "degree set is {3,5,6}")
check(is_interval(g4) is False, "degree set is not an integer interval")

g4M, hist4 = gammas_from_M(4, W4, 12)
print("   gamma_j from exact integer M(A^k):", g4M)
check(g4M == g4, "the two independent computations agree")
check(all(x > 0 for row in hist4[5] for x in row), "M(A^6) > 0, so A is primitive")
check(any(hist4[4][u][0] == 0 for u in range(4)), "M(A^5) column 1 has a zero (gamma_1 = 6)")

# ---------------------------------------------------------------- (B) padding
print("\n== (B) twin padding: counterexamples for every n >= 4 ==")
entries = list(W4)
n = 4
for nxt in range(5, 9):
    entries = twin(entries, 1, n)
    g = gammas(nxt, entries)
    print("   n=%d: gamma=%s set=%s nonzeros=%d" % (nxt, g, sorted(set(g)), len(entries)))
    check(sorted(set(g)) == [3, 5, 6], "n=%d keeps the degree set {3,5,6}" % nxt)
    n = nxt

# ---------------------------------------------------------------- (C) r(3,3)
print("\n== (C) an extremal tensor for r(3,3) ==")
R33 = [(0, 0, 1), (0, 2, 2), (1, 2, 2), (2, 0, 0)]
g33 = gammas(3, R33)
print("   gamma_j:", g33)
check(g33[0] == 4, "gamma_1 = 4")
check(g33[1] is None, "A is not 2-primitive, hence not primitive")
hist = exact_M(3, R33, 12)
check(all(hist[k][u][1] == 0 for k in range(12) for u in range(3)),
      "column 2 of M(A^k) is zero for k <= 12 (consistent with non-primitivity)")
check(hist[3][0][0] > 0, "M(A^4) column 1 is positive, so gamma_1 = 4")

# ---------------------------------------------------------------- (D) sweeps
print("\n== (D) exhaustive sweeps ==")
if "--exhaustive" in sys.argv:
    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    if not cc:
        print("   SKIP: no C compiler found")
    else:
        with tempfile.TemporaryDirectory() as td:
            for src in ("enum3.c", "min6.c"):
                exe = os.path.join(td, src[:-2])
                subprocess.run([cc, "-O3", "-o", exe, os.path.join(HERE, src)], check=True)
                out = subprocess.run([exe], capture_output=True, text=True, check=True).stdout
                print("   %s output:\n%s" % (src, out.strip()))
                if src == "enum3.c":
                    check("with_gap=0" in out and "primitive=47792128" in out,
                          "enum3: 0 non-interval degree sets among all 2^27 n=3 patterns")
                    check("r(3,3)=4" in out and "R_1(3,3)={1,2,3,4,}" in out,
                          "enum3: r(3,3)=4 and R_1(3,3)={1,2,3,4}")
                else:
                    check("gap examples=0" in out, "min6: no counterexample with <= 6 nonzeros")
else:
    print("   (skipped; run with --exhaustive to compile and rerun enum3.c and min6.c)")

print("\nRESULT:", "ALL CHECKS PASSED" if not FAIL else "%d FAILURE(S)" % len(FAIL))
sys.exit(0 if not FAIL else 1)
