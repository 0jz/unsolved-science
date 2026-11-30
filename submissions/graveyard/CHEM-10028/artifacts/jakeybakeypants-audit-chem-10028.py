# CHEM-10028 toy model: Hueckel pi-gap of linear carbon chains (carbyne).
# Open chain of N sp carbons, one pi orbital per atom per pi system, hopping beta alternating
# (b1,b2). Uniform b1=b2 = cumulene-like; b1!=b2 = polyyne-like (bond alternation).
# Eigenvalues of the tridiagonal matrix by bisection (Sturm count), stdlib only.
import math

def count_below(d, e, x):
    # number of eigenvalues < x for zero-diagonal tridiagonal with off-diagonals e
    c, q = 0, 1.0
    for i in range(len(d)):
        q = (d[i] - x) - (e[i - 1] ** 2 / q if i else 0.0)
        if q == 0.0:
            q = 1e-300
        if q < 0:
            c += 1
    return c

def eig(n, k, b1, b2):
    d = [0.0] * n
    e = [b1 if i % 2 == 0 else b2 for i in range(n - 1)]
    lo, hi = -2 * max(b1, b2) - 1, 2 * max(b1, b2) + 1
    for _ in range(100):
        mid = (lo + hi) / 2
        if count_below(d, e, mid) > k:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2

def gap(n, b1, b2):
    # n even; n/2 filled levels; eigenvalues ascending index k (0-based)
    return eig(n, n // 2, b1, b2) - eig(n, n // 2 - 1, b1, b2)

print("N, gap_uniform(|beta|), N*gap_uniform, gap_alternating(1.1/0.9)")
for n in (6, 10, 20, 40, 80, 160):
    gu = gap(n, 1.0, 1.0)
    ga = gap(n, 1.1, 0.9)
    print(f"{n:4d} {gu:.5f} {n*gu:.4f} {ga:.5f}")
