#!/usr/bin/env python3
"""Exact verification of the Problem 3c witness A_(12,7,1/20)."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

N = 12
T = Q(1, 20)
A_BANDS = {
    -1: Q(1),
    0: Q(1),
    8: -(1 - T),
    9: -(1 - T)**2,
    10: T * (1 - T)**2,
    11: -T**2 * (1 - T)**2,
}
A = [[A_BANDS.get(j - i, Q(0)) for j in range(N)] for i in range(N)]

# Disks for the eigenvalues λ, all with radius 100 / 10^9.
SCALE = 10**9
RADIUS = Q(100, SCALE)
UPPER_CENTERS = (
    (202700545, 783554293),
    (1016464686, 22922367),
    (869312296, 1168045873),
    (1642771780, 1019121309),
    (2149786478, 401441672),
)
CENTERS = ((1024, 0), (237927408, 0)) + tuple(
    (a, sign * b) for a, b in UPPER_CENTERS for sign in (1, -1)
)


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def determinant(matrix):
    """Gaussian elimination over Q, including row swaps and empty matrices."""
    rows = [row[:] for row in matrix]
    det = Q(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            det = -det
        pivot_value = rows[j][j]
        det *= pivot_value
        for i in range(j + 1, len(rows)):
            if rows[i][j]:
                factor = rows[i][j] / pivot_value
                for k in range(j + 1, len(rows)):
                    rows[i][k] -= factor * rows[j][k]
    return det


def positions(mask):
    return [i for i in range(N) if mask & (1 << i)]


def subsets(mask):
    yield mask
    subset = mask
    while subset:
        subset = (subset - 1) & mask
        yield subset


def principal_minors():
    minors = []
    for mask in range(1 << N):
        idx = positions(mask)
        det = determinant([[A[i][j] for j in idx] for i in idx])
        windows = sum(
            (mask & (511 << start)) == (511 << start)
            for start in range(N - 8)
        )
        require(det == T**windows and det > 0, f"principal minor {idx}")
        minors.append(det)
    return minors


def check_gkk(minors):
    # Desnanot–Jacobi identifies this difference with the signed-transpose
    # product of the two almost-principal minors, with combined sign +1.
    count = 0
    for i, j in combinations(range(N), 2):
        u, v = 1 << i, 1 << j
        for s in subsets(((1 << N) - 1) ^ u ^ v):
            require(
                minors[s | u] * minors[s | v] >= minors[s] * minors[s | u | v],
                f"almost-principal product at {(s, i, j)}",
            )
            count += 1
    return count


def interval_polynomial(length, minors):
    """Ascending coefficients of det(A_[1:length] - (1-x) I)."""
    coefs = [Q(0)] * (length + 1)
    for s in subsets((1 << length) - 1):
        power = length - bin(s).count("1")
        for k in range(power + 1):
            coefs[k] += minors[s] * comb(power, k) * (-1)**(power - k)
    return coefs


def evaluate_shift(poly, center):
    return [
        sum(poly[j] * comb(j, k) * center**(j - k)
            for j in range(k, len(poly)))
        for k in range(len(poly))
    ]


def check_tau(polys):
    intervals = []
    for m in range(1, 9):
        require(polys[m] == [Q(0)] * m + [Q(1)], f"length {m} polynomial")
    for m in range(9, N + 1):
        lower = Q(1, 10**(m - 6))
        upper = 10 * lower
        shifted = evaluate_shift(polys[m], 1 - upper)
        require(shifted[0] < 0, f"length {m} upper endpoint sign")
        require(all(c > 0 for c in shifted[1:]), f"length {m} monotonicity")
        require(
            sum(c * (upper - lower)**k for k, c in enumerate(shifted)) > 0,
            f"length {m} lower endpoint sign",
        )
        intervals.append((m, lower, upper))
    require(all(v[2] <= u[1] for u, v in zip(intervals, intervals[1:])),
            "real-eigenvalue intervals out of order")
    return intervals


def gaussian_eval(poly, z):
    """Evaluate an ascending polynomial at a Gaussian rational."""
    x, y = z
    re = im = Q(0)
    for c in reversed(poly):
        re, im = re*x - im*y + c, re*y + im*x
    return re, im


def norm_sq(z):
    return z[0]**2 + z[1]**2


def check_spectrum(poly):
    # The polynomial is in x=1-λ. An x-disk maps isometrically to a λ-disk.
    derivative = [i * poly[i] for i in range(1, len(poly))]
    disks = [(Q(a, SCALE), Q(b, SCALE)) for a, b in CENTERS]
    require(len(disks) == len(poly) - 1 == N and poly[-1] == 1, "degree")
    for a, b in disks:
        point = (1 - a, -b)
        value = gaussian_eval(poly, point)
        slope = gaussian_eval(derivative, point)
        require(SCALE**2 * norm_sq(value) < norm_sq(slope),
                f"root disk at {(a, b)}")
        require(a > RADIUS, f"disk reaches the imaginary axis at {(a, b)}")
    for (a, b), (c, d) in combinations(disks, 2):
        require((a - c)**2 + (b - d)**2 > (2 * RADIUS)**2, "overlapping disks")
    a, b = (Q(value, SCALE) for value in UPPER_CENTERS[0])
    require(4 * (b - RADIUS) > 15 * (a + RADIUS), "sector slope")
    # 2+√3 < 15/4, and the least real eigenvalue is positive by check_tau.
    require(Q(7, 4)**2 > 3, "bound on √3")


def main():
    minors = principal_minors()
    print(f"P-matrix: all {len(minors)} principal minors positive (empty included)")
    print(f"GKK: {check_gkk(minors)} almost-principal products nonnegative")
    polys = [interval_polynomial(m, minors) for m in range(N + 1)]
    expected = [
        Q(361, 160000), Q(361, 4000), Q(1083, 400), -Q(19, 5),
        *([Q(0)] * 8), Q(1),
    ]
    require(polys[N] == expected, "full characteristic polynomial in x=1-λ")
    windows = check_tau(polys)
    print("Tau: interval blocks of order 1–8 have least real eigenvalue 1")
    for m, lo, hi in windows:
        print(f"Tau: block order {m} has least real eigenvalue in ({lo}, {hi})")
    check_spectrum(polys[N])
    print("Stability: 12 distinct root disks entirely in Re(λ) > 0")
    print("Sector: one root has Im(λ) / Re(λ) > 15/4 > cot(π/12)")
    print("PASS: Problem 3c counterexample for all four listed classes at n=12")


if __name__ == "__main__":
    main()
