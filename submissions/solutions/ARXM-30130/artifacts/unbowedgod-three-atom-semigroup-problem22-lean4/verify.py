#!/usr/bin/env python3
"""Check the projection and weighted row obstruction using exact rationals."""

from fractions import Fraction

INDICES = range(3)
IDENTITY = tuple(tuple(Fraction(i == j) for j in INDICES) for i in INDICES)
PROJECTION = tuple(tuple(Fraction(1, 3) for _ in INDICES) for _ in INDICES)


def multiply(left, right):
    return tuple(
        tuple(sum(left[i][k] * right[k][j] for k in INDICES) for j in INDICES)
        for i in INDICES
    )


def evolution(q):
    return tuple(
        tuple(IDENTITY[i][j] - (1 - q) * PROJECTION[i][j] for j in INDICES)
        for i in INDICES
    )


def check(condition, detail):
    if not condition:
        raise SystemExit(f"FAIL: {detail}")


def main():
    check(multiply(PROJECTION, PROJECTION) == PROJECTION, "projection identity")
    check(tuple(zip(*PROJECTION)) == PROJECTION, "self-adjointness")
    gram = tuple(tuple(a * b for b in (1, 1, 1)) for a in (1, 1, 1))
    check(
        tuple(tuple(3 * entry for entry in row) for row in PROJECTION) == gram,
        "Gram matrix of the sum functional divided by three",
    )
    print("PASS: exact symmetric positive-semidefinite projection certificate")

    # T(q) = I + (1-q)B.  The endpoint matrices identify its affine
    # coefficients.  For 0 <= q <= 1 the diagonal stays positive and
    # all off-diagonal entries are nonpositive.
    at_zero, at_one = evolution(Fraction(0)), evolution(Fraction(1))
    check(at_one == IDENTITY, "identity at q = 1")
    for i in INDICES:
        check(at_zero[i][i] > 0, "positive diagonal throughout [0,1]")
        check(all(at_zero[i][j] < 0 for j in INDICES if j != i), "off-diagonal signs")
        check(sum(map(abs, at_zero[i])) == Fraction(4, 3), "row bound at q = 0")
        check(sum(map(abs, at_one[i])) == 1, "row bound at q = 1")
        # At the signed corner substitute h_j=h_i+delta_j for both j != i.
        # Output coordinate i minus h_i has coefficients in
        # (h_i, delta_j, delta_k) proportional to 1-q.
        signs = tuple(1 if j == i else -1 for j in INDICES)
        gain = tuple(
            at_zero[i][j] * signs[j] - IDENTITY[i][j] for j in INDICES
        )
        coefficients = (sum(gain), *(gain[j] for j in INDICES if j != i))
        check(coefficients == (Fraction(1, 3),) * 3, "strict gain for every q < 1")

    for q in (Fraction(1, 10), Fraction(1, 2), Fraction(99, 100)):
        for r in (Fraction(1, 3), Fraction(7, 9)):
            check(multiply(evolution(q), evolution(r)) == evolution(q * r), "semigroup law")
        for g in ((1, 1, 1), (1, 5, 2), (11, 1, 2), (1, 2, 11)):
            h = tuple(Fraction(1, entry) for entry in g)
            i = min(INDICES, key=h.__getitem__)
            vector = tuple(h[j] if i == j else -h[j] for j in INDICES)
            output = sum(a * b for a, b in zip(evolution(q)[i], vector))
            check(max(abs(gj * vj) for gj, vj in zip(g, vector)) == 1, "unit input")
            check(g[i] * abs(output) > 1, "expanding coordinate")

    print("PASS: exact row-sum bound 4/3 and strict signed-corner gain for 0 <= q < 1")
    print("PASS: rational semigroup and weighted witness cross-checks")


if __name__ == "__main__":
    main()
