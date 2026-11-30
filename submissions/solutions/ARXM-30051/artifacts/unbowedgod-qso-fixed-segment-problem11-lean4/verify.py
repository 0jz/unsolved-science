"""Check the six-type counterexample using exact rational arithmetic."""

from fractions import Fraction
from itertools import product


BLOCKS = (tuple(range(3)), tuple(range(3, 6)))
TYPES = tuple(range(6))


def heredity_row(i: int, j: int) -> tuple[Fraction, ...]:
    first = BLOCKS[i // 3]
    second = BLOCKS[j // 3]
    if first != second:
        children = (first[(i + 1) % 3], second[(j + 1) % 3])
    elif i == j:
        children = (first[(i + 1) % 3],)
    else:
        children = tuple(k for k in first if k not in (i, j))
    return tuple(Fraction(children.count(k), len(children)) for k in TYPES)


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def main() -> None:
    ordered_pairs = tuple(product(TYPES, repeat=2))
    coeff = {(i, j): heredity_row(i, j) for i, j in ordered_pairs}
    for i, j in ordered_pairs:
        row = coeff[i, j]
        check(all(p >= 0 for p in row), f"negative coefficient at {(i, j)}")
        check(sum(row) == 1, f"row sum at {(i, j)}")
        check(row == coeff[j, i], f"parent symmetry at {(i, j)}")
        check(row[i] == row[j] == 0, f"parent appears as child at {(i, j)}")

    left = tuple(Fraction(k in BLOCKS[0], 3) for k in TYPES)
    right = tuple(Fraction(k in BLOCKS[1], 3) for k in TYPES)
    for endpoint in (left, right):
        check(sum(endpoint) == 1 and min(endpoint) >= 0, "endpoint outside simplex")
    delta = tuple(a - b for a, b in zip(left, right, strict=True))
    check(delta[0] == Fraction(1, 3), "fixed segment is not injectively parametrized")

    # Compare the constant, linear and quadratic coefficients for x(t)=right+t*delta.
    def bilinear(x: tuple[Fraction, ...], y: tuple[Fraction, ...], k: int) -> Fraction:
        return sum(coeff[i, j][k] * x[i] * y[j] for i, j in ordered_pairs)

    for k in TYPES:
        check(bilinear(right, right, k) == right[k], f"constant term at {k}")
        check(
            bilinear(delta, right, k) + bilinear(right, delta, k) == delta[k],
            f"linear term at {k}",
        )
        check(bilinear(delta, delta, k) == 0, f"quadratic term at {k}")

    print("PASS: 36 symmetric normalized rows, with zero weight on both parents.")
    print("PASS: all 6 coordinate polynomials fix the segment exactly.")
    print("PASS: the simplex segment is injective and has distinct fixed states.")


if __name__ == "__main__":
    main()
