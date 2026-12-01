"""Exhaustive identity-test and extremizer check over F_5."""

from itertools import combinations, product

FIELD = range(5)
GRID = tuple(product(FIELD, repeat=2))
HITTING_SET = ((0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1))


def value(poly, x, y):
    a, b, c, d, e, f = poly
    return (a + b*x + c*y + d*x*x + e*x*y + f*y*y) % 5


def parallel_line_products():
    result = set()
    # Each direction occurs once in the normalized linear forms y-m*x and x.
    for u, v in [(-m, 1) for m in FIELD] + [(1, 0)]:
        for h, k in combinations(FIELD, 2):
            coeffs = (h*k, -u*(h+k), -v*(h+k), u*u, 2*u*v, v*v)
            for scalar in range(1, 5):
                result.add(tuple(scalar * a % 5 for a in coeffs))
    return result


def main():
    peak, extremizers, tested = -1, set(), 0
    for poly in product(FIELD, repeat=6):
        if not any(poly):
            continue
        tested += 1
        assert any(value(poly, x, y) for x, y in HITTING_SET)
        zeros = sum(value(poly, x, y) == 0 for x, y in GRID)
        if zeros > peak:
            peak, extremizers = zeros, {poly}
        elif zeros == peak:
            extremizers.add(poly)
    assert tested == 15_624 and peak == 10
    assert len(extremizers) == 240 and extremizers == parallel_line_products()
    print(f"{tested} nonzero polynomials hit by six points; maximum {peak} zeros.")
    print(f"All {len(extremizers)} extremizers match the parallel-line products.")


if __name__ == "__main__":
    main()
