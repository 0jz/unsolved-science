"""Exact finite certificate for a 20-run response surface in a four-dimensional ball."""

import json
from fractions import Fraction as F
from itertools import combinations, permutations, product

# Multiply by 10^-4 for physical coordinates. The experiment radius is 1.5.
A, B, R = 8660, 12247, 15000
DESIGN = [
    (-A, -B, 0, 0), (0, 0, -B, -A), (A, 0, 0, B), (-A, A, 0, -A),
    (B, 0, A, 0), (-B, 0, A, 0), (0, A, B, 0), (B, 0, -A, 0),
    (0, A, -B, 0), (0, 0, B, -A), (0, B, 0, A), (0, -A, A, A),
    (A, -B, 0, 0), (0, -A, -A, A), (-B, 0, -A, 0), (0, -A, 0, -B),
    (A, A, 0, -A), (-A, 0, 0, B), (0, 0, 0, 0), (0, 0, 0, 0),
]
PAIRS = tuple(combinations(range(4), 2))


def model_row(x, cubics=False):
    row = [1, *x, *(v*v for v in x), *(x[i]*x[j] for i, j in PAIRS)]
    if cubics:
        row.extend(v**3 for v in x)
    return row


def gram_inverse(rows):
    """Rational Gauss-Jordan. Every SPD leading pivot is positive."""
    p = len(rows[0])
    columns = list(zip(*rows))
    augmented = [
        [F(sum(a*b for a,b in zip(u,v))) for v in columns]
        + [F(i == j) for j in range(p)] for i,u in enumerate(columns)
    ]
    for col in range(p):
        pivot = augmented[col][col]
        assert pivot > 0, "Design matrix must have full column rank"
        pivot_row = [z/pivot for z in augmented[col]]
        augmented[col] = pivot_row
        for i, row in enumerate(augmented):
            if i != col and row[col]:
                factor = row[col]
                augmented[i] = [u - factor*v for u,v in zip(row,pivot_row)]
    return [r[p:] for r in augmented]


def integrated_variance(matrix):
    # Trace of inverse Gram times the moment matrix for the uniform unit 4-ball.
    result = matrix[0][0]
    result += sum(matrix[j][j] for j in range(1, 5)) / 6
    result += sum(matrix[0][j] for j in range(5, 9)) / 3
    result += sum(matrix[j][j] for j in range(5, 9)) / 16
    result += sum(matrix[5+i][5+j] for i, j in PAIRS) / 24
    return result + sum(matrix[j][j] for j in range(9, 15)) / 48


def verify_orbits():
    # Unit coordinate squares have numerators 0, 1 or 2 and denominator 3.
    # Signs are independent across the two or three nonzero coordinates.
    squared = []
    for pattern, repetitions in [((2, 1, 0, 0), 2), ((1, 1, 1, 0), 1)]:
        for perm in sorted(set(permutations(pattern))):
            for _ in product((-1, 1), repeat=sum(z > 0 for z in perm)):
                squared.extend([tuple(F(z, 3) for z in perm)] * repetitions)
    assert len(squared) == 128
    for j in range(4):
        assert sum(x[j] for x in squared)/128 == F(1, 4)
        assert sum(x[j]**2 for x in squared)/128 == F(1, 8)
    for i, j in PAIRS:
        assert sum(x[i]*x[j] for x in squared)/128 == F(1, 24)


def main():
    verify_orbits()
    assert len(DESIGN) == 20 and len(set(DESIGN)) == 19
    assert DESIGN.count((0,)*4) == 2
    assert all(set(c) == {-B, -A, 0, A, B} for c in zip(*DESIGN))
    assert all(sum(z*z for z in r) <= R*R for r in DESIGN)
    normalized = [tuple(F(z,R) for z in row) for row in DESIGN]
    matrix = gram_inverse([model_row(x) for x in normalized])
    gram_inverse([model_row(x, cubics=True) for x in normalized])
    value = integrated_variance(matrix)
    # x_physical = (3/2) u, so Var(beta_physical,jj)/sigma^2 rescales by (2/3)^4.
    curvature_variances = [matrix[j][j]*F(2, 3)**4 for j in range(5, 9)]
    assert max(curvature_variances) < F(473,1000)**2
    # L=(47+2 sqrt(46))/120; use a rational lower enclosure of sqrt(46).
    root_lower = F(6782329, 1000000)
    assert root_lower**2 < 46
    lower = (47+2*root_lower)/120
    assert lower / value > F(9254334, 10000000)
    print(json.dumps({
        "asymptotic_family_boundary_block_size": 128, "runs": len(DESIGN), "centers": 2, "distinct_points": len(set(DESIGN)),
        "levels_per_factor": [len(set(c)) for c in zip(*DESIGN)],
        "quadratic_rank": 15, "quadratic_plus_four_pure_cubics_rank": 19,
        "quadratic_standard_error_in_physical_units": [float(z)**0.5 for z in curvature_variances],
        "integrated_variance_exact": str(value),
        "integrated_variance_decimal": float(value),
        "efficiency_lower_bound_rational": str(lower/value),
        "efficiency_lower_bound_decimal": float(lower/value)
    }, indent=2))


if __name__ == "__main__":
    main()
