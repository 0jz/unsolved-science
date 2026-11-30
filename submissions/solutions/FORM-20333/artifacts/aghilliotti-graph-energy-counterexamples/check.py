"""Exact certificate for the 34-vertex counterexample to Conjecture 5.13."""

from fractions import Fraction

DENOMINATOR = 10**6
U = (1, 0, -17, 0, 103, 0, -263, 0, 246, 0, -16)
V = (1, 0, -23, 0, 215, 0, -1051, 0, 2878, 0, -4378, 0, 3406, 0,
     -1080, 0, 64)
U_INTERVALS = (264878, 1524098, 1695123, 2316100, 2523727)
V_INTERVALS = (275006, 784929, 1239163, 1494186, 1700539, 2097760,
               2289920, 2450299)


def adjacency(counts):
    edges = [(0, 1), (1, 2), (2, 3)]
    next_vertex = 4
    for hub, count in enumerate(counts):
        for _ in range(count):
            edges.append((hub, next_vertex))
            for i in range(6):
                edges.append((next_vertex + i, next_vertex + (i + 1) % 6))
            next_vertex += 6

    assert len({frozenset(edge) for edge in edges}) == len(edges)
    assert all(u != v for u, v in edges)
    neighbors = [[] for _ in range(next_vertex)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)

    colors = {0: 0}
    queue = [0]
    for u in queue:
        for v in neighbors[u]:
            if v not in colors:
                queue.append(v)
                colors[v] = 1 - colors[u]
            assert colors[u] != colors[v]
    assert len(colors) == len(neighbors) == 34
    cycle_rank = len(edges) - len(neighbors) + 1
    assert cycle_rank == 5 and len(neighbors) == 6 * cycle_rank + 4
    return neighbors


def characteristic_polynomial(neighbors):
    """Coefficients in descending order by Faddeev–LeVerrier."""
    n = len(neighbors)
    matrix = [[int(i == j) for j in range(n)] for i in range(n)]
    coefficients = [1]
    for step in range(1, n + 1):
        matrix = [
            [sum(matrix[k][j] for k in adjacent) for j in range(n)]
            for adjacent in neighbors
        ]
        trace = sum(row[i] for i, row in enumerate(matrix))
        coefficient, remainder = divmod(-trace, step)
        assert remainder == 0
        coefficients.append(coefficient)
        for i, row in enumerate(matrix):
            row[i] += coefficient
    assert all(coefficient == 0 for row in matrix for coefficient in row)
    return tuple(coefficients)


def multiply(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return tuple(coefficients)


def evaluate(poly, x):
    value = 0
    for coefficient in poly:
        value = value * x + coefficient
    return value


def energy_bounds(counts, residual, intervals, multiplicity_one, multiplicity_two):
    claimed = residual
    for _ in range(multiplicity_one):
        claimed = multiply(claimed, (1, 0, -1))
    for _ in range(multiplicity_two):
        claimed = multiply(claimed, (1, 0, -4))
    assert characteristic_polynomial(adjacency(counts)) == claimed

    assert all(coefficient == 0 for coefficient in residual[1::2])
    assert 2 * len(intervals) == len(residual) - 1
    assert intervals[0] > 0
    assert all(a + 1 <= b for a, b in zip(intervals, intervals[1:]))
    for left in intervals:
        a = Fraction(left, DENOMINATOR)
        b = Fraction(left + 1, DENOMINATOR)
        assert evaluate(residual, a) * evaluate(residual, b) < 0

    integer_energy = 2 * (multiplicity_one + 2 * multiplicity_two)
    lower = Fraction(integer_energy) + Fraction(2 * sum(intervals), DENOMINATOR)
    upper = lower + Fraction(2 * len(intervals), DENOMINATOR)
    return lower, upper


def main():
    predicted = energy_bounds((3, 0, 0, 2), U, U_INTERVALS, 9, 3)
    counterexample = energy_bounds((2, 1, 0, 2), V, V_INTERVALS, 7, 2)
    assert predicted[1] < counterexample[0]
    base_order_margin = 16 - Fraction(12, 16) - Fraction(91, 6)
    any_order_margin = 20 - Fraction(12, 20) - Fraction(56, 3)
    assert base_order_margin == Fraction(1, 12) > 0
    assert any_order_margin == Fraction(11, 15) > 0
    for label, interval in (("Conjectured graph", predicted),
                            ("Counterexample", counterexample)):
        scaled = [bound * DENOMINATOR for bound in interval]
        assert all(bound.denominator == 1 for bound in scaled)
        print(f"{label}: ({scaled[0]}/{DENOMINATOR}, {scaled[1]}/{DENOMINATOR})")
    print(f"Certified energy gap greater than {counterexample[0] - predicted[1]}.")


if __name__ == "__main__":
    main()
