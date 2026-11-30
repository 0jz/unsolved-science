"""Check all nine-type rows, two interior equilibria, and their tangent stability."""
from fractions import Fraction as F
from itertools import product

TYPES = range(9)
NOISE = F(2, 17)


def group_weights(i, j):
    u, v = sorted((i // 3, j // 3))
    if u == v == 2:
        base = (F(1, 2), F(1, 2), 0)
    else:
        selected = 2 if (u, v) == (0, 1) else u
        base = [int(k == selected) for k in range(3)]
    return [(1 - NOISE) * weight + NOISE / 3 for weight in base]


def row(i, j):
    weights = group_weights(i, j)
    return tuple(0 if k in (i, j) else weights[k // 3] /
                 (3 - len({p for p in (i, j) if p // 3 == k // 3})) for k in TYPES)


tensor = {(i, j): row(i, j) for i, j in product(TYPES, repeat=2)}
for (i, j), r in tensor.items():
    assert sum(r) == 1 and r == tensor[j, i]
    assert all((value == 0 if k in (i, j) else value > 0) for k, value in enumerate(r))


def bilinear(x, y):
    return [sum(x[i] * y[j] * tensor[i, j][k] for i, j in tensor) for k in TYPES]


def lift(groups):
    return [F(groups[k // 3], 3) for k in TYPES]


for sign in (1, -1):
    c, d = F(2, 15), sign * F(11, 15)
    state = lift(((1-c+d)/2, (1-c-d)/2, c))
    assert min(state) > 0 and sum(state) == 1 and bilinear(state, state) == state

    def derivative(direction):
        return [2*t for t in bilinear(state, direction)]

    # Six independent zero-sum within-block directions.
    for group in range(3):
        for second in (1, 2):
            direction = [0]*9
            direction[3*group], direction[3*group + second] = 1, -1
            result = derivative(direction)
            eigenvalue = result[3*group]
            assert -1 < eigenvalue <= 0
            assert result == [eigenvalue*v for v in direction]

    # Two remaining directions vary group masses while holding within-group equality.
    basis = (lift((F(-1, 2), F(-1, 2), 1)), lift((F(1, 2), F(-1, 2), 0)))
    columns = []
    for direction in basis:
        result = derivative(direction)
        dc, dd = sum(result[6:9]), sum(result[:3])-sum(result[3:6])
        assert result == [dc*u+dd*v for u, v in zip(*basis)]
        columns.append((dc, dd))
    (a, b), (u, v) = columns
    trace, determinant = a+v, a*v-b*u
    assert trace == 2*NOISE and determinant == -10*NOISE*(1-NOISE)/3
    assert 1-trace+determinant > 0 and 1+trace+determinant > 0 and 1-determinant > 0

print("81 stochastic rows / 729 entries, two rational interior fixed points, and both full tangent stability tests passed.")
