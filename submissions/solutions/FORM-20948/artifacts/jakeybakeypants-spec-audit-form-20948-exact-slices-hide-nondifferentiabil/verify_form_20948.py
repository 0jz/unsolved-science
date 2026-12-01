from fractions import Fraction as Q
from itertools import product


def full_norm(x):
    return sum(map(abs, x), Q(0))


def projected_norm(x):
    return full_norm(x[:-1])


def slopes(f, x, v, h):
    plus = tuple(a + h * b for a, b in zip(x, v))
    minus = tuple(a - h * b for a, b in zip(x, v))
    base = f(x)
    return (f(plus) - base) / h, (base - f(minus)) / h


def main():
    # The last entry represents one coordinate outside the tested slice.
    n = 5
    zero = Q(0)
    one = Q(1)
    h = Q(1, 8)
    eps = Q(1, 16)
    basis = [tuple(Q(i == j) for i in range(n + 1)) for j in range(n + 1)]
    tested = 0
    max_slice_gap = zero
    max_move = zero
    min_hidden_gap = None
    for anchor in product((Q(-1), zero, one), repeat=n):
        x = tuple(a if a else eps for a in anchor) + (zero,)
        max_move = max(max_move, full_norm(tuple(a - b for a, b in zip(x, anchor + (zero,)))))
        # Each basis probe stays in a fixed sign cell on the tested slice.
        for j, v in enumerate(basis[:-1]):
            step = min(h, abs(x[j]) / 2)
            a = slopes(projected_norm, x, v, step)
            b = slopes(full_norm, x, v, step)
            expected = one if x[j] > 0 else -one
            assert a == b == (expected, expected)
            max_slice_gap = max(max_slice_gap, abs(a[0] - b[0]), abs(a[1] - b[1]))
            tested += 1
        hidden = basis[-1]
        a = slopes(projected_norm, x, hidden, h)
        b = slopes(full_norm, x, hidden, h)
        assert a == (zero, zero) and b == (one, -one)
        gap = b[0] - b[1]
        min_hidden_gap = gap if min_hidden_gap is None else min(min_hidden_gap, gap)
    print(f'Exact slice probes: {tested}; maximum disagreement: {max_slice_gap}')
    print(f'Maximum L1 move from a grid anchor to a differentiable slice point: {max_move}')
    print(f'Off-slice right-minus-left slope gap: projected norm = 0; full norm = {min_hidden_gap} at every tested point')
    print('Ambient argument: on uncountable L1 every vector has countable support, so the full norm has an unused coordinate with slopes +1 and -1 at every point.')


if __name__ == '__main__':
    main()
