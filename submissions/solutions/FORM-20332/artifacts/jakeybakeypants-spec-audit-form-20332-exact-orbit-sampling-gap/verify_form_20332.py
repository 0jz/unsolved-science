from fractions import Fraction as Q


def zero_map(x):
    return Q(0)


def hidden_cycle_map(queries):
    gap = min((abs(x) for x in queries if x), default=Q(1))
    r = gap / 4
    knots = [(-Q(1), Q(0)), (-2*r, Q(0)), (-r, r),
             (Q(0), Q(0)), (r, -r), (2*r, Q(0)), (Q(1), Q(0))]
    assert all(x < u for (x, y), (u, v) in zip(knots, knots[1:]))
    assert all(-1 <= y <= 1 for x, y in knots)
    assert all(x*y <= 0 for x, y in knots)
    # Zero is a knot, so interpolation keeps opposite signs on each side.
    # Hence zero is the unique fixed point.
    max_slope = max(abs((v-y)/(u-x)) for (x, y), (u, v) in zip(knots, knots[1:]))
    assert max_slope == 1

    def mapped(x):
        for (a, b), (c, d) in zip(knots, knots[1:]):
            if a <= x <= c:
                return b + (d-b)*(x-a)/(c-a)
        raise ValueError('outside the domain')

    return mapped, r, max_slope


def orbit(f, start, steps):
    values = [start]
    for _ in range(steps):
        values.append(f(values[-1]))
    return values


def main():
    queries = [Q(i, 128) for i in range(-128, 129)]
    mapped, r, max_slope = hidden_cycle_map(queries)
    steps = 32
    for x in queries:
        assert orbit(zero_map, x, steps) == orbit(mapped, x, steps)
    assert mapped(0) == zero_map(0) == 0
    assert orbit(mapped, r, 8) == [r, -r]*4 + [r]
    print(f'Exact orbit-transition comparisons: {len(queries)*steps}; mismatches: 0')
    print(f'Both maps are 1-Lipschitz with unique fixed point 0; hidden map maximum absolute slope: {max_slope}')
    print('Zero map reaches its fixed point in one step from every start.')
    print(f'Hidden map has a period-two orbit: {r}, {-r}; exact separation: {2*r}')


if __name__ == '__main__':
    main()
