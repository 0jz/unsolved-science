from fractions import Fraction as Q

n = 1024
p = Q(2 * n + 1, 2)
right = Q(n + 1)
knots = (Q(0), Q(n), p, right)

# Each piece is represented by its exact slope and intercept.
common = ((Q(1), Q(1)), (Q(-1), Q(2 * n + 1)))
good = common + ((Q(0), p),)
bad = common + ((Q(-1), Q(2 * n + 1)),)


def certify(pieces):
    roots = set()
    for i, (a, b) in enumerate(pieces):
        lo, hi = knots[i], knots[i + 1]
        assert abs(a) <= 1
        assert 0 <= a * lo + b <= right
        assert 0 <= a * hi + b <= right
        if i:
            prev_a, prev_b = pieces[i - 1]
            assert prev_a * lo + prev_b == a * lo + b
        if a == 1:
            assert b != 0
        else:
            root = b / (1 - a)
            if lo <= root <= hi:
                roots.add(root)
    assert roots == {p}


def step(pieces, x):
    for hi, (a, b) in zip(knots[1:], pieces):
        if x <= hi:
            return a * x + b
    raise ValueError('Input outside interval')


def trace(pieces, count):
    values = [Q(0)]
    for _ in range(count):
        values.append(step(pieces, values[-1]))
    return values


certify(good)
certify(bad)
a = trace(good, n + 1)
b = trace(bad, n + 1)
assert a == b == [Q(i) for i in range(n + 2)]
assert step(good, a[-1]) == step(good, p) == p
assert step(bad, right) == n and step(bad, Q(n)) == right
assert right - p == p - n == Q(1, 2)
print(f'Exact match: {n + 1} updates; both maps are 1-Lipschitz self-maps with unique fixed point {p}.')
print(f'At update {n + 2}, the first orbit reaches {p} and stays there.')
print(f'The second orbit alternates forever between {n} and {right}; its exact error remains 1/2.')
print('The same exact trace and fixed-point certificate do not determine convergence.')
