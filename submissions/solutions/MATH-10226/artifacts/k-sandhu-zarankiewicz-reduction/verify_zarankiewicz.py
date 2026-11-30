from fractions import Fraction
from itertools import combinations


def half_prod(m):
    return (m // 2) * ((m - 1) // 2)


def z(m, n):
    return half_prod(m) * half_prod(n)


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def subtract(a, b):
    return (a[0] - b[0], a[1] - b[1])


def intersects_interior(e, f):
    p, q = e
    r, s = f
    v, w = subtract(q, p), subtract(s, r)
    den = cross(v, w)
    if den == 0:
        return False
    t = Fraction(cross(subtract(r, p), w), den)
    u = Fraction(cross(subtract(r, p), v), den)
    return 0 < t < 1 and 0 < u < 1


def drawing_crossings(m, n):
    ys = [(0, i) for i in range(1, m // 2 + 1)]
    ys += [(0, -i) for i in range(1, (m + 1) // 2 + 1)]
    xs = [(i, 0) for i in range(1, n // 2 + 1)]
    xs += [(-i, 0) for i in range(1, (n + 1) // 2 + 1)]
    edges = [(y, x) for y in ys for x in xs]
    return sum(intersects_interior(e, f) for e, f in combinations(edges, 2))


def main():
    for m in range(1, 9):
        for n in range(1, 9):
            actual = drawing_crossings(m, n)
            assert actual == z(m, n), (m, n, actual, z(m, n))
    for k in range(2, 21):
        for n in range(1, 21):
            assert (2 * k - 2) * z(2 * k, n) == 2 * k * z(2 * k - 1, n)
    assert 9 > 2 * 6 - 4 == 8
    for m in range(3, 11):
        for n in range(3, 11):
            bound = m * n - (2 * (m + n) - 4)
            assert bound == (m - 2) * (n - 2)
            assert z(m, n) >= bound, (m, n, z(m, n), bound)
    print('All exact checks passed; zero warnings.')


if __name__ == '__main__':
    main()
