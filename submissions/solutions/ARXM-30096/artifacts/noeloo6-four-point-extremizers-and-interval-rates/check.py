"""Exact arithmetic checks for the four-point, 24-cell and field examples."""

from itertools import product


def quadratic_product(a, b):
    x, y = a
    z, w = b
    return (x*z+3*y*w, x*w+y*z)


def quadratic_sign(a):
    x, y = a
    if y == 0:
        return (x > 0) - (x < 0)
    if y < 0:
        return -quadratic_sign((-x, -y))
    if x >= 0:
        return 1
    return (3*y*y > x*x) - (3*y*y < x*x)


def four_points():
    red = [(3, 0), (3, -1), (3, 1), (3, 0)]
    colors = [red, [(6-x, -y) for x, y in red]]
    top = []
    for s in range(7):
        values = []
        for f in colors:
            pairs = [quadratic_product(f[i], f[s-i]) for i in range(4) if 0 <= s-i < 4]
            values.append(tuple(map(sum, zip(*pairs))))
        a, b = values
        top.append(a if quadratic_sign((a[0]-b[0], a[1]-b[1])) >= 0 else b)
    assert top == [(9, 0), (18, 6), (30, 0), (30, 0), (30, 0), (18, 6), (9, 0)]
    assert all(quadratic_sign((30-x, -y)) >= 0 for x, y in top)


def convolution(f):
    result = [0] * (2*len(f)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(f):
            result[i+j] += a*b
    return result


def continuous_example():
    half = [500,466,552,491,492,500,805,811,837,772,737,762]
    red = half + [1000-x for x in reversed(half)]
    blue = [1000-x for x in red]
    top = max(max(convolution(red)), max(convolution(blue)))
    assert top == 4987766
    assert 24*top < 5*24*1000**2


def largest_symmetric(f):
    n = len(f)
    return max(sum(f[x] == color == f[(s-x) % n] for x in range(n))
               for s in range(n) for color in (False, True))


def odd_groups():
    for q in (3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103):
        red = {i*i % q for i in range(q)}
        for s in range(q):
            count = sum((s-x) % q in red for x in red)
            if s == 0:
                assert count == 1
            else:
                chi = 1 if s in red else -1
                assert 4*count == q+3+2*chi
        assert largest_symmetric([i in red for i in range(q)]) == (q+5)//4
    for n in (3, 5, 7, 9, 11):
        optimum = min(largest_symmetric(f) for f in product((False, True), repeat=n))
        assert optimum == n//4+2


if __name__ == "__main__":
    four_points()
    continuous_example()
    odd_groups()
    print("Exact four-point extremizer, 24-cell witness, 14 prime fields and 5 exhaustive groups passed.")
