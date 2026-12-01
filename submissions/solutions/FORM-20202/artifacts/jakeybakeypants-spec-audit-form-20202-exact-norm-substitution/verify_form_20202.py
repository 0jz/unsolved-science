from fractions import Fraction as Q

# Residual for f(z) = 1 + z/2 and p(z) = c0 + c1*z:
# pf - 1 = (c0 - 1) + (c0/2 + c1)*z + (c1/2)*z^2.
u = (Q(1), Q(1, 2), Q(0))
v = (Q(0), Q(1), Q(1, 2))
target = (Q(1), Q(0), Q(0))


def inner(x, y, weights):
    return sum(w * a * b for w, a, b in zip(weights, x, y))


def residual(c):
    return tuple(c[0] * a + c[1] * b - t for a, b, t in zip(u, v, target))


def loss(c, weights):
    r = residual(c)
    return inner(r, r, weights)


def normal_residual(c, weights):
    r = residual(c)
    return (inner(u, r, weights), inner(v, r, weights))


def optimum(weights):
    a = inner(u, u, weights)
    b = inner(u, v, weights)
    d = inner(v, v, weights)
    s = inner(u, target, weights)
    t = inner(v, target, weights)
    det = a * d - b * b
    assert a > 0 and det > 0
    c = ((d * s - b * t) / det, (a * t - b * s) / det)
    assert normal_residual(c, weights) == (0, 0)
    return c, det


def show(label, weights, best, other, det):
    best_loss = loss(best, weights)
    other_loss = loss(other, weights)
    gap = other_loss - best_loss
    cross = normal_residual(other, weights)
    assert gap > 0 and cross != (0, 0)
    print(label)
    print(f'  Unique optimum: c0={best[0]}, c1={best[1]}, Gram determinant={det}')
    print(f'  Minimum squared error={best_loss}')
    print(f'  Other norm certificate: squared error={other_loss}, excess={gap}')
    print(f'  Other norm certificate: normal-equation residual=({cross[0]}, {cross[1]})')


hardy = (Q(1), Q(1), Q(1))
bergman = (Q(1), Q(1, 2), Q(1, 3))
h, dh = optimum(hardy)
b, db = optimum(bergman)
assert h == (Q(20, 21), Q(-8, 21))
assert b == (Q(56, 57), Q(-8, 19))
assert loss(h, hardy) == Q(1, 21)
assert loss(b, bergman) == Q(1, 57)
print('Same polynomial, degree bound, and exact arithmetic; different target norms.')
show('Hardy H^2 (boundary mean-square)', hardy, h, b, dh)
show('Bergman A^2 (normalized disk-area mean-square)', bergman, b, h, db)
