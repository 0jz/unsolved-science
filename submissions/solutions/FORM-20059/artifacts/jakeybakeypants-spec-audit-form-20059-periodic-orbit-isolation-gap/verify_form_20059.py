from fractions import Fraction


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(out)


def value(coeffs, t):
    result = 0
    for c in reversed(coeffs):
        result = result * t + c
    return result


# Put t = x*x + y*y - 1. The two vector fields have the form
# F = a(t)*(-y,x) + b(t)*(x,y), so theta' = a(t) and t' = 2*(1+t)*b(t).
for m in (3, 5, 9):
    a = (1,) + (0,) * (m - 1) + (1,)
    b0 = (0,) * (m + 1)
    b1 = (0,) * m + (-1,)
    n0 = multiply((2, 2), b0)
    n1 = multiply((2, 2), b1)
    assert not any(n0)
    assert n1 == (0,) * m + (-2, -2)
    assert a[0] == 1 and n0[0] == n1[0] == 0
    assert n0[1] == n1[1] == 0
    # The field difference is -t**m times (x,y), so all derivatives
    # of total order less than m agree at every point of t = 0.
    assert b0[:m] == b1[:m] and b0[m] != b1[m]
    # On |t| < 1/2, a(t) is positive. In field 0 every radius is
    # constant. In field 1, -2*(1+t)*t**m has strict inward sign
    # off the circle, so no off-circle trajectory can be periodic there.
    assert m % 2 == 1
    assert 1 - Fraction(1, 2) ** m > 0
    left = value(n1, -Fraction(1, 4))
    right = value(n1, Fraction(1, 4))
    assert left > 0 > right
    print(f'degree={2*m+1}, matching circle jets through order {m-1}, period/(2*pi)=1 for both, transverse multiplier=1 for both')
    print(f'  field 1 exact normal speeds at t=-1/4 and t=1/4: {left}, {right}')
    print('  on |t| < 1/2: periodic orbits = continuum vs 1; limit cycles = 0 vs 1')
