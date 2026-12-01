from fractions import Fraction
from math import isqrt


def rational_sqrt(q):
    if q < 0:
        return None
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    if n * n == q.numerator and d * d == q.denominator:
        return Fraction(n, d)
    return None


def gaussian_square(z):
    x, y = z
    # If (u+vi)^2 = x+yi, then u^2+v^2 = sqrt(x^2+y^2).
    norm_root = rational_sqrt(x*x + y*y)
    if norm_root is None:
        return False
    u = rational_sqrt((norm_root + x) / 2)
    if u is None:
        return False
    if u == 0:
        return y == 0 and rational_sqrt(-x) is not None
    v = y / (2*u)
    return (u*u - v*v, 2*u*v) == z


def main():
    # K = Q(i), L = K(alpha), alpha^2 = z = 1+i.
    x, y = z = (Fraction(1), Fraction(1))
    z_bar = (x, -y)
    norm = x*x + y*y
    # z_bar / z = z_bar^2 / norm(z).
    ratio = ((x*x - y*y) / norm, -2*x*y / norm)
    flags = tuple(gaussian_square(w) for w in (z, z_bar, ratio))
    assert flags == (False, False, False)
    print(f'Norm(1+i) = {norm}; conjugate radicand / radicand = {ratio[0]} + ({ratio[1]})i')
    print(f'Exact square tests in Q(i) for radicand, conjugate, and ratio: {flags}')
    # (a+b*alpha)^2 is in K only if 2*a*b = 0, so the two
    # possibilities for sqrt(z_bar) require z_bar or z_bar/z to be a square in K.
    degree_over_k = 2
    degree_over_q = 2 * degree_over_k
    conjugates_in_l = 2 + 2 * int(flags[1] or flags[2])
    assert conjugates_in_l == 2 < degree_over_q
    print(f'[L:K]={degree_over_k} (Galois group C2); [L:Q]={degree_over_q}; conjugates of alpha in L: {conjugates_in_l}/{degree_over_q}')
    print('L is not normal over Q. Every subfield of a cyclotomic field is normal over Q.')
    print('Since K=Q(zeta_4), K(zeta_n) is cyclotomic for every n. Hence no K(zeta_n) contains L.')


if __name__ == '__main__':
    main()
