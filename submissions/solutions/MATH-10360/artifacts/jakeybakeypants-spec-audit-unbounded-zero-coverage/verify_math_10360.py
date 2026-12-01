from fractions import Fraction as Q

HALF = Q(1, 2)
STRIP = (Q(0), Q(1))


def bounded_report(roots, height):
    visible = [(x, y) for x, y in roots if STRIP[0] < x < STRIP[1] and abs(y) <= height]
    return len(visible), sum(x != HALF for x, y in visible)


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def evaluate_factored(roots, z):
    value = (Q(1), Q(0))
    for x, y in roots:
        value = multiply(value, (z[0] - x, z[1] - y))
    return value


def main():
    # Each list gives ALL roots, with multiplicity, of a monic polynomial
    # defined by the product of the corresponding linear factors.
    # These are logical test fixtures, not Dedekind zeta functions.
    baseline = {(HALF, Q(-1)), (HALF, Q(1))}
    for height in (1, 100, 10**6, 10**12):
        quartet = {(x, Q(sign * (height + 1)))
                   for x in (Q(1, 4), Q(3, 4)) for sign in (-1, 1)}
        augmented = baseline | quartet
        assert len(augmented) == 6
        assert augmented == {(x, -y) for x, y in augmented}
        assert augmented == {(1 - x, -y) for x, y in augmented}
        assert all(evaluate_factored(augmented, z) == (0, 0) for z in augmented)
        assert bounded_report(baseline, height) == bounded_report(augmented, height) == (2, 0)
        assert bounded_report(augmented, height + 1) == (6, 4)
        assert all(abs(x - HALF) == Q(1, 4) for x, y in quartet)
        print(f'H={height}: both exact bounded reports have 2 zeros, 0 off-line; '
              f'at H+1={height + 1}, the augmented fixture has 4 off-line zeros, '
              'each at horizontal distance 1/4 from the critical line.')
    print('The construction works for every integer H >= 1; no floating-point arithmetic is used.')
    print('This tests the inference from bounded zero counts and symmetry, not a deployed verifier.')


if __name__ == '__main__':
    main()
