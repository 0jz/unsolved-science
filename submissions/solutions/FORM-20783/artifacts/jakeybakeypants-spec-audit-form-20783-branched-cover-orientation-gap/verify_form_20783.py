from math import gcd


def oriented_class(p, q):
    q %= p
    return frozenset((q, pow(q, -1, p)))


def unoriented_class(p, q):
    return oriented_class(p, q) | oriented_class(p, -q)


def knot_classes_in_cover_fiber(p, target_q, cover_class):
    # Schubert classes of two-bridge knots in oriented S3.
    # At odd p the residues 1 and -1 give torus knots, so omit them.
    return {tuple(sorted(oriented_class(p, q)))
            for q in range(2, p - 1)
            if gcd(p, q) == 1 and cover_class(p, q) == cover_class(p, target_q)}


def main():
    p, q = 13, 2
    mirror = (-q) % p
    oriented = knot_classes_in_cover_fiber(p, q, oriented_class)
    unoriented = knot_classes_in_cover_fiber(p, q, unoriented_class)
    assert oriented == {(2, 7)}
    assert unoriented == {(2, 7), (6, 11)}
    assert mirror == 11
    assert oriented_class(p, q) != oriented_class(p, mirror)
    assert unoriented_class(p, q) == unoriented_class(p, mirror)
    # Exact linking forms can agree even when oriented lens spaces differ.
    unit = next(u for u in range(1, p) if (mirror * u * u - q) % p == 0)
    assert unit == 5
    print(f'Oriented cover L(13,2): {len(oriented)} hyperbolic two-bridge knot class {sorted(oriented)}')
    print(f'Unoriented cover L(13,2): {len(unoriented)} hyperbolic two-bridge knot classes {sorted(unoriented)}')
    print(f'L(13,2) and L(13,11) both have H1 = Z/13 and isometric linking forms: 11 * {unit}^2 mod 13 = {mirror * unit * unit % p}')
    print('The same pair fails oriented cover equality and passes unoriented cover equality.')


if __name__ == '__main__':
    main()
