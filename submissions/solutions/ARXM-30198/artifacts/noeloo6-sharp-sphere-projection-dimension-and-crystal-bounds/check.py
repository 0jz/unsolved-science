"""Finite exact examples for the two proofs. Run with standard Python 3."""
from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sphere(parameters):
    square = dot(parameters, parameters)
    return tuple(2 * t / (1 + square) for t in parameters) + ((1 - square) / (1 + square),)


def cap_examples():
    cases = 0
    for n in range(2, 7):
        pole = (0, 0, 1) + (0,) * (n - 2)
        for t in map(Q, ("0", "1/3", "1")):
            horiz, vertical = sphere((t,))
            for hx, hy, _ in [(Q(1), Q(0), Q(0)), (Q(3, 5), Q(4, 5), Q(0))]:
                h = (horiz * hx, horiz * hy, vertical) + (0,) * (n - 2)
                u = (-hy, hx, 0) + (0,) * (n - 2)
                normal = tuple(a + b for a, b in zip(pole, h))

                def reflect(x):
                    scale = 2 * dot(x, normal) / dot(normal, normal)
                    return tuple(scale * a - b for a, b in zip(normal, x))

                assert reflect(pole) == h
                for a, b in product(map(Q, ("-2", "-1/4", "0", "1/2", "2")), repeat=2):
                    p = sphere((a, b) + (Q(0),) * (n - 2))
                    assert dot(p, p) == dot(reflect(p), reflect(p)) == 1
                    assert reflect(reflect(p)) == p
                    if 2 * dot(p, h) < -1:
                        continue
                    for arc in map(Q, ("1/10", "1/4", "1/2")):
                        s, c = sphere((arc,))
                        radius2 = 2 - 2 * c
                        adjacent = [tuple(c * x + sign * s * y for x, y in zip(h, u))
                                    for sign in (-1, 1)]
                        for v in adjacent:
                            assert dot(v, v) == 1 and v[2] >= 0
                            assert sum((x-y)**2 for x, y in zip(h, v)) == radius2
                        assert max(dot(p, v) for v in adjacent) >= -Q(1, 2) + radius2 / 4
                        cases += 1
    return cases


def quarter_turn(grid, glide):
    """Fixed-component tree on (R/Z)^3 for (-y,x,z+glide/grid)."""
    def action(v):
        x, y, z = v
        return (-y % grid, x, (z + glide) % grid)

    torus = list(product(range(grid), repeat=3))
    fixed_two = {v for v in torus if action(action(v)) == v}
    fixed_four = {v for v in fixed_two if action(v) == v}
    # Each nonempty vertical grid fiber is one entire circle component.
    def components(points):
        fibers = {(x, y) for x, y, z in points}
        assert len(points) == grid * len(fibers)
        return fibers

    parents, children = components(fixed_two), components(fixed_four)
    assert len(parents) == 4 and len(children) == (0 if glide else 2)
    terminal = (parents - children) | children
    orbits = {frozenset(((x, y), (-y % grid, x))) for x, y in terminal}
    assert len(orbits) == 3 and sum(2 for _ in orbits) <= 2**3


def cyclotomic_block(p):
    # The augmentation lattice is {(a_i) in Z^p : sum a_i=0}.
    # Mod p it is the sum-zero subspace; its cyclic-shift invariant
    # vectors account for all p fixed points on the quotient torus.
    points = [v for v in product(range(p), repeat=p) if sum(v) % p == 0]
    fixed = [v for v in points if v[1:] + v[:1] == v]
    assert len(fixed) == p
    if p <= 3:
        assert sum(1 for _ in product(fixed, repeat=2)) == p**2


if __name__ == "__main__":
    count = cap_examples()
    for grid in (4, 6, 8):
        for glide in (0, grid // 2):
            quarter_turn(grid, glide)
    for prime in (2, 3, 5):
        cyclotomic_block(prime)
    print(f"{count} exact cap perturbations; six affine fixed-set trees; three cyclotomic blocks")
