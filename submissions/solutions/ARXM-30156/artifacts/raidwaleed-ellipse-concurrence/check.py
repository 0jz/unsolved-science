#!/usr/bin/env python3
"""Exact-rational affine incidence and full finite concurrence-profile checks."""
from fractions import Fraction as F
from itertools import combinations
import json
import math
import random

SEED = 20261130


def cross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])


def canonical(l):
    z = next((v for v in l if v), None)
    assert z is not None
    return tuple(v/z for v in l)


def eval_line(l, p):
    return sum((u*v for u, v in zip(l, p)), F(0))


def point(x, y):
    return F(x), F(y), F(1)


def map_point(p, a, b, ox, oy):
    if not a or not b:
        raise ValueError("Affine map must be invertible")
    x, y, z = p
    assert z == 1
    return (ox+a*x, oy+b*y, F(1))


def map_line(l, a, b, ox, oy):
    if not a or not b:
        raise ValueError("Affine map must be invertible")
    p, q, r = l
    return b*p, a*q, a*b*r-b*p*ox-a*q*oy


def circle_point(t):
    if t is None:
        return point(-1, 0)
    t = F(t)
    return point((1-t*t)/(1+t*t), 2*t/(1+t*t))


def polygon_from_contacts(contacts):
    tangents = [(x, y, F(-1)) for x, y, _ in contacts]
    vertices = []
    for i in range(len(contacts)):
        v = cross(tangents[i-1], tangents[i])
        assert v[2] != 0
        vertices.append(tuple(x/v[2] for x in v))
    return vertices


def constructed_lines(vertices, contacts):
    n = len(vertices)
    lines = set()
    for i, j in combinations(range(n), 2):
        if (i-j) % n in (1, n-1):
            continue
        lines.add(canonical(cross(vertices[i], vertices[j])))
        lines.add(canonical(cross(contacts[i], contacts[j])))
    return lines


def profile(lines):
    meets = set()
    for l, k in combinations(lines, 2):
        p = cross(l, k)
        if p[2]:
            meets.add(tuple(x/p[2] for x in p))
    return {p: sum(eval_line(l, p) == 0 for l in lines) for p in meets}


def run():
    rng = random.Random(SEED)
    incidence = tangency = 0
    for _ in range(2000):
        a = F(rng.randint(1, 20), rng.randint(1, 10))
        b = F(rng.randint(1, 20), rng.randint(1, 10))
        ox, oy = F(rng.randint(-20, 20), 3), F(rng.randint(-20, 20), 7)
        p = point(F(rng.randint(-20, 20), 5), F(rng.randint(-20, 20), 11))
        l = tuple(F(rng.randint(-10, 10), 3) for _ in range(3))
        image = map_point(p, a, b, ox, oy)
        assert eval_line(map_line(l, a, b, ox, oy), image) == a*b*eval_line(l, p)
        assert ((image[0]-ox)/a, (image[1]-oy)/b, F(1)) == p
        incidence += 1
        u = circle_point(F(rng.randint(-10, 10), rng.randint(1, 10)))
        q = map_point(u, a, b, ox, oy)
        tangent = (u[0], u[1], F(-1))
        assert eval_line(map_line(tangent, a, b, ox, oy), q) == 0
        assert ((q[0]-ox)/a)**2+((q[1]-oy)/b)**2 == 1
        tangency += 1

    extra = [F(1, 2), F(2), F(-2), F(-1, 2), F(1, 3)]
    full_profiles = 0
    maximum_multiplicities = []
    for n in range(4, 10):
        contacts = [circle_point(t) for t in [F(0), F(1), None, F(-1)]+extra[:n-4]]
        contacts.sort(key=lambda p: math.atan2(float(p[1]), float(p[0])))
        vertices = polygon_from_contacts(contacts)
        lines = constructed_lines(vertices, contacts)
        before = profile(lines)
        assert max(before.values()) >= 3
        maximum_multiplicities.append({"sides": n, "maximum_concurrence": max(before.values())})
        for _ in range(3):
            a, b = F(rng.randint(1, 8), 3), F(rng.randint(1, 8), 5)
            ox, oy = F(rng.randint(-3, 3), 2), F(rng.randint(-3, 3), 7)
            transformed_vertices = [map_point(p, a, b, ox, oy) for p in vertices]
            transformed_contacts = [map_point(p, a, b, ox, oy) for p in contacts]
            transformed_lines = constructed_lines(transformed_vertices, transformed_contacts)
            assert transformed_lines == {canonical(map_line(l, a, b, ox, oy)) for l in lines}
            after = profile(transformed_lines)
            assert after == {map_point(p, a, b, ox, oy): m for p, m in before.items()}
            full_profiles += 1

    # Singular maps and three nonconcurrent lines must not be reported as a
    # general concurrence theorem. The formal statement also requires a*b!=0.
    rejected = 0
    for a, b in [(F(0), F(1)), (F(1), F(0))]:
        try:
            map_point(point(1, 2), a, b, F(0), F(0))
        except ValueError:
            rejected += 1
    triangle = {canonical((F(1), F(0), F(0))), canonical((F(0), F(1), F(0))), canonical((F(1), F(1), F(-1)))}
    assert max(profile(triangle).values()) == 2
    image_triangle = {canonical(map_line(l, F(2), F(3), F(5), F(-7))) for l in triangle}
    assert max(profile(image_triangle).values()) == 2
    assert rejected == 2
    return {
        "seed": SEED,
        "exact_incidence_and_inverse_cases": incidence,
        "exact_tangency_and_ellipse_membership_cases": tangency,
        "complete_distinct_line_profiles_compared": full_profiles,
        "polygon_examples": maximum_multiplicities,
        "negative_controls": {"singular_maps_rejected": rejected, "nonconcurrent_triple_preserved": True},
        "status": "pass",
        "scope": "Exact finite regression evidence; the universal reduction is proved in SOLUTION.md."
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
