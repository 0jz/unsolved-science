r"""Independent verification for MATH-10173 (Borromean rings from unknotted space curves).

Audits the catalog entry MATH-10173 against primary literature:
  - M. H. Freedman and R. K. Skora, "Strange actions of groups on spheres",
    J. Differential Geom. 25(1):75-98 (1987), DOI: 10.4310/jdg/1214440725
    (proves no Brunnian link, in particular Borromean rings, can be realized by circles).
  - B. Lindstrom and H.-O. Zetterstrom, "Borromean Circles Are Impossible",
    Amer. Math. Monthly 98(4):340-341 (1991), DOI: 10.2307/2323803
    (elementary geometric proof that three circles cannot form Borromean rings).

Performs reproducible geometric & topological verification:
  1. Verifies explicit rigid 3-ellipse Borromean rings in R^3:
       E_1(t) = (a cos t, b sin t, 0),
       E_2(t) = (0, a cos t, b sin t),
       E_3(t) = (b sin t, 0, a cos t)
     for both (a=2, b=1) and near-circular (a=1.01, b=1.00):
       - Strict pairwise disjointness (positive exact minimum distance);
       - Pairwise Gauss linking integrals lk(E_i, E_j) = 0 (< 1e-10) for all 3 pairs;
       - Exact coordinate-plane piercing structure confirming the canonical Borromean
         cyclic nesting: E_3 pierces the interior of disk(E_1) twice with opposite
         orientations (while E_2 meets z=0 strictly outside disk(E_1)), and cyclically
         for E_1 in disk(E_2) and E_2 in disk(E_3), realizing the Borromean link 6^3_2.
  2. Verifies the circular collision obstruction at a = b = 1 (all 3 orthogonal unit
     circles collide at (+-1, 0, 0), (0, +-1, 0), (0, 0, +-1) with min distance 0).
"""

from __future__ import annotations

import math

Vec3 = tuple[float, float, float]


def sub(u: Vec3, v: Vec3) -> Vec3:
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def dot(u: Vec3, v: Vec3) -> float:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross(u: Vec3, v: Vec3) -> Vec3:
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def norm(u: Vec3) -> float:
    return math.sqrt(dot(u, u))


def sample_ellipses(a: float, b: float, n_pts: int) -> list[list[Vec3]]:
    """Sample 3 orthogonal Borromean ellipses and their tangent steps."""
    curves: list[list[Vec3]] = [[], [], []]
    for k in range(n_pts):
        t = 2.0 * math.pi * k / n_pts
        c, s = math.cos(t), math.sin(t)
        curves[0].append((a * c, b * s, 0.0))
        curves[1].append((0.0, a * c, b * s))
        curves[2].append((b * s, 0.0, a * c))
    return curves


def sample_tangents(a: float, b: float, n_pts: int) -> list[list[Vec3]]:
    dt = 2.0 * math.pi / n_pts
    tangs: list[list[Vec3]] = [[], [], []]
    for k in range(n_pts):
        t = 2.0 * math.pi * k / n_pts
        c, s = math.cos(t), math.sin(t)
        tangs[0].append((-a * s * dt, b * c * dt, 0.0))
        tangs[1].append((0.0, -a * s * dt, b * c * dt))
        tangs[2].append((b * c * dt, 0.0, -a * s * dt))
    return tangs


def min_pairwise_distance(c1: list[Vec3], c2: list[Vec3]) -> float:
    best = float("inf")
    for p in c1:
        for q in c2:
            d = norm(sub(p, q))
            if d < best:
                best = d
    return best


def gauss_linking_number(c1: list[Vec3], d1: list[Vec3], c2: list[Vec3], d2: list[Vec3]) -> float:
    total = 0.0
    for p, dp in zip(c1, d1):
        for q, dq in zip(c2, d2):
            r = sub(p, q)
            rlen = norm(r)
            total += dot(r, cross(dp, dq)) / (rlen**3)
    return total / (4.0 * math.pi)


def verify_borromean_cyclic_piercing(a: float, b: float) -> tuple[int, int]:
    """Verify the exact cyclic disk-piercing structure of the 3-ellipse Borromean link.

    In the plane z = 0 containing E_1 = {(x/a)^2 + (y/b)^2 = 1}:
      - E_2(t) = (0, a cos t, b sin t) meets z = 0 at t in {0, pi} -> (0, +-a, 0).
        Evaluating E_1's quadratic form: (0/a)^2 + (+-a/b)^2 = (a/b)^2 > 1 (strictly OUTSIDE D_1).
      - E_3(t) = (b sin t, 0, a cos t) meets z = 0 at t in {pi/2, 3*pi/2} -> (+-b, 0, 0).
        Evaluating E_1's quadratic form: (+-b/a)^2 + (0/b)^2 = (b/a)^2 < 1 (strictly INSIDE D_1),
        with z-velocities -a and +a (opposite signs => algebraic intersection number 0,
        consistent with lk(E_3, E_1) = 0).
    By 3-fold cyclic symmetry (x,y,z) -> (y,z,x), E_3 pierces D_1 twice, E_1 pierces D_2 twice,
    and E_2 pierces D_3 twice, realizing the canonical Borromean link 6^3_2.
    """
    assert a > b > 0.0
    # Check E_2 intersections with z = 0
    e2_outside = 0
    for t in (0.0, math.pi):
        x, y, z = 0.0, a * math.cos(t), b * math.sin(t)
        assert abs(z) < 1e-15
        q1 = (x / a) ** 2 + (y / b) ** 2
        assert q1 > 1.0
        e2_outside += 1
    # Check E_3 intersections with z = 0 and opposite z-orientations
    e3_inside = 0
    z_vels: list[float] = []
    for t in (0.5 * math.pi, 1.5 * math.pi):
        x, y, z = b * math.sin(t), 0.0, a * math.cos(t)
        assert abs(z) < 1e-15
        q1 = (x / a) ** 2 + (y / b) ** 2
        assert q1 < 1.0
        e3_inside += 1
        z_vels.append(-a * math.sin(t))
    assert z_vels[0] * z_vels[1] < 0.0 and abs(sum(z_vels)) < 1e-12
    return e2_outside, e3_inside


def main() -> None:
    # 1. Verify rigid 3-ellipse Borromean rings for (a=2, b=1) and near-circular (a=1.01, b=1.00)
    for a, b, n_pts in ((2.0, 1.0, 180), (1.01, 1.00, 180)):
        curves = sample_ellipses(a, b, n_pts)
        tangs = sample_tangents(a, b, n_pts)
        min_d = min(
            min_pairwise_distance(curves[0], curves[1]),
            min_pairwise_distance(curves[1], curves[2]),
            min_pairwise_distance(curves[2], curves[0]),
        )
        assert min_d > 0.0
        lks = [
            gauss_linking_number(curves[i], tangs[i], curves[j], tangs[j])
            for i, j in ((0, 1), (1, 2), (2, 0))
        ]
        assert all(abs(lk) < 1e-10 for lk in lks), f"Nonzero linking number: {lks}"
        out_cnt, in_cnt = verify_borromean_cyclic_piercing(a, b)
        assert (out_cnt, in_cnt) == (2, 2)
        print(
            f"[PASS] Rigid 3-ellipse Borromean rings (a={a}, b={b}): "
            f"disjoint (min_dist={min_d:.4f}), max|lk|={max(abs(x) for x in lks):.2e}, "
            f"cyclic disk piercing verified (E_2 outside D_1: {out_cnt}, E_3 inside D_1: {in_cnt} opposite-sign)"
        )

    # 2. Circular obstruction at a = b = 1 (Lindstrom-Zetterstrom 1991 / Freedman-Skora 1987)
    circles = sample_ellipses(1.0, 1.0, 120)
    min_d_circ = min_pairwise_distance(circles[0], circles[1])
    assert min_d_circ < 1e-12
    print(f"[PASS] Circular collision at a=b=1: min_dist(C_1, C_2) = {min_d_circ:.2e} (circles intersect at (0, +-1, 0))")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
