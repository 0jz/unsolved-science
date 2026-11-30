r"""Independent verification for MATH-10099 (Triangular billiards).

Audits the catalog entry MATH-10099 against primary literature:
  - G. Fagnano (1775): every acute triangle has a 3-bounce periodic billiard orbit
    (the orthic triangle formed by the feet of the three altitudes).
  - H. Masur, "Closed trajectories for quadratic differentials with an application
    to billiards", Duke Math. J. 53(2):307-314 (1986),
    DOI: 10.1215/S0012-7094-86-05319-6 (every rational polygon has periodic orbits).
  - R. E. Schwartz, "Obtuse Triangular Billiards II: One Hundred Degrees Worth of
    Periodic Trajectories", Experimental Mathematics 18(2):137-171 (2009),
    DOI: 10.1080/10586458.2009.10128891 (resolves all triangles with max angle <= 100 deg).

Performs high-precision 2D billiard trajectory simulation:
  1. Verifies Fagnano's 3-bounce orthic-triangle periodic orbit on acute triangles
     (exact reflection law theta_in == theta_out, strict non-vertex hits, closure < 1e-11).
  2. Verifies non-singular periodic billiard orbits on right triangles
     (45-45-90 and 30-60-90) with zero vertex collisions.
  3. Verifies a non-singular periodic billiard orbit on a 100-degree obtuse isosceles
     triangle, and demonstrates why Fagnano's orthic construction fails for obtuse
     triangles (altitude feet fall outside the open sides).
  4. Demonstrates the vertex-collision loophole (altitude segment from an obtuse vertex
     to the opposite side bounces trivially into the vertex), confirming why non-singularity
     must be explicitly stated in the catalog specification.
"""

from __future__ import annotations

import math

Vec2 = tuple[float, float]


def sub(a: Vec2, b: Vec2) -> Vec2:
    return (a[0] - b[0], a[1] - b[1])


def add(a: Vec2, b: Vec2) -> Vec2:
    return (a[0] + b[0], a[1] + b[1])


def scale(a: Vec2, s: float) -> Vec2:
    return (a[0] * s, a[1] * s)


def dot(a: Vec2, b: Vec2) -> float:
    return a[0] * b[0] + a[1] * b[1]


def cross(a: Vec2, b: Vec2) -> float:
    return a[0] * b[1] - a[1] * b[0]


def norm(a: Vec2) -> float:
    return math.hypot(a[0], a[1])


def unit(a: Vec2) -> Vec2:
    n = norm(a)
    assert n > 1e-15
    return (a[0] / n, a[1] / n)


def altitude_foot(p: Vec2, a: Vec2, b: Vec2) -> tuple[Vec2, float]:
    """Foot of altitude from p onto line ab, and parameter t in R with foot = a + t*(b-a)."""
    ab = sub(b, a)
    t = dot(sub(p, a), ab) / dot(ab, ab)
    return add(a, scale(ab, t)), t


def simulate_billiard(
    verts: list[Vec2],
    start: Vec2,
    direction: Vec2,
    max_bounces: int,
    tol: float = 1e-10,
) -> tuple[int, float, float]:
    """Simulate a billiard ray in a CCW triangle and return (period, min_vertex_dist, max_angle_err).

    Raises AssertionError if the ray hits a vertex or fails to close within max_bounces.
    """
    assert len(verts) == 3
    # Ensure CCW orientation
    assert cross(sub(verts[1], verts[0]), sub(verts[2], verts[0])) > 0
    edges = [(verts[i], verts[(i + 1) % 3]) for i in range(3)]
    inward_normals = [unit((-(b[1] - a[1]), b[0] - a[0])) for a, b in edges]

    pos = start
    vel = unit(direction)
    init_pos = pos
    init_vel = vel
    min_vdist = float("inf")
    max_ang_err = 0.0

    for step in range(1, max_bounces + 1):
        best_t = float("inf")
        hit_edge = -1
        hit_pt = pos
        for idx, (a, b) in enumerate(edges):
            ab = sub(b, a)
            denom = cross(vel, ab)
            if abs(denom) < 1e-15:
                continue
            ap = sub(a, pos)
            t = cross(ap, ab) / denom
            u = cross(ap, vel) / denom
            if t > 1e-11 and -1e-9 <= u <= 1.0 + 1e-9:
                if t < best_t:
                    best_t = t
                    hit_edge = idx
                    hit_pt = add(pos, scale(vel, t))
        assert hit_edge != -1, "Ray escaped triangle!"
        # Check non-singularity (strictly avoids all 3 vertices)
        vdist = min(norm(sub(hit_pt, v)) for v in verts)
        assert vdist > 1e-6, f"Singular vertex hit at step {step} (dist={vdist})"
        min_vdist = min(min_vdist, vdist)

        # Law of reflection: v_out = v_in - 2*(v_in . n)*n
        n = inward_normals[hit_edge]
        vn = dot(vel, n)
        assert vn < -1e-12
        new_vel = unit(sub(vel, scale(n, 2.0 * vn)))
        # Verify exact equality of incidence and reflection angles with edge tangent
        tang = unit(sub(edges[hit_edge][1], edges[hit_edge][0]))
        ang_err = abs(abs(dot(vel, tang)) - abs(dot(new_vel, tang)))
        max_ang_err = max(max_ang_err, ang_err)

        pos = hit_pt
        vel = new_vel
        if norm(sub(pos, init_pos)) < tol and norm(sub(vel, init_vel)) < tol:
            return step, min_vdist, max_ang_err

    raise AssertionError(f"Orbit did not close within {max_bounces} bounces")


def main() -> None:
    # 1. Fagnano's 1775 3-bounce orthic-triangle periodic orbit on acute triangles
    acute_triangles = [
        ("Acute triangle (0,0)-(6,0)-(2,5)", [(0.0, 0.0), (6.0, 0.0), (2.0, 5.0)]),
        ("Acute triangle (0,0)-(5,0)-(3,4)", [(0.0, 0.0), (5.0, 0.0), (3.0, 4.0)]),
    ]
    for name, tri in acute_triangles:
        h0, t0 = altitude_foot(tri[0], tri[1], tri[2])
        h1, t1 = altitude_foot(tri[1], tri[2], tri[0])
        h2, t2 = altitude_foot(tri[2], tri[0], tri[1])
        assert 0.0 < t0 < 1.0 and 0.0 < t1 < 1.0 and 0.0 < t2 < 1.0
        period, min_vd, max_ae = simulate_billiard(tri, h2, sub(h0, h2), max_bounces=10)
        assert period == 3 and max_ae < 1e-12
        print(f"[PASS] Fagnano orbit on {name}: period={period}, min_vertex_dist={min_vd:.4f}, angle_err={max_ae:.2e}")

    # 2. Non-singular periodic orbits on right triangles (45-45-90 and 30-60-90)
    tri_45 = [(0.0, 0.0), (1.0, 0.0), (0.0, 1.0)]
    p45, vd45, ae45 = simulate_billiard(tri_45, (1.0 / 3.0, 0.0), (0.0, 1.0), max_bounces=10)
    assert p45 == 4 and ae45 < 1e-12
    print(f"[PASS] 45-45-90 right triangle: non-singular period={p45}, min_vertex_dist={vd45:.4f}, angle_err={ae45:.2e}")

    tri_30 = [(0.0, 0.0), (math.sqrt(3.0), 0.0), (0.0, 1.0)]
    p30, vd30, ae30 = simulate_billiard(tri_30, (0.6, 0.0), (0.0, 1.0), max_bounces=20)
    assert p30 == 10 and ae30 < 1e-12
    print(f"[PASS] 30-60-90 right triangle: non-singular period={p30}, min_vertex_dist={vd30:.4f}, angle_err={ae30:.2e}")

    # 3. 100-degree obtuse isosceles triangle: Fagnano fails, but non-singular periodic orbit exists
    # Apex at (0, h) with half-angle 50 deg => h = cot(50 deg)
    h100 = 1.0 / math.tan(math.radians(50.0))
    tri_100 = [(-1.0, 0.0), (1.0, 0.0), (0.0, h100)]
    # Verify Fagnano altitude foot from (-1, 0) onto opposite leg (1,0)-(0,h100) lies OUTSIDE the segment (t > 1)
    _, t_obtuse = altitude_foot(tri_100[0], tri_100[1], tri_100[2])
    assert t_obtuse > 1.0, f"Expected altitude foot outside side, got t={t_obtuse}"
    # Launch from midpoint (0, 0) perpendicularly toward the right leg -> exact non-singular period-4 orbit!
    p100, vd100, ae100 = simulate_billiard(
        tri_100, (0.0, 0.0), (math.cos(math.radians(50.0)), math.sin(math.radians(50.0))), max_bounces=10
    )
    assert p100 == 4 and ae100 < 1e-12
    print(
        f"[PASS] 100-deg obtuse isosceles triangle: Fagnano fails (altitude foot t={t_obtuse:.4f} > 1), "
        f"explicit non-singular periodic orbit has period={p100}, min_vertex_dist={vd100:.4f}"
    )

    # 4. Vertex-collision loophole: altitude from obtuse apex (0, h100) to (0, 0) hits vertex immediately
    hit_vertex = False
    try:
        simulate_billiard(tri_100, (0.0, 0.0), (0.0, 1.0), max_bounces=4)
    except AssertionError as exc:
        if "Singular vertex hit" in str(exc):
            hit_vertex = True
    assert hit_vertex
    print("[PASS] Vertex-collision loophole confirmed: altitude ray from (0,0) hits obtuse apex (must exclude vertices)")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
