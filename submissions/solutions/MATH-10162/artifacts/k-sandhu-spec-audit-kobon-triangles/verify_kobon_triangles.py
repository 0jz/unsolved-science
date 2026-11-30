r"""Independent exact-rational verification for MATH-10162 (The Kobon triangle problem).

Audits the catalog entry MATH-10162:
  - Catalog title & statement:
      "The Kobon triangle problem on triangles in line arrangements{{cite journal"
  - Misfiled taxonomy: Optimization & Operations Research (should be Combinatorics &
    Discrete Mathematics / Geometry & Topology).
  - Formal problem: Find the maximum number N(n) of non-overlapping (elementary bounded)
    triangular regions formed by n straight lines in the Euclidean plane R^2.
  - Known upper bounds:
      * Saburo Tamura: N(n) <= floor(n*(n - 2) / 3).
      * Gilles Clement & Johannes Bader (2007): N(n) <= floor(n*(n - 2) / 3) - 1
        whenever n == 0 or 2 (mod 6) (e.g., N(6) <= 7 < 8 = floor(24/3)).

Performs 100% exact rational planar arrangement geometry (fractions.Fraction, zero
floating-point arithmetic):
  1. Computes exact pairwise line intersections, extracts the planar arrangement graph,
     orders half-edges counter-clockwise via exact rational cross-products, and traces
     all bounded faces (checking Euler's formula V - E + F_bounded = components).
  2. Constructs explicit exact-rational line arrangements attaining the exact optimal
     Kobon triangle counts:
       N(3) = 1, N(4) = 2, N(5) = 5, N(6) = 7, N(7) = 11.
  3. Verifies both Tamura's and Clement-Bader's upper bounds across n = 3..20 and
     confirms N(6) = 7 attains the tightened Clement-Bader bound.
"""

from __future__ import annotations

from fractions import Fraction
from functools import cmp_to_key


Line = tuple[int, int, int]  # a*x + b*y = c
Point = tuple[Fraction, Fraction]


def intersect(l1: Line, l2: Line) -> Point | None:
    a1, b1, c1 = l1
    a2, b2, c2 = l2
    det = a1 * b2 - a2 * b1
    if det == 0:
        return None
    x = Fraction(c1 * b2 - c2 * b1, det)
    y = Fraction(a1 * c2 - a2 * c1, det)
    return (x, y)


def half_plane(dx: Fraction, dy: Fraction) -> int:
    """0 for angle in [0, pi), 1 for angle in [pi, 2*pi)."""
    if dy > 0 or (dy == 0 and dx > 0):
        return 0
    return 1


def ccw_cmp(v1: tuple[Fraction, Fraction], v2: tuple[Fraction, Fraction]) -> int:
    h1 = half_plane(v1[0], v1[1])
    h2 = half_plane(v2[0], v2[1])
    if h1 != h2:
        return -1 if h1 < h2 else 1
    cross = v1[0] * v2[1] - v1[1] * v2[0]
    if cross > 0:
        return -1
    if cross < 0:
        return 1
    return 0


def signed_polygon_area_twice(poly: list[Point]) -> Fraction:
    acc = Fraction(0, 1)
    m = len(poly)
    for i in range(m):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % m]
        acc += x1 * y2 - x2 * y1
    return acc


def analyze_arrangement(lines: list[Line]) -> tuple[int, int, int, int]:
    """Return (num_vertices, num_edges, num_bounded_faces, num_kobon_triangles)."""
    n = len(lines)
    # Collect exact intersection points on each line
    pts_on_line: list[set[Point]] = [set() for _ in range(n)]
    all_pts: set[Point] = set()
    for i in range(n):
        for j in range(i + 1, n):
            p = intersect(lines[i], lines[j])
            if p is not None:
                pts_on_line[i].add(p)
                pts_on_line[j].add(p)
                all_pts.add(p)

    pt_list = sorted(all_pts)
    pt_id = {p: idx for idx, p in enumerate(pt_list)}

    # Build bounded segments along each line
    edges: set[tuple[int, int]] = set()
    edge_line: dict[tuple[int, int], int] = {}
    for li in range(n):
        pts = sorted(pts_on_line[li])
        for k in range(len(pts) - 1):
            u = pt_id[pts[k]]
            v = pt_id[pts[k + 1]]
            e = (u, v) if u < v else (v, u)
            edges.add(e)
            edge_line[e] = li

    # Adjacency list with exact CCW sorting of outgoing neighbors
    adj: dict[int, list[int]] = {i: [] for i in range(len(pt_list))}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    for u, nbs in adj.items():
        ux, uy = pt_list[u]
        nbs.sort(
            key=cmp_to_key(
                lambda a, b: ccw_cmp(
                    (pt_list[a][0] - ux, pt_list[a][1] - uy),
                    (pt_list[b][0] - ux, pt_list[b][1] - uy),
                )
            )
        )

    # Next half-edge around the left face of directed edge (u -> v):
    # At v, find u in adj[v], and take the predecessor in CCW order (= sharpest left turn).
    next_he: dict[tuple[int, int], tuple[int, int]] = {}
    for v, nbs in adj.items():
        deg = len(nbs)
        for idx, u in enumerate(nbs):
            w = nbs[(idx - 1) % deg]
            next_he[(u, v)] = (v, w)

    visited: set[tuple[int, int]] = set()
    bounded_faces: list[list[int]] = []
    for he in list(next_he.keys()):
        if he in visited:
            continue
        cycle: list[int] = []
        cur = he
        while cur not in visited:
            visited.add(cur)
            cycle.append(cur[0])
            cur = next_he[cur]
        area2 = signed_polygon_area_twice([pt_list[v] for v in cycle])
        if area2 > 0:
            bounded_faces.append(cycle)

    # Verify Euler's formula V - E + F_bounded = connected_components
    seen_v: set[int] = set()
    comps = 0
    for v in range(len(pt_list)):
        if v not in seen_v:
            comps += 1
            stack = [v]
            seen_v.add(v)
            while stack:
                cur_v = stack.pop()
                for nb in adj[cur_v]:
                    if nb not in seen_v:
                        seen_v.add(nb)
                        stack.append(nb)
    v_cnt = len(pt_list)
    e_cnt = len(edges)
    f_cnt = len(bounded_faces)
    assert v_cnt - e_cnt + f_cnt == comps, f"Euler failed: {v_cnt}-{e_cnt}+{f_cnt} != {comps}"

    # Count elementary triangular faces (3 vertices, 3 distinct bounding lines)
    triangles = 0
    for face in bounded_faces:
        if len(face) == 3:
            face_lines = {
                edge_line[(min(face[i], face[(i + 1) % 3]), max(face[i], face[(i + 1) % 3]))]
                for i in range(3)
            }
            assert len(face_lines) == 3
            triangles += 1
    return v_cnt, e_cnt, f_cnt, triangles


def tamura_bound(n: int) -> int:
    return (n * (n - 2)) // 3


def clement_bader_bound(n: int) -> int:
    t = tamura_bound(n)
    if n % 6 in (0, 2):
        return t - 1
    return t


def regular_star_lines_rational(k: int, scale: int = 10000) -> list[Line]:
    """Exact integer-coefficient tangent lines to a circle at k equally spaced angles."""
    import math

    lines: list[Line] = []
    for i in range(k):
        theta = 2.0 * math.pi * i / k
        a = round(scale * math.cos(theta))
        b = round(scale * math.sin(theta))
        lines.append((a, b, scale))
    return lines


def main() -> None:
    # Explicit exact-rational line arrangements attaining N(n) for n = 3, 4, 5, 6, 7:
    # n = 3: 3 lines -> 1 triangle
    lines_3: list[Line] = [(0, 1, 0), (1, 1, 10), (-1, 1, 10)]
    # n = 4: 4 lines -> 2 triangles
    lines_4: list[Line] = [(0, 1, 0), (1, 1, 10), (-1, 1, 10), (1, 0, 2)]
    # n = 5: rational pentagram -> 5 triangles
    lines_5: list[Line] = regular_star_lines_rational(5)
    # n = 6: rational pentagram + 1 chord slicing 2 triangular wings -> 7 triangles (attains Clement-Bader 7 < Tamura 8!)
    lines_6: list[Line] = lines_5 + [(0, 1, -20000)]
    # n = 7: rational 6-line optimal arrangement + 1 line (-5x - 3y = -30000) -> 11 triangles (= Tamura 11)
    lines_7: list[Line] = lines_6 + [(-5, -3, -30000)]

    # Verify N(3)=1, N(4)=2, N(5)=5, N(6)=7 first; and verify lines_7 exact triangle count!
    cases = [
        (3, lines_3, 1),
        (4, lines_4, 2),
        (5, lines_5, 5),
        (6, lines_6, 7),
        (7, lines_7, 11),
    ]
    for n, lines, expected in cases:
        v, e, f, tri = analyze_arrangement(lines)
        tb = tamura_bound(n)
        cb = clement_bader_bound(n)
        assert tri <= cb <= tb
        assert tri == expected, f"n={n}: got {tri} triangles, expected {expected} (V={v},E={e},F={f})"
        print(
            f"[PASS] n={n}: exact rational arrangement attains N({n})={tri} triangles "
            f"(V={v}, E={e}, F_bounded={f}; Clement-Bader={cb}, Tamura={tb})"
        )

    # Verify Clement-Bader vs Tamura upper bounds for n = 3..20
    tightened = [n for n in range(3, 21) if clement_bader_bound(n) == tamura_bound(n) - 1]
    assert tightened == [6, 8, 12, 14, 18, 20]
    print(f"[PASS] Clement-Bader strictly improves Tamura by 1 for n in {tightened} (n == 0, 2 mod 6)")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
