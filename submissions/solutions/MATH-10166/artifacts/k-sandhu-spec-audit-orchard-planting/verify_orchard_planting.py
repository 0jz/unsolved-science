r"""Independent exact-rational verification for MATH-10166 (Orchard-planting problem).

Audits the catalog entry MATH-10166 against Ben Green and Terence Tao's resolution:
  - Ben Green and Terence Tao, "On Sets Defining Few Ordinary Lines",
    Discrete & Computational Geometry 50(2):409-468 (2013),
    DOI: 10.1007/s00454-013-9518-9, arXiv:1208.4714 (orchard-new.tex).
  - Exact numbering in arXiv:1208.4714 (orchard-new.tex):
      Theorem 1.1 (\label{syl-gal}): Sylvester-Gallai theorem.
      Theorem 1.2 (\label{mainthm}): Dirac-Motzkin conjecture for n >= n_0.
      Theorem 1.3 (\label{mainthm-orchard}): Orchard problem SOLVED for all n >= n_0:
        every n-point set in R^2 has at most floor(n*(n - 3)/6) + 1 exact 3-rich lines.

Performs 100% exact rational projective geometry (fractions.Fraction, zero floats):
  1. Verifies exact rational Burr-Grunbaum-Sloane cubic-curve configurations via
     Tate normal form rational torsion subgroups E(Q)_tors ~= Z/nZ for n in {6, 8, 10, 12},
     attaining the exact Green-Tao bound floor(n*(n - 3)/6) + 1:
       n=6 -> 4 lines, n=8 -> 7 lines, n=10 -> 12 lines, n=12 -> 19 lines,
     with ZERO 4-rich lines and exact double-counting sum C(k,2)*N_k == C(n,2).
  2. Verifies the classic n = 9 Pappus-type 10-line rational configuration
     (attaining floor(9*6/6) + 1 = 10 exact 3-rich lines, zero 4-rich lines).
  3. Verifies the small-n exception n = 7 noted in Green & Tao (orchard-new.tex, Section 1):
     a triangle + 3 side midpoints + centroid has 6 exact 3-rich lines > 5 = floor(7*4/6) + 1.
  4. Verifies the field-dependence loophole (R^2 vs F_p^2 / C^2): the affine plane F_3^2
     (9 points, isomorphic to the Hesse configuration of 9 inflection points in CP^2)
     spans 12 exact 3-rich lines, strictly exceeding the real maximum 10.
"""

from __future__ import annotations

from fractions import Fraction
import math

ProjPoint = tuple[Fraction, Fraction, Fraction]


def normalize_proj(p: ProjPoint) -> ProjPoint:
    x, y, z = p
    for coord in (z, y, x):
        if coord != 0:
            return (x / coord, y / coord, z / coord)
    raise ValueError("Zero projective vector")


def line_through(p: ProjPoint, q: ProjPoint) -> ProjPoint:
    a = p[1] * q[2] - p[2] * q[1]
    b = p[2] * q[0] - p[0] * q[2]
    c = p[0] * q[1] - p[1] * q[0]
    return normalize_proj((a, b, c))


def count_k_rich_lines(pts: list[ProjPoint]) -> dict[int, int]:
    """Exact count of k-rich projective lines in Q P^2, verifying double-counting."""
    norm_pts = [normalize_proj(p) for p in pts]
    n = len(norm_pts)
    assert len(set(norm_pts)) == n, "Duplicate points"
    line_to_pts: dict[ProjPoint, set[int]] = {}
    for i in range(n):
        for j in range(i + 1, n):
            ell = line_through(norm_pts[i], norm_pts[j])
            s = line_to_pts.setdefault(ell, set())
            s.add(i)
            s.add(j)
    hist: dict[int, int] = {}
    for s in line_to_pts.values():
        k = len(s)
        hist[k] = hist.get(k, 0) + 1
    assert sum(math.comb(k, 2) * cnt for k, cnt in hist.items()) == math.comb(n, 2)
    return hist


def tate_torsion_points(c: Fraction, b: Fraction, expected_order: int) -> list[ProjPoint]:
    """Generate the exact rational torsion subgroup <(0, 0)> on y^2 + (1-c)xy - by = x^3 - bx^2."""
    a1 = 1 - c
    a2 = -b
    a3 = -b

    def add(p: tuple[Fraction, Fraction] | None, q: tuple[Fraction, Fraction] | None):
        if p is None:
            return q
        if q is None:
            return p
        x1, y1 = p
        x2, y2 = q
        if x1 == x2 and y1 + y2 + a1 * x1 + a3 == 0:
            return None
        if p == q:
            lam = (3 * x1 * x1 + 2 * a2 * x1 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
        else:
            lam = (y2 - y1) / (x2 - x1)
        x3 = lam * lam + a1 * lam - a2 - x1 - x2
        y3 = -(lam + a1) * x3 - (y1 - lam * x1) - a3
        return (x3, y3)

    gen = (Fraction(0), Fraction(0))
    pts: list[ProjPoint] = [(Fraction(0), Fraction(1), Fraction(0))]  # point at infinity [0:1:0]
    cur: tuple[Fraction, Fraction] | None = gen
    while cur is not None:
        x, y = cur
        # Verify point lies on curve
        assert y * y + a1 * x * y + a3 * y == x**3 + a2 * x * x
        pts.append((x, y, Fraction(1)))
        cur = add(cur, gen)
    assert len(pts) == expected_order, f"Expected order {expected_order}, got {len(pts)}"
    return pts


def bgs_bound(n: int) -> int:
    return (n * (n - 3)) // 6 + 1


def main() -> None:
    # 1. Exact rational cubic-curve configurations via Tate torsion Z/nZ for n in {6, 8, 10, 12}
    tate_cases = [
        (6, Fraction(1), Fraction(2)),
        (8, Fraction(3, 2), Fraction(3)),
        (10, Fraction(6), Fraction(24)),
        (12, Fraction(2), Fraction(10, 3)),
    ]
    for n, c, b in tate_cases:
        pts = tate_torsion_points(c, b, n)
        hist = count_k_rich_lines(pts)
        n3 = hist.get(3, 0)
        assert max(hist.keys()) == 3, f"Unexpected >=4-rich line for n={n}: {hist}"
        assert n3 == bgs_bound(n), f"n={n}: got {n3}, expected {bgs_bound(n)}"
        print(f"[PASS] n={n} rational elliptic torsion Z/{n}Z: N_3={n3} == floor({n}*({n}-3)/6)+1 (hist={hist})")

    # 2. Classic n = 9 symmetric Pappus 10-line integer configuration (Sylvester 1868 / BGS 1974)
    pappus_10_exact = [
        (Fraction(-2), Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(1)),
        (Fraction(2), Fraction(1), Fraction(1)),
        (Fraction(-2), Fraction(-1), Fraction(1)),
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(2), Fraction(-1), Fraction(1)),
        (Fraction(-1), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(1)),
    ]
    hist9 = count_k_rich_lines(pappus_10_exact)
    assert max(hist9.keys()) == 3 and hist9[3] == 10 == bgs_bound(9)
    print(f"[PASS] n=9 symmetric Pappus configuration in Z^2: N_3={hist9[3]} == floor(9*6/6)+1 (hist={hist9})")

    # 3. Small-n exception n = 7 (Green & Tao, orchard-new.tex Section 1): N_3 = 6 > 5 = bgs_bound(7)
    exc_7 = [
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(6), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(6), Fraction(1)),
        (Fraction(3), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(3), Fraction(1)),
        (Fraction(3), Fraction(3), Fraction(1)),
        (Fraction(2), Fraction(2), Fraction(1)),
    ]
    hist7 = count_k_rich_lines(exc_7)
    assert max(hist7.keys()) == 3 and hist7[3] == 6 > bgs_bound(7)
    print(f"[PASS] n=7 small-n exception (triangle+midpoints+centroid): N_3={hist7[3]} > {bgs_bound(7)} = floor(7*4/6)+1")

    # 4. Field-dependence loophole: F_3^2 (Hesse configuration, n=9) has 12 exact 3-rich lines > 10 (real max)
    f3_pts = [(x, y) for x in range(3) for y in range(3)]
    f3_lines: set[frozenset[tuple[int, int]]] = set()
    for i in range(9):
        for j in range(i + 1, 9):
            x1, y1 = f3_pts[i]
            x2, y2 = f3_pts[j]
            dx, dy = (x2 - x1) % 3, (y2 - y1) % 3
            line = frozenset(((x1 + t * dx) % 3, (y1 + t * dy) % 3) for t in range(3))
            f3_lines.add(line)
    assert len(f3_lines) == 12 and all(len(l) == 3 for l in f3_lines)
    print("[PASS] Field-dependence check: Hesse configuration F_3^2 (n=9) has 12 > 10 exact 3-rich lines (must specify R^2)")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
