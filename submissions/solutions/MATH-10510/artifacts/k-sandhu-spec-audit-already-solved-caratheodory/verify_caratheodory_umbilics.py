#!/usr/bin/env python3
"""Independent verification script for MATH-10510 spec_audit.

Verifies exact principal curvatures, umbilic loci (kappa_1 = kappa_2), and
Poincare-Hopf umbilic index sums on smooth closed convex surfaces in R^3,
providing concrete context for the Caratheodory conjecture (at least 2 umbilic
points on every smooth closed convex surface in R^3; proved for C^{3+alpha} / C^4
surfaces by Brendan Guilfoyle and Wilhelm Klingenberg, arXiv:0808.0851):
1. Triaxial ellipsoid x^2/a^2 + y^2/b^2 + z^2/c^2 = 1 (a > b > c > 0):
   - Computes exact shape operator eigenvalues (kappa_1, kappa_2) from the
     Weingarten map of the implicit level set F(x,y,z) = 0.
   - Verifies exact equality kappa_1 == kappa_2 == a*c / b^3 at all 4 canonical
     umbilic points (+-a*sqrt((a^2-b^2)/(a^2-c^2)), 0, +-c*sqrt((b^2-c^2)/(a^2-c^2))).
   - Numerically computes the winding index of the principal direction line field
     around each umbilic, confirming index = +1/2 at each of the 4 umbilics
     (total Poincare-Hopf sum = 4 * (1/2) = 2 = chi(S^2)).
2. Axisymmetric oblate and prolate spheroids (a = b != c):
   - Verifies kappa_1 == kappa_2 at the 2 poles (0, 0, +-c) and strict inequality
     kappa_1 > kappa_2 at all non-polar latitudes, with index = +1 at each pole
     (total sum = 2 * 1 = 2 = chi(S^2)), attaining Caratheodory's sharp bound of 2.
"""

from __future__ import annotations

import math
from typing import Tuple

Vec3 = Tuple[float, float, float]


def ellipsoid_principal_curvatures(
    x: float, y: float, z: float, a: float, b: float, c: float
) -> Tuple[float, float, Vec3, Vec3]:
    """Compute exact principal curvatures (kappa_1 >= kappa_2) and unit principal directions
    on the ellipsoid F(x,y,z) = x^2/a^2 + y^2/b^2 + z^2/c^2 - 1 = 0."""
    # Gradient g = (2x/a^2, 2y/b^2, 2z/c^2); outward unit normal N = g / |g|
    gx, gy, gz = x / (a * a), y / (b * b), z / (c * c)
    gn = math.sqrt(gx * gx + gy * gy + gz * gz)
    nx, ny, nz = gx / gn, gy / gn, gz / gn

    # Orthonormal tangent frame (e1, e2) orthogonal to N
    ref = (1.0, 0.0, 0.0) if abs(nx) < 0.8 else (0.0, 1.0, 0.0)
    # e1 = normalize(ref - (ref.N) N)
    d = ref[0] * nx + ref[1] * ny + ref[2] * nz
    e1 = (ref[0] - d * nx, ref[1] - d * ny, ref[2] - d * nz)
    e1n = math.sqrt(e1[0] ** 2 + e1[1] ** 2 + e1[2] ** 2)
    e1 = (e1[0] / e1n, e1[1] / e1n, e1[2] / e1n)
    # e2 = N x e1
    e2 = (
        ny * e1[2] - nz * e1[1],
        nz * e1[0] - nx * e1[2],
        nx * e1[1] - ny * e1[0],
    )

    # Second fundamental form II(u, v) = (u^T diag(1/a^2, 1/b^2, 1/c^2) v) / |g|
    # (for inward normal -N so principal curvatures are positive on convex ellipsoid)
    def shape_bilin(u: Vec3, v: Vec3) -> float:
        return (u[0] * v[0] / (a * a) + u[1] * v[1] / (b * b) + u[2] * v[2] / (c * c)) / gn

    s11 = shape_bilin(e1, e1)
    s12 = shape_bilin(e1, e2)
    s22 = shape_bilin(e2, e2)

    tr = s11 + s22
    disc = math.sqrt(max(0.0, (s11 - s22) ** 2 + 4.0 * s12 * s12))
    k1 = 0.5 * (tr + disc)
    k2 = 0.5 * (tr - disc)

    # Eigenvector for k1 in (e1, e2) basis
    if abs(s12) > 1e-15 or abs(s11 - k1) > 1e-15:
        vx, vy = s12, k1 - s11
        vn = math.hypot(vx, vy)
        if vn < 1e-15:
            vx, vy = 1.0, 0.0
        else:
            vx, vy = vx / vn, vy / vn
    else:
        vx, vy = 1.0, 0.0
    d1 = (vx * e1[0] + vy * e2[0], vx * e1[1] + vy * e2[1], vx * e1[2] + vy * e2[2])
    d2 = (-vy * e1[0] + vx * e2[0], -vy * e1[1] + vx * e2[1], -vy * e1[2] + vx * e2[2])
    return k1, k2, d1, d2


def compute_umbilic_index(
    p0: Vec3, a: float, b: float, c: float, radius: float = 1e-3, steps: int = 400
) -> float:
    """Compute the Poincare-Hopf index of the principal direction line field around an isolated umbilic p0."""
    # Construct tangent basis (t1, t2) at p0
    gx, gy, gz = p0[0] / (a * a), p0[1] / (b * b), p0[2] / (c * c)
    gn = math.sqrt(gx * gx + gy * gy + gz * gz)
    N = (gx / gn, gy / gn, gz / gn)
    ref = (0.0, 1.0, 0.0) if abs(N[1]) < 0.8 else (1.0, 0.0, 0.0)
    d = ref[0] * N[0] + ref[1] * N[1] + ref[2] * N[2]
    t1 = (ref[0] - d * N[0], ref[1] - d * N[1], ref[2] - d * N[2])
    t1n = math.sqrt(t1[0] ** 2 + t1[1] ** 2 + t1[2] ** 2)
    t1 = (t1[0] / t1n, t1[1] / t1n, t1[2] / t1n)
    t2 = (N[1] * t1[2] - N[2] * t1[1], N[2] * t1[0] - N[0] * t1[2], N[0] * t1[1] - N[1] * t1[0])

    # Trace small loop around p0 projected radially onto the ellipsoid
    angles = []
    for k in range(steps + 1):
        phi = 2.0 * math.pi * k / steps
        q = (
            p0[0] + radius * (math.cos(phi) * t1[0] + math.sin(phi) * t2[0]),
            p0[1] + radius * (math.cos(phi) * t1[1] + math.sin(phi) * t2[1]),
            p0[2] + radius * (math.cos(phi) * t1[2] + math.sin(phi) * t2[2]),
        )
        # Project radially onto ellipsoid
        s = math.sqrt((q[0] / a) ** 2 + (q[1] / b) ** 2 + (q[2] / c) ** 2)
        q = (q[0] / s, q[1] / s, q[2] / s)
        k1, k2, d1, _ = ellipsoid_principal_curvatures(q[0], q[1], q[2], a, b, c)
        assert k1 > k2 + 1e-9, "Loop point should not be umbilic"
        # Project d1 onto (t1, t2) plane; since it's a line field, double the angle (mod 2*pi)
        u1 = d1[0] * t1[0] + d1[1] * t1[1] + d1[2] * t1[2]
        u2 = d1[0] * t2[0] + d1[1] * t2[1] + d1[2] * t2[2]
        angles.append(2.0 * math.atan2(u2, u1))

    # Accumulate unwrapped angle change of 2*theta
    total_d2theta = 0.0
    for i in range(steps):
        diff = angles[i + 1] - angles[i]
        while diff > math.pi:
            diff -= 2.0 * math.pi
        while diff < -math.pi:
            diff += 2.0 * math.pi
        total_d2theta += diff
    # Winding index of line field = (Delta (2*theta)) / (4*pi)
    return total_d2theta / (4.0 * math.pi)


def main() -> None:
    print("=== MATH-10510 Verification: Caratheodory Conjecture (Guilfoyle & Klingenberg) ===")

    # 1. Triaxial ellipsoid (a=3, b=2, c=1): exactly 4 umbilics, each of index +1/2
    a, b, c = 3.0, 2.0, 1.0
    ux = a * math.sqrt((a * a - b * b) / (a * a - c * c))
    uz = c * math.sqrt((b * b - c * c) / (a * a - c * c))
    umbilics = [(sx * ux, 0.0, sz * uz) for sx in (-1.0, 1.0) for sz in (-1.0, 1.0)]
    expected_k = (a * c) / (b ** 3)
    idx_sum_triaxial = 0.0
    for p in umbilics:
        assert abs((p[0] / a) ** 2 + (p[1] / b) ** 2 + (p[2] / c) ** 2 - 1.0) < 1e-14
        k1, k2, _, _ = ellipsoid_principal_curvatures(p[0], p[1], p[2], a, b, c)
        assert abs(k1 - expected_k) < 1e-12 and abs(k2 - expected_k) < 1e-12
        idx = compute_umbilic_index(p, a, b, c)
        assert abs(idx - 0.5) < 1e-3, f"Expected index +1/2 at {p}, got {idx}"
        idx_sum_triaxial += idx
    assert abs(idx_sum_triaxial - 2.0) < 1e-2
    print(
        f"[PASS] Triaxial ellipsoid (a=3,b=2,c=1): 4 umbilics with exact kappa_1=kappa_2={expected_k:.6f}, "
        f"each index=+0.5, sum={idx_sum_triaxial:.4f} == chi(S^2)=2."
    )

    # 2. Axisymmetric spheroids (oblate a=b=2, c=1 and prolate a=b=1, c=2):
    #    exactly 2 umbilics at poles (0, 0, +-c), each of index +1 (sharp Caratheodory bound = 2)
    for label, (sa, sb, sc) in [("Oblate (2,2,1)", (2.0, 2.0, 1.0)), ("Prolate (1,1,2)", (1.0, 1.0, 2.0))]:
        idx_sum = 0.0
        for sz in (-1.0, 1.0):
            pole = (0.0, 0.0, sz * sc)
            k1, k2, _, _ = ellipsoid_principal_curvatures(pole[0], pole[1], pole[2], sa, sb, sc)
            assert abs(k1 - k2) < 1e-12
            idx = compute_umbilic_index(pole, sa, sb, sc)
            assert abs(idx - 1.0) < 1e-3, f"Expected index +1 at pole, got {idx}"
            idx_sum += idx
        # Verify non-polar latitudes are strictly non-umbilic
        for lat in (0.1, 0.5, 1.0, 1.4):
            px, py, pz = sa * math.cos(lat), 0.0, sc * math.sin(lat)
            k1, k2, _, _ = ellipsoid_principal_curvatures(px, py, pz, sa, sb, sc)
            assert k1 > k2 + 1e-6
        assert abs(idx_sum - 2.0) < 1e-2
        print(
            f"[PASS] {label} spheroid: exactly 2 umbilics at poles (sharp Caratheodory lower bound), "
            f"each index=+1.0, sum={idx_sum:.4f} == chi(S^2)=2."
        )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
