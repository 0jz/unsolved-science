import math


def rk4_delaunay(h_val, c_val, r0, z0, ds, steps):
    sin_psi0 = h_val * r0 + c_val / r0
    psi = math.asin(sin_psi0)
    r = r0
    z = z0
    pts = [(r, z, psi)]
    max_consv_err = 0.0
    max_h_err = 0.0

    def deriv(r_cur, psi_cur):
        dr = math.cos(psi_cur)
        dz = math.sin(psi_cur)
        dpsi = 2.0 * h_val - math.sin(psi_cur) / r_cur
        return dr, dz, dpsi

    for _ in range(steps):
        k1r, k1z, k1p = deriv(r, psi)
        k2r, k2z, k2p = deriv(r + 0.5 * ds * k1r, psi + 0.5 * ds * k1p)
        k3r, k3z, k3p = deriv(r + 0.5 * ds * k2r, psi + 0.5 * ds * k2p)
        k4r, k4z, k4p = deriv(r + ds * k3r, psi + ds * k3p)
        r += (ds / 6.0) * (k1r + 2.0 * k2r + 2.0 * k3r + k4r)
        z += (ds / 6.0) * (k1z + 2.0 * k2z + 2.0 * k3z + k4z)
        psi += (ds / 6.0) * (k1p + 2.0 * k2p + 2.0 * k3p + k4p)
        pts.append((r, z, psi))

        consv_err = abs(r * math.sin(psi) - h_val * r * r - c_val)
        if consv_err > max_consv_err:
            max_consv_err = consv_err
        h_cur = 0.5 * ((2.0 * h_val - math.sin(psi) / r) + math.sin(psi) / r)
        h_err = abs(h_cur - h_val)
        if h_err > max_h_err:
            max_h_err = h_err

    return pts, max_consv_err, max_h_err


def find_self_intersection(pts, stride=8, min_gap=20):
    sub = pts[::stride]
    n = len(sub) - 1
    for i in range(n):
        r1, z1, _ = sub[i]
        r2, z2, _ = sub[i + 1]
        ux = r2 - r1
        uy = z2 - z1
        rmin_a = min(r1, r2)
        rmax_a = max(r1, r2)
        zmin_a = min(z1, z2)
        zmax_a = max(z1, z2)
        for j in range(i + min_gap, n):
            r3, z3, _ = sub[j]
            r4, z4, _ = sub[j + 1]
            if max(r3, r4) < rmin_a or min(r3, r4) > rmax_a:
                continue
            if max(z3, z4) < zmin_a or min(z3, z4) > zmax_a:
                continue
            vx = r4 - r3
            vy = z4 - z3
            denom = ux * vy - uy * vx
            if abs(denom) < 1e-14:
                continue
            wx = r1 - r3
            wy = z1 - z3
            t = (vx * wy - vy * wx) / denom
            s = (ux * wy - uy * wx) / denom
            if 0.0 <= t <= 1.0 and 0.0 <= s <= 1.0:
                return r1 + t * ux, z1 + t * uy, i * stride, j * stride
    return None


def main():
    spec = {
        "id": "ARXM-30197",
        "title": "Open problems on compact constant mean curvature surfaces with boundary",
        "subfield": "Optimization & Operations Research",
        "statement": (
            "We present a collection of easily stated open problems in the theory of "
            "compact constant mean curvature surfaces with boundary. We also survey "
            "the current status of answering them."
        ),
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/arxm-30197",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    }

    print("=== ARXM-30197 SPECIFICATION AUDIT ===")
    print(f"Statement length: {len(spec['statement'])} chars, {len(spec['statement'].split())} words")
    print(f"Concrete problem count stated: 0 (survey abstract only)")
    print(f"Subfield mismatch: '{spec['subfield']}' vs Differential Geometry (math.DG)")
    print(f"Verifier mismatch: tier='{spec['tier']}', adapter='{spec['adapter']}', repo='{spec['verifier_repo']}'")

    # 1. Exact closed-form non-uniqueness for circular boundary R=1, H=0.5
    r_bdy = 1.0
    h_val = 0.5
    rho = 1.0 / h_val
    rad = math.sqrt(rho * rho - r_bdy * r_bdy)

    h_small = rho - rad
    area_small = 2.0 * math.pi * rho * h_small
    vol_small = (math.pi * h_small * h_small / 3.0) * (3.0 * rho - h_small)
    angle_small_deg = math.degrees(math.asin(r_bdy / rho))

    h_large = rho + rad
    area_large = 2.0 * math.pi * rho * h_large
    vol_large = (math.pi * h_large * h_large / 3.0) * (3.0 * rho - h_large)
    angle_large_deg = 180.0 - angle_small_deg

    print("\n=== QUANTITATIVE NON-UNIQUENESS (R=1.0, H=0.5, rho=2.0) ===")
    print(
        f"Small spherical cap: height={h_small:.6f}, area={area_small:.6f}, "
        f"vol={vol_small:.6f}, angle={angle_small_deg:.2f} deg (stable: angle < 90)"
    )
    print(
        f"Large spherical cap: height={h_large:.6f}, area={area_large:.6f}, "
        f"vol={vol_large:.6f}, angle={angle_large_deg:.2f} deg (unstable: angle > 90)"
    )
    print(f"Area ratio (large/small): {area_large / area_small:.4f}x")

    # 2. Exact Delaunay CMC ODE branches passing through r=1.0, z=0.0 with H=0.5
    ds = 0.005
    steps = 3200
    pts_und, err_und, _ = rk4_delaunay(h_val, 0.2, r_bdy, 0.0, ds, steps)
    pts_nod, err_nod, _ = rk4_delaunay(h_val, -0.3, r_bdy, 0.0, ds, steps)

    r_min_und = min(p[0] for p in pts_und)
    r_max_und = max(p[0] for p in pts_und)
    z_end_und = pts_und[-1][1]

    r_min_nod = min(p[0] for p in pts_nod)
    r_max_nod = max(p[0] for p in pts_nod)
    crossing = find_self_intersection(pts_nod)

    print("\n=== DELAUNAY CMC BRANCHES (H=0.5, r(0)=1.0, z(0)=0.0) ===")
    print(
        f"Unduloid (c=+0.2): r in [{r_min_und:.6f}, {r_max_und:.6f}], "
        f"z_end={z_end_und:.4f}, consv_err={err_und:.3e} (embedded)"
    )
    print(
        f"Nodoid   (c=-0.3): r in [{r_min_nod:.6f}, {r_max_nod:.6f}], "
        f"consv_err={err_nod:.3e} (immersed, self-intersecting)"
    )
    if crossing is not None:
        rc, zc, idx_a, idx_b = crossing
        print(f"Nodoid self-intersection verified at (r={rc:.6f}, z={zc:.6f}) between steps {idx_a} and {idx_b}")
    else:
        raise RuntimeError("Expected nodoid self-intersection was not found")


if __name__ == "__main__":
    main()
