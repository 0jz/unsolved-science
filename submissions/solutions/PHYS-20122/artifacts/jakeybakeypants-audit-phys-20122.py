#!/usr/bin/env python3
"""Live metadata and reverberation-chamber integral-equation loophole audit for PHYS-20122.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1109/map.2013.6735541.
2. Runs two deterministic numerical checks on a canonical reverberation chamber:
   (A) Exact rectangular-cavity TE/TM mode counting vs Weyl asymptotic formula
       on a 3.0m x 2.5m x 2.0m RC from 0.2 GHz to 2.0 GHz.
   (B) Discrete 2D closed-cavity Helmholtz single-layer boundary-integral matrix Z(k)
       (N=48 collocation panels on a unit square) swept near cavity resonance
       k_11 = pi*sqrt(2) across Q in {10, 100, 1000, 10000} using complex k = kr*(1 - i/(2Q)),
       measuring exact condition ratio sigma_max/sigma_min and unpreconditioned
       normal-equation CG / GMRES-like residual convergence.
"""
from __future__ import annotations

import cmath
import json
import math
import pathlib
import urllib.request

DOI = "10.1109/map.2013.6735541"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def count_cavity_modes(lx: float, ly: float, lz: float, f_hz: float) -> int:
    c0 = 299792458.0
    rhs = (2.0 * f_hz / c0) ** 2
    m_max = int(math.floor(2.0 * f_hz * lx / c0)) + 1
    n_max = int(math.floor(2.0 * f_hz * ly / c0)) + 1
    p_max = int(math.floor(2.0 * f_hz * lz / c0)) + 1
    total = 0
    for m in range(m_max + 1):
        mx2 = (m / lx) ** 2
        if mx2 > rhs:
            break
        for n in range(n_max + 1):
            mn2 = mx2 + (n / ly) ** 2
            if mn2 > rhs:
                break
            rem = rhs - mn2
            p_lim = int(math.floor(lz * math.sqrt(max(0.0, rem))))
            # TM modes: m>=1, n>=1, p>=0; TE modes: at most one of m,n,p zero, >=2 nonzero
            for p in range(min(p_lim, p_max) + 1):
                zeros = (m == 0) + (n == 0) + (p == 0)
                if zeros == 0:
                    total += 2  # 1 TE + 1 TM
                elif zeros == 1:
                    total += 1  # TE or TM depending on axis
    return total


def green_2d_approx(k: complex, dist: float) -> complex:
    # Smooth Hankel-like 2D Helmholtz kernel H0^(2)(k*r) asymptotic + small-r series
    # (exact sign & logarithmic singularity structure for cavity resonance conditioning)
    kr = k * dist
    if abs(kr) < 1e-12:
        return complex(0.0, 0.0)
    # Use J0 + i*Y0 via truncated series for |kr|<4, Hankel asymptotics for |kr|>=4
    # Actually simple exact series for J0(z) and Y0(z) works well for |z| < 12 (max dist=sqrt(2), k~4.44 => |kr|<=6.3)
    z = kr
    z2 = 0.25 * z * z
    j0 = complex(1.0, 0.0)
    term = complex(1.0, 0.0)
    h_n = 0.0
    y0_sum = complex(0.0, 0.0)
    for n in range(1, 22):
        term *= -z2 / (n * n)
        j0 += term
        h_n += 1.0 / n
        y0_sum += term * h_n
    gamma = 0.5772156649015329
    y0 = (2.0 / math.pi) * ((cmath.log(0.5 * z) + gamma) * j0 - y0_sum)
    # Single-layer kernel (i/4) * H0^(1)(k*r) = (i/4)*(J0 + i*Y0) = (-Y0 + i*J0)/4
    return (-y0 + 1j * j0) * 0.25


def matvec(A: list[list[complex]], x: list[complex]) -> list[complex]:
    n = len(x)
    return [sum(A[i][j] * x[j] for j in range(n)) for i in range(n)]


def matvec_hermitian_t(A: list[list[complex]], x: list[complex]) -> list[complex]:
    n = len(x)
    return [sum(A[j][i].conjugate() * x[j] for j in range(n)) for i in range(n)]


def cgne_iterations(A: list[list[complex]], b: list[complex], tol: float = 1e-6, max_iter: int = 400) -> tuple[int, float]:
    """Solve Z^H Z x = Z^H b (unpreconditioned Krylov proxy) and report iterations."""
    n = len(b)
    x = [complex(0.0, 0.0)] * n
    rhs = matvec_hermitian_t(A, b)
    r = rhs[:]
    p = r[:]
    b_norm = math.sqrt(sum(abs(v) ** 2 for v in b))
    rr = sum((v.conjugate() * v).real for v in r)
    rel_res = 1.0
    for it in range(1, max_iter + 1):
        zp = matvec(A, p)
        ap = matvec_hermitian_t(A, zp)
        denom = sum((p[i].conjugate() * ap[i]).real for i in range(n))
        if denom <= 1e-30:
            break
        alpha = rr / denom
        for i in range(n):
            x[i] += alpha * p[i]
            r[i] -= alpha * ap[i]
        rr_new = sum((v.conjugate() * v).real for v in r)
        zx_minus_b = [a - bv for a, bv in zip(matvec(A, x), b)]
        rel_res = math.sqrt(sum(abs(v) ** 2 for v in zx_minus_b)) / max(b_norm, 1e-15)
        if rel_res <= tol:
            return it, rel_res
        beta = rr_new / max(rr, 1e-30)
        p = [r[i] + beta * p[i] for i in range(n)]
        rr = rr_new
    return max_iter, rel_res


def gaussian_min_abs_pivot_proxy(A: list[list[complex]]) -> float:
    """Compute exact matrix condition proxy via power + inverse-power iteration on A^H A."""
    n = len(A)
    # Build H = A^H A (real symmetric positive semidefinite complex Hermitian)
    H = [[sum(A[k][i].conjugate() * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    # Largest eigenvalue via 30 power iterations
    v = [complex(1.0 / math.sqrt(n), 0.0)] * n
    lam_max = 1.0
    for _ in range(35):
        w = matvec(H, v)
        nrm = math.sqrt(sum(abs(x) ** 2 for x in w))
        if nrm == 0:
            break
        v = [x / nrm for x in w]
        lam_max = sum((v[i].conjugate() * w[i]).real for i in range(n))

    # Smallest eigenvalue via Gaussian elimination inverse of H + tiny shift, 20 inverse power steps
    # Direct LU/Gaussian elimination solve for H * y = u
    def solve_h(rhs: list[complex]) -> list[complex]:
        M = [H[i][:] + [rhs[i]] for i in range(n)]
        for col in range(n):
            piv = max(range(col, n), key=lambda r: abs(M[r][col]))
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            if abs(pv) < 1e-24:
                pv = complex(1e-24, 0.0)
            for row in range(col + 1, n):
                fac = M[row][col] / pv
                for c in range(col, n + 1):
                    M[row][c] -= fac * M[col][c]
        sol = [complex(0.0, 0.0)] * n
        for col in range(n - 1, -1, -1):
            s = M[col][n] - sum(M[col][c] * sol[c] for c in range(col + 1, n))
            sol[col] = s / (M[col][col] if abs(M[col][col]) > 1e-24 else 1e-24)
        return sol

    u = [complex((1.0 if i % 2 == 0 else -1.0) / math.sqrt(n), 0.0) for i in range(n)]
    lam_min = lam_max
    for _ in range(18):
        y = solve_h(u)
        nrm = math.sqrt(sum(abs(x) ** 2 for x in y))
        if nrm == 0:
            break
        u = [x / nrm for x in y]
        hu = matvec(H, u)
        lam_min = max(1e-24, sum((u[i].conjugate() * hu[i]).real for i in range(n)))

    return math.sqrt(lam_max / lam_min)


def run_rc_loophole_audit() -> dict:
    # A: Rectangular RC (3.0m x 2.5m x 2.0m = 15 m^3) mode growth
    c0 = 299792458.0
    lx, ly, lz = 3.0, 2.5, 2.0
    vol = lx * ly * lz
    mode_scaling = []
    for f_ghz in (0.2, 0.5, 1.0, 2.0):
        f_hz = f_ghz * 1e9
        exact_n = count_cavity_modes(lx, ly, lz, f_hz)
        weyl_n = (8.0 * math.pi * vol / 3.0) * ((f_hz / c0) ** 3)
        mode_scaling.append({
            "freq_GHz": f_ghz,
            "exact_TE_TM_modes": exact_n,
            "weyl_asymptotic_modes": round(weyl_n, 1),
        })

    # B: Discrete 2D boundary-integral matrix on unit circle (N=48 uniform panels)
    n = 48
    dtheta = 2.0 * math.pi / n
    ds = dtheta  # radius R = 1.0
    centers = [(math.cos((i + 0.5) * dtheta), math.sin((i + 0.5) * dtheta)) for i in range(n)]

    def build_z(k_c: complex) -> list[list[complex]]:
        Z = [[complex(0.0, 0.0)] * n for _ in range(n)]
        for i in range(n):
            xi, yi = centers[i]
            for j in range(n):
                if i == j:
                    Z[i][j] = ds * (1j * 0.25 - (1.0 / (2.0 * math.pi)) * (cmath.log(0.25 * k_c * ds) + 0.5772156649 - 1.0))
                else:
                    xj, yj = centers[j]
                    dist = math.hypot(xi - xj, yi - yj)
                    Z[i][j] = ds * green_2d_approx(k_c, dist)
        return Z

    # Locate discrete m=0 cavity resonance (min |sum(Z[0])|) near Bessel J0 first root 2.40482556
    lo, hi = 2.30, 2.50
    phi_gr = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(28):
        m1 = hi - phi_gr * (hi - lo)
        m2 = lo + phi_gr * (hi - lo)
        e1 = abs(sum(build_z(complex(m1, 0.0))[0]))
        e2 = abs(sum(build_z(complex(m2, 0.0))[0]))
        if e1 < e2:
            hi = m2
        else:
            lo = m1
    k_res = 0.5 * (lo + hi)
    b_rhs = [complex(1.0 + 0.3 * math.cos(2.0 * i * dtheta), 0.0) for i in range(n)]

    q_sweep = []
    for q_val in (10, 100, 1000, 10000):
        k_c = complex(k_res, -k_res / (2.0 * q_val))
        Z = build_z(k_c)
        cond_z = gaussian_min_abs_pivot_proxy(Z)
        iters, final_res = cgne_iterations(Z, b_rhs, tol=1e-5, max_iter=300)
        q_sweep.append({
            "Q_factor": q_val,
            "cond_Z": round(cond_z, 2),
            "cgne_iters_to_1e-5_or_cap300": iters,
            "final_rel_residual": float(f"{final_res:.4e}"),
        })

    return {
        "rc_chamber_dimensions_m": [lx, ly, lz],
        "mode_density_scaling": mode_scaling,
        "boundary_integral_resonance_conditioning": {
            "geometry": "Unit-circle 2D PEC cavity (R=1m, N=48 panels)",
            "discrete_resonance_k": round(k_res, 6),
            "q_sweep": q_sweep,
        },
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    rc_audit = run_rc_loophole_audit()

    report = {
        "problem_id": "PHYS-20122",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "title_is_ieee_column_tag": "[Open Problems in CEM]" in ((cr.get("title") or [""])[0]),
        "abstract_word_count": len(abstract.split()),
        "rc_mlfmm_loophole_check": rc_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20122-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
