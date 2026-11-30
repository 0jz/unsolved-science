#!/usr/bin/env python3
"""Live metadata and Multiscale GFEM / FFM loophole audit for PHYS-20136.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1016/j.compstruct.2016.10.039.
2. Runs two deterministic numerical checks:
   (A) 1D GFEM vs Stable GFEM (SGFEM) stiffness condition number kappa(K) under
       fixed geometric enrichment zone [0, 0.25] with singular psi(x) = sqrt(x)
       for mesh sizes N in {8, 16, 32, 64}.
   (B) Leguillon Finite Fracture Mechanics (FFM) coupled stress-energy failure
       prediction vs naive Kirsch point-stress (Kt=3) across hole radii R/l_mat.
"""
from __future__ import annotations

import json
import math
import pathlib
import urllib.request

DOI = "10.1016/j.compstruct.2016.10.039"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def solve_sym_cond(K: list[list[float]]) -> float:
    """Compute kappa(K) = lam_max / lam_min for SPD matrix K via power + inverse-power."""
    n = len(K)

    def mv(v: list[float]) -> list[float]:
        return [sum(K[i][j] * v[j] for j in range(n)) for i in range(n)]

    # Power iteration for lam_max
    v = [1.0 / math.sqrt(n)] * n
    lam_max = 1.0
    for _ in range(50):
        w = mv(v)
        nrm = math.sqrt(sum(x * x for x in w))
        if nrm == 0.0:
            break
        v = [x / nrm for x in w]
        lam_max = sum(v[i] * mv(v)[i] for i in range(n))

    # Cholesky / Gaussian solve for inverse power
    def solve_k(rhs: list[float]) -> list[float]:
        M = [K[i][:] + [rhs[i]] for i in range(n)]
        for col in range(n):
            piv = max(range(col, n), key=lambda r: abs(M[r][col]))
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            if abs(pv) < 1e-18:
                pv = 1e-18 if pv >= 0 else -1e-18
            for row in range(col + 1, n):
                fac = M[row][col] / pv
                for c in range(col, n + 1):
                    M[row][c] -= fac * M[col][c]
        sol = [0.0] * n
        for col in range(n - 1, -1, -1):
            s = M[col][n] - sum(M[col][c] * sol[c] for c in range(col + 1, n))
            pv = M[col][col]
            sol[col] = s / (pv if abs(pv) > 1e-18 else 1e-18)
        return sol

    u = [(1.0 if i % 2 == 0 else -1.0) / math.sqrt(n) for i in range(n)]
    lam_min = lam_max
    for _ in range(30):
        y = solve_k(u)
        nrm = math.sqrt(sum(x * x for x in y))
        if nrm == 0.0:
            break
        u = [x / nrm for x in y]
        ku = mv(u)
        lam_min = max(1e-18, abs(sum(u[i] * ku[i] for i in range(n))))

    return lam_max / lam_min


def build_1d_gfem_stiffness(n_elem: int, stable: bool) -> list[list[float]]:
    """Assemble 1D (-u'' = f, u(0)=u(1)=0) stiffness matrix with enrichment psi(x)=sqrt(x) on nodes x <= 0.25."""
    h = 1.0 / n_elem
    # Standard DOFs: interior nodes 1..n_elem-1 (indices 0..n_elem-2)
    std_nodes = list(range(1, n_elem))
    # Enriched nodes: i where x_i <= 0.25 and i >= 1
    enr_nodes = [i for i in std_nodes if i * h <= 0.25 + 1e-12]
    n_std = len(std_nodes)
    n_tot = n_std + len(enr_nodes)
    enr_map = {node: n_std + k for k, node in enumerate(enr_nodes)}
    std_map = {node: k for k, node in enumerate(std_nodes)}

    K = [[0.0] * n_tot for _ in range(n_tot)]
    # 6-point Gauss-Legendre on [0, 1]
    gp = [0.03376524, 0.16939531, 0.38069041, 0.61930959, 0.83060469, 0.96623476]
    gw = [0.08566225, 0.18038079, 0.23395697, 0.23395697, 0.18038079, 0.08566225]

    for e in range(n_elem):
        x0 = e * h
        x1 = (e + 1) * h
        p0 = math.sqrt(x0)
        p1 = math.sqrt(x1)
        # Local basis functions active on element e
        local_dofs: list[int] = []
        if e in std_map:
            local_dofs.append(std_map[e])
        if (e + 1) in std_map:
            local_dofs.append(std_map[e + 1])
        if e in enr_map:
            local_dofs.append(enr_map[e])
        if (e + 1) in enr_map:
            local_dofs.append(enr_map[e + 1])

        for xi, w in zip(gp, gw):
            x = x0 + xi * h
            dx = w * h
            n0 = 1.0 - xi
            n1 = xi
            dn0 = -1.0 / h
            dn1 = 1.0 / h
            psi = math.sqrt(max(x, 1e-14))
            dpsi = 0.5 / math.sqrt(max(x, 1e-14))
            if stable:
                i_psi = n0 * p0 + n1 * p1
                di_psi = (p1 - p0) / h
                mod_psi = psi - i_psi
                dmod_psi = dpsi - di_psi
            else:
                mod_psi = psi
                dmod_psi = dpsi

            grads: dict[int, float] = {}
            if e in std_map:
                grads[std_map[e]] = dn0
            if (e + 1) in std_map:
                grads[std_map[e + 1]] = dn1
            if e in enr_map:
                grads[enr_map[e]] = dn0 * mod_psi + n0 * dmod_psi
            if (e + 1) in enr_map:
                grads[enr_map[e + 1]] = dn1 * mod_psi + n1 * dmod_psi

            for d1 in local_dofs:
                g1 = grads[d1]
                for d2 in local_dofs:
                    K[d1][d2] += g1 * grads[d2] * dx
    return K


def jacobi_scale(K: list[list[float]]) -> list[list[float]]:
    n = len(K)
    inv_sqrt_d = [1.0 / math.sqrt(max(K[i][i], 1e-30)) for i in range(n)]
    return [[K[i][j] * inv_sqrt_d[i] * inv_sqrt_d[j] for j in range(n)] for i in range(n)]


def run_gfem_ffm_audit() -> dict:
    # Check A: Jacobi-preconditioned GFEM vs SGFEM conditioning (Babuska-Banerjee 2012)
    cond_table = []
    for n_elem in (8, 16, 32, 64):
        k_gfem = jacobi_scale(build_1d_gfem_stiffness(n_elem, stable=False))
        k_sgfem = jacobi_scale(build_1d_gfem_stiffness(n_elem, stable=True))
        c_gfem = solve_sym_cond(k_gfem)
        c_sgfem = solve_sym_cond(k_sgfem)
        cond_table.append({
            "n_elements": n_elem,
            "dofs": len(k_gfem),
            "jacobi_cond_standard_GFEM": float(f"{c_gfem:.3e}"),
            "jacobi_cond_stable_SGFEM": float(f"{c_sgfem:.3e}"),
            "gfem_over_sgfem_cond_ratio": round(c_gfem / c_sgfem, 2),
        })

    # Check B: Leguillon coupled FFM open-hole plate size effect
    # Normalized variables: s = sigma_inf / sigma_c, r_tilde = R / l_mat, x = a / R (crack length / radius)
    # Kirsch stress along ligament (r = R*(1+u)): K_t(u) = 0.5*(2 + (1+u)^(-2) + 3*(1+u)^(-4))
    # Stress criterion across [0, x]: min_{u in [0, x]} s * K_t(u) >= 1 => s >= 1 / K_t(x)
    # Bowie-approximate symmetric double-crack ERR: G_bar(x) = (1/x) int_0^x pi * r_tilde * u * F(u)^2 du * s^2 >= 1
    # where F(u) = 1.1215 + 2.24*(1 / (1 + u)^2 - 0.5) approximation? Use classic Bowie fit:
    # F_bowie(u) = (0.865 / (0.324 + u) + 0.681) / (1.0 + u) or simpler accurate Tada-Paris fit:
    # For symmetric edge cracks from circular hole: F(u) = 1.0 + 0.358/(1+u) + 1.425/(1+u)^2 - 1.578/(1+u)^3 + 2.156/(1+u)^4
    #Wait: at u->0 (edge crack at Kt=3 boundary), sigma_local = 3*s, so K_I = 1.1215 * (3*s) * sqrt(pi * a) => F(u->0) = 3.3645!
    # Check formula: 1.0 + 0.358 + 1.425 - 1.578 + 2.156 = 3.361 (exact Bowie limit 3.365 at u->0, -> 1.0 as u->inf!)
    def f_bowie(u: float) -> float:
        t = 1.0 / (1.0 + u)
        return 1.0 + 0.358 * t + 1.425 * t * t - 1.578 * (t ** 3) + 2.156 * (t ** 4)

    def kt_kirsch(u: float) -> float:
        t = 1.0 / (1.0 + u)
        return 0.5 * (2.0 + t * t + 3.0 * (t ** 4))

    ffm_size_effect = []
    for r_over_lmat in (0.2, 0.5, 2.0, 10.0):
        best_s = float("inf")
        best_a_over_r = 0.0
        # Grid over x = a/R from 0.005 to 5.0
        n_x = 1000
        du = 5.0 / n_x
        cum_int = 0.0
        for step in range(1, n_x + 1):
            u_mid = (step - 0.5) * du
            x = step * du
            cum_int += math.pi * r_over_lmat * u_mid * (f_bowie(u_mid) ** 2) * du
            g_avg_coeff = cum_int / x  # G_bar / (s^2 * G_c)
            s_energy = 1.0 / math.sqrt(g_avg_coeff)
            s_stress = 1.0 / kt_kirsch(x)
            s_coupled = max(s_stress, s_energy)
            if s_coupled < best_s:
                best_s = s_coupled
                best_a_over_r = x

        point_stress_limit = 1.0 / 3.0  # Kt = 3 at notch root
        ffm_size_effect.append({
            "R_over_l_mat": r_over_lmat,
            "FFM_failure_stress_over_sigma_c": round(best_s, 4),
            "critical_crack_jump_a_over_R": round(best_a_over_r, 4),
            "naive_point_stress_over_sigma_c": round(point_stress_limit, 4),
            "point_stress_underprediction_factor": round(best_s / point_stress_limit, 2),
        })

    return {
        "gfem_vs_sgfem_conditioning": cond_table,
        "ffm_open_hole_size_effect": ffm_size_effect,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    gfem_audit = run_gfem_ffm_audit()

    report = {
        "problem_id": "PHYS-20136",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "pages": cr.get("page"),
        "crossref_published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "has_openalex_abstract": bool(oa.get("abstract_inverted_index")),
        "gfem_ffm_loophole_check": gfem_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20136-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
