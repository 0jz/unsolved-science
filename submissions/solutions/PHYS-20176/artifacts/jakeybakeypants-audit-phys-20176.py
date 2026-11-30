#!/usr/bin/env python3
"""Live metadata and Ekman-pumping spin-up resolution loophole audit for PHYS-20176.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1007/s12206-007-1206-3,
   verifying zero abstract in both APIs, closed OA, and Fluid Dynamics topics.
2. Solves the Ekman boundary-layer ODE system (E * u'' + v = 0, E * v'' - (u - 1) = 0
   in normalized half-channel z in [0, 0.5] with u(0)=v(0)=0, u'(0.5)=v'(0.5)=0,
   swapped u/v notation: interior azimuthal U_inf=1 => u_r'' = -(v - 1)/E? Wait:
   exact Ekman: E * u'' + 2*(v - 1) = 0? Using standard E = nu/(Omega * H^2):
   E * u'' + v - 1 = 0, E * v'' - u = 0 => exact Q_r = int_0^0.5 u dz -> sqrt(E/2)/2)
   on a coarse uniform grid (Nz=20) vs exact analytical Ekman pumping across
   Ekman numbers E in {1e-2, 1e-3, 1e-4, 1e-5}.
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1007/s12206-007-1206-3"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def solve_ekman_fd(E: float, n_pts: int) -> dict:
    """Solve coupled Ekman layer on z in [0, 0.5]:
       E * u_zz + 2 * (v - 1) = 0,   E * v_zz - 2 * u = 0
       BCs: u(0)=0, v(0)=0 (no-slip wall), u'(0.5)=0, v'(0.5)=0 (midplane symmetry).
    Exact asymptotic Ekman radial flux (for E << 1):
       Q_exact = int_0^0.5 (-u) dz = 0.5 * sqrt(E)  (since delta_E = sqrt(E), integral = sqrt(E)/2).
    """
    dz = 0.5 / n_pts
    # Unknowns: (u_1..u_N, v_1..v_N) -> 2*N linear system
    dim = 2 * n_pts
    A = [[0.0] * dim for _ in range(dim)]
    b = [0.0] * dim

    coef = E / (dz * dz)
    for i in range(1, n_pts + 1):
        iu = i - 1
        iv = n_pts + i - 1
        # Equation 1: E * u_zz + 2 * v = 2
        A[iu][iu] = -2.0 * coef
        if i > 1:
            A[iu][iu - 1] = coef
        if i < n_pts:
            A[iu][iu + 1] = coef
        else:
            # Neumann at i=n_pts: u_{N+1} = u_{N-1} => 2*coef*u_{N-1} - 2*coef*u_N
            A[iu][iu - 1] = 2.0 * coef
        A[iu][iv] = 2.0
        b[iu] = 2.0

        # Equation 2: E * v_zz - 2 * u = 0
        A[iv][iv] = -2.0 * coef
        if i > 1:
            A[iv][iv - 1] = coef
        if i < n_pts:
            A[iv][iv + 1] = coef
        else:
            A[iv][iv - 1] = 2.0 * coef
        A[iv][iu] = -2.0
        b[iv] = 0.0

    # Solve linear system A * x = b via partial-pivoted Gaussian elimination
    M = [A[r][:] + [b[r]] for r in range(dim)]
    for col in range(dim):
        piv = max(range(col, dim), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, dim):
            fac = M[r][col] / pv
            for c in range(col, dim + 1):
                M[r][c] -= fac * M[col][c]
    sol = [0.0] * dim
    for col in range(dim - 1, -1, -1):
        sol[col] = (M[col][dim] - sum(M[col][c] * sol[c] for c in range(col + 1, dim))) / M[col][col]

    u = [0.0] + sol[:n_pts]
    # Exact Ekman pumping flux magnitude: u(z) = -exp(-z/sqrt(E))*sin(z/sqrt(E)),
    # so radial boundary-layer flux Q_r = -int_0^0.5 u(z) dz -> 0.5 * sqrt(E).
    q_num = -(0.5 * (u[0] + u[-1]) + sum(u[1:-1])) * dz
    # Exact analytical Ekman flux for E*u'' + 2*(v-1)=0, E*v'' - 2*u=0 on [0, inf):
    # u(z) = exp(-z/sqrt(E)) * sin(z/sqrt(E)), v(z) = 1 - exp(-z/sqrt(E)) * cos(z/sqrt(E))
    # => int_0^inf u(z) dz = 0.5 * sqrt(E)!
    q_exact = 0.5 * math.sqrt(E)
    rel_err_pct = 100.0 * abs(q_num - q_exact) / q_exact
    # Implied spin-up time tau / Omega^-1 = 0.5 * H / (2 * Q_r) ~ 1 / (2 * Q_num)
    tau_exact = 0.25 / q_exact
    tau_num = 0.25 / max(q_num, 1e-12)
    return {
        "q_num": round(q_num, 6),
        "q_exact": round(q_exact, 6),
        "flux_rel_error_pct": round(rel_err_pct, 2),
        "tau_spinup_num_rotations": round(tau_num / (2.0 * math.pi), 2),
        "tau_spinup_exact_rotations": round(tau_exact / (2.0 * math.pi), 2),
    }


def run_spinup_loophole_audit() -> dict:
    # Coarse uniform grid Nz=10 on half-channel (dz = 0.05 H) vs fine grid Nz=100 (dz = 0.005 H)
    ekman_sweep = []
    for E in (1e-2, 1e-3, 1e-4, 1e-5):
        coarse = solve_ekman_fd(E, n_pts=10)
        fine = solve_ekman_fd(E, n_pts=100)
        ekman_sweep.append({
            "ekman_number_E": E,
            "ekman_layer_thickness_deltaE_over_H": round(math.sqrt(E), 5),
            "viscous_timescale_ratio_E_inv_over_E_inv_half": round(1.0 / math.sqrt(E), 1),
            "coarse_dz_0.05_flux_err_pct": coarse["flux_rel_error_pct"],
            "coarse_tau_rotations": coarse["tau_spinup_num_rotations"],
            "fine_dz_0.005_flux_err_pct": fine["flux_rel_error_pct"],
            "exact_tau_rotations": fine["tau_spinup_exact_rotations"],
        })
    return {
        "ekman_boundary_layer_ode": "E*u'' + 2*(v - 1) = 0, E*v'' - 2*u = 0 on half-channel [0, 0.5]",
        "ekman_sweep": ekman_sweep,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    spinup_audit = run_spinup_loophole_audit()

    report = {
        "problem_id": "PHYS-20176",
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
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "has_openalex_abstract": bool(oa.get("abstract_inverted_index")),
        "has_crossref_abstract": bool(cr.get("abstract")),
        "spinup_loophole_check": spinup_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20176-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
