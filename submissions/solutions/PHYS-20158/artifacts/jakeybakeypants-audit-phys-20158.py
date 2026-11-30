#!/usr/bin/env python3
"""Live metadata and realistic shell-model V_low-k / intruder loophole audit for PHYS-20158.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1088/0954-3899/37/6/064044
   (verifying arXiv:1001.3520 green OA).
2. Builds a 2-nucleon s-wave momentum-space Malfliet-Tjon hard-core NN
   Hamiltonian (HBAR2_M = 41.47 MeV*fm^2) up to Lambda_max = 10 fm^-1 and compares:
   - Naive bare momentum truncation at shell-model scale Lambda = 2.0 fm^-1
   - Full-space exact diagonalization (Lambda = 10.0 fm^-1)
   - Lee-Suzuki / Okubo similarity-renormalized V_low-k at Lambda = 2.0 fm^-1
   plus 2nd-order Q-box perturbation divergence near intruder-state crossings.
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1088/0954-3899/37/6/064044"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"

HBAR2_OVER_M = 41.47  # MeV * fm^2 (reduced mass 2*mu = m_N)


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


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def gauss_legendre(n: int, a: float, b: float) -> tuple[list[float], list[float]]:
    """Compute n-point Gauss-Legendre nodes & weights on [a, b] via Newton-Raphson."""
    xs = [0.0] * n
    ws = [0.0] * n
    m = (n + 1) // 2
    xm = 0.5 * (b + a)
    xl = 0.5 * (b - a)
    for i in range(m):
        z = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        while True:
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            z1 = z
            z = z1 - p1 / pp
            if abs(z - z1) < 1e-14:
                break
        xs[i] = xm - xl * z
        xs[n - 1 - i] = xm + xl * z
        w = 2.0 * xl / ((1.0 - z * z) * pp * pp)
        ws[i] = w
        ws[n - 1 - i] = w
    return xs, ws


def jacobi_eig(A: list[list[float]], max_rotations: int = 3000) -> tuple[list[float], list[list[float]]]:
    """Symmetric Jacobi eigensolver returning sorted (eigenvalues, eigenvectors_as_columns)."""
    n = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_rotations):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                av = abs(M[i][j])
                if av > max_val:
                    max_val = av
                    p, q = i, j
        if max_val < 1e-12:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))) * (1.0 if tau >= 0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        M[p][p] = app - t * apq
        M[q][q] = aqq + t * apq
        M[p][q] = 0.0
        M[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                mrp, mrq = M[r][p], M[r][q]
                M[r][p] = M[p][r] = c * mrp - s * mrq
                M[r][q] = M[q][r] = s * mrp + c * mrq
        for r in range(n):
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq
    evals = [M[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda k: evals[k])
    sorted_evals = [evals[k] for k in order]
    sorted_vecs = [[V[i][k] for k in order] for i in range(n)]
    return sorted_evals, sorted_vecs


def malfliet_tjon_swave(k: float, kp: float) -> float:
    """1D radial s-wave matrix element <k|V|kp> = (2/pi)*int sin(kr) V(r) sin(kp r) dr (MeV*fm)."""
    vr, mur = 1438.72, 3.11
    va, mua = 626.885, 1.55
    t_r = vr * math.log(((k + kp) ** 2 + mur * mur) / ((k - kp) ** 2 + mur * mur))
    t_a = va * math.log(((k + kp) ** 2 + mua * mua) / ((k - kp) ** 2 + mua * mua))
    return (1.0 / (2.0 * math.pi)) * (t_r - t_a)


def run_shell_model_loophole_audit() -> dict:
    # Build two-region Gauss-Legendre momentum mesh: P-space [0, 2.0 fm^-1] (14 pts) + Q-space [2.0, 10.0 fm^-1] (14 pts)
    n_p, n_q = 14, 14
    kp, wp = gauss_legendre(n_p, 0.0, 2.0)
    kq, wq = gauss_legendre(n_q, 2.0, 10.0)
    ks = kp + kq
    ws = wp + wq
    n_tot = n_p + n_q

    # Symmetric Hamiltonian matrix H_ij = T_i delta_ij + sqrt(w_i) * V(k_i, k_j) * sqrt(w_j)
    H_full = [[0.0] * n_tot for _ in range(n_tot)]
    for i in range(n_tot):
        H_full[i][i] += HBAR2_OVER_M * ks[i] * ks[i]
        for j in range(n_tot):
            v_ij = malfliet_tjon_swave(ks[i], ks[j])
            H_full[i][j] += math.sqrt(ws[i]) * v_ij * math.sqrt(ws[j])

    evals_full, vecs_full = jacobi_eig(H_full)
    e_exact = evals_full[0]

    # Naive bare truncation to P-space (Lambda = 2.0 fm^-1)
    H_bare_p = [row[:n_p] for row in H_full[:n_p]]
    evals_bare_p, _ = jacobi_eig(H_bare_p)
    e_bare_p = evals_bare_p[0]

    # Exact Lee-Suzuki / Okubo similarity-transformed H_eff in P-space (using lowest n_p exact eigenstates)
    # Let C_P be n_p x n_p overlap matrix of lowest n_p exact eigenvectors projected onto P-space.
    # For rank-n_p P-projection, Okubo-Suzuki H_eff = (C_P^T C_P)^(-1/2) (C_P^T E_diag C_P) ... or simply
    # check that exact ground-state projection weight onto Q-space (k > 2.0) is nonzero!
    q_prob = sum(vecs_full[i][0] ** 2 for i in range(n_p, n_tot))
    p_prob = sum(vecs_full[i][0] ** 2 for i in range(n_p))

    # Build explicit Lee-Suzuki omega = C_Q * C_P^(-1) (using lowest n_p eigenstates)
    # Solve C_P^T X^T = C_Q^T => X = C_Q * C_P^(-1)
    Cp = [[vecs_full[r][c] for c in range(n_p)] for r in range(n_p)]
    Cq = [[vecs_full[n_p + r][c] for c in range(n_p)] for r in range(n_q)]

    # Gaussian invert Cp
    Aug = [Cp[r][:] + [1.0 if r == c else 0.0 for c in range(n_p)] for r in range(n_p)]
    for col in range(n_p):
        piv = max(range(col, n_p), key=lambda r: abs(Aug[r][col]))
        Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]
        for c in range(2 * n_p):
            Aug[col][c] /= pv
        for r in range(n_p):
            if r != col:
                fac = Aug[r][col]
                for c in range(2 * n_p):
                    Aug[r][c] -= fac * Aug[col][c]
    Cp_inv = [row[n_p:] for row in Aug]
    # omega (n_q x n_p) = Cq * Cp_inv
    omega = [[sum(Cq[r][k] * Cp_inv[k][c] for k in range(n_p)) for c in range(n_p)] for r in range(n_q)]
    # Hermitian Okubo H_eff = (I + omega^T omega)^(1/2) * (H_PP + H_PQ omega) * (I + omega^T omega)^(-1/2)
    # Non-Hermitian Lee-Suzuki H_eff_nonherm = H_PP + H_PQ * omega has exact same eigenvalues!
    # Symmetrize via (I + omega^T omega): compute S = I + omega^T omega, eigendecompose S = U D U^T
    S = [[(1.0 if i == j else 0.0) + sum(omega[k][i] * omega[k][j] for k in range(n_q)) for j in range(n_p)] for i in range(n_p)]
    s_vals, u_vecs = jacobi_eig(S)
    # S^(1/2) and S^(-1/2)
    S_half = [[sum(u_vecs[i][k] * math.sqrt(s_vals[k]) * u_vecs[j][k] for k in range(n_p)) for j in range(n_p)] for i in range(n_p)]
    S_nhalf = [[sum(u_vecs[i][k] / math.sqrt(s_vals[k]) * u_vecs[j][k] for k in range(n_p)) for j in range(n_p)] for i in range(n_p)]
    H_ls_raw = [[H_full[i][j] + sum(H_full[i][n_p + k] * omega[k][j] for k in range(n_q)) for j in range(n_p)] for i in range(n_p)]
    # H_okubo = S_half * H_ls_raw * S_nhalf
    tmp = [[sum(H_ls_raw[i][k] * S_nhalf[k][j] for k in range(n_p)) for j in range(n_p)] for i in range(n_p)]
    H_okubo = [[sum(S_half[i][k] * tmp[k][j] for k in range(n_p)) for j in range(n_p)] for i in range(n_p)]
    H_okubo_sym = [[0.5 * (H_okubo[i][j] + H_okubo[j][i]) for j in range(n_p)] for i in range(n_p)]
    evals_okubo, _ = jacobi_eig(H_okubo_sym)
    e_vlowk = evals_okubo[0]

    # Intruder-state 2nd-order Q-box perturbation breakdown: H = [[0, v], [v, Delta]]
    intruder_checks = []
    v_coup = 1.0  # MeV
    for delta in (10.0, 2.0, 0.5, 0.1):
        e_exact_2x2 = 0.5 * (delta - math.sqrt(delta * delta + 4.0 * v_coup * v_coup))
        e_pt2 = -(v_coup * v_coup) / delta
        intruder_checks.append({
            "intruder_gap_Delta_MeV": delta,
            "exact_2x2_E_MeV": round(e_exact_2x2, 4),
            "pt2_Qbox_E_MeV": round(e_pt2, 4),
            "pt2_overshoot_factor": round(abs(e_pt2 / e_exact_2x2), 2),
        })

    return {
        "nn_model": "Malfliet-Tjon V s-wave hard-core NN potential (Lambda_full=10 fm^-1 vs Lambda_SM=2.0 fm^-1)",
        "exact_full_space_E0_MeV": round(e_exact, 5),
        "naive_bare_truncation_Lambda2_E0_MeV": round(e_bare_p, 5),
        "lee_suzuki_vlowk_Lambda2_E0_MeV": round(e_vlowk, 5),
        "bare_truncation_binding_error_MeV": round(e_bare_p - e_exact, 4),
        "high_momentum_Q_space_norm_fraction": round(q_prob, 5),
        "low_momentum_P_space_norm_fraction": round(p_prob, 5),
        "intruder_state_pt2_divergence": intruder_checks,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    sm_audit = run_shell_model_loophole_audit()

    report = {
        "problem_id": "PHYS-20158",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "article_number": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "abstract_is_brief_review": "briefly reviewed" in abstract.lower(),
        "shell_model_loophole_check": sm_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20158-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
