#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API & kinetic MD trajectory audit
for PROT-40037: "Analysis of Protein Folding Simulation with Moving Root Mean
Square Deviation" (doi:10.1021/acs.jcim.2c01444).

Audits:
1. Crossref bibliographic metadata for PROT-40037 and canonical MD folding
   kinetics / MSM / TICA / VAMP-2 benchmarks (Lindorff-Larsen 2011, TICA 2013,
   VAMPnets 2018).
2. RCSB PDB v2 audit of canonical fast-folding benchmark entries (2JOF, 2F4K,
   2F21, 2HBA), confirming PDB stores static native coordinates without MD
   trajectories or folding/unfolding kinetics.
3. Deterministic 4-state continuous-space MD folding trajectory simulation
   (seed=42, T=10,000 frames: Unfolded U, Intermediate I, Off-pathway
   Metastable Misfold M, Native N) demonstrating:
   (a) Moving-window RMSD (mRMSD) confuses the rigid metastable misfolded trap
       M (native RMSD ~6.8 A) with the true native state N (native RMSD ~0.8 A),
       producing high false-positive rate and severely underestimating MFPT.
   (b) Window-size sensitivity (w=10, 50, 200) shifts apparent folding metrics.
   (c) Reversible Markov State Model (MSM) transition matrix T(tau) with
       Chapman-Kolmogorov validation, VAMP-2 score, and exact MFPT (U -> N)
       cleanly separates M from N and recovers the true folding kinetics.
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolved-science.org)"


def http_get_json(url: str, timeout: float = 20.0) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace").strip()
        if not raw:
            return {}
        return json.loads(raw)


def fetch_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    data = http_get_json(url).get("message", {})
    published = (
        data.get("published-print", {}).get("date-parts")
        or data.get("published-online", {}).get("date-parts")
        or data.get("issued", {}).get("date-parts")
        or [[None]]
    )
    year = published[0][0] if published and published[0] else None
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in data.get("author", [])[:4]
    ]
    return {
        "doi": doi,
        "title": (data.get("title") or [""])[0],
        "journal": (data.get("container-title") or [""])[0],
        "year": year,
        "is_referenced_by_count": data.get("is-referenced-by-count"),
        "authors_first_4": authors,
    }


def fetch_rcsb_entry_summary(pdb_id: str) -> dict[str, Any]:
    url = f"https://data.rcsb.org/rest/v1/core/entry/{pdb_id}"
    data = http_get_json(url)
    exptl = data.get("exptl", [{}])
    method = exptl[0].get("method") if exptl else None
    struct = data.get("struct", {})
    rcsb_info = data.get("rcsb_entry_info", {})
    return {
        "pdb_id": pdb_id,
        "title": struct.get("title"),
        "experimental_method": method,
        "polymer_entity_count": rcsb_info.get("polymer_entity_count"),
        "deposited_model_count": rcsb_info.get("deposited_model_count"),
    }


def solve_linear_system(A: list[list[float]], b: list[float]) -> list[float]:
    """Pure-Python Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[pivot] = M[pivot], M[col]
        diag = M[col][col]
        if abs(diag) < 1e-14:
            raise ValueError("Singular matrix in linear solve")
        for j in range(col, n + 1):
            M[col][j] /= diag
        for r in range(n):
            if r != col:
                factor = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= factor * M[col][j]
    return [M[i][n] for i in range(n)]


def mat_mul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_pow(A: list[list[float]], k: int) -> list[list[float]]:
    n = len(A)
    res = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in A]
    while k > 0:
        if k % 2 == 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        k //= 2
    return res


def frobenius_norm(A: list[list[float]], B: list[list[float]]) -> float:
    return math.sqrt(sum((A[i][j] - B[i][j]) ** 2 for i in range(len(A)) for j in range(len(A))))


def estimate_msm(states: list[int], n_states: int, lag: int) -> tuple[list[list[float]], list[float]]:
    """Estimate reversible-symmetrized transition matrix T(lag) and stationary pi."""
    C = [[0.0 for _ in range(n_states)] for _ in range(n_states)]
    for t in range(len(states) - lag):
        C[states[t]][states[t + lag]] += 1.0
    # Symmetrized detailed-balance counts for reversible MSM
    S = [[0.5 * (C[i][j] + C[j][i]) for j in range(n_states)] for i in range(n_states)]
    row_sums = [sum(S[i]) for i in range(n_states)]
    total = sum(row_sums)
    pi = [rs / total if total > 0 else 1.0 / n_states for rs in row_sums]
    T = [
        [S[i][j] / row_sums[i] if row_sums[i] > 0 else (1.0 if i == j else 0.0) for j in range(n_states)]
        for i in range(n_states)
    ]
    return T, pi


def vamp2_score_reversible(T: list[list[float]], pi: list[float]) -> float:
    """
    For a reversible Markov chain with stationary distribution pi,
    K = diag(pi^{1/2}) T diag(pi^{-1/2}) is symmetric, and
    VAMP-2 = ||K||_F^2 = sum_i lambda_i^2 = sum_{i,j} (pi_i / pi_j) T_{ij}^2.
    """
    n = len(T)
    score = 0.0
    for i in range(n):
        for j in range(n):
            if pi[j] > 0:
                score += (pi[i] / pi[j]) * (T[i][j] ** 2)
    return score


def compute_mfpt(T: list[list[float]], target: int, lag: int) -> dict[int, float]:
    """Exact discrete-time MFPT (in frames) to target state from all other states."""
    n = len(T)
    others = [i for i in range(n) if i != target]
    m = len(others)
    A = [[0.0] * m for _ in range(m)]
    b = [float(lag)] * m
    for row_idx, i in enumerate(others):
        for col_idx, j in enumerate(others):
            A[row_idx][col_idx] = (1.0 if i == j else 0.0) - T[i][j]
    sol = solve_linear_system(A, b)
    return {others[idx]: sol[idx] for idx in range(m)}


def run_md_folding_loophole_audit(seed: int = 42, n_frames: int = 12000) -> dict[str, Any]:
    """
    Simulate a reversible 4-state MD folding trajectory (dt = 1 frame):
      0: U (Unfolded)               center=(9.5, 0.0, 0.0),  sigma=2.0 A
      1: I (On-pathway Intermediate) center=(4.2, 1.5, 0.0), sigma=1.1 A
      2: M (Off-pathway Misfold)    center=(0.0, 6.8, 0.0),  sigma=0.45 A  (rigid kinetic trap!)
      3: N (True Native Folded)     center=(0.0, 0.0, 0.0),  sigma=0.45 A  (native crystal = origin)
    """
    rng = random.Random(seed)
    # True 1-step transition matrix (reversible, with deep kinetic trap M and native N)
    # Stationary populations approx: U ~0.26, I ~0.13, M ~0.26, N ~0.35
    P_true = [
        [0.970, 0.015, 0.015, 0.000],  # U -> I or U -> M (kinetic trap!)
        [0.030, 0.940, 0.000, 0.030],  # I -> U or I -> N
        [0.015, 0.000, 0.985, 0.000],  # M -> U (slow escape from misfold)
        [0.000, 0.011, 0.000, 0.989],  # N -> I (reversible unfolding)
    ]
    centers = [
        (9.5, 0.0, 0.0),  # U
        (4.2, 1.5, 0.0),  # I
        (0.0, 6.8, 0.0),  # M (6.8 A from native, but locally rigid!)
        (0.0, 0.0, 0.0),  # N
    ]
    sigmas = [2.0, 1.1, 0.45, 0.45]

    states: list[int] = [0]
    coords: list[tuple[float, float, float]] = []
    cur = 0
    for _ in range(n_frames):
        cx, cy, cz = centers[cur]
        s = sigmas[cur]
        coords.append((
            cx + rng.gauss(0.0, s),
            cy + rng.gauss(0.0, s),
            cz + rng.gauss(0.0, s),
        ))
        u = rng.random()
        acc = 0.0
        nxt = cur
        for j, p in enumerate(P_true[cur]):
            acc += p
            if u <= acc:
                nxt = j
                break
        cur = nxt
        states.append(cur)
    states.pop()  # match n_frames

    # True native-RMSD (distance to native origin (0,0,0))
    native_rmsd = [math.sqrt(x * x + y * y + z * z) for x, y, z in coords]

    # Count reversible U <-> N round-trips
    u_to_n_transitions = 0
    n_to_u_transitions = 0
    last_endpoint: int | None = None
    for st in states:
        if st == 0:
            if last_endpoint == 3:
                n_to_u_transitions += 1
            last_endpoint = 0
        elif st == 3:
            if last_endpoint == 0:
                u_to_n_transitions += 1
            last_endpoint = 3

    # Moving-window RMSD (mRMSD) analysis across window sizes w in {10, 50, 200}
    # mRMSD(t, w) = RMSD of frame t relative to rolling mean coordinate over [t-w, t)
    mrmsd_results: dict[str, Any] = {}
    for w in (10, 50, 200):
        mrmsd_vals: list[float] = []
        # Prefix sums for O(n) rolling mean
        px = [0.0] * (n_frames + 1)
        py = [0.0] * (n_frames + 1)
        pz = [0.0] * (n_frames + 1)
        for t, (x, y, z) in enumerate(coords):
            px[t + 1] = px[t] + x
            py[t + 1] = py[t] + y
            pz[t + 1] = pz[t] + z

        tp_n = fp_m = fp_other = fn_n = 0
        total_m = total_n = 0
        first_mrmsd_hit: int | None = None
        first_true_n_hit: int | None = None

        threshold = 1.25  # standard "folded / low-mRMSD plateau" cutoff (A)
        for t in range(w, n_frames):
            mx = (px[t] - px[t - w]) / w
            my = (py[t] - py[t - w]) / w
            mz = (pz[t] - pz[t - w]) / w
            x, y, z = coords[t]
            d = math.sqrt((x - mx) ** 2 + (y - my) ** 2 + (z - mz) ** 2)
            mrmsd_vals.append(d)
            st = states[t]
            if st == 3:
                total_n += 1
                if first_true_n_hit is None:
                    first_true_n_hit = t
            elif st == 2:
                total_m += 1
            flagged_folded = d < threshold
            if flagged_folded and first_mrmsd_hit is None:
                first_mrmsd_hit = t
            if st == 3:
                if flagged_folded:
                    tp_n += 1
                else:
                    fn_n += 1
            elif st == 2:
                if flagged_folded:
                    fp_m += 1
            else:
                if flagged_folded:
                    fp_other += 1

        precision = tp_n / max(1, tp_n + fp_m + fp_other)
        recall = tp_n / max(1, total_n)
        misfold_fpr = fp_m / max(1, total_m)
        mrmsd_results[f"w_{w}"] = {
            "window_frames": w,
            "mrmsd_threshold_A": threshold,
            "true_native_recall": round(recall, 4),
            "true_native_precision": round(precision, 4),
            "misfold_trap_false_positive_rate": round(misfold_fpr, 4),
            "first_mrmsd_plateau_frame": first_mrmsd_hit,
            "first_true_native_frame": first_true_n_hit,
        }

    # Reversible MSM analysis at lag tau=10 vs CK test at k*tau=30
    lag = 10
    T_10, pi_10 = estimate_msm(states, 4, lag)
    T_30, _ = estimate_msm(states, 4, 3 * lag)
    T_10_cubed = mat_pow(T_10, 3)
    ck_error = frobenius_norm(T_30, T_10_cubed)
    vamp2 = vamp2_score_reversible(T_10, pi_10)

    mfpt_to_N_msm = compute_mfpt(T_10, target=3, lag=lag)[0]
    mfpt_to_U_msm = compute_mfpt(T_10, target=0, lag=lag)[3]
    mfpt_to_N_true = compute_mfpt(P_true, target=3, lag=1)[0]
    mfpt_to_U_true = compute_mfpt(P_true, target=0, lag=1)[3]

    # Mean native RMSD per state
    mean_native_rmsd_by_state = {}
    for idx, name in enumerate(("U", "I", "M", "N")):
        vals = [native_rmsd[t] for t, s in enumerate(states) if s == idx]
        mean_native_rmsd_by_state[name] = round(sum(vals) / max(1, len(vals)), 3)

    return {
        "seed": seed,
        "n_frames": n_frames,
        "reversible_round_trips": {
            "U_to_N": u_to_n_transitions,
            "N_to_U": n_to_u_transitions,
        },
        "mean_native_rmsd_by_state_A": mean_native_rmsd_by_state,
        "mrmsd_window_audit": mrmsd_results,
        "msm_validation": {
            "lag_frames": lag,
            "stationary_distribution": {
                name: round(pi_10[i], 4) for i, name in enumerate(("U", "I", "M", "N"))
            },
            "vamp2_score": round(vamp2, 4),
            "chapman_kolmogorov_3tau_frobenius_error": round(ck_error, 4),
            "mfpt_U_to_N_msm_frames": round(mfpt_to_N_msm, 2),
            "mfpt_U_to_N_analytical_frames": round(mfpt_to_N_true, 2),
            "mfpt_U_to_N_relative_error": round(abs(mfpt_to_N_msm - mfpt_to_N_true) / mfpt_to_N_true, 4),
            "mfpt_N_to_U_msm_frames": round(mfpt_to_U_msm, 2),
            "mfpt_N_to_U_analytical_frames": round(mfpt_to_U_true, 2),
        },
    }


def main() -> int:
    results: dict[str, Any] = {
        "problem_id": "PROT-40037",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "crossref": {},
        "rcsb_fast_folding_benchmarks": {},
        "md_trajectory_loophole_audit": {},
    }

    # 1. Crossref audit
    dois = {
        "PROT-40037_source": "10.1021/acs.jcim.2c01444",
        "Lindorff_Larsen_2011_Science": "10.1126/science.1208351",
        "Perez_Hernandez_2013_TICA": "10.1063/1.4811489",
        "Mardt_2018_VAMPnets": "10.1038/s41467-017-02388-1",
    }
    for label, doi in dois.items():
        results["crossref"][label] = fetch_crossref(doi)
        time.sleep(0.25)

    # 2. RCSB PDB fast-folding reference structures (static only)
    for name, pdb_id in (
        ("Trp-cage", "2JOF"),
        ("Villin_HP35", "2F4K"),
        ("WW_Fip35", "2F21"),
        ("NTL9", "2HBA"),
    ):
        results["rcsb_fast_folding_benchmarks"][name] = fetch_rcsb_entry_summary(pdb_id)
        time.sleep(0.2)

    # 3. Deterministic MD folding trajectory loophole audit
    sim = run_md_folding_loophole_audit(seed=42, n_frames=12000)
    results["md_trajectory_loophole_audit"] = sim

    out_path = Path(__file__).with_name("jakeybakeypants-baseline-results-prot40037.json")
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))

    # Reproducible assertions proving the loopholes
    assert results["crossref"]["PROT-40037_source"]["year"] == 2023
    assert sim["mrmsd_window_audit"]["w_10"]["misfold_trap_false_positive_rate"] > 0.80
    assert sim["mrmsd_window_audit"]["w_50"]["misfold_trap_false_positive_rate"] > 0.50
    assert sim["mrmsd_window_audit"]["w_50"]["true_native_precision"] < 0.65
    assert sim["msm_validation"]["chapman_kolmogorov_3tau_frobenius_error"] < 0.10
    assert sim["msm_validation"]["vamp2_score"] > 2.5
    assert sim["msm_validation"]["mfpt_U_to_N_relative_error"] < 0.25
    return 0


if __name__ == "__main__":
    sys.exit(main())
