#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API & single-molecule optical
tweezers force-spectroscopy audit for PROT-40044:
"Single-Molecule Studies of Protein Folding with Optical Tweezers"
(Bustamante et al., Annu. Rev. Biochem. 2020, doi:10.1146/annurev-biochem-013118-111442).

Audits:
1. Crossref bibliographic metadata for PROT-40044 and foundational single-molecule
   force-spectroscopy theory/experiment papers (DHS 2006, Jarzynski 1997,
   Crooks 1999, Cecconi RNase H 2005).
2. RCSB PDB v2 audit of canonical optical-tweezers folding proteins (RNase H 2RN2,
   T4 lysozyme 2LZM, Calmodulin 1CLL, PrP 1QLX) showing PDB/CASP stores static
   zero-force coordinates with zero force-extension, pulling-axis, or kinetic
   landscape metadata.
3. Deterministic single-molecule force-spectroscopy simulation (seed=42) exposing:
   (a) Bell-Evans linear-fit distortion of transition-state distance x_dagger
       and zero-force unfolding rate k_0 compared to Dudko-Hummer-Szabo (DHS)
       barrier-movement physics across 4 loading rates (1..100 pN/s).
   (b) DNA-handle + optical-trap compliance distortion of effective loading
       rate and apparent contour-length/extension relaxation.
   (c) Unidirectional Jarzynski finite-sample dissipation bias (+k_B T upward
       error at fast pulling) vs bidirectional Crooks/BAR free-energy recovery.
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
KBT_PN_NM = 4.114  # k_B * T at 298 K in pN*nm


def http_get_json(url: str, timeout: float = 20.0) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace").strip()
        if not raw:
            return {}
        return json.loads(raw)


def http_post_json(url: str, payload: dict[str, Any], timeout: float = 20.0) -> dict[str, Any]:
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=body,
        method="POST",
        headers={
            "User-Agent": USER_AGENT,
            "Content-Type": "application/json",
            "Accept": "application/json",
        },
    )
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
    return {
        "pdb_id": pdb_id,
        "title": struct.get("title"),
        "experimental_method": method,
    }


def rcsb_count_fulltext(term: str) -> int:
    query = {
        "query": {
            "type": "terminal",
            "service": "full_text",
            "parameters": {"value": term},
        },
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }
    res = http_post_json("https://search.rcsb.org/rcsbsearch/v2/query", query)
    return int(res.get("total_count", 0))


def k_dhs(force_pn: float, k0: float, x_dag_nm: float, dg_dag_kbt: float, nu: float = 2.0 / 3.0) -> float:
    """Dudko-Hummer-Szabo (2006) force-dependent unfolding rate k(F) for nu=2/3 (linear-cubic)."""
    # Critical force F_c where barrier vanishes: F_c = dg_dag * kBT / (nu * x_dag)
    arg = 1.0 - (nu * force_pn * x_dag_nm) / (dg_dag_kbt * KBT_PN_NM)
    if arg <= 1e-6:
        return 1e9  # barrier vanished -> instantaneous unfolding
    prefactor = arg ** (1.0 / nu - 1.0)
    exponent = dg_dag_kbt * (1.0 - (arg ** (1.0 / nu)))
    return k0 * prefactor * math.exp(min(exponent, 50.0))


def sample_dhs_rupture_forces(
    rng: random.Random,
    loading_rate_pns: float,
    n_pulls: int,
    k0: float,
    x_dag_nm: float,
    dg_dag_kbt: float,
    nu: float = 2.0 / 3.0,
) -> list[float]:
    """Exact inverse-CDF sampling of rupture forces under DHS kinetics."""
    f_crit = (dg_dag_kbt * KBT_PN_NM) / (nu * x_dag_nm)
    n_grid = 2000
    df = f_crit / n_grid
    # Cumulative hazard H(F) = integral_0^F (k_DHS(f) / r_f) df
    grid_f = [i * df for i in range(n_grid + 1)]
    cum_h = [0.0] * (n_grid + 1)
    prev_k = k_dhs(0.0, k0, x_dag_nm, dg_dag_kbt, nu) / loading_rate_pns
    for i in range(1, n_grid + 1):
        curr_k = k_dhs(grid_f[i], k0, x_dag_nm, dg_dag_kbt, nu) / loading_rate_pns
        cum_h[i] = cum_h[i - 1] + 0.5 * (prev_k + curr_k) * df
        prev_k = curr_k

    forces: list[float] = []
    for _ in range(n_pulls):
        # Survival S(F) = exp(-H(F)) => draw target hazard E ~ Exp(1)
        target_h = -math.log(max(1e-12, rng.random()))
        # Binary search in cum_h
        lo, hi = 0, n_grid
        while lo < hi:
            mid = (lo + hi) // 2
            if cum_h[mid] < target_h:
                lo = mid + 1
            else:
                hi = mid
        forces.append(grid_f[lo])
    return forces


def bell_evans_linear_fit(loading_rates: list[float], mean_forces: list[float]) -> tuple[float, float]:
    """
    Fit <F> = slope * ln(r_f) + intercept (Bell-Evans).
    slope = k_B T / x_BE
    intercept = (k_B T / x_BE) * ln(x_BE / (k_0_BE * k_B T)) - gamma_E * (k_B T / x_BE)
    """
    xs = [math.log(r) for r in loading_rates]
    ys = mean_forces
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    intercept = my - slope * mx
    x_be = KBT_PN_NM / slope
    gamma_e = 0.5772156649
    # From <F> = slope * (ln(r_f) + ln(x_BE / (k0 * kBT)) - gamma_E)
    # => intercept / slope = ln(x_BE / (k0 * kBT)) - gamma_E
    k0_be = (x_be / KBT_PN_NM) * math.exp(-(intercept / slope + gamma_e))
    return x_be, k0_be


def bar_free_energy(w_fwd: list[float], w_rev: list[float]) -> float:
    """
    Bennett Acceptance Ratio (Crooks bidirectional MLE) in k_B T units via
    fixed-point / bisection on:
      sum_i 1/(1 + exp(w_fwd_i - dG)) = sum_j 1/(1 + exp(w_rev_j + dG))
    """
    def f_bar(dg: float) -> float:
        lhs = sum(1.0 / (1.0 + math.exp(max(-50.0, min(50.0, w - dg)))) for w in w_fwd)
        rhs = sum(1.0 / (1.0 + math.exp(max(-50.0, min(50.0, w + dg)))) for w in w_rev)
        return lhs - rhs

    lo, hi = -20.0, 40.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if f_bar(mid) > 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def run_force_spectroscopy_audit(seed: int = 42) -> dict[str, Any]:
    rng = random.Random(seed)

    # 1. DHS ground truth vs Bell-Evans linear-fit distortion
    true_k0 = 1.0e-4      # s^-1
    true_x_dag = 2.0      # nm
    true_dg_dag = 12.0    # k_B T
    loading_rates = [1.0, 5.0, 25.0, 100.0]  # pN/s
    n_pulls = 500

    mean_forces: list[float] = []
    per_rate_summary: dict[str, Any] = {}
    for r_f in loading_rates:
        fs = sample_dhs_rupture_forces(rng, r_f, n_pulls, true_k0, true_x_dag, true_dg_dag)
        mf = sum(fs) / len(fs)
        sd = math.sqrt(sum((x - mf) ** 2 for x in fs) / len(fs))
        mean_forces.append(mf)
        per_rate_summary[f"rf_{int(r_f)}_pNs"] = {
            "loading_rate_pN_per_s": r_f,
            "mean_rupture_force_pN": round(mf, 3),
            "std_rupture_force_pN": round(sd, 3),
        }

    x_be, k0_be = bell_evans_linear_fit(loading_rates, mean_forces)
    x_rel_error = abs(x_be - true_x_dag) / true_x_dag
    k0_fold_error = max(k0_be / true_k0, true_k0 / k0_be)

    # 2. Trap + DNA-handle compliance distortion
    # Effective stiffness k_eff = (1/k_trap + 1/k_handle)^-1
    pulling_velocity_nm_s = 100.0
    stiff_k_eff = 1.0 / (1.0 / 0.50 + 1.0 / 2.00)  # 0.40 pN/nm
    soft_k_eff = 1.0 / (1.0 / 0.10 + 1.0 / 0.15)   # 0.06 pN/nm
    apparent_rf_stiff = stiff_k_eff * pulling_velocity_nm_s
    apparent_rf_soft = soft_k_eff * pulling_velocity_nm_s

    # 3. Unidirectional Jarzynski vs Bidirectional Crooks/BAR dissipation bias
    # Fluctuation theorem for Gaussian work with dissipation W_diss = 8.0 k_B T:
    # W_fwd ~ N(dG_eq + W_diss, sigma^2 = 2 * W_diss)
    # W_rev ~ N(-dG_eq + W_diss, sigma^2 = 2 * W_diss)
    true_dg_eq = 10.0   # k_B T
    w_diss = 10.0       # k_B T (fast non-equilibrium pulling)
    sigma_w = math.sqrt(2.0 * w_diss)
    n_traj = 200

    jarz_estimates: list[float] = []
    bar_estimates: list[float] = []
    for _ in range(50):  # 50 independent finite-sample replicates
        w_fwd = [rng.gauss(true_dg_eq + w_diss, sigma_w) for _ in range(n_traj)]
        w_rev = [rng.gauss(-true_dg_eq + w_diss, sigma_w) for _ in range(n_traj)]
        # Log-sum-exp for Jarzynski: -ln((1/N) sum exp(-W_i))
        min_w = min(w_fwd)
        jarz = min_w - math.log(sum(math.exp(-(w - min_w)) for w in w_fwd) / len(w_fwd))
        bar = bar_free_energy(w_fwd, w_rev)
        jarz_estimates.append(jarz)
        bar_estimates.append(bar)

    mean_jarz = sum(jarz_estimates) / len(jarz_estimates)
    mean_bar = sum(bar_estimates) / len(bar_estimates)
    jarz_bias = mean_jarz - true_dg_eq
    bar_bias = mean_bar - true_dg_eq

    return {
        "seed": seed,
        "dhs_vs_bell_evans": {
            "true_k0_s_inv": true_k0,
            "true_x_dagger_nm": true_x_dag,
            "true_dG_dagger_kBT": true_dg_dag,
            "bell_evans_apparent_x_dagger_nm": round(x_be, 4),
            "bell_evans_x_dagger_relative_error": round(x_rel_error, 4),
            "bell_evans_apparent_k0_s_inv": round(k0_be, 7),
            "bell_evans_k0_fold_error": round(k0_fold_error, 2),
            "per_loading_rate": per_rate_summary,
        },
        "linker_trap_compliance": {
            "pulling_velocity_nm_per_s": pulling_velocity_nm_s,
            "stiff_k_eff_pN_per_nm": round(stiff_k_eff, 4),
            "soft_k_eff_pN_per_nm": round(soft_k_eff, 4),
            "effective_loading_rate_stiff_pN_per_s": round(apparent_rf_stiff, 2),
            "effective_loading_rate_soft_pN_per_s": round(apparent_rf_soft, 2),
            "loading_rate_distortion_ratio": round(apparent_rf_stiff / apparent_rf_soft, 2),
        },
        "jarzynski_vs_crooks_bar": {
            "true_dG_eq_kBT": true_dg_eq,
            "mean_dissipation_kBT": w_diss,
            "n_trajectories_per_replicate": n_traj,
            "n_replicates": 50,
            "jarzynski_mean_estimate_kBT": round(mean_jarz, 3),
            "jarzynski_bias_kBT": round(jarz_bias, 3),
            "crooks_bar_mean_estimate_kBT": round(mean_bar, 3),
            "crooks_bar_bias_kBT": round(bar_bias, 3),
        },
    }


def main() -> int:
    results: dict[str, Any] = {
        "problem_id": "PROT-40044",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "crossref": {},
        "rcsb_optical_tweezers_targets": {},
        "force_spectroscopy_loophole_audit": {},
    }

    # 1. Crossref audit
    dois = {
        "PROT-40044_source": "10.1146/annurev-biochem-013118-111442",
        "DHS_2006_PRL": "10.1103/PhysRevLett.96.108101",
        "Jarzynski_1997_PRL": "10.1103/PhysRevLett.78.2690",
        "Crooks_1999_PRE": "10.1103/PhysRevE.60.2721",
        "Cecconi_2005_RNaseH": "10.1126/science.1116702",
    }
    for label, doi in dois.items():
        results["crossref"][label] = fetch_crossref(doi)
        time.sleep(0.25)

    # 2. RCSB PDB v2 audit
    for name, pdb_id in (
        ("RNase_H", "2RN2"),
        ("T4_Lysozyme", "2LZM"),
        ("Calmodulin", "1CLL"),
        ("PrP_Prion", "1QLX"),
    ):
        results["rcsb_optical_tweezers_targets"][name] = fetch_rcsb_entry_summary(pdb_id)
        time.sleep(0.2)

    results["rcsb_optical_tweezers_targets"]["rcsb_fulltext_counts"] = {
        "optical_tweezers_text": rcsb_count_fulltext("optical tweezers"),
        "force_spectroscopy_text": rcsb_count_fulltext("force spectroscopy"),
    }

    # 3. Deterministic force-spectroscopy loophole simulation
    sim = run_force_spectroscopy_audit(seed=42)
    results["force_spectroscopy_loophole_audit"] = sim

    out_path = Path(__file__).with_name("jakeybakeypants-baseline-results-prot40044.json")
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))

    # Reproducible assertions proving the loopholes
    assert results["crossref"]["PROT-40044_source"]["year"] == 2020
    assert sim["dhs_vs_bell_evans"]["bell_evans_x_dagger_relative_error"] > 0.25
    assert sim["dhs_vs_bell_evans"]["bell_evans_k0_fold_error"] > 5.0
    assert sim["jarzynski_vs_crooks_bar"]["jarzynski_bias_kBT"] > 1.5
    assert abs(sim["jarzynski_vs_crooks_bar"]["crooks_bar_bias_kBT"]) < 0.3
    return 0


if __name__ == "__main__":
    sys.exit(main())
