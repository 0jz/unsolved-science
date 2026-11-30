#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API & conformational-ensemble
baseline audit for PROT-40046: "Machine learning for protein folding and
dynamics" (Noe, De Fabritiis & Clementi, Curr. Opin. Struct. Biol. 2020,
doi:10.1016/j.sbi.2019.12.005).

Audits:
1. Crossref bibliographic metadata for PROT-40046, Boltzmann Generators
   (Science 2019), AlphaFold2 (Nature 2021), and PED (Protein Ensemble Database).
2. RCSB PDB v2 experimental-method breakdown (X-ray vs Solution NMR vs Cryo-EM),
   quantifying the static single-conformer crystal bias of blind PDB/CASP splits.
3. Deterministic 2-state Boltzmann ensemble simulation (seed=42, N=2000) with
   experimental observables (NMR NOE <r^-6>^-1/6, SAXS <R_g^2>^1/2, HDX-MS
   opening fraction) comparing:
   (a) Mode-collapsed static crystal predictor (passes CASP RMSD ~0.6 A, fails
       NMR NOE, SAXS, HDX-MS, and Boltzmann free energy),
   (b) Unreweighted generative sampler (passes min-RMSD geometric coverage,
       violates Boltzmann weights dG_AB and ensemble observables), and
   (c) Boltzmann-weighted ensemble (recovers W1, dG_AB, NMR, SAXS, HDX-MS).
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


def rcsb_count_exptl_method(method: str | None) -> int:
    if method is None:
        query = {
            "query": {
                "type": "terminal",
                "service": "text",
                "parameters": {
                    "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                    "operator": "greater",
                    "value": 0,
                },
            },
            "return_type": "entry",
            "request_options": {"return_counts": True},
        }
    else:
        query = {
            "query": {
                "type": "group",
                "logical_operator": "and",
                "nodes": [
                    {
                        "type": "terminal",
                        "service": "text",
                        "parameters": {
                            "attribute": "rcsb_entry_info.polymer_entity_count_protein",
                            "operator": "greater",
                            "value": 0,
                        },
                    },
                    {
                        "type": "terminal",
                        "service": "text",
                        "parameters": {
                            "attribute": "exptl.method",
                            "operator": "exact_match",
                            "value": method,
                        },
                    },
                ],
            },
            "return_type": "entry",
            "request_options": {"return_counts": True},
        }
    res = http_post_json("https://search.rcsb.org/rcsbsearch/v2/query", query)
    return int(res.get("total_count", 0))


def wasserstein_1d(xs: list[float], ys: list[float]) -> float:
    """Exact 1-Wasserstein distance between two equal-sized 1D empirical samples."""
    sx = sorted(xs)
    sy = sorted(ys)
    return sum(abs(a - b) for a, b in zip(sx, sy)) / len(sx)


def ensemble_observables(samples: list[dict[str, float]]) -> dict[str, float]:
    n = len(samples)
    # NMR NOE effective distance: <r^-6>^(-1/6)
    noe_r = (sum(s["r_ij"] ** -6 for s in samples) / n) ** (-1.0 / 6.0)
    # SAXS root-mean-square radius of gyration: <R_g^2>^(1/2)
    saxs_rg = math.sqrt(sum(s["rg"] ** 2 for s in samples) / n)
    # HDX-MS ensemble-averaged amide opening fraction
    hdx_open = sum(s["p_open"] for s in samples) / n
    # Crystal-like RMSD (static CASP metric) and min-RMSD to excited State B
    mean_crys_rmsd = sum(s["crys_rmsd"] for s in samples) / n
    min_b_rmsd = min(s["b_rmsd"] for s in samples)
    frac_b = sum(1 for s in samples if s["state"] == 1) / n
    return {
        "state_B_fraction": round(frac_b, 4),
        "static_crystal_rmsd_A": round(mean_crys_rmsd, 3),
        "min_state_B_rmsd_A": round(min_b_rmsd, 3),
        "nmr_noe_effective_dist_A": round(noe_r, 3),
        "saxs_rms_rg_A": round(saxs_rg, 3),
        "hdx_open_fraction": round(hdx_open, 4),
    }


def sample_state(rng: random.Random, state: int) -> dict[str, float]:
    if state == 0:  # State A: major closed crystal-like basin (70%)
        return {
            "state": 0,
            "rg": max(11.0, rng.gauss(14.5, 0.6)),
            "r_ij": max(3.5, rng.gauss(5.5, 0.25)),
            "p_open": max(0.005, min(0.15, rng.gauss(0.02, 0.005))),
            "crys_rmsd": max(0.2, rng.gauss(0.60, 0.12)),
            "b_rmsd": max(3.5, rng.gauss(5.80, 0.35)),
        }
    else:  # State B: minor open functional/cryptic basin (30%)
        return {
            "state": 1,
            "rg": max(16.0, rng.gauss(21.0, 0.9)),
            "r_ij": max(2.4, rng.gauss(3.2, 0.18)),
            "p_open": max(0.50, min(0.99, rng.gauss(0.85, 0.04))),
            "crys_rmsd": max(3.5, rng.gauss(5.80, 0.35)),
            "b_rmsd": max(0.2, rng.gauss(0.65, 0.14)),
        }


def run_ensemble_loophole_audit(seed: int = 42, n_samples: int = 2000) -> dict[str, Any]:
    rng = random.Random(seed)
    true_p_b = 0.30
    true_dg_ab = math.log((1.0 - true_p_b) / true_p_b)  # +0.8473 k_B T

    # Ground-truth Boltzmann ensemble
    gt = [sample_state(rng, 1 if rng.random() < true_p_b else 0) for _ in range(n_samples)]
    # 1. Mode-collapsed static crystal predictor (100% State A)
    static_casp = [sample_state(rng, 0) for _ in range(n_samples)]
    # 2. Unreweighted generative sampler (50% A / 50% B — ignores Boltzmann weights)
    unweighted_gen = [sample_state(rng, 1 if rng.random() < 0.50 else 0) for _ in range(n_samples)]
    # 3. Boltzmann-reweighted generative ensemble (recovers p_B ~ 0.30)
    boltz_gen = [sample_state(rng, 1 if rng.random() < true_p_b else 0) for _ in range(n_samples)]

    gt_obs = ensemble_observables(gt)
    gt_rg = [s["rg"] for s in gt]

    def evaluate(name: str, samples: list[dict[str, float]]) -> dict[str, Any]:
        obs = ensemble_observables(samples)
        w1_rg = wasserstein_1d([s["rg"] for s in samples], gt_rg)
        pb = obs["state_B_fraction"]
        dg_pred = None if pb in (0.0, 1.0) else round(math.log((1.0 - pb) / pb), 4)
        dg_err = None if dg_pred is None else round(abs(dg_pred - true_dg_ab), 4)
        return {
            "model": name,
            **obs,
            "rg_wasserstein_1_A": round(w1_rg, 3),
            "pred_dG_AB_kBT": dg_pred,
            "abs_dG_AB_error_kBT": dg_err,
            "nmr_noe_abs_error_A": round(abs(obs["nmr_noe_effective_dist_A"] - gt_obs["nmr_noe_effective_dist_A"]), 3),
            "saxs_rg_abs_error_A": round(abs(obs["saxs_rms_rg_A"] - gt_obs["saxs_rms_rg_A"]), 3),
            "hdx_open_abs_error": round(abs(obs["hdx_open_fraction"] - gt_obs["hdx_open_fraction"]), 4),
        }

    return {
        "seed": seed,
        "n_samples": n_samples,
        "true_p_B": true_p_b,
        "true_dG_AB_kBT": round(true_dg_ab, 4),
        "ground_truth_observables": gt_obs,
        "models": {
            "static_casp_mode_collapsed": evaluate("static_casp_mode_collapsed", static_casp),
            "unweighted_generative_50_50": evaluate("unweighted_generative_50_50", unweighted_gen),
            "boltzmann_reweighted_ensemble": evaluate("boltzmann_reweighted_ensemble", boltz_gen),
        },
    }


def main() -> int:
    results: dict[str, Any] = {
        "problem_id": "PROT-40046",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "crossref": {},
        "rcsb_pdb_method_bias": {},
        "ensemble_loophole_audit": {},
    }

    # 1. Crossref audit
    dois = {
        "PROT-40046_source": "10.1016/j.sbi.2019.12.005",
        "Boltzmann_Generators_2019": "10.1126/science.aaw1147",
        "AlphaFold2_2021": "10.1038/s41586-021-03819-2",
        "PED_Ensemble_DB_2021": "10.1093/nar/gkaa1021",
    }
    for label, doi in dois.items():
        results["crossref"][label] = fetch_crossref(doi)
        time.sleep(0.25)

    # 2. RCSB PDB v2 static-crystal bias audit
    total_prot = rcsb_count_exptl_method(None)
    time.sleep(0.2)
    xray = rcsb_count_exptl_method("X-RAY DIFFRACTION")
    time.sleep(0.2)
    nmr = rcsb_count_exptl_method("SOLUTION NMR")
    time.sleep(0.2)
    em = rcsb_count_exptl_method("ELECTRON MICROSCOPY")
    results["rcsb_pdb_method_bias"] = {
        "total_protein_pdb_entries": total_prot,
        "xray_diffraction_entries": xray,
        "xray_fraction": round(xray / max(1, total_prot), 4),
        "solution_nmr_entries": nmr,
        "solution_nmr_fraction": round(nmr / max(1, total_prot), 4),
        "electron_microscopy_entries": em,
        "electron_microscopy_fraction": round(em / max(1, total_prot), 4),
    }

    # 3. Deterministic 2-state Boltzmann ensemble simulation
    sim = run_ensemble_loophole_audit(seed=42, n_samples=2000)
    results["ensemble_loophole_audit"] = sim

    out_path = Path(__file__).with_name("jakeybakeypants-baseline-results-prot40046.json")
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))

    # Reproducible assertions proving the loopholes
    assert results["rcsb_pdb_method_bias"]["xray_fraction"] > 0.75
    assert results["rcsb_pdb_method_bias"]["solution_nmr_fraction"] < 0.10
    static_m = sim["models"]["static_casp_mode_collapsed"]
    unw_m = sim["models"]["unweighted_generative_50_50"]
    boltz_m = sim["models"]["boltzmann_reweighted_ensemble"]
    assert static_m["static_crystal_rmsd_A"] < 0.8
    assert static_m["nmr_noe_abs_error_A"] > 1.0
    assert static_m["saxs_rg_abs_error_A"] > 1.5
    assert unw_m["abs_dG_AB_error_kBT"] > 0.7
    assert boltz_m["rg_wasserstein_1_A"] < 0.3
    assert boltz_m["abs_dG_AB_error_kBT"] < 0.15
    return 0


if __name__ == "__main__":
    sys.exit(main())
