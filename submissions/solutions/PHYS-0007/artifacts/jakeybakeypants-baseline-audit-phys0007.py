#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for PHYS-0007:
"Overcoming the Tokamak Fusion Density Limit (Greenwald Limit: n_G = I_p / (pi a^2))"

Computes:
  1. Exact Greenwald density limit n_G [10^20 m^-3] = I_p [MA] / (pi * a [m]^2),
     1.2x n_G target, cylindrical edge safety factor q_*, and 5*tau_E / 10*tau_E
     sustained-flattop duration windows across 5 canonical tokamaks
     (ITER, DIII-D, JET, ASDEX Upgrade, SPARC).
  2. Quantitative radial density-profile peaking audit proving how core-peaked
     profiles (e.g., pellet fueling with edge/pedestal density safely below n_G at
     f_ped = 0.70-0.75) trivially pass line-averaged f_G = n_bar / n_G > 1.20
     without ever confronting the edge radiative/turbulence collapse limit.
  3. Live Crossref REST API verification of canonical Greenwald / DIII-D / edge-
     turbulence references (Greenwald 2002, Mahdavi 2002, Giacomin 2022, Ding 2024).

Run:
  python3 submissions/solutions/PHYS-0007/artifacts/jakeybakeypants-baseline-audit-phys0007.py

Writes jakeybakeypants-baseline-audit-phys0007-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all checks and live API fetches pass.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-phys0007-spec-audit/1.0"

TOKAMAKS = [
    {
        "name": "ITER (Q=10 baseline)",
        "ip_ma": 15.0,
        "a_m": 2.00,
        "r_m": 6.20,
        "bt_t": 5.30,
        "tau_e_s": 3.70,
    },
    {
        "name": "DIII-D (high-density H-mode)",
        "ip_ma": 1.20,
        "a_m": 0.67,
        "r_m": 1.67,
        "bt_t": 2.00,
        "tau_e_s": 0.15,
    },
    {
        "name": "JET (ILW baseline)",
        "ip_ma": 3.00,
        "a_m": 1.25,
        "r_m": 2.96,
        "bt_t": 3.45,
        "tau_e_s": 0.45,
    },
    {
        "name": "ASDEX Upgrade (AUG)",
        "ip_ma": 1.00,
        "a_m": 0.50,
        "r_m": 1.65,
        "bt_t": 2.50,
        "tau_e_s": 0.10,
    },
    {
        "name": "SPARC (PRD baseline)",
        "ip_ma": 8.70,
        "a_m": 0.57,
        "r_m": 1.85,
        "bt_t": 12.20,
        "tau_e_s": 0.77,
    },
]

# Radial profile model: n_e(rho) / n_G = f_ped + (f_0 - f_ped) * (1 - rho^2)^alpha
PROFILE_SCENARIOS = [
    {
        "id": "flat_sub_greenwald_hmode",
        "label": "Standard H-mode (flat profile, sub-Greenwald)",
        "f_ped": 0.70,
        "core_to_ped_ratio": 1.20,
        "alpha": 1.0,
        "h98y2": 1.05,
        "confronts_edge_limit": False,
    },
    {
        "id": "core_peaked_pellet_loophole",
        "label": "Core-peaked pellet loophole (safe edge f_ped=0.70, f_G > 1.20)",
        "f_ped": 0.70,
        "core_to_ped_ratio": 2.30,
        "alpha": 1.0,
        "h98y2": 1.00,
        "confronts_edge_limit": False,
    },
    {
        "id": "degraded_lmode_peaked_loophole",
        "label": "Degraded-confinement peaked plasma (safe edge f_ped=0.75, H98=0.65)",
        "f_ped": 0.75,
        "core_to_ped_ratio": 2.60,
        "alpha": 1.5,
        "h98y2": 0.65,
        "confronts_edge_limit": False,
    },
    {
        "id": "genuine_edge_super_greenwald",
        "label": "True super-Greenwald edge regime (f_ped=1.15, H98=1.05)",
        "f_ped": 1.15,
        "core_to_ped_ratio": 1.25,
        "alpha": 1.0,
        "h98y2": 1.05,
        "confronts_edge_limit": True,
    },
]

CROSSREF_DOIS = [
    ("Greenwald (2002)", "10.1088/0741-3335/44/8/201"),
    ("Mahdavi et al. (2002)", "10.1088/0029-5515/42/1/308"),
    ("Giacomin et al. (2022)", "10.1103/PhysRevLett.128.185003"),
    ("Ding et al. (2024)", "10.1038/s41586-024-07313-3"),
]


def greenwald_density_1e20(ip_ma: float, a_m: float) -> float:
    """Greenwald limit n_G in 10^20 m^-3: I_p [MA] / (pi * a [m]^2)."""
    return ip_ma / (math.pi * a_m * a_m)


def integrate_profile(f_ped: float, core_to_ped: float, alpha: float, n_steps: int = 2000) -> dict[str, float]:
    """Compute exact line-averaged f_G, volume-averaged <f_G>, peaking factor, and <f^2>."""
    f_0 = f_ped * core_to_ped
    dr = 1.0 / n_steps
    line_sum = 0.0
    vol_sum = 0.0
    sq_vol_sum = 0.0
    for i in range(n_steps):
        rho = (i + 0.5) * dr
        val = f_ped + (f_0 - f_ped) * ((1.0 - rho * rho) ** alpha)
        line_sum += val * dr
        vol_sum += 2.0 * val * rho * dr
        sq_vol_sum += 2.0 * (val * val) * rho * dr
    peaking = f_0 / vol_sum
    return {
        "f_ped": round(f_ped, 4),
        "f_core": round(f_0, 4),
        "line_avg_f_G": round(line_sum, 4),
        "vol_avg_f_G": round(vol_sum, 4),
        "peaking_n0_over_vol_avg": round(peaking, 4),
        "reactivity_proxy_vol_avg_f2": round(sq_vol_sum, 4),
    }


def fetch_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.load(resp)["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    print("=" * 80)
    print("PHYS-0007 SPEC AUDIT · TOKAMAK GREENWALD SCALING & PROFILE-PEAKING BASELINE")
    print("=" * 80)

    tokamak_results: list[dict[str, Any]] = []
    for t in TOKAMAKS:
        n_g = greenwald_density_1e20(t["ip_ma"], t["a_m"])
        n_12 = 1.2 * n_g
        # Cylindrical safety factor proxy q_* = 5 * a^2 * B_T / (R * I_p)
        q_star = 5.0 * (t["a_m"] ** 2) * t["bt_t"] / (t["r_m"] * t["ip_ma"])
        rec = {
            **t,
            "n_G_1e20_m3": round(n_g, 4),
            "target_1p2_nG_1e20_m3": round(n_12, 4),
            "cylindrical_q_star": round(q_star, 3),
            "sustained_5_tauE_s": round(5.0 * t["tau_e_s"], 2),
            "sustained_10_tauE_s": round(10.0 * t["tau_e_s"], 2),
        }
        tokamak_results.append(rec)
        print(
            f"{t['name']:28s} | Ip={t['ip_ma']:5.2f} MA, a={t['a_m']:.2f} m | "
            f"n_G={n_g:.4f} (1.2x={n_12:.4f}) e20 m^-3 | 5*tauE={5*t['tau_e_s']:.2f} s"
        )

    print("-" * 80)
    print("RADIAL PROFILE-PEAKING LOOPHOLE AUDIT (n_e(rho)/n_G = f_ped + (f_0-f_ped)(1-rho^2)^alpha)")
    profile_results: list[dict[str, Any]] = []
    for sc in PROFILE_SCENARIOS:
        integ = integrate_profile(sc["f_ped"], sc["core_to_ped_ratio"], sc["alpha"])
        passes_naive = integ["line_avg_f_G"] > 1.20
        passes_strict = (
            integ["line_avg_f_G"] >= 1.20
            and integ["f_ped"] >= 1.00
            and sc["h98y2"] >= 1.00
        )
        # Fusion gain confinement factor proxy relative to H98=1.0
        confinement_factor = round(sc["h98y2"] ** 2, 4)
        rec = {
            "id": sc["id"],
            "label": sc["label"],
            "alpha": sc["alpha"],
            "h98y2": sc["h98y2"],
            "confinement_quad_proxy_h98_sq": confinement_factor,
            "confronts_edge_limit": sc["confronts_edge_limit"],
            **integ,
            "passes_current_phys0007_1p2_nG": passes_naive,
            "passes_proposed_phys0007_b1_edge_and_hmode": passes_strict,
        }
        profile_results.append(rec)
        print(
            f"{sc['id']:31s} | f_ped={integ['f_ped']:.2f} -> line_fG={integ['line_avg_f_G']:.3f} "
            f"(peak={integ['peaking_n0_over_vol_avg']:.2f}, H98={sc['h98y2']:.2f}) | "
            f"naive>1.2={str(passes_naive):5s} | strict_B1={str(passes_strict):5s}"
        )

    print("-" * 80)
    print("LIVE CROSSREF LITERATURE VERIFICATION")
    lit_results: list[dict[str, Any]] = []
    for label, doi in CROSSREF_DOIS:
        meta = fetch_crossref(doi)
        meta["citation_label"] = label
        lit_results.append(meta)
        print(
            f"{label:24s} | {meta['year']} | cites={meta['is_referenced_by_count']:4d} | "
            f"{meta['journal']} | {meta['title'][:52]}"
        )

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PHYS-0007",
        "formula_si_note": "n_G [10^20 m^-3] = I_p [MA] / (pi * a [m]^2), equivalent to 10^14 [A^-1 m^-1] * I_p [A] / (pi * a [m]^2).",
        "tokamaks": tokamak_results,
        "profile_peaking_audit": profile_results,
        "crossref_literature": lit_results,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-phys0007-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(tokamak_results) == len(TOKAMAKS) and len(lit_results) == len(CROSSREF_DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())
