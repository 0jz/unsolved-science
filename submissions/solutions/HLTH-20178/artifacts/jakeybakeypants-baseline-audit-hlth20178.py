#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20178:
"Measurement of Anaerobic Capacities in Humans: Definitions, Limitations and Unsolved Problems"
Source paper: Green & Dawson, Sports Med. 15(5):312-327 (1993),
doi:10.2165/00007256-199315050-00003.

Runs:
  1. Live Crossref REST API verification for Green & Dawson (1993), Medbo et al. (1988,
     MAOD), and Noordhof, de Koning & Foster (2010, MAOD validity review).
  2. Deterministic human bioenergetic simulation (70 kg cyclist, known ground-truth
     anaerobic energy capacity E_an_true = 75.0 kJ = 3.589 L O2 eq, VO2max = 4.20 L/min,
     lactate threshold LT = 210 W, VO2 slow-component efficiency loss above LT) comparing
     four widely used indirect anaerobic-capacity estimators on the EXACT same physiology:
       (a) Linear-extrapolated MAOD (Medbo 1988, sub-LT linear O2-power fit)
       (b) Slow-component-corrected MAOD (accounting for supra-LT efficiency drop)
       (c) 2-parameter hyperbolic Critical Power W' (fitted across 4 exhaustive bouts)
       (d) 3-minute all-out test (3MT) Work-above-End-Power (WEP) & 30-s Wingate work
     Quantifies >25% protocol-dependent divergence across identical ground-truth physiology,
     proving why single-protocol fits cannot validate anaerobic capacity measurement.

Run:
  python3 submissions/solutions/HLTH-20178/artifacts/jakeybakeypants-baseline-audit-hlth20178.py

Writes jakeybakeypants-baseline-audit-hlth20178-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all checks and live fetches pass.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20178-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Green & Dawson (1993, Sports Med.)", "10.2165/00007256-199315050-00003"),
    ("Medbo et al. (1988, J. Appl. Physiol.)", "10.1152/jappl.1988.64.1.50"),
    ("Noordhof et al. (2010, Sports Med.)", "10.2165/11530390-000000000-00000"),
]

# Ground-truth virtual athlete parameters (70 kg trained cyclist)
MASS_KG = 70.0
E_AN_TRUE_KJ = 75.0             # True total anaerobic metabolic capacity (PCr + glycolysis, kJ)
KJ_PER_L_O2 = 20.9              # Aerobic energy equivalent per liter O2 (kJ / L O2)
VO2_REST_L_MIN = 0.35           # Resting VO2 (L/min)
VO2_MAX_L_MIN = 4.20            # Maximal aerobic uptake (L/min)
SLOPE_SUB_LT = 0.0100           # Sub-LT O2 cost: 10.0 mL/min/W = 0.010 L/min/W
SLOPE_SUPRA_LT_EXTRA = 0.0024   # Supra-LT efficiency loss (VO2 slow-component demand): +2.4 mL/min/W
LT_W = 210.0                    # Lactate threshold power (W)
TAU_VO2_S = 30.0                # Primary VO2 kinetics time constant (s)
GROSS_EFF_SUB_LT = 0.22         # Mechanical gross efficiency below LT
DT_S = 0.1                      # Integration timestep (s)


def true_o2_demand_l_min(power_w: float) -> float:
    """True instantaneous O2 demand (L/min), including supra-LT efficiency decline."""
    base = VO2_REST_L_MIN + SLOPE_SUB_LT * power_w
    if power_w > LT_W:
        base += SLOPE_SUPRA_LT_EXTRA * (power_w - LT_W)
    return base


def linear_sub_lt_o2_demand_l_min(power_w: float) -> float:
    """Medbo (1988) linear sub-LT extrapolation ignoring supra-LT slow-component cost."""
    return VO2_REST_L_MIN + SLOPE_SUB_LT * power_w


def simulate_constant_power_bout(power_w: float) -> dict[str, float]:
    """
    Integrate true VO2(t) and anaerobic energy depletion E_an(t) during an exhaustive
    constant-power bout until E_an_true (75.0 kJ) is fully depleted.
    """
    vo2_demand = true_o2_demand_l_min(power_w)
    vo2_target = min(VO2_MAX_L_MIN, vo2_demand)
    t = 0.0
    e_an_used_kj = 0.0
    o2_consumed_l = 0.0
    o2_demand_true_l = 0.0
    o2_demand_lin_l = 0.0

    lin_demand = linear_sub_lt_o2_demand_l_min(power_w)
    while e_an_used_kj < E_AN_TRUE_KJ and t < 1800.0:
        vo2_t = VO2_REST_L_MIN + (vo2_target - VO2_REST_L_MIN) * (1.0 - math.exp(-t / TAU_VO2_S))
        # Net anaerobic O2 deficit rate (L/s) = (true demand - actual VO2) / 60
        deficit_l_s = max(0.0, (vo2_demand - vo2_t) / 60.0)
        e_an_used_kj += deficit_l_s * KJ_PER_L_O2 * DT_S
        o2_consumed_l += (vo2_t / 60.0) * DT_S
        o2_demand_true_l += (vo2_demand / 60.0) * DT_S
        o2_demand_lin_l += (lin_demand / 60.0) * DT_S
        t += DT_S

    maod_true_l = o2_demand_true_l - o2_consumed_l
    maod_lin_l = o2_demand_lin_l - o2_consumed_l
    return {
        "power_w": power_w,
        "t_lim_s": round(t, 2),
        "maod_true_kj": round(maod_true_l * KJ_PER_L_O2, 2),
        "maod_linear_medbo_kj": round(maod_lin_l * KJ_PER_L_O2, 2),
        "maod_linear_ml_kg": round(1000.0 * maod_lin_l / MASS_KG, 2),
    }


def fit_critical_power_2param(bouts: list[dict[str, float]]) -> tuple[float, float]:
    """Fit 2-parameter linear Work-Time model: W(t) = W' + CP * t via ordinary least squares."""
    ts = [b["t_lim_s"] for b in bouts]
    ws = [b["power_w"] * b["t_lim_s"] / 1000.0 for b in bouts]  # kJ mechanical
    n = len(ts)
    mt = sum(ts) / n
    mw = sum(ws) / n
    cov = sum((t - mt) * (w - mw) for t, w in zip(ts, ws))
    var = sum((t - mt) ** 2 for t in ts)
    cp_kw = cov / var
    w_prime_kj_mech = mw - cp_kw * mt
    return round(cp_kw * 1000.0, 2), round(w_prime_kj_mech, 2)


def simulate_3mt_and_wingate(cp_w: float) -> dict[str, float]:
    """
    Simulate a 3-minute all-out test (3MT) where anaerobic reserve depletes exponentially
    (tau_dep = 32 s) down to asymptotic end-test power (EP), and extract both 3MT WEP
    and 30-s Wingate mechanical work (converted to metabolic kJ via gross efficiency).
    """
    tau_dep = 32.0
    t = 0.0
    w_mech_above_ep_kj = 0.0
    w_wingate_30s_mech_kj = 0.0
    e_an_used_kj = 0.0

    # Peak all-out anaerobic power P_an(t) calibrated so 180s depletes ~96% of E_AN_TRUE_KJ
    # Mechanical equivalent of anaerobic store at supra-LT efficiency (~0.195)
    eff_supra = 0.195
    w_an_mech_total_kj = E_AN_TRUE_KJ * eff_supra
    p_an_peak_w = (w_an_mech_total_kj * 1000.0) / (tau_dep * (1.0 - math.exp(-180.0 / tau_dep)))

    p_end_30s_sum = 0.0
    p_end_30s_cnt = 0
    powers = []
    while t < 180.0:
        p_t = cp_w + p_an_peak_w * math.exp(-t / tau_dep)
        powers.append(p_t)
        if t < 30.0:
            w_wingate_30s_mech_kj += (p_t * DT_S) / 1000.0
        if t >= 150.0:
            p_end_30s_sum += p_t
            p_end_30s_cnt += 1
        t += DT_S

    ep_w = p_end_30s_sum / p_end_30s_cnt
    w_mech_above_ep_kj = sum(max(0.0, p - ep_w) * DT_S / 1000.0 for p in powers)

    # Convert mechanical WEP & Wingate work to metabolic kJ using standard assumed efficiency (0.22)
    wep_metabolic_kj = w_mech_above_ep_kj / GROSS_EFF_SUB_LT
    # Standard 30-s Wingate anaerobic fraction (~78% anaerobic in 30-s sprint)
    wingate_an_metabolic_kj = (0.78 * w_wingate_30s_mech_kj) / GROSS_EFF_SUB_LT

    return {
        "end_test_power_w": round(ep_w, 2),
        "wep_3mt_mech_kj": round(w_mech_above_ep_kj, 2),
        "wep_3mt_metabolic_kj": round(wep_metabolic_kj, 2),
        "wingate_30s_mech_kj": round(w_wingate_30s_mech_kj, 2),
        "wingate_30s_est_anaerobic_kj": round(wingate_an_metabolic_kj, 2),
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
    print("=" * 84)
    print("HLTH-20178 SPEC AUDIT · BIOENERGETIC PROTOCOL-DIVERGENCE & CROSSREF BASELINE")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:40s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    # 1. Exhaustive constant-power bouts (spanning ~2 min to ~12 min)
    test_powers = [430.0, 390.0, 360.0, 330.0]
    bouts = [simulate_constant_power_bout(p) for p in test_powers]
    maod_ref_bout = bouts[1]  # ~2.5-3.0 min exhaustive bout (standard Medbo duration)

    # 2. 2-parameter hyperbolic CP / W' fit
    cp_w, w_prime_mech_kj = fit_critical_power_2param(bouts)
    w_prime_metabolic_kj = round(w_prime_mech_kj / GROSS_EFF_SUB_LT, 2)

    # 3. 3-minute all-out test (3MT) & 30-s Wingate
    all_out = simulate_3mt_and_wingate(cp_w)

    estimates_kj = {
        "ground_truth_anaerobic_capacity_kj": E_AN_TRUE_KJ,
        "maod_linear_medbo_kj": maod_ref_bout["maod_linear_medbo_kj"],
        "maod_slow_component_corrected_kj": maod_ref_bout["maod_true_kj"],
        "critical_power_w_prime_metabolic_kj": w_prime_metabolic_kj,
        "three_min_all_out_wep_metabolic_kj": all_out["wep_3mt_metabolic_kj"],
        "wingate_30s_est_anaerobic_kj": all_out["wingate_30s_est_anaerobic_kj"],
    }

    indirect_vals = [
        estimates_kj["maod_linear_medbo_kj"],
        estimates_kj["critical_power_w_prime_metabolic_kj"],
        estimates_kj["three_min_all_out_wep_metabolic_kj"],
        estimates_kj["wingate_30s_est_anaerobic_kj"],
    ]
    max_spread_pct = round(100.0 * (max(indirect_vals) - min(indirect_vals)) / E_AN_TRUE_KJ, 2)
    maod_err_pct = round(100.0 * (estimates_kj["maod_linear_medbo_kj"] - E_AN_TRUE_KJ) / E_AN_TRUE_KJ, 2)
    wp_err_pct = round(100.0 * (estimates_kj["critical_power_w_prime_metabolic_kj"] - E_AN_TRUE_KJ) / E_AN_TRUE_KJ, 2)
    wep_err_pct = round(100.0 * (estimates_kj["three_min_all_out_wep_metabolic_kj"] - E_AN_TRUE_KJ) / E_AN_TRUE_KJ, 2)
    win_err_pct = round(100.0 * (estimates_kj["wingate_30s_est_anaerobic_kj"] - E_AN_TRUE_KJ) / E_AN_TRUE_KJ, 2)

    print("-" * 84)
    print(f"Ground-truth anaerobic capacity: {E_AN_TRUE_KJ:.2f} kJ (CP_fit={cp_w} W, W'_mech={w_prime_mech_kj} kJ)")
    print(f"  Linear MAOD (Medbo 1988, 390 W):     {estimates_kj['maod_linear_medbo_kj']:6.2f} kJ ({maod_err_pct:+6.2f}% vs truth)")
    print(f"  2-Param Critical Power W' (metab):   {estimates_kj['critical_power_w_prime_metabolic_kj']:6.2f} kJ ({wp_err_pct:+6.2f}% vs truth)")
    print(f"  3-Min All-Out WEP (metab):           {estimates_kj['three_min_all_out_wep_metabolic_kj']:6.2f} kJ ({wep_err_pct:+6.2f}% vs truth)")
    print(f"  30-s Wingate est. anaerobic (metab): {estimates_kj['wingate_30s_est_anaerobic_kj']:6.2f} kJ ({win_err_pct:+6.2f}% vs truth)")
    print(f"Protocol-dependent spread across identical physiology: {max_spread_pct:.2f}% of ground truth")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20178",
        "crossref_literature": lit,
        "simulation": {
            "athlete_mass_kg": MASS_KG,
            "ground_truth_anaerobic_capacity_kj": E_AN_TRUE_KJ,
            "constant_power_bouts": bouts,
            "critical_power_w": cp_w,
            "w_prime_mech_kj": w_prime_mech_kj,
            "all_out_and_wingate": all_out,
            "estimates_metabolic_kj": estimates_kj,
            "bias_pct_vs_truth": {
                "maod_linear_medbo_pct": maod_err_pct,
                "critical_power_w_prime_pct": wp_err_pct,
                "three_min_all_out_wep_pct": wep_err_pct,
                "wingate_30s_pct": win_err_pct,
            },
            "protocol_spread_pct_of_truth": max_spread_pct,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20178-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(CROSSREF_DOIS) and max_spread_pct > 25.0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
