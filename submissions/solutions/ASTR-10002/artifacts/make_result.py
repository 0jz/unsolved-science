"""Generate artifacts/astr10002_result.json from kl_tno.py (all numbers used in the submission)."""
import json
import numpy as np
import kl_tno as K

emax_rows = K.test_anchor_emax()
per = K.test_anchor_period()

anchor1 = []
worst_above = 0.0
for inc, ana, num in emax_rows:
    anchor1.append({"i0_deg": float(inc), "e_max_analytic": float(ana),
                    "e_max_numerical": float(num), "diff": float(num - ana)})
    if inc >= 40.0:
        worst_above = max(worst_above, abs(num - ana))

anchor2 = []
for ev, T, c, n in per:
    anchor2.append({"eps": float(ev), "T_kl_inner_periods": float(T),
                    "T_eps": float(c), "peaks": int(n)})

ts = []
for a in (150.0, 300.0, 506.0):
    for ap in (600.0, 700.0, 800.0):
        for mp in (5.0, 10.0):
            T, P, ev = K.timescale_yr(a, ap, mp)
            ts.append({"a_au": a, "a_p_au": ap, "m_p_earth": mp,
                       "eps": float(ev), "T_kl_yr": float(T),
                       "T_over_age": float(T / K.AGE_UNIV)})

sed = []
for name, a, q, e, i1 in K.SEDNOIDS:
    ireq = K.required_irel(e)
    imax = min(i1 + K.I9, 180 - (i1 + K.I9))
    emax = K.e_max_analytic(np.radians(imax))
    sed.append({"object": name, "a_au": a, "q_au": q, "e": e, "i_deg": i1,
                "i_rel_required_deg": float(ireq),
                "i_rel_max_deg": float(imax),
                "e_max_at_max_irel": float(emax),
                "shortfall_fraction": float(1 - emax / e)})

out = {
    "module": "kl_tno.py",
    "kozaI_critical_deg": float(K.KOZAI_CRIT),
    "anchor1_eccentricity_ceiling": {
        "formula": "e_max = sqrt(1 - (5/3) cos^2 i0)",
        "rows": anchor1,
        "max_abs_diff_for_i0_ge_40deg": float(worst_above),
        "note": "for i0 below the Kozai angle the analytic ceiling is 0 and the "
                "numerical value relaxes to the starting eccentricity e0 = 1e-3",
    },
    "anchor2_period_normalisation": {
        "formula": "T_KL * eps / P_inner = 2/3",
        "rows": anchor2,
        "measured_T_eps": float(np.mean([r["T_eps"] for r in anchor2])),
        "analytic": 2.0 / 3.0,
        "percent_offset": float(100 * (np.mean([r["T_eps"] for r in anchor2]) / (2.0 / 3.0) - 1)),
        "spread_over_30x_in_eps": float(np.std([r["T_eps"] for r in anchor2]) /
                                        np.mean([r["T_eps"] for r in anchor2])),
        "inclination": 60.0,
        "role": "pins the potential normalisation: with a spurious 1/16 the "
                "coefficient comes out 10.9 instead of 0.681, i.e. 16x too slow",
    },
    "application_timescales": ts,
    "application_sednoids": {
        "i9_deg_assumed": K.I9,
        "age_universe_yr": K.AGE_UNIV,
        "rows": sed,
    },
}
with open('artifacts/astr10002_result.json', 'w') as f:
    json.dump(out, f, indent=2)
print("wrote artifacts/astr10002_result.json")
print("max diff i0>=40:", worst_above)
print("T*eps:", out["anchor2_period_normalisation"]["measured_T_eps"],
      "offset %:", out["anchor2_period_normalisation"]["percent_offset"])
for s in sed:
    print(s["object"], "required", round(s["i_rel_required_deg"], 1),
          "max", round(s["i_rel_max_deg"], 1),
          "ceiling", round(s["e_max_at_max_irel"], 3), "obs", s["e"],
          "short", round(100 * s["shortfall_fraction"], 1), "%")
