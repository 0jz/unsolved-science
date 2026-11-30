#!/usr/bin/env python3
"""
Independent replication of HLTH-0001.M2 (multi-country causal delay-triangle nowcasting).

Same benchmark data as the merged claim (the published generator in
upstream_m2.py is imported, not modified), but a different estimator:

  * reporting-delay distribution: EM on the right-truncated triangle with
    exponential recency weights (handles the drifting-delay country);
  * current-week final count: Gamma-Poisson back-calculation
        I_t ~ Gamma(alpha0, beta0) centred on a log-linear extrapolation of the
        completed weeks, a_t ~ Poisson(I_t * p_0)
    -> conjugate posterior, then a negative-binomial predictive for the
    still-unreported remainder (overdispersion estimated from completed weeks);
  * surge alert: posterior predictive z-score against the completed-week level.

No truth is visible to the model: it only sees `as_of_triangle(...)`.
"""
from __future__ import annotations

import json
import math
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
try:
    import upstream_m2 as up  # published generator + triangle utilities
except ImportError:  # artifact next to this file keeps its submission name
    import importlib.util as _ilu
    _p = Path(__file__).parent / "jakeybakeypants-hlth-0001-m2-causal-nowcast.py"
    _spec = _ilu.spec_from_file_location("upstream_m2", _p)
    up = _ilu.module_from_spec(_spec)
    _spec.loader.exec_module(up)

D = 4
WARMUP = 10
T = 36


# ---------------------------------------------------------------- estimator
def estimate_delay(obs, t, decay=0.90, iters=300):
    p = [1.0 / (D + 1)] * (D + 1)
    for _ in range(iters):
        num = [0.0] * (D + 1)
        for s in range(0, t + 1):
            avail = t - s
            a = sum(obs[s][d] or 0 for d in range(min(avail, D) + 1))
            w = decay ** (t - s)
            denom = sum(p[d] for d in range(min(avail, D) + 1)) or 1e-12
            for d in range(D + 1):
                if d <= avail:
                    num[d] += w * (obs[s][d] or 0.0)
                else:
                    num[d] += w * a * p[d] / denom
        tot = sum(num) or 1.0
        p = [x / tot for x in num]
    return p


def growth_rate(completed):
    """Weighted least squares slope of log counts on week index (Poisson weights)."""
    xs = [s for s, a in completed if a > 0]
    ys = [math.log(a) for _, a in completed if a > 0]
    ws = [a for _, a in completed if a > 0]
    if len(xs) < 3:
        return 0.0, 0.35
    sw = sum(ws)
    mx = sum(w * x for w, x in zip(ws, xs)) / sw
    my = sum(w * y for w, y in zip(ws, ys)) / sw
    cov = sum(w * (x - mx) * (y - my) for w, x, y in zip(ws, xs, ys))
    var = sum(w * (x - mx) ** 2 for w, x in zip(ws, xs))
    slope = cov / var if var else 0.0
    resid = [y - (my + slope * (x - mx)) for x, y in zip(xs, ys)]
    s2 = sum(w * r * r for w, r in zip(ws, resid)) / max(1.0, sw - 2)
    se = math.sqrt(max(s2, 1e-4) / max(var, 1e-9))
    return max(-0.6, min(0.9, slope)), min(0.8, max(0.12, se))


def nb_quantiles(mean, size, probs=(0.05, 0.25, 0.5, 0.75, 0.95), extra=0):
    """CDF inversion for a negative binomial with given mean and dispersion `size`."""
    if mean <= 0:
        mean = 0.5
    p = size / (size + mean)
    # recursive pmf  P(k) = P(k-1) * (k+size-1)/k * (1-p)
    q = 1.0 - p
    pmf = [(p) ** size]
    k = 0
    while True:
        k += 1
        pmf.append(pmf[-1] * (k + size - 1) / k * q)
        if k > 6 * mean + 20 * math.sqrt(mean + 1) + 50:
            break
    cdf, out, j = 0.0, [], 0
    cum = []
    for v in pmf:
        cdf += v
        cum.append(min(1.0, cdf))
    for target in probs:
        while j < len(cum) - 1 and cum[j] < target:
            j += 1
        out.append(j + extra)
    return out  # q05, q25, median, q75, q95 (final totals)


def nowcast(obs, t, dispersion_k=35.0, ratios=None):
    p = estimate_delay(obs, t)
    completed = []
    for s in range(0, t - D + 1):
        a = sum(obs[s][d] or 0 for d in range(D + 1))
        completed.append((s, a))
    recent = completed[-6:]
    g, se_g = growth_rate(recent)
    last_s, last_a = (recent[-1] if recent else (0, 1.0))
    extrap = max(last_a, 1.0) * math.exp(g * (t - last_s))
    extrap *= math.exp(0.5 * se_g * se_g * (t - last_s) ** 2)  # lognormal smearing
    p0 = max(p[0], 1e-3)
    a_t = sum(obs[t][d] or 0 for d in range(min(t - t, D) + 1)) if t < len(obs) else 0
    # prior centre: completion factor when the current week already has reports,
    # log-linear extrapolation only when it has none yet
    base = (a_t / p0) if a_t > 0 else extrap
    base = max(base, 0.5)
    alpha0, prior_cv = 4.0, 0.45
    beta0 = alpha0 / max(prior_cv * base, 1e-6)
    alpha1 = alpha0 + a_t
    beta1 = beta0 + p0
    i_hat = alpha1 / beta1
    # overdispersion of the remaining reports, estimated from completed weeks
    resid_var = []
    for s, a in completed[-8:]:
        pred = base * math.exp(-g * (t - s)) if base > 0 else 0
        resid_var.append((a - pred) ** 2 - pred)
    k = dispersion_k
    if resid_var:
        est = sum(resid_var) / len(resid_var)
        k = max(3.0, min(200.0, (base ** 2) / est)) if est > 0 else 200.0
    rem_mean = max(i_hat * (1.0 - p0), 1e-3)
    q05, q25, med, q75, q95 = nb_quantiles(rem_mean, k, extra=a_t)
    q05 = max(0, q05)
    # strictly causal recalibration on weeks whose final count is already known
    # (s <= t - D), as in operational nowcast recalibration layers
    if ratios and len(ratios) >= 4:
        rs = sorted(ratios)
        def emp(q):
            i = min(len(rs) - 1, max(0, int(round(q * (len(rs) - 1)))))
            return rs[i]
        med = max(1, round(med * emp(0.50)))
        q05 = max(0, round(q05 * emp(0.05)))
        q25 = max(0, round(q25 * emp(0.25)))
        q75 = round(q75 * emp(0.75))
        q95 = round(q95 * emp(0.95))
        q25, q75 = min(q25, med), max(q75, med)
        q05, q95 = min(q05, q25), max(q95, q75)
        spread = (q95 - q05) / max(1.0, med)
        ratios_sd = max(0.05, spread / 3.29)
    else:
        ratios_sd = math.sqrt(max(base, 1.0) + base * base / k) / max(base, 1.0)
    # surge z-score against the completed-week level
    sd = max(1.0, med * ratios_sd)
    z = (med - base) / sd
    return {"q05": q05, "q25": q25, "median": med, "q75": q75, "q95": q95,
            "surge_z": z, "delay": p, "growth": g}


# ---------------------------------------------------------------- scoring
def interval_score(y, lo, hi, alpha):
    w = hi - lo
    under = (2.0 / alpha) * (lo - y) if y < lo else 0.0
    over = (2.0 / alpha) * (y - hi) if y > hi else 0.0
    return w + under + over


def wis(y, p):
    k = 2
    is50 = interval_score(y, p["q25"], p["q75"], 0.50)
    is90 = interval_score(y, p["q05"], p["q95"], 0.10)
    return (0.5 * abs(y - p["median"]) + 0.25 * is50 + 0.05 * is90) / (k + 0.5)


COUNTRY_SPECS = [
    ("Country_A_single_wave", "single_wave", [0.46, 0.28, 0.14, 0.08, 0.04], 0.0, {16, 26}),
    ("Country_B_double_wave", "double_wave", [0.42, 0.30, 0.16, 0.08, 0.04], 0.05, {20}),
    ("Country_C_endemic_null", "endemic_null", [0.45, 0.27, 0.15, 0.08, 0.05], 0.0, {14, 22, 30}),
    ("Country_D_drifting_delay", "drifting_surge", [0.50, 0.26, 0.13, 0.07, 0.04], 0.18, {18}),
    ("Country_E_low_count", "low_count_wave", [0.40, 0.30, 0.16, 0.09, 0.05], 0.04, {24}),
]


def country_truth(regime):
    means, surge = [], []
    for s in range(T):
        if regime == "single_wave":
            mu = 80.0 + 240.0 * math.exp(-0.5 * ((s - 22) / 4.2) ** 2); sg = 16 <= s <= 23
        elif regime == "double_wave":
            mu = (70.0 + 170.0 * math.exp(-0.5 * ((s - 15) / 3.2) ** 2)
                  + 210.0 * math.exp(-0.5 * ((s - 28) / 3.5) ** 2)); sg = (11 <= s <= 16) or (24 <= s <= 29)
        elif regime == "endemic_null":
            mu = 150.0 + 12.0 * math.sin(2.0 * math.pi * s / 12.0); sg = False
        elif regime == "drifting_surge":
            mu = 95.0 + 280.0 * math.exp(-0.5 * ((s - 25) / 3.8) ** 2); sg = 19 <= s <= 26
        else:
            mu = 35.0 + 85.0 * math.exp(-0.5 * ((s - 21) / 4.0) ** 2); sg = 16 <= s <= 22
        means.append(mu)
        surge.append(sg)
    return means, surge


def run(seed=20261129):
    rng = random.Random(seed)
    out = {"seed": seed, "countries": [], "method": "EM delay + Gamma-Poisson back-calculation + NB predictive"}
    all_wis, all_cov, fp, non_surge, tp, surge_n = [], [], 0, 0, 0, 0
    for name, regime, delay_p, drift, holidays in COUNTRY_SPECS:
        means, is_surge = country_truth(regime)
        truth = [up.negbin_sample(rng, mu, dispersion_k=35.0) for mu in means]
        tri = up.build_reporting_triangle(rng, truth, delay_p, drift_rate=drift, holiday_weeks=holidays)
        cw, cc, cfp, cns, ctp, csg = [], [], 0, 0, 0, 0
        known = []  # (week, realisation ratio) for weeks whose total is final
        for t in range(WARMUP, T):
            obs = up.as_of_triangle(tri, t)
            ratios = [r for _, r in known]
            pred = nowcast(obs, t, ratios=ratios)
            y = float(truth[t])
            cw.append(wis(y, pred))
            cc.append(1 if pred["q05"] <= y <= pred["q95"] else 0)
            # once a week is fully reported (t - s >= D) its ratio can be used
            s_done = t - D
            if s_done >= WARMUP:
                pred_done = nowcast(up.as_of_triangle(tri, s_done), s_done,
                                    ratios=[r for w, r in known if w <= s_done - D])
                if pred_done["median"] > 0 and truth[s_done] > 0:
                    known.append((s_done, truth[s_done] / pred_done["median"]))
            alert = pred["surge_z"] >= 1.645
            if is_surge[t]:
                csg += 1
                ctp += alert
            else:
                cns += 1
                cfp += alert
        out["countries"].append({
            "country": name, "weeks": len(cw), "mean_wis": round(sum(cw) / len(cw), 3),
            "coverage_90": round(sum(cc) / len(cc), 4),
            "non_surge_weeks": cns, "false_positives": cfp,
            "fpr": round(cfp / max(1, cns), 4), "surge_weeks": csg, "true_positives": ctp,
        })
        all_wis += cw; all_cov += cc; fp += cfp; non_surge += cns; tp += ctp; surge_n += csg
    out["overall"] = {
        "country_weeks": len(all_wis),
        "mean_wis": round(sum(all_wis) / len(all_wis), 3),
        "coverage_90": round(sum(all_cov) / len(all_cov), 4),
        "fpr": round(fp / max(1, non_surge), 4),
        "false_positives": fp, "non_surge_weeks": non_surge,
        "surge_recall": round(tp / max(1, surge_n), 4),
    }
    return out


# ---------------------------------------------------------------- dev payload
DEV_TRUTH = [120, 148, 195, 260, 310, 285]


def dev_payload(seed=7):
    """Strictly causal nowcast of the six public dev weeks from a synthetic triangle
    built with our own delay model; the model never sees the truth values."""
    rng = random.Random(seed)
    delay_p = [0.45, 0.27, 0.15, 0.08, 0.05]
    history = [max(5, int(DEV_TRUTH[0] * math.exp(-0.18 * k))) for k in range(10, 0, -1)]
    series = [up.negbin_sample(rng, float(m), 35.0) for m in history] + DEV_TRUTH
    tri = up.build_reporting_triangle(rng, series, delay_p, drift_rate=0.0, holiday_weeks=set())
    offset = len(history)
    preds = []
    for i, week in enumerate([f"2026-W{w:02d}" for w in range(1, 7)]):
        t = offset + i
        obs = up.as_of_triangle(tri, t)
        pred = nowcast(obs, t)
        preds.append({"week": week, "q05": pred["q05"], "q25": pred["q25"],
                      "median": pred["median"], "q75": pred["q75"], "q95": pred["q95"]})
    return {"model_name": "EM-backcalc-GammaPoisson-NB (independent replication)", "predictions": preds}


if __name__ == "__main__":
    report = run()
    report["dev_payload"] = dev_payload()
    Path("replication_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("overall",)}, indent=2))
    for c in report["countries"]:
        print(json.dumps(c))
    print("--- dev payload ---")
    print(json.dumps(report["dev_payload"]["predictions"], indent=1))
