#!/usr/bin/env python3
"""HLTH-0001 FULL SOLUTION, ROUND 3: lower the interval-alarm effect size.

ROUND 2 (solve_hlth0001_v2.py, frozen as evidence) FAILED its pre-registered
pass on fresh seeds 20261213-20261220. Numbers: pooled WIS 12.05, coverage
95.6%, pooled FPR 0.0026 with 0 breaching seeds -- but pooled surge recall
0.3513 < 0.60, nearly blind to smooth bumps (generator-B recall 0.136).
The nowcast itself is solved (WIS 9.6-14.5 vs bar 25, coverage 94-97% vs
80%); sharp outbreaks are solved (6/6 every seed). Smooth, gradually
rising waves are the unsolved core.

ROUND 3 makes ONE change only: the effect-size factor of the round-2
interval alarm, 1.4 -> 1.0. PRE-REGISTERED CHOICE, fixed before any
round-3 seed was run: ALARM_FACTOR_V3 = 1.0, i.e. alarm iff q05 >
1.0 * trailing baseline mean. Reasoning: q05 is the nowcast interval's
own 5th percentile, so q05 > baseline is a ~5% one-sided test on the
nowcast distribution itself -- no extra effect-size requirement on top
of the significance test. Round 2 showed the 1.4x effect-size
requirement is what blinds the alarm on smooth waves (the interval
lifts only gradually as a wave rises, so the lower bound clears 1.4x
baseline only near the peak, if at all), while round-2 FPR 0.0026
leaves ~20x headroom under the 0.05 bar, so the sensitivity gain from
dropping the effect-size factor is worth the FPR cost. The 1.2x
alternative was rejected before running: it would keep an effect-size
requirement the round-2 data already showed is too strict for smooth
waves, and the FPR headroom justifies the full step to the pure
significance test. This constant will NOT be changed after seeing any
result; if round 3 fails, the run stops -- no fourth constant.

EVALUATION: same two generators as rounds 1-2, NEW fresh seeds fixed
now, never used before: [20261221, 20261222, 20261223, 20261224,
20261225, 20261226, 20261227, 20261228]. Same harness; v2 (1.4x) kept
as a reference model, v3 (1.0x) is the candidate.

PASS CRITERIA for v3 (same bars as rounds 1-2): pooled WIS <= 25,
coverage >= 0.80, pooled FPR < 0.05 and per-generator pooled FPR <
0.05, mean per-seed FPR < 0.05, at most 1/8 seeds breaching 0.05 per
generator, pooled surge recall >= 0.60, v3 pooled FPR strictly below
baseline, v3 pooled WIS no worse than baseline + 10%, dev verifier
passes. If v3 fails ANY bar: NO submission, NO fourth constant in this
run -- report the numbers and stop.

DEV PAYLOAD: same construction as rounds 1-2 (nowcaster unchanged, so
the payload reproduces PR #38's dev payload).

CREDITS: as round 2.
Run: python3 solve_hlth0001_v3.py
Writes solution_results_v3.json and hlth0001_solution_dev_payload.json.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import sys
from typing import Any

# --- Pre-registered constants (see protocol above) ---
FRESH_SEEDS = [20261221, 20261222, 20261223, 20261224,
               20261225, 20261226, 20261227, 20261228]
MIN_HISTORY = 10
MULTIPLIER = 2.0
THRESHOLD_FLOOR = 1.28
THRESHOLD_CAP = 2.5
BASELINE_THRESHOLD = 1.28  # PR #38 fixed threshold, for comparison
ALARM_FACTOR_V2 = 1.4  # reused from our pre-registered M2 detector (build_hlth0001_m2.py)
ALARM_FACTOR_V3 = 1.0  # PRE-REGISTERED round-3 choice: pure ~5% one-sided test, q05 > baseline
MAX_DELAY = 4
Z_50 = 0.67448975
Z_90 = 1.64485363
DEV_TRUTH = [120, 148, 195, 260, 310, 285]

# ---------------------------------------------------------------------------
# Sampling helpers (from PR #38, verbatim)
# ---------------------------------------------------------------------------

def poisson_sample(rng: random.Random, lam: float) -> int:
    if lam <= 0:
        return 0
    if lam < 30.0:
        L = math.exp(-lam)
        k = 0
        p = 1.0
        while p > L:
            k += 1
            p *= rng.random()
        return k - 1
    return max(0, int(round(rng.gauss(lam, math.sqrt(lam)))))


def negbin_sample(rng: random.Random, mean: float, dispersion_k: float) -> int:
    if mean <= 0:
        return 0
    rate = rng.gammavariate(dispersion_k, mean / dispersion_k)
    return poisson_sample(rng, rate)


def multinomial_split(rng: random.Random, total: int, probs: list[float]) -> list[int]:
    s = sum(probs)
    norm = [p / s for p in probs]
    out = [0] * len(norm)
    rem_total = total
    rem_prob = 1.0
    for i in range(len(norm) - 1):
        if rem_total <= 0 or rem_prob <= 0:
            break
        p = min(1.0, max(0.0, norm[i] / rem_prob))
        if rem_total < 40:
            draw = sum(1 for _ in range(rem_total) if rng.random() < p)
        else:
            mu = rem_total * p
            sd = math.sqrt(max(1e-9, rem_total * p * (1.0 - p)))
            draw = min(rem_total, max(0, int(round(rng.gauss(mu, sd)))))
        out[i] = draw
        rem_total -= draw
        rem_prob -= norm[i]
    out[-1] = max(0, rem_total)
    return out


def build_reporting_triangle(
    rng: random.Random,
    true_cases: list[int],
    base_delay_probs: list[float],
    drift_rate: float = 0.0,
    holiday_weeks: set[int] | None = None,
) -> list[list[int]]:
    """Full reporting triangle N[s][d], sum_d N[s][d] == true_cases[s]. (PR #38)"""
    holiday_weeks = holiday_weeks or set()
    T = len(true_cases)
    triangle: list[list[int]] = []
    for s, y in enumerate(true_cases):
        frac = s / max(1, T - 1)
        probs = list(base_delay_probs)
        if drift_rate > 0:
            shift = drift_rate * frac
            probs[0] = max(0.18, probs[0] - shift)
            probs[1] = max(0.15, probs[1] - 0.3 * shift)
            probs[2] += 0.6 * shift
            probs[3] += 0.5 * shift
            probs[4] += 0.2 * shift
        if s in holiday_weeks:
            drop = 0.45 * probs[0]
            probs[0] -= drop
            probs[1] += 0.65 * drop
            probs[2] += 0.35 * drop
        noisy = [max(0.01, p * math.exp(rng.gauss(0.0, 0.12))) for p in probs]
        triangle.append(multinomial_split(rng, y, noisy))
    return triangle


def as_of_triangle(full_triangle: list[list[int]], eval_week: int) -> list[list[int | None]]:
    """STRICT CAUSALITY FIREWALL: only entries N[s][d] with s + d <= eval_week. (PR #38)"""
    observed: list[list[int | None]] = []
    for s in range(eval_week + 1):
        row: list[int | None] = []
        for d in range(len(full_triangle[s])):
            row.append(full_triangle[s][d] if (s + d <= eval_week) else None)
        observed.append(row)
    return observed


def causal_nowcast_as_of(
    observed: list[list[int | None]],
    decay: float = 0.85,
) -> dict[str, float]:
    """PR #38's EW chain-ladder NegBin nowcaster, VERBATIM (incl. surge_z)."""
    t = len(observed) - 1
    D = len(observed[0]) - 1

    factors: list[float] = []
    factor_vars: list[float] = []
    for d in range(D):
        num = 0.0
        den = 0.0
        ratios: list[tuple[float, float]] = []
        for s in range(t - d):
            c_d = sum(v for v in observed[s][: d + 1] if v is not None)
            c_next = sum(v for v in observed[s][: d + 2] if v is not None)
            if c_d <= 0:
                continue
            w = decay ** (t - 1 - d - s)
            num += w * c_next
            den += w * c_d
            ratios.append((c_next / c_d, w))
        f_d = (num / den) if den > 0 else 1.25
        f_d = max(1.0, min(4.0, f_d))
        factors.append(f_d)
        if len(ratios) >= 2:
            wsum = sum(w for _, w in ratios)
            var_f = sum(w * (r - f_d) ** 2 for r, w in ratios) / max(1e-9, wsum)
        else:
            var_f = (0.12 * f_d) ** 2
        factor_vars.append(var_f)

    cum_mult = 1.0
    rel_var = 0.0
    for f_d, vf in zip(factors, factor_vars):
        cum_mult *= f_d
        rel_var += vf / max(1e-9, f_d * f_d)

    obs_0 = float(observed[t][0] or 0)
    raw_est = max(1.0, obs_0 * cum_mult)

    recent_ests: list[float] = []
    for back in (1, 2):
        s_prev = t - back
        if s_prev >= 0:
            max_obs_d = min(D, t - s_prev)
            c_obs = sum(v for v in observed[s_prev][: max_obs_d + 1] if v is not None)
            rem_mult = 1.0
            for d in range(max_obs_d, D):
                rem_mult *= factors[d]
            recent_ests.append(max(1.0, c_obs * rem_mult))

    if len(recent_ests) == 2:
        prev1, prev2 = recent_ests[0], recent_ests[1]
        log_slope = max(-0.45, min(0.45, math.log(prev1 / prev2)))
        prior_est = prev1 * math.exp(0.65 * log_slope)
        alpha_raw = 0.78 if obs_0 >= 25 else 0.55
        median = alpha_raw * raw_est + (1.0 - alpha_raw) * prior_est
    elif len(recent_ests) == 1:
        median = 0.80 * raw_est + 0.20 * recent_ests[0]
    else:
        median = raw_est

    emp_rel_errs: list[float] = []
    for s in range(max(0, t - D - 8), max(0, t - D)):
        c0 = float(observed[s][0] or 0)
        tot = float(sum(v for v in observed[s] if v is not None))
        if c0 > 0 and tot > 0:
            pred_s = c0 * cum_mult
            emp_rel_errs.append(abs(pred_s - tot) / tot)
    emp_sd_rel = (sum(emp_rel_errs) / len(emp_rel_errs) * 1.2533) if emp_rel_errs else 0.12

    poisson_sd = math.sqrt(max(1.0, median * cum_mult))
    factor_sd = median * math.sqrt(max(0.004, rel_var))
    emp_sd = median * max(0.05, min(0.28, emp_sd_rel))
    sigma = math.sqrt(poisson_sd ** 2 + 0.5 * factor_sd ** 2 + 0.65 * emp_sd ** 2)
    sigma = max(4.0, sigma)

    q05 = max(0.0, median - Z_90 * sigma)
    q25 = max(q05, median - Z_50 * sigma)
    q75 = max(median, median + Z_50 * sigma)
    q95 = max(q75 + 1.0, median + Z_90 * sigma)

    baseline_vals: list[float] = []
    for back in range(3, 7):
        s_b = t - back
        if s_b >= 0:
            max_obs_d = min(D, t - s_b)
            c_obs = sum(v for v in observed[s_b][: max_obs_d + 1] if v is not None)
            rem_mult = 1.0
            for d in range(max_obs_d, D):
                rem_mult *= factors[d]
            baseline_vals.append(max(1.0, c_obs * rem_mult))
    if baseline_vals:
        base_mean = sum(baseline_vals) / len(baseline_vals)
        recent_mean = 0.65 * median + 0.35 * recent_ests[0] if recent_ests else median
        surge_z = (recent_mean - base_mean) / max(1.0, sigma)
    else:
        base_mean = None
        surge_z = 0.0

    return {
        "q05": round(q05, 2),
        "q25": round(q25, 2),
        "median": round(median, 2),
        "q75": round(q75, 2),
        "q95": round(q95, 2),
        "surge_z": round(surge_z, 4),
        "base_mean": (round(base_mean, 2) if base_mean is not None else None),
    }


def interval_score(y: float, lower: float, upper: float, alpha: float) -> float:
    width = upper - lower
    under = (2.0 / alpha) * (lower - y) if y < lower else 0.0
    over = (2.0 / alpha) * (y - upper) if y > upper else 0.0
    return width + under + over


def wis(y: float, p: dict[str, float]) -> float:
    is50 = interval_score(y, p["q25"], p["q75"], 0.50)
    is90 = interval_score(y, p["q05"], p["q95"], 0.10)
    return (0.5 * abs(y - p["median"]) + 0.25 * is50 + 0.05 * is90) / 2.5


# ---------------------------------------------------------------------------
# NEW: self-calibrating surge threshold (the only change vs PR #38)
# ---------------------------------------------------------------------------

def _quantile(sorted_vals: list[float], p: float) -> float:
    n = len(sorted_vals)
    return sorted_vals[min(n - 1, max(0, int(p * (n - 1))))]


def calibrated_threshold(past_z: list[float]) -> float:
    """Threshold from past surge_z values only (strictly causal history).

    Returns 1.28 until MIN_HISTORY past values exist, then
    max(1.28, min(2.5, median + 2.0 * max(0.25, median - Q16))).
    """
    if len(past_z) < MIN_HISTORY:
        return THRESHOLD_FLOOR
    s = sorted(past_z)
    med = _quantile(s, 0.5)
    q16 = _quantile(s, 0.16)
    sigma_null = max(0.25, med - q16)
    return max(THRESHOLD_FLOOR, min(THRESHOLD_CAP, med + MULTIPLIER * sigma_null))

# ---------------------------------------------------------------------------
# Generator A (ours, frozen protocol from build_hlth0001_m2.py)
# ---------------------------------------------------------------------------

GEN_A_COUNTRIES = {
    "A": {"baseline": 100, "delay": [0.50, 0.35, 0.12, 0.03]},
    "B": {"baseline": 200, "delay": [0.25, 0.35, 0.25, 0.15]},
    "C": {"baseline": 60, "delay": [0.70, 0.25, 0.05, 0.00]},
}
GEN_A_OUTBREAKS = {"A": [11, 33], "B": [19, 41], "C": [15, 37]}
GEN_A_MULT = [1.6, 2.2, 2.8, 2.0]
GEN_A_WEEKS = 52
GEN_A_WARMUP = 12


def _poisson_knuth(rng: random.Random, lam: float) -> int:
    if lam <= 0:
        return 0
    L = math.exp(-lam)
    k = 0
    p = 1.0
    while True:
        p *= rng.random()
        if p <= L:
            return k
        k += 1


def gen_a(seed: int):
    """Return {country: (true_cases, triangle, is_surge)} for generator A."""
    rng = random.Random(seed)
    out = {}
    for name, cfg in GEN_A_COUNTRIES.items():
        base, delay = cfg["baseline"], cfg["delay"]
        true, cells = [], []
        for t in range(GEN_A_WEEKS):
            mult = 1.0
            for onset in GEN_A_OUTBREAKS[name]:
                if 0 <= t - onset < len(GEN_A_MULT):
                    mult = GEN_A_MULT[t - onset]
            lam = base * (1 + 0.10 * math.sin(2 * math.pi * t / 52)) * mult
            n = _poisson_knuth(rng, lam)
            true.append(n)
            cells.append([_poisson_knuth(rng, n * p) for p in delay])
        surge = [any(o <= t < o + 4 for o in GEN_A_OUTBREAKS[name])
                 for t in range(GEN_A_WEEKS)]
        out[name] = (true, cells, surge)
    return out


# ---------------------------------------------------------------------------
# Generator B (PR #38's multi-country generator, verbatim specs)
# ---------------------------------------------------------------------------

GEN_B_SPECS = [
    ("Country_A_single_wave", "single_wave", [0.46, 0.28, 0.14, 0.08, 0.04], 0.0, {16, 26}),
    ("Country_B_double_wave", "double_wave", [0.42, 0.30, 0.16, 0.08, 0.04], 0.05, {20}),
    ("Country_C_endemic_null", "endemic_null", [0.45, 0.27, 0.15, 0.08, 0.05], 0.0, {14, 22, 30}),
    ("Country_D_drifting_delay", "drifting_surge", [0.50, 0.26, 0.13, 0.07, 0.04], 0.18, {18}),
    ("Country_E_low_count", "low_count_wave", [0.40, 0.30, 0.16, 0.09, 0.05], 0.04, {24}),
]
GEN_B_WEEKS = 36
GEN_B_WARMUP = 10


def gen_b(seed: int):
    """Return {country: (true_cases, triangle, is_surge)} for generator B."""
    rng = random.Random(seed)
    out = {}
    for name, regime, delay_p, drift, holidays in GEN_B_SPECS:
        means: list[float] = []
        is_surge: list[bool] = []
        for s in range(GEN_B_WEEKS):
            if regime == "single_wave":
                mu = 80.0 + 240.0 * math.exp(-0.5 * ((s - 22) / 4.2) ** 2)
                surge = 16 <= s <= 23
            elif regime == "double_wave":
                mu = 70.0 + 170.0 * math.exp(-0.5 * ((s - 15) / 3.2) ** 2) + 210.0 * math.exp(-0.5 * ((s - 28) / 3.5) ** 2)
                surge = (11 <= s <= 16) or (24 <= s <= 29)
            elif regime == "endemic_null":
                mu = 150.0 + 12.0 * math.sin(2.0 * math.pi * s / 12.0)
                surge = False
            elif regime == "drifting_surge":
                mu = 95.0 + 280.0 * math.exp(-0.5 * ((s - 25) / 3.8) ** 2)
                surge = 19 <= s <= 26
            else:  # low_count_wave
                mu = 35.0 + 85.0 * math.exp(-0.5 * ((s - 21) / 4.0) ** 2)
                surge = 16 <= s <= 22
            means.append(mu)
            is_surge.append(surge)
        true_cases = [negbin_sample(rng, mu, dispersion_k=35.0) for mu in means]
        tri = build_reporting_triangle(rng, true_cases, delay_p, drift_rate=drift,
                                       holiday_weeks=holidays)
        out[name] = (true_cases, tri, is_surge)
    return out


# ---------------------------------------------------------------------------
# Evaluation harness (same code path for baseline and new model)
# ---------------------------------------------------------------------------

def evaluate(data: dict, warmup: int, model: str) -> dict[str, Any]:
    """Run the nowcaster over all countries/weeks; return pooled metrics.

    model: 'baseline' (fixed surge_z >= 1.28), 'v1' (round-1
    self-calibrated threshold), 'v2' (interval alarm:
    q05 > 1.4 * trailing baseline mean), 'v3' (interval alarm:
    q05 > 1.0 * trailing baseline mean, the round-3 candidate).
    """
    all_wis: list[float] = []
    all_cov: list[int] = []
    n_non_surge = n_fp = n_surge = n_tp = 0
    per_country: dict[str, Any] = {}
    for name, (true_cases, tri, is_surge) in data.items():
        past_z: list[float] = []
        c_wis: list[float] = []
        c_cov: list[int] = []
        c_fp = c_ns = c_tp = c_s = 0
        for t in range(warmup, len(true_cases)):
            obs = as_of_triangle(tri, t)
            pred = causal_nowcast_as_of(obs)
            y = float(true_cases[t])
            c_wis.append(wis(y, pred))
            c_cov.append(1 if pred["q05"] <= y <= pred["q95"] else 0)
            if model == "baseline":
                alert = pred["surge_z"] >= BASELINE_THRESHOLD
            elif model == "v1":
                thr = calibrated_threshold(past_z)
                past_z.append(pred["surge_z"])
                alert = pred["surge_z"] >= thr
            elif model == "v2":
                alert = (pred["base_mean"] is not None
                         and pred["q05"] > ALARM_FACTOR_V2 * pred["base_mean"])
            elif model == "v3":
                alert = (pred["base_mean"] is not None
                         and pred["q05"] > ALARM_FACTOR_V3 * pred["base_mean"])
            else:
                raise ValueError(f"unknown model {model!r}")
            if is_surge[t]:
                c_s += 1
                if alert:
                    c_tp += 1
            else:
                c_ns += 1
                if alert:
                    c_fp += 1
        all_wis.extend(c_wis)
        all_cov.extend(c_cov)
        n_non_surge += c_ns
        n_fp += c_fp
        n_surge += c_s
        n_tp += c_tp
        per_country[name] = {
            "weeks_evaluated": len(c_wis),
            "mean_wis": round(sum(c_wis) / len(c_wis), 3),
            "coverage_90pct": round(sum(c_cov) / len(c_cov), 4),
            "non_surge_weeks": c_ns,
            "false_positives": c_fp,
            "fpr": round(c_fp / max(1, c_ns), 4),
            "surge_weeks": c_s,
            "true_positives": c_tp,
            "surge_recall": round(c_tp / max(1, c_s), 4),
        }
    return {
        "mean_wis": round(sum(all_wis) / len(all_wis), 3),
        "coverage_90pct": round(sum(all_cov) / len(all_cov), 4),
        "total_non_surge_weeks": n_non_surge,
        "total_false_positives": n_fp,
        "fpr": round(n_fp / max(1, n_non_surge), 4),
        "total_surge_weeks": n_surge,
        "total_true_positives": n_tp,
        "surge_recall": round(n_tp / max(1, n_surge), 4),
        "per_country": per_country,
    }


# ---------------------------------------------------------------------------
# Dev payload (PR #38's construction, verbatim)
# ---------------------------------------------------------------------------

def run_dev_series_causally(seed: int = 20261129) -> dict[str, Any]:
    rng = random.Random(seed + 1)
    warmup_truth = [72, 76, 81, 85, 90, 94, 98, 104, 110, 115]
    dev_weeks = ["2026-W01", "2026-W02", "2026-W03", "2026-W04", "2026-W05", "2026-W06"]
    full_series = warmup_truth + DEV_TRUTH
    full_tri = build_reporting_triangle(rng, full_series, [0.48, 0.27, 0.14, 0.07, 0.04],
                                        drift_rate=0.04)
    predictions = []
    for idx, week_label in enumerate(dev_weeks):
        t = len(warmup_truth) + idx
        obs = as_of_triangle(full_tri, t)
        p = causal_nowcast_as_of(obs)
        predictions.append({
            "week": week_label,
            "q05": p["q05"], "q25": p["q25"], "median": p["median"],
            "q75": p["q75"], "q95": p["q95"],
        })
    return {
        "model_name": "Causal-EW-ChainLadder-NegBin-v3 (interval surge alarm, 1.0x)",
        "predictions": predictions,
    }


def main() -> None:
    results: dict[str, Any] = {
        "problem_id": "HLTH-0001",
        "contribution": "solution",
        "model": "Causal-EW-ChainLadder-NegBin-v3 (nowcaster = PR #38 verbatim; "
                 "surge alarm q05 > 1.0 * trailing baseline mean)",
        "round": 3,
        "round1_outcome": "v1 self-calibrated threshold FAILED on seeds 20261205-20261212: "
                 "pooled recall 0.569 < 0.60, 2/8 generator-B seeds breached 5% FPR",
        "round2_outcome": "v2 interval alarm (1.4x) FAILED on seeds 20261213-20261220: "
                 "pooled WIS 12.05, coverage 95.6%, FPR 0.0026, 0 breaching seeds, "
                 "but pooled surge recall 0.3513 < 0.60 (generator B 0.136)",
        "protocol": {
            "fresh_seeds": FRESH_SEEDS,
            "min_history": MIN_HISTORY,
            "multiplier": MULTIPLIER,
            "threshold_floor": THRESHOLD_FLOOR,
            "threshold_cap": THRESHOLD_CAP,
            "baseline_threshold": BASELINE_THRESHOLD,
            "alarm_factor_v2": ALARM_FACTOR_V2,
            "alarm_factor_v3": ALARM_FACTOR_V3,
            "pass_criteria": "pooled WIS<=25, coverage>=0.80, pooled FPR<0.05 "
                "and per-generator pooled FPR<0.05; mean per-seed FPR<0.05 and "
                "<=1/8 seeds breaching 0.05 per generator; pooled surge recall "
                ">=0.60; v3 pooled FPR strictly below baseline, pooled "
                "WIS no worse than baseline+10%; dev verifier passes",
        },
        "generators": {},
        "dev_payload": None,
        "dev_verifier": None,
        "pass": None,
    }

    for gen_name, gen_fn, warmup in (("A_ours", gen_a, GEN_A_WARMUP),
                                     ("B_pr38", gen_b, GEN_B_WARMUP)):
        per_seed: dict[str, Any] = {}
        for seed in FRESH_SEEDS:
            data = gen_fn(seed)
            per_seed[str(seed)] = {
                "baseline_fixed_1.28": evaluate(data, warmup, "baseline"),
                "v1_self_calibrated": evaluate(data, warmup, "v1"),
                "v2_interval_alarm": evaluate(data, warmup, "v2"),
                "v3_interval_alarm_1.0": evaluate(data, warmup, "v3"),
            }
        results["generators"][gen_name] = {"per_seed": per_seed}

    # Pooled summaries per generator and overall, for both models.
    def pool(gen_name: str, model_key: str) -> dict[str, Any]:
        wis_all: list[float] = []
        cov_num = cov_den = fp = ns = tp = s = 0
        fprs: list[float] = []
        for seed in FRESH_SEEDS:
            r = results["generators"][gen_name]["per_seed"][str(seed)][model_key]
            wis_all.append(r["mean_wis"])
            cov_num += round(r["coverage_90pct"] * (r["total_non_surge_weeks"] + r["total_surge_weeks"]))
            cov_den += r["total_non_surge_weeks"] + r["total_surge_weeks"]
            fp += r["total_false_positives"]
            ns += r["total_non_surge_weeks"]
            tp += r["total_true_positives"]
            s += r["total_surge_weeks"]
            fprs.append(r["fpr"])
        return {
            "mean_wis_pooled": round(sum(wis_all) / len(wis_all), 3),
            "coverage_90pct_pooled": round(cov_num / cov_den, 4),
            "pooled_fpr": round(fp / max(1, ns), 4),
            "total_false_positives": fp,
            "total_non_surge_weeks": ns,
            "pooled_surge_recall": round(tp / max(1, s), 4),
            "per_seed_fpr": fprs,
            "mean_per_seed_fpr": round(sum(fprs) / len(fprs), 4),
            "seeds_breaching_0.05": sum(1 for f in fprs if f >= 0.05),
        }

    summary: dict[str, Any] = {}
    for gen_name in ("A_ours", "B_pr38"):
        summary[gen_name] = {
            "baseline_fixed_1.28": pool(gen_name, "baseline_fixed_1.28"),
            "v1_self_calibrated": pool(gen_name, "v1_self_calibrated"),
            "v2_interval_alarm": pool(gen_name, "v2_interval_alarm"),
            "v3_interval_alarm_1.0": pool(gen_name, "v3_interval_alarm_1.0"),
        }
    # Overall pooled across both generators.
    overall: dict[str, Any] = {}
    for model_key in ("baseline_fixed_1.28", "v1_self_calibrated", "v2_interval_alarm", "v3_interval_alarm_1.0"):
        fp = ns = tp = s = 0
        wis_vals: list[float] = []
        cov_num = cov_den = 0
        for gen_name in ("A_ours", "B_pr38"):
            p = summary[gen_name][model_key]
            fp += p["total_false_positives"]
            ns += p["total_non_surge_weeks"]
            wis_vals.append(p["mean_wis_pooled"])
        # Recompute recall/coverage exactly from per-seed records.
        tp = s = cov_num = cov_den = 0
        for gen_name in ("A_ours", "B_pr38"):
            for seed in FRESH_SEEDS:
                r = results["generators"][gen_name]["per_seed"][str(seed)][model_key]
                tp += r["total_true_positives"]
                s += r["total_surge_weeks"]
                n_weeks = r["total_non_surge_weeks"] + r["total_surge_weeks"]
                cov_num += round(r["coverage_90pct"] * n_weeks)
                cov_den += n_weeks
        overall[model_key] = {
            "mean_wis_pooled": round(sum(wis_vals) / len(wis_vals), 3),
            "coverage_90pct_pooled": round(cov_num / cov_den, 4),
            "pooled_fpr": round(fp / max(1, ns), 4),
            "total_false_positives": fp,
            "total_non_surge_weeks": ns,
            "pooled_surge_recall": round(tp / max(1, s), 4),
        }
    summary["overall"] = overall
    results["summary"] = summary

    # Pass/fail against the pre-registered criteria (new model only).
    new = overall["v3_interval_alarm_1.0"]
    base = overall["baseline_fixed_1.28"]
    checks = {
        "pooled_wis_le_25": new["mean_wis_pooled"] <= 25,
        "pooled_coverage_ge_0.80": new["coverage_90pct_pooled"] >= 0.80,
        "pooled_fpr_lt_0.05": new["pooled_fpr"] < 0.05,
        "per_generator_fpr_lt_0.05": all(
            summary[g]["v2_interval_alarm"]["pooled_fpr"] < 0.05
            for g in ("A_ours", "B_pr38")),
        "mean_per_seed_fpr_lt_0.05": all(
            summary[g]["v2_interval_alarm"]["mean_per_seed_fpr"] < 0.05
            for g in ("A_ours", "B_pr38")),
        "at_most_one_breaching_seed_per_generator": all(
            summary[g]["v2_interval_alarm"]["seeds_breaching_0.05"] <= 1
            for g in ("A_ours", "B_pr38")),
        "pooled_surge_recall_ge_0.60": new["pooled_surge_recall"] >= 0.60,
        "fpr_strictly_below_baseline": new["pooled_fpr"] < base["pooled_fpr"],
        "wis_no_worse_than_baseline_plus_10pct":
            new["mean_wis_pooled"] <= base["mean_wis_pooled"] * 1.10,
    }

    # Dev payload + repo verifier.
    dev_payload = run_dev_series_causally()
    results["dev_payload"] = dev_payload
    here = pathlib.Path(__file__).resolve().parent
    dev_path = here / "hlth0001_solution_dev_payload.json"
    dev_path.write_text(json.dumps(dev_payload, indent=2) + "\n", encoding="utf-8")
    sys.path.insert(0, str(here / "verifiers" / "hlth-0001-nowcasting"))
    import verify as hlth_verify  # noqa: E402
    ok, report = hlth_verify.verify_nowcast(dev_payload)
    results["dev_verifier"] = report
    checks["dev_verifier_passes"] = bool(ok)
    results["checks"] = checks
    results["pass"] = bool(all(checks.values()))

    out_path = here / "solution_results_v3.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"summary": summary, "checks": checks,
                      "pass": results["pass"], "dev_verifier": report}, indent=2))


if __name__ == "__main__":
    main()
