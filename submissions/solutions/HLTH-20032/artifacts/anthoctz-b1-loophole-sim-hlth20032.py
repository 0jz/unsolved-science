#!/usr/bin/env python3
"""HLTH-20032 second spec audit: fixed-seed null simulations of the HLTH-20032-B1 pass criteria.

Python 3.10+, standard library only, no network. Deterministic (SEED = 20032).

    python anthoctz-b1-loophole-sim-hlth20032.py            # prints the tables, writes the results JSON next to it
    python anthoctz-b1-loophole-sim-hlth20032.py --check    # also asserts the committed results JSON is reproduced

Every scenario is a NULL world: no intervention has any effect on true breast-cancer mortality.
The question is how often the B1 wording (merged audit jakeybakeypants-spec-audit-womens-cancers-global-health)
would still be satisfied. All inputs are illustrative assumptions stated below, not registry data.

A. Co-primary 2, ">= 2.5% annual ASMR reduction sustained over >= 3 consecutive years in named LMIC/LIC
   populations": B1 fixes neither the population, nor the calendar window, nor a minimum number of deaths,
   nor a statistical test. Flat true rate + Poisson noise + free choice of registry and window.
B. Co-primary 2 again: flat true rate, but the share of deaths that reach the cause-of-death statistics
   drifts down. The observed rate "falls" although nobody is saved.
C. Co-primary 1, ">= 60% Stage I/II (or >= +15 pp stage shift)": screen-detected non-lethal lesions are added
   to the denominator and numerator; lethal cancers and deaths are unchanged.
D. A and C together (B1 requires both co-primaries), for one programme that may pick its registry afterwards.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import sys

SEED = 20032
TRUE_RATE = 15e-5          # flat true breast-cancer death rate per woman-year (assumption, no trend)
YEARS = 13                 # e.g. 2010..2022 of available registry years
THRESH = 0.025             # B1: >= 2.5 % per year
RUN = 3                    # B1: >= 3 consecutive years
POP_SIZES = [100_000, 500_000, 2_000_000, 10_000_000]   # women covered by one registry
K_REGISTRIES = 20          # registries a claimant can choose from afterwards
REPS = 20_000
BASE_EARLY = 0.35          # baseline share of Stage I/II among symptomatic cancers (assumption)
COHORT = 2_000             # symptomatic invasive cancers in the evaluation cohort


def poisson(rng: random.Random, lam: float) -> int:
    if lam > 60:           # normal approximation, adequate for lam > 60
        return max(0, int(round(rng.gauss(lam, math.sqrt(lam)))))
    limit, k, p = math.exp(-lam), 0, 1.0
    while True:
        p *= rng.random()
        if p <= limit:
            return k
        k += 1


def series(rng: random.Random, pop: int, completeness: list[float] | None = None) -> list[int]:
    return [poisson(rng, pop * TRUE_RATE * (completeness[t] if completeness else 1.0)) for t in range(YEARS)]


def strict_pass(d: list[int], start: int) -> bool:
    """Each of RUN consecutive year-on-year changes is a fall of >= THRESH."""
    return all(d[t] > 0 and d[t + 1] <= d[t] * (1 - THRESH) for t in range(start, start + RUN))


def mean_pass(d: list[int], start: int) -> bool:
    """Annualised fall over the RUN-year window is >= THRESH."""
    return d[start] > 0 and d[start + RUN] <= d[start] * (1 - THRESH) ** RUN


def tested_pass(d: list[int], start: int) -> bool:
    """Proposed fix: same point criterion on a PRE-SPECIFIED window plus a one-sided test (alpha 0.025)
    that the rate ratio end/start is below 1."""
    a, b = d[start], d[start + RUN]
    if a == 0 or b == 0 or not mean_pass(d, start):
        return False
    z = math.log(b / a) / math.sqrt(1 / a + 1 / b)
    return z < -1.959964


def windows() -> range:
    return range(YEARS - RUN)


def scenario_a(rng: random.Random) -> dict:
    out: dict = {"by_population": [], "pick_any_of_k": {}}
    for pop in POP_SIZES:
        c = {"strict_any_window": 0, "mean_any_window": 0, "mean_prespecified_window": 0, "tested_prespecified_window": 0}
        for _ in range(REPS):
            d = series(rng, pop)
            c["strict_any_window"] += any(strict_pass(d, s) for s in windows())
            c["mean_any_window"] += any(mean_pass(d, s) for s in windows())
            c["mean_prespecified_window"] += mean_pass(d, YEARS - RUN - 1)
            c["tested_prespecified_window"] += tested_pass(d, YEARS - RUN - 1)
        out["by_population"].append({"women_covered": pop, "expected_deaths_per_year": round(pop * TRUE_RATE, 1),
                                     **{k: round(v / REPS, 4) for k, v in c.items()}})
    reps_k = REPS // 4
    hit = {"strict": 0, "mean": 0}
    for _ in range(reps_k):
        s_ok = m_ok = False
        for _ in range(K_REGISTRIES):
            pop = int(math.exp(rng.uniform(math.log(100_000), math.log(3_000_000))))
            d = series(rng, pop)
            s_ok = s_ok or any(strict_pass(d, s) for s in windows())
            m_ok = m_ok or any(mean_pass(d, s) for s in windows())
        hit["strict"] += s_ok
        hit["mean"] += m_ok
    out["pick_any_of_k"] = {"k": K_REGISTRIES, "women_covered_range": [100_000, 3_000_000], "replicates": reps_k,
                            "p_at_least_one_passes_strict": round(hit["strict"] / reps_k, 4),
                            "p_at_least_one_passes_mean": round(hit["mean"] / reps_k, 4)}
    return out


def scenario_b(rng: random.Random) -> dict:
    """Completeness of cause-of-death capture falls 3 % per year (relative) from 60 %."""
    comp = [0.60 * 0.97 ** t for t in range(YEARS)]
    pop, c = 10_000_000, {"strict_any_window": 0, "mean_any_window": 0, "tested_prespecified_window": 0}
    for _ in range(REPS):
        d = series(rng, pop, comp)
        c["strict_any_window"] += any(strict_pass(d, s) for s in windows())
        c["mean_any_window"] += any(mean_pass(d, s) for s in windows())
        c["tested_prespecified_window"] += tested_pass(d, YEARS - RUN - 1)
    return {"women_covered": pop, "true_annual_change_pct": 0.0, "observed_expected_annual_change_pct": -3.0,
            "completeness_first_year": round(comp[0], 3), "completeness_last_year": round(comp[-1], 3),
            **{k: round(v / REPS, 4) for k, v in c.items()}}


def scenario_c(rng: random.Random) -> dict:
    rows = []
    for extra in (0.0, 0.10, 0.20, 0.30, 0.45, 0.625):
        shares = []
        for _ in range(2_000):
            early = sum(rng.random() < BASE_EARLY for _ in range(COHORT))
            added = int(round(COHORT * extra))      # non-lethal screen-detected Stage I lesions
            shares.append((early + added) / (COHORT + added))
        shares.sort()
        mean = sum(shares) / len(shares)
        rows.append({"extra_nonlethal_cases_per_100_symptomatic": round(extra * 100, 1),
                     "analytic_early_share": round((BASE_EARLY + extra) / (1 + extra), 4),
                     "simulated_early_share_mean": round(mean, 4),
                     "simulated_2.5_97.5_pct": [round(shares[49], 4), round(shares[1949], 4)],
                     "stage_shift_pp": round(((BASE_EARLY + extra) / (1 + extra) - BASE_EARLY) * 100, 1),
                     "passes_plus_15pp": (BASE_EARLY + extra) / (1 + extra) - BASE_EARLY >= 0.15 - 1e-12,
                     "passes_60pct": (BASE_EARLY + extra) / (1 + extra) >= 0.60 - 1e-12,
                     "change_in_deaths": 0})
    return {"baseline_early_share": BASE_EARLY, "cohort_symptomatic_cancers": COHORT,
            "min_extra_fraction_for_plus_15pp": round(0.15 / (1 - BASE_EARLY - 0.15), 4),
            "min_extra_fraction_for_60pct": round((0.60 - BASE_EARLY) / (1 - 0.60), 4), "rows": rows}


def scenario_d(a: dict, c: dict) -> dict:
    """Both co-primaries under the null: stage criterion met through the +15 pp branch by dilution (certain
    once the extra-case fraction reaches the minimum in C), mortality criterion met by choosing a registry."""
    return {"stage_criterion": f"met with certainty once non-lethal screen-detected cases >= "
                               f"{c['min_extra_fraction_for_plus_15pp'] * 100:.0f} per 100 symptomatic cancers",
            "p_both_met_strict_reading": a["pick_any_of_k"]["p_at_least_one_passes_strict"],
            "p_both_met_mean_reading": a["pick_any_of_k"]["p_at_least_one_passes_mean"],
            "true_mortality_effect": 0.0}


def main() -> int:
    rng = random.Random(SEED)
    a = scenario_a(rng)
    b = scenario_b(rng)
    c = scenario_c(rng)
    res = {"problem_id": "HLTH-20032", "seed": SEED,
           "assumptions": {"true_rate_per_100k_women": TRUE_RATE * 1e5, "true_trend": "flat (no effect anywhere)",
                           "years_available": YEARS, "threshold_annual_fall": THRESH, "consecutive_years": RUN,
                           "replicates": REPS, "counts": "Poisson; crude rate stands in for the age-standardised rate"},
           "A_noise_and_selection": a, "B_completeness_drift": b, "C_stage_dilution": c,
           "D_both_coprimaries_null": scenario_d(a, c)}

    print("A. False-pass probability of co-primary 2 under a flat true rate")
    print(f"   {'women':>11} {'deaths/yr':>9} {'strict,any win':>15} {'mean,any win':>13} {'mean,fixed win':>15} {'fixed+test':>11}")
    for r in a["by_population"]:
        print(f"   {r['women_covered']:>11,} {r['expected_deaths_per_year']:>9} {r['strict_any_window']:>15.4f} "
              f"{r['mean_any_window']:>13.4f} {r['mean_prespecified_window']:>15.4f} {r['tested_prespecified_window']:>11.4f}")
    k = a["pick_any_of_k"]
    print(f"   choose 1 of {k['k']} registries afterwards: strict {k['p_at_least_one_passes_strict']:.4f}, "
          f"mean {k['p_at_least_one_passes_mean']:.4f}")
    print(f"B. Completeness drift (true change 0 %/yr, observed -3 %/yr): strict {b['strict_any_window']:.4f}, "
          f"mean {b['mean_any_window']:.4f}, fixed window + test {b['tested_prespecified_window']:.4f}")
    print("C. Stage dilution by non-lethal screen-detected cases (deaths unchanged)")
    for r in c["rows"]:
        print(f"   +{r['extra_nonlethal_cases_per_100_symptomatic']:>5} per 100: early share {r['analytic_early_share']:.3f} "
              f"(shift {r['stage_shift_pp']:+.1f} pp)  +15pp:{r['passes_plus_15pp']}  60%:{r['passes_60pct']}")
    print("D.", json.dumps(res["D_both_coprimaries_null"]))

    out = pathlib.Path(__file__).with_name("anthoctz-b1-loophole-sim-hlth20032-results.json")
    text = json.dumps(res, indent=2) + "\n"
    if "--check" in sys.argv:
        if not out.exists() or out.read_text(encoding="utf-8") != text:
            print("CHECK FAILED: results differ from the committed JSON")
            return 1
        print("CHECK OK: committed results reproduced exactly")
        return 0
    out.write_text(text, encoding="utf-8")
    print(f"Wrote {out.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
