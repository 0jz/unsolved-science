#!/usr/bin/env python3
"""
Reproducible zero-dependency live API & statistical-artifact audit for HLTH-20301:
"Adaptive thermogenesis: an unsolved problem in clinical physiology"
Source paper: International Journal of Obesity (2007), doi:10.1038/sj.ijo.0803658.

Audits:
  1. Crossref REST API: live verification of doi:10.1038/sj.ijo.0803658 (2007, IJO source),
     Fothergill et al. (2016, Obesity — 6-year persistent metabolic adaptation), and
     Cypess et al. (2009, NEJM — human brown adipose tissue).
  2. ClinicalTrials.gov v2 API: quantifies human trials of adaptive thermogenesis / metabolic
     adaptation, gold-standard calorimetry/DLW trials, and human BAT thermogenesis trials.
  3. Deterministic human REE simulation (seed=42, N=400 subjects, ZERO true adaptive
     thermogenesis, REE = 420 + 21.6*FFM + 4.5*FM kcal/day): quantifies spurious apparent
     metabolic adaptation created by (a) naive REE/BW ratio scaling (non-zero intercept bias)
     and (b) measuring REE during acute negative energy balance instead of weight stability,
     vs. unbiased weight-stabilized ANCOVA residualization.

Run:
  python3 submissions/solutions/HLTH-20301/artifacts/jakeybakeypants-baseline-audit-hlth20301.py

Writes jakeybakeypants-baseline-audit-hlth20301-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API fetches and checks pass.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import random
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20301-spec-audit/1.0 (mailto:audit@unsolved-science.org)"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CROSSREF_DOIS = [
    ("Source paper (2007, Int. J. Obes.)", "10.1038/sj.ijo.0803658"),
    ("Fothergill et al. (2016, Obesity — 6y follow-up)", "10.1002/oby.21538"),
    ("Cypess et al. (2009, NEJM — human BAT)", "10.1056/NEJMoa0810780"),
]


def fetch_json(url: str) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    for attempt in range(4):
        req = urllib.request.Request(url, headers=hdrs)
        try:
            with urllib.request.urlopen(req, timeout=25) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": " ".join((msg.get("container-title") or [""])[0].split()),
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def ctgov_count(params: dict[str, str]) -> int:
    q = dict(params)
    q["countTotal"] = "true"
    q["pageSize"] = "1"
    url = f"{CTGOV_URL}?{urllib.parse.urlencode(q)}"
    res = fetch_json(url)
    return int(res.get("totalCount", 0))


def simulate_ree_artifacts(seed: int = 42, n: int = 400) -> dict[str, Any]:
    """Simulate N=400 humans losing 12 kg (9.5 kg FM, 2.5 kg FFM) with ZERO true adaptive thermogenesis."""
    rng = random.Random(seed)
    # True physiological relation: REE = 420 + 21.6*FFM + 4.5*FM (non-zero intercept = 420 kcal/d)
    ratio_bw_errs = []
    acute_deficit_errs = []
    ancova_stable_errs = []

    for _ in range(n):
        ffm0 = rng.gauss(58.0, 9.0)
        fm0 = rng.gauss(38.0, 8.0)
        bw0 = ffm0 + fm0
        ree0_true = 420.0 + 21.6 * ffm0 + 4.5 * fm0
        ree0_obs = ree0_true + rng.gauss(0.0, 65.0)

        # Weight loss: 9.5 kg FM + 2.5 kg FFM = 12.0 kg total, TRUE adaptive thermogenesis = 0.0 kcal/d
        ffm1 = ffm0 - 2.5
        fm1 = fm0 - 9.5
        bw1 = ffm1 + fm1
        ree1_true = 420.0 + 21.6 * ffm1 + 4.5 * fm1
        ree1_stable_obs = ree1_true + rng.gauss(0.0, 65.0)
        # Acute negative energy balance transiently suppresses REE by -135 kcal/d
        ree1_acute_obs = ree1_true - 135.0 + rng.gauss(0.0, 65.0)

        # Loophole A: Naive body-weight ratio scaling (assumes zero intercept)
        pred_ratio_bw = (ree0_obs / bw0) * bw1
        ratio_bw_errs.append(ree1_stable_obs - pred_ratio_bw)

        # Loophole B: Measuring during acute negative energy balance vs. true FFM+FM model
        acute_deficit_errs.append(ree1_acute_obs - ree1_true)

        # Proper: Weight-stabilized ANCOVA residual against FFM + FM model
        ancova_stable_errs.append(ree1_stable_obs - ree1_true)

    return {
        "seed": seed,
        "n_subjects": n,
        "true_adaptive_thermogenesis_kcal_d": 0.0,
        "naive_bw_ratio_apparent_at_kcal_d": round(sum(ratio_bw_errs) / n, 1),
        "acute_energy_deficit_apparent_at_kcal_d": round(sum(acute_deficit_errs) / n, 1),
        "weight_stabilized_ancova_at_kcal_d": round(sum(ancova_stable_errs) / n, 1),
    }


def main() -> int:
    print("=" * 84)
    print("HLTH-20301 SPEC AUDIT · ADAPTIVE THERMOGENESIS (CROSSREF + CT.GOV + REE SIM)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  Crossref | {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d}")

    ct_queries: list[tuple[str, dict[str, str]]] = [
        ("adaptive_thermogenesis_all_trials", {"query.term": '"adaptive thermogenesis" OR "metabolic adaptation"'}),
        ("adaptive_thermogenesis_calorimetry_dlw", {"query.term": '("adaptive thermogenesis" OR "metabolic adaptation") AND ("calorimetry" OR "metabolic chamber" OR "doubly labeled water")'}),
        ("human_bat_thermogenesis_trials", {"query.term": '"brown adipose tissue" AND "thermogenesis"'}),
    ]
    ct_counts: dict[str, int] = {}
    print("-" * 84)
    for name, params in ct_queries:
        c = ctgov_count(params)
        ct_counts[name] = c
        print(f"  CT.gov   | {name:40s} = {c:6d}")

    sim = simulate_ree_artifacts(seed=42, n=400)
    print("-" * 84)
    print(f"  REE null simulation (N={sim['n_subjects']}, 12 kg loss, TRUE adaptive thermogenesis = 0.0 kcal/d):")
    print(f"    Naive REE/BW ratio scaling bias:           {sim['naive_bw_ratio_apparent_at_kcal_d']:+6.1f} kcal/d")
    print(f"    Acute negative-energy-balance confounding: {sim['acute_energy_deficit_apparent_at_kcal_d']:+6.1f} kcal/d")
    print(f"    Weight-stabilized ANCOVA residual:         {sim['weight_stabilized_ancova_at_kcal_d']:+6.1f} kcal/d")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20301",
        "crossref_literature": lit,
        "clinicaltrials_gov_counts": ct_counts,
        "ree_statistical_artifact_simulation": sim,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20301-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = (
        len(lit) == len(CROSSREF_DOIS)
        and ct_counts["adaptive_thermogenesis_all_trials"] >= 10
        and abs(sim["naive_bw_ratio_apparent_at_kcal_d"]) > 100.0
        and abs(sim["weight_stabilized_ancova_at_kcal_d"]) < 15.0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
