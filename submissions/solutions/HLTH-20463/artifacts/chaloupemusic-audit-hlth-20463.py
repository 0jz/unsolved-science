#!/usr/bin/env python3
"""Spec audit for HLTH-20463 (Nutrition-sensitive value chains). Standard library only.

Part A (optional, network): source-paper metadata from Crossref and OpenAlex, and whether a
verifier exists. Run with --offline to skip it.
Part B (deterministic, seed 20463): an identifiability check. A toy household model of a
value-chain intervention (higher producer price + productivity gain for a nutrient-dense food)
is swept over one parameter, the change in the share of own production kept for home
consumption. The value-chain KPIs that a "docker_benchmark" would naturally score (volume sold,
household income, household dietary diversity) improve in EVERY scenario, while the sign of the
target-group outcome (child intake of the targeted food) flips with that one parameter. The
parameter is exactly the empirical unknown the source paper flags, so no simulation can settle
the question, and any simulation can be tuned to "beat a baseline".

The numbers are illustrative model outputs, not empirical estimates.
"""
import json
import pathlib
import random
import statistics
import sys
import urllib.request

DOI = "10.1016/j.gfs.2017.07.002"
SEED = 20463
N = 2000  # households per arm


def fetch(url):
    req = urllib.request.Request(url, headers={"User-Agent": "spec-audit-script/1.0"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.load(r)


def metadata(repo_root):
    out = {}
    try:
        cr = fetch(f"https://api.crossref.org/works/{DOI}")["message"]
        oa = fetch(f"https://api.openalex.org/works/https://doi.org/{DOI}")
        out = {
            "title": oa["title"],
            "authors": [a["author"]["display_name"] for a in oa["authorships"]],
            "journal": cr["container-title"][0], "volume": cr.get("volume"), "pages": cr.get("page"),
            "crossref_type": cr.get("type"), "openalex_type": oa.get("type"),
            "openalex_primary_topic": (oa.get("primary_topic") or {}).get("display_name"),
            "crossref_citations": cr.get("is-referenced-by-count"), "openalex_citations": oa.get("cited_by_count"),
        }
    except Exception as e:  # network is optional
        out = {"error": repr(e)}
    if repo_root:
        out["verifier_dir_exists"] = (pathlib.Path(repo_root) / "verifiers/pending/hlth-20463").exists()
    return out


def household(rng, treated, keep_share_after):
    q0 = rng.lognormvariate(5.0, 0.5)            # kg/yr of the target food produced
    price0, keep0 = 1.0, 0.50                    # baseline price index, share kept at home
    other_income = rng.lognormvariate(6.0, 0.6)
    child_share = 0.15                           # child's share of home consumption of that food
    hdds0 = min(12, max(1, round(rng.gauss(5.0, 1.5))))
    if not treated:
        q, price, keep = q0, price0, keep0
    else:
        q, price, keep = q0 * 1.25, price0 * 1.30, keep_share_after
    sold = q * (1 - keep)
    income = other_income + sold * price
    income0 = other_income + q0 * (1 - keep0) * price0
    # extra income buys extra food groups for the household (adult-weighted purchases)
    hdds = min(12, hdds0 + (1.6 * (income / income0 - 1) if treated else 0))
    child_intake = q * keep * child_share
    return sold, income, hdds, child_intake


def scenario(keep_after, seed):
    rng = random.Random(seed)
    arms = {}
    for treated in (False, True):
        rows = [household(rng, treated, keep_after) for _ in range(N)]
        arms[treated] = [statistics.fmean(c) for c in zip(*rows)]
    c, t = arms[False], arms[True]
    return {
        "keep_share_after_intervention": keep_after,
        "volume_sold_change_pct": round(100 * (t[0] / c[0] - 1), 1),
        "household_income_change_pct": round(100 * (t[1] / c[1] - 1), 1),
        "household_dietary_diversity_change": round(t[2] - c[2], 2),
        "child_target_food_intake_change_pct": round(100 * (t[3] / c[3] - 1), 1),
    }


def main():
    offline = "--offline" in sys.argv
    repo = next((a for a in sys.argv[1:] if not a.startswith("--")), None)
    sweep = [scenario(k, SEED) for k in (0.50, 0.45, 0.40, 0.35, 0.30)]
    report = {
        "seed": SEED, "households_per_arm": N,
        "source_metadata": None if offline else metadata(repo),
        "identifiability_sweep": sweep,
        "value_chain_kpis_improve_in_all_scenarios": all(
            s["volume_sold_change_pct"] > 0 and s["household_income_change_pct"] > 0
            and s["household_dietary_diversity_change"] > 0 for s in sweep),
        "child_outcome_signs": sorted({(s["child_target_food_intake_change_pct"] > 0) - (s["child_target_food_intake_change_pct"] < 0) for s in sweep}),
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
