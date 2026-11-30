#!/usr/bin/env python3.12
"""Empirical spec_audit for HLTH-20531 (Phosphate Control in Peritoneal Dialysis)."""

from __future__ import annotations

import json
import math
import random
import statistics
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.3390/nu15143161"
SEED = 20531


def fetch_json(url: str, timeout: int = 20) -> dict:
    headers = {"User-Agent": "HLTH-20531-spec-audit/1.0 (mailto:audit@example.org)"}
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_bibliography() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "pmid": "37513579",
        "pmcid": "PMC10386128",
        "crossref_title": (cr.get("title") or [""])[0],
        "crossref_journal": (cr.get("container-title") or [""])[0],
        "crossref_volume": cr.get("volume"),
        "crossref_issue": cr.get("issue"),
        "crossref_page": cr.get("page"),
        "crossref_published_year": (cr.get("published", {}).get("date-parts", [[None]])[0][0]),
        "crossref_is_referenced_by_count": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_primary_topic": primary_topic.get("display_name"),
        "openalex_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
    }


def fetch_ctgov_phosphate_gap() -> dict:
    def query_count(cond: str, term: str) -> dict:
        params = urllib.parse.urlencode(
            {
                "query.cond": cond,
                "query.term": term,
                "countTotal": "true",
                "pageSize": 100,
            }
        )
        data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{params}")
        studies = data.get("studies", [])
        statuses = Counter()
        results_posted = 0
        tenapanor_or_novel = 0
        rrf_or_pet = 0
        sample_ncts = []
        for st in studies:
            p = st.get("protocolSection", {})
            idm = p.get("identificationModule", {})
            stm = p.get("statusModule", {})
            txt = json.dumps(p).lower()
            statuses[stm.get("overallStatus", "UNKNOWN")] += 1
            if st.get("hasResults"):
                results_posted += 1
            if any(k in txt for k in ("tenapanor", "nhe3", "sucroferric", "ferric citrate")):
                tenapanor_or_novel += 1
            if any(k in txt for k in ("residual renal", "transporter", "peritoneal equilibration", "kt/v")):
                rrf_or_pet += 1
            if len(sample_ncts) < 5:
                sample_ncts.append(
                    {
                        "nct_id": idm.get("nctId"),
                        "status": stm.get("overallStatus"),
                        "has_results": bool(st.get("hasResults")),
                    }
                )
        return {
            "total_count": data.get("totalCount", len(studies)),
            "fetched_count": len(studies),
            "results_posted": results_posted,
            "tenapanor_sucroferric_ferric_citrate": tenapanor_or_novel,
            "rrf_or_pet_mentioned": rrf_or_pet,
            "statuses": dict(statuses.most_common()),
            "sample_ncts": sample_ncts,
        }

    pd = query_count("Peritoneal Dialysis", "phosphate OR hyperphosphatemia")
    hd = query_count("Hemodialysis", "phosphate OR hyperphosphatemia")
    return {
        "pd_phosphate_trials": pd,
        "hd_phosphate_trials": {
            "total_count": hd["total_count"],
            "results_posted_in_sample": hd["results_posted"],
        },
        "hd_to_pd_trial_ratio": round(hd["total_count"] / max(pd["total_count"], 1), 2),
    }


def simulate_pd_phosphate_loopholes(n: int = 1200) -> dict:
    """Quantify (1) U-shaped malnutrition reverse-causality under naive 'lower phosphate is better' scoring,
    and (2) residual renal function (RRF) + peritoneal transporter confounding vs urea Kt/V."""
    rng = random.Random(SEED)

    po4_vals: list[float] = []
    ktv_vals: list[float] = []
    rrf_vals: list[float] = []
    mort_by_band: dict[str, list[int]] = {"lt_3_1": [], "3_1_to_5_5": [], "gt_5_5": []}
    malnourished_lt_3_1 = 0
    adequacy_discordant_high_ktv_high_po4 = 0
    high_ktv_total = 0

    for _ in range(n):
        # Residual renal function (mL/min): 0 = anuric, >0 preserved
        anuric = rng.random() < 0.38
        rrf = 0.0 if anuric else max(0.5, rng.gauss(4.2, 1.8))
        # Peritoneal transporter type: Low / Average / High
        transporter = rng.choices(["low", "avg", "high"], weights=[0.25, 0.50, 0.25])[0]
        # Urea Kt/V often meets >=1.7 target even in low transporters via dwell adjustments
        ktv = max(1.2, rng.gauss(1.95 if transporter != "low" else 1.82, 0.22))
        # Protein-energy wasting (PEW / malnutrition) prevalence
        malnourished = rng.random() < 0.18

        # Peritoneal phosphate clearance drops sharply in low transporters despite adequate urea Kt/V
        transporter_penalty = {"low": 1.15, "avg": 0.35, "high": -0.25}[transporter]
        po4 = (
            5.25
            - 0.32 * rrf
            + transporter_penalty
            - (1.85 if malnourished else 0.0)
            + rng.gauss(0.0, 0.65)
        )
        po4 = max(1.8, min(9.5, po4))

        # U-shaped 2-year mortality: elevated for both hypophosphatemia/malnutrition (<3.1) and >5.5 mg/dL
        logit = -1.75
        if malnourished:
            logit += 1.35
        if po4 < 3.1:
            logit += 0.55
        elif po4 > 5.5:
            logit += 0.38 * (po4 - 5.5)
        if anuric:
            logit += 0.65
        p_mort = 1.0 / (1.0 + math.exp(-logit))
        died = 1 if rng.random() < p_mort else 0

        po4_vals.append(po4)
        ktv_vals.append(ktv)
        rrf_vals.append(rrf)
        if po4 < 3.1:
            mort_by_band["lt_3_1"].append(died)
            if malnourished:
                malnourished_lt_3_1 += 1
        elif po4 <= 5.5:
            mort_by_band["3_1_to_5_5"].append(died)
        else:
            mort_by_band["gt_5_5"].append(died)

        if ktv >= 1.7:
            high_ktv_total += 1
            if po4 > 5.5:
                adequacy_discordant_high_ktv_high_po4 += 1

    r_ktv_po4 = statistics.correlation(ktv_vals, po4_vals)
    r_rrf_po4 = statistics.correlation(rrf_vals, po4_vals)

    return {
        "seed": SEED,
        "cohort_n": n,
        "mortality_by_phosphate_band": {
            k: {"n": len(v), "mortality_rate": round(statistics.mean(v), 4)}
            for k, v in mort_by_band.items()
        },
        "malnourished_share_in_lt_3_1_band": round(
            malnourished_lt_3_1 / max(len(mort_by_band["lt_3_1"]), 1), 4
        ),
        "ktv_ge_1_7_but_po4_gt_5_5_rate": round(
            adequacy_discordant_high_ktv_high_po4 / max(high_ktv_total, 1), 4
        ),
        "pearson_r_ktv_vs_po4": round(r_ktv_po4, 4),
        "pearson_r_rrf_vs_po4": round(r_rrf_po4, 4),
    }


def main() -> None:
    report = {
        "bibliography": audit_bibliography(),
        "clinicaltrials_evidence": fetch_ctgov_phosphate_gap(),
        "simulation": simulate_pd_phosphate_loopholes(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
