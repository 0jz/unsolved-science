#!/usr/bin/env python3.12
"""Empirical spec_audit for HLTH-20532 (Hemostatic Powders in NVUGIB)."""

from __future__ import annotations

import json
import random
import statistics
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.3390/medicina59010143"
SEED = 20532


def fetch_json(url: str, timeout: int = 20) -> dict:
    headers = {"User-Agent": "HLTH-20532-spec-audit/1.0 (mailto:audit@example.org)"}
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_bibliography() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "pmid": "36676767",
        "pmcid": "PMC9863809",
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


def fetch_ctgov_hemostatic_powder() -> dict:
    params = urllib.parse.urlencode(
        {
            "query.term": '("hemostatic powder" OR "TC-325" OR "Hemospray" OR "EndoClot" OR "UI-EWD" OR "Nexpowder" OR "Ankaferd") AND ("gastrointestinal bleeding" OR "gastrointestinal hemorrhage" OR "UGIB" OR "NVUGIB")',
            "countTotal": "true",
            "pageSize": 100,
        }
    )
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{params}")
    studies = data.get("studies", [])
    statuses = Counter()
    phases = Counter()
    results_posted = 0
    randomized = 0
    malignancy_focused = 0
    rebleeding_endpoint = 0
    post_2023_started = 0
    sample_ncts = []
    for st in studies:
        p = st.get("protocolSection", {})
        idm = p.get("identificationModule", {})
        stm = p.get("statusModule", {})
        dsm = p.get("designModule", {})
        txt = json.dumps(p).lower()
        statuses[stm.get("overallStatus", "UNKNOWN")] += 1
        ph_list = dsm.get("phases") or ["NA"]
        for ph in ph_list:
            phases[ph] += 1
        if st.get("hasResults"):
            results_posted += 1
        if (dsm.get("designInfo") or {}).get("allocation") == "RANDOMIZED":
            randomized += 1
        if any(k in txt for k in ("malignan", "tumor", "tumour", "cancer")):
            malignancy_focused += 1
        if "rebleed" in txt or "recurrent bleeding" in txt:
            rebleeding_endpoint += 1
        start_date = (stm.get("startDateStruct") or {}).get("date", "")
        if start_date >= "2023-02":
            post_2023_started += 1
        if len(sample_ncts) < 5:
            sample_ncts.append(
                {
                    "nct_id": idm.get("nctId"),
                    "status": stm.get("overallStatus"),
                    "allocation": (dsm.get("designInfo") or {}).get("allocation"),
                    "has_results": bool(st.get("hasResults")),
                }
            )
    return {
        "total_count": data.get("totalCount", len(studies)),
        "fetched_count": len(studies),
        "randomized_count": randomized,
        "results_posted": results_posted,
        "malignancy_mentioned": malignancy_focused,
        "rebleeding_endpoint_mentioned": rebleeding_endpoint,
        "post_2023_02_started": post_2023_started,
        "statuses": dict(statuses.most_common()),
        "phases": dict(phases.most_common()),
        "sample_ncts": sample_ncts,
    }


def simulate_nvugib_loopholes(n_per_arm: int = 300) -> dict:
    """Quantify (1) immediate vs 72h sustained hemostasis divergence across Forrest Ia/Ib/MR-NVUGIB,
    and (2) adjunctive+monotherapy pooling inflation masking Forrest Ia monotherapy failure."""
    rng = random.Random(SEED)

    # True probabilities (immediate_hemostasis, 72h_sustained_given_immediate)
    # HP monotherapy struggles to sustain hemostasis in high-pressure Forrest Ia spurting vs CHEP,
    # while outperforming CHEP on diffuse friable malignancy-related MR-NVUGIB.
    strata = {
        "forrest_ia_pud": {
            "hp_mono": (0.76, 0.56),
            "hp_adjunctive_chep": (0.94, 0.88),
            "chep_ctrl": (0.90, 0.85),
        },
        "forrest_ib_pud": {
            "hp_mono": (0.92, 0.82),
            "hp_adjunctive_chep": (0.96, 0.90),
            "chep_ctrl": (0.93, 0.88),
        },
        "malignancy_mr_nvugib": {
            "hp_mono": (0.91, 0.78),
            "hp_adjunctive_chep": (0.86, 0.72),
            "chep_ctrl": (0.64, 0.48),
        },
    }

    results: dict[str, dict] = {}
    pooled_hp_imm, pooled_hp_72h = [], []
    pooled_ia_mono_plus_adj_72h = []

    for stratum, arms in strata.items():
        results[stratum] = {}
        for arm, (p_imm, p_sust_cond) in arms.items():
            imm_list, sust_list = [], []
            for _ in range(n_per_arm):
                imm = 1 if rng.random() < p_imm else 0
                sust = 1 if (imm and rng.random() < p_sust_cond) else 0
                imm_list.append(imm)
                sust_list.append(sust)
                if arm == "hp_mono":
                    pooled_hp_imm.append(imm)
                    pooled_hp_72h.append(sust)
                if stratum == "forrest_ia_pud" and arm in ("hp_mono", "hp_adjunctive_chep"):
                    pooled_ia_mono_plus_adj_72h.append(sust)
            results[stratum][arm] = {
                "immediate_hemostasis": round(statistics.mean(imm_list), 4),
                "sustained_72h_hemostasis": round(statistics.mean(sust_list), 4),
            }

    ia_mono_72h = results["forrest_ia_pud"]["hp_mono"]["sustained_72h_hemostasis"]
    ia_chep_72h = results["forrest_ia_pud"]["chep_ctrl"]["sustained_72h_hemostasis"]
    mr_mono_72h = results["malignancy_mr_nvugib"]["hp_mono"]["sustained_72h_hemostasis"]
    mr_chep_72h = results["malignancy_mr_nvugib"]["chep_ctrl"]["sustained_72h_hemostasis"]

    return {
        "seed": SEED,
        "n_per_stratum_arm": n_per_arm,
        "stratum_outcomes": results,
        "pooled_hp_mono_immediate_hemostasis": round(statistics.mean(pooled_hp_imm), 4),
        "pooled_hp_mono_sustained_72h_hemostasis": round(statistics.mean(pooled_hp_72h), 4),
        "immediate_to_72h_dropout_gap": round(
            statistics.mean(pooled_hp_imm) - statistics.mean(pooled_hp_72h), 4
        ),
        "forrest_ia_hp_mono_minus_chep_72h": round(ia_mono_72h - ia_chep_72h, 4),
        "forrest_ia_pooled_mono_plus_adjunctive_72h": round(
            statistics.mean(pooled_ia_mono_plus_adj_72h), 4
        ),
        "malignancy_hp_mono_minus_chep_72h": round(mr_mono_72h - mr_chep_72h, 4),
    }


def main() -> None:
    report = {
        "bibliography": audit_bibliography(),
        "clinicaltrials_hemostatic_powder": fetch_ctgov_hemostatic_powder(),
        "simulation": simulate_nvugib_loopholes(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
