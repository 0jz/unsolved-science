#!/usr/bin/env python3.12
"""Empirical spec_audit for HLTH-20528 (Diabetes in Pregnancy / GDM)."""

from __future__ import annotations

import json
import random
import statistics
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1016/j.metabol.2021.154772"
SEED = 20528


def fetch_json(url: str, timeout: int = 20) -> dict:
    headers = {"User-Agent": "HLTH-20528-spec-audit/1.0 (mailto:audit@example.org)"}
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_bibliography() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    epmc = fetch_json(
        f"https://www.ebi.ac.uk/europepmc/webservices/rest/search?query=DOI:{urllib.parse.quote(DOI)}&format=json&resultType=core"
    )
    epmc_hit = (epmc.get("resultList", {}).get("result") or [{}])[0]
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "pmid": epmc_hit.get("pmid"),
        "crossref_title": (cr.get("title") or [""])[0],
        "crossref_journal": (cr.get("container-title") or [""])[0],
        "crossref_volume": cr.get("volume"),
        "crossref_page": cr.get("page"),
        "crossref_published_year": (cr.get("published", {}).get("date-parts", [[None]])[0][0]),
        "crossref_is_referenced_by_count": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_primary_topic": primary_topic.get("display_name"),
        "openalex_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "europepmc_pub_types": (epmc_hit.get("pubTypeList") or {}).get("pubType", []),
    }


def fetch_ctgov_summary(cond: str, term: str | None = None) -> dict:
    q = {"query.cond": cond, "countTotal": "true", "pageSize": 100}
    if term:
        q["query.term"] = term
    params = urllib.parse.urlencode(q)
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{params}")
    studies = data.get("studies", [])
    statuses = Counter()
    phases = Counter()
    results_posted = 0
    post_2021_started = 0
    cgm_tech = 0
    dx_criteria = 0
    metformin = 0
    offspring_longterm = 0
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
        start_date = (stm.get("startDateStruct") or {}).get("date", "")
        if start_date >= "2021-07":
            post_2021_started += 1
        if any(k in txt for k in ("continuous glucose", "cgm", "closed-loop", "closed loop", "automated insulin", "sensor")):
            cgm_tech += 1
        if any(k in txt for k in ("iadpsg", "carpenter", "two-step", "one-step", "75g", "75-g", "100g")):
            dx_criteria += 1
        if "metformin" in txt:
            metformin += 1
        if any(k in txt for k in ("offspring", "childhood", "postpartum", "cardiovascular", "long-term")):
            offspring_longterm += 1
        if len(sample_ncts) < 5:
            sample_ncts.append(
                {
                    "nct_id": idm.get("nctId"),
                    "status": stm.get("overallStatus"),
                    "phases": ph_list,
                    "start_date": start_date,
                    "has_results": bool(st.get("hasResults")),
                }
            )
    return {
        "total_count": data.get("totalCount", len(studies)),
        "fetched_count": len(studies),
        "results_posted": results_posted,
        "post_2021_07_started_in_sample": post_2021_started,
        "cgm_or_tech_mentioned": cgm_tech,
        "diagnostic_criteria_mentioned": dx_criteria,
        "metformin_mentioned": metformin,
        "offspring_or_postpartum_mentioned": offspring_longterm,
        "statuses": dict(statuses.most_common()),
        "phases": dict(phases.most_common()),
        "sample_ncts": sample_ncts,
    }


def simulate_spec_pitfalls(n: int = 2000) -> dict:
    """Quantify IADPSG vs two-step spectrum bias and BMI-confounded DOHaD offspring bias."""
    rng = random.Random(SEED)
    # Pregnant cohort: latent pre-pregnancy BMI z-score and glycemic severity
    normo = 0
    onestep_only = 0
    twostep_gdm = 0
    pregest_dm = 0

    lga_onestep_gdm: list[int] = []
    lga_twostep_gdm: list[int] = []
    lga_pooled_diabetes: list[int] = []

    # DOHaD childhood overweight at age 5: confounded by maternal pre-pregnancy obesity
    child_ow_mild_gdm_high_bmi: list[int] = []
    child_ow_mild_gdm_normal_bmi: list[int] = []
    child_ow_normo_high_bmi: list[int] = []
    child_ow_normo_normal_bmi: list[int] = []

    for _ in range(n):
        bmi_z = rng.gauss(0.0, 1.0)
        high_bmi = bmi_z >= 0.8
        # Glycemic latent liability increases with maternal BMI
        glyc = 0.45 * bmi_z + rng.gauss(0.0, 1.0)
        if glyc < 0.70:
            grp = "normo"
            normo += 1
            p_lga = 0.08 + (0.04 if high_bmi else 0.0)
        elif glyc < 1.35:
            grp = "onestep_only"
            onestep_only += 1
            p_lga = 0.13 + (0.05 if high_bmi else 0.0)
        elif glyc < 2.25:
            grp = "twostep_gdm"
            twostep_gdm += 1
            p_lga = 0.24 + (0.06 if high_bmi else 0.0)
        else:
            grp = "pregest_dm"
            pregest_dm += 1
            p_lga = 0.36 + (0.06 if high_bmi else 0.0)

        lga = 1 if rng.random() < p_lga else 0
        if grp in ("onestep_only", "twostep_gdm"):
            lga_onestep_gdm.append(lga)
        if grp == "twostep_gdm":
            lga_twostep_gdm.append(lga)
        if grp in ("onestep_only", "twostep_gdm", "pregest_dm"):
            lga_pooled_diabetes.append(lga)

        # Offspring overweight at 5y driven strongly by maternal BMI (p +0.20) vs mild glycemia (+0.04)
        p_child_ow = (
            0.11
            + (0.20 if high_bmi else 0.0)
            + (0.04 if grp == "onestep_only" else 0.0)
            + (0.09 if grp in ("twostep_gdm", "pregest_dm") else 0.0)
        )
        child_ow = 1 if rng.random() < p_child_ow else 0
        if grp == "onestep_only":
            if high_bmi:
                child_ow_mild_gdm_high_bmi.append(child_ow)
            else:
                child_ow_mild_gdm_normal_bmi.append(child_ow)
        elif grp == "normo":
            if high_bmi:
                child_ow_normo_high_bmi.append(child_ow)
            else:
                child_ow_normo_normal_bmi.append(child_ow)

    onestep_prev = (onestep_only + twostep_gdm) / n
    twostep_prev = twostep_gdm / n
    crude_mild_gdm_child_ow = statistics.mean(child_ow_mild_gdm_high_bmi + child_ow_mild_gdm_normal_bmi)
    crude_normo_child_ow = statistics.mean(child_ow_normo_high_bmi + child_ow_normo_normal_bmi)
    norm_bmi_diff = statistics.mean(child_ow_mild_gdm_normal_bmi) - statistics.mean(child_ow_normo_normal_bmi)

    return {
        "seed": SEED,
        "cohort_n": n,
        "group_counts": {
            "normoglycemic": normo,
            "iadpsg_onestep_only_gdm": onestep_only,
            "twostep_gdm": twostep_gdm,
            "pregestational_t1d_t2d": pregest_dm,
        },
        "onestep_gdm_prevalence": round(onestep_prev, 4),
        "twostep_gdm_prevalence": round(twostep_prev, 4),
        "onestep_to_twostep_prevalence_ratio": round(onestep_prev / twostep_prev, 2),
        "lga_rate_onestep_gdm": round(statistics.mean(lga_onestep_gdm), 4),
        "lga_rate_twostep_gdm": round(statistics.mean(lga_twostep_gdm), 4),
        "lga_rate_pooled_all_diabetes": round(statistics.mean(lga_pooled_diabetes), 4),
        "dohad_crude_mild_gdm_vs_normo_child_overweight_diff": round(
            crude_mild_gdm_child_ow - crude_normo_child_ow, 4
        ),
        "dohad_bmi_stratified_normal_bmi_child_overweight_diff": round(norm_bmi_diff, 4),
    }


def main() -> None:
    report = {
        "bibliography": audit_bibliography(),
        "clinicaltrials_gestational_diabetes": fetch_ctgov_summary("Gestational Diabetes"),
        "clinicaltrials_gdm_tech_or_dx": fetch_ctgov_summary(
            "Gestational Diabetes OR Diabetes in Pregnancy",
            '("CGM" OR "continuous glucose" OR "closed-loop" OR "IADPSG" OR "two-step" OR "Carpenter-Coustan")',
        ),
        "simulation": simulate_spec_pitfalls(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
