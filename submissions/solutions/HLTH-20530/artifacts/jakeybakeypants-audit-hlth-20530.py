#!/usr/bin/env python3.12
"""Empirical spec_audit for HLTH-20530 (Harmaline-Induced Tremor Mouse Model)."""

from __future__ import annotations

import json
import random
import statistics
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter

DOI = "10.7916/d83r0qvf"
SEED = 20530


def fetch_text(url: str, timeout: int = 20) -> str:
    headers = {"User-Agent": "HLTH-20530-spec-audit/1.0 (mailto:audit@example.org)"}
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8")


def audit_bibliography() -> dict:
    dc = json.loads(fetch_text(f"https://api.datacite.org/dois/{DOI}"))["data"]["attributes"]
    oa = json.loads(fetch_text(f"https://api.openalex.org/works/https://doi.org/{DOI}"))
    pmc_xml = fetch_text("https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id=3863988&retmode=xml")
    root = ET.fromstring(pmc_xml)
    methods_text = ""
    for sec in root.findall(".//body//sec"):
        t = "".join(sec.find("title").itertext()).strip().lower() if sec.find("title") is not None else ""
        if t == "methods":
            methods_text = " ".join("".join(p.itertext()).strip() for p in sec.findall("p"))
    alt_doi = None
    for aid in root.findall(".//front//article-id"):
        if aid.attrib.get("pub-id-type") == "doi":
            alt_doi = aid.text
    primary_topic = oa.get("primary_topic") or {}
    return {
        "catalog_doi": DOI,
        "pmc_article_doi": alt_doi,
        "pmid": "24386609",
        "pmcid": "PMC3863988",
        "datacite_publisher": dc.get("publisher"),
        "datacite_publication_year": dc.get("publicationYear"),
        "datacite_creators": [c.get("name") for c in dc.get("creators", [])],
        "openalex_type": oa.get("type"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_primary_topic": primary_topic.get("display_name"),
        "openalex_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "pmc_methods_word_count": len(methods_text.split()),
        "pmc_methods_text": methods_text,
    }


def fetch_ctgov_essential_tremor() -> dict:
    params = urllib.parse.urlencode(
        {
            "query.cond": "Essential Tremor",
            "countTotal": "true",
            "pageSize": 100,
        }
    )
    data = json.loads(fetch_text(f"https://clinicaltrials.gov/api/v2/studies?{params}"))
    studies = data.get("studies", [])
    statuses = Counter()
    phases = Counter()
    results_posted = 0
    post_2013_started = 0
    device_or_fus_dbs = 0
    novel_pharma = 0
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
        if start_date > "2013-12":
            post_2013_started += 1
        if any(k in txt for k in ("focused ultrasound", "mrgfus", "deep brain stimulation", "dbs", "thalamotomy", "stimulation")):
            device_or_fus_dbs += 1
        if any(k in txt for k in ("ulixacaltamide", "suvecaltamide", "cx-8998", "praxis", "sage-324", "zuranolone", "perampanel", "t-type", "gaba")):
            novel_pharma += 1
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
        "post_2013_started_in_sample": post_2013_started,
        "device_fus_or_dbs_in_sample": device_or_fus_dbs,
        "novel_t_type_or_gaba_pharma_in_sample": novel_pharma,
        "statuses": dict(statuses.most_common()),
        "phases": dict(phases.most_common()),
        "sample_ncts": sample_ncts,
    }


def simulate_harmaline_loopholes(n_per_arm: int = 60) -> dict:
    """Quantify (1) sedation-induced false-positive tremor suppression and (2) repeated-dose tachyphylaxis."""
    rng = random.Random(SEED)

    def run_arm(active_fraction_mean: float, active_tremor_gain: float) -> tuple[float, float, float]:
        raw_powers, norm_powers, actives = [], [], []
        for _ in range(n_per_arm):
            active_frac = max(0.08, min(0.95, rng.gauss(active_fraction_mean, 0.08)))
            # Action/postural tremor power concentrates during active rearing/locomotion
            tremor_during_active = max(0.05, rng.gauss(active_tremor_gain, 0.14))
            rest_leak = max(0.0, rng.gauss(0.06, 0.02))
            raw_session_power = active_frac * tremor_during_active + (1.0 - active_frac) * rest_leak
            velocity_norm_power = raw_session_power / active_frac
            raw_powers.append(raw_session_power)
            norm_powers.append(velocity_norm_power)
            actives.append(active_frac)
        return (
            statistics.mean(raw_powers),
            statistics.mean(norm_powers),
            statistics.mean(actives),
        )

    veh_raw, veh_norm, veh_act = run_arm(active_fraction_mean=0.62, active_tremor_gain=1.00)
    mod_raw, mod_norm, mod_act = run_arm(active_fraction_mean=0.58, active_tremor_gain=0.45)
    sed_raw, sed_norm, sed_act = run_arm(active_fraction_mean=0.22, active_tremor_gain=0.98)
    # Day-5 repeated harmaline tachyphylaxis without drug
    tac_raw, tac_norm, tac_act = run_arm(active_fraction_mean=0.55, active_tremor_gain=0.58)

    sed_raw_suppression = (veh_raw - sed_raw) / veh_raw
    sed_norm_suppression = (veh_norm - sed_norm) / veh_norm
    mod_raw_suppression = (veh_raw - mod_raw) / veh_raw
    mod_norm_suppression = (veh_norm - mod_norm) / veh_norm
    tachyphylaxis_baseline_drop = (veh_norm - tac_norm) / veh_norm

    return {
        "seed": SEED,
        "n_per_arm": n_per_arm,
        "vehicle_mean_active_frac": round(veh_act, 4),
        "vehicle_raw_10_16hz_power": round(veh_raw, 4),
        "vehicle_activity_normalized_power": round(veh_norm, 4),
        "targeted_modulator_raw_suppression": round(mod_raw_suppression, 4),
        "targeted_modulator_normalized_suppression": round(mod_norm_suppression, 4),
        "sedative_mean_active_frac": round(sed_act, 4),
        "sedative_raw_suppression_false_positive": round(sed_raw_suppression, 4),
        "sedative_activity_normalized_suppression": round(sed_norm_suppression, 4),
        "repeated_harmaline_day5_tachyphylaxis_drop": round(tachyphylaxis_baseline_drop, 4),
    }


def main() -> None:
    report = {
        "bibliography": audit_bibliography(),
        "clinicaltrials_essential_tremor": fetch_ctgov_essential_tremor(),
        "simulation": simulate_harmaline_loopholes(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
