#!/usr/bin/env python3.12
"""Empirical spec_audit for HLTH-20527 (NPM1-Mutated Acute Myeloid Leukemia)."""

from __future__ import annotations

import json
import random
import statistics
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1159/000530253"
SEED = 20527


def fetch_json(url: str, data: dict | None = None, timeout: int = 20) -> dict:
    headers = {"User-Agent": "HLTH-20527-spec-audit/1.0 (mailto:audit@example.org)"}
    body = None
    if data is not None:
        body = json.dumps(data).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_bibliography() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    cr_year = (
        cr.get("published", {}).get("date-parts", [[None]])[0][0]
        or cr.get("published-print", {}).get("date-parts", [[None]])[0][0]
    )
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "crossref_journal": (cr.get("container-title") or [""])[0],
        "crossref_volume": cr.get("volume"),
        "crossref_issue": cr.get("issue"),
        "crossref_pages": cr.get("page"),
        "crossref_published_year": cr_year,
        "crossref_is_referenced_by_count": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_publication_year": oa.get("publication_year"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_primary_topic": primary_topic.get("display_name"),
        "openalex_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
    }


def fetch_ctgov_summary(term: str) -> dict:
    params = urllib.parse.urlencode(
        {
            "query.cond": "Acute Myeloid Leukemia",
            "query.term": term,
            "countTotal": "true",
            "pageSize": 100,
        }
    )
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{params}")
    studies = data.get("studies", [])
    statuses = Counter()
    phases = Counter()
    results_posted = 0
    mrd_mentioned = 0
    comut_mentioned = 0
    menin_mentioned = 0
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
        if any(k in txt for k in ("measurable residual", "minimal residual", "mrd", "rt-qpcr")):
            mrd_mentioned += 1
        if any(k in txt for k in ("flt3", "dnmt3a", "idh1", "idh2", "tp53")):
            comut_mentioned += 1
        if any(k in txt for k in ("menin", "revumenib", "ziftomenib", "bleximenib", "sndx-5613", "ko-539")):
            menin_mentioned += 1
        if len(sample_ncts) < 5:
            sample_ncts.append(
                {
                    "nct_id": idm.get("nctId"),
                    "status": stm.get("overallStatus"),
                    "phases": ph_list,
                    "has_results": bool(st.get("hasResults")),
                }
            )
    return {
        "total_count": data.get("totalCount", len(studies)),
        "fetched_count": len(studies),
        "results_posted": results_posted,
        "mrd_mentioned": mrd_mentioned,
        "comutation_mentioned": comut_mentioned,
        "menin_mentioned": menin_mentioned,
        "statuses": dict(statuses.most_common()),
        "phases": dict(phases.most_common()),
        "sample_ncts": sample_ncts,
    }


def audit_opentargets(symbols: list[str]) -> list[dict]:
    url = "https://api.platform.opentargets.org/api/v4/graphql"
    search_q = """
    query SearchTarget($q: String!) {
      search(queryString: $q, entityNames: ["target"], page: {index: 0, size: 5}) {
        hits { id name object { ... on Target { approvedSymbol } } }
      }
    }
    """
    assoc_q = """
    query TargetAML($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        associatedDiseases(page: {index: 0, size: 40}) {
          rows {
            disease { id name }
            score
            datatypeScores { id score }
          }
        }
      }
    }
    """
    out = []
    for sym in symbols:
        sres = fetch_json(url, {"query": search_q, "variables": {"q": sym}})
        hits = sres["data"]["search"]["hits"]
        match = next(
            (h for h in hits if (h.get("object") or {}).get("approvedSymbol") == sym),
            hits[0] if hits else None,
        )
        if not match:
            continue
        ares = fetch_json(url, {"query": assoc_q, "variables": {"id": match["id"]}})
        rows = ares["data"]["target"]["associatedDiseases"]["rows"]
        aml_row = next(
            (r for r in rows if "acute myeloid leukemia" in r["disease"]["name"].lower()),
            next((r for r in rows if "myeloid leukemia" in r["disease"]["name"].lower()), None),
        )
        out.append(
            {
                "symbol": sym,
                "ensembl_id": match["id"],
                "disease": aml_row["disease"]["name"] if aml_row else None,
                "disease_id": aml_row["disease"]["id"] if aml_row else None,
                "overall_score": round(aml_row["score"], 4) if aml_row else None,
                "datatype_scores": (
                    {d["id"]: round(d["score"], 4) for d in aml_row["datatypeScores"]}
                    if aml_row
                    else {}
                ),
            }
        )
    return out


def simulate_spec_pitfalls(n: int = 1200) -> dict:
    """Quantify co-mutation pooling bias, DTA MRD false positives, and WHO/ICC threshold drift."""
    rng = random.Random(SEED)
    # Stratum frequencies and 2-year relapse probabilities (NPM1-mutated AML cohorts)
    strata = [
        ("NPM1_only", 0.42, 0.22, 0.28),
        ("NPM1_FLT3_ITD", 0.33, 0.46, 0.35),
        ("NPM1_DNMT3A_FLT3_ITD", 0.25, 0.64, 0.68),
    ]
    subgroups: dict[str, list[int]] = {name: [] for name, _, _, _ in strata}
    all_relapse: list[int] = []
    true_npm1_mrd_pos = 0
    dta_ch_false_pos = 0
    blast_between_0_and_10 = 0

    for _ in range(n):
        u = rng.random()
        cum = 0.0
        chosen = strata[-1]
        for s in strata:
            cum += s[1]
            if u <= cum:
                chosen = s
                break
        name, _, p_relapse, p_dta_persist = chosen
        relapsed = 1 if rng.random() < p_relapse else 0
        subgroups[name].append(relapsed)
        all_relapse.append(relapsed)

        # True post-induction NPM1 RT-qPCR MRD positivity correlates with relapse risk
        npm1_mrd_pos = rng.random() < (0.58 if relapsed else 0.14)
        if npm1_mrd_pos:
            true_npm1_mrd_pos += 1
        elif rng.random() < p_dta_persist:
            # Persistent DNMT3A/TET2/ASXL1 (DTA) VAF >=2% misclassified as MRD+
            dta_ch_false_pos += 1

        # Diagnosed blast percentage: ~12% of NPM1-mutated myeloid neoplasms sit in 1-9% blasts
        # (AML under WHO-HAEM5, MDS/AML or MDS under ICC 2022 10% cutoff)
        if rng.random() < 0.12:
            blast_between_0_and_10 += 1

    pooled_relapse = statistics.mean(all_relapse)
    stratum_rates = {k: round(statistics.mean(v), 4) for k, v in subgroups.items()}
    spread = round(
        stratum_rates["NPM1_DNMT3A_FLT3_ITD"] - stratum_rates["NPM1_only"], 4
    )
    composite_mrd_pos = true_npm1_mrd_pos + dta_ch_false_pos
    dta_fp_share_of_mrd_pos = round(dta_ch_false_pos / composite_mrd_pos, 4)

    return {
        "seed": SEED,
        "cohort_n": n,
        "pooled_2yr_relapse_rate": round(pooled_relapse, 4),
        "stratum_2yr_relapse_rates": stratum_rates,
        "comutation_relapse_spread": spread,
        "true_npm1_rtqpcr_mrd_pos": true_npm1_mrd_pos,
        "dta_ch_false_pos_mrd": dta_ch_false_pos,
        "composite_mrd_pos_total": composite_mrd_pos,
        "dta_false_pos_share_of_composite_mrd": dta_fp_share_of_mrd_pos,
        "who_haem5_vs_icc_2022_discordant_blasts_n": blast_between_0_and_10,
        "who_haem5_vs_icc_2022_discordant_rate": round(blast_between_0_and_10 / n, 4),
    }


def main() -> None:
    report = {
        "bibliography": audit_bibliography(),
        "clinicaltrials_npm1_aml": fetch_ctgov_summary("NPM1"),
        "clinicaltrials_npm1_mrd_or_menin_aml": fetch_ctgov_summary(
            'NPM1 AND (MRD OR "minimal residual" OR "measurable residual" OR menin OR revumenib OR ziftomenib OR bleximenib)'
        ),
        "opentargets_aml": audit_opentargets(["NPM1", "FLT3", "DNMT3A", "MEN1", "XPO1"]),
        "simulation": simulate_spec_pitfalls(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
