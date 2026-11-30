#!/usr/bin/env python3.12
"""Empirical spec_audit for HLTH-20533 (Hypereosinophilic Syndromes & Eosinophilic Leukemias)."""

from __future__ import annotations

import json
import random
import statistics
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1053/j.seminhematol.2012.01.009"
SEED = 20533


def fetch_json(url: str, data: dict | None = None, timeout: int = 20) -> dict:
    headers = {"User-Agent": "HLTH-20533-spec-audit/1.0 (mailto:audit@example.org)"}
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
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "pmid": "22449627",
        "crossref_title": (cr.get("title") or [""])[0],
        "crossref_journal": (cr.get("container-title") or [""])[0],
        "crossref_volume": cr.get("volume"),
        "crossref_issue": cr.get("issue"),
        "crossref_pages": cr.get("page"),
        "crossref_published_year": (cr.get("published", {}).get("date-parts", [[None]])[0][0]),
        "crossref_is_referenced_by_count": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_primary_topic": primary_topic.get("display_name"),
        "openalex_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
    }


def fetch_ctgov_hes() -> dict:
    params = urllib.parse.urlencode(
        {
            "query.cond": "Hypereosinophilic Syndrome OR Eosinophilic Leukemia",
            "countTotal": "true",
            "pageSize": 100,
        }
    )
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{params}")
    studies = data.get("studies", [])
    statuses = Counter()
    phases = Counter()
    results_posted = 0
    post_2012_started = 0
    anti_il5_biologic = 0
    tki_targeted = 0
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
        if start_date > "2012-04":
            post_2012_started += 1
        if any(k in txt for k in ("mepolizumab", "benralizumab", "reslizumab", "depemokimab", "dupilumab", "lirentelimab")):
            anti_il5_biologic += 1
        if any(k in txt for k in ("imatinib", "pemigatinib", "ruxolitinib", "nilotinib", "dasatinib", "pdgfr", "fgfr1")):
            tki_targeted += 1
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
        "post_2012_04_started": post_2012_started,
        "anti_il5_or_biologic_trials": anti_il5_biologic,
        "tki_or_pdgfr_fgfr1_trials": tki_targeted,
        "statuses": dict(statuses.most_common()),
        "phases": dict(phases.most_common()),
        "sample_ncts": sample_ncts,
    }


def audit_opentargets(symbols: list[str]) -> list[dict]:
    url = "https://api.platform.opentargets.org/api/v4/graphql"
    search_q = """
    query SearchTarget($q: String!) {
      search(queryString: $q, entityNames: ["target"], page: {index: 0, size: 5}) {
        hits { id object { ... on Target { approvedSymbol } } }
      }
    }
    """
    assoc_q = """
    query TargetHES($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        associatedDiseases(page: {index: 0, size: 80}) {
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
        hes_row = next(
            (
                r
                for r in rows
                if any(
                    k in r["disease"]["name"].lower()
                    for k in ("hypereosinophilic", "eosinophilic leukemia", "eosinophilia")
                )
            ),
            None,
        )
        out.append(
            {
                "symbol": sym,
                "ensembl_id": match["id"],
                "matched_disease": hes_row["disease"]["name"] if hes_row else None,
                "matched_disease_id": hes_row["disease"]["id"] if hes_row else None,
                "overall_score": round(hes_row["score"], 4) if hes_row else None,
            }
        )
    return out


def simulate_hes_classification_loopholes(n: int = 1000) -> dict:
    """Quantify subtype pooling (MLN-Eo vs L-HES vs iHES) and Chusid 6m vs 4wk + HE_US boundary drift."""
    rng = random.Random(SEED)

    # Endotypes: MLN-Eo (PDGFRA/B/FGFR1/JAK2), L-HES (CD3-CD4+), Idiopathic/Reactive HES, Benign HE_US
    endotypes = [
        ("MLN_Eo_clonal", 0.16, 0.90, 0.18),   # (p_imatinib_resp, p_anti_il5_resp)
        ("L_HES_lymphocytic", 0.18, 0.08, 0.72),
        ("Idiopathic_HES", 0.46, 0.12, 0.78),
        ("HE_US_no_organ_dmg", 0.20, 0.00, 0.00),
    ]

    imatinib_resp: dict[str, list[int]] = {e[0]: [] for e in endotypes}
    il5_resp: dict[str, list[int]] = {e[0]: [] for e in endotypes}
    pooled_hes_imatinib, pooled_hes_il5 = [], []
    hes_early_4w_to_24w_delayed = 0
    hes_true_organ_damage_total = 0
    he_us_count = 0

    for _ in range(n):
        u = rng.random()
        cum = 0.0
        chosen = endotypes[-1]
        for e in endotypes:
            cum += e[1]
            if u <= cum:
                chosen = e
                break
        name, _, p_ima, p_il5 = chosen
        r_ima = 1 if rng.random() < p_ima else 0
        r_il5 = 1 if rng.random() < p_il5 else 0
        imatinib_resp[name].append(r_ima)
        il5_resp[name].append(r_il5)

        if name != "HE_US_no_organ_dmg":
            pooled_hes_imatinib.append(r_ima)
            pooled_hes_il5.append(r_il5)
            hes_true_organ_damage_total += 1
            # ~28% of acute HES organ-damage cases present between 4 and 24 weeks (missed by 6-month Chusid cutoff)
            if rng.random() < 0.28:
                hes_early_4w_to_24w_delayed += 1
        else:
            he_us_count += 1

    return {
        "seed": SEED,
        "cohort_n": n,
        "hes_with_organ_damage_n": hes_true_organ_damage_total,
        "he_us_without_organ_damage_n": he_us_count,
        "he_us_misclassification_dilution_rate": round(he_us_count / n, 4),
        "who2008_6mo_cutoff_misses_4to24wk_hes_n": hes_early_4w_to_24w_delayed,
        "who2008_6mo_cutoff_miss_rate": round(
            hes_early_4w_to_24w_delayed / max(hes_true_organ_damage_total, 1), 4
        ),
        "imatinib_response_by_endotype": {
            k: round(statistics.mean(v), 4) for k, v in imatinib_resp.items() if k != "HE_US_no_organ_dmg"
        },
        "anti_il5_response_by_endotype": {
            k: round(statistics.mean(v), 4) for k, v in il5_resp.items() if k != "HE_US_no_organ_dmg"
        },
        "pooled_hes_imatinib_response": round(statistics.mean(pooled_hes_imatinib), 4),
        "pooled_hes_anti_il5_response": round(statistics.mean(pooled_hes_il5), 4),
    }


def main() -> None:
    report = {
        "bibliography": audit_bibliography(),
        "clinicaltrials_hes": fetch_ctgov_hes(),
        "opentargets_hes": audit_opentargets(["PDGFRA", "PDGFRB", "FGFR1", "JAK2", "IL5", "IL5RA"]),
        "simulation": simulate_hes_classification_loopholes(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
