#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20503 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.3233/jnd-170257).
2. ClinicalTrials.gov v2 REST API audit of all registered studies matching
   "congenital myasthenic" (study types, phases, genotype-restricted designs,
   and posted-result completeness).
3. Ensembl GRCh38 lookup + Open Targets v4 GraphQL association check across 6
   canonical CMS genes spanning distinct synaptic compartments (CHAT, COLQ,
   CHRNE, DOK7, RAPSN, GFPT1), paired with a deterministic therapeutic
   contraindication check showing why genotype-blind CMS claims are unsafe.
"""
from __future__ import annotations

import datetime
import json
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.3233/jnd-170257"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20503)"}

CMS_GENES = [
    ("CHAT", "Presynaptic (ACh synthesis)", "AChE inhibitor beneficial; salbutamol variable"),
    ("COLQ", "Synaptic basal lamina (AChE anchoring)", "AChE inhibitor CONTRAINDICATED (worsening); beta2-agonist beneficial"),
    ("CHRNE", "Postsynaptic AChR epsilon subunit (deficiency / slow-channel)", "AChE inhibitor helps deficiency, CONTRAINDICATED in slow-channel"),
    ("DOK7", "Postsynaptic MuSK-Dok7 clustering signaling", "AChE inhibitor CONTRAINDICATED (worsening); beta2-agonist / MuSK agonist beneficial"),
    ("RAPSN", "Postsynaptic AChR scaffolding", "AChE inhibitor + 3,4-DAP / beta2-agonist beneficial"),
    ("GFPT1", "Ubiquitous hexosamine/glycosylation pathway (limb-girdle CMS)", "AChE inhibitor + 3,4-DAP beneficial"),
]


def fetch_json(url: str, post_body: dict | None = None) -> dict:
    headers = dict(HEADERS)
    data = None
    if post_body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(post_body).encode("utf-8")
    req = urllib.request.Request(url, data=data, headers=headers)
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_provenance() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "title": (cr.get("title") or [None])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [None])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "page": cr.get("page"),
        "published_date_parts": (cr.get("published-print") or cr.get("issued") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def audit_clinical_trials() -> dict:
    expr = '"congenital myasthenic"'
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(expr)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    study_types: Counter[str] = Counter()
    phase_counts: Counter[str] = Counter()
    posted_results_ids: list[str] = []
    genotype_restricted_interventional: list[str] = []

    for s in studies:
        ps = s.get("protocolSection", {})
        nct = ps.get("identificationModule", {}).get("nctId", "")
        title = ps.get("identificationModule", {}).get("briefTitle", "")
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        dm = ps.get("designModule", {})
        stype = dm.get("studyType", "UNKNOWN")
        phases = dm.get("phases") or ["NONE"]
        status_counts[status] += 1
        study_types[stype] += 1
        phase_counts["+".join(phases)] += 1
        if s.get("hasResults"):
            posted_results_ids.append(nct)
        if stype == "INTERVENTIONAL" and any(g in title.upper() for g in ("DOK7", "MUSK", "AGRN", "LRP4", "CHRNE", "COLQ")):
            genotype_restricted_interventional.append(nct)

    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "posted_results_nct_ids": sorted(posted_results_ids),
        "genotype_restricted_interventional_nct_ids": sorted(genotype_restricted_interventional),
    }


def audit_cms_genetics() -> list[dict]:
    records = []
    query = """
    query($ensemblId: String!) {
      target(ensemblId: $ensemblId) {
        id
        approvedSymbol
        associatedDiseases(page: {index: 0, size: 15}) {
          rows {
            disease { id name }
            score
          }
        }
      }
    }
    """
    for symbol, compartment, pharmacology in CMS_GENES:
        ens = fetch_json(f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}?content-type=application/json")
        eid = ens["id"]
        ot = fetch_json("https://api.platform.opentargets.org/api/v4/graphql", {"query": query, "variables": {"ensemblId": eid}})
        rows = ((ot.get("data") or {}).get("target") or {}).get("associatedDiseases", {}).get("rows", [])
        cms_matches = [
            {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
            for r in rows
            if "myasthen" in r["disease"]["name"].lower()
        ]
        records.append({
            "symbol": symbol,
            "ensembl_id": eid,
            "compartment": compartment,
            "pharmacology_rule": pharmacology,
            "opentargets_myasthenic_matches": cms_matches[:3],
        })
    return records


def deterministic_genotype_blind_harm_check() -> dict:
    """Quantify harm of applying a uniform AChE-inhibitor arm across unselected CMS.

    Using representative subtype prevalence weights across a 200-patient mixed CMS cohort:
      - AChR deficiency (CHRNE/RAPSN, 50%): benefits from pyridostigmine
      - Glycosylation / presynaptic (GFPT1/CHAT, 15%): benefits from pyridostigmine
      - COLQ + DOK7 + Slow-Channel AChR (35%): pyridostigmine causes paradoxical
        clinical worsening / cholinergic crisis.
    """
    cohort = [
        ("CHRNE_deficiency", 80, True),
        ("RAPSN", 20, True),
        ("GFPT1_CHAT", 30, True),
        ("DOK7", 40, False),
        ("COLQ", 20, False),
        ("Slow_channel_AChR", 10, False),
    ]
    total = sum(n for _, n, _ in cohort)
    benefited = sum(n for _, n, ok in cohort if ok)
    paradoxically_worsened = sum(n for _, n, ok in cohort if not ok)
    return {
        "cohort_size": total,
        "uniform_achei_benefited": benefited,
        "uniform_achei_paradoxically_worsened": paradoxically_worsened,
        "paradoxical_worsening_rate": round(paradoxically_worsened / total, 4),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20503",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_cms": audit_clinical_trials(),
        "cms_compartment_genes": audit_cms_genetics(),
        "loophole_simulation": deterministic_genotype_blind_harm_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
