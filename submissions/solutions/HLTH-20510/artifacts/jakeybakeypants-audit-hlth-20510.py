#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20510 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance, review status, and low-confidence OpenAlex topic
   routing via Crossref and OpenAlex APIs (doi:10.1002/mrd.23555).
2. ClinicalTrials.gov v2 REST API check confirming zero clinical relevance to
   human Obstetrics & Gynecology ("yolk granules" / "vitellogenin").
3. UniProtKB reviewed-proteome check comparing functional vitellogenin / yolk
   protein counts in oviparous model species (Danio rerio, Gallus gallus,
   Xenopus laevis, Drosophila melanogaster) vs Homo sapiens (0 functional).
4. Deterministic lysis-artifact loophole check (pure Python 3.12 stdlib):
   demonstrates how whole-embryo homogenate proteolysis fails to distinguish
   intact V-ATPase-acidified yolk granules from non-specific protease release.
"""
from __future__ import annotations

import datetime
import json
import sys
import urllib.parse
import urllib.request

DOI = "10.1002/mrd.23555"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20510)"}


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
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
        "openalex_primary_topic_score": round(float(primary_topic.get("score") or 0.0), 4),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_all_topics": [
            {
                "id": (t.get("id") or "").rsplit("/", 1)[-1],
                "name": t.get("display_name"),
                "subfield": (t.get("subfield") or {}).get("display_name"),
                "domain": (t.get("domain") or {}).get("display_name"),
            }
            for t in oa.get("topics", [])
        ],
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def audit_clinical_trials() -> dict:
    out = {}
    for key, expr in [("yolk_granules", '"yolk granules"'), ("vitellogenin", '"vitellogenin"')]:
        url = (
            "https://clinicaltrials.gov/api/v2/studies?query.term="
            + urllib.parse.quote(expr)
            + "&pageSize=20&countTotal=true"
        )
        data = fetch_json(url)
        out[key] = {"query": expr, "total_count": data.get("totalCount", 0)}
    return out


def audit_uniprot_vitellogenins() -> dict:
    """Query UniProtKB Swiss-Prot (reviewed:true) for vitellogenin / yolk proteins."""
    species = [
        ("Homo sapiens", "9606"),
        ("Gallus gallus", "9031"),
        ("Danio rerio", "7955"),
        ("Xenopus laevis", "8355"),
        ("Drosophila melanogaster", "7227"),
    ]
    results = {}
    for name, taxid in species:
        q = f'(gene:vtg* OR gene:yp1 OR gene:yp2 OR gene:yp3 OR protein_name:"vitellogenin" OR protein_name:"yolk protein") AND organism_id:{taxid} AND reviewed:true'
        url = (
            "https://rest.uniprot.org/uniprotkb/search?query="
            + urllib.parse.quote(q)
            + "&fields=accession,id,gene_primary,protein_name&format=json&size=15"
        )
        data = fetch_json(url)
        entries = data.get("results", [])
        results[name] = {
            "taxid": taxid,
            "reviewed_entry_count": len(entries),
            "accessions": [e.get("primaryAccession") for e in entries[:5]],
        }
    return results


def deterministic_lysate_artifact_check() -> dict:
    """Contrast intact Yg pH-gated proteolysis vs whole-embryo lysate artifact.

    Suppose 90% of cathepsin B/L precursor is dormant inside unacidified Ygs at
    pH 7.0 (activity 0.05x) and only activated inside mature acidified Ygs at
    pH 5.0 (activity 1.00x). In a whole-embryo acidic buffer homogenate (pH 5.0),
    all dormant pro-cathepsin is artificially activated upon membrane rupture:
      - Unmobilized embryo (10% acidified Ygs): true in-vivo flux = 0.145, yet
        acidified bulk lysate reports 1.000 (6.90x overestimation!).
      - Mobilized embryo (80% acidified Ygs): true in-vivo flux = 0.810, yet
        bulk lysate reports 1.000 (1.23x; biological dynamic range collapses 5.6x -> 1.0x!).
    """
    def fluxes(frac_acidified: float) -> dict:
        true_in_vivo = frac_acidified * 1.0 + (1.0 - frac_acidified) * 0.05
        bulk_acid_lysate = 1.0
        return {
            "fraction_acidified_ygs": frac_acidified,
            "true_intact_yg_flux": round(true_in_vivo, 4),
            "bulk_acid_lysate_flux": round(bulk_acid_lysate, 4),
            "lysate_inflation_factor": round(bulk_acid_lysate / true_in_vivo, 2),
        }

    early = fluxes(0.10)
    mid = fluxes(0.80)
    return {
        "early_unmobilized_stage": early,
        "mid_mobilized_stage": mid,
        "true_biological_dynamic_range_fold": round(mid["true_intact_yg_flux"] / early["true_intact_yg_flux"], 2),
        "bulk_lysate_apparent_dynamic_range_fold": round(mid["bulk_acid_lysate_flux"] / early["bulk_acid_lysate_flux"], 2),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20510",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_relevance_check": audit_clinical_trials(),
        "uniprot_reviewed_yolk_proteins": audit_uniprot_vitellogenins(),
        "loophole_simulation": deterministic_lysate_artifact_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
