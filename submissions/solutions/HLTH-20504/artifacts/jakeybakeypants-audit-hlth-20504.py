#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20504 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.1016/j.jaci.2021.10.002).
2. ClinicalTrials.gov v2 REST API geographic & endpoint audit of all studies
   linking atopic dermatitis, skin microbiome/microbiota, and skin barrier/TEWL/FLG.
3. Deterministic compositional-abundance & FLG-ancestry loophole check (pure
   Python 3.12 stdlib): demonstrates how relative-abundance 16S reporting masks
   absolute S. aureus bioburden dynamics and how FLG-only barrier models fail
   under non-European ancestry shifts.
"""
from __future__ import annotations

import datetime
import json
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1016/j.jaci.2021.10.002"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20504)"}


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
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def audit_clinical_trials() -> dict:
    expr = '"atopic dermatitis" AND ("microbiome" OR "microbiota") AND ("skin barrier" OR "TEWL" OR "transepidermal" OR "filaggrin")'
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(expr)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    phase_counts: Counter[str] = Counter()
    country_counts: Counter[str] = Counter()
    posted_results = 0
    studies_with_location = 0

    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        phases = ps.get("designModule", {}).get("phases") or ["NONE"]
        locs = ps.get("contactsLocationsModule", {}).get("locations") or []
        countries = {loc.get("country") for loc in locs if loc.get("country")}
        status_counts[status] += 1
        phase_counts["+".join(phases)] += 1
        if countries:
            studies_with_location += 1
            for c in countries:
                country_counts[c] += 1
        if s.get("hasResults"):
            posted_results += 1

    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "studies_with_posted_results": posted_results,
        "studies_with_location_country": studies_with_location,
        "distinct_countries": len(country_counts),
        "top_countries": country_counts.most_common(10),
    }


def deterministic_compositional_and_flg_check() -> dict:
    """Demonstrate two AD skin-microbiome/barrier benchmark loopholes.

    1. Compositional relative-abundance illusion (16S rRNA without qPCR/CFU load):
       When commensals drop 10x (10,000 -> 1,000 copies/cm2) while absolute S. aureus
       remains unchanged (1,000 -> 1,000 copies/cm2), relative S. aureus fraction jumps
       5.5x (9.09% -> 50.00%) despite zero absolute pathogen proliferation.
       Conversely, an emollient restoring commensals 5x (1,000 -> 5,000) cuts relative
       S. aureus from 50.0% to 16.67% even if absolute S. aureus load did not fall.
    2. FLG-null coverage gap across global ancestries:
       If a diagnostic model relies solely on classic European FLG loss-of-function
       variants (~30% sensitivity in European AD, ~5% in Sub-Saharan African AD),
       external validation across balanced global cohorts loses >80% of barrier-gene
       attributable sensitivity in non-European cohorts unless lipid/tight-junction/SPINK5
       and environmental humidity/TEWL features are included.
    """
    baseline_sa, baseline_comm = 1000.0, 10000.0
    commensal_collapse_sa, commensal_collapse_comm = 1000.0, 1000.0
    emollient_restored_sa, emollient_restored_comm = 1000.0, 5000.0

    rel_base = baseline_sa / (baseline_sa + baseline_comm)
    rel_collapse = commensal_collapse_sa / (commensal_collapse_sa + commensal_collapse_comm)
    rel_restored = emollient_restored_sa / (emollient_restored_sa + emollient_restored_comm)

    eur_flg_sens = 0.30
    afr_flg_sens = 0.05
    global_balanced_sens = 0.5 * eur_flg_sens + 0.5 * afr_flg_sens

    return {
        "compositional_artifact": {
            "baseline_sa_rel_pct": round(100.0 * rel_base, 2),
            "commensal_collapse_sa_rel_pct": round(100.0 * rel_collapse, 2),
            "apparent_sa_fold_increase_with_zero_abs_growth": round(rel_collapse / rel_base, 2),
            "emollient_restored_sa_rel_pct": round(100.0 * rel_restored, 2),
            "apparent_sa_drop_factor_with_zero_abs_clearance": round(rel_collapse / rel_restored, 2),
        },
        "flg_ancestry_generalization_gap": {
            "european_flg_lof_sensitivity": eur_flg_sens,
            "african_flg_lof_sensitivity": afr_flg_sens,
            "balanced_global_sensitivity": round(global_balanced_sens, 4),
            "relative_sensitivity_drop_eur_to_afr_pct": round(
                100.0 * (eur_flg_sens - afr_flg_sens) / eur_flg_sens, 2
            ),
        },
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20504",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_ad_barrier_microbiome": audit_clinical_trials(),
        "loophole_simulation": deterministic_compositional_and_flg_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
