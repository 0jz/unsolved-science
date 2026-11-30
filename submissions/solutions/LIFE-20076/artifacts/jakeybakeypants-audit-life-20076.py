#!/usr/bin/env python3
"""Live specification audit + E-factor/PMI dilute-assay check for LIFE-20076.

Queries Crossref, OpenAlex, Frontiers article metadata, and UniProtKB live using
Python 3.12 stdlib only, checks whether verifiers/pending/life-20076 exists in
the repository, and quantifies why dilute mM lab assays fail Process Mass
Intensity (PMI) / E-factor green-chemistry bounds.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.request
from datetime import datetime, timezone

DOI = "10.3389/fctls.2021.633893"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20076)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20076-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_text(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="ignore")


def efactor_pmi_loophole_check() -> dict:
    """Compare Process Mass Intensity (PMI) and E-factor for a canonical 150 g/mol
    chiral ketone reduction/oxidation at academic dilute screening (5 mM, 99% conv,
    10% v/v DMSO, single-use free enzyme) vs. intensified immobilized process
    (100 g/L substrate, 95% isolated yield, 10x catalyst reuse, 2x workup water/solvent).
    """
    mw = 150.0
    # Case 1: 5 mM in 1 L reaction (~0.75 g substrate), 99% yield -> 0.7425 g product;
    # ~1000 g aqueous buffer + 110 g DMSO + 500 g extraction solvent/brine = 1610 g input
    prod_dilute_g = (0.005 * mw) * 0.99
    input_dilute_g = 1000.0 + 110.0 + 500.0
    pmi_dilute = input_dilute_g / prod_dilute_g
    efactor_dilute = (input_dilute_g - prod_dilute_g) / prod_dilute_g

    # Case 2: 100 g/L substrate, 95% isolated yield -> 95.0 g product per L;
    # ~900 g water + 200 g net makeup solvent (with 85% solvent recovery) = 1100 g net input
    prod_intensified_g = 100.0 * 0.95
    input_intensified_g = 900.0 + 200.0
    pmi_intensified = input_intensified_g / prod_intensified_g
    efactor_intensified = (input_intensified_g - prod_intensified_g) / prod_intensified_g

    return {
        "substrate_mw_g_mol": mw,
        "dilute_5mM_assay": {
            "product_g_per_l": round(prod_dilute_g, 4),
            "pmi": round(pmi_dilute, 1),
            "e_factor": round(efactor_dilute, 1),
        },
        "intensified_100gL_process": {
            "product_g_per_l": round(prod_intensified_g, 2),
            "pmi": round(pmi_intensified, 2),
            "e_factor": round(efactor_intensified, 2),
        },
        "dilute_efactor_exceeds_intensified_by_factor": round(efactor_dilute / efactor_intensified, 1),
    }


def main() -> int:
    # 1. Crossref metadata check
    cr_msg = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    crossref_audit = {
        "doi": cr_msg.get("DOI"),
        "title": (cr_msg.get("title") or [""])[0],
        "container_title": (cr_msg.get("container-title") or [""])[0],
        "type": cr_msg.get("type"),
        "published_date_parts": (cr_msg.get("published") or {}).get("date-parts"),
        "reference_count": cr_msg.get("reference-count"),
        "is_referenced_by_count": cr_msg.get("is-referenced-by-count"),
        "has_abstract": bool(cr_msg.get("abstract")),
        "authors": [
            " ".join(filter(None, [a.get("given"), a.get("family")]))
            for a in (cr_msg.get("author") or [])
        ],
    }

    # 2. OpenAlex check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(oa_raw.get("abstract_inverted_index")),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
    }

    # 3. Frontiers article-type and six-theme structure check
    html = fetch_text(f"https://www.frontiersin.org/articles/{DOI}/full")
    m_type = re.search(r'<meta[^>]+name="citation_article_type"[^>]+content="([^"]+)"', html)
    m_date = re.search(r'<meta[^>]+name="citation_publication_date"[^>]+content="([^"]+)"', html)
    raw_headings = re.findall(r"<h[123][^>]*>(.*?)</h[123]>", html, re.S)
    headings = [re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", h)).strip() for h in raw_headings]
    headings = [h for h in headings if h]
    frontiers_audit = {
        "citation_article_type": m_type.group(1) if m_type else None,
        "citation_publication_date": m_date.group(1) if m_date else None,
        "is_specialty_grand_challenge": (m_type.group(1) == "Specialty Grand Challenge") if m_type else False,
        "section_headings": headings[:15],
    }

    # 4. UniProtKB live check on canonical industrial biocatalysts
    biocat_specs = [
        ("P41365", "CALB (Moesziomyces antarcticus Lipase B — immobilized acyltransferase/esterification)"),
        ("P14779", "CYP102A1 / P450 BM3 (Priestia megaterium — engineered C-H oxyfunctionalization)"),
        ("P12015", "CHMO (Acinetobacter johnsonii Cyclohexanone monooxygenase — Baeyer-Villiger oxidation)"),
    ]
    uniprot_targets = []
    for acc, role in biocat_specs:
        u = fetch_json(f"https://rest.uniprot.org/uniprotkb/{acc}.json")
        pname = (
            u.get("proteinDescription", {})
            .get("recommendedName", {})
            .get("fullName", {})
            .get("value", "")
        )
        uniprot_targets.append(
            {
                "accession": acc,
                "entry_type": u.get("entryType"),
                "protein_name": pname,
                "organism": (u.get("organism") or {}).get("scientificName"),
                "sequence_length": (u.get("sequence") or {}).get("length"),
                "benchmark_role": role,
            }
        )

    # 5. Deterministic E-factor/PMI loophole calculation
    pmi_check = efactor_pmi_loophole_check()

    # 6. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20076"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20076",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_specialty_grand_challenge_editorial": frontiers_audit["is_specialty_grand_challenge"],
        "source_lacks_abstract_both_registries": (
            not crossref_audit["has_abstract"] and not openalex_audit["has_abstract_inverted_index"]
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "dilute_assay_efactor_gt_100x_intensified": (
            pmi_check["dilute_efactor_exceeds_intensified_by_factor"] > 100.0
        ),
        "uniprot_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20076",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "frontiers": frontiers_audit,
        "uniprot_biocatalysts": uniprot_targets,
        "deterministic_pmi_efactor_check": pmi_check,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_specialty_grand_challenge_editorial"]
        and loophole_checks["source_lacks_abstract_both_registries"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["dilute_assay_efactor_gt_100x_intensified"]
        and loophole_checks["uniprot_targets_resolved"] == 3
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
