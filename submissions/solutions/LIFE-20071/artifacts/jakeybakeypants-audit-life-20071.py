#!/usr/bin/env python3
"""Live specification audit for LIFE-20071 (Nanomedicine 2011 RNAi Survey).

Queries Crossref, OpenAlex, NCBI PubMed XML, ClinicalTrials.gov v2 (overall
siRNA vs. leukocyte/immune-targeted siRNA trials), and UniProtKB (AGO2 +
TLR3/TLR7/TLR8) live using Python 3.12 stdlib only, checks whether
verifiers/pending/life-20071 exists, and writes deterministic results to
jakeybakeypants-audit-life-20071-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.2217/nnm.11.162"
PMID = "22122585"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20071)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20071-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_bytes(url: str, timeout: int = 20) -> bytes:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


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
    inv = oa_raw.get("abstract_inverted_index") or {}
    words = {pos: word for word, poss in inv.items() for pos in poss}
    oa_abs = " ".join(words[i] for i in sorted(words))
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
        "abstract_is_platform_survey": (
            "we describe the major systemic nanomedicine platforms" in oa_abs.lower()
        ),
    }

    # 3. NCBI PubMed XML check
    pm_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id={PMID}&retmode=xml"
    )
    root = ET.fromstring(pm_xml)
    pubmed_audit = {
        "pmid": PMID,
        "pages": root.findtext(".//MedlinePgn"),
        "publication_types": [pt.text for pt in root.findall(".//PublicationType") if pt.text],
        "mesh_terms": [mh.text for mh in root.findall(".//MeshHeading/DescriptorName") if mh.text],
    }

    # 4. ClinicalTrials.gov v2 bottleneck comparison: all siRNA vs. leukocyte/immune-targeted siRNA
    ct_all = fetch_json(
        "https://clinicaltrials.gov/api/v2/studies?"
        + urllib.parse.urlencode(
            {"query.intr": 'siRNA OR "small interfering RNA"', "countTotal": "true", "pageSize": "30"}
        )
    )
    ct_imm = fetch_json(
        "https://clinicaltrials.gov/api/v2/studies?"
        + urllib.parse.urlencode(
            {
                "query.intr": '(siRNA OR "small interfering RNA") AND (leukocyte OR macrophage OR lymphocyte OR monocyte OR dendritic OR autoimmune)',
                "countTotal": "true",
                "pageSize": "30",
            }
        )
    )
    imm_studies = ct_imm.get("studies", [])
    clinicaltrials_audit = {
        "all_sirna_total_trials": ct_all.get("totalCount"),
        "all_sirna_phase3_in_30_sample": sum(
            1
            for s in ct_all.get("studies", [])
            if "PHASE3" in (s.get("protocolSection", {}).get("designModule", {}).get("phases") or [])
        ),
        "leukocyte_immune_sirna_total_trials": ct_imm.get("totalCount"),
        "leukocyte_immune_sirna_phase3_count": sum(
            1
            for s in imm_studies
            if "PHASE3" in (s.get("protocolSection", {}).get("designModule", {}).get("phases") or [])
        ),
    }

    # 5. UniProtKB live check on AGO2 RISC effector vs. TLR3/7/8 innate RNA-sensing confounders
    uniprot_specs = [
        ("Q9UKV8", "AGO2", "Canonical RNAi RISC catalytic endonuclease"),
        ("O15455", "TLR3", "Endosomal dsRNA innate immune sensor (off-target confounder)"),
        ("Q9NYK1", "TLR7", "Endosomal ssRNA innate immune sensor (off-target confounder)"),
        ("Q9NR97", "TLR8", "Endosomal ssRNA innate immune sensor (off-target confounder)"),
    ]
    uniprot_targets = []
    for acc, symbol, role in uniprot_specs:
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
                "gene_symbol": symbol,
                "entry_type": u.get("entryType"),
                "protein_name": pname,
                "organism": (u.get("organism") or {}).get("scientificName"),
                "sequence_length": (u.get("sequence") or {}).get("length"),
                "benchmark_role": role,
            }
        )

    # 6. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20071"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20071",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_165_ref_narrative_survey": (
            (crossref_audit["reference_count"] or 0) >= 150
            and openalex_audit["abstract_is_platform_survey"]
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "leukocyte_sirna_clinical_bottleneck_confirmed": (
            (clinicaltrials_audit["leukocyte_immune_sirna_total_trials"] or 0) <= 10
            and clinicaltrials_audit["leukocyte_immune_sirna_phase3_count"] == 0
        ),
        "uniprot_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20071",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "pubmed": pubmed_audit,
        "clinicaltrials_bottleneck": clinicaltrials_audit,
        "uniprot_targets": uniprot_targets,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_165_ref_narrative_survey"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["leukocyte_sirna_clinical_bottleneck_confirmed"]
        and loophole_checks["uniprot_targets_resolved"] == 4
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
