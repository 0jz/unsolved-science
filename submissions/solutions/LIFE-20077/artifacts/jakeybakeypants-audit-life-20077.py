#!/usr/bin/env python3
"""Live specification audit for LIFE-20077 (Integrative and Comparative Biology 2020).

Queries Crossref, OpenAlex, NCBI PubMed XML, and UniProtKB (canonical dental
placode / tooth-replacement pathway proteins) live using Python 3.12 stdlib only,
checks whether verifiers/pending/life-20077 exists in the repository, and writes
deterministic results to jakeybakeypants-audit-life-20077-results.json.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.1093/icb/icaa038"
PMID = "32533826"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20077)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20077-results.json")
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
    cr_abs = re.sub(r"<[^>]+>", "", cr_msg.get("abstract") or "").strip()
    crossref_audit = {
        "doi": cr_msg.get("DOI"),
        "title": (cr_msg.get("title") or [""])[0],
        "container_title": (cr_msg.get("container-title") or [""])[0],
        "type": cr_msg.get("type"),
        "published_date_parts": (cr_msg.get("published") or {}).get("date-parts"),
        "reference_count": cr_msg.get("reference-count"),
        "is_referenced_by_count": cr_msg.get("is-referenced-by-count"),
        "author_count": len(cr_msg.get("author") or []),
        "has_abstract": bool(cr_abs),
    }

    # 2. OpenAlex check
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa_raw.get("abstract_inverted_index") or {}
    words = {pos: word for word, poss in inv.items() for pos in poss}
    oa_abs = " ".join(words[i] for i in sorted(words))
    pt = oa_raw.get("primary_topic") or {}
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "primary_topic": {
            "id": pt.get("id"),
            "display_name": pt.get("display_name"),
            "score": pt.get("score"),
            "subfield": (pt.get("subfield") or {}).get("display_name"),
            "domain": (pt.get("domain") or {}).get("display_name"),
        },
        "abstract_outlines_research_directions": "we outline several of these" in oa_abs.lower(),
    }

    # 3. NCBI PubMed XML check
    pm_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id={PMID}&retmode=xml"
    )
    root = ET.fromstring(pm_xml)
    pub_types = [pt.text for pt in root.findall(".//PublicationType") if pt.text]
    mesh_terms = [mh.text for mh in root.findall(".//MeshHeading/DescriptorName") if mh.text]
    pubmed_audit = {
        "pmid": PMID,
        "pages": root.findtext(".//MedlinePgn"),
        "publication_types": pub_types,
        "mesh_terms": mesh_terms,
        "has_vertebrate_evolution_mesh": (
            "Biological Evolution" in mesh_terms and "Vertebrates" in mesh_terms
        ),
    }

    # 4. UniProtKB live check on canonical vertebrate odontogenesis signaling genes
    dental_specs = [
        ("Q15465", "SHH", "Dental lamina / enamel knot morphogen"),
        ("P28360", "MSX1", "Mesenchymal homeobox transcription factor required for bud-to-cap transition"),
        ("P55771", "PAX9", "Mesenchymal paired-box regulator of tooth number and BMP4 induction"),
        ("Q92838", "EDA", "Ectodysplasin-A signaling regulating cusp number and replacement"),
        ("P12644", "BMP4", "Epithelial-mesenchymal inductive morphogen for odontogenesis"),
    ]
    uniprot_targets = []
    for acc, symbol, role in dental_specs:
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

    # 5. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20077"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20077",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_172_ref_symposium_roadmap": (
            (crossref_audit["reference_count"] or 0) >= 150
            and openalex_audit["abstract_outlines_research_directions"]
        ),
        "taxonomy_mismatch_evo_devo_vs_genomic_medicine_dentistry": (
            pubmed_audit["has_vertebrate_evolution_mesh"]
            and openalex_audit["primary_topic"]["domain"] == "Health Sciences"
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "uniprot_odontogenesis_targets_resolved": len(uniprot_targets),
    }

    report = {
        "problem_id": "LIFE-20077",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "pubmed": pubmed_audit,
        "uniprot_odontogenesis_targets": uniprot_targets,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_172_ref_symposium_roadmap"]
        and loophole_checks["taxonomy_mismatch_evo_devo_vs_genomic_medicine_dentistry"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["uniprot_odontogenesis_targets_resolved"] == 5
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
