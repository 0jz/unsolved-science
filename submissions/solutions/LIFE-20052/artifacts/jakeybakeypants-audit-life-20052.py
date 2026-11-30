#!/usr/bin/env python3
"""Live specification audit for LIFE-20052 (Frontiers in Cell & Dev Biology 2014).

Queries Crossref, OpenAlex, NCBI PubMed & PMC JATS XML, UniProtKB, and
Open Targets Platform v4 live using Python 3.12 stdlib only, checks whether
verifiers/pending/life-20052 exists in the repository, and writes deterministic
results to jakeybakeypants-audit-life-20052-results.json.
"""
from __future__ import annotations

import json
import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

DOI = "10.3389/fcell.2014.00003"
PMID = "25364712"
PMCID = "PMC4206982"
UA = {"User-Agent": "unsolved-science-spec-audit/1.0 (LIFE-20052)"}
OUT_PATH = pathlib.Path(__file__).with_name("jakeybakeypants-audit-life-20052-results.json")
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_json(url: str, timeout: int = 20, data: bytes | None = None, headers: dict | None = None) -> dict:
    hdrs = dict(UA)
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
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
        "first_author": " ".join(
            filter(
                None,
                [
                    (cr_msg.get("author") or [{}])[0].get("given"),
                    (cr_msg.get("author") or [{}])[0].get("family"),
                ],
            )
        ),
    }

    # 2. OpenAlex check + abstract reconstruction
    oa_raw = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa_raw.get("abstract_inverted_index") or {}
    abs_words = {pos: word for word, poss in inv.items() for pos in poss}
    abstract_text = " ".join(abs_words[i] for i in sorted(abs_words))
    openalex_audit = {
        "openalex_id": oa_raw.get("id"),
        "type": oa_raw.get("type"),
        "cited_by_count": oa_raw.get("cited_by_count"),
        "referenced_works_count": len(oa_raw.get("referenced_works") or []),
        "has_abstract_inverted_index": bool(inv),
        "primary_topic": (oa_raw.get("primary_topic") or {}).get("display_name"),
        "abstract_christens_frontiers_specialty": "christen a new frontiers specialty area" in abstract_text.lower(),
    }

    # 3. NCBI PubMed + PMC JATS XML check
    pm_raw = fetch_json(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esummary.fcgi?db=pubmed&id={PMID}&retmode=json"
    )
    pm_rec = pm_raw.get("result", {}).get(PMID, {})
    pmc_xml = fetch_bytes(
        f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID}&retmode=xml"
    )
    root = ET.fromstring(pmc_xml)
    art = root.find(".//article")
    jats_type = art.attrib.get("article-type") if art is not None else None
    sections = [
        "".join(s.find("title").itertext()).strip()
        for s in root.findall(".//body/sec")
        if s.find("title") is not None
    ]
    paragraphs = [" ".join("".join(p.itertext()).split()) for p in root.findall(".//body//p")]
    ncbi_audit = {
        "pmid": PMID,
        "pmcid": PMCID,
        "pubmed_pubtypes": pm_rec.get("pubtype", []),
        "jats_article_type": jats_type,
        "section_titles": sections,
        "body_paragraph_count": len(paragraphs),
        "body_word_count": sum(len(p.split()) for p in paragraphs),
    }

    # 4. UniProtKB live check on core apoptosis vs. necroptosis regulators
    uniprot_specs = [
        ("Q14790", "CASP8", "Initiator caspase suppressing RIPK1/RIPK3 necroptosis"),
        ("Q13158", "FADD", "DISC adaptor bridging death receptors to CASP8/RIPK1"),
        ("Q13546", "RIPK1", "Dual-role kinase/scaffold gating survival, apoptosis, and necroptosis"),
        ("Q9Y572", "RIPK3", "Necrosome kinase phosphorylating MLKL"),
        ("Q8NB16", "MLKL", "Terminal pore-forming executioner of necroptosis"),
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
                "pathway_role": role,
            }
        )

    # 5. Open Targets v4 live check on clinical tractability, chemical probes, and disease pleiotropy
    ot_query = """
    query($ids: [String!]!) {
      targets(ensemblIds: $ids) {
        id
        approvedSymbol
        tractability { label modality value }
        chemicalProbes { id isHighQuality }
        associatedDiseases(page: {index: 0, size: 1}) { count }
      }
    }
    """
    ot_payload = json.dumps(
        {
            "query": ot_query,
            "variables": {
                "ids": [
                    "ENSG00000064012",  # CASP8
                    "ENSG00000137275",  # RIPK1
                    "ENSG00000129465",  # RIPK3
                    "ENSG00000168404",  # MLKL
                ]
            },
        }
    ).encode("utf-8")
    ot_raw = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        data=ot_payload,
        headers={"Content-Type": "application/json"},
    )
    opentargets_summary = []
    for t in ot_raw.get("data", {}).get("targets", []):
        sm_labels = [x["label"] for x in t.get("tractability", []) if x.get("modality") == "SM" and x.get("value")]
        probes = t.get("chemicalProbes") or []
        opentargets_summary.append(
            {
                "ensembl_id": t.get("id"),
                "symbol": t.get("approvedSymbol"),
                "sm_tractability": sm_labels,
                "has_advanced_clinical_sm": "Advanced Clinical" in sm_labels,
                "chemical_probes_count": len(probes),
                "high_quality_probes_count": sum(1 for p in probes if p.get("isHighQuality")),
                "associated_diseases_count": (t.get("associatedDiseases") or {}).get("count"),
            }
        )

    # 6. Local repo verifier existence check
    pending_verifier = REPO_ROOT / "verifiers" / "pending" / "life-20052"
    repo_checks = {
        "verifier_repo_declared": "verifiers/pending/life-20052",
        "verifier_exists_in_repo": pending_verifier.exists(),
    }

    loophole_checks = {
        "source_is_editorial_specialty_launch": (
            ncbi_audit["jats_article_type"] == "editorial"
            and openalex_audit["abstract_christens_frontiers_specialty"]
        ),
        "crossref_missing_abstract_and_refs": (
            not crossref_audit["has_abstract"] and crossref_audit["reference_count"] == 0
        ),
        "no_implemented_verifier": not repo_checks["verifier_exists_in_repo"],
        "uniprot_pathway_targets_resolved": len(uniprot_targets),
        "opentargets_targets_resolved": len(opentargets_summary),
    }

    report = {
        "problem_id": "LIFE-20052",
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crossref": crossref_audit,
        "openalex": openalex_audit,
        "ncbi": ncbi_audit,
        "uniprot_targets": uniprot_targets,
        "opentargets": opentargets_summary,
        "repo_checks": repo_checks,
        "loophole_checks": loophole_checks,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))

    ok = (
        loophole_checks["source_is_editorial_specialty_launch"]
        and loophole_checks["crossref_missing_abstract_and_refs"]
        and loophole_checks["no_implemented_verifier"]
        and loophole_checks["uniprot_pathway_targets_resolved"] == 5
        and loophole_checks["opentargets_targets_resolved"] == 4
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
