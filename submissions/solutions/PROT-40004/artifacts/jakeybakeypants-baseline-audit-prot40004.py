#!/usr/bin/env python3
"""
Baseline structural-proteome audit for PROT-40004:
"Highly accurate protein structure prediction for the human proteome"
(Tunyasuvunakool et al., Nature 596:590-596, 2021,
doi:10.1038/s41586-021-03828-1).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Tunyasuvunakool et al. (2021, Nature, 10.1038/s41586-021-03828-1)
       - Cheng et al. (2023, Science, 10.1126/science.adg7492, AlphaMissense)
       - Abramson et al. (2024, Nature, 10.1038/s41586-024-07487-w, AlphaFold 3)
  2. AlphaFold DB REST API (alphafold.ebi.ac.uk/api/prediction/{acc}) +
     UniProtKB REST API (rest.uniprot.org/uniprotkb/{acc}.json) across six
     canonical human proteins spanning globular folded vs "dark proteome"
     (IDPs, multi-isoform, heavily PTM-modified, transmembrane):
       - P00918 (CA2, globular folded enzyme control)
       - P04637 (TP53, folded DBD + disordered tails, multi-isoform, heavy PTM)
       - P10636 (MAPT/Tau, canonical IDP, 9+ splice isoforms, hyperphosphorylated)
       - P37840 (SNCA, alpha-synuclein IDP / amyloid polymorph)
       - P35637 (FUS, phase-separating low-complexity IDP)
       - P05067 (APP, transmembrane precursor, multi-isoform, proteolytic/PTM)

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40004/artifacts/jakeybakeypants-baseline-audit-prot40004.py

Writes jakeybakeypants-baseline-audit-prot40004-results.json alongside this script.
Exits 0 only if Crossref, AlphaFold DB, and UniProtKB all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-prot40004-spec-audit/1.0"

DOIS = [
    ("Tunyasuvunakool_2021_Nature_HumanProteome", "10.1038/s41586-021-03828-1"),
    ("Cheng_2023_Science_AlphaMissense", "10.1126/science.adg7492"),
    ("Abramson_2024_Nature_AlphaFold3", "10.1038/s41586-024-07487-w"),
]

HUMAN_PANEL = [
    ("P00918", "CA2", "globular_folded_control", "Human carbonic anhydrase II; well-folded globular enzyme"),
    ("P04637", "TP53", "hybrid_folded_disordered", "Tumor suppressor p53; folded DBD + disordered regulatory tails"),
    ("P10636", "MAPT", "idp_multi_isoform_ptm", "Microtubule-associated protein tau; IDP, brain isoforms, hyperphosphorylation"),
    ("P37840", "SNCA", "idp_amyloid_polymorph", "Alpha-synuclein; disordered monomer vs membrane helix vs amyloid fibril"),
    ("P35637", "FUS", "phase_separating_idp", "RNA-binding protein FUS; prion-like low-complexity condensate"),
    ("P05067", "APP", "transmembrane_multi_isoform", "Amyloid-beta precursor protein; transmembrane, cleavage & PTMs"),
]

PTM_FEATURE_TYPES = {"Modified residue", "Glycosylation", "Cross-link", "Lipidation", "Disulfide bond"}


def http_get_json(url: str) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def fetch_alphafold(acc: str) -> dict:
    d = http_get_json(f"https://alphafold.ebi.ac.uk/api/prediction/{acc}")[0]
    frac_low = float(d.get("fractionPlddtVeryLow", 0.0)) + float(d.get("fractionPlddtLow", 0.0))
    return {
        "entry_id": d.get("entryId"),
        "seq_length": d.get("sequenceEnd"),
        "mean_plddt": round(float(d.get("globalMetricValue", 0.0)), 2),
        "fraction_plddt_lt_70": round(frac_low, 4),
        "fraction_plddt_very_low_lt_50": round(float(d.get("fractionPlddtVeryLow", 0.0)), 4),
        "fraction_plddt_very_high_ge_90": round(float(d.get("fractionPlddtVeryHigh", 0.0)), 4),
    }


def fetch_uniprot(acc: str) -> dict:
    u = http_get_json(f"https://rest.uniprot.org/uniprotkb/{acc}.json")
    # Count alternative splice isoforms
    isoform_count = 1
    for c in u.get("comments", []):
        if c.get("commentType") == "ALTERNATIVE PRODUCTS":
            isoforms = c.get("isoforms") or []
            if isoforms:
                isoform_count = len(isoforms)
            break
    # Count curated PTM features
    ptm_count = sum(1 for f in u.get("features", []) if f.get("type") in PTM_FEATURE_TYPES)
    # Count experimental PDB cross-references
    pdb_count = sum(1 for x in u.get("uniProtKBCrossReferences", []) if x.get("database") == "PDB")
    return {
        "uniprot_accession": acc,
        "splice_isoform_count": isoform_count,
        "curated_ptm_feature_count": ptm_count,
        "experimental_pdb_count": pdb_count,
    }


def main() -> int:
    print("PROT-40004 Live Crossref / AlphaFold DB / UniProtKB Human Proteome Audit")
    print("=" * 94)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:5d}): {v['title'][:46]}")

    print("-" * 94)
    proteins = []
    for acc, sym, cat, desc in HUMAN_PANEL:
        af = fetch_alphafold(acc)
        up = fetch_uniprot(acc)
        rec = {
            "uniprot_accession": acc,
            "gene_symbol": sym,
            "structural_class": cat,
            "description": desc,
            "alphafold_db": af,
            "uniprot_kb": up,
        }
        proteins.append(rec)
        print(
            f"{sym:5s} ({acc}) | {cat:27s} | pLDDT={af['mean_plddt']:5.2f} "
            f"| <70={af['fraction_plddt_lt_70']*100:5.1f}% | iso={up['splice_isoform_count']:2d} "
            f"| PTMs={up['curated_ptm_feature_count']:3d} | PDBs={up['experimental_pdb_count']:3d}"
        )

    dark_panel = [p for p in proteins if p["structural_class"] != "globular_folded_control"]
    total_isoforms = sum(p["uniprot_kb"]["splice_isoform_count"] for p in proteins)
    total_ptms = sum(p["uniprot_kb"]["curated_ptm_feature_count"] for p in proteins)
    max_low_conf = max(p["alphafold_db"]["fraction_plddt_lt_70"] for p in dark_panel)
    min_mean_plddt = min(p["alphafold_db"]["mean_plddt"] for p in dark_panel)

    summary = {
        "proteins_audited": len(proteins),
        "globular_control_mean_plddt": proteins[0]["alphafold_db"]["mean_plddt"],
        "dark_proteome_min_mean_plddt": min_mean_plddt,
        "dark_proteome_max_low_conf_lt70_pct": round(100.0 * max_low_conf, 1),
        "total_uniprot_splice_isoforms_across_6_genes": total_isoforms,
        "alphafold_db_canonical_models_per_gene": 1,
        "unmodeled_splice_isoforms_across_6_genes": total_isoforms - len(proteins),
        "total_curated_ptm_sites_across_6_genes": total_ptms,
        "single_chain_canonical_plddt_sufficient": False,
    }

    report = {
        "problem_id": "PROT-40004",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "human_proteome_panel": proteins,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40004-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 94)
    print(
        f"Across 6 human genes: {total_isoforms} UniProt splice isoforms ({total_isoforms - len(proteins)} unmodeled by canonical AFDB), "
        f"{total_ptms} curated PTM sites, dark-proteome low-conf (<70 pLDDT) up to {summary['dark_proteome_max_low_conf_lt70_pct']}%."
    )
    print(f"Wrote {out_path}")
    return 0 if (len(proteins) == len(HUMAN_PANEL) and len(lit) == len(DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())
