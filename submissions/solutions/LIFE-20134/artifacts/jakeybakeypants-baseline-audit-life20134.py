#!/usr/bin/env python3
"""
Baseline AMR genomics & surveillance audit for LIFE-20134
("Grand challenge of antibiotics resistance: A global, multidisciplinary
effort is needed", Xie J., Front. Antibiot. 1:984076, 2022,
doi:10.3389/frabi.2022.984076).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2022, 7 citations)
  in Biomedical Sciences > Virology & Medical Microbiology. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  is a specialty grand-challenge editorial with zero falsifiable hypothesis,
  pathogen panel, antibiotic/breakpoint standard (CLSI/EUCAST), dataset,
  baseline metric, or pass threshold, and verifiers/pending/life-20134 does
  not exist. Under this wording, an in-vitro disk-diffusion anecdote, a
  known-gene-catalog lookup on a single hospital's clonal outbreak, or a
  stewardship policy essay could falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries three live
public APIs across all 6 WHO-priority ESKAPE pathogens:
  - Enterococcus faecium
  - Staphylococcus aureus
  - Klebsiella pneumoniae
  - Acinetobacter baumannii
  - Pseudomonas aeruginosa
  - Enterobacter cloacae

APIs queried:
  1. Crossref REST API (doi:10.3389/frabi.2022.984076).
  2. NCBI E-utilities (db=biosample): total BioSamples vs. BioSamples with
     linked phenotypic antibiograms (`antibiogram[filter]`), quantifying
     the WGS-to-phenotype linkage gap.
  3. EBI ChEMBL REST API (activity, standard_type=MIC): curated MIC
     bioactivity counts per ESKAPE pathogen, quantifying pathogen-level
     sampling imbalance.

Run:
  python3 jakeybakeypants-baseline-audit-life20134.py

Writes jakeybakeypants-baseline-results-life20134.json next to this script.
Exits 0 only if Crossref + all 6 ESKAPE NCBI BioSample & ChEMBL queries
succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import time
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3389/frabi.2022.984076"

ESKAPE = [
    ("Enterococcus faecium", "Gram-positive", "Vancomycin-resistant (VRE)"),
    ("Staphylococcus aureus", "Gram-positive", "Methicillin-resistant (MRSA)"),
    ("Klebsiella pneumoniae", "Gram-negative", "Carbapenem-resistant (CRKP)"),
    ("Acinetobacter baumannii", "Gram-negative", "Carbapenem-resistant (CRAB)"),
    ("Pseudomonas aeruginosa", "Gram-negative", "Carbapenem-resistant (CRPA)"),
    ("Enterobacter cloacae", "Gram-negative", "Carbapenem/3GC-resistant"),
]

HEADERS = {
    "User-Agent": "unsolved-science-life20134-audit/1.0",
    "Accept": "application/json",
}


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    m = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [
            f"{a.get('given', '')} {a.get('family', '')}".strip()
            for a in m.get("author", [])
        ],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_ncbi_biosample_count(term: str) -> int:
    url = "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?" + urllib.parse.urlencode(
        {"db": "biosample", "term": term, "retmode": "json", "retmax": 0}
    )
    d = get_json(url)
    return int(d["esearchresult"]["count"])


def fetch_chembl_mic_count(organism: str) -> int:
    url = "https://www.ebi.ac.uk/chembl/api/data/activity.json?" + urllib.parse.urlencode(
        {"target_organism": organism, "standard_type": "MIC", "limit": 1}
    )
    d = get_json(url)
    return int(d["page_meta"]["total_count"])


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    records: dict[str, dict] = {}
    print(
        f"{'PATHOGEN':<26} {'BIOSAMPLES':<12} {'ANTIBIOGRAM':<12} "
        f"{'LINKED%':<9} {'CHEMBL_MIC'}"
    )
    print("-" * 74)

    for org, gram, priority_trait in ESKAPE:
        total_bs = fetch_ncbi_biosample_count(f"{org}[Organism]")
        time.sleep(0.35)
        ab_bs = fetch_ncbi_biosample_count(f"{org}[Organism] AND antibiogram[filter]")
        time.sleep(0.35)
        chembl_mic = fetch_chembl_mic_count(org)
        pct_linked = round(100.0 * ab_bs / total_bs, 3) if total_bs > 0 else 0.0

        records[org] = {
            "gram_stain": gram,
            "priority_resistance_trait": priority_trait,
            "ncbi_biosample_total": total_bs,
            "ncbi_biosample_with_antibiogram": ab_bs,
            "pct_biosamples_with_antibiogram": pct_linked,
            "chembl_mic_activities": chembl_mic,
        }
        print(f"{org:<26} {total_bs:<12d} {ab_bs:<12d} {pct_linked:<9.3f} {chembl_mic}")

    total_all_bs = sum(r["ncbi_biosample_total"] for r in records.values())
    total_all_ab = sum(r["ncbi_biosample_with_antibiogram"] for r in records.values())
    pct_all_ab = round(100.0 * total_all_ab / total_all_bs, 3) if total_all_bs > 0 else 0.0
    mic_counts = [r["chembl_mic_activities"] for r in records.values()]
    mic_skew_ratio = round(max(mic_counts) / min(mic_counts), 2) if min(mic_counts) > 0 else None
    sa_mic = records["Staphylococcus aureus"]["chembl_mic_activities"]
    ab_mic = records["Acinetobacter baumannii"]["chembl_mic_activities"]
    kp = records["Klebsiella pneumoniae"]

    key_numbers = {
        "n_eskape_pathogens_audited": len(records),
        "eskape_total_ncbi_biosamples": total_all_bs,
        "eskape_biosamples_with_antibiogram": total_all_ab,
        "eskape_pct_biosamples_with_antibiogram": pct_all_ab,
        "k_pneumoniae_biosamples": kp["ncbi_biosample_total"],
        "k_pneumoniae_antibiogram_linked": kp["ncbi_biosample_with_antibiogram"],
        "k_pneumoniae_pct_antibiogram": kp["pct_biosamples_with_antibiogram"],
        "chembl_mic_total_eskape": sum(mic_counts),
        "chembl_mic_s_aureus": sa_mic,
        "chembl_mic_a_baumannii": ab_mic,
        "chembl_mic_max_to_min_skew_ratio": mic_skew_ratio,
        "median_pct_antibiogram_across_eskape": round(
            statistics.median(r["pct_biosamples_with_antibiogram"] for r in records.values()), 3
        ),
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across all 6 ESKAPE pathogens in NCBI BioSample, "
            f"only {total_all_ab:,} of {total_all_bs:,} sequenced isolates ({pct_all_ab:.2f}%) "
            f"have linked phenotypic antibiograms (K. pneumoniae: {kp['ncbi_biosample_with_antibiogram']:,}/"
            f"{kp['ncbi_biosample_total']:,}, {kp['pct_biosamples_with_antibiogram']:.2f}%), while "
            f"ChEMBL MIC bioactivity records exhibit a {mic_skew_ratio}x pathogen skew "
            f"(S. aureus={sa_mic:,} vs. A. baumannii={ab_mic:,}). Without per-pathogen CLSI/EUCAST "
            "essential-agreement MIC benchmarks, phylogeny-disjoint holdouts, and clinical outcome "
            "validation, LIFE-20134 remains unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "LIFE-20134",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ncbi_biosample": "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?db=biosample",
            "chembl_mic": "https://www.ebi.ac.uk/chembl/api/data/activity.json?standard_type=MIC",
        },
        "key_numbers": key_numbers,
        "eskape_pathogens": records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20134.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nESKAPE aggregate: {total_all_ab:,}/{total_all_bs:,} BioSamples ({pct_all_ab:.3f}%) with antibiogram; ChEMBL MIC skew={mic_skew_ratio}x")
    print(f"Wrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(records) == len(ESKAPE) and total_all_bs > 0 and sum(mic_counts) > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
