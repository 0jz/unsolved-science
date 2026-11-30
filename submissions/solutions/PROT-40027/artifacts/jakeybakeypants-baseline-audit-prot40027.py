#!/usr/bin/env python3
"""
Baseline synonymous-codon & clinical-genomics audit for PROT-40027
("A code within the genetic code: codon usage regulates co-translational
protein folding", Liu Y., Cell Commun. Signal. 18:145, 2020,
doi:10.1186/s12964-020-00642-6).

Acknowledges earlier catalog-template audit:
  PROT-40027/ihatesas-spec-audit-second-template-mismatched-benchmarks
  (which documented the 60-entry 'Protein folding & structural biology
  frontier' ingestion template and PDB/CASP/PED mismatch).

Distinct biophysical & clinical-genomics loopholes audited here:
  1. mRNA-abundance / 5'-structure / splicing confounding: synonymous
     codon changes alter 5' mRNA folding (initiation rate), transcript
     stability, and eukaryotic splicing (ESE/ESS) in addition to ribosome
     elongation pausing. Measuring raw protein yield or E. coli reporter
     fluorescence alone cannot isolate co-translational folding without
     normalizing specific activity per unit soluble protein and ruling
     out splicing/mRNA-level confounders.
  2. Prokaryotic vs. human clinical transfer gap: canonical human
     co-translational folding genes (ABCB1, CFTR, F9, ADAMTS13) exhibit
     distinct human codon-usage bias (GC3%) and thousands of ClinVar
     synonymous variants where splicing vs. ribosome-pausing mechanisms
     must be explicitly separated.

This zero-dependency (Python 3.12 stdlib only) script queries three live
public APIs:
  1. Crossref REST API for Liu (2020, doi:10.1186/s12964-020-00642-6) and
     Kimchi-Sarfaty et al. (2007, Science, doi:10.1126/science.1135308).
  2. Ensembl REST API (GRCh38) for canonical CDS of ABCB1, CFTR, F9, and
     ADAMTS13 — computing exact CDS length, codon count, and GC3%
     (third-codon-position GC bias).
  3. NCBI ClinVar E-utilities (db=clinvar) — quantifying total synonymous
     variants vs. pathogenic/likely-pathogenic synonymous variants per gene.

Run:
  python3 jakeybakeypants-baseline-audit-prot40027.py

Writes jakeybakeypants-baseline-results-prot40027.json next to this script.
Exits 0 only if Crossref, Ensembl CDS, and ClinVar queries succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import time
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1186/s12964-020-00642-6"
LANDMARK_DOI = "10.1126/science.1135308"

GENES = [
    ("ABCB1", "MDR1 p.Ile1145Ile (c.3435C>T) alters P-gp conformation & drug specificity"),
    ("CFTR", "Synonymous variants modulate NBD1 co-translational folding & stability"),
    ("F9", "Factor IX synonymous hemophilia B variants alter translation & specific activity"),
    ("ADAMTS13", "Synonymous variants alter secretion, conformation & vWF-cleavage activity"),
]

HEADERS = {
    "User-Agent": "unsolved-science-prot40027-audit/1.0",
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
        "authors": [a.get("family", "") for a in m.get("author", [])[:6]],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_ensembl_cds_gc3(symbol: str) -> dict:
    d = get_json(
        f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{urllib.parse.quote(symbol)}?content-type=application/json"
    )
    ens_id = d["id"]
    tx_id = str(d.get("canonical_transcript", "")).split(".")[0]
    seq_resp = get_json(
        f"https://rest.ensembl.org/sequence/id/{tx_id}?type=cds;content-type=application/json"
    )
    cds = seq_resp["seq"].upper()
    n_codons = len(cds) // 3
    third_bases = [cds[3 * i + 2] for i in range(n_codons)]
    gc3_pct = round(100.0 * sum(1 for b in third_bases if b in ("G", "C")) / n_codons, 2) if n_codons else 0.0
    gc_all_pct = round(100.0 * sum(1 for b in cds if b in ("G", "C")) / len(cds), 2) if cds else 0.0
    return {
        "ensembl_id": ens_id,
        "canonical_transcript": tx_id,
        "cds_length_nt": len(cds),
        "n_codons": n_codons,
        "gc_total_pct": gc_all_pct,
        "gc3_synonymous_bias_pct": gc3_pct,
    }


def fetch_clinvar_count(term: str) -> int:
    url = "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?" + urllib.parse.urlencode(
        {"db": "clinvar", "term": term, "retmode": "json", "retmax": 0}
    )
    return int(get_json(url)["esearchresult"]["count"])


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)
    landmark_meta = fetch_crossref(LANDMARK_DOI)

    records: dict[str, dict] = {}
    print(f"{'GENE':<10} {'CODONS':<8} {'GC%':<7} {'GC3%':<7} {'CLINVAR_SYN':<12} {'PATH/LP_SYN'}")
    print("-" * 60)

    for symbol, note in GENES:
        ens = fetch_ensembl_cds_gc3(symbol)
        cv_syn = fetch_clinvar_count(f'{symbol}[gene] AND "synonymous variant"[mc]')
        time.sleep(0.35)
        cv_path_syn = fetch_clinvar_count(
            f'{symbol}[gene] AND "synonymous variant"[mc] AND ("clinsig pathogenic"[Properties] OR "clinsig likely pathogenic"[Properties])'
        )
        time.sleep(0.35)
        records[symbol] = {
            "cotranslational_role": note,
            "ensembl_cds": ens,
            "clinvar_synonymous_total": cv_syn,
            "clinvar_synonymous_pathogenic_or_lp": cv_path_syn,
        }
        print(
            f"{symbol:<10} {ens['n_codons']:<8d} {ens['gc_total_pct']:<7.2f} "
            f"{ens['gc3_synonymous_bias_pct']:<7.2f} {cv_syn:<12d} {cv_path_syn}"
        )

    total_syn = sum(r["clinvar_synonymous_total"] for r in records.values())
    total_path_syn = sum(r["clinvar_synonymous_pathogenic_or_lp"] for r in records.values())
    gc3_vals = [r["ensembl_cds"]["gc3_synonymous_bias_pct"] for r in records.values()]

    key_numbers = {
        "n_human_cotranslational_genes_audited": len(records),
        "min_gc3_pct": min(gc3_vals),
        "max_gc3_pct": max(gc3_vals),
        "gc3_spread_pct_points": round(max(gc3_vals) - min(gc3_vals), 2),
        "clinvar_total_synonymous_variants": total_syn,
        "clinvar_pathogenic_or_lp_synonymous_variants": total_path_syn,
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "kimchi_sarfaty_2007_citations": landmark_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 4 canonical human co-translational folding "
            f"genes (ABCB1, CFTR, F9, ADAMTS13), Ensembl GRCh38 CDS GC3% spans {min(gc3_vals)}%-"
            f"{max(gc3_vals)}% ({round(max(gc3_vals) - min(gc3_vals), 2)} pp spread), and NCBI ClinVar "
            f"records {total_syn:,} synonymous variants including {total_path_syn} pathogenic/likely-pathogenic "
            "synonymous variants. Because synonymous changes confound mRNA abundance, 5' initiation "
            "structure, and splicing with ribosome-pausing-mediated folding, neither PDB/CASP nor "
            "unnormalized E. coli yield tests can validate PROT-40027 without specific-activity, "
            "splicing-control, and conformation-assay benchmarks."
        ),
    }

    results = {
        "problem_id": "PROT-40027",
        "acknowledges": ["PROT-40027/ihatesas-spec-audit-second-template-mismatched-benchmarks"],
        "source_paper": source_meta,
        "landmark_human_synonymous_paper": landmark_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl_cds": "https://rest.ensembl.org/sequence/id/<TX_ID>?type=cds",
            "clinvar_esearch": "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?db=clinvar",
        },
        "key_numbers": key_numbers,
        "genes": records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40027.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nTotal ClinVar synonymous variants across 4 genes: {total_syn:,} ({total_path_syn} Path/LP)")
    print(f"Wrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(records) == len(GENES) and total_syn > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
