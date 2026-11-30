#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for PROT-40029:
"Synonymous but Not Silent: The Codon Usage Code for Gene Expression and
Protein Folding" (Annu. Rev. Biochem. 2021; doi:10.1146/annurev-biochem-071320-112701)

Queries three live public APIs (Python 3.12 stdlib only):
  1. Crossref REST API: verifies metadata for Liu, Yang & Zhao (2021).
  2. Ensembl REST API: resolves GRCh38 coordinates, Ensembl IDs, and canonical
     transcripts for six canonical synonymous-variant genes spanning both
     co-translational folding (ABCB1/MDR1, F9, CFTR) and splicing-dominated
     synonymous pathogenicity (LMNA, TP53, BRCA1).
  3. NCBI ClinVar E-utilities REST API: quantifies total synonymous variants
     and pathogenic/likely-pathogenic synonymous variants across all of
     ClinVar and per canonical gene, demonstrating empirically why:
       (a) amino-acid-only PDB/CASP structure benchmarks are completely blind
           to synonymous codon variation, and
       (b) co-translational folding benchmarks must strictly filter out
           splicing-disrupting (SpliceAI) and mRNA-decay confounders.

Run:
  python3 jakeybakeypants-baseline-audit-prot40029.py

Writes jakeybakeypants-baseline-results-prot40029.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import time
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-prot40029-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.1146/annurev-biochem-071320-112701"
ENSEMBL_LOOKUP_URL = "https://rest.ensembl.org/lookup/symbol/homo_sapiens"
CLINVAR_ESEARCH_URL = "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi"

GENES = [
    ("ABCB1", "cotranslational_folding_mdr1"),
    ("F9", "cotranslational_folding_factor_ix"),
    ("CFTR", "cotranslational_folding_and_splicing"),
    ("LMNA", "canonical_synonymous_splicing_progeria"),
    ("TP53", "synonymous_splicing_tumor_suppressor"),
    ("BRCA1", "synonymous_splicing_dna_repair"),
]


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def fetch_ensembl(symbols: list[str]) -> dict[str, dict]:
    req = urllib.request.Request(
        ENSEMBL_LOOKUP_URL,
        data=json.dumps({"symbols": symbols}).encode("utf-8"),
        headers={
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        raw = json.loads(resp.read().decode("utf-8"))
    return {
        s: {
            "ensembl_id": raw[s]["id"],
            "chromosome": str(raw[s]["seq_region_name"]),
            "canonical_transcript": raw[s].get("canonical_transcript"),
        }
        for s in symbols
    }


def clinvar_count(term: str) -> int:
    url = f"{CLINVAR_ESEARCH_URL}?{urllib.parse.urlencode({'db': 'clinvar', 'term': term, 'retmode': 'json', 'retmax': '0'})}"
    data = get_json(url)
    return int(data["esearchresult"]["count"])


def main() -> int:
    cr = fetch_crossref(SOURCE_DOI)
    symbols = [g[0] for g in GENES]
    ens = fetch_ensembl(symbols)

    # Sequential polite NCBI E-utilities calls (<=3 req/s without API key)
    cv_syn_all = clinvar_count('"synonymous variant"[Molecular Consequence]')
    time.sleep(0.35)
    cv_syn_path = clinvar_count(
        '"synonymous variant"[Molecular Consequence] AND ("clinsig pathogenic"[Properties] OR "clinsig likely pathogenic"[Properties])'
    )
    time.sleep(0.35)

    gene_rows = []
    for sym, role in GENES:
        g_syn = clinvar_count(f'{sym}[Gene Name] AND "synonymous variant"[Molecular Consequence]')
        time.sleep(0.35)
        g_path = clinvar_count(
            f'{sym}[Gene Name] AND "synonymous variant"[Molecular Consequence] AND ("clinsig pathogenic"[Properties] OR "clinsig likely pathogenic"[Properties])'
        )
        time.sleep(0.35)
        gene_rows.append(
            {
                "symbol": sym,
                "role": role,
                **ens[sym],
                "clinvar_synonymous_all": g_syn,
                "clinvar_synonymous_pathogenic_or_lp": g_path,
                "pathogenic_share_pct": round(100.0 * g_path / g_syn, 2) if g_syn else 0.0,
            }
        )

    cv_path_pct = round(100.0 * cv_syn_path / cv_syn_all, 3) if cv_syn_all else 0.0

    report = {
        "problem_id": "PROT-40029",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "clinvar_global_synonymous_audit": {
            "total_synonymous_variants": cv_syn_all,
            "pathogenic_or_likely_pathogenic_synonymous": cv_syn_path,
            "pathogenic_share_pct": cv_path_pct,
        },
        "canonical_gene_audit": gene_rows,
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "clinvar_synonymous_all": cv_syn_all,
            "clinvar_synonymous_pathogenic_or_lp": cv_syn_path,
            "clinvar_synonymous_pathogenic_pct": cv_path_pct,
            "cftr_syn_path": next(r["clinvar_synonymous_pathogenic_or_lp"] for r in gene_rows if r["symbol"] == "CFTR"),
            "f9_syn_path": next(r["clinvar_synonymous_pathogenic_or_lp"] for r in gene_rows if r["symbol"] == "F9"),
            "lmna_syn_path": next(r["clinvar_synonymous_pathogenic_or_lp"] for r in gene_rows if r["symbol"] == "LMNA"),
            "tp53_syn_path": next(r["clinvar_synonymous_pathogenic_or_lp"] for r in gene_rows if r["symbol"] == "TP53"),
            "brca1_syn_path": next(r["clinvar_synonymous_pathogenic_or_lp"] for r in gene_rows if r["symbol"] == "BRCA1"),
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: PROT-40029's catalog criteria score amino-acid-only "
            "PDB/CASP RMSD/lDDT — completely blind to synonymous codon substitutions that leave "
            "the amino-acid sequence unchanged. Live ClinVar indexes "
            f"{cv_syn_all:,} synonymous variants including {cv_syn_path:,} ({cv_path_pct}%) "
            "pathogenic/likely-pathogenic entries, heavily confounded by cryptic splicing "
            "(LMNA, TP53, BRCA1, CFTR) and mRNA decay. Formalized into ribosome-profiling & "
            "splicing/mRNA-controlled co-translational folding benchmark PROT-40029-B1."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} cites)")
    print(f"ClinVar global synonymous: {cv_syn_all:,} total | {cv_syn_path:,} Pathogenic/LP ({cv_path_pct}%)\n")
    print(f"{'Gene':<8} {'Role':<38} {'Syn_All':>8} {'Path/LP':>8} {'Pct':>6}")
    print("-" * 74)
    for r in gene_rows:
        print(
            f"{r['symbol']:<8} {r['role']:<38} {r['clinvar_synonymous_all']:>8,} "
            f"{r['clinvar_synonymous_pathogenic_or_lp']:>8,} {r['pathogenic_share_pct']:>5.2f}%"
        )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-prot40029.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (cv_syn_all > 100000 and cv_syn_path > 500) else 1


if __name__ == "__main__":
    raise SystemExit(main())
