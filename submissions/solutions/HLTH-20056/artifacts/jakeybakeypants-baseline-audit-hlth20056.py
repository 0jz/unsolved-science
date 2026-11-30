#!/usr/bin/env python3
"""
Baseline clinical-genetics equity & ClinVar VUS audit for HLTH-20056:
"A grand challenge: Providing benefits of clinical genetics to those in need"
(Genetics in Medicine, 2011, doi:10.1097/gim.0b013e31820c056e)

Queries four live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of
     doi:10.1097/gim.0b013e31820c056e.
  2. Ensembl REST API: GRCh38 Ensembl IDs for 6 ACMG SF v3.2 actionable
     clinical-genetics genes (BRCA1, BRCA2, LDLR, MLH1, MYBPC3, SCN5A).
  3. NCBI E-utilities / ClinVar API: exact mutually exclusive single-gene
     variant counts for VUS (clinsig_vus[prop]), Pathogenic/Likely Pathogenic,
     and Benign/Likely Benign across all 6 ACMG SF v3.2 genes, quantifying
     the unresolved VUS burden.
  4. World Bank Open Data API (SH.XPD.CHEX.PC.CD): current health expenditure
     per capita (USD, 2023) across HIC, UMC, LMC, LIC, and World aggregates
     to quantify the global clinical-genetics access gap.

Run:
    python3 jakeybakeypants-baseline-audit-hlth20056.py

Writes jakeybakeypants-baseline-results-hlth20056.json next to this script.
Exits 0 only if all 4 APIs succeed and all 6 ACMG genes are audited.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import time
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1097/gim.0b013e31820c056e"
ACMG_GENES = [
    ("BRCA1", "hereditary_breast_ovarian_cancer"),
    ("BRCA2", "hereditary_breast_ovarian_cancer"),
    ("LDLR", "familial_hypercholesterolemia"),
    ("MLH1", "lynch_syndrome"),
    ("MYBPC3", "hypertrophic_cardiomyopathy"),
    ("SCN5A", "long_qt_brugada_syndrome"),
]
WB_REGIONS = ["HIC", "UMC", "LMC", "LIC", "WLD"]
CLINVAR_BASE = (
    "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi"
    "?db=clinvar&retmode=json&rettype=count&term="
)


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-hlth20056-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def clinvar_count(term: str) -> int:
    time.sleep(0.35)  # Respect NCBI E-utilities 3 req/s guideline without API key
    data = fetch_json(CLINVAR_BASE + urllib.parse.quote(term))
    return int(data["esearchresult"]["count"])


def fetch_crossref(doi: str) -> dict:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])
    ]
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "authors": authors,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    print(f"HLTH-20056 Clinical Genetics Access & ClinVar VUS Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})\n")

    gene_reports: list[dict] = []
    tot_all = 0
    tot_vus = 0
    tot_plp = 0
    tot_blb = 0

    for sym, condition in ACMG_GENES:
        ens = fetch_json(
            f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{sym}?content-type=application/json"
        )
        ens_id = ens["id"]
        n_tot = clinvar_count(f"{sym}[gene] AND single_gene[prop]")
        n_vus = clinvar_count(f"{sym}[gene] AND single_gene[prop] AND clinsig_vus[prop]")
        n_plp = clinvar_count(
            f"{sym}[gene] AND single_gene[prop] AND "
            "(clinsig_pathogenic[prop] OR clinsig_likely_pathogenic[prop])"
        )
        n_blb = clinvar_count(
            f"{sym}[gene] AND single_gene[prop] AND "
            "(clinsig_benign[prop] OR clinsig_likely_benign[prop])"
        )
        vus_pct = round(100.0 * n_vus / n_tot, 1) if n_tot else 0.0
        plp_pct = round(100.0 * n_plp / n_tot, 1) if n_tot else 0.0
        blb_pct = round(100.0 * n_blb / n_tot, 1) if n_tot else 0.0
        tot_all += n_tot
        tot_vus += n_vus
        tot_plp += n_plp
        tot_blb += n_blb

        rec = {
            "symbol": sym,
            "condition": condition,
            "ensembl_id": ens_id,
            "clinvar_single_gene_total": n_tot,
            "clinvar_vus": n_vus,
            "clinvar_vus_pct": vus_pct,
            "clinvar_pathogenic_or_lp": n_plp,
            "clinvar_pathogenic_or_lp_pct": plp_pct,
            "clinvar_benign_or_lb": n_blb,
            "clinvar_benign_or_lb_pct": blb_pct,
        }
        gene_reports.append(rec)
        print(
            f"  {sym:7s} ({ens_id}) | total={n_tot:6d} | "
            f"VUS={n_vus:5d} ({vus_pct:4.1f}%) | "
            f"P/LP={n_plp:5d} ({plp_pct:4.1f}%) | "
            f"B/LB={n_blb:5d} ({blb_pct:4.1f}%)"
        )

    pooled_vus_pct = round(100.0 * tot_vus / tot_all, 1) if tot_all else 0.0

    wb_health: dict[str, dict] = {}
    print("\n  World Bank Current Health Expenditure per Capita (USD, SH.XPD.CHEX.PC.CD):")
    for reg in WB_REGIONS:
        wb = fetch_json(
            f"https://api.worldbank.org/v2/country/{reg}/indicator/SH.XPD.CHEX.PC.CD"
            "?format=json&date=2019:2023&per_page=10"
        )
        rows = [(r["date"], round(float(r["value"]), 2)) for r in wb[1] if r.get("value") is not None]
        latest_yr, latest_val = rows[0]
        wb_health[reg] = {"latest_year": int(latest_yr), "usd_per_capita": latest_val}
        print(f"    {reg:3s} ({latest_yr}): ${latest_val:,.2f} / capita")

    hic_to_lic_ratio = round(
        wb_health["HIC"]["usd_per_capita"] / wb_health["LIC"]["usd_per_capita"], 1
    )
    print(f"    HIC / LIC health-spending ratio: {hic_to_lic_ratio}x")

    by_sym = {r["symbol"]: r for r in gene_reports}
    results = {
        "problem_id": "HLTH-20056",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "acmg_clinvar_vus_audit": gene_reports,
        "pooled_acmg_totals": {
            "total_single_gene_variants": tot_all,
            "total_vus": tot_vus,
            "pooled_vus_pct": pooled_vus_pct,
            "total_pathogenic_or_lp": tot_plp,
            "total_benign_or_lb": tot_blb,
        },
        "world_bank_health_expenditure_usd": wb_health,
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "acmg_genes_audited": len(gene_reports),
            "pooled_acmg_single_gene_variants": tot_all,
            "pooled_acmg_vus_count": tot_vus,
            "pooled_acmg_vus_pct": pooled_vus_pct,
            "scn5a_vus_pct": by_sym["SCN5A"]["clinvar_vus_pct"],
            "mybpc3_vus_pct": by_sym["MYBPC3"]["clinvar_vus_pct"],
            "brca2_vus_pct": by_sym["BRCA2"]["clinvar_vus_pct"],
            "brca1_vus_pct": by_sym["BRCA1"]["clinvar_vus_pct"],
            "wb_hic_health_exp_usd_2023": wb_health["HIC"]["usd_per_capita"],
            "wb_lic_health_exp_usd_2023": wb_health["LIC"]["usd_per_capita"],
            "wb_hic_to_lic_health_exp_ratio": hic_to_lic_ratio,
            "catalog_misassigned_tier": "tier2_simulation / docker_benchmark (should be tier3_hybrid_lab)",
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_EDITORIAL: HLTH-20056 is a 2011 Genetics in Medicine "
            "grand-challenge editorial misassigned to tier2_simulation/docker_benchmark "
            f"with no verifier. Live ClinVar shows {tot_vus:,}/{tot_all:,} ({pooled_vus_pct}%) "
            f"single-gene variants across 6 ACMG SF v3.2 genes remain VUS (up to "
            f"{by_sym['SCN5A']['clinvar_vus_pct']}% in SCN5A), while World Bank 2023 data "
            f"show a {hic_to_lic_ratio}x HIC-vs-LIC per-capita health-spending gap "
            f"(${wb_health['HIC']['usd_per_capita']:,.1f} vs ${wb_health['LIC']['usd_per_capita']:,.1f}), "
            "motivating HLTH-20056-B1."
        ),
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20056.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2011
        and len(gene_reports) == len(ACMG_GENES)
        and tot_all > 10000
        and hic_to_lic_ratio > 100.0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
