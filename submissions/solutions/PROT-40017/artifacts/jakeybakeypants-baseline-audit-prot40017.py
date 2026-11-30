#!/usr/bin/env python3
"""
Baseline variant-effect & epistasis audit for PROT-40017:
"Protein design and variant prediction using autoregressive generative models"
(Shin et al., Nat. Commun. 12:2403, 2021, doi:10.1038/s41467-021-22732-w).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Shin et al. (2021, Nat. Commun., 10.1038/s41467-021-22732-w)
       - Frazer et al. (2021, Nature, 10.1038/s41586-021-04043-8, EVE)
       - Pejaver et al. (2022, AJHG, 10.1016/j.ajhg.2022.10.013, ClinGen
         ACMG/AMP calibration of computational VEP tools)
  2. NCBI ClinVar E-utilities (esearch.fcgi) across five canonical clinical
     DMS/VEP genes (BRCA1, TP53, PTEN, MSH2, SCN5A):
       Quantifies exact live counts of Pathogenic/Likely Pathogenic, Benign/
       Likely Benign, and Uncertain Significance (VUS) missense variants —
       exposing massive VUS dominance and gene-to-gene class imbalance.
  3. Deterministic additive vs epistatic multi-mutant simulation (N=1,000
     variants, seed=20210423) demonstrating how a model achieving high
     single-mutant Spearman rho (>0.85) collapses on 3-to-5-mutant epistatic
     combinations.

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/PROT-40017/artifacts/jakeybakeypants-baseline-audit-prot40017.py

Writes jakeybakeypants-baseline-audit-prot40017-results.json alongside this script.
Exits 0 only if Crossref and ClinVar E-utilities resolve live and the
epistatic collapse is verified.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import time
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-prot40017-spec-audit/1.0"

DOIS = [
    ("Shin_2021_NatCommun_Autoregressive", "10.1038/s41467-021-22732-w"),
    ("Frazer_2021_Nature_EVE", "10.1038/s41586-021-04043-8"),
    ("Pejaver_2022_AJHG_ClinGen_Calibration", "10.1016/j.ajhg.2022.10.013"),
]

CLINVAR_GENES = ["BRCA1", "TP53", "PTEN", "MSH2", "SCN5A"]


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


def clinvar_count(term: str) -> int:
    qs = urllib.parse.urlencode({"db": "clinvar", "term": term, "retmode": "json", "retmax": 0})
    d = http_get_json(f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?{qs}")
    return int(d["esearchresult"]["count"])


def audit_clinvar_gene(gene: str) -> dict:
    base = f'{gene}[gene] AND "missense variant"[molecular consequence]'
    n_path = clinvar_count(f'{base} AND ("clinsig pathogenic"[Properties] OR "clinsig likely pathogenic"[Properties])')
    time.sleep(0.35)
    n_ben = clinvar_count(f'{base} AND ("clinsig benign"[Properties] OR "clinsig likely benign"[Properties])')
    time.sleep(0.35)
    n_vus = clinvar_count(f'{base} AND "clinsig vus"[Properties]')
    time.sleep(0.35)
    tot = n_path + n_ben + n_vus
    return {
        "gene": gene,
        "missense_pathogenic_or_lp": n_path,
        "missense_benign_or_lb": n_ben,
        "missense_vus": n_vus,
        "total_classified_plus_vus": tot,
        "vus_fraction_pct": round(100.0 * n_vus / tot, 1) if tot else 0.0,
        "pathogenic_to_benign_ratio": round(n_path / max(n_ben, 1), 2),
    }


def spearman_rho(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    def ranks(vals: list[float]) -> list[float]:
        order = sorted(range(n), key=lambda i: vals[i])
        r = [0.0] * n
        for rank, idx in enumerate(order, start=1):
            r[idx] = float(rank)
        return r
    rx, ry = ranks(xs), ranks(ys)
    mx, my = sum(rx) / n, sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return num / den if den > 0 else 0.0


def simulate_epistasis(seed: int = 20210423, n_sites: int = 40, n_samples: int = 1000) -> dict:
    """
    Compare an additive predictor (trained on single mutants) against ground-truth
    epistatic fitness (additive + pairwise sign epistasis) for k=1 vs k=4 mutants.
    """
    rng = random.Random(seed)
    site_eff = [rng.gauss(-0.4, 0.8) for _ in range(n_sites)]
    pair_eff = {}
    for i in range(n_sites):
        for j in range(i + 1, n_sites):
            # Pairwise sign-epistatic coupling
            pair_eff[(i, j)] = rng.gauss(0.0, 0.95)

    def eval_k(k: int) -> float:
        preds, truths = [], []
        for _ in range(n_samples):
            muts = sorted(rng.sample(range(n_sites), k))
            add = sum(site_eff[i] for i in muts)
            epi = sum(pair_eff[(muts[a], muts[b])] for a in range(k) for b in range(a + 1, k))
            preds.append(add + rng.gauss(0.0, 0.25))
            truths.append(add + epi)
        return round(spearman_rho(preds, truths), 4)

    rho_1 = eval_k(1)
    rho_2 = eval_k(2)
    rho_4 = eval_k(4)
    return {
        "seed": seed,
        "n_samples_per_order": n_samples,
        "single_mutant_k1_spearman_rho": rho_1,
        "double_mutant_k2_spearman_rho": rho_2,
        "quadruple_mutant_k4_spearman_rho": rho_4,
        "spearman_drop_k1_to_k4": round(rho_1 - rho_4, 4),
    }


def main() -> int:
    print("PROT-40017 Live Crossref / ClinVar E-utilities + Epistasis Baseline Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 90)
    genes = []
    for g in CLINVAR_GENES:
        rec = audit_clinvar_gene(g)
        genes.append(rec)
        print(
            f"{g:6s} | Path/LP={rec['missense_pathogenic_or_lp']:5d} | Ben/LB={rec['missense_benign_or_lb']:5d} "
            f"| VUS={rec['missense_vus']:5d} ({rec['vus_fraction_pct']:5.1f}%) | P:B ratio={rec['pathogenic_to_benign_ratio']:6.2f}"
        )

    epi = simulate_epistasis()
    print("-" * 90)
    print(
        f"Additive VEP Spearman rho: k=1 -> {epi['single_mutant_k1_spearman_rho']:.4f}, "
        f"k=2 -> {epi['double_mutant_k2_spearman_rho']:.4f}, "
        f"k=4 -> {epi['quadruple_mutant_k4_spearman_rho']:.4f} "
        f"(drop = -{epi['spearman_drop_k1_to_k4']:.4f})"
    )

    tot_vus = sum(g["missense_vus"] for g in genes)
    tot_all = sum(g["total_classified_plus_vus"] for g in genes)
    ratios = [g["pathogenic_to_benign_ratio"] for g in genes]

    summary = {
        "clinvar_genes_audited": len(genes),
        "total_missense_variants_audited": tot_all,
        "total_vus_variants": tot_vus,
        "aggregate_vus_fraction_pct": round(100.0 * tot_vus / tot_all, 1) if tot_all else 0.0,
        "pathogenic_to_benign_ratio_range": [min(ratios), max(ratios)],
        "single_mutant_spearman_rho": epi["single_mutant_k1_spearman_rho"],
        "quadruple_mutant_spearman_rho": epi["quadruple_mutant_k4_spearman_rho"],
        "epistatic_degradation_verified": (
            epi["single_mutant_k1_spearman_rho"] >= 0.85 and epi["spearman_drop_k1_to_k4"] >= 0.30
        ),
    }

    report = {
        "problem_id": "PROT-40017",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "clinvar_missense_baseline": genes,
        "epistatic_multi_mutant_simulation": epi,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40017-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Aggregate ClinVar VUS across 5 genes: {tot_vus}/{tot_all} ({summary['aggregate_vus_fraction_pct']}%); P:B ratio range {min(ratios)}x-{max(ratios)}x.")
    print(f"Wrote {out_path}")
    return 0 if (len(genes) == len(CLINVAR_GENES) and summary["epistatic_degradation_verified"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
