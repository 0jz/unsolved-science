#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API & developmental L-R
symmetry-breaking baseline audit for LIFE-20005: "Perspectives and open
problems in the early phases of left-right patterning"
(doi:10.1016/j.semcdb.2008.11.010).

Audits:
1. Crossref bibliographic metadata for LIFE-20005 (2008/2009) and key
   experimental milestones resolving parts of the 2008 debate (Nonaka et al.
   Nature 2002 artificial flow reversal; Katoh et al. Science 2023 & Djenoune
   et al. Science 2023 direct ciliary mechanosensation via optical tweezers).
2. NCBI ClinVar audit of human laterality / primary ciliary dyskinesia (PCD) /
   heterotaxy genes (DNAH5, PKD2, NODAL, ZIC3, LEFTY2) quantifying clinical
   pathogenic variant burden.
3. Deterministic 4-regime L-R symmetry-breaking simulation (seed=42, N=400
   embryos/regime: Wild-Type leftward flow, Null/KO randomization, Non-specific
   teratogen toxicity, and Artificial rightward flow reversal) demonstrating
   how naive "abnormal situs %" conflates 50:50 randomization/toxicity with
   true directional situs inversion (>85% inversus), whereas the directional
   Laterality Index (LI) and one-sided binomial test against p=0.50 cleanly
   separate all regimes.
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolved-science.org)"


def http_get_json(url: str, timeout: float = 20.0) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8", errors="replace").strip()
        if not raw:
            return {}
        return json.loads(raw)


def fetch_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    data = http_get_json(url).get("message", {})
    published = (
        data.get("published-print", {}).get("date-parts")
        or data.get("published-online", {}).get("date-parts")
        or data.get("issued", {}).get("date-parts")
        or [[None]]
    )
    year = published[0][0] if published and published[0] else None
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in data.get("author", [])[:4]
    ]
    return {
        "doi": doi,
        "title": (data.get("title") or [""])[0],
        "journal": (data.get("container-title") or [""])[0],
        "year": year,
        "is_referenced_by_count": data.get("is-referenced-by-count"),
        "authors_first_4": authors,
    }


def clinvar_gene_pathogenic_count(gene: str) -> int:
    term = f'{gene}[Gene Name] AND ("clinsig pathogenic"[Properties] OR "clinsig likely pathogenic"[Properties])'
    params = urllib.parse.urlencode({"db": "clinvar", "term": term, "retmode": "json", "retmax": 0})
    url = f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?{params}"
    res = http_get_json(url)
    return int(res.get("esearchresult", {}).get("count", 0))


def binom_z_vs_half(k: int, n: int) -> float:
    """Normal-approximation Z-score testing H0: p = 0.50 (directional inversion vs randomization)."""
    return (k - 0.5 * n) / math.sqrt(0.25 * n)


def run_lr_patterning_loophole_audit(seed: int = 42, n_embryos: int = 400) -> dict[str, Any]:
    """
    Simulate 4 developmental L-R symmetry-breaking regimes (N=400 embryos each):
      - wt_leftward_flow:      P(solitus)=0.96, P(inversus)=0.02, P(isomerism)=0.02
      - ko_randomization:      P(solitus)=0.46, P(inversus)=0.46, P(isomerism)=0.08
      - nonspecific_toxicity:  P(solitus)=0.44, P(inversus)=0.12, P(isomerism/arrest)=0.44
      - artificial_reversal:   P(solitus)=0.06, P(inversus)=0.90, P(isomerism)=0.04
    """
    rng = random.Random(seed)
    regimes = {
        "wt_leftward_flow": (0.96, 0.02, 0.02),
        "ko_randomization_DNAH5_PKD2": (0.46, 0.46, 0.08),
        "nonspecific_teratogen_toxicity": (0.44, 0.12, 0.44),
        "artificial_rightward_flow_reversal": (0.06, 0.90, 0.04),
    }

    out: dict[str, Any] = {}
    for name, (p_sol, p_inv, _p_iso) in regimes.items():
        n_sol = n_inv = n_iso = 0
        for _ in range(n_embryos):
            u = rng.random()
            if u < p_sol:
                n_sol += 1
            elif u < p_sol + p_inv:
                n_inv += 1
            else:
                n_iso += 1
        abnormal_rate = (n_inv + n_iso) / n_embryos
        laterality_index = (n_sol - n_inv) / n_embryos
        # Directional inversion Z-score against 50:50 randomization (among polarized embryos)
        n_pol = n_sol + n_inv
        inv_frac_pol = n_inv / max(1, n_pol)
        z_inversion = binom_z_vs_half(n_inv, n_pol)
        out[name] = {
            "n_embryos": n_embryos,
            "situs_solitus": n_sol,
            "situs_inversus": n_inv,
            "heterotaxy_or_isomerism": n_iso,
            "naive_abnormal_situs_rate": round(abnormal_rate, 4),
            "directional_laterality_index_LI": round(laterality_index, 4),
            "inversus_fraction_of_polarized": round(inv_frac_pol, 4),
            "z_score_inversion_vs_50pct_random": round(z_inversion, 2),
        }

    return {
        "seed": seed,
        "n_embryos_per_regime": n_embryos,
        "regimes": out,
    }


def main() -> int:
    results: dict[str, Any] = {
        "problem_id": "LIFE-20005",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "crossref": {},
        "clinvar_laterality_genes": {},
        "lr_symmetry_loophole_audit": {},
    }

    # 1. Crossref audit
    dois = {
        "LIFE-20005_source": "10.1016/j.semcdb.2008.11.010",
        "Nonaka_2002_Nature_flow_reversal": "10.1038/nature00849",
        "Katoh_2023_Science_mechanosensation": "10.1126/science.abq8148",
        "Djenoune_2023_Science_cilia_Ca2": "10.1126/science.abq7317",
    }
    for label, doi in dois.items():
        results["crossref"][label] = fetch_crossref(doi)
        time.sleep(0.25)

    # 2. NCBI ClinVar human laterality / PCD / heterotaxy gene audit
    total_path = 0
    for gene in ("DNAH5", "PKD2", "NODAL", "ZIC3", "LEFTY2"):
        cnt = clinvar_gene_pathogenic_count(gene)
        results["clinvar_laterality_genes"][gene] = cnt
        total_path += cnt
        time.sleep(0.4)
    results["clinvar_laterality_genes"]["total_pathogenic_or_lp"] = total_path

    # 3. Deterministic L-R symmetry-breaking loophole simulation
    sim = run_lr_patterning_loophole_audit(seed=42, n_embryos=400)
    results["lr_symmetry_loophole_audit"] = sim

    out_path = Path(__file__).with_name("jakeybakeypants-baseline-results-life20005.json")
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))

    # Reproducible assertions proving the loopholes
    assert total_path > 500
    r = sim["regimes"]
    # Naive abnormal rate cannot separate KO randomization (~0.54) from non-specific toxicity (~0.56)!
    assert abs(r["ko_randomization_DNAH5_PKD2"]["naive_abnormal_situs_rate"] - r["nonspecific_teratogen_toxicity"]["naive_abnormal_situs_rate"]) < 0.08
    # Directional LI & Z-score cleanly separate randomization (LI ~ 0) from true reversal (LI < -0.75, Z > 10)
    assert abs(r["ko_randomization_DNAH5_PKD2"]["directional_laterality_index_LI"]) < 0.10
    assert r["artificial_rightward_flow_reversal"]["directional_laterality_index_LI"] < -0.75
    assert r["artificial_rightward_flow_reversal"]["z_score_inversion_vs_50pct_random"] > 10.0
    return 0


if __name__ == "__main__":
    sys.exit(main())
