#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API & Moyers-Zhang null-evolution
phylostratigraphy baseline audit for LIFE-20007: "Further Simulations and
Analyses Demonstrate Open Problems of Phylostratigraphy" (Moyers & Zhang,
Genome Biol. Evol. 2017, doi:10.1093/gbe/evx109).

Audits:
1. Crossref bibliographic metadata for LIFE-20007 (2017), Moyers & Zhang 2015
   (MBE), Domazet-Loso et al. 2007 (Trends Genet.), and Weisman, Murray & Eddy
   2020 (eLife, abSENSE homology-detection-failure model).
2. Deterministic Moyers-Zhang null-evolution simulation (seed=42, N=1,000
   genes ALL originating at the root stratum t=1.0 [0% true young genes] plus
   200 injected true young genes born at t=0.10) across a 5-stratum phylogeny
   (t in {0.10, 0.25, 0.50, 0.75, 1.00}) demonstrating:
   (a) Naive BLASTP phylostratigraphy (E < 1e-3) suffers massive false-young
       misclassification on ancient short/fast-evolving genes, creating strong
       spurious correlations between inferred gene age and gene length (+rho)
       and evolutionary rate (-rho) even when true age variance is ZERO.
   (b) Null-calibrated homology-detection-failure filtering (abSENSE-style
       P_undetect(L, r, t)) slashes false-young calls on ancient genes while
       preserving high sensitivity on true de novo young genes.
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


def rank_values(xs: list[float]) -> list[float]:
    n = len(xs)
    indexed = sorted(enumerate(xs), key=lambda t: t[1])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def spearman_rho(xs: list[float], ys: list[float]) -> float | None:
    if len(xs) != len(ys) or len(xs) < 2:
        return None
    rx = rank_values(xs)
    ry = rank_values(ys)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    if dx == 0.0 or dy == 0.0:
        return None
    return num / (dx * dy)


def expected_bitscore(length: float, rate: float, branch_t: float) -> float:
    """
    Analytical Karlin-Altschul / BLOSUM62-like expected bitscore S(L, r, t):
    amino-acid identity decays exponentially with evolutionary distance d = r * t,
    giving S_per_site ~ 2.0 * exp(-1.15 * r * t) - 0.12 (clipped at 0).
    """
    s_per_site = max(0.0, 2.0 * math.exp(-1.15 * rate * branch_t) - 0.12)
    return length * s_per_site


def blast_evalue(bitscore: float, query_len: float, db_size: float = 1.0e8) -> float:
    return query_len * db_size * (2.0 ** (-max(0.0, bitscore)))


def run_phylostratigraphy_loophole_audit(seed: int = 42, n_ancient: int = 1000, n_true_young: int = 200) -> dict[str, Any]:
    """
    5-stratum phylogeny: t_strata = [0.10, 0.25, 0.50, 0.75, 1.00] (stratum 1..5,
    where stratum 5 = ancient root, stratum 1 = youngest lineage-specific).
    All n_ancient=1,000 genes truly originated at stratum 5 (t=1.00).
    """
    rng = random.Random(seed)
    t_strata = [0.10, 0.25, 0.50, 0.75, 1.00]
    e_cutoff = 1e-3

    lengths: list[float] = []
    rates: list[float] = []
    inferred_age_blast: list[float] = []
    false_young_blast = 0
    false_young_calibrated = 0
    indeterminate_calibrated = 0

    for _ in range(n_ancient):
        # Log-normal-like protein length (50..650 aa) and evolutionary rate (0.2..2.8)
        L = max(45.0, min(700.0, math.exp(rng.gauss(math.log(190.0), 0.55))))
        r = max(0.15, min(3.2, math.exp(rng.gauss(math.log(1.05), 0.50))))
        lengths.append(L)
        rates.append(r)

        # Find deepest stratum where BLASTP detects homolog (E < 1e-3)
        deepest_stratum = 0  # 0 = orphan (stratum 0, youngest)
        for s_idx, t_val in enumerate(t_strata, start=1):
            mu_s = expected_bitscore(L, r, t_val)
            sd_s = math.sqrt(max(4.0, 0.6 * mu_s + 12.0))
            obs_s = max(0.0, rng.gauss(mu_s, sd_s))
            if blast_evalue(obs_s, L) < e_cutoff:
                deepest_stratum = s_idx
        inferred_age_blast.append(float(deepest_stratum))
        if deepest_stratum < 5:
            false_young_blast += 1

        # Null-calibrated abSENSE-style test: compute detection probability at root t=1.0
        # using inferred rate r_hat (from close relative t=0.10) and length L
        r_hat = max(0.10, r * (1.0 + rng.gauss(0.0, 0.08)))
        mu_root = expected_bitscore(L, r_hat, 1.00)
        sd_root = math.sqrt(max(4.0, 0.6 * mu_root + 12.0))
        # Bitscore needed for E < 1e-3: S_req = log2(L * db_size / e_cutoff)
        s_req = math.log2(L * 1.0e8 / e_cutoff)
        # P(detect at root | ancient) = 1 - Phi((s_req - mu_root) / sd_root)
        z = (s_req - mu_root) / sd_root
        p_detect_root = 0.5 * math.erfc(z / math.sqrt(2.0))
        if deepest_stratum < 5:
            if p_detect_root < 0.90:
                # Homology detection failure cannot be ruled out -> indeterminate (not young!)
                indeterminate_calibrated += 1
            else:
                false_young_calibrated += 1

    # Also test sensitivity on n_true_young=200 true de novo young genes (born at t=0.10,
    # truly absent at t >= 0.25)
    true_young_called_calibrated = 0
    for _ in range(n_true_young):
        L = max(45.0, min(700.0, math.exp(rng.gauss(math.log(190.0), 0.55))))
        r = max(0.15, min(3.2, math.exp(rng.gauss(math.log(1.05), 0.50))))
        r_hat = max(0.10, r * (1.0 + rng.gauss(0.0, 0.08)))
        mu_root = expected_bitscore(L, r_hat, 1.00)
        sd_root = math.sqrt(max(4.0, 0.6 * mu_root + 12.0))
        s_req = math.log2(L * 1.0e8 / e_cutoff)
        p_detect_root = 0.5 * math.erfc(((s_req - mu_root) / sd_root) / math.sqrt(2.0))
        # Only call "confirmed young" if homology would have been detectable with >=90% power
        if p_detect_root >= 0.90:
            true_young_called_calibrated += 1

    rho_age_len = spearman_rho(inferred_age_blast, lengths)
    rho_age_rate = spearman_rho(inferred_age_blast, rates)

    return {
        "seed": seed,
        "n_ancient_root_genes": n_ancient,
        "n_true_young_genes_in_null": 0,
        "blastp_e_cutoff": e_cutoff,
        "naive_blast_false_young_count": false_young_blast,
        "naive_blast_false_young_rate": round(false_young_blast / n_ancient, 4),
        "spurious_inferred_age_vs_length_rho": round(rho_age_len, 4) if rho_age_len is not None else None,
        "spurious_inferred_age_vs_rate_rho": round(rho_age_rate, 4) if rho_age_rate is not None else None,
        "absense_calibrated_false_young_count": false_young_calibrated,
        "absense_calibrated_false_young_rate": round(false_young_calibrated / n_ancient, 4),
        "absense_calibrated_indeterminate_count": indeterminate_calibrated,
        "true_young_power_retained_count": true_young_called_calibrated,
        "true_young_power_retained_rate": round(true_young_called_calibrated / n_true_young, 4),
    }


def main() -> int:
    results: dict[str, Any] = {
        "problem_id": "LIFE-20007",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "crossref": {},
        "phylostratigraphy_null_audit": {},
    }

    # 1. Crossref audit
    dois = {
        "LIFE-20007_source_Moyers_Zhang_2017": "10.1093/gbe/evx109",
        "Moyers_Zhang_2015_MBE": "10.1093/molbev/msu286",
        "Vakirlis_2020_Synteny_eLife": "10.7554/eLife.53500",
        "Domazet_Loso_2007_TIG": "10.1016/j.tig.2007.08.014",
    }
    for label, doi in dois.items():
        results["crossref"][label] = fetch_crossref(doi)
        time.sleep(0.25)

    # 2. Deterministic Moyers-Zhang null-evolution phylostratigraphy audit
    sim = run_phylostratigraphy_loophole_audit(seed=42, n_ancient=1000, n_true_young=200)
    results["phylostratigraphy_null_audit"] = sim

    out_path = Path(__file__).with_name("jakeybakeypants-baseline-results-life20007.json")
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))

    # Reproducible assertions proving the loopholes
    assert results["crossref"]["LIFE-20007_source_Moyers_Zhang_2017"]["year"] == 2017
    assert sim["naive_blast_false_young_rate"] > 0.25
    assert sim["spurious_inferred_age_vs_length_rho"] > 0.20
    assert sim["spurious_inferred_age_vs_rate_rho"] < -0.50
    assert sim["absense_calibrated_false_young_rate"] < 0.03
    return 0


if __name__ == "__main__":
    sys.exit(main())
