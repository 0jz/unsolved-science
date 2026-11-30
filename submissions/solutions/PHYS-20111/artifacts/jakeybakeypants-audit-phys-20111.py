#!/usr/bin/env python3
"""Reproducible spec-audit script for PHYS-20111 (zero external dependencies).

1. Queries Crossref and OpenAlex live for DOI 10.1016/j.envsoft.2025.106799
   to verify the source is a closed-access systematic review rather than a
   falsifiable mathematical theorem or flood-UQ benchmark.
2. Runs a deterministic fixed-seed (seed=20111) Monte Carlo flood-depth UQ
   benchmark using wide-channel Manning's equation h = (n*Q / (W*sqrt(S0)))^(3/5)
   across 2000 realizations to show why coverage-only or point-error-only UQ
   criteria are trivially gameable without proper scoring rules (CRPS/Winkler).
"""
from __future__ import annotations

import json
import math
import random
import urllib.parse
import urllib.request

DOI = "10.1016/j.envsoft.2025.106799"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_metadata() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in cr.get("author", [])
    ]
    return {
        "title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "article_number": cr.get("article-number") or cr.get("page"),
        "published_date_parts": (
            (cr.get("published-print") or cr.get("issued") or {}).get("date-parts") or [[]]
        )[0],
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "oa_url": oa.get("open_access", {}).get("oa_url"),
    }


def manning_depth(q_m3s: float, n_manning: float, width_m: float = 50.0, slope: float = 0.001) -> float:
    return ((n_manning * q_m3s) / (width_m * math.sqrt(slope))) ** 0.6


def winkler_score(y: float, lo: float, hi: float, alpha: float = 0.10) -> float:
    width = hi - lo
    if y < lo:
        return width + (2.0 / alpha) * (lo - y)
    if y > hi:
        return width + (2.0 / alpha) * (y - hi)
    return width


def quantile_sorted(xs: list[float], p: float) -> float:
    idx = p * (len(xs) - 1)
    lo = int(math.floor(idx))
    hi = min(lo + 1, len(xs) - 1)
    frac = idx - lo
    return xs[lo] * (1.0 - frac) + xs[hi] * frac


def uq_loophole_audit(seed: int = 20111, n_obs: int = 2000) -> list[dict]:
    rng = random.Random(seed)
    # Synthetic ground truth: inflow Q ~ Normal(250, 45) clamped >= 40,
    # Manning n ~ Normal(0.035, 0.006) clamped >= 0.015, gauge noise ~ Normal(0, 0.05)
    y_true = []
    for _ in range(n_obs):
        q = max(40.0, rng.gauss(250.0, 45.0))
        n = max(0.015, rng.gauss(0.035, 0.006))
        eps = rng.gauss(0.0, 0.05)
        y_true.append(max(0.0, manning_depth(q, n) + eps))

    # Reference calibrated predictive sample (1000 draws from true uncertainty distribution)
    cal_draws = sorted(
        max(0.0, manning_depth(max(40.0, rng.gauss(250.0, 45.0)), max(0.015, rng.gauss(0.035, 0.006))) + rng.gauss(0.0, 0.05))
        for _ in range(1000)
    )
    med = quantile_sorted(cal_draws, 0.50)
    lo_cal = quantile_sorted(cal_draws, 0.05)
    hi_cal = quantile_sorted(cal_draws, 0.95)

    # Underdispersed model (0.4x spread around median)
    lo_narrow = med - 0.4 * (med - lo_cal)
    hi_narrow = med + 0.4 * (hi_cal - med)

    # Trivial over-wide interval [0.0, 10.0]
    strategies = [
        ("deterministic_point_no_uq", med, med),
        ("underdispersed_narrow_0.4x", lo_narrow, hi_narrow),
        ("trivial_overwide_0_to_10m", 0.0, 10.0),
        ("calibrated_90pct_ensemble", lo_cal, hi_cal),
    ]

    results = []
    for name, lo, hi in strategies:
        cov = sum(1 for y in y_true if lo <= y <= hi) / n_obs
        mean_w = sum(winkler_score(y, lo, hi, alpha=0.10) for y in y_true) / n_obs
        results.append({
            "strategy": name,
            "interval_m": [round(lo, 4), round(hi, 4)],
            "width_m": round(hi - lo, 4),
            "empirical_coverage_90": round(cov, 4),
            "mean_winkler_score_90": round(mean_w, 4),
        })
    return results


def main() -> None:
    meta = audit_metadata()
    print("METADATA:", json.dumps(meta, indent=2))
    print("FLOOD_UQ_STRATEGIES:", json.dumps(uq_loophole_audit(), indent=2))


if __name__ == "__main__":
    main()
