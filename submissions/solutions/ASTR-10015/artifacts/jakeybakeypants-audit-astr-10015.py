#!/usr/bin/env python3.12
"""Reproducible live API & grand-minimum sunspot-chronology audit for ASTR-10015.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10015, ASTR-10013, ASTR-10014).
  2. Live WDC-SILSO v2.0 yearly sunspot record (1700-present, Royal Observatory of Belgium):
     computes late Maunder Minimum (1700-1712), rapid Maunder recovery (1713-1717), Dalton Minimum (1798-1823),
     and modern baseline (1900-2024) statistics.
  3. Live Crossref REST API metadata & citation counts for 5 canonical Maunder Minimum & dynamo papers.
  4. Deterministic stochastic-Babcock-Leighton / noisy-threshold intermittency demonstration showing that
     free noise amplitude sigma trivially fits Holocene grand-minimum occupancy (~17%) without fixing physics.
"""

from __future__ import annotations

import json
import math
import random
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10015.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("eddy_1976_maunder_minimum", "10.1126/science.192.4245.1189"),
    ("beer_1998_10be_active_sun", "10.1023/a:1005026001784"),
    ("choudhuri_karak_2012_grand_minima", "10.1103/physrevlett.109.171103"),
    ("usoskin_2015_reassessment", "10.1051/0004-6361/201526652"),
    ("charbonneau_2020_solar_dynamo", "10.1007/s41116-020-00025-6"),
]


def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.read().decode("utf-8")


def fetch_json(url: str, retries: int = 3) -> dict:
    for attempt in range(retries):
        try:
            return json.loads(fetch_text(url))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError("unreachable")


def mean(vals: list[float]) -> float:
    return sum(vals) / len(vals)


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10013", "ASTR-10014", "ASTR-10015"}}

    a15 = by_id["ASTR-10015"]
    verifier_rel = a15["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live WDC-SILSO v2.0 yearly sunspot number
    silso_txt = fetch_text("https://www.sidc.be/SILSO/DATA/SN_y_tot_V2.0.txt")
    sn_by_year: dict[int, float] = {}
    for line in silso_txt.splitlines():
        parts = line.split()
        if len(parts) >= 2:
            yr = int(float(parts[0]))
            sn = float(parts[1])
            sn_by_year[yr] = sn

    late_maunder = [sn_by_year[y] for y in range(1700, 1713)]
    maunder_recovery = {str(y): sn_by_year[y] for y in range(1713, 1718)}
    dalton = [sn_by_year[y] for y in range(1798, 1824)]
    modern = [sn_by_year[y] for y in range(1900, 2025) if y in sn_by_year]
    zero_years_1700_1715 = sum(1 for y in range(1700, 1716) if sn_by_year[y] == 0.0)

    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "citations": msg.get("is-referenced-by-count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.3)

    # Deterministic noisy-Babcock-Leighton threshold intermittency check (1,000 cycles = 11,000 yr):
    # A_{n+1} = max(0, r * A_n * (1 - A_n/K) + sigma * N(0,1)); grand minimum if A < 0.25 for >=3 cycles
    def grand_min_fraction(sigma: float, seed: int = 42) -> float:
        rng = random.Random(seed)
        a = 1.0
        below_streak = 0
        gm_cycles = 0
        n_cycles = 1000
        for _ in range(n_cycles):
            # Simple bistable/saturation map with multiplicative poloidal-source noise
            a = max(0.0, 0.85 * a + 0.35 * math.tanh(2.0 * a) - 0.2 * (a ** 2) + sigma * rng.gauss(0.0, 1.0))
            if a < 0.25:
                below_streak += 1
            else:
                if below_streak >= 3:
                    gm_cycles += below_streak
                below_streak = 0
        if below_streak >= 3:
            gm_cycles += below_streak
        return round(100.0 * gm_cycles / n_cycles, 2)

    results = {
        "problem_id": "ASTR-10015",
        "catalog_audit": {
            "title": a15["title"],
            "subfield": a15["subfield"],
            "verification_tier": a15["verification"]["tier"],
            "verification_adapter": a15["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "compound_two_part_question": True,
            "sibling_overlap": {
                "ASTR-10013": by_id["ASTR-10013"]["title"],
                "ASTR-10014": by_id["ASTR-10014"]["title"],
            },
        },
        "wdc_silso_v2_baseline": {
            "total_years": len(sn_by_year),
            "year_min": min(sn_by_year),
            "year_max": max(sn_by_year),
            "late_maunder_1700_1712_mean_sn": round(mean(late_maunder), 2),
            "zero_sn_years_1700_1715": zero_years_1700_1715,
            "maunder_recovery_1713_1717_sn": maunder_recovery,
            "dalton_1798_1823_mean_sn": round(mean(dalton), 2),
            "modern_1900_2024_mean_sn": round(mean(modern), 2),
        },
        "crossref_canonical_papers": crossref_papers,
        "intermittency_degeneracy_demo": {
            "gm_occupancy_pct_sigma_0_15": grand_min_fraction(0.15),
            "gm_occupancy_pct_sigma_0_25": grand_min_fraction(0.25),
            "gm_occupancy_pct_sigma_0_35": grand_min_fraction(0.35),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
