#!/usr/bin/env python3.12
"""Reproducible live API & galaxy-halo SMHM/assembly-bias degeneracy audit for ASTR-10040.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10040, ASTR-10035, ASTR-10063).
  2. Live Crossref REST API metadata & citation counts for 5 canonical galaxy-halo connection,
     UniverseMachine, SMHM abundance-matching, and CDM small-scale-challenges papers.
  3. Deterministic Moster et al. (2013) SMHM baryon-conversion efficiencies across dwarf (10^10 M_sun),
     L* (10^11.8 M_sun), and cluster (10^14 M_sun) halos, plus Eddington-bias / scatter-induced
     halo-mass shift at M_* = 10^11.5 M_sun under sigma_logM* = 0.20 dex.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10040.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("moster_2013_smhm", "10.1093/mnras/sts261"),
    ("bullock_boylan_kolchin_2017_small_scale", "10.1146/annurev-astro-091916-055313"),
    ("wechsler_tinker_2018_galaxy_halo", "10.1146/annurev-astro-081817-051756"),
    ("behroozi_2019_universemachine", "10.1093/mnras/stz1182"),
    ("dwarf_assembly_bias_2013", "10.1093/mnras/stt1551"),
]


def fetch_json(url: str, retries: int = 3) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError("unreachable")


def moster2013_smhm_ratio(m_halo_msun: float) -> float:
    """Moster et al. (2013) z=0 double-power-law M_* / M_h."""
    n_norm = 0.0351
    m1 = 10.0 ** 11.590
    beta = 1.376
    gamma = 0.608
    x = m_halo_msun / m1
    return 2.0 * n_norm / ((x ** -beta) + (x ** gamma))


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10035", "ASTR-10040", "ASTR-10063"}}

    a40 = by_id["ASTR-10040"]
    verifier_rel = a40["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "crossref_citations": msg.get("is-referenced-by-count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.25)

    f_b = 0.0493 / 0.3153  # 0.1564 cosmic baryon fraction

    regimes = {}
    for label, mh in [("dwarf_1e10", 1.0e10), ("lstar_peak_1e11_8", 10.0 ** 11.8), ("cluster_1e14", 1.0e14)]:
        ratio = moster2013_smhm_ratio(mh)
        m_star = mh * ratio
        baryon_conv_pct = 100.0 * (ratio / f_b)
        regimes[label] = {
            "m_halo_msun": float(f"{mh:.2e}"),
            "m_star_msun": float(f"{m_star:.3e}"),
            "m_star_over_m_halo": float(f"{ratio:.4e}"),
            "baryon_to_star_efficiency_pct": round(baryon_conv_pct, 2),
        }

    eff_lstar = regimes["lstar_peak_1e11_8"]["baryon_to_star_efficiency_pct"]
    eff_dwarf = regimes["dwarf_1e10"]["baryon_to_star_efficiency_pct"]
    eff_cluster = regimes["cluster_1e14"]["baryon_to_star_efficiency_pct"]

    # High-mass steep SMHM slope M_* ~ M_h^0.39 (1 - gamma = 0.392):
    # A 0.20 dex upward scatter fluctuation in log M_* shifts implied M_h (at fixed M_*) by 10^(0.20 / 0.392)
    halo_mass_scatter_factor_at_0_2dex = 10.0 ** (0.20 / (1.0 - 0.608))

    results = {
        "problem_id": "ASTR-10040",
        "catalog_audit": {
            "title": a40["title"],
            "subfield": a40["subfield"],
            "verification_tier": a40["verification"]["tier"],
            "verification_adapter": a40["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "overlapping_entries": {
                "ASTR-10035": by_id["ASTR-10035"]["title"],
                "ASTR-10063": by_id["ASTR-10063"]["title"],
            },
        },
        "crossref_canonical_papers": crossref_papers,
        "galaxy_halo_calculations": {
            "cosmic_f_b": round(f_b, 4),
            "moster2013_z0_regimes": regimes,
            "lstar_to_dwarf_efficiency_ratio": round(eff_lstar / eff_dwarf, 1),
            "lstar_to_cluster_efficiency_ratio": round(eff_lstar / eff_cluster, 1),
            "high_mass_halo_shift_for_0_2dex_scatter": round(halo_mass_scatter_factor_at_0_2dex, 2),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
