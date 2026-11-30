#!/usr/bin/env python3.12
"""Reproducible live API & IMF Jeans-scale/slope sensitivity audit for ASTR-10023.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10023), including
     raw Wikipedia template artifact ('{{cite journal') and Particle & High-Energy Physics misclassification.
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical IMF papers.
  3. Deterministic numerical integration over [0.08, 100] M_sun comparing canonical Kroupa (2001) IMF
     against bottom-heavy (alpha=3.0) and top-heavy (alpha=1.7) IMF regimes, plus Jeans mass scaling
     across Milky Way (10 K), dense starburst (50 K), and primordial Pop III (300 K) star-forming clouds.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10023.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("kroupa_2001_imf", "10.1046/j.1365-8711.2001.04022.x"),
    ("chabrier_2003_imf", "10.1086/376392"),
    ("salpeter_50yr_review_2007", "10.1007/978-1-4020-3407-7_5"),
    ("bastian_2010_universal_imf_review", "10.1146/annurev-astro-082708-101642"),
    ("van_dokkum_conroy_2010_bottom_heavy", "10.1038/nature09578"),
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


def imf_moments(alpha_low: float, alpha_high: float, m_break: float = 0.5) -> dict[str, float]:
    """Numerical trapezoid integration of broken power-law IMF over [0.08, 100.0] M_sun."""
    n_grid = 20000
    log_min = math.log(0.08)
    log_max = math.log(100.0)
    dlog = (log_max - log_min) / n_grid

    def xi(m: float) -> float:
        if m < m_break:
            return m ** (-alpha_low)
        return (m_break ** (alpha_high - alpha_low)) * (m ** (-alpha_high))

    num_tot = 0.0
    mass_tot = 0.0
    num_sn = 0.0
    mass_sn = 0.0

    for i in range(n_grid + 1):
        w = 0.5 if (i == 0 or i == n_grid) else 1.0
        m = math.exp(log_min + i * dlog)
        # dN = xi(m) dm = m * xi(m) d(ln m)
        dn = w * m * xi(m) * dlog
        dm = m * dn
        num_tot += dn
        mass_tot += dm
        if m >= 8.0:
            num_sn += dn
            mass_sn += dm

    return {
        "mean_stellar_mass_msun": round(mass_tot / num_tot, 4),
        "massive_ge8_number_pct": round(100.0 * num_sn / num_tot, 5),
        "massive_ge8_mass_pct": round(100.0 * mass_sn / mass_tot, 2),
    }


def jeans_mass_msun(temp_k: float, n_h2_cm3: float, mu: float = 2.33) -> float:
    k_b = 1.380649e-16  # erg/K
    m_p = 1.6726219e-24  # g
    g_cgs = 6.67430e-8
    m_sun_g = 1.98847e33
    rho = n_h2_cm3 * mu * m_p
    c_s = math.sqrt(k_b * temp_k / (mu * m_p))
    lambda_j = math.sqrt(math.pi * (c_s ** 2) / (g_cgs * rho))
    m_j_g = (math.pi / 6.0) * rho * (lambda_j ** 3)
    return round(m_j_g / m_sun_g, 2)


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    a23 = next(e for e in shard_entries if e.get("id") == "ASTR-10023")
    verifier_rel = a23["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        oa_msg = fetch_json(f"https://api.openalex.org/works/https://doi.org/{doi}")
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "crossref_citations": msg.get("is-referenced-by-count"),
            "openalex_citations": oa_msg.get("cited_by_count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.25)

    kroupa = imf_moments(1.3, 2.3)
    bottom_heavy = imf_moments(2.3, 3.0)
    top_heavy = imf_moments(1.3, 1.7)

    mj_mw = jeans_mass_msun(10.0, 1.0e4)
    mj_starburst = jeans_mass_msun(50.0, 1.0e6)
    mj_pop3 = jeans_mass_msun(300.0, 1.0e4, mu=1.22)

    results = {
        "problem_id": "ASTR-10023",
        "catalog_audit": {
            "title": a23["title"],
            "statement_has_raw_wikitext_bug": "{{cite" in a23["statement"],
            "subfield": a23["subfield"],
            "scinet_subfield_id": a23["scinet_subfield_id"],
            "subfield_misclassified": a23["subfield"] != "Astrophysics & Cosmology",
            "verification_tier": a23["verification"]["tier"],
            "verification_adapter": a23["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "imf_and_jeans_calculations": {
            "kroupa_2001_canonical": kroupa,
            "bottom_heavy_alpha3_0": bottom_heavy,
            "top_heavy_alpha1_7": top_heavy,
            "top_to_bottom_heavy_sn_number_ratio": round(
                top_heavy["massive_ge8_number_pct"] / bottom_heavy["massive_ge8_number_pct"], 1
            ),
            "jeans_mass_mw_10k_1e4cm3_msun": mj_mw,
            "jeans_mass_starburst_50k_1e6cm3_msun": mj_starburst,
            "jeans_mass_pop3_300k_1e4cm3_msun": mj_pop3,
            "pop3_to_mw_jeans_mass_ratio": round(mj_pop3 / mj_mw, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
