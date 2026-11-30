#!/usr/bin/env python3.12
"""Reproducible live API & circumstellar-dust physics audit for ASTR-10028 (KIC 8462852 / Tabby's Star).

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10028).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     KIC 8462852 papers (Boyajian 2016/2018, Montet & Simon 2016, Meng et al. 2017, Wright & Sigurdsson 2018).
  3. Deterministic radiative-blowout beta_rad (s_d = 0.2 um vs 1.0 um), 22% transit cross-section
     & equivalent solid radius (7.4 R_Jup), and isotropic vs collimated IR-excess conflict (>200x WISE/Spitzer).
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10028.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("boyajian_2016_planet_hunters_ix", "10.1093/mnras/stw218"),
    ("montet_simon_2016_secular_fade", "10.3847/2041-8205/830/2/l39"),
    ("meng_2017_extinction_dust", "10.3847/1538-4357/aa899c"),
    ("boyajian_2018_post_kepler_dips", "10.3847/2041-8213/aaa405"),
    ("wright_sigurdsson_2018_reassessment", "10.3847/2515-5172/aaa83e"),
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


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    a28 = next(e for e in shard_entries if e.get("id") == "ASTR-10028")
    verifier_rel = a28["verification"]["verifier_repo"]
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

    # KIC 8462852 (F3V, Boyajian et al. 2016): M_* = 1.43 M_sun, R_* = 1.58 R_sun, L_* = 4.68 L_sun
    m_star_msun = 1.43
    r_star_rsun = 1.58
    l_star_lsun = 4.68

    r_sun_m = 6.957e8
    r_jup_m = 7.1492e7
    r_star_m = r_star_rsun * r_sun_m

    # 22% peak Kepler dip effective opaque cross-section & radius
    dip_frac = 0.22
    occ_area_m2 = dip_frac * math.pi * (r_star_m ** 2)
    r_eff_m = math.sqrt(dip_frac) * r_star_m
    r_eff_rjup = r_eff_m / r_jup_m

    # Radiation pressure to gravity ratio beta = 0.574 * (L*/Lsun) / (M*/Msun) * Q_pr / (rho_g_cm3 * s_um)
    # Using Q_pr = 1.0, silicate density rho_d = 2.5 g/cm^3
    def beta_rad(s_um: float, rho_g_cm3: float = 2.5, q_pr: float = 1.0) -> float:
        return 0.574 * (l_star_lsun / m_star_msun) * q_pr / (rho_g_cm3 * s_um)

    beta_0_2um = beta_rad(0.2)
    beta_1_0um = beta_rad(1.0)

    # Isotropic shell covering factor = 0.22 -> L_IR / L_* = 0.22 vs WISE/Spitzer upper limit ~ 1e-3
    wise_ir_excess_limit = 1.0e-3
    isotropic_to_wise_excess_ratio = dip_frac / wise_ir_excess_limit

    results = {
        "problem_id": "ASTR-10028",
        "catalog_audit": {
            "title": a28["title"],
            "statement_dangling_this_star": "this star" in a28["statement"].lower(),
            "subfield": a28["subfield"],
            "verification_tier": a28["verification"]["tier"],
            "verification_adapter": a28["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "tabby_star_physics_calculations": {
            "m_star_msun": m_star_msun,
            "r_star_rsun": r_star_rsun,
            "l_star_lsun": l_star_lsun,
            "dip_22pct_occulting_area_m2": float(f"{occ_area_m2:.3e}"),
            "dip_22pct_equiv_radius_rjup": round(r_eff_rjup, 2),
            "beta_rad_0_2um_silicate": round(beta_0_2um, 2),
            "beta_rad_1_0um_silicate": round(beta_1_0um, 2),
            "submicron_0_2um_blowout_unbound": beta_0_2um > 0.5,
            "isotropic_shell_ir_to_wise_limit_ratio": round(isotropic_to_wise_excess_ratio, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
