#!/usr/bin/env python3.12
"""Zero-dependency spec-audit script for ASTR-10047 (high-redshift quasars).

Checks:
1. Local catalog integrity in web/data/shards/physical-sciences.json (colon-truncated
   header statement, sibling fragmentation across ASTR-10048/ASTR-10045/ASTR-10039,
   missing verifiers/pending/astr-10047).
2. Live Crossref DOI verification for benchmark z > 6 quasars & review literature.
3. Exact flat LambdaCDM (Planck 2018) cosmic ages, Eddington luminosities, Salpeter
   growth e-foldings from light (10^2 M_sun) vs heavy (10^5 M_sun) seeds, and
   radiative-efficiency / episodic proximity-zone duty-cycle degeneracies.
"""

from __future__ import annotations

import json
import math
import os
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
CATALOG_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().parent / "jakeybakeypants-audit-results-astr-10047.json"

# IAU / CODATA physical constants (CGS)
G_CGS = 6.67430e-8
M_SUN_G = 1.98847e33
L_SUN_ERG_S = 3.828e33
M_P_G = 1.67262192369e-24
SIGMA_T_CM2 = 6.6524587321e-25
C_CGS = 2.99792458e10
SEC_PER_MYR = 1.0e6 * 365.25 * 86400.0

# Planck 2018 flat LambdaCDM baseline
H0_KM_S_MPC = 67.4
OMEGA_M = 0.315
OMEGA_L = 0.685
MPC_IN_KM = 3.085677581491367e19
H0_PER_SEC = H0_KM_S_MPC / MPC_IN_KM

BENCHMARK_DOIS = [
    "10.1038/nature10159",   # Mortlock et al. (2011) ULAS J1120+0641 (z=7.085, 2.0e9 M_sun)
    "10.1038/nature14241",   # Wu et al. (2015) SDSS J0100+2802 (z=6.30, 1.2e10 M_sun)
    "10.1038/nature25180",   # Banados et al. (2018) ULAS J1342+0928 (z=7.54, 8.0e8 M_sun)
    "10.3847/2041-8213/abd8c6",  # Wang et al. (2021) J0313-1806 (z=7.642, 1.6e9 M_sun)
    "10.1146/annurev-astro-052920-102455",  # Fan, Banados & Simcoe (2023) ARAA review
]

QUASAR_BENCHMARKS = [
    {"name": "SDSS J0100+2802", "z": 6.30, "m_bh_msun": 1.2e10, "doi": "10.1038/nature14241"},
    {"name": "ULAS J1120+0641", "z": 7.085, "m_bh_msun": 2.0e9, "doi": "10.1038/nature10159"},
    {"name": "ULAS J1342+0928", "z": 7.54, "m_bh_msun": 8.0e8, "doi": "10.1038/nature25180"},
    {"name": "J0313-1806", "z": 7.642, "m_bh_msun": 1.6e9, "doi": "10.3847/2041-8213/abd8c6"},
]


def cosmic_age_myr(z: float, steps: int = 10000) -> float:
    """Compute exact flat-LambdaCDM cosmic age at redshift z via Simpson's rule."""
    a_max = 1.0 / (1.0 + z)
    h = a_max / steps

    def integrand(a: float) -> float:
        if a <= 0.0:
            return 0.0
        return 1.0 / (a * math.sqrt(OMEGA_M * a ** (-3.0) + OMEGA_L))

    total = integrand(0.0) + integrand(a_max)
    for i in range(1, steps):
        coeff = 4.0 if i % 2 == 1 else 2.0
        total += coeff * integrand(i * h)
    integral = total * h / 3.0
    t_sec = integral / H0_PER_SEC
    return t_sec / SEC_PER_MYR


def salpeter_time_myr(epsilon: float) -> float:
    """Return Salpeter e-folding time t_Sal = (eps/(1-eps)) * (sigma_T*c)/(4*pi*G*m_p) in Myr."""
    t_edd_sec = (SIGMA_T_CM2 * C_CGS) / (4.0 * math.pi * G_CGS * M_P_G)
    return (epsilon / (1.0 - epsilon)) * (t_edd_sec / SEC_PER_MYR)


def eddington_luminosity(m_bh_msun: float) -> tuple[float, float]:
    """Return (L_Edd in erg/s, L_Edd in L_sun)."""
    l_erg_s = (4.0 * math.pi * G_CGS * (m_bh_msun * M_SUN_G) * M_P_G * C_CGS) / SIGMA_T_CM2
    return l_erg_s, l_erg_s / L_SUN_ERG_S


def fetch_crossref(doi: str) -> dict:
    """Fetch DOI metadata from Crossref REST API with polite retry."""
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
                msg = payload["message"]
                titles = msg.get("title") or [""]
                authors = msg.get("author") or []
                first_author = authors[0].get("family", "") if authors else ""
                issued = (msg.get("issued") or {}).get("date-parts") or [[None]]
                year = issued[0][0] if issued and issued[0] else None
                return {
                    "doi": doi,
                    "status": "ok",
                    "title": titles[0],
                    "first_author": first_author,
                    "year": year,
                    "container": (msg.get("container-title") or [""])[0],
                    "is_referenced_by_count": msg.get("is-referenced-by-count"),
                }
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 500, 502, 503, 504) and attempt < 3:
                time.sleep(1.0 * (attempt + 1))
                continue
            return {"doi": doi, "status": f"http_{exc.code}"}
        except Exception as exc:
            if attempt < 3:
                time.sleep(1.0)
                continue
            return {"doi": doi, "status": f"error:{exc}"}
    return {"doi": doi, "status": "failed"}


def inspect_catalog() -> dict:
    """Inspect ASTR-10047 and its sibling entries in physical-sciences.json."""
    with open(CATALOG_PATH, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    probs = data if isinstance(data, list) else data.get("problems", [])
    by_id = {p.get("id"): p for p in probs if p.get("id")}
    target = by_id["ASTR-10047"]
    verifier_rel = (target.get("verification") or {}).get("verifier_repo", "")
    verifier_exists = (REPO_ROOT / verifier_rel).exists() if verifier_rel else False
    siblings = {
        pid: {
            "title": by_id[pid].get("title"),
            "statement": by_id[pid].get("statement"),
        }
        for pid in ("ASTR-10039", "ASTR-10045", "ASTR-10047", "ASTR-10048")
        if pid in by_id
    }
    return {
        "target_id": "ASTR-10047",
        "title": target.get("title"),
        "statement": target.get("statement"),
        "statement_ends_with_colon": str(target.get("statement", "")).rstrip().endswith(":"),
        "statement_has_question_mark": "?" in str(target.get("statement", "")),
        "statement_word_count": len(str(target.get("statement", "")).split()),
        "verification": target.get("verification"),
        "verifier_repo_exists": verifier_exists,
        "siblings": siblings,
    }


def main() -> None:
    catalog_info = inspect_catalog()

    crossref_records = []
    for doi in BENCHMARK_DOIS:
        crossref_records.append(fetch_crossref(doi))
        time.sleep(0.25)

    t_z20 = cosmic_age_myr(20.0)
    t_z30 = cosmic_age_myr(30.0)
    t_sal_010 = salpeter_time_myr(0.10)
    t_sal_0057 = salpeter_time_myr(0.057)
    t_sal_030 = salpeter_time_myr(0.30)

    quasar_calcs = []
    for q in QUASAR_BENCHMARKS:
        t_q = cosmic_age_myr(q["z"])
        dt_from_z20 = t_q - t_z20
        dt_from_z30 = t_q - t_z30
        l_erg, l_sun = eddington_luminosity(q["m_bh_msun"])
        n_e_light = math.log(q["m_bh_msun"] / 100.0)
        n_e_heavy = math.log(q["m_bh_msun"] / 1.0e5)
        t_grow_light_010 = n_e_light * t_sal_010
        t_grow_heavy_010 = n_e_heavy * t_sal_010
        t_grow_light_030 = n_e_light * t_sal_030
        t_grow_heavy_030 = n_e_heavy * t_sal_030
        quasar_calcs.append({
            "name": q["name"],
            "z": q["z"],
            "m_bh_msun": q["m_bh_msun"],
            "doi": q["doi"],
            "cosmic_age_myr": round(t_q, 2),
            "dt_since_z20_myr": round(dt_from_z20, 2),
            "dt_since_z30_myr": round(dt_from_z30, 2),
            "l_edd_erg_s": float(f"{l_erg:.4e}"),
            "l_edd_lsun": float(f"{l_sun:.4e}"),
            "e_folds_from_100_msun": round(n_e_light, 3),
            "e_folds_from_1e5_msun": round(n_e_heavy, 3),
            "t_grow_light_eps010_myr": round(t_grow_light_010, 2),
            "t_grow_heavy_eps010_myr": round(t_grow_heavy_010, 2),
            "t_grow_light_eps030_myr": round(t_grow_light_030, 2),
            "t_grow_heavy_eps030_myr": round(t_grow_heavy_030, 2),
            "min_mean_edd_ratio_light_z20_eps010": round(t_grow_light_010 / dt_from_z20, 3),
            "min_mean_edd_ratio_heavy_z20_eps010": round(t_grow_heavy_010 / dt_from_z20, 3),
            "min_mean_edd_ratio_light_z20_eps030": round(t_grow_light_030 / dt_from_z20, 3),
            "min_mean_edd_ratio_heavy_z20_eps030": round(t_grow_heavy_030 / dt_from_z20, 3),
        })

    results = {
        "problem_id": "ASTR-10047",
        "catalog": catalog_info,
        "cosmology": {
            "model": "Planck 2018 flat LambdaCDM",
            "H0_km_s_Mpc": H0_KM_S_MPC,
            "Omega_m": OMEGA_M,
            "Omega_L": OMEGA_L,
            "t_z20_myr": round(t_z20, 2),
            "t_z30_myr": round(t_z30, 2),
        },
        "accretion_physics": {
            "salpeter_time_eps_0.057_myr": round(t_sal_0057, 2),
            "salpeter_time_eps_0.100_myr": round(t_sal_010, 2),
            "salpeter_time_eps_0.300_myr": round(t_sal_030, 2),
            "eps030_to_eps010_timescale_ratio": round(t_sal_030 / t_sal_010, 3),
        },
        "quasar_benchmarks": quasar_calcs,
        "crossref_verification": crossref_records,
    }

    with open(OUT_PATH, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)
        fh.write("\n")

    print(f"Catalog statement: {catalog_info['statement']!r} | colon_end={catalog_info['statement_ends_with_colon']} | verifier_exists={catalog_info['verifier_repo_exists']}")
    print(f"Cosmology (Planck18): t(z=20)={results['cosmology']['t_z20_myr']} Myr, t(z=30)={results['cosmology']['t_z30_myr']} Myr")
    print(f"Salpeter times: eps=0.057 -> {results['accretion_physics']['salpeter_time_eps_0.057_myr']} Myr | eps=0.10 -> {results['accretion_physics']['salpeter_time_eps_0.100_myr']} Myr | eps=0.30 -> {results['accretion_physics']['salpeter_time_eps_0.300_myr']} Myr")
    for q in quasar_calcs:
        print(
            f"  {q['name']} (z={q['z']}, M={q['m_bh_msun']:.1e} Msun): "
            f"t_U={q['cosmic_age_myr']} Myr, L_Edd={q['l_edd_erg_s']:.3e} erg/s, "
            f"light(eps=0.10)={q['t_grow_light_eps010_myr']} Myr (f_Edd>={q['min_mean_edd_ratio_light_z20_eps010']}), "
            f"heavy(eps=0.10)={q['t_grow_heavy_eps010_myr']} Myr (f_Edd>={q['min_mean_edd_ratio_heavy_z20_eps010']}), "
            f"heavy(eps=0.30)={q['t_grow_heavy_eps030_myr']} Myr (f_Edd>={q['min_mean_edd_ratio_heavy_z20_eps030']})"
        )
    for rec in crossref_records:
        print(f"  Crossref {rec['doi']}: status={rec['status']}, cites={rec.get('is_referenced_by_count')}, title={rec.get('title')}")
    print(f"Saved results -> {OUT_PATH}")


if __name__ == "__main__":
    main()
