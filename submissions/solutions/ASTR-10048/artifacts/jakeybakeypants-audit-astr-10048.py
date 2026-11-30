#!/usr/bin/env python3.12
"""Zero-dependency spec-audit script for ASTR-10048 (z > 6-7 10^10 M_sun quasars).

Checks:
1. Catalog inspection in web/data/shards/physical-sciences.json:
   - Detects HTML superscript flattening ("1010 solar masses" vs 10^10 M_sun,
     a 9,900,990.1x mass error), sibling overlap (ASTR-10047/10045/10039),
     and missing verifiers/pending/astr-10048.
2. Live Crossref DOI verification for J0100+2802 (Wu+15, Eilers+23 EIGER III),
   ULAS J1120+0641 (Mortlock+11), J0313-1806 (Wang+21), and Inayoshi+20 ARAA.
3. Exact Planck 2018 flat LambdaCDM cosmic ages, literal-1010 vs 10^10 M_sun
   Salpeter e-folding contrast, virial-mass +/-0.4 dex scatter range, and
   cosmic baryon-fraction host-halo floor.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
CATALOG_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().parent / "jakeybakeypants-audit-results-astr-10048.json"

# IAU / CODATA physical constants (CGS)
G_CGS = 6.67430e-8
M_SUN_G = 1.98847e33
M_P_G = 1.67262192369e-24
SIGMA_T_CM2 = 6.6524587321e-25
C_CGS = 2.99792458e10
SEC_PER_MYR = 1.0e6 * 365.25 * 86400.0

# Planck 2018 flat LambdaCDM baseline
H0_KM_S_MPC = 67.4
OMEGA_M = 0.315
OMEGA_B = 0.0493
OMEGA_L = 0.685
MPC_IN_KM = 3.085677581491367e19
H0_PER_SEC = H0_KM_S_MPC / MPC_IN_KM

BENCHMARK_DOIS = [
    "10.1038/nature14241",              # Wu et al. (2015) SDSS J0100+2802 (1.2e10 M_sun, z=6.30)
    "10.3847/1538-4357/acd776",         # Eilers et al. (2023) EIGER III JWST/NIRCam J0100+2802
    "10.1038/nature10159",              # Mortlock et al. (2011) ULAS J1120+0641 (z=7.085)
    "10.3847/2041-8213/abd8c6",         # Wang et al. (2021) J0313-1806 (z=7.642)
    "10.1146/annurev-astro-120419-014455",  # Inayoshi, Visbal & Haiman (2020) ARAA review
]


def cosmic_age_myr(z: float, steps: int = 10000) -> float:
    """Compute flat-LambdaCDM cosmic age at redshift z via Simpson's rule."""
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
    return (total * h / 3.0) / H0_PER_SEC / SEC_PER_MYR


def salpeter_time_myr(epsilon: float) -> float:
    """Return Salpeter e-folding time t_Sal = (eps/(1-eps)) * (sigma_T*c)/(4*pi*G*m_p) in Myr."""
    t_edd_sec = (SIGMA_T_CM2 * C_CGS) / (4.0 * math.pi * G_CGS * M_P_G)
    return (epsilon / (1.0 - epsilon)) * (t_edd_sec / SEC_PER_MYR)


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
                msg = json.loads(resp.read().decode("utf-8"))["message"]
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
    """Inspect ASTR-10048 and sibling entries in physical-sciences.json."""
    with open(CATALOG_PATH, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    probs = data if isinstance(data, list) else data.get("problems", [])
    by_id = {p.get("id"): p for p in probs if p.get("id")}
    target = by_id["ASTR-10048"]
    stmt = str(target.get("statement", ""))
    verifier_rel = (target.get("verification") or {}).get("verifier_repo", "")
    verifier_exists = (REPO_ROOT / verifier_rel).exists() if verifier_rel else False
    return {
        "target_id": "ASTR-10048",
        "title": target.get("title"),
        "statement": stmt,
        "contains_flattened_1010": "1010 solar masses" in stmt,
        "flattened_mass_ratio": round(1.0e10 / 1010.0, 2),
        "verification": target.get("verification"),
        "verifier_repo_exists": verifier_exists,
        "sibling_ids": [pid for pid in ("ASTR-10039", "ASTR-10045", "ASTR-10047", "ASTR-10048") if pid in by_id],
    }


def main() -> None:
    catalog_info = inspect_catalog()
    crossref_records = []
    for doi in BENCHMARK_DOIS:
        crossref_records.append(fetch_crossref(doi))
        time.sleep(0.25)

    t_z20 = cosmic_age_myr(20.0)
    t_z6 = cosmic_age_myr(6.0)
    t_z63 = cosmic_age_myr(6.30)
    t_z7 = cosmic_age_myr(7.0)
    t_z7642 = cosmic_age_myr(7.642)

    t_sal_0057 = salpeter_time_myr(0.057)
    t_sal_010 = salpeter_time_myr(0.10)
    t_sal_030 = salpeter_time_myr(0.30)

    # Compare literal "1010 M_sun" vs intended 10^10 M_sun from 100 M_sun Pop III seed
    m_seed_light = 100.0
    m_seed_heavy = 1.0e5
    n_e_literal_1010 = math.log(1010.0 / m_seed_light)
    n_e_intended_1e10 = math.log(1.0e10 / m_seed_light)
    n_e_heavy_1e10 = math.log(1.0e10 / m_seed_heavy)

    t_grow_literal_1010_eps010 = n_e_literal_1010 * t_sal_010
    t_grow_intended_1e10_eps010 = n_e_intended_1e10 * t_sal_010
    t_grow_heavy_1e10_eps010 = n_e_heavy_1e10 * t_sal_010

    dt_z7_from_z20 = t_z7 - t_z20
    dt_z63_from_z20 = t_z63 - t_z20

    # Single-epoch virial mass uncertainty (+/-0.4 dex around 1.2e10 M_sun)
    m_j0100 = 1.2e10
    virial_low = m_j0100 * (10.0 ** (-0.4))
    virial_high = m_j0100 * (10.0 ** 0.4)

    # Cosmic baryon fraction floor for host dark matter halo
    f_b = OMEGA_B / OMEGA_M
    halo_floor_10pct_baryon_to_bh = m_j0100 / (0.10 * f_b)
    halo_floor_1pct_baryon_to_bh = m_j0100 / (0.01 * f_b)

    results = {
        "problem_id": "ASTR-10048",
        "catalog": catalog_info,
        "cosmology": {
            "model": "Planck 2018 flat LambdaCDM",
            "H0_km_s_Mpc": H0_KM_S_MPC,
            "Omega_m": OMEGA_M,
            "Omega_b": OMEGA_B,
            "cosmic_baryon_fraction": round(f_b, 4),
            "t_z20_myr": round(t_z20, 2),
            "t_z6_myr": round(t_z6, 2),
            "t_z6_30_myr": round(t_z63, 2),
            "t_z7_myr": round(t_z7, 2),
            "t_z7_642_myr": round(t_z7642, 2),
        },
        "superscript_bug_contrast": {
            "salpeter_eps010_myr": round(t_sal_010, 2),
            "salpeter_eps0057_myr": round(t_sal_0057, 2),
            "salpeter_eps030_myr": round(t_sal_030, 2),
            "eps030_over_eps0057_ratio": round(t_sal_030 / t_sal_0057, 2),
            "literal_1010_efolds_from_100": round(n_e_literal_1010, 3),
            "literal_1010_t_grow_myr": round(t_grow_literal_1010_eps010, 2),
            "literal_1010_duty_at_z7_from_z20": round(t_grow_literal_1010_eps010 / dt_z7_from_z20, 3),
            "intended_1e10_efolds_from_100": round(n_e_intended_1e10, 3),
            "intended_1e10_t_grow_myr": round(t_grow_intended_1e10_eps010, 2),
            "intended_1e10_duty_at_z7_from_z20": round(t_grow_intended_1e10_eps010 / dt_z7_from_z20, 3),
            "intended_1e10_duty_at_z63_from_z20": round(t_grow_intended_1e10_eps010 / dt_z63_from_z20, 3),
            "heavy_1e5_to_1e10_efolds": round(n_e_heavy_1e10, 3),
            "heavy_1e5_to_1e10_t_grow_myr": round(t_grow_heavy_1e10_eps010, 2),
        },
        "virial_and_halo_bounds_j0100": {
            "nominal_m_bh_msun": m_j0100,
            "virial_minus_0.4dex_msun": float(f"{virial_low:.3e}"),
            "virial_plus_0.4dex_msun": float(f"{virial_high:.3e}"),
            "virial_mass_span_factor": round(virial_high / virial_low, 2),
            "m_halo_10pct_baryon_conv_msun": float(f"{halo_floor_10pct_baryon_to_bh:.3e}"),
            "m_halo_1pct_baryon_conv_msun": float(f"{halo_floor_1pct_baryon_to_bh:.3e}"),
        },
        "crossref_verification": crossref_records,
    }

    with open(OUT_PATH, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)
        fh.write("\n")

    print(f"Literal statement bug: contains_1010={catalog_info['contains_flattened_1010']}, factor={catalog_info['flattened_mass_ratio']}x, verifier_exists={catalog_info['verifier_repo_exists']}")
    print(f"Ages (Myr): t(20)={t_z20:.2f}, t(7.642)={t_z7642:.2f}, t(7)={t_z7:.2f}, t(6.30)={t_z63:.2f}, t(6)={t_z6:.2f}")
    print(f"Salpeter (Myr): eps=0.057 -> {t_sal_0057:.2f}, eps=0.10 -> {t_sal_010:.2f}, eps=0.30 -> {t_sal_030:.2f} (span {t_sal_030/t_sal_0057:.2f}x)")
    print(f"Literal 1010 Msun vs 1e10 Msun from 100 Msun (eps=0.10): {t_grow_literal_1010_eps010:.2f} Myr (duty z=7: {t_grow_literal_1010_eps010/dt_z7_from_z20:.3f}) vs {t_grow_intended_1e10_eps010:.2f} Myr (duty z=7: {t_grow_intended_1e10_eps010/dt_z7_from_z20:.3f})")
    print(f"J0100 +/-0.4 dex virial range: {virial_low:.2e} - {virial_high:.2e} Msun | Halo floors (10%/1% baryon->BH): {halo_floor_10pct_baryon_to_bh:.2e} / {halo_floor_1pct_baryon_to_bh:.2e} Msun")
    for rec in crossref_records:
        print(f"  Crossref {rec['doi']}: status={rec['status']}, cites={rec.get('is_referenced_by_count')}, title={rec.get('title')}")
    print(f"Saved -> {OUT_PATH}")


if __name__ == "__main__":
    main()
