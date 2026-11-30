#!/usr/bin/env python3
"""Live specification audit script for CHEM-10006 (solar water splitting / photon-to-chemical conversion).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for seminal PEC / photocatalytic / PV-EC water-splitting benchmarks.
  2. PubChem PUG REST API for core reactants/catalyst species (H2O, H2, O2, TiO2).
  3. Deterministic Planck solar spectrum (T_sun = 5778 K) thermodynamic STH upper-bound calculator.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

# Physical constants (CODATA 2022)
H_PLANCK = 6.62607015e-34      # J*s
C_LIGHT = 2.99792458e8         # m/s
KB = 1.380649e-23              # J/K
E_CHARGE = 1.602176634e-19     # J/eV
T_SUN = 5778.0                 # K (effective solar photosphere temperature)
E_REV_H2O_V = 1.229            # Reversible water-splitting potential at 298.15 K (V)

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_crossref() -> list[dict]:
    dois = [
        "10.1038/238037a0",      # Fujishima & Honda 1972 Nature (TiO2 PEC)
        "10.1038/s41586-020-2278-9",  # Takata et al. 2020 Nature (Al:SrTiO3 ~96% UV IQE)
        "10.1038/ncomms13237",   # Jia et al. 2016 Nat. Commun. (>30% STH PV-EC)
    ]
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        msg = fetch_json(url)["message"]
        results.append({
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "container": (msg.get("container-title") or [""])[0],
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "is_referenced_by_count": msg.get("is-referenced-by-count"),
            "status": "resolved",
        })

    q_url = (
        "https://api.crossref.org/works?query="
        + urllib.parse.quote("solar water splitting solar-to-hydrogen efficiency STH technoeconomic")
        + "&rows=3&select=DOI,title,issued,is-referenced-by-count,container-title"
    )
    for item in fetch_json(q_url)["message"]["items"]:
        results.append({
            "doi": item.get("DOI"),
            "title": (item.get("title") or [""])[0],
            "container": (item.get("container-title") or [""])[0],
            "year": (item.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "is_referenced_by_count": item.get("is-referenced-by-count"),
            "status": "search_hit",
        })
    return results


def audit_pubchem_species() -> list[dict]:
    cids = [
        ("H2O", 962),
        ("H2", 783),
        ("O2", 977),
        ("TiO2", 26042),
    ]
    props = "MolecularFormula,MolecularWeight,CanonicalSMILES"
    out = []
    for label, cid in cids:
        url = f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/{cid}/property/{props}/JSON"
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        out.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "molecular_weight": float(data["MolecularWeight"]),
        })
    return out


def planck_photon_flux_and_power(e_min_ev: float, e_max_ev: float = 6.0, n_steps: int = 4000) -> tuple[float, float]:
    """Integrate relative solar photon flux N_ph(E >= E_min) and total incident solar power P_in (normalized)."""
    # Compute total power integral from 0.05 eV to 8.0 eV
    def integrate(lo_ev: float, hi_ev: float, steps: int) -> tuple[float, float]:
        de = (hi_ev - lo_ev) / steps
        flux_sum = 0.0
        power_sum = 0.0
        for i in range(steps):
            e_ev = lo_ev + (i + 0.5) * de
            e_j = e_ev * E_CHARGE
            x = e_j / (KB * T_SUN)
            if x > 700.0:
                continue
            # Planck photon spectral radiance proportional to E^2 / (exp(E/kT) - 1)
            b_ph = (e_ev * e_ev) / math.expm1(x)
            flux_sum += b_ph * de
            power_sum += b_ph * e_ev * de
        return flux_sum, power_sum

    _, total_power = integrate(0.05, 8.0, 8000)
    above_flux, _ = integrate(e_min_ev, e_max_ev, n_steps)
    return above_flux, total_power


def compute_sth_thermodynamic_limits() -> dict:
    """Compute Shockley-Queisser-style photon-flux upper limits on STH efficiency (5778 K solar spectrum)."""
    _, total_power = planck_photon_flux_and_power(0.05)

    # Single-absorber photocatalysts (assuming ideal IQE=1, thermodynamic 1.229 V stored per H2/2)
    single_absorbers = [
        ("SrTiO3_or_anatase_TiO2", 3.20),
        ("BiVO4_or_WO3_limit", 2.40),
        ("ideal_single_gap_with_0.5V_loss", 1.73),
        ("theoretical_bandgap_floor_zero_loss", 1.23),
    ]
    single_out = []
    for name, eg_ev in single_absorbers:
        flux_above, _ = planck_photon_flux_and_power(eg_ev)
        # Maximum stored chemical energy = 1.229 eV * flux_above / total_power
        sth_pct = 100.0 * (E_REV_H2O_V * flux_above) / total_power
        single_out.append({
            "system": name,
            "bandgap_eV": eg_ev,
            "cutoff_wavelength_nm": round(1239.84198 / eg_ev, 1),
            "ideal_max_STH_pct": round(sth_pct, 2),
        })

    # Dual-absorber (Z-scheme / tandem): 2 photons required per electron (4 photons per H2? No: 2 electrons per H2 -> 2 pairs of photons: flux limited by min(N_top, N_bot - N_top))
    # Top absorber absorbs E >= E_g1, bottom absorber absorbs E_g2 <= E < E_g1; current matched -> min(N(E>=E_g1), N(E_g2<=E<E_g1))
    tandem_configs = [
        ("tandem_1.75eV_plus_1.12eV_Si", 1.75, 1.12),
        ("tandem_1.60eV_plus_0.95eV", 1.60, 0.95),
    ]
    tandem_out = []
    for name, eg1, eg2 in tandem_configs:
        flux1, _ = planck_photon_flux_and_power(eg1)
        flux2_total, _ = planck_photon_flux_and_power(eg2)
        flux2_only = max(0.0, flux2_total - flux1)
        matched_flux = min(flux1, flux2_only)
        sth_pct = 100.0 * (E_REV_H2O_V * matched_flux) / total_power
        tandem_out.append({
            "system": name,
            "top_bandgap_eV": eg1,
            "bottom_bandgap_eV": eg2,
            "ideal_max_STH_pct": round(sth_pct, 2),
        })

    return {
        "solar_blackbody_K": T_SUN,
        "reversible_water_splitting_V": E_REV_H2O_V,
        "single_absorber_limits": single_out,
        "dual_absorber_tandem_limits": tandem_out,
    }


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_species = audit_pubchem_species()
    sth_limits = compute_sth_thermodynamic_limits()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(pubchem_species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10006",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_species": pubchem_species,
        "sth_thermodynamic_audit": sth_limits,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10006-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
