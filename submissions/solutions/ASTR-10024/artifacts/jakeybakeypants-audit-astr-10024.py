#!/usr/bin/env python3.12
"""Reproducible live API & core-collapse supernova energy-budget audit for ASTR-10024.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10024).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     supernova explosion-mechanism & progenitor papers (CCSNe + Type Ia).
  3. Deterministic gravitational binding energy (1.4 M_sun -> 12 km NS), Fe-56 photodissociation
     shock energy sink (~8.8 MeV/nucleon), neutrino-heating coupling efficiency (~1%), and
     Chandrasekhar vs core-collapse nuclear energy budget comparison.
"""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10024.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("janka_2001_shock_revival", "10.1051/0004-6361:20010012"),
    ("smartt_2009_ccsn_progenitors", "10.1146/annurev-astro-082708-101737"),
    ("janka_2012_explosion_mechanisms", "10.1146/annurev-nucl-102711-094901"),
    ("maoz_2014_type_ia_progenitors", "10.1146/annurev-astro-082812-141031"),
    ("vartanyan_2022_neutrino_character", "10.1093/mnras/stac2691"),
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
    a24 = next(e for e in shard_entries if e.get("id") == "ASTR-10024")
    verifier_rel = a24["verification"]["verifier_repo"]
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

    # Deterministic supernova energy budgets (cgs units)
    g_cgs = 6.67430e-8
    m_sun_g = 1.98847e33
    m_ns_g = 1.4 * m_sun_g
    r_ns_cm = 12.0e5  # 12 km cold neutron star
    r_pns_cm = 30.0e5  # 30 km proto-neutron star at shock revival

    e_bind_ns_erg = 0.6 * g_cgs * (m_ns_g ** 2) / r_ns_cm
    e_bind_pns_erg = 0.6 * g_cgs * (m_ns_g ** 2) / r_pns_cm

    # Iron photodissociation sink: ~8.8 MeV per nucleon = 8.49e18 erg/g -> ~1.69e51 erg per 0.1 M_sun
    e_dissoc_per_g = 8.49e18
    e_dissoc_0_1_msun_erg = 0.1 * m_sun_g * e_dissoc_per_g
    e_dissoc_0_5_msun_erg = 0.5 * m_sun_g * e_dissoc_per_g

    # Canonical 1 Bethe kinetic explosion vs neutrino reservoir
    e_kin_canonical_erg = 1.0e51
    neutrino_coupling_pct = 100.0 * e_kin_canonical_erg / e_bind_ns_erg

    # Type Ia thermonuclear C/O -> Ni-56 energy release (~1.2e51 erg/M_sun for 1.0 M_sun burned, no implosion)
    e_type_ia_nuclear_erg = 1.2e51

    results = {
        "problem_id": "ASTR-10024",
        "catalog_audit": {
            "title": a24["title"],
            "subfield": a24["subfield"],
            "verification_tier": a24["verification"]["tier"],
            "verification_adapter": a24["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "conflates_type_ia_and_ccsn": True,
            "compound_two_part_question": True,
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "supernova_energy_calculations": {
            "ns_1_4msun_12km_binding_erg": float(f"{e_bind_ns_erg:.3e}"),
            "pns_1_4msun_30km_binding_erg": float(f"{e_bind_pns_erg:.3e}"),
            "fe_photodissoc_0_1msun_erg": float(f"{e_dissoc_0_1_msun_erg:.3e}"),
            "fe_photodissoc_0_5msun_erg": float(f"{e_dissoc_0_5_msun_erg:.3e}"),
            "canonical_1bethe_erg": e_kin_canonical_erg,
            "required_neutrino_coupling_pct": round(neutrino_coupling_pct, 3),
            "type_ia_thermonuclear_1msun_co_erg": float(f"{e_type_ia_nuclear_erg:.3e}"),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
