#!/usr/bin/env python3
"""Live metadata and Cepheid distance-scale loophole audit for PHYS-20108.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries OpenAlex (W1669110362) and Crossref (title search) live to verify
   publication metadata, missing DOI, truncated abstract, and pre-Gaia era.
2. Runs a deterministic physical sensitivity audit quantifying:
   - Uncorrected PLZ metallicity bias (Delta[Fe/H] = +0.40 dex, gamma = -0.22 mag/dex)
   - Optical V-band extinction bias vs reddening-free Wesenheit W_VI
   - Pulsation-vs-evolution Cepheid mass discrepancy (10-20% mass deficit)
"""
from __future__ import annotations

import json
import math
import pathlib
import urllib.parse
import urllib.request

OPENALEX_ID = "W1669110362"
OPENALEX_URL = f"https://api.openalex.org/works/{OPENALEX_ID}"
CROSSREF_SEARCH_URL = (
    "https://api.crossref.org/works?"
    + urllib.parse.urlencode({
        "query.title": "Classical cepheids: open problems and perspectives",
        "rows": "3",
    })
)
USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def run_cepheid_loophole_audit() -> dict:
    # 1. Metallicity term gamma * Delta[Fe/H] in Period-Luminosity-Metallicity (PLZ)
    # Typical LMC ([Fe/H] = -0.35) to SN Ia host ([Fe/H] = +0.05) => delta_feh = +0.40 dex
    delta_feh = 0.40
    plz_cases = []
    for gamma in (-0.15, -0.22, -0.30):
        # M = a + b*logP + gamma*[Fe/H]; ignoring negative gamma makes target appear
        # brighter (more negative M) -> underestimated mu -> overestimated H0
        delta_mu = abs(gamma) * delta_feh
        dist_frac_err = 1.0 - 10.0 ** (-0.2 * delta_mu)
        h0_frac_bias = 10.0 ** (0.2 * delta_mu) - 1.0
        plz_cases.append({
            "gamma_mag_per_dex": gamma,
            "delta_feh_dex": delta_feh,
            "magnitude_bias_mag": round(delta_mu, 4),
            "distance_underestimate_pct": round(100.0 * dist_frac_err, 2),
            "h0_inflation_pct": round(100.0 * h0_frac_bias, 2),
            "h0_shift_at_70_km_s_mpc": round(70.0 * h0_frac_bias, 2),
        })

    # 2. Uncorrected optical V-band extinction A_V = 3.1 * E(B-V) vs Wesenheit W_VI
    extinction_cases = []
    for ebv in (0.10, 0.25, 0.50):
        a_v = 3.1 * ebv
        dist_overestimate_pct = 100.0 * (10.0 ** (0.2 * a_v) - 1.0)
        extinction_cases.append({
            "E_B_minus_V_mag": ebv,
            "A_V_mag": round(a_v, 4),
            "uncorrected_V_distance_overestimate_pct": round(dist_overestimate_pct, 2),
        })

    # 3. Cepheid pulsation-vs-evolutionary mass discrepancy:
    # van Albada & Baker (1971) / Bono-Marconi pulsation relation: log P ~ -0.68 * log M
    # Optical PL slope b_V ~ -2.76 mag/dex
    b_v = -2.76
    mass_cases = []
    for frac_deficit in (0.10, 0.15, 0.20):
        delta_log_p = -0.68 * math.log10(1.0 - frac_deficit)
        delta_mv = abs(b_v) * delta_log_p
        dist_bias_pct = 100.0 * (10.0 ** (0.2 * delta_mv) - 1.0)
        mass_cases.append({
            "mass_discrepancy_pct": round(100.0 * frac_deficit, 1),
            "delta_log10_P_dex": round(delta_log_p, 4),
            "implied_PL_mag_bias": round(delta_mv, 4),
            "distance_bias_pct": round(dist_bias_pct, 2),
        })

    return {
        "plz_metallicity_bias_cases": plz_cases,
        "optical_extinction_bias_cases": extinction_cases,
        "mass_discrepancy_bias_cases": mass_cases,
    }


def main() -> int:
    oa = fetch_json(OPENALEX_URL)
    cr_search = fetch_json(CROSSREF_SEARCH_URL)
    cr_items = cr_search.get("message", {}).get("items", [])
    cr_exact_doi_match = [
        {
            "doi": it.get("DOI"),
            "title": (it.get("title") or [""])[0],
            "year": (it.get("published") or {}).get("date-parts", [[None]])[0][0],
        }
        for it in cr_items
        if "cepheids" in ((it.get("title") or [""])[0]).lower()
        and "2009" == str((it.get("published") or {}).get("date-parts", [[None]])[0][0])
    ]

    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    cepheid_audit = run_cepheid_loophole_audit()

    report = {
        "problem_id": "PHYS-20108",
        "openalex_id": oa.get("id"),
        "title": oa.get("title"),
        "authors": [a["author"]["display_name"] for a in oa.get("authorships", [])],
        "publication_year": oa.get("publication_year"),
        "pre_gaia_launch_2013": (oa.get("publication_year") or 9999) < 2013,
        "doi_in_openalex": oa.get("doi"),
        "source_journal": ((oa.get("primary_location") or {}).get("source") or {}).get("display_name"),
        "landing_page_url": (oa.get("primary_location") or {}).get("landing_page_url"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_oa_status": (oa.get("open_access") or {}).get("oa_status"),
        "crossref_2009_exact_matches": cr_exact_doi_match,
        "abstract_word_count": len(abstract.split()),
        "abstract_truncated_mid_sentence": not abstract.rstrip().endswith("."),
        "abstract_text": abstract,
        "cepheid_distance_scale_loopholes": cepheid_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20108-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
