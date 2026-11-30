#!/usr/bin/env python3
"""
Baseline General-Relativity & literature audit for PHYS-0005
("Alcubierre Warp Metric & Positive-Energy Spacetime Bounds").

Catalog verification criteria as written:
  "Symbolic Einstein tensor G_uv = 8*pi*T_uv verification checking
   weak/null/dominant energy conditions across the full 4D manifold."
  verifier_repo: verifiers/pending/phys-0005-warp-metric (not implemented)

Why this baseline audit is needed:
  Despite being tagged `verified_spec` and `tier1_formal`, PHYS-0005 has four
  major anti-loophole gaps:
    1. Conflates subluminal (v_s < c) and superluminal (v_s > c) regimes:
       positive-energy subluminal warp shells satisfying WEC/NEC/DEC/SEC
       already exist (Bobrick & Martire 2021; Fuchs et al. 2024).
    2. Ambiguous energy-condition target (pointwise WEC/NEC/DEC/SEC vs. ANEC
       vs. Ford-Roman/Fewster Quantum Energy Inequalities) and observer
       congruence (Eulerian-only checks miss violations seen by boosted
       timelike/null observers).
    3. Missing gauge-invariance, asymptotic-flatness, non-zero curvature /
       passenger-cavity tidal bounds, and causal/CTC/horizon requirements
       (a coordinate-transformed Minkowski metric trivially satisfies T_uv=0).
    4. No registered symbolic/numerical verifier container.

This zero-dependency (Python 3.12 stdlib only) script:
  1. Numerically integrates the exact Alcubierre (1994) Eulerian energy
     density rho(r_s, theta) = -(v_s^2 / (32*pi)) * sin^2(theta) * (df/dr_s)^2
     in geometric units (G = c = 1) and SI mass-equivalent (kg, M_sun) across
     subluminal and superluminal bubble regimes, cross-checking against the
     exact thin-wall asymptotic formula E_asymp = -(v_s^2 * sigma * R^2) / 36.
  2. Queries the live Crossref REST API for Alcubierre (1994), Pfenning &
     Ford (1997), Bobrick & Martire (2021), and Fuchs et al. (2024).

Run:
  python3 jakeybakeypants-baseline-audit-phys0005.py

Writes jakeybakeypants-baseline-results-phys0005.json next to this script.
Exits 0 only if all numerical checks and all 4 live Crossref lookups succeed.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request

# CODATA / IAU constants
C_SI = 299_792_458.0          # m/s
G_SI = 6.67430e-11            # m^3 kg^-1 s^-2
M_SUN_KG = 1.98847e30         # kg
GEOM_LENGTH_TO_KG = (C_SI ** 2) / G_SI  # 1 m of geometric mass in kg

FOUNDATIONAL_DOIS = [
    ("alcubierre_1994", "10.1088/0264-9381/11/5/001"),
    ("pfenning_ford_1997", "10.1088/0264-9381/14/7/011"),
    ("bobrick_martire_2021", "10.1088/1361-6382/abdf6e"),
    ("fuchs_et_al_2024", "10.1088/1361-6382/ad26aa"),
]

CONFIGS = [
    ("subluminal_alcubierre_0.1c", 0.1, 100.0, 1.0),
    ("luminal_thin_wall_1c", 1.0, 100.0, 1.0),
    ("luminal_thick_wall_1c", 1.0, 100.0, 0.1),
    ("superluminal_thin_wall_10c", 10.0, 100.0, 1.0),
]


def sech_sq(x: float) -> float:
    if abs(x) > 350.0:
        return 0.0
    c = math.cosh(x)
    return 1.0 / (c * c)


def df_drs(r_s: float, R: float, sigma: float) -> float:
    denom = 2.0 * math.tanh(sigma * R)
    return sigma * (sech_sq(sigma * (r_s + R)) - sech_sq(sigma * (r_s - R))) / denom


def integrate_alcubierre_energy_geom(v_s: float, R: float, sigma: float) -> dict:
    """
    Exact 3D spatial integral of Alcubierre Eulerian energy density:
      E = int_0^2pi dphi int_0^pi sin(theta) dtheta int_0^inf r_s^2 dr_s rho(r_s, theta)
        = -(v_s^2 / 12) * int_0^inf (df/dr_s)^2 * r_s^2 dr_s   (G = c = 1)
    Evaluated by composite Simpson quadrature over [0, R + 20/sigma].
    """
    r_max = R + 20.0 / sigma
    n_steps = 20_000  # even
    h = r_max / n_steps

    def integrand(r: float) -> float:
        d = df_drs(r, R, sigma)
        return (d * d) * (r * r)

    total = integrand(0.0) + integrand(r_max)
    for i in range(1, n_steps):
        r = i * h
        total += (4.0 if i % 2 == 1 else 2.0) * integrand(r)
    radial_int = total * h / 3.0

    e_geom_m = -(v_s ** 2) / 12.0 * radial_int
    e_asymp_m = -(v_s ** 2) * sigma * (R ** 2) / 36.0
    mass_kg = e_geom_m * GEOM_LENGTH_TO_KG
    mass_msun = mass_kg / M_SUN_KG

    # Peak equatorial negative energy density at r_s = R, theta = pi/2
    df_peak = df_drs(R, R, sigma)
    rho_peak_geom = -(v_s ** 2) / (32.0 * math.pi) * (df_peak ** 2)
    rho_peak_kg_m3 = rho_peak_geom * GEOM_LENGTH_TO_KG

    return {
        "v_s_over_c": v_s,
        "bubble_radius_m": R,
        "wall_sharpness_sigma_inv_m": sigma,
        "wall_thickness_approx_m": round(1.0 / sigma, 4),
        "total_energy_geom_m": round(e_geom_m, 6),
        "thin_wall_asymptotic_geom_m": round(e_asymp_m, 6),
        "numeric_to_asymptotic_ratio": round(e_geom_m / e_asymp_m, 6),
        "mass_equivalent_kg": float(f"{mass_kg:.6e}"),
        "mass_equivalent_solar_masses": float(f"{mass_msun:.6e}"),
        "peak_equatorial_rho_kg_m3": float(f"{rho_peak_kg_m3:.6e}"),
        "wec_violated_eulerian": bool(rho_peak_geom < 0.0),
    }


def fetch_crossref(doi: str) -> dict:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-phys0005-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        m = json.loads(resp.read().decode("utf-8"))["message"]
    authors = [a.get("family", "") for a in m.get("author", [])]
    year = m.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": authors,
        "year": year,
        "journal": (m.get("container-title") or [""])[0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    simulations: dict[str, dict] = {}
    print(f"{'CONFIG':<28} {'v_s/c':<6} {'sigma':<6} {'M_neg (M_sun)':<15} {'NUM/ASYMP':<10} {'WEC_VIOL'}")
    print("-" * 80)
    for name, v_s, R, sigma in CONFIGS:
        res = integrate_alcubierre_energy_geom(v_s, R, sigma)
        simulations[name] = res
        print(
            f"{name:<28} {v_s:<6.1f} {sigma:<6.1f} "
            f"{res['mass_equivalent_solar_masses']:<15.4e} "
            f"{res['numeric_to_asymptotic_ratio']:<10.6f} {res['wec_violated_eulerian']}"
        )

    literature: dict[str, dict] = {}
    print("\nLive Crossref verification:")
    for key, doi in FOUNDATIONAL_DOIS:
        meta = fetch_crossref(doi)
        literature[key] = meta
        print(f"  {key}: {meta['authors'][0]} ({meta['year']}) - {meta['title']} [{meta['cited_by_count_crossref']} cites]")

    thin_1c = simulations["luminal_thin_wall_1c"]
    thick_1c = simulations["luminal_thick_wall_1c"]
    super_10c = simulations["superluminal_thin_wall_10c"]
    sub_01c = simulations["subluminal_alcubierre_0.1c"]

    key_numbers = {
        "alcubierre_1c_R100m_sigma1_solar_masses": thin_1c["mass_equivalent_solar_masses"],
        "alcubierre_1c_R100m_sigma1_num_to_asymp_ratio": thin_1c["numeric_to_asymptotic_ratio"],
        "alcubierre_1c_thick_wall_sigma0_1_solar_masses": thick_1c["mass_equivalent_solar_masses"],
        "alcubierre_10c_R100m_sigma1_solar_masses": super_10c["mass_equivalent_solar_masses"],
        "alcubierre_subluminal_0_1c_solar_masses": sub_01c["mass_equivalent_solar_masses"],
        "alcubierre_subluminal_violates_wec": sub_01c["wec_violated_eulerian"],
        "n_foundational_papers_verified_crossref": len(literature),
        "alcubierre_1994_crossref_citations": literature["alcubierre_1994"]["cited_by_count_crossref"],
        "pfenning_ford_1997_crossref_citations": literature["pfenning_ford_1997"]["cited_by_count_crossref"],
        "bobrick_martire_2021_crossref_citations": literature["bobrick_martire_2021"]["cited_by_count_crossref"],
        "fuchs_2024_crossref_citations": literature["fuchs_et_al_2024"]["cited_by_count_crossref"],
        "benchmark_pass": (
            "NOT MET (baseline audit only): Exact numerical integration of the Alcubierre (1994) "
            f"Eulerian energy density for R=100 m, sigma=1 m^-1 yields {thin_1c['mass_equivalent_solar_masses']:.3e} M_sun "
            f"at v_s=c (num/asymp={thin_1c['numeric_to_asymptotic_ratio']:.6f}), "
            f"{super_10c['mass_equivalent_solar_masses']:.3e} M_sun at v_s=10c, and still violates WEC even at "
            f"subluminal v_s=0.1c ({sub_01c['mass_equivalent_solar_masses']:.3e} M_sun), whereas Bobrick & Martire (2021) "
            "and Fuchs et al. (2024) already constructed subluminal positive-energy warp shells satisfying WEC/NEC/DEC. "
            "Without separating v_s < c vs. v_s > c, specifying all-observer energy conditions / QEIs, ruling out flat "
            "Minkowski gauge artifacts and CTCs, and registering a symbolic/numerical Einstein-tensor verifier, PHYS-0005 "
            "is loophole-prone as written."
        ),
    }

    results = {
        "problem_id": "PHYS-0005",
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref_api": "https://api.crossref.org/works/<DOI>",
            "analytic_metric": "Alcubierre (1994) ds^2 = -dt^2 + (dx - v_s f(r_s) dt)^2 + dy^2 + dz^2",
        },
        "key_numbers": key_numbers,
        "alcubierre_baseline_integrals": simulations,
        "foundational_literature_crossref": literature,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-phys0005.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = (
        len(literature) == len(FOUNDATIONAL_DOIS)
        and abs(thin_1c["numeric_to_asymptotic_ratio"] - 1.0) < 1e-3
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
