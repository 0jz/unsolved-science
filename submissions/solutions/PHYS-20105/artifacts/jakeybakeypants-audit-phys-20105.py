#!/usr/bin/env python3
"""Reproducible spec-audit script for PHYS-20105 (zero external dependencies).

1. Queries Crossref and OpenAlex live for DOI 10.22226/2410-3535-2016-1-86-89
   to verify that the source is a 4-page 2016 qualitative review paper rather
   than a formal theorem or benchmark specification.
2. Runs a deterministic Velocity-Verlet symplectic simulation of a 1D FPUT-beta
   crystal chain (N=64, periodic BCs, linear phonon band omega in [0, 2])
   showing why "discrete breather existence/retention" is ungradeable without
   specifying lattice potential, anharmonicity, band-gap separation, and a
   core-energy localization threshold.
"""
from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request

DOI = "10.22226/2410-3535-2016-1-86-89"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_metadata() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in cr.get("author", [])
    ]
    return {
        "title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "year": (cr.get("issued", {}).get("date-parts") or [[None]])[0][0],
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "oa_url": oa.get("open_access", {}).get("oa_url"),
    }


def fput_beta_forces_and_pe(u: list[float], beta: float) -> tuple[list[float], float]:
    n = len(u)
    forces = [0.0] * n
    pe = 0.0
    for i in range(n):
        d = u[(i + 1) % n] - u[i]
        pe += 0.5 * d * d + 0.25 * beta * (d ** 4)
        f_bond = d + beta * (d ** 3)
        forces[i] += f_bond
        forces[(i + 1) % n] -= f_bond
    return forces, pe


def simulate_sievers_takeno(
    n: int = 64,
    beta: float = 1.0,
    amp: float = 1.2,
    dt: float = 0.02,
    steps: int = 10000,
    core_radius: int = 2,
) -> dict:
    """Velocity-Verlet integration of Sievers-Takeno odd-parity breather ansatz."""
    center = n // 2
    u = [0.0] * n
    v = [0.0] * n
    u[center - 1] = -0.5 * amp
    u[center] = amp
    u[center + 1] = -0.5 * amp

    forces, pe0 = fput_beta_forces_and_pe(u, beta)
    e0 = pe0

    core_indices = {(center + offset) % n for offset in range(-core_radius, core_radius + 1)}

    def core_energy_fraction(pos: list[float], vel: list[float]) -> float:
        ke_tot = 0.5 * sum(vi * vi for vi in vel)
        pe_tot = 0.0
        ke_core = 0.5 * sum(vel[i] * vel[i] for i in core_indices)
        pe_core = 0.0
        for i in range(n):
            j = (i + 1) % n
            d = pos[j] - pos[i]
            eb = 0.5 * d * d + 0.25 * beta * (d ** 4)
            pe_tot += eb
            if i in core_indices and j in core_indices:
                pe_core += eb
            elif i in core_indices or j in core_indices:
                pe_core += 0.5 * eb
        tot = ke_tot + pe_tot
        return (ke_core + pe_core) / tot if tot > 0 else 0.0

    frac_init = core_energy_fraction(u, v)
    zero_crossings = 0
    prev_u_center = u[center]

    for _ in range(steps):
        for i in range(n):
            v[i] += 0.5 * dt * forces[i]
            u[i] += dt * v[i]
        forces, _ = fput_beta_forces_and_pe(u, beta)
        for i in range(n):
            v[i] += 0.5 * dt * forces[i]
        if (prev_u_center > 0.0 and u[center] <= 0.0) or (
            prev_u_center < 0.0 and u[center] >= 0.0
        ):
            zero_crossings += 1
        prev_u_center = u[center]

    _, pe_final = fput_beta_forces_and_pe(u, beta)
    e_final = 0.5 * sum(vi * vi for vi in v) + pe_final
    frac_final = core_energy_fraction(u, v)
    t_total = dt * steps
    omega_est = math.pi * zero_crossings / t_total

    return {
        "beta": beta,
        "amp": amp,
        "E0": round(e0, 6),
        "E_final": round(e_final, 6),
        "rel_energy_drift": round(abs(e_final - e0) / e0, 8),
        "core_frac_t0": round(frac_init, 6),
        "core_frac_t200": round(frac_final, 6),
        "omega_est": round(omega_est, 4),
        "above_phonon_band_2": omega_est > 2.0,
    }


def main() -> None:
    meta = audit_metadata()
    print("METADATA:", json.dumps(meta, indent=2))
    cases = [
        simulate_sievers_takeno(beta=0.0, amp=1.2),
        simulate_sievers_takeno(beta=1.0, amp=0.1),
        simulate_sievers_takeno(beta=1.0, amp=1.2),
    ]
    print("FPUT_BETA_CASES:", json.dumps(cases, indent=2))


if __name__ == "__main__":
    main()
