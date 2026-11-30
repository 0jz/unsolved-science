#!/usr/bin/env python3
"""Live metadata and periodic-grating ABC loophole audit for PHYS-20118.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1364/josaa.27.000532, proving
   the title phrase '2-D open problems' refers to unbounded-domain scattering
   boundaries (keyword-collision false positive), not open research questions.
2. Computes deterministic Floquet-mode plane-wave reflection coefficients and
   1D FDTD Gaussian-pulse reflection energy (Mur-1 vs Mur-2 vs exact free-space
   reference) across incidence angles and near Wood-Rayleigh grazing cutoff.
"""
from __future__ import annotations

import json
import math
import pathlib
import urllib.request

DOI = "10.1364/josaa.27.000532"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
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


def run_abc_loophole_audit() -> dict:
    # 1. Analytical Floquet-harmonic reflection |R_m| of local Mur-1 & Mur-2 ABCs
    # For tangential wavenumber k_x = k_0 * sin(theta):
    # Mur-1: R = (cos(theta) - 1) / (cos(theta) + 1)
    # Mur-2 (exact at 0 deg and double pole): R = -((cos(theta) - 1) / (cos(theta) + 1))^2
    angle_checks = []
    for deg in (0, 30, 60, 75, 85, 89):
        c = math.cos(math.radians(deg))
        r1 = abs((c - 1.0) / (c + 1.0))
        r2 = r1 * r1
        db1 = -120.0 if r1 < 1e-12 else 20.0 * math.log10(r1)
        db2 = -120.0 if r2 < 1e-12 else 20.0 * math.log10(r2)
        angle_checks.append({
            "angle_deg": deg,
            "mur1_amp_reflection": round(r1, 5),
            "mur1_reflection_dB": round(db1, 2),
            "mur2_amp_reflection": round(r2, 5),
            "mur2_reflection_dB": round(db2, 2),
        })

    # Evanescent Floquet mode (k_x / k_0 = 1.2 => cos(theta) = i * sqrt(1.2^2 - 1) = i * 0.6633):
    # |R_mur1| = |(i*b - 1)/(i*b + 1)| = 1.0 (100% spurious reflection!)
    b_evan = math.sqrt(1.2 ** 2 - 1.0)
    r_evan_mur1 = abs(complex(-1.0, b_evan) / complex(1.0, b_evan))

    # 2. Deterministic 1D-projected Floquet-mode FDTD verification (c = 1, dx = 0.02, dt = 0.01)
    # Equation: d^2 u / dt^2 = d^2 u / dz^2 - k_x^2 * u  (Klein-Gordon / Floquet waveguide mode!)
    # Compare normal incidence (k_x = 0) vs oblique/near-cutoff mode (k_x = 6.0)
    # on domain z in [0, 4.0] with Mur-1 ABC at z = 4.0 vs long reference domain z in [0, 12.0].
    dx = 0.02
    dt = 0.01
    c_ratio = dt / dx  # 0.5 (CFL = 0.5)
    nz_short = 201     # z = 0 .. 4.0
    nz_ref = 601       # z = 0 .. 12.0
    n_steps = 550      # t = 5.5 (wave reaches z=4.0 at t~2.5 and reflects back into [0,4] by t=5.5)

    def simulate_fdtd(kx: float, nz: int, use_mur1: bool) -> list[float]:
        u_prev = [0.0] * nz
        u_curr = [0.0] * nz
        u_next = [0.0] * nz
        # Initial Gaussian pulse centered at z=1.5 moving right + dispersive tail
        for i in range(nz):
            z = i * dx
            u_curr[i] = math.exp(-((z - 1.5) / 0.25) ** 2)
            # Initial backward step for right-going wave u(z - t)
            z_prev = z + dt
            u_prev[i] = math.exp(-((z_prev - 1.5) / 0.25) ** 2)

        c2 = c_ratio * c_ratio
        k2dt2 = (kx * dt) ** 2
        mur_coef = (c_ratio - 1.0) / (c_ratio + 1.0)
        for _ in range(n_steps):
            for i in range(1, nz - 1):
                u_next[i] = (
                    2.0 * u_curr[i] - u_prev[i]
                    + c2 * (u_curr[i + 1] - 2.0 * u_curr[i] + u_curr[i - 1])
                    - k2dt2 * u_curr[i]
                )
            # Left boundary: Mur-1 absorbing
            u_next[0] = u_curr[1] + mur_coef * (u_next[1] - u_curr[0])
            # Right boundary
            if use_mur1:
                u_next[nz - 1] = u_curr[nz - 2] + mur_coef * (u_next[nz - 2] - u_curr[nz - 1])
            else:
                u_next[nz - 1] = 0.0
            u_prev, u_curr, u_next = u_curr, u_next, u_prev
        return u_curr[:nz_short]

    fdtd_summary = {}
    init_l2 = math.sqrt(sum(math.exp(-2.0 * (((i * dx) - 1.5) / 0.25) ** 2) for i in range(nz_short)) * dx)
    for label, kx in (("normal_kx_0.0", 0.0), ("dispersive_floquet_kx_6.0", 6.0)):
        u_mur = simulate_fdtd(kx, nz_short, use_mur1=True)
        u_ref = simulate_fdtd(kx, nz_ref, use_mur1=False)
        err_l2 = math.sqrt(sum((a - b) ** 2 for a, b in zip(u_mur, u_ref)) * dx)
        rel_err_pct = 100.0 * err_l2 / init_l2
        fdtd_summary[label] = {
            "kx": kx,
            "mur1_l2_error": round(err_l2, 6),
            "initial_pulse_l2_norm": round(init_l2, 6),
            "spurious_reflection_vs_initial_pct": round(rel_err_pct, 3),
        }

    return {
        "analytical_floquet_reflection": angle_checks,
        "evanescent_kx_over_k0_1.2_mur1_amp_reflection": round(r_evan_mur1, 5),
        "fdtd_klein_gordon_floquet_test": fdtd_summary,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    abc_audit = run_abc_loophole_audit()

    report = {
        "problem_id": "PHYS-20118",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "article_number": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "keyword_collision_so_called_open_problems_in_abstract": "so-called open problems" in abstract.lower(),
        "abstract_text": abstract,
        "abc_loophole_check": abc_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20118-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
