#!/usr/bin/env python3
"""Live metadata and granular chaos-vs-segregation loophole audit for PHYS-20130.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1063/1.1468247.
2. Runs a deterministic 2D coupled chaotic-advection + collisional-diffusion +
   density/size-segregation simulation (bidisperse N=1600 particles on [0,1]^2
   under an area-preserving Standard Map K=2.8, seed=42) across segregation
   drift strengths v_seg in {0.0, 0.015, 0.04, 0.08} to quantify how passive
   chaotic-mixing metrics fail to capture self-organized de-mixing order.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import urllib.request

DOI = "10.1063/1.1468247"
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


def estimate_lyapunov_standard_map(k_map: float = 2.8, n_steps: int = 2000) -> float:
    """Finite-time largest Lyapunov exponent of the 2D area-preserving Standard Map."""
    x, y = 0.37, 0.41
    dx, dy = 1.0, 0.0
    total_log = 0.0
    two_pi = 2.0 * math.pi
    for _ in range(n_steps):
        # Tangent map J = [[1, 1], [k_map*cos(2*pi*(x+y)), 1 + k_map*cos(2*pi*(x+y))]]
        x_next = (x + y) % 1.0
        c = k_map * math.cos(two_pi * x_next)
        y_next = (y + (k_map / two_pi) * math.sin(two_pi * x_next)) % 1.0
        ndx = dx + dy
        ndy = c * (dx + dy) + dy
        norm = math.hypot(ndx, ndy)
        total_log += math.log(norm)
        dx, dy = ndx / norm, ndy / norm
        x, y = x_next, y_next
    return total_log / n_steps


def run_granular_chaos_order_audit() -> dict:
    k_map = 2.8
    two_pi = 2.0 * math.pi
    lyap = estimate_lyapunov_standard_map(k_map=k_map)

    n_per_species = 800
    n_steps = 80
    diff_sigma = 0.015  # collisional diffusion amplitude per step
    n_bins = 8  # 8 vertical y-bins for Danckwerts segregation intensity I_seg

    results = []
    for v_seg in (0.0, 0.015, 0.04, 0.08):
        rng = random.Random(42)
        # Initially segregated: species A (y in [0, 0.5)), species B (y in [0.5, 1.0))
        particles = []
        for _ in range(n_per_species):
            particles.append([rng.random(), 0.5 * rng.random(), 1])   # heavy/small: drifts down (-v_seg)
            particles.append([rng.random(), 0.5 + 0.5 * rng.random(), -1])  # light/large: drifts up (+v_seg)

        for _ in range(n_steps):
            for p in particles:
                x, y, sgn = p
                # 1. Area-preserving chaotic advection (Standard Map)
                x = (x + y) % 1.0
                y = (y + (k_map / two_pi) * math.sin(two_pi * x)) % 1.0
                # 2. Collisional diffusion + segregation drift in y with reflecting walls [0, 1]
                y = y - sgn * v_seg + rng.gauss(0.0, diff_sigma)
                if y < 0.0:
                    y = -y
                elif y > 1.0:
                    y = 2.0 - y
                y = min(max(y, 0.0), 0.999999)
                p[0], p[1] = x, y

        # Compute Danckwerts segregation intensity I_seg = Var(c_A) / (c_bar * (1 - c_bar)) in [0, 1]
        counts_a = [0] * n_bins
        counts_tot = [0] * n_bins
        for _, y, sgn in particles:
            b = min(n_bins - 1, int(y * n_bins))
            counts_tot[b] += 1
            if sgn == 1:
                counts_a[b] += 1

        concs = [counts_a[b] / counts_tot[b] for b in range(n_bins) if counts_tot[b] > 0]
        c_bar = 0.5
        var_c = sum((c - c_bar) ** 2 for c in concs) / len(concs)
        i_seg = var_c / (c_bar * (1.0 - c_bar))

        # Mean vertical center-of-mass separation |<y>_B - <y>_A|
        y_a = sum(p[1] for p in particles if p[2] == 1) / n_per_species
        y_b = sum(p[1] for p in particles if p[2] == -1) / n_per_species
        com_sep = abs(y_b - y_a)

        results.append({
            "v_seg_drift": v_seg,
            "peclet_segregation_ratio_v_over_D": round(v_seg / (diff_sigma ** 2), 2),
            "passive_lyapunov_exponent": round(lyap, 4),
            "danckwerts_segregation_intensity": round(i_seg, 4),
            "species_com_separation": round(com_sep, 4),
        })

    return {
        "model": "2D Standard-Map chaotic advection (K=2.8) + collisional diffusion (sigma=0.015) + vertical segregation drift",
        "n_particles": 2 * n_per_species,
        "n_steps": n_steps,
        "passive_lyapunov_exponent": round(lyap, 4),
        "segregation_sweep": results,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    granular_audit = run_granular_chaos_order_audit()

    report = {
        "problem_id": "PHYS-20130",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "abstract_word_count": len(abstract.split()),
        "abstract_lists_3d_and_slurry_open_issues": (
            "three-dimensional systems" in abstract.lower() and "slurries" in abstract.lower()
        ),
        "granular_loophole_check": granular_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20130-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
