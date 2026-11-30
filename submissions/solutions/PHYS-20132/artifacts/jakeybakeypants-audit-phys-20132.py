#!/usr/bin/env python3
"""Live metadata and asteroid-family HCM/proper-element loophole audit for PHYS-20132.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1016/j.pss.2004.07.004.
2. Runs deterministic Zappala HCM single-linkage clustering on a synthetic
   main-belt asteroid population (N=260, a~2.65 AU, seed=42) across velocity
   cutoffs v_cut in [25, 90] m/s, plus osculating-element secular-perturbation
   smearing, quantifying chaining percolation and interloper contamination.
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import urllib.request

DOI = "10.1016/j.pss.2004.07.004"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"

# Mean orbital velocity at a = 2.65 AU: v_orb = 29.7847 km/s / sqrt(2.65)
V_ORB_265_MPS = 29784.7 / math.sqrt(2.65)


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def zappala_distance_mps(p1: tuple[float, float, float], p2: tuple[float, float, float]) -> float:
    """Zappala et al. (1990) proper-element metric d in m/s."""
    a1, e1, s1 = p1
    a2, e2, s2 = p2
    a_bar = 0.5 * (a1 + a2)
    da_a = (a1 - a2) / a_bar
    de = e1 - e2
    ds = s1 - s2
    v_orb = 29784.7 / math.sqrt(a_bar)
    return v_orb * math.sqrt(1.25 * da_a * da_a + 2.0 * de * de + 2.0 * ds * ds)


def hcm_clusters(points: list[tuple[float, float, float]], v_cut: float) -> list[list[int]]:
    n = len(points)
    visited = [False] * n
    clusters = []
    for i in range(n):
        if visited[i]:
            continue
        stack = [i]
        visited[i] = True
        comp = []
        while stack:
            u = stack.pop()
            comp.append(u)
            pu = points[u]
            for v in range(n):
                if not visited[v] and zappala_distance_mps(pu, points[v]) <= v_cut:
                    visited[v] = True
                    stack.append(v)
        clusters.append(comp)
    clusters.sort(key=len, reverse=True)
    return clusters


def run_hcm_loophole_audit() -> dict:
    rng = random.Random(42)
    points: list[tuple[float, float, float]] = []
    labels: list[str] = []

    # Family A (60 members) centered at (2.630, 0.140, 0.170), dispersion ~16 m/s
    for _ in range(60):
        points.append((
            2.630 + rng.gauss(0.0, 0.0014),
            0.140 + rng.gauss(0.0, 0.00055),
            0.170 + rng.gauss(0.0, 0.00055),
        ))
        labels.append("fam_A")

    # Family B (60 members) centered nearby at (2.652, 0.148, 0.178) (~245 m/s center-to-center)
    for _ in range(60):
        points.append((
            2.652 + rng.gauss(0.0, 0.0014),
            0.148 + rng.gauss(0.0, 0.00055),
            0.178 + rng.gauss(0.0, 0.00055),
        ))
        labels.append("fam_B")

    # 20 background bridge interlopers along the corridor between A and B
    for k in range(20):
        t = (k + 0.5) / 20.0
        points.append((
            2.630 + t * 0.022 + rng.gauss(0.0, 0.0008),
            0.140 + t * 0.008 + rng.gauss(0.0, 0.0004),
            0.170 + t * 0.008 + rng.gauss(0.0, 0.0004),
        ))
        labels.append("bg")

    # 120 uniform main-belt background asteroids in a in [2.58, 2.72], e in [0.10, 0.20], sin i in [0.13, 0.23]
    for _ in range(120):
        points.append((
            rng.uniform(2.58, 2.72),
            rng.uniform(0.10, 0.20),
            rng.uniform(0.13, 0.23),
        ))
        labels.append("bg")

    v_cut_sweep = []
    for v_cut in (25.0, 35.0, 45.0, 55.0, 70.0, 90.0):
        clusters = hcm_clusters(points, v_cut)
        largest = clusters[0]
        fam_a_in_largest = sum(1 for idx in largest if labels[idx] == "fam_A")
        fam_b_in_largest = sum(1 for idx in largest if labels[idx] == "fam_B")
        bg_in_largest = sum(1 for idx in largest if labels[idx] == "bg")
        chaining_merged = fam_a_in_largest > 0 and fam_b_in_largest > 0
        v_cut_sweep.append({
            "v_cut_m_per_s": v_cut,
            "largest_cluster_size": len(largest),
            "fam_A_count": fam_a_in_largest,
            "fam_B_count": fam_b_in_largest,
            "background_interlopers": bg_in_largest,
            "interloper_contamination_pct": round(100.0 * bg_in_largest / len(largest), 2),
            "chaining_merged_A_and_B": chaining_merged,
            "num_clusters_ge_10": sum(1 for c in clusters if len(c) >= 10),
        })

    # Osculating vs synthetic proper element comparison on Family A
    fam_a = points[:60]
    c_a = (
        sum(p[0] for p in fam_a) / len(fam_a),
        sum(p[1] for p in fam_a) / len(fam_a),
        sum(p[2] for p in fam_a) / len(fam_a),
    )
    proper_rms_mps = math.sqrt(sum(zappala_distance_mps(p, c_a) ** 2 for p in fam_a) / len(fam_a))

    # Add typical Jupiter/Saturn secular oscillation (delta_e ~ 0.030, delta_sini ~ 0.018)
    rng_osc = random.Random(99)
    fam_a_osc = [
        (p[0] + rng_osc.gauss(0.0, 0.004), p[1] + rng_osc.uniform(-0.030, 0.030), p[2] + rng_osc.uniform(-0.018, 0.018))
        for p in fam_a
    ]
    osc_rms_mps = math.sqrt(sum(zappala_distance_mps(p, c_a) ** 2 for p in fam_a_osc) / len(fam_a_osc))

    return {
        "synthetic_belt_size": len(points),
        "v_cut_chaining_sweep": v_cut_sweep,
        "family_A_proper_rms_m_per_s": round(proper_rms_mps, 2),
        "family_A_osculating_rms_m_per_s": round(osc_rms_mps, 2),
        "osculating_smearing_factor": round(osc_rms_mps / proper_rms_mps, 2),
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    hcm_audit = run_hcm_loophole_audit()

    report = {
        "problem_id": "PHYS-20132",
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
        "has_openalex_abstract": bool(oa.get("abstract_inverted_index")),
        "hcm_loophole_check": hcm_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20132-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
