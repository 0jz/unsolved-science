#!/usr/bin/env python3
"""
PHYS-20343 Spec Audit Script (zero external dependencies, Python 3.12 stdlib only)
Paper: "Does the order of drivers matter?A counterexample and an open problem for mixed drivers on a ring road"
DOI:   https://doi.org/10.2139/ssrn.7657184

Checks:
1. Live OpenAlex + Crossref metadata audit exposing:
   - Unreviewed SSRN preprint (type="preprint" / Crossref "posted-content", 0 citations)
     falsely cataloged as "Peer-reviewed open frontier"
   - 161-char generic boilerplate missing ODE model V(h), driver parameter tuple,
     and the actual open nonlinear ordering problem statement
   - Canonical peer-reviewed ring-road reference anchor: Sugiyama et al. (2008, NJP, 905 citations)
2. Local catalog inspection of PHYS-20343 (tier1_formal / exact_numeric_verifier mismatch
   and non-existent verifiers/pending/phys-20343).
3. Exact mathematical + RK4 nonlinear verification on a 22-car heterogeneous OVM ring road:
   - Exact characteristic polynomial permutation invariance (linear spectrum is order-invariant)
   - Harmonic-mean counterexample: 21 alert (alpha=20.0) + 1 sluggish (alpha=0.122) has H=2.3792
     (+21.4% above homogeneous critical alpha_crit=1.959493) yet has Re(lambda) > 0 (unstable)
   - Nonlinear RK4 (T=500, dt=0.02) comparing clustered vs alternating permutations of {1.2^11, 3.0^11}:
     identical linear spectrum produces distinct nonlinear jam amplitudes and headway spreads.
"""

from __future__ import annotations

import cmath
import json
import math
import pathlib
import re
import time
import urllib.error
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolved.science)"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = pathlib.Path(__file__).resolve().with_name("jakeybakeypants-audit-phys-20343-results.json")

DOI_TARGET = "10.2139/ssrn.7657184"
SUGIYAMA_DOI = "10.1088/1367-2630/10/3/033001"


def fetch_json(url: str, retries: int = 3) -> dict[str, Any]:
    last_err: Exception | None = None
    for attempt in range(retries):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                return {"ok": True, "status": resp.status, "data": json.loads(resp.read().decode("utf-8"))}
        except urllib.error.HTTPError as e:
            if e.code in (429, 503) and attempt + 1 < retries:
                time.sleep(1.5 * (2**attempt))
                last_err = e
                continue
            return {"ok": False, "status": e.code, "error": str(e)}
        except Exception as e:
            last_err = e
            if attempt + 1 < retries:
                time.sleep(1.0)
                continue
            return {"ok": False, "status": None, "error": repr(e)}
    return {"ok": False, "status": None, "error": repr(last_err)}


def find_rhp_eigenvalues(alphas: list[float], beta: float = 1.0) -> list[complex]:
    """
    Find unstable eigenvalues (Re(lambda) > 0, Im(lambda) >= 0) of the exact
    heterogeneous ring-road OVM characteristic equation:
      prod_{j=0}^{N-1} (1 + lambda * (lambda + alpha_j) / (alpha_j * beta)) - 1 = 0.
    Note: this product is symmetric in (alpha_0, ..., alpha_{N-1}), proving exact
    permutation invariance of the linear spectrum.
    """
    roots: list[complex] = []
    for k in range(1, 61):
        s = 0.02 + 1j * (0.05 * k)
        prod_term = 1.0 + 0j
        for _ in range(80):
            prod_term = 1.0 + 0j
            dlog = 0.0 + 0j
            ok = True
            for a in alphas:
                t = 1.0 + s * (s + a) / (a * beta)
                if abs(t) < 1e-18:
                    ok = False
                    break
                dt = (2.0 * s + a) / (a * beta)
                prod_term *= t
                dlog += dt / t
            if not ok or abs(dlog) < 1e-18 or abs(prod_term) < 1e-18:
                break
            step = (prod_term - 1.0) / (prod_term * dlog)
            s -= step
            if abs(step) < 1e-13:
                break
        if abs(prod_term - 1.0) < 1e-9 and s.real > 1e-7 and s.imag >= 0.0:
            if not any(abs(s - r) < 1e-6 for r in roots):
                roots.append(s)
    return sorted(roots, key=lambda z: -z.real)


def optimal_velocity(h: float, h_c: float = 2.0) -> float:
    return math.tanh(h - h_c) + math.tanh(h_c)


def rk4_ring_simulation(alphas: list[float], h_star: float = 2.0, dt: float = 0.02, steps: int = 25000) -> dict[str, float]:
    n = len(alphas)
    length = n * h_star
    x = [i * h_star for i in range(n)]
    x[0] += 0.1
    v = [optimal_velocity(h_star)] * n

    def deriv(xs: list[float], vs: list[float]) -> tuple[list[float], list[float]]:
        dx = list(vs)
        dv = [alphas[i] * (optimal_velocity((xs[(i + 1) % n] - xs[i]) % length) - vs[i]) for i in range(n)]
        return dx, dv

    for _ in range(steps):
        k1x, k1v = deriv(x, v)
        k2x, k2v = deriv([x[i] + 0.5 * dt * k1x[i] for i in range(n)], [v[i] + 0.5 * dt * k1v[i] for i in range(n)])
        k3x, k3v = deriv([x[i] + 0.5 * dt * k2x[i] for i in range(n)], [v[i] + 0.5 * dt * k2v[i] for i in range(n)])
        k4x, k4v = deriv([x[i] + dt * k3x[i] for i in range(n)], [v[i] + dt * k3v[i] for i in range(n)])
        x = [x[i] + (dt / 6.0) * (k1x[i] + 2.0 * k2x[i] + 2.0 * k3x[i] + k4x[i]) for i in range(n)]
        v = [v[i] + (dt / 6.0) * (k1v[i] + 2.0 * k2v[i] + 2.0 * k3v[i] + k4v[i]) for i in range(n)]

    headways = [(x[(i + 1) % n] - x[i]) % length for i in range(n)]
    return {
        "T_final": round(dt * steps, 2),
        "min_velocity": round(min(v), 4),
        "max_velocity": round(max(v), 4),
        "velocity_spread": round(max(v) - min(v), 4),
        "headway_spread": round(max(headways) - min(headways), 4),
    }


def main() -> None:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    items = shard if isinstance(shard, list) else shard.get("problems", [])
    catalog_entry = next(it for it in items if it.get("id") == "PHYS-20343")

    oa_work = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI_TARGET}")
    cr_work = fetch_json(f"https://api.crossref.org/works/{DOI_TARGET}")
    oa_topic = fetch_json("https://api.openalex.org/topics/T10524")
    sugiyama = fetch_json(f"https://api.openalex.org/works/https://doi.org/{SUGIYAMA_DOI}")

    oa_d = oa_work.get("data", {}) if oa_work.get("ok") else {}
    cr_d = cr_work.get("data", {}).get("message", {}) if cr_work.get("ok") else {}
    cr_abstract = re.sub(r"<[^>]+>", "", cr_d.get("abstract", "")).strip()
    sug_d = sugiyama.get("data", {}) if sugiyama.get("ok") else {}

    n = 22
    beta = 1.0
    alpha_crit_homog = beta * (1.0 + math.cos(2.0 * math.pi / n))

    # Counterexample: 21 alert (alpha=20.0) + 1 sluggish (alpha=0.122)
    alphas_ce = [20.0] * 21 + [0.122]
    hmean_ce = n / sum(1.0 / a for a in alphas_ce)
    rhp_ce = find_rhp_eigenvalues(alphas_ce, beta)

    # Nonlinear order-dependence test: same multiset {1.2^11, 3.0^11}, identical linear spectrum
    alphas_clustered = [1.2] * 11 + [3.0] * 11
    alphas_alternating = [1.2, 3.0] * 11
    hmean_mixed = n / sum(1.0 / a for a in alphas_clustered)
    rhp_clustered = find_rhp_eigenvalues(alphas_clustered, beta)
    rhp_alternating = find_rhp_eigenvalues(alphas_alternating, beta)

    sim_clustered = rk4_ring_simulation(alphas_clustered)
    sim_alternating = rk4_ring_simulation(alphas_alternating)

    report = {
        "problem_id": "PHYS-20343",
        "catalog_audit": {
            "title": catalog_entry["title"],
            "domain": catalog_entry["domain"],
            "field": catalog_entry["field"],
            "subfield": catalog_entry["subfield"],
            "statement": catalog_entry["statement"],
            "statement_length_chars": len(catalog_entry["statement"]),
            "claims_peer_reviewed": "Peer-reviewed" in catalog_entry["statement"],
            "verification_tier": catalog_entry["verification"]["tier"],
            "verification_adapter": catalog_entry["verification"]["adapter"],
            "verifier_repo": catalog_entry["verification"]["verifier_repo"],
            "verifier_dir_exists": (REPO_ROOT / catalog_entry["verification"]["verifier_repo"]).exists(),
        },
        "live_api_audit": {
            "openalex_work_id": oa_d.get("id"),
            "openalex_type": oa_d.get("type"),
            "publication_year": oa_d.get("publication_year"),
            "cited_by_count": oa_d.get("cited_by_count"),
            "venue": ((oa_d.get("primary_location") or {}).get("source") or {}).get("display_name"),
            "authors": [a.get("author", {}).get("display_name") for a in oa_d.get("authorships", [])],
            "open_access": oa_d.get("open_access"),
            "openalex_has_abstract": bool(oa_d.get("abstract_inverted_index")),
            "crossref_type": cr_d.get("type"),
            "crossref_container_title": cr_d.get("container-title"),
            "crossref_abstract_chars": len(cr_abstract),
            "topic_T10524": {
                "display_name": oa_topic.get("data", {}).get("display_name"),
                "subfield": (oa_topic.get("data", {}).get("subfield") or {}).get("display_name"),
                "field": (oa_topic.get("data", {}).get("field") or {}).get("display_name"),
            },
            "canonical_ring_road_anchor": {
                "openalex_id": sug_d.get("id"),
                "title": sug_d.get("title"),
                "doi": f"https://doi.org/{SUGIYAMA_DOI}",
                "cited_by_count": sug_d.get("cited_by_count"),
            },
        },
        "deterministic_ring_road_verification": {
            "N_cars": n,
            "beta_V_prime": beta,
            "homogeneous_alpha_crit": round(alpha_crit_homog, 6),
            "harmonic_mean_counterexample_21x20_1x0p122": {
                "harmonic_mean_alpha": round(hmean_ce, 4),
                "margin_above_alpha_crit_pct": round((hmean_ce / alpha_crit_homog - 1.0) * 100.0, 2),
                "unstable_rhp_eigenvalue": (
                    {"real": round(rhp_ce[0].real, 6), "imag": round(rhp_ce[0].imag, 6)} if rhp_ce else None
                ),
            },
            "nonlinear_order_dependence_11x1p2_11x3p0": {
                "harmonic_mean_alpha": round(hmean_mixed, 4),
                "linear_max_rhp_clustered": (
                    {"real": round(rhp_clustered[0].real, 6), "imag": round(rhp_clustered[0].imag, 6)}
                    if rhp_clustered
                    else None
                ),
                "linear_max_rhp_alternating": (
                    {"real": round(rhp_alternating[0].real, 6), "imag": round(rhp_alternating[0].imag, 6)}
                    if rhp_alternating
                    else None
                ),
                "rk4_clustered": sim_clustered,
                "rk4_alternating": sim_alternating,
            },
        },
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
