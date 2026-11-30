#!/usr/bin/env python3
"""Live metadata and SPDE inverse-problem loophole audit for PHYS-20102.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.3934/naco.2023014.
2. Runs a deterministic spectral audit of:
   - Exponential ill-posedness of parabolic backward inversion across Fourier modes k=1..6
   - Unidentifiability of diffusion/noise amplitude under deterministic expectation reduction E[u(t)]
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import urllib.request

DOI = "10.3934/naco.2023014"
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


def run_spde_inverse_loophole_audit() -> dict:
    # 1D stochastic heat equation on (0,1): du_k = -nu*(k*pi)^2*u_k dt + sigma_k dW_k
    nu = 0.05
    T = 1.0
    mode_amplification = {}
    for k in range(1, 7):
        lam_k = nu * (k * math.pi) ** 2
        amp = math.exp(lam_k * T)
        mode_amplification[f"k={k}"] = {
            "eigenvalue": round(lam_k, 4),
            "forward_damping": float(f"{math.exp(-lam_k * T):.6e}"),
            "backward_noise_amplification": float(f"{amp:.6e}"),
        }

    # Deterministic expectation-reduction test (Euler-Maruyama, 2000 paths, seed=42)
    rng = random.Random(42)
    n_paths = 2000
    n_steps = 100
    dt = T / n_steps
    sqrt_dt = math.sqrt(dt)
    lam1 = nu * (math.pi ** 2)
    u0 = 1.0
    exact_mean_T = u0 * math.exp(-lam1 * T)

    mean_by_sigma = {}
    std_by_sigma = {}
    for sigma in (0.0, 0.5, 1.5):
        finals = []
        for _ in range(n_paths):
            u = u0
            for _ in range(n_steps):
                z = rng.gauss(0.0, 1.0)
                u = u - lam1 * u * dt + sigma * sqrt_dt * z
            finals.append(u)
        mu = sum(finals) / n_paths
        var = sum((x - mu) ** 2 for x in finals) / n_paths
        mean_by_sigma[f"sigma={sigma}"] = round(mu, 5)
        std_by_sigma[f"sigma={sigma}"] = round(math.sqrt(var), 5)

    max_mean_drift = max(abs(v - exact_mean_T) for v in mean_by_sigma.values())

    return {
        "spde_model": "1D stochastic heat mode du_k = -nu*(k*pi)^2*u_k dt + sigma_k dW_k, nu=0.05, T=1.0",
        "mode_ill_posedness": mode_amplification,
        "k1_vs_k6_amplification_ratio": float(
            f"{mode_amplification['k=6']['backward_noise_amplification'] / mode_amplification['k=1']['backward_noise_amplification']:.6e}"
        ),
        "deterministic_expectation_reduction": {
            "n_paths": n_paths,
            "n_steps": n_steps,
            "theoretical_E_u_T": round(exact_mean_T, 5),
            "empirical_mean_T_by_sigma": mean_by_sigma,
            "empirical_std_T_by_sigma": std_by_sigma,
            "max_mean_deviation_across_sigma_0_to_1.5": round(max_mean_drift, 5),
            "deterministic_reduction_identifies_sigma": False,
        },
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    spde_audit = run_spde_inverse_loophole_audit()

    report = {
        "problem_id": "PHYS-20102",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "crossref_published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "abstract_is_survey": "survey" in abstract.lower(),
        "abstract_warns_against_deterministic_reduction": "cannot be reduced to any deterministic ones" in abstract.lower(),
        "abstract_mentions_open_problems_plural": "open problems" in abstract.lower(),
        "spde_inverse_loophole_check": spde_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20102-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
