#!/usr/bin/env python3
"""Live metadata and nonlinear oscillator phase-noise loophole audit for PHYS-20142.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1587/nolta.5.365.
2. Simulates the 2D non-isochronous Stuart-Landau oscillator with additive white
   noise (dx = (mu*(1-r^2)*x - (w0 + beta*(1-r^2))*y)dt + sigma*dWx,
   dy = ((w0 + beta*(1-r^2))*x + mu*(1-r^2)*y)dt + sigma*dWy, mu=1.0, w0=2*pi)
   comparing isochronous (beta=0) vs non-isochronous (beta=3.0) across
   noise amplitudes sigma in {0.05, 0.15, 0.25} against naive pure-phase
   reduction (D_naive = sigma^2 / 2, delta_omega = 0).
"""
from __future__ import annotations

import json
import math
import pathlib
import random
import urllib.request

DOI = "10.1587/nolta.5.365"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def simulate_stuart_landau(beta: float, sigma: float, n_paths: int = 800, t_end: float = 10.0, dt: float = 0.005) -> dict:
    rng = random.Random(42)
    mu = 1.0
    w0 = 2.0 * math.pi
    n_steps = int(round(t_end / dt))
    sqrt_dt = math.sqrt(dt)

    unwrapped_phases = []
    for _ in range(n_paths):
        x, y = 1.0, 0.0
        theta_unwrapped = 0.0
        prev_ang = 0.0
        for _ in range(n_steps):
            r2 = x * x + y * y
            om = w0 + beta * (1.0 - r2)
            dx = (mu * (1.0 - r2) * x - om * y) * dt + sigma * sqrt_dt * rng.gauss(0.0, 1.0)
            dy = (om * x + mu * (1.0 - r2) * y) * dt + sigma * sqrt_dt * rng.gauss(0.0, 1.0)
            x += dx
            y += dy
            ang = math.atan2(y, x)
            d_ang = ang - prev_ang
            if d_ang > math.pi:
                d_ang -= 2.0 * math.pi
            elif d_ang < -math.pi:
                d_ang += 2.0 * math.pi
            theta_unwrapped += d_ang
            prev_ang = ang
        unwrapped_phases.append(theta_unwrapped)

    mean_th = sum(unwrapped_phases) / n_paths
    var_th = sum((th - mean_th) ** 2 for th in unwrapped_phases) / n_paths
    d_eff = var_th / (2.0 * t_end)
    d_naive = 0.5 * sigma * sigma
    freq_shift = (mean_th / t_end) - w0
    # Perturbative non-isochronous prediction: D_pert = (sigma^2 / 2) * (1 + (beta/mu)^2)
    d_pert_theory = d_naive * (1.0 + (beta / mu) ** 2)

    return {
        "beta_non_isochronicity": beta,
        "sigma_noise": sigma,
        "D_naive_pure_phase": round(d_naive, 6),
        "D_pert_amplitude_coupled": round(d_pert_theory, 6),
        "D_empirical_2D": round(d_eff, 6),
        "diffusion_underestimate_ratio_D_emp_over_naive": round(d_eff / d_naive, 2),
        "empirical_freq_shift_rad_per_s": round(freq_shift, 5),
    }


def run_phase_noise_loophole_audit() -> dict:
    cases = []
    for beta in (0.0, 3.0):
        for sigma in (0.05, 0.15, 0.25):
            cases.append(simulate_stuart_landau(beta=beta, sigma=sigma))
    return {
        "oscillator_model": "2D Stuart-Landau Hopf oscillator (mu=1.0, w0=2*pi, T=10s, dt=0.005, 800 paths, seed=42)",
        "cases": cases,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    pn_audit = run_phase_noise_loophole_audit()

    report = {
        "problem_id": "PHYS-20142",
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
        "abstract_mentions_freq_shift_and_fokker_planck": (
            "frequency shift" in abstract.lower() and "fokker-planck" in abstract.lower()
        ),
        "phase_noise_loophole_check": pn_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20142-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
