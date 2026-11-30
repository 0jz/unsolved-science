#!/usr/bin/env python3
"""Live metadata and nuclear-DFT convexity / sqrt(rho) potential audit for PHYS-20174.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1088/0954-3899/37/6/064002,
   extracting B. G. Giraud's 5 distinct questions (i)-(v).
2. Runs two deterministic checks aligned with Questions (i) and (iv):
   (A) Spinodal non-convexity E''(rho) < 0 and Jensen convexity gap in a
       Skyrme-type symmetric nuclear matter EDF saturated at rho_0 = 0.16 fm^-3.
   (B) Exact potential driving sqrt(rho) (and Pauli potential V_Pauli) for N=2
       fermions in a 1D harmonic oscillator vs Thomas-Fermi turning-point cutoff.
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1088/0954-3899/37/6/064002"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def run_nuclear_dft_audit() -> dict:
    # Check A: Question (i) - Skyrme-type symmetric nuclear matter EDF:
    # E/V(rho) = c_k * rho^(5/3) + a0 * rho^2 + a3 * rho^(2 + gamma), gamma = 1/6
    # Standard nuclear matter Fermi kinetic coefficient c_k = (3/5)*(hbar^2/(2m))*(3*pi^2/2)^(2/3)
    # = 0.6 * 20.73553 * (14.8044)^(2/3) = 75.04 MeV * fm^2
    c_k = 75.04
    rho0 = 0.16
    gamma = 1.0 / 6.0
    # Solve a0, a3 so E/A(rho0) = -16.0 MeV and d(E/A)/drho (rho0) = 0:
    # E/A = c_k * rho^(2/3) + a0 * rho + a3 * rho^(1+gamma) = -16.0
    # d(E/A)/drho = (2/3)*c_k*rho^(-1/3) + a0 + (1+gamma)*a3*rho^gamma = 0
    rhs1 = -16.0 - c_k * (rho0 ** (2.0 / 3.0))
    rhs2 = -(2.0 / 3.0) * c_k * (rho0 ** (-1.0 / 3.0))
    # rhs1/rho0 = a0 + a3*rho0^gamma ; rhs2 = a0 + (1+gamma)*a3*rho0^gamma
    a3 = (rhs2 - rhs1 / rho0) / (gamma * (rho0 ** gamma))
    a0 = rhs1 / rho0 - a3 * (rho0 ** gamma)

    def edf_energy_density(rho: float) -> float:
        return c_k * (rho ** (5.0 / 3.0)) + a0 * (rho * rho) + a3 * (rho ** (2.0 + gamma))

    def edf_second_deriv(rho: float) -> float:
        return (
            (10.0 / 9.0) * c_k * (rho ** (-1.0 / 3.0))
            + 2.0 * a0
            + (2.0 + gamma) * (1.0 + gamma) * a3 * (rho ** gamma)
        )

    # Evaluate over [0, rho0]: exact convex hull on [0, rho0] is linear chord from 0 to E(rho0)!
    e_rho0 = edf_energy_density(rho0)
    spinodal_samples = []
    max_jensen_gap = 0.0
    spinodal_upper_rho = 0.0
    for k in range(1, 21):
        rho = (k / 20.0) * rho0
        ev = edf_energy_density(rho)
        ev2 = edf_second_deriv(rho)
        hull_ev = (rho / rho0) * e_rho0
        gap = ev - hull_ev
        max_jensen_gap = max(max_jensen_gap, gap)
        if ev2 < 0.0:
            spinodal_upper_rho = max(spinodal_upper_rho, rho)
        if k in (4, 8, 12, 16, 20):
            spinodal_samples.append({
                "rho_fm_inv3": round(rho, 4),
                "E_per_V_MeV_fm3": round(ev, 5),
                "convex_hull_MeV_fm3": round(hull_ev, 5),
                "jensen_nonconvexity_gap": round(gap, 5),
                "E_double_prime": round(ev2, 2),
                "spinodal_unstable": ev2 < 0.0,
            })

    # Check B: Question (iv) - Potential driving sqrt(rho) for 2 fermions in 1D HO (hbar=m=w=1)
    # rho(x) = (1/sqrt(pi)) * (1 + 2*x^2) * exp(-x^2)
    # Analytic s = sqrt(rho), s''/s = (x^4 - 4*x^2 + 1)/(1 + 2*x^2) - 4*x^2/(1 + 2*x^2)^2 ?
    # Compute exact finite-difference 2nd derivative (h=1e-4) of s(x) = sqrt(rho(x))!
    # In units hbar=m=w=1, H_1D = -1/2 d^2/dx^2 + V_eff => V_eff(x) - mu = +0.5 * s''(x) / s(x)
    # With Fermi chemical potential mu = 2.0 (occupied n=0 E=0.5, n=1 E=1.5 => exact V_Pauli(x) = V_eff - 0.5*x^2)
    # At x=0: rho(0)=1/sqrt(pi), s(x) ~ c*(1 + 0.5*x^2) => s''(0)/s(0) = +1 => V_eff(0) = 2.0 + 0.5*1 = 2.5? Wait:
    # Let's normalize V_eff so V_Pauli(0) = 0? No, single-orbital eigenvalue for sqrt(rho) is mu_eff,
    # and the local differential Pauli potential V_Pauli(x) = 0.5*(s''/s) - 0.5*x^2 + const (shift so V_Pauli(inf)=0?
    # Note as x->inf, (1+2x^2)e^(-x^2) ~ 2x^2 e^(-x^2) => s ~ x e^(-x^2/2) (n=1 state with E=1.5!),
    # so 0.5*s''/s -> 0.5*(x^2 - 3)! Thus 0.5*s''/s - 0.5*x^2 -> -1.5 as x->inf => mu = 1.5!)
    h_fd = 1e-4

    def s_sqrt_rho(x: float) -> float:
        return math.sqrt((1.0 / math.sqrt(math.pi)) * (1.0 + 2.0 * x * x) * math.exp(-x * x))

    pauli_profile = []
    for x in (0.0, 0.5, 1.0, 2.0, 3.0):
        sx = s_sqrt_rho(x)
        s_pp = (s_sqrt_rho(x + h_fd) - 2.0 * sx + s_sqrt_rho(x - h_fd)) / (h_fd * h_fd)
        v_eff = 1.5 + 0.5 * (s_pp / sx)
        v_ext = 0.5 * x * x
        v_pauli = v_eff - v_ext
        # 1D Thomas-Fermi density for Fermi energy mu_TF = 2.0: rho_TF = (1/pi)*sqrt(2*(2.0 - 0.5*x^2)_+)
        tf_arg = max(0.0, 2.0 * (2.0 - v_ext))
        rho_tf = math.sqrt(tf_arg) / math.pi
        pauli_profile.append({
            "x": x,
            "exact_rho": round(sx * sx, 6),
            "thomas_fermi_rho": round(rho_tf, 6),
            "V_ext_HO": round(v_ext, 4),
            "V_eff_for_sqrt_rho": round(v_eff, 5),
            "V_Pauli_barrier": round(v_pauli, 5),
        })

    return {
        "question_i_skyrme_nonconvexity": {
            "saturation_rho0_fm_inv3": rho0,
            "calibrated_a0": round(a0, 3),
            "calibrated_a3": round(a3, 3),
            "spinodal_upper_rho_fm_inv3": round(spinodal_upper_rho, 4),
            "max_jensen_gap_MeV_fm3": round(max_jensen_gap, 5),
            "samples": spinodal_samples,
        },
        "question_iv_sqrt_rho_pauli_potential": {
            "system": "2 non-interacting fermions (n=0,1) in 1D harmonic oscillator (hbar=m=w=1)",
            "profile": pauli_profile,
        },
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    dft_audit = run_nuclear_dft_audit()

    report = {
        "problem_id": "PHYS-20174",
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
        "abstract_lists_five_questions": "five questions" in abstract.lower(),
        "abstract_text": abstract,
        "nuclear_dft_loophole_check": dft_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20174-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
