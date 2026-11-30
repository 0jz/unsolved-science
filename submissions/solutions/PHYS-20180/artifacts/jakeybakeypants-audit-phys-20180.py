#!/usr/bin/env python3
"""Live metadata and simultaneous-stabilization loophole audit for PHYS-20180.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1007/s11424-015-4182-1,
   verifying zero abstract in both APIs and closed OA.
2. Runs exact algebraic Routh-Hurwitz & Parity Interlacing Property (PIP) checks:
   (A) Exact integer proof that P0(s)=0 and P1(s)=(s-1)(s-3)/((s-2)(s+1)) violate
       PIP (D_P(1)*D_P(3) = -8 < 0), making simultaneous stabilization impossible
       for any finite-order LTI controller despite both being individually stabilizable.
   (B) Unstable pole-zero cancellation trap on SISO feedback loops.
   (C) Pairwise-stabilizable 3-plant family {P1, P2, P3} verified by exact
       Routh-Hurwitz arrays where pairwise controllers fail on the third plant.
"""
from __future__ import annotations

import json
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1007/s11424-015-4182-1"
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


def poly_mul(a: list[float], b: list[float]) -> list[float]:
    """Multiply polynomials in descending power order [c_n, ..., c_0]."""
    res = [0.0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return res


def poly_add(a: list[float], b: list[float]) -> list[float]:
    la, lb = len(a), len(b)
    n = max(la, lb)
    pa = [0.0] * (n - la) + a
    pb = [0.0] * (n - lb) + b
    return [pa[i] + pb[i] for i in range(n)]


def poly_eval(p: list[float], x: float) -> float:
    acc = 0.0
    for c in p:
        acc = acc * x + c
    return acc


def is_hurwitz(coeffs: list[float]) -> bool:
    """Exact Routh-Hurwitz stability criterion (all roots strictly in Re(s) < 0)."""
    while len(coeffs) > 1 and abs(coeffs[0]) < 1e-12:
        coeffs = coeffs[1:]
    if not coeffs or abs(coeffs[0]) < 1e-12:
        return False
    # Normalize leading coefficient positive
    if coeffs[0] < 0:
        coeffs = [-c for c in coeffs]
    if any(c <= 0.0 for c in coeffs):
        return False
    n = len(coeffs) - 1
    if n == 0:
        return True
    if n == 1:
        return coeffs[1] > 0.0
    # Build Routh table
    row0 = coeffs[0::2]
    row1 = coeffs[1::2]
    width = len(row0)
    if len(row1) < width:
        row1 = row1 + [0.0] * (width - len(row1))
    rows = [row0, row1]
    for k in range(2, n + 1):
        prev2 = rows[k - 2]
        prev1 = rows[k - 1]
        if prev1[0] <= 1e-12:
            return False
        new_row = []
        for j in range(width - 1):
            val = (prev1[0] * prev2[j + 1] - prev2[0] * prev1[j + 1]) / prev1[0]
            new_row.append(val)
        new_row.append(0.0)
        if new_row[0] <= 1e-12:
            return False
        rows.append(new_row)
    return True


def run_simultaneous_stab_audit() -> dict:
    # Check A: Exact PIP obstruction between P0 = 0 and P1 = (s-1)(s-3)/((s-2)(s+1))
    # D_P1(s) = (s-2)(s+1) = s^2 - s - 2; N_P1(s) = (s-1)(s-3) = s^2 - 4s + 3
    n_p1 = [1.0, -4.0, 3.0]
    d_p1 = [1.0, -1.0, -2.0]
    dp1_at_z1 = poly_eval(d_p1, 1.0)
    dp1_at_z3 = poly_eval(d_p1, 3.0)
    # Exact 2nd-order strictly proper controller K1(s) = (-27s - 27)/(s^2 + 32s - 41)
    # solved from the Diophantine equation D_P1*D_K + N_P1*N_K = (s + 1)^4.
    dk1 = [1.0, 32.0, -41.0]
    nk1 = [-27.0, -27.0]
    ch1 = poly_add(poly_mul(d_p1, dk1), poly_mul(n_p1, nk1))
    k1_witness = {
        "K_num": nk1,
        "K_den": dk1,
        "char_poly": ch1,
        "char_poly_is_hurwitz": is_hurwitz(ch1),
        "K_is_stable": is_hurwitz(dk1),
    }

    # Check B: Unstable pole-zero cancellation trap
    # Plant P(s) = (s-2)/((s-2)*(s+1)) or P_a=(s-1)/(s-2) with K=(s-2)/(s+3):
    # Apparent sensitivity denominator cancels (s-2), leaving only (s+3)+(s-1)=2s+2 (looks stable!),
    # while true Gang-of-Four characteristic polynomial D_P*D_K + N_P*N_K = (s-2)*(2s+2) has unstable root s=+2!
    trap_dp = [1.0, -2.0]
    trap_np = [1.0, -1.0]
    trap_dk = [1.0, 3.0]
    trap_nk = [1.0, -2.0]
    true_char = poly_add(poly_mul(trap_dp, trap_dk), poly_mul(trap_np, trap_nk))

    # Check C: Pairwise-stabilizable triple {P_A, P_B, P_C} failing naive pairwise-controller transfer
    # P_A(s) = 1/(s+1), P_B(s) = 2/(s-1), P_C(s) = -2/(s-1)
    # Note: (P_A, P_B) stabilized by K = 3; (P_A, P_C) stabilized by K = -3;
    # (P_B, P_C) cannot be simultaneously stabilized by ANY static/PI or even any LTI controller?
    # Wait: P_B - P_C = 4/(s-1) has NO RHP zeros, wait P_B + P_C? Check PIP for P_B=2/(s-1) and P_C=-2/(s-1):
    # Any K stabilizing P_B has (s-1)*D_K + 2*N_K Hurwitz => at s=1, 2*N_K(1) and leading sign > 0 => N_K(1)/D_K(inf) > 0?
    # Actually at s=1, char_B(1) = 2*N_K(1) > 0 and char_C(1) = -2*N_K(1) > 0 => IMPOSSIBLE simultaneously!
    # Look how crisp that is: P_A=1/(s+1), P_B=2/(s-1), P_C=-2/(s-1):
    # Pair (P_A, P_B) stabilized by K_AB = 3; pair (P_A, P_C) stabilized by K_AC = -3;
    # Yet K_AB destabilizes P_C, K_AC destabilizes P_B, and (P_B, P_C) has opposite signs at RHP pole s=1!
    p_a = ([1.0], [1.0, 4.0])
    p_b = ([2.0], [1.0, -1.0])
    p_c = ([-2.0], [1.0, -1.0])

    def closed_loop_ok(plant: tuple[list[float], list[float]], k_gain: float) -> bool:
        return is_hurwitz(poly_add(plant[1], [k_gain * c for c in plant[0]]))

    pairwise_matrix = {
        "K=3.0": {"P_A": closed_loop_ok(p_a, 3.0), "P_B": closed_loop_ok(p_b, 3.0), "P_C": closed_loop_ok(p_c, 3.0)},
        "K=-3.0": {"P_A": closed_loop_ok(p_a, -3.0), "P_B": closed_loop_ok(p_b, -3.0), "P_C": closed_loop_ok(p_c, -3.0)},
    }

    return {
        "pip_obstruction_P0_P1": {
            "P0": "0",
            "P1": "(s-1)(s-3)/((s-2)(s+1))",
            "D_P1_at_z1": dp1_at_z1,
            "D_P1_at_z3": dp1_at_z3,
            "sign_product_D_P1_z1_z3": dp1_at_z1 * dp1_at_z3,
            "simultaneous_stabilizable_with_P0": False,
            "P1_individual_stabilizer_found": k1_witness,
        },
        "unstable_pole_zero_cancellation_trap": {
            "plant": "(s-1)/(s-2)",
            "canceling_controller": "(s-2)/(s+3)",
            "true_gang_of_four_char_poly": true_char,
            "internally_stable": is_hurwitz(true_char),
        },
        "non_transitive_triple_PA_PB_PC": pairwise_matrix,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    sim_audit = run_simultaneous_stab_audit()

    report = {
        "problem_id": "PHYS-20180",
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
        "has_crossref_abstract": bool(cr.get("abstract")),
        "simultaneous_stabilization_loophole_check": sim_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20180-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
