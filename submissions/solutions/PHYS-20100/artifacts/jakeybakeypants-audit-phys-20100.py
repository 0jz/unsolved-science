#!/usr/bin/env python3
"""Live metadata and DistFlow feasibility-loophole audit for PHYS-20100.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1016/j.epsr.2024.110818.
2. Runs a deterministic 3-bus radial feeder check comparing:
   - Unconstrained Minkowski sum (naive DER aggregation)
   - LinDistFlow (lossless linearized branch flow)
   - Exact nonlinear AC DistFlow (with branch current squared l_ij)
   quantifying feasibility violations and loss-induced cost-aggregation bias.
"""
from __future__ import annotations

import json
import math
import pathlib
import urllib.request

DOI = "10.1016/j.epsr.2024.110818"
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


def solve_exact_ac_distflow(
    p1: float, q1: float, p2: float, q2: float,
    r01: float, x01: float, r12: float, x12: float,
    v0: float = 1.0, tol: float = 1e-10, max_iter: int = 200,
) -> dict | None:
    """Solve 2-branch radial DistFlow (bus 0 slack -> bus 1 -> bus 2).

    Positive (p_k, q_k) = DER generation (injection into bus k);
    branch power flow (P_ij, Q_ij) is directed from substation 0 toward bus 2
    so positive P_01 means power flowing downstream into the feeder (load),
    negative P_01 means net export to TSO.
    """
    v1 = v0
    v2 = v0
    l01 = 0.0
    l12 = 0.0
    for _ in range(max_iter):
        # Backward power sweep (downstream injection = negative downstream flow)
        p12 = -p2 + r12 * l12
        q12 = -q2 + x12 * l12
        p01 = -p1 + p12 + r01 * l01
        q01 = -q1 + q12 + x01 * l01

        if v0 <= 1e-6 or v1 <= 1e-6:
            return None
        l01_new = (p01 * p01 + q01 * q01) / v0
        l12_new = (p12 * p12 + q12 * q12) / v1

        # Forward squared-voltage sweep
        v1_new = v0 - 2.0 * (r01 * p01 + x01 * q01) + (r01 * r01 + x01 * x01) * l01_new
        v2_new = v1_new - 2.0 * (r12 * p12 + x12 * q12) + (r12 * r12 + x12 * x12) * l12_new
        if v1_new <= 1e-6 or v2_new <= 1e-6:
            return None

        if max(abs(v1_new - v1), abs(v2_new - v2), abs(l01_new - l01), abs(l12_new - l12)) < tol:
            return {
                "P0": p01,
                "Q0": q01,
                "v1": v1_new,
                "v2": v2_new,
                "l01": l01_new,
                "l12": l12_new,
                "losses_p": r01 * l01_new + r12 * l12_new,
            }
        v1, v2, l01, l12 = v1_new, v2_new, l01_new, l12_new
    return None


def solve_lindistflow(
    p1: float, q1: float, p2: float, q2: float,
    r01: float, x01: float, r12: float, x12: float,
    v0: float = 1.0,
) -> dict:
    """Lossless LinDistFlow (l_ij = 0)."""
    p12 = -p2
    q12 = -q2
    p01 = -p1 + p12
    q01 = -q1 + q12
    v1 = v0 - 2.0 * (r01 * p01 + x01 * q01)
    v2 = v1 - 2.0 * (r12 * p12 + x12 * q12)
    l01_approx = (p01 * p01 + q01 * q01) / v0
    l12_approx = (p12 * p12 + q12 * q12) / max(v1, 1e-6)
    return {"P0": p01, "Q0": q01, "v1": v1, "v2": v2, "l01": l01_approx, "l12": l12_approx}


def run_distflow_loophole_audit() -> dict:
    # Radial feeder parameters (p.u. on 10 MVA base)
    r01, x01 = 0.05, 0.04
    r12, x12 = 0.05, 0.04
    v_min2, v_max2 = 0.95 ** 2, 1.05 ** 2  # V in [0.95, 1.05] p.u.
    i_max2 = 1.00 ** 2  # I_max = 1.00 p.u.

    # DER box constraints: p_k in [-0.60, 0.60], q_k in [-0.30, 0.30]
    p_vals = [-0.60 + 0.15 * i for i in range(9)]   # 9 points: -0.60 .. +0.60
    q_vals = [-0.30 + 0.15 * i for i in range(5)]   # 5 points: -0.30 .. +0.30

    total_grid = 0
    lin_feasible = 0
    ac_feasible = 0
    lin_but_ac_infeasible = 0
    ac_but_lin_infeasible = 0
    max_v_violation_pu = 0.0
    max_i_violation_pu = 0.0
    max_loss_error_pu = 0.0
    worst_case: dict | None = None

    # Quadratic DER generation cost: c_k(p_k, q_k) = 20*p_k^2 + 5*q_k^2 + 10*|p_k|, plus loss penalty 50 * losses_p
    cost_gaps = []

    for p1 in p_vals:
        for q1 in q_vals:
            for p2 in p_vals:
                for q2 in q_vals:
                    total_grid += 1
                    lin = solve_lindistflow(p1, q1, p2, q2, r01, x01, r12, x12)
                    lin_ok = (
                        v_min2 <= lin["v1"] <= v_max2
                        and v_min2 <= lin["v2"] <= v_max2
                        and lin["l01"] <= i_max2
                        and lin["l12"] <= i_max2
                    )

                    ac = solve_exact_ac_distflow(p1, q1, p2, q2, r01, x01, r12, x12)
                    ac_ok = False
                    if ac is not None:
                        ac_ok = (
                            v_min2 <= ac["v1"] <= v_max2
                            and v_min2 <= ac["v2"] <= v_max2
                            and ac["l01"] <= i_max2
                            and ac["l12"] <= i_max2
                        )

                    if lin_ok:
                        lin_feasible += 1
                    if ac_ok:
                        ac_feasible += 1
                    if lin_ok and not ac_ok:
                        lin_but_ac_infeasible += 1
                        if ac is not None:
                            v_low_viol = max(0.0, 0.95 - math.sqrt(min(ac["v1"], ac["v2"])))
                            v_high_viol = max(0.0, math.sqrt(max(ac["v1"], ac["v2"])) - 1.05)
                            v_viol = max(v_low_viol, v_high_viol)
                            i_viol = max(0.0, math.sqrt(max(ac["l01"], ac["l12"])) - 1.00)
                            if v_viol > max_v_violation_pu or i_viol > max_i_violation_pu:
                                max_v_violation_pu = max(max_v_violation_pu, v_viol)
                                max_i_violation_pu = max(max_i_violation_pu, i_viol)
                                worst_case = {
                                    "p1": round(p1, 4), "q1": round(q1, 4),
                                    "p2": round(p2, 4), "q2": round(q2, 4),
                                    "lin_V2_min": round(math.sqrt(min(lin["v1"], lin["v2"])), 5),
                                    "ac_V2_min": round(math.sqrt(min(ac["v1"], ac["v2"])), 5),
                                    "lin_I01": round(math.sqrt(lin["l01"]), 5),
                                    "ac_I01": round(math.sqrt(ac["l01"]), 5),
                                }
                    if ac_ok and not lin_ok:
                        ac_but_lin_infeasible += 1

                    if ac is not None and (lin_ok or ac_ok):
                        loss_p = ac["losses_p"]
                        max_loss_error_pu = max(max_loss_error_pu, loss_p)
                        c_lin = 20.0 * (p1 * p1 + p2 * p2) + 5.0 * (q1 * q1 + q2 * q2) + 10.0 * (abs(p1) + abs(p2))
                        c_ac = c_lin + 50.0 * loss_p
                        if c_ac > 1e-9:
                            cost_gaps.append((c_ac - c_lin) / c_ac)

    return {
        "feeder_model": "3-bus radial feeder (bus 0 slack -> bus 1 -> bus 2, r=0.05 pu, x=0.04 pu per branch)",
        "total_der_grid_points": total_grid,
        "minkowski_unconstrained_feasible_pct": 100.0,
        "lindistflow_feasible_count": lin_feasible,
        "exact_ac_distflow_feasible_count": ac_feasible,
        "minkowski_overclaim_vs_ac_pct": round(100.0 * (total_grid - ac_feasible) / total_grid, 2),
        "lin_certified_but_ac_infeasible_count": lin_but_ac_infeasible,
        "lin_false_feasibility_rate_pct": round(100.0 * lin_but_ac_infeasible / max(lin_feasible, 1), 2),
        "ac_feasible_but_lin_rejected_count": ac_but_lin_infeasible,
        "max_ac_voltage_violation_on_lin_certified_pu": round(max_v_violation_pu, 5),
        "max_ac_current_violation_on_lin_certified_pu": round(max_i_violation_pu, 5),
        "max_unmodeled_active_loss_pu": round(max_loss_error_pu, 5),
        "mean_lossless_cost_understatement_pct": round(100.0 * sum(cost_gaps) / max(len(cost_gaps), 1), 2),
        "max_lossless_cost_understatement_pct": round(100.0 * max(cost_gaps, default=0.0), 2),
        "worst_false_feasibility_witness": worst_case,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    distflow_audit = run_distflow_loophole_audit()

    report = {
        "problem_id": "PHYS-20100",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "article_number": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "authors": authors,
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "abstract_mentions_adp": "Approximate Dynamic Programming" in abstract,
        "abstract_mentions_distflow": "DistFlow" in abstract,
        "abstract_mentions_open_problems_plural": "open problems" in abstract.lower(),
        "distflow_loophole_check": distflow_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20100-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
