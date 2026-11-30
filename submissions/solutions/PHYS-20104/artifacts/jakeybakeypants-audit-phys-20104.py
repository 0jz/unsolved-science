#!/usr/bin/env python3
"""Live metadata and mixed-CAV traffic equilibrium loophole audit for PHYS-20104.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1016/j.trpro.2016.05.241.
2. Runs two deterministic numerical loophole checks:
   (A) Mixed-CAV Wardrop User Equilibrium (UE) vs System Optimum (SO) & Braess
       paradox on a 4-node, 5-link network across CAV penetration alpha in [0, 1].
   (B) Static kinematic supply monotonicity vs microscopic string-stability
       threshold 2 * tau_eff(alpha) * v_prime < 1.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

DOI = "10.1016/j.trpro.2016.05.241"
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


def run_mixed_cav_loophole_audit() -> dict:
    # Check A: 4-node, 5-link Braess-Wheatstone network, total demand D = 6.0 veh/s (scaled)
    # Links: (O->A): t = 10*(f/c_scale), (B->D): t = 10*(f/c_scale)
    #        (O->B): t = 50 + f/c_scale,  (A->D): t = 50 + f/c_scale
    #        cross-link (A->B): t = 10 + 0.5*(f/c_scale)
    # Mixed CAV effective link capacity multiplier: c_scale(alpha) = 1 / (1 - 0.5 * alpha)
    # (HDV headway 2.0s, CAV headway 1.0s => capacity doubles at alpha = 1.0).
    demand = 6.0
    alphas = [0.0, 0.25, 0.50, 0.75, 1.0]

    # Microscopic string stability parameters (OVM / delay car-following):
    # stability holds iff 2 * tau_eff(alpha) * v_prime < 1
    tau_hdv = 1.20  # seconds
    tau_cav = 0.30  # seconds
    v_prime = 0.80  # 1/s
    alpha_crit = (tau_hdv - 1.0 / (2.0 * v_prime)) / (tau_hdv - tau_cav)

    scenarios = []
    for alpha in alphas:
        c_scale = 1.0 / (1.0 - 0.5 * alpha)

        # 4-link network (without cross-link A->B): symmetric split f_top = f_bot = D/2 = 3.0
        f_no_cross = demand / 2.0
        t_no_cross = 10.0 * (f_no_cross / c_scale) + (50.0 + f_no_cross / c_scale)

        # 5-link network (with cross-link A->B): solve exact Wardrop UE by grid over (x_top, x_bot, x_cross)
        # Routes: R1 = O-A-D, R2 = O-B-D, R3 = O-A-B-D
        best_ue_gap = float("inf")
        ue_cost = None
        ue_flows = None
        best_so_tstt = float("inf")
        so_avg = None

        steps = 240
        for i in range(steps + 1):
            f1 = demand * i / steps
            for j in range(steps + 1 - i):
                f2 = demand * j / steps
                f3 = demand - f1 - f2
                fa_oa = f1 + f3
                fb_bd = f2 + f3
                fa_ad = f1
                fb_ob = f2
                fab = f3

                t_oa = 10.0 * (fa_oa / c_scale)
                t_bd = 10.0 * (fb_bd / c_scale)
                t_ad = 50.0 + (fa_ad / c_scale)
                t_ob = 50.0 + (fb_ob / c_scale)
                t_ab = 10.0 + 0.5 * (fab / c_scale)

                c1 = t_oa + t_ad
                c2 = t_ob + t_bd
                c3 = t_oa + t_ab + t_bd

                tstt = f1 * c1 + f2 * c2 + f3 * c3
                if tstt < best_so_tstt:
                    best_so_tstt = tstt
                    so_avg = tstt / demand

                # Beckmann / Wardrop UE excess cost gap
                c_min = min(c1, c2, c3)
                gap = f1 * (c1 - c_min) + f2 * (c2 - c_min) + f3 * (c3 - c_min)
                if gap < best_ue_gap:
                    best_ue_gap = gap
                    ue_cost = tstt / demand
                    ue_flows = (round(f1, 4), round(f2, 4), round(f3, 4))

        tau_eff = (1.0 - alpha) * tau_hdv + alpha * tau_cav
        stab_index = 2.0 * tau_eff * v_prime
        scenarios.append({
            "alpha_cav": alpha,
            "capacity_multiplier": round(c_scale, 4),
            "ue_4link_avg_time": round(t_no_cross, 4),
            "ue_5link_avg_time": round(ue_cost, 4),
            "so_5link_avg_time": round(so_avg, 4),
            "braess_penalty_pct": round(100.0 * (ue_cost - t_no_cross) / t_no_cross, 2),
            "price_of_anarchy": round(ue_cost / so_avg, 4),
            "ue_route_flows_R1_R2_R3": ue_flows,
            "tau_eff_s": round(tau_eff, 4),
            "string_stability_index_2tau_vp": round(stab_index, 4),
            "microscopic_string_stable": stab_index < 1.0,
        })

    return {
        "network_model": "4-node 5-link Braess-Wheatstone network (demand=6.0) with mixed CAV/HDV capacity scaling",
        "microscopic_stability_model": "Mixed OVM/delay string-stability 2*tau_eff(alpha)*v' < 1 (tau_HDV=1.2s, tau_CAV=0.3s, v'=0.8/s)",
        "critical_cav_penetration_for_string_stability": round(alpha_crit, 4),
        "scenarios": scenarios,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    cav_audit = run_mixed_cav_loophole_audit()

    report = {
        "problem_id": "PHYS-20104",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "abstract_mentions_open_problems_plural": "open problems" in abstract.lower(),
        "abstract_mentions_simplified_kinematic_model": "simplified kinematic supply model" in abstract.lower(),
        "cav_equilibrium_loophole_check": cav_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20104-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
