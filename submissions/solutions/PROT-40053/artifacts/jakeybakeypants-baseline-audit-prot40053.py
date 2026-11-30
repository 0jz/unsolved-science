#!/usr/bin/env python3
"""
Reproducible zero-dependency live API & kinetic ODE spec audit for PROT-40053:
"Recent advances in understanding catalysis of protein folding by molecular chaperones"
Source paper: Balchin, Hayer-Hartl & Hartl (2020), FEBS Letters, doi:10.1002/1873-3468.13844.

Audits:
  1. Crossref REST API: live citation verification of Balchin et al. (2020, FEBS Lett., source
     review), Hartl et al. (2011, Nature, molecular chaperones in proteostasis), and Kerner
     et al. (2005, Cell, proteome-wide E. coli GroEL/GroES Class I/II/III substrate census).
  2. RCSB PDB v2 Search API: quantifies static chaperone structures (GroEL/Hsp70/Hsp90),
     chaperone-client co-complexes, and post-2024 releases — exposing why static native-state
     CASP RMSD/lDDT metrics miss kinetic misfolding traps and ATP-driven folding catalysis.
  3. Deterministic mass-action kinetic ODE simulation (4-state: Unfolded U, Misfolded trap M,
     Irreversible Aggregate A, Native N; [U]0=10 uM, t=600 s): demonstrates that even when the
     native state N is the thermodynamic global minimum (trivially folded by static structure
     predictors), spontaneous folding collapses into aggregates without chaperone catalysis.

Run:
  python3 submissions/solutions/PROT-40053/artifacts/jakeybakeypants-baseline-audit-prot40053.py

Writes jakeybakeypants-baseline-audit-prot40053-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API fetches and checks pass.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-prot40053-spec-audit/1.0"
RCSB_SEARCH_URL = "https://search.rcsb.org/rcsbsearch/v2/query"

CROSSREF_DOIS = [
    ("Balchin et al. (2020, FEBS Lett. — source)", "10.1002/1873-3468.13844"),
    ("Hartl et al. (2011, Nature — proteostasis)", "10.1038/nature10317"),
    ("Kerner et al. (2005, Cell — GroEL substrates)", "10.1016/j.cell.2005.05.028"),
]


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs, method="POST" if data else "GET")
    with urllib.request.urlopen(req, timeout=25) as resp:
        raw = resp.read()
        if not raw:
            return {"total_count": 0}
        return json.loads(raw.decode("utf-8"))


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": " ".join((msg.get("container-title") or [""])[0].split()),
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def rcsb_count(query_obj: dict[str, Any]) -> int:
    payload = json.dumps({
        "query": query_obj,
        "return_type": "entry",
        "request_options": {"return_counts": True},
    }).encode("utf-8")
    res = fetch_json(RCSB_SEARCH_URL, data=payload, headers={"Content-Type": "application/json"})
    return int(res.get("total_count", 0))


def full_text_node(val: str) -> dict[str, Any]:
    return {"type": "terminal", "service": "full_text", "parameters": {"value": val}}


def integrate_folding_kinetics(
    u0_uM: float,
    k_fold: float,
    k_trap: float,
    k_rescue: float,
    k_agg: float,
    t_total_s: float = 600.0,
    dt: float = 0.05,
) -> dict[str, float]:
    """RK2 integration of U <-> M -> A (bimolecular) and U -> N (native)."""
    u, m, a, n = u0_uM, 0.0, 0.0, 0.0
    steps = int(t_total_s / dt)
    t_half_native: float | None = None

    def derivs(uu: float, mm: float) -> tuple[float, float, float, float]:
        du = -(k_fold + k_trap) * uu + k_rescue * mm
        dm = k_trap * uu - k_rescue * mm - 2.0 * k_agg * mm * mm
        da = 2.0 * k_agg * mm * mm
        dn = k_fold * uu
        return du, dm, da, dn

    for step in range(steps):
        du1, dm1, da1, dn1 = derivs(u, m)
        u_mid = max(0.0, u + 0.5 * dt * du1)
        m_mid = max(0.0, m + 0.5 * dt * dm1)
        du2, dm2, da2, dn2 = derivs(u_mid, m_mid)
        u = max(0.0, u + dt * du2)
        m = max(0.0, m + dt * dm2)
        a = max(0.0, a + dt * da2)
        n = max(0.0, n + dt * dn2)
        if t_half_native is None and n >= 0.5 * u0_uM:
            t_half_native = round((step + 1) * dt, 2)

    return {
        "native_yield_pct": round(100.0 * n / u0_uM, 2),
        "aggregate_yield_pct": round(100.0 * a / u0_uM, 2),
        "misfolded_trap_pct": round(100.0 * m / u0_uM, 2),
        "t_half_native_s": t_half_native if t_half_native is not None else -1.0,
    }


def main() -> int:
    print("=" * 84)
    print("PROT-40053 SPEC AUDIT · CHAPERONE FOLDING CATALYSIS (CROSSREF + PDB + KINETIC ODE)")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:46s} | {m['year']} | cites={m['is_referenced_by_count']:5d} | {m['title'][:42]}")

    chap_or = {
        "type": "group",
        "logical_operator": "or",
        "nodes": [full_text_node("GroEL"), full_text_node("Hsp70"), full_text_node("Hsp90"), full_text_node("chaperonin")],
    }
    pdb_queries: list[tuple[str, dict[str, Any]]] = [
        ("chaperone_all_pdb", chap_or),
        (
            "chaperone_client_complexes_pdb",
            {
                "type": "group",
                "logical_operator": "and",
                "nodes": [
                    chap_or,
                    {"type": "group", "logical_operator": "or", "nodes": [full_text_node("substrate"), full_text_node("client")]},
                ],
            },
        ),
        (
            "chaperone_post_2024_pdb",
            {
                "type": "group",
                "logical_operator": "and",
                "nodes": [
                    chap_or,
                    {
                        "type": "terminal",
                        "service": "text",
                        "parameters": {
                            "attribute": "rcsb_accession_info.initial_release_date",
                            "operator": "greater_or_equal",
                            "value": "2024-01-01T00:00:00Z",
                        },
                    },
                ],
            },
        ),
    ]
    pdb_counts: dict[str, int] = {}
    print("-" * 84)
    for name, q in pdb_queries:
        c = rcsb_count(q)
        pdb_counts[name] = c
        print(f"  RCSB PDB | {name:34s} = {c:7d}")

    # Kinetic partitioning simulation at [U]0 = 10 uM over 600 s
    spontaneous = integrate_folding_kinetics(
        u0_uM=10.0, k_fold=0.01, k_trap=0.08, k_rescue=0.002, k_agg=0.02, t_total_s=600.0
    )
    chaperone_catalyzed = integrate_folding_kinetics(
        u0_uM=10.0, k_fold=0.04, k_trap=0.08, k_rescue=0.25, k_agg=0.001, t_total_s=600.0
    )
    print("-" * 84)
    print("  Kinetic partitioning ODE ([U]0=10 uM, t=600 s, native N is global thermodynamic minimum):")
    print(f"    Spontaneous (no chaperone):   Native={spontaneous['native_yield_pct']:5.1f}% | Aggregate={spontaneous['aggregate_yield_pct']:5.1f}% | t_1/2={spontaneous['t_half_native_s']} s")
    print(f"    ATP-chaperone catalyzed:      Native={chaperone_catalyzed['native_yield_pct']:5.1f}% | Aggregate={chaperone_catalyzed['aggregate_yield_pct']:5.1f}% | t_1/2={chaperone_catalyzed['t_half_native_s']} s")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "PROT-40053",
        "crossref_literature": lit,
        "rcsb_pdb_counts": pdb_counts,
        "kinetic_partitioning_simulation": {
            "initial_unfolded_uM": 10.0,
            "duration_s": 600.0,
            "spontaneous_no_chaperone": spontaneous,
            "atp_chaperone_catalyzed": chaperone_catalyzed,
            "native_yield_lift_pct_pts": round(chaperone_catalyzed["native_yield_pct"] - spontaneous["native_yield_pct"], 2),
        },
    }
    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-prot40053-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    ok = (
        len(lit) == len(CROSSREF_DOIS)
        and pdb_counts["chaperone_all_pdb"] > 500
        and spontaneous["native_yield_pct"] < 25.0
        and chaperone_catalyzed["native_yield_pct"] > 85.0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
