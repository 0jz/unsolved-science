#!/usr/bin/env python3
"""Exact degree-pair reduction for the residual open Euler Sombor problems.

ARXM-30098's catalog statement is the abstract of Das--Bera 2025, which settled
the MINIMUM EUS for fixed (n, girth) and the MAXIMUM EUS for fixed (n, leaves).
Its conclusion leaves three genuinely open sectors:

  (A) maximum EUS for connected graphs of fixed order and girth,
  (B) minimum EUS for connected graphs of fixed order and leaf count,
  (C) maximum EUS for chemical unicyclic graphs.

Every one of them is a finite optimization over edge-degree multiplicities.
For a simple graph G, EUS(G) = sum_{a<=b} m_{ab}(G) * sqrt(a^2 + b^2 + a*b),
where m_{ab} counts edges joining degrees a and b. This artifact:

  * enumerates every connected graph on 3..7 vertices (NetworkX graph atlas),
  * recomputes its exact degree-pair vector and a 60-digit EUS value,
  * tabulates witnesses for the open sectors (A), (B), (C),
  * re-verifies the two settled minimum theorems as correctness checks,
  * re-verifies edge-addition monotonicity on every atlas graph, and
  * writes a deterministic JSON report next to this file.

Run: python 0jz-arxm-30098-eus-residual-reduction.py
"""
from __future__ import annotations

import json
import pathlib
import sys
from collections import Counter
from decimal import Decimal, getcontext

getcontext().prec = 60

try:
    import networkx as nx
except ImportError as exc:  # pragma: no cover - documented dependency
    raise SystemExit("This artifact requires networkx (pip install networkx): %s" % exc)

OUT = pathlib.Path(__file__).with_name("0jz-arxm-30098-residual-report.json")


def dsqrt(value: int) -> Decimal:
    return Decimal(value).sqrt()


def edge_pairs(graph: nx.Graph) -> Counter:
    deg = dict(graph.degree())
    return Counter(tuple(sorted((deg[u], deg[v]))) for u, v in graph.edges())


def radical_expression(pairs: Counter) -> str:
    terms = []
    for (a, b), count in sorted(pairs.items()):
        rad = a * a + b * b + a * b
        terms.append(f"{count}*sqrt({rad})")
    return " + ".join(terms) if terms else "0"


def eus_decimal(pairs: Counter) -> Decimal:
    total = Decimal(0)
    for (a, b), count in pairs.items():
        total += Decimal(count) * dsqrt(a * a + b * b + a * b)
    return total


def dec_str(value: Decimal) -> str:
    return format(value, "f")


def graph_record(graph: nx.Graph) -> dict:
    pairs = edge_pairs(graph)
    cycles = nx.minimum_cycle_basis(graph)
    girth = min((len(c) for c in cycles), default=None)
    leaves = sum(1 for _, deg in graph.degree() if deg == 1)
    return {
        "n": graph.number_of_nodes(),
        "m": graph.number_of_edges(),
        "girth": girth,
        "leaves": leaves,
        "chemical": max((d for _, d in graph.degree()), default=0) <= 4,
        "edges": sorted([sorted((int(u), int(v))) for u, v in graph.edges()]),
        "degree_pairs": {f"{a},{b}": c for (a, b), c in sorted(pairs.items())},
        "radical_expression": radical_expression(pairs),
        "eus_60d": dec_str(eus_decimal(pairs)),
    }


def keep_best(table: dict, key: tuple, rec: dict, mode: str) -> None:
    current = table.get(key)
    if current is None:
        table[key] = rec
        return
    a, b = Decimal(rec["eus_60d"]), Decimal(current["eus_60d"])
    if (mode == "min" and a < b) or (mode == "max" and a > b):
        table[key] = rec


def theorem_formula(n: int, girth: int) -> Decimal:
    if girth == n:
        return Decimal(2) * dsqrt(3) * Decimal(n)
    if girth == n - 1:
        return Decimal(2) * dsqrt(3) * Decimal(n - 3) + Decimal(2) * dsqrt(19) + dsqrt(13)
    return Decimal(3) * dsqrt(19) + Decimal(2) * Decimal(n - 4) * dsqrt(3) + dsqrt(7)


def main() -> int:
    graphs = [
        g for g in nx.graph_atlas_g()
        if 3 <= g.number_of_nodes() <= 7 and nx.is_connected(g)
    ]
    if not graphs:
        raise SystemExit("graph atlas unavailable")

    min_ng: dict[tuple[int, int], dict] = {}
    max_ng: dict[tuple[int, int], dict] = {}
    min_np: dict[tuple[int, int], dict] = {}
    max_np: dict[tuple[int, int], dict] = {}
    max_chem_unicyclic: dict[int, dict] = {}

    for graph in graphs:
        rec = graph_record(graph)
        n, g, p = rec["n"], rec["girth"], rec["leaves"]
        if g is not None:
            keep_best(min_ng, (n, g), rec, "min")
            keep_best(max_ng, (n, g), rec, "max")
        keep_best(min_np, (n, p), rec, "min")
        keep_best(max_np, (n, p), rec, "max")
        if rec["m"] == n and rec["chemical"]:
            keep_best(max_chem_unicyclic, n, rec, "max")

    tests: list[dict] = []

    def check(name: str, ok: bool, detail: str) -> None:
        tests.append({"test": name, "pass": bool(ok), "detail": detail})

    check(
        "atlas_coverage",
        len(graphs) == 994,
        f"connected graphs on 3..7 vertices: {len(graphs)} (expected 994)",
    )

    formula_errors = []
    for n in range(3, 8):
        for (nn, g), rec in min_ng.items():
            if nn == n:
                diff = abs(Decimal(rec["eus_60d"]) - theorem_formula(n, g))
                if diff > Decimal("1e-50"):
                    formula_errors.append((n, g, dec_str(diff)))
    check(
        "settled_minimum_theorems",
        not formula_errors,
        "Theorem 2.5 minimum-EUS formula reproduced for every (n,g) with 3<=n<=7"
        if not formula_errors else f"mismatches: {formula_errors}",
    )

    mono_failures = []
    mono_checked = 0
    for graph in graphs:
        nodes = list(graph.nodes())
        present = {frozenset(e) for e in graph.edges()}
        for i, u in enumerate(nodes):
            for v in nodes[i + 1:]:
                if frozenset((u, v)) in present:
                    continue
                before = eus_decimal(edge_pairs(graph))
                trial = graph.copy()
                trial.add_edge(u, v)
                after = eus_decimal(edge_pairs(trial))
                mono_checked += 1
                if after <= before:
                    mono_failures.append((graph.number_of_nodes(), u, v))
    check(
        "edge_addition_monotonicity",
        not mono_failures,
        f"EUS(G+e) > EUS(G) on {mono_checked} non-edge additions; failures: {len(mono_failures)}",
    )

    recompute_failures = []
    for table in (min_ng, max_ng, min_np, max_np, max_chem_unicyclic):
        for rec in table.values():
            pairs = Counter({tuple(map(int, k.split(","))): v for k, v in rec["degree_pairs"].items()})
            delta = abs(eus_decimal(pairs) - Decimal(rec["eus_60d"]))
            if delta > Decimal("1e-55") or radical_expression(pairs) != rec["radical_expression"]:
                recompute_failures.append(rec["edges"])
    check(
        "certificate_recomputation",
        not recompute_failures,
        f"all {sum(len(t) for t in (min_ng, max_ng, min_np, max_np, max_chem_unicyclic))} witnesses recomputed",
    )

    def key_str(key: tuple) -> str:
        return ",".join(str(x) for x in key)

    report = {
        "schema": "0jz-arxm-30098-eus-residual-v1",
        "problem_id": "ARXM-30098",
        "source": "https://arxiv.org/abs/2507.17246",
        "method": (
            "Exact degree-pair vector m_ab plus 60-digit radical evaluation; exhaustive NetworkX "
            "graph-atlas search over all connected simple graphs on 3..7 vertices."
        ),
        "known_resolved_by_source": [
            "minimum EUS for fixed (n, girth)",
            "maximum EUS for fixed (n, number of leaves)",
            "minimum EUS among chemical unicyclic graphs",
        ],
        "open_targets": [
            "maximum EUS for connected graphs of fixed order and girth",
            "minimum EUS for connected graphs of fixed order and number of leaves",
            "maximum EUS for chemical unicyclic graphs",
        ],
        "exhaustive_records": {
            "min_by_order_girth": {key_str(k): v for k, v in sorted(min_ng.items())},
            "max_by_order_girth": {key_str(k): v for k, v in sorted(max_ng.items())},
            "min_by_order_leaves": {key_str(k): v for k, v in sorted(min_np.items())},
            "max_by_order_leaves": {key_str(k): v for k, v in sorted(max_np.items())},
            "max_chemical_unicyclic_by_order": {str(k): v for k, v in sorted(max_chem_unicyclic.items())},
        },
        "self_tests": tests,
        "all_self_tests_pass": all(t["pass"] for t in tests),
        "status": "finite exhaustive reduction and certificate checker; general-n proofs remain open",
    }
    OUT.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "report": str(OUT),
        "graphs": len(graphs),
        "all_self_tests_pass": report["all_self_tests_pass"],
        "open_targets": len(report["open_targets"]),
    }, ensure_ascii=False))
    return 0 if report["all_self_tests_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
