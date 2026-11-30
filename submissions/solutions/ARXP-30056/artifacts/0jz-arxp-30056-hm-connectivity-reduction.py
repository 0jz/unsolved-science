#!/usr/bin/env python3
"""Exact integer reduction for the residual Hyper-Zagreb connectivity problem.

ARXP-30056's source resolves the MAXIMUM HM for fixed vertex-connectivity or
edge-connectivity. Its conclusion still leaves open the corresponding MINIMUM
and the extremal-graph characterization. Since

  HM(G) = sum_{uv in E} (d_u + d_v)^2 = sum_v d_v^3 + 2*sum_{uv in E} d_u*d_v,

every instance is an integer optimization over degree multiplicities subject to
kappa(G)=k or lambda(G)=l. This artifact enumerates all connected graphs on
3..7 vertices, verifies strict monotonicity under edge addition, and tabulates
exact minimal witnesses for each attainable connectivity value.

Run: python 0jz-arxp-30056-hm-connectivity-reduction.py
"""
from __future__ import annotations

import json
import pathlib
import sys
from collections import Counter

try:
    import networkx as nx
except ImportError as exc:  # pragma: no cover - documented dependency
    raise SystemExit("This artifact requires networkx (pip install networkx): %s" % exc)

OUT = pathlib.Path(__file__).with_name("0jz-arxp-30056-hm-connectivity-report.json")


def degree_pairs(graph: nx.Graph) -> Counter:
    deg = dict(graph.degree())
    return Counter(tuple(sorted((deg[u], deg[v]))) for u, v in graph.edges())


def hm(graph: nx.Graph) -> int:
    deg = dict(graph.degree())
    return sum((deg[u] + deg[v]) ** 2 for u, v in graph.edges())


def record(graph: nx.Graph) -> dict:
    pairs = degree_pairs(graph)
    return {
        "n": graph.number_of_nodes(),
        "m": graph.number_of_edges(),
        "kappa": nx.node_connectivity(graph),
        "lambda": nx.edge_connectivity(graph),
        "hm": hm(graph),
        "edges": sorted([sorted((int(u), int(v))) for u, v in graph.edges()]),
        "degree_pairs": {f"{a},{b}": c for (a, b), c in sorted(pairs.items())},
        "formula_check": sum(d ** 3 for _, d in graph.degree())
                         + 2 * sum(a * b * c for (a, b), c in pairs.items()),
    }


def keep_best(table: dict, key: tuple, rec: dict) -> None:
    if key not in table or rec["hm"] < table[key]["hm"]:
        table[key] = rec


def main() -> int:
    graphs = [
        g for g in nx.graph_atlas_g()
        if 3 <= g.number_of_nodes() <= 7 and nx.is_connected(g)
    ]
    min_kappa: dict[tuple[int, int], dict] = {}
    min_lambda: dict[tuple[int, int], dict] = {}

    for graph in graphs:
        rec = record(graph)
        keep_best(min_kappa, (rec["n"], rec["kappa"]), rec)
        keep_best(min_lambda, (rec["n"], rec["lambda"]), rec)

    tests: list[dict] = []

    def check(name: str, ok: bool, detail: str) -> None:
        tests.append({"test": name, "pass": bool(ok), "detail": detail})

    check(
        "atlas_coverage",
        len(graphs) == 994,
        f"connected graphs on 3..7 vertices: {len(graphs)} (expected 994)",
    )

    formula_failures = [
        rec["edges"] for table in (min_kappa, min_lambda) for rec in table.values()
        if rec["formula_check"] != rec["hm"]
    ]
    check(
        "degree_formula",
        not formula_failures,
        f"HM = sum d^3 + 2*M2 verified on {len(min_kappa) + len(min_lambda)} minimal witnesses",
    )

    mono_checked = 0
    mono_failures = []
    for graph in graphs:
        nodes = list(graph.nodes())
        present = {frozenset(e) for e in graph.edges()}
        for i, u in enumerate(nodes):
            for v in nodes[i + 1:]:
                if frozenset((u, v)) in present:
                    continue
                before = hm(graph)
                trial = graph.copy()
                trial.add_edge(u, v)
                mono_checked += 1
                if hm(trial) <= before:
                    mono_failures.append((graph.number_of_nodes(), u, v))
    check(
        "edge_addition_monotonicity",
        not mono_failures,
        f"HM(G+e) > HM(G) on {mono_checked} non-edge additions; failures: {len(mono_failures)}",
    )

    k1_fail, k2_fail, complete_fail = [], [], []
    for n in range(3, 8):
        path = nx.path_graph(n)
        cycle = nx.cycle_graph(n)
        complete = nx.complete_graph(n)
        p_rec = min_kappa.get((n, 1))
        c_rec = min_kappa.get((n, 2))
        k_rec = min_kappa.get((n, n - 1))
        if p_rec is not None:
            trial = nx.Graph(p_rec["edges"])
            if not nx.is_isomorphic(trial, path):
                k1_fail.append(n)
        if c_rec is not None:
            trial = nx.Graph(c_rec["edges"])
            if not nx.is_isomorphic(trial, cycle):
                k2_fail.append(n)
        if k_rec is not None:
            trial = nx.Graph(k_rec["edges"])
            if not nx.is_isomorphic(trial, complete) or k_rec["hm"] != 2 * n * (n - 1) ** 3:
                complete_fail.append(n)
    check("kappa_1_minimizer_is_path", not k1_fail, f"mismatched n: {k1_fail}")
    check("kappa_2_minimizer_is_cycle", not k2_fail, f"mismatched n: {k2_fail}")
    check(
        "complete_graph_formula",
        not complete_fail,
        "HM(K_n)=2*n*(n-1)^3 and kappa(K_n)=n-1 for 3<=n<=7"
        if not complete_fail else f"mismatched n: {complete_fail}",
    )

    report = {
        "schema": "0jz-arxp-30056-hm-connectivity-v1",
        "problem_id": "ARXP-30056",
        "source": "https://arxiv.org/abs/2605.00044",
        "method": (
            "Exact integer HM evaluation over the degree-pair vector; exhaustive NetworkX "
            "graph-atlas enumeration of connected simple graphs on 3..7 vertices."
        ),
        "known_resolved_by_source": ["maximum HM with fixed vertex-connectivity or edge-connectivity"],
        "open_target": (
            "minimum HM and extremal graphs for connected graphs of fixed order with fixed "
            "vertex-connectivity or edge-connectivity"
        ),
        "exact_minima": {
            "by_vertex_connectivity": {f"{n},{k}": v for (n, k), v in sorted(min_kappa.items())},
            "by_edge_connectivity": {f"{n},{lam}": v for (n, lam), v in sorted(min_lambda.items())},
        },
        "self_tests": tests,
        "all_self_tests_pass": all(t["pass"] for t in tests),
        "status": "finite exhaustive reduction; general-n proof and extremal characterization remain open",
    }
    OUT.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "report": str(OUT),
        "graphs": len(graphs),
        "all_self_tests_pass": report["all_self_tests_pass"],
        "kappa_records": len(min_kappa),
        "lambda_records": len(min_lambda),
    }, ensure_ascii=False))
    return 0 if report["all_self_tests_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
