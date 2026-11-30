"""Finite exact reduction for ARXC-30104 (geodetic graph classification).

A graph is geodetic when every pair of vertices is joined by exactly one
shortest path. This artifact reduces that property to a finite pair-by-pair
count of shortest paths and checks each count by two independent NetworkX
routines: nx.all_shortest_paths and a cutoff-bounded nx.all_simple_paths scan.
It classifies every connected graph in the NetworkX graph atlas on 2..7
vertices. No general-n classification is claimed.

Run from anywhere:

    python -X utf8 artifacts/0jz-arxc-30104-geodetic-reduction.py
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

import networkx as nx

MAX_ORDER = 7
REPORT_NAME = "0jz-arxc-30104-geodetic-report.json"


def shortest_path_counts(graph: nx.Graph, u: int, v: int) -> tuple[int, int]:
    """Return counts from two independent enumerations of shortest paths."""
    distance = nx.shortest_path_length(graph, u, v)
    via_bfs = sum(1 for _ in nx.all_shortest_paths(graph, u, v))
    via_simple = sum(
        1
        for path in nx.all_simple_paths(graph, u, v, cutoff=distance)
        if len(path) - 1 == distance
    )
    return via_bfs, via_simple


def is_geodetic(graph: nx.Graph) -> bool:
    for u, v in itertools.combinations(graph, 2):
        via_bfs, via_simple = shortest_path_counts(graph, u, v)
        if via_bfs != via_simple or via_bfs != 1:
            return False
    return True


def edge_list(graph: nx.Graph) -> list[list[int]]:
    return [sorted(edge) for edge in sorted(tuple(sorted(e)) for e in graph.edges())]


def structural_type(graph: nx.Graph) -> str:
    order = graph.number_of_nodes()
    size = graph.number_of_edges()
    if size == order - 1:
        return "tree"
    if size == order * (order - 1) // 2:
        return "complete"
    if size == order and all(degree == 2 for _, degree in graph.degree()):
        return "cycle"
    return "other"


def cycle_parity(graph: nx.Graph) -> str | None:
    if structural_type(graph) != "cycle":
        return None
    return "odd" if graph.number_of_nodes() % 2 else "even"


def connected_atlas_graphs() -> list[nx.Graph]:
    return [
        graph
        for graph in nx.graph_atlas_g()
        if 2 <= graph.number_of_nodes() <= MAX_ORDER and nx.is_connected(graph)
    ]


def classify_all() -> tuple[list[dict], dict]:
    records = []
    counts = {}
    for graph in connected_atlas_graphs():
        order = graph.number_of_nodes()
        slot = counts.setdefault(
            str(order),
            {"connected": 0, "geodetic": 0, "non_geodetic": 0},
        )
        slot["connected"] += 1
        geodetic = is_geodetic(graph)
        slot["geodetic" if geodetic else "non_geodetic"] += 1
        if not geodetic:
            continue

        pair_checks = []
        for u, v in itertools.combinations(graph, 2):
            via_bfs, via_simple = shortest_path_counts(graph, u, v)
            pair_checks.append([u, v, via_bfs, via_simple])
        records.append(
            {
                "order": order,
                "size": graph.number_of_edges(),
                "edges": edge_list(graph),
                "degree_sequence": sorted(dict(graph.degree()).values()),
                "diameter": nx.diameter(graph),
                "structural_type": structural_type(graph),
                "cycle_parity": cycle_parity(graph),
                "unique_shortest_path_checks": pair_checks,
            }
        )
    return records, dict(sorted(counts.items()))


def sanity_checks() -> list[dict]:
    checks = []
    for order in range(2, MAX_ORDER + 1):
        tree = nx.path_graph(order)
        complete = nx.complete_graph(order)
        checks.append(
            {
                "case": f"path P{order}",
                "expected": True,
                "actual": is_geodetic(tree),
                "pass": is_geodetic(tree),
            }
        )
        checks.append(
            {
                "case": f"complete K{order}",
                "expected": True,
                "actual": is_geodetic(complete),
                "pass": is_geodetic(complete),
            }
        )
    for order in range(3, MAX_ORDER + 1):
        cycle = nx.cycle_graph(order)
        expected = order % 2 == 1
        actual = is_geodetic(cycle)
        checks.append(
            {
                "case": f"cycle C{order}",
                "expected": expected,
                "actual": actual,
                "pass": expected == actual,
            }
        )
    return checks


def build_report() -> dict:
    records, counts = classify_all()
    checks = sanity_checks()
    dual_checks_ok = all(
        bfs == simple == 1
        for record in records
        for _, _, bfs, simple in record["unique_shortest_path_checks"]
    )
    self_tests = {
        "dual_shortest_path_enumerations_agree": dual_checks_ok,
        "tree_complete_cycle_sanity": all(check["pass"] for check in checks),
        "records_nonempty": bool(records),
        "counts_match_records": all(
            counts[str(order)]["geodetic"]
            == sum(record["order"] == order for record in records)
            for order in range(2, MAX_ORDER + 1)
        ),
    }
    if not all(self_tests.values()):
        raise SystemExit(f"self-test failure: {self_tests}")

    type_counts = {}
    for order in range(2, MAX_ORDER + 1):
        subset = [record for record in records if record["order"] == order]
        tally = {}
        for record in subset:
            key = record["structural_type"]
            tally[key] = tally.get(key, 0) + 1
        type_counts[str(order)] = tally

    return {
        "problem_id": "ARXC-30104",
        "title": "The Open Problem of Finding a General Classification of Geodetic Graphs",
        "contribution": "exact finite geodetic classification for all connected graphs through order 7",
        "status_scope": "finite certificates only; the general classification remains open",
        "method": {
            "geodetic_test": "For every vertex pair (u,v), count shortest u-v paths with nx.all_shortest_paths and independently with nx.all_simple_paths cutoff at d(u,v). The graph is geodetic exactly when both counts are 1 for every pair.",
            "source_of_graphs": "NetworkX graph atlas (all non-isomorphic graphs through 7 vertices), restricted to connected graphs of order 2..7.",
        },
        "dependencies": {"networkx": nx.__version__},
        "max_order": MAX_ORDER,
        "counts_by_order": counts,
        "geodetic_type_counts": type_counts,
        "self_tests": self_tests,
        "sanity_checks": checks,
        "records": records,
        "interpretation": {
            "trees_and_complete_graphs": "Every tested tree and complete graph is geodetic.",
            "cycles": "Odd cycles are geodetic; even cycles through C6 are not.",
            "milestones": "The order-by-order counts are finite exact classification milestones, not a general-n characterization.",
        },
    }


def main() -> None:
    report = build_report()
    target = Path(__file__).with_name(REPORT_NAME)
    target.write_text(
        json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "report": str(target),
                "records": len(report["records"]),
                "counts_by_order": report["counts_by_order"],
                "self_tests": report["self_tests"],
            },
            ensure_ascii=False,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
