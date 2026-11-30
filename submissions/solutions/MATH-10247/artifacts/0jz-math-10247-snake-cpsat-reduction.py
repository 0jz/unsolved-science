"""Exact finite snake-in-the-box maxima for MATH-10247.

The snake-in-the-box problem asks for the longest induced path in the
n-dimensional hypercube Q_n. This artifact reduces the problem to a finite
0/1 optimization: choose a vertex subset whose induced subgraph is a path.
A CP-SAT model certifies optimality for n=2..5; exhaustive subset enumeration
independently confirms the maxima for n=2..4. Witness paths are rechecked
directly. No general-n formula is claimed.

Run from anywhere:

    python -X utf8 artifacts/0jz-math-10247-snake-cpsat-reduction.py
"""

from __future__ import annotations

import itertools
import json
from importlib.metadata import version
from pathlib import Path

import networkx as nx
from ortools.sat.python import cp_model

DIMENSIONS = range(2, 6)
BRUTE_FORCE_DIMENSIONS = range(2, 5)
TIME_LIMIT_SECONDS = 300
REPORT_NAME = "0jz-math-10247-snake-report.json"


def hypercube(n: int) -> nx.Graph:
    graph = nx.Graph()
    graph.add_nodes_from(range(1 << n))
    graph.add_edges_from(
        (v, v ^ (1 << bit))
        for v in range(1 << n)
        for bit in range(n)
        if v < (v ^ (1 << bit))
    )
    return graph


def induced_path_vertices(graph: nx.Graph) -> list[int]:
    """Return vertices in path order, or [] if the graph is not a path."""
    nodes = list(graph)
    if not nodes or not nx.is_connected(graph):
        return []
    degrees = dict(graph.degree())
    if sum(degrees.values()) != 2 * (len(nodes) - 1):
        return []
    endpoints = [v for v, degree in degrees.items() if degree == 1]
    if len(endpoints) != 2:
        return []
    if any(degree != 2 for v, degree in degrees.items() if v not in endpoints):
        return []
    order = [endpoints[0]]
    previous = None
    while len(order) < len(nodes):
        candidates = [
            u
            for u in graph.neighbors(order[-1])
            if u != previous and u not in order
        ]
        if len(candidates) != 1:
            return []
        previous, next_vertex = order[-1], candidates[0]
        order.append(next_vertex)
    return order


def solve_dimension(n: int) -> dict:
    graph = hypercube(n)
    vertices = list(graph.nodes())
    edges = sorted(graph.edges())
    model = cp_model.CpModel()

    selected = {v: model.NewBoolVar(f"x{v}") for v in vertices}
    endpoint = {v: model.NewBoolVar(f"z{v}") for v in vertices}
    rank = {v: model.NewIntVar(0, len(vertices) - 1, f"r{v}") for v in vertices}
    model.AddAllDifferent(rank.values())
    chosen_edge = {}
    forward = {}
    backward = {}
    incident = {v: [] for v in vertices}

    for u, v in edges:
        edge_var = model.NewBoolVar(f"y{u}_{v}")
        model.AddBoolAnd([selected[u], selected[v]]).OnlyEnforceIf(edge_var)
        model.AddBoolOr([selected[u].Not(), selected[v].Not(), edge_var])
        chosen_edge[(u, v)] = edge_var
        incident[u].append(edge_var)
        incident[v].append(edge_var)

        fwd = model.NewBoolVar(f"f{u}_{v}")
        bwd = model.NewBoolVar(f"b{u}_{v}")
        model.Add(fwd + bwd == edge_var)
        model.Add(rank[v] == rank[u] + 1).OnlyEnforceIf(fwd)
        model.Add(rank[u] == rank[v] + 1).OnlyEnforceIf(bwd)
        forward[(u, v)] = fwd
        backward[(u, v)] = bwd

    for v in vertices:
        degree = sum(incident[v])
        model.Add(degree == 0).OnlyEnforceIf(selected[v].Not())
        model.Add(degree >= 1).OnlyEnforceIf(selected[v])
        model.Add(degree <= 2).OnlyEnforceIf(selected[v])
        model.Add(endpoint[v] == 0).OnlyEnforceIf(selected[v].Not())
        model.Add(degree == 1).OnlyEnforceIf(endpoint[v])
        model.Add(degree == 2).OnlyEnforceIf([selected[v], endpoint[v].Not()])

    model.Add(sum(endpoint.values()) == 2)
    model.Maximize(sum(selected.values()))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = TIME_LIMIT_SECONDS
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 0
    status = solver.Solve(model)
    if status != cp_model.OPTIMAL:
        raise SystemExit(f"Q{n}: expected OPTIMAL, got {solver.StatusName(status)}")

    witness_set = [v for v in vertices if solver.Value(selected[v])]
    witness_graph = graph.subgraph(witness_set)
    witness_path = induced_path_vertices(witness_graph)
    if not witness_path:
        raise SystemExit(f"Q{n}: CP-SAT witness is not an induced path")

    best = int(solver.ObjectiveValue())
    bound = int(solver.BestObjectiveBound())
    if best != bound or best != len(witness_path):
        raise SystemExit(f"Q{n}: objective/bound/witness mismatch: {best}, {bound}, {len(witness_path)}")

    return {
        "dimension": n,
        "vertices_in_hypercube": len(vertices),
        "edges_in_hypercube": len(edges),
        "status": solver.StatusName(status),
        "objective": best,
        "upper_bound": bound,
        "witness_vertex_count": len(witness_path),
        "witness_edge_count": len(witness_path) - 1,
        "witness_path_integers": witness_path,
        "witness_path_bitstrings": [format(v, f"0{n}b") for v in witness_path],
        "witness_path_edges": [
            [witness_path[i], witness_path[i + 1]]
            for i in range(len(witness_path) - 1)
        ],
        "time_limit_seconds": TIME_LIMIT_SECONDS,
    }


def brute_force_maximum(n: int) -> int:
    graph = hypercube(n)
    vertices = list(graph.nodes())
    best = 0
    for size in range(len(vertices), best, -1):
        found = False
        for subset in itertools.combinations(vertices, size):
            if induced_path_vertices(graph.subgraph(subset)):
                found = True
                break
        if found:
            return size
    return best


def build_report() -> dict:
    solutions = [solve_dimension(n) for n in DIMENSIONS]
    brute = {
        str(n): brute_force_maximum(n)
        for n in BRUTE_FORCE_DIMENSIONS
    }
    brute_checks = {
        str(n): brute[str(n)] == next(
            row["objective"] for row in solutions if row["dimension"] == n
        )
        for n in BRUTE_FORCE_DIMENSIONS
    }
    known_edge_lengths = {2: 2, 3: 4, 4: 7, 5: 13}
    self_tests = {
        "cp_sat_optimal_all_dimensions": all(
            row["status"] == "OPTIMAL"
            and row["objective"] == row["upper_bound"]
            for row in solutions
        ),
        "witness_paths_are_induced_paths": all(
            bool(induced_path_vertices(hypercube(row["dimension"]).subgraph(row["witness_path_integers"])))
            for row in solutions
        ),
        "exhaustive_cross_check_through_dimension_4": all(brute_checks.values()),
        "objectives_are_nondecreasing": all(
            solutions[i]["objective"] <= solutions[i + 1]["objective"]
            for i in range(len(solutions) - 1)
        ),
        "known_edge_lengths_match_oeis_a099155": all(
            row["witness_edge_count"] == known_edge_lengths[row["dimension"]]
            for row in solutions
        ),
    }
    if not all(self_tests.values()):
        raise SystemExit(f"self-test failure: {self_tests}")

    return {
        "problem_id": "MATH-10247",
        "title": "The snake-in-the-box problem",
        "contribution": "CP-SAT optimality certificates for the longest induced path in Q_n, n=2..5",
        "status_scope": "finite exact records only; the general-n optimum remains open",
        "convention": "Length is counted in vertices of the induced path; edge length is one less.",
        "model": {
            "selection": "x_v is true iff vertex v is on the path.",
            "edge_product": "y_uv is true iff x_u and x_v are both true.",
            "degree": "A selected vertex has induced degree 1 or 2; exactly two selected vertices have degree 1.",
            "acyclicity": "Each selected edge joins vertices whose integer ranks differ by exactly one, and ranks are all distinct; a closed cycle with distinct ranks and unit steps is impossible, so with two endpoints the selected subgraph is a single path.",
            "objective": "Maximize the number of selected vertices.",
        },
        "dependencies": {
            "ortools": version("ortools"),
            "networkx": nx.__version__,
        },
        "solver": "CP-SAT, single worker, random_seed=0",
        "solutions": solutions,
        "exhaustive_maxima": brute,
        "exhaustive_checks": brute_checks,
        "known_edge_lengths_oeis_a099155": known_edge_lengths,
        "self_tests": self_tests,
        "interpretation": {
            "finite_records": "Optimal vertex counts are 3, 5, 8, 14 for Q_2, Q_3, Q_4, Q_5; equivalently edge lengths 2, 4, 7, 13, matching OEIS A099155.",
            "next_open_case": "Q_6 and the general-n formula are not addressed here.",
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
                "objectives": {str(r["dimension"]): r["objective"] for r in report["solutions"]},
                "exhaustive_maxima": report["exhaustive_maxima"],
                "self_tests": report["self_tests"],
            },
            ensure_ascii=False,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
