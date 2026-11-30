"""Exact determinant recurrence for ARXC-30028 (nonsingular block graphs).

This artifact reduces the decision "is this block graph nonsingular?" to an
integer recurrence on its block-cut tree, then checks that recurrence against
independent SymPy determinant computations for every connected block graph in
the NetworkX graph atlas on 2..7 vertices.

Run from anywhere:

    python -X utf8 artifacts/0jz-arxc-30028-block-recurrence.py

It rewrites 0jz-arxc-30028-block-report.json next to this file. The generated
report is the verifier-facing artifact; this script is the reproducible proof
checker. No general-n characterization is claimed.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

import networkx as nx
import sympy as sp

MAX_ORDER = 7
REPORT_NAME = "0jz-arxc-30028-block-report.json"


def det_clique(order: int) -> int:
    """det of the adjacency matrix of K_order, with K_0 treated as empty."""
    if order == 0:
        return 1
    if order == 1:
        return 0
    return (order - 1) * (-1) ** (order - 1)


def clique_tree(graph: nx.Graph) -> tuple[list[set[int]], dict[int, list[int]], dict[int, list[int]]]:
    """Return blocks, cuts in each block, and blocks incident to each cut."""
    blocks = [set(component) for component in nx.biconnected_components(graph)]
    cuts = {v for v in graph if sum(v in block for block in blocks) > 1}
    block_cuts = {i: sorted(block & cuts) for i, block in enumerate(blocks)}
    cut_blocks = {v: [i for i, block in enumerate(blocks) if v in block] for v in cuts}
    return blocks, block_cuts, cut_blocks


def combine_clique(core_order: int, branches: list[tuple[int, int]]) -> int:
    """Determinant of a clique core with independent one-vertex attachments.

    Each branch is (D, E), where D is the determinant of the attached subgraph
    including the attachment vertex and E is the determinant after deleting it.
    Expanding over which attachment vertices are deleted from the core gives a
    finite inclusion-exclusion sum with no divisions or approximations.
    """
    total = 0
    for mask in range(1 << len(branches)):
        term = det_clique(core_order - mask.bit_count())
        for i, (det_with_vertex, det_without_vertex) in enumerate(branches):
            term *= det_with_vertex if mask & (1 << i) else det_without_vertex
        total += term
    return total


def determinant_by_clique_tree(graph: nx.Graph) -> int:
    """Exact determinant from the block-cut recurrence."""
    blocks, block_cuts, cut_blocks = clique_tree(graph)

    def visit_block(index: int, parent_cut: int | None) -> tuple[int, int | None]:
        child_cuts = [v for v in block_cuts[index] if v != parent_cut]
        branches = [visit_cut(v, index) for v in child_cuts]
        det_with_block = combine_clique(len(blocks[index]), branches)
        if parent_cut is None:
            return det_with_block, None
        det_without_parent = combine_clique(len(blocks[index]) - 1, branches)
        return det_with_block, det_without_parent

    def visit_cut(vertex: int, parent_block: int) -> tuple[int, int]:
        det_with_vertex, det_without_vertex = 0, 1
        for index in cut_blocks[vertex]:
            if index == parent_block:
                continue
            block_det, block_det_without_cut = visit_block(index, vertex)
            assert block_det_without_cut is not None
            det_with_vertex, det_without_vertex = (
                det_with_vertex * block_det_without_cut + det_without_vertex * block_det,
                det_without_vertex * block_det_without_cut,
            )
        return det_with_vertex, det_without_vertex

    determinant, _ = visit_block(0, None)
    return determinant


def determinant_by_matrix(graph: nx.Graph) -> int:
    """Independent exact determinant of the 0/1 adjacency matrix."""
    nodes = sorted(graph)
    index = {v: i for i, v in enumerate(nodes)}
    matrix = sp.Matrix(
        len(nodes),
        len(nodes),
        lambda i, j: int(graph.has_edge(nodes[i], nodes[j])),
    )
    return int(matrix.det(method="berkowitz"))


def is_block_graph(graph: nx.Graph) -> bool:
    for component in nx.biconnected_components(graph):
        if any(
            u != v and not graph.has_edge(u, v)
            for u, v in itertools.combinations(sorted(component), 2)
        ):
            return False
    return True


def edge_list(graph: nx.Graph) -> list[list[int]]:
    return [sorted(edge) for edge in sorted(tuple(sorted(e)) for e in graph.edges())]


def has_perfect_matching(graph: nx.Graph) -> bool:
    if graph.number_of_nodes() % 2:
        return False
    matching = nx.algorithms.matching.max_weight_matching(graph, maxcardinality=True)
    return 2 * len(matching) == graph.number_of_nodes()


def block_graph_records() -> list[dict]:
    records = []
    for graph in nx.graph_atlas_g():
        order = graph.number_of_nodes()
        if order < 2 or order > MAX_ORDER or not nx.is_connected(graph):
            continue
        if not is_block_graph(graph):
            continue

        recurrence_det = determinant_by_clique_tree(graph)
        matrix_det = determinant_by_matrix(graph)
        blocks, block_cuts, _ = clique_tree(graph)
        cut_memberships = sorted(
            len(cuts) for cuts in block_cuts.values() if len(cuts) > 1
        )
        records.append(
            {
                "order": order,
                "size": graph.number_of_edges(),
                "edges": edge_list(graph),
                "block_sizes": sorted(len(block) for block in blocks),
                "cut_memberships": cut_memberships,
                "is_tree": graph.number_of_edges() == order - 1,
                "is_clique": graph.number_of_edges() == order * (order - 1) // 2,
                "has_perfect_matching": has_perfect_matching(graph),
                "determinant_clique_tree": recurrence_det,
                "determinant_adjacency_matrix": matrix_det,
                "nonsingular": matrix_det != 0,
            }
        )
    return records


def clique_and_star_checks() -> list[dict]:
    checks = []
    for order in range(2, MAX_ORDER + 1):
        graph = nx.complete_graph(order)
        expected = det_clique(order)
        actual = determinant_by_clique_tree(graph)
        checks.append(
            {
                "case": f"K{order}",
                "expected": expected,
                "actual": actual,
                "pass": expected == actual,
            }
        )
    for leaves in range(1, MAX_ORDER):
        graph = nx.star_graph(leaves)
        expected = det_clique(2) if leaves == 1 else 0
        actual = determinant_by_clique_tree(graph)
        checks.append(
            {
                "case": f"K1,{leaves}",
                "expected": expected,
                "actual": actual,
                "pass": actual == expected,
            }
        )
    return checks


def bouquet_checks() -> list[dict]:
    """Exact determinants of cliques sharing one cut vertex, n <= MAX_ORDER."""
    rows = []
    orders = range(2, MAX_ORDER + 1)

    def partitions(total: int, minimum: int):
        if total == 0:
            yield ()
            return
        for first in range(minimum, total + 1):
            for rest in partitions(total - first, first):
                yield (first,) + rest

    for block_count in range(2, MAX_ORDER):
        for extra in range(block_count, MAX_ORDER):
            for sizes in partitions(extra, 1):
                block_sizes = tuple(size + 1 for size in sizes)
                if 1 + sum(size - 1 for size in block_sizes) > MAX_ORDER:
                    continue
                graph = nx.Graph()
                center = 0
                next_vertex = 1
                for size in block_sizes:
                    vertices = [center]
                    for _ in range(size - 1):
                        vertices.append(next_vertex)
                        next_vertex += 1
                    graph.add_nodes_from(vertices)
                    graph.add_edges_from(itertools.combinations(vertices, 2))
                recurrence_det = determinant_by_clique_tree(graph)
                matrix_det = determinant_by_matrix(graph)
                rows.append(
                    {
                        "block_sizes": list(block_sizes),
                        "order": graph.number_of_nodes(),
                        "determinant": recurrence_det,
                        "nonsingular": recurrence_det != 0,
                        "pass": recurrence_det == matrix_det,
                    }
                )
    return rows


def build_report() -> dict:
    records = block_graph_records()
    by_order = {}
    for order in range(2, MAX_ORDER + 1):
        subset = [record for record in records if record["order"] == order]
        by_order[str(order)] = {
            "block_graphs": len(subset),
            "nonsingular": sum(record["nonsingular"] for record in subset),
            "singular": sum(not record["nonsingular"] for record in subset),
        }

    basic_checks = clique_and_star_checks()
    bouquets = bouquet_checks()
    matrix_cross_checks = all(
        record["determinant_clique_tree"] == record["determinant_adjacency_matrix"]
        for record in records
    )
    tree_checks = all(
        (record["nonsingular"] == record["has_perfect_matching"])
        for record in records
        if record["is_tree"]
    )

    self_tests = {
        "all_clique_tree_determinants_match_sympy": matrix_cross_checks,
        "clique_and_star_formulas": all(check["pass"] for check in basic_checks),
        "tree_perfect_matching_equivalence": tree_checks,
        "bouquet_determinants_match_sympy": all(row["pass"] for row in bouquets),
        "records_nonempty": bool(records),
    }
    if not all(self_tests.values()):
        raise SystemExit(f"self-test failure: {self_tests}")

    return {
        "problem_id": "ARXC-30028",
        "title": "Nonsingular Block Graphs: An Open Problem",
        "contribution": "exact determinant recurrence and finite order 2..7 classification",
        "status_scope": "finite certificates only; general-n characterization remains open",
        "method": {
            "core_identity": "For a clique with independent subgraphs glued at distinct vertices, the determinant is sum_S det(K_(c-|S|)) prod_{i in S} D_i prod_{i not in S} E_i, where S ranges over subsets of attachment vertices, D_i is the determinant including attachment i, and E_i is the determinant after deleting attachment i.",
            "cut_identity": "For several branches glued at one cut vertex, start from (D,E)=(0,1) and fold each branch (D_i,E_i) with (D*E_i + E*D_i, E*E_i).",
            "verification": "Every recurrence determinant is cross-checked against the exact Berkowitz determinant of the 0/1 adjacency matrix.",
        },
        "dependencies": {
            "networkx": nx.__version__,
            "sympy": sp.__version__,
        },
        "max_order": MAX_ORDER,
        "counts_by_order": by_order,
        "self_tests": self_tests,
        "basic_checks": basic_checks,
        "bouquet_butterflies": bouquets,
        "records": records,
        "interpretation": {
            "singular_stars": "Every ordinary star K1,r through r=6 is singular.",
            "cliques": "Every K_n for 2 <= n <= 7 is nonsingular with determinant (n-1)(-1)^(n-1).",
            "trees": "Every tested tree is nonsingular exactly when it has a perfect matching.",
            "bouquets": "Clique bouquets sharing one cut vertex are not uniformly singular; the exact determinant depends on the block sizes, so the withdrawn draft's blanket conjectures cannot be used as a verifier.",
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
