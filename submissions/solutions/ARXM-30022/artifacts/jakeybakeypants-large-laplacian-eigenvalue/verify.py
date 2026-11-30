#!/usr/bin/env python3
"""Construct or check an integer certificate for sigma(G) = 1 or sigma(G) >= 2.

Input graph JSON: {"n": 4, "edges": [[0, 1], [1, 2], [2, 3]]}
Vertices are 0 through n-1. See SOLUTION.md for totality and soundness.
"""

import argparse
import json
from pathlib import Path


def graph_from_json(data):
    if not isinstance(data, dict):
        raise ValueError("the graph must be a JSON object")
    n, raw_edges = data["n"], data["edges"]
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    if not isinstance(raw_edges, list):
        raise ValueError("edges must be a JSON array")
    neighbors = [set() for _ in range(n)]
    edges = []
    for edge in raw_edges:
        if not isinstance(edge, (list, tuple)) or len(edge) != 2:
            raise ValueError("each edge must contain two vertex labels")
        u, v = edge
        if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n):
            raise ValueError("edge endpoints must be integer vertex labels in range")
        if u == v or v in neighbors[u]:
            raise ValueError("loops and duplicate edges are excluded")
        neighbors[u].add(v)
        neighbors[v].add(u)
        edges.append((u, v))
    return neighbors, edges


def construct_certificate(neighbors, edges):
    n, m = len(neighbors), len(edges)

    def vector(entries):
        result = [0] * n
        for vertex, value in entries:
            result[vertex] = value
        return result

    def plane(first, second):
        return {"sigma_one": False, "vectors": [vector(first), vector(second)]}

    def star(center, leaves):
        return [(center, len(leaves)), *((leaf, -1) for leaf in leaves)]

    if n == 1:
        return {"sigma_one": True, "kind": "singleton"}
    if m == 0:
        return plane([(0, 1)], [(1, 1)])

    degrees = list(map(len, neighbors))
    v = max(range(n), key=degrees.__getitem__)
    if degrees[v] == m:
        if m == 1 or 2 * m > n:
            return {"sigma_one": True, "kind": "star", "center": v}
        p, q = sorted(neighbors[v])[:2]
        return plane(star(v, neighbors[v]), [(p, 1), (q, -1)])

    d = max(degrees[u] for u in range(n) if u != v)
    if d <= 1:
        first = next(edge for edge in edges if v not in edge)
        second = next(edge for edge in edges if edge != first)
        u, w = first
        p, q = second
        return plane([(u, 1), (w, -1)], [(p, 1), (q, -1)])

    high = [w for w in range(n) if w != v and degrees[w] == d]
    if 2 * m <= n * d:
        w = high[0]
        if w not in neighbors[v]:
            return plane([(v, 1)], [(w, 1)])
        chosen_v = sorted(neighbors[v] - {w})[:d - 1]
        chosen_w = sorted(neighbors[w] - {v})[:d - 1]
        leaves = set(chosen_v) | set(chosen_w)
        size = len(leaves)
        return plane(
            [(v, 1), (w, -1)],
            [(v, size), (w, size), *((u, -2) for u in leaves)],
        )

    high_set = set(high)
    for w in high:
        adjacent_high = neighbors[w] & high_set
        if adjacent_high:
            z = min(adjacent_high)
            return plane([(v, 1)], [(w, 1), (z, -1)])

    for w in high:
        if w not in neighbors[v]:
            chosen = sorted(neighbors[v] & high_set)[:d]
            return plane(star(v, chosen), star(w, neighbors[w]))

    for w in high:
        light_neighbors = sorted(u for u in neighbors[w] if degrees[u] == d - 1)
        if len(light_neighbors) >= 2:
            p, q = light_neighbors[:2]
            return plane([(v, 1)], [(w, 2), (p, -1), (q, -1)])

    raise RuntimeError("degree counting failed to find the two-neighbor witness")


def verify_certificate(neighbors, edges, certificate):
    """Check soundness directly from the graph and certificate with integer arithmetic."""
    n, m = len(neighbors), len(edges)
    if certificate.get("sigma_one") is True:
        if certificate.get("kind") == "singleton":
            return n == 1 and m == 0
        center = certificate.get("center")
        return (
            certificate.get("kind") == "star"
            and type(center) is int
            and 0 <= center < n
            and len(neighbors[center]) == m
            and (m == 1 or 2 * m > n)
        )
    if certificate.get("sigma_one") is not False:
        return False
    vectors = certificate.get("vectors")
    if not isinstance(vectors, list) or len(vectors) != 2:
        return False
    if any(not isinstance(x, list) or len(x) != n for x in vectors):
        return False
    if any(type(entry) is not int for x in vectors for entry in x):
        return False
    x, y = vectors

    def dot(left, right):
        return sum(a * b for a, b in zip(left, right))

    if dot(x, x) * dot(y, y) <= dot(x, y) ** 2:
        return False

    def shifted_form(left, right):
        energy = sum((left[u] - left[v]) * (right[u] - right[v]) for u, v in edges)
        return n * energy - 2 * m * dot(left, right)

    xx, xy, yy = shifted_form(x, x), shifted_form(x, y), shifted_form(y, y)
    return xx >= 0 and yy >= 0 and xx * yy >= xy ** 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("--verify", type=Path, metavar="CERTIFICATE")
    args = parser.parse_args()
    try:
        neighbors, edges = graph_from_json(json.loads(args.graph.read_text()))
        certificate = (
            json.loads(args.verify.read_text())
            if args.verify
            else construct_certificate(neighbors, edges)
        )
        if not isinstance(certificate, dict) or not verify_certificate(neighbors, edges, certificate):
            parser.exit(1, "invalid certificate\n")
    except (KeyError, OSError, TypeError, ValueError) as exc:
        parser.exit(2, f"invalid input: {exc}\n")
    print(json.dumps(certificate))


if __name__ == "__main__":
    main()
