#!/usr/bin/env python3
"""Rebuild finite cellular covers and certify their X and Z distances by graph cycles."""

import argparse
from collections import Counter
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def graph(supports, n):
    endpoints = [[] for _ in range(n)]
    for vertex, support in enumerate(supports):
        assert len(support) == len(set(support))
        for edge in support:
            endpoints[edge].append(vertex)
    assert all(len(edge) == 2 for edge in endpoints)
    adjacency = [[] for _ in supports]
    for edge, (u, v) in enumerate(endpoints):
        adjacency[u].append((v, edge))
        adjacency[v].append((u, edge))
    assert all(len({v for v, _ in rows}) == len(rows) for rows in adjacency)
    return endpoints, adjacency


def orient_face(endpoints, face):
    incident = {}
    for edge in face:
        for vertex in endpoints[edge]:
            incident.setdefault(vertex, []).append(edge)
    assert all(len(edges) == 2 for edges in incident.values())
    at = start = min(incident)
    edge = min(incident[start])
    orbit = []
    for _ in face:
        u, v = endpoints[edge]
        assert at in (u, v)
        orbit.append((edge, at == u))
        at = v if at == u else u
        edge = next(e for e in incident[at] if e != edge)
    assert at == start and {edge for edge, _ in orbit} == set(face)
    return orbit


def lift(base, voltages, degree):
    if degree == 12:
        # Lower two bits are the binary component. The quotient is ternary.
        def shift(sheet, voltage, forward=True):
            sign = 1 if forward else -1
            return ((sheet % 4) ^ (voltage % 4)) + 4 * ((sheet // 4 + sign * (voltage // 4)) % 3)
    elif degree & (degree - 1):
        def shift(sheet, voltage, forward=True):
            return (sheet + voltage if forward else sheet - voltage) % degree
    else:
        def shift(sheet, voltage, forward=True):
            return sheet ^ voltage

    x, z = base["X"], base["Z"]
    endpoints, _ = graph(x, len(voltages))
    x_rows = [[] for _ in range(degree * len(x))]
    for edge, ((u, v), voltage) in enumerate(zip(endpoints, voltages)):
        for sheet in range(degree):
            qubit = degree * edge + sheet
            x_rows[degree * u + sheet].append(qubit)
            x_rows[degree * v + shift(sheet, voltage)].append(qubit)
    z_rows = []
    for support in z:
        boundary = orient_face(endpoints, support)
        for initial in range(degree):
            sheet = initial
            row = []
            for edge, forward in boundary:
                if forward:
                    row.append(degree * edge + sheet)
                    sheet = shift(sheet, voltages[edge])
                else:
                    sheet = shift(sheet, voltages[edge], False)
                    row.append(degree * edge + sheet)
            assert sheet == initial
            z_rows.append(sorted(row))
    return x_rows, z_rows


def echelon(rows):
    pivots = {}
    for row in rows:
        row = reduce_row(row, pivots)
        if row:
            pivots[row.bit_length() - 1] = row
    return pivots


def reduce_row(row, pivots):
    while row:
        lead = row.bit_length() - 1
        if lead not in pivots:
            break
        row ^= pivots[lead]
    return row


def simple_cycles(graph_rows, cutoff):
    for root in range(len(graph_rows)):
        def search(vertex, visited, qubits):
            for neighbor, edge in graph_rows[vertex]:
                if neighbor == root and len(qubits) >= 2 and visited[1] < vertex:
                    yield [*qubits, edge]
                elif neighbor > root and neighbor not in visited and len(qubits) + 1 < cutoff:
                    yield from search(neighbor, [*visited, neighbor], [*qubits, edge])
        yield from search(root, [root], [])


def cycle_distances(own, opposite, n, cutoff):
    _, graph_rows = graph(opposite, n)
    span = echelon(sum(1 << edge for edge in row) for row in own)
    counts = Counter()
    witnesses = {}

    for support in simple_cycles(graph_rows, cutoff):
        if reduce_row(sum(1 << e for e in support), span):
            length = len(support)
            counts[length] += 1
            witnesses.setdefault(length, sorted(support))
    return {"certified_through_weight": cutoff, "distance": min(counts) if counts else None,
            "distance_lower_bound": min(counts) if counts else cutoff + 1,
            "nontrivial_simple_cycles": dict(sorted(counts.items())),
            "witness": witnesses.get(min(counts)) if counts else None}


def audit_base(checks, n):
    report = {}
    for source, other in (("X", "Z"), ("Z", "X")):
        _, adjacency = graph(checks[source], n)
        faces = {sum(1 << edge for edge in row) for row in checks[other]}
        span = echelon(faces)
        counts = Counter()
        for support in simple_cycles(adjacency, 7):
            mask = sum(1 << edge for edge in support)
            label = "logical" if reduce_row(mask, span) else "face" if mask in faces else "other_trivial"
            counts[f"{len(support)}_{label}"] += 1
        report[source] = dict(sorted(counts.items()))
    return report


def certify(base, params, degree):
    n = degree * len(params["edge_voltages"])
    x, z = lift(base, params["edge_voltages"], degree)
    x_basis, z_basis = [echelon(sum(1 << edge for edge in row) for row in checks)
                        for checks in (x, z)]
    assert all((a & b).bit_count() % 2 == 0 for a in x_basis.values() for b in z_basis.values())
    rx, rz = len(x_basis), len(z_basis)
    # In a binary graph incidence matrix with two ones per column, rank = V − components.
    assert len(x) == rx + 1 and len(z) == rz + 1
    cutoff = params["proof_cutoff"]
    report = {"n": n, "k": n - rx - rz, "rank_X": rx, "rank_Z": rz,
              "max_check_weight": max(map(len, x + z)), "degree_per_basis": 2,
              "distance": {"X": cycle_distances(x, z, n, cutoff),
                           "Z": cycle_distances(z, x, n, cutoff)}}
    return x, z, report


def emit_payload(path, x, z, report):
    n = report["n"]

    def dense(rows):
        matrix = []
        for row in rows:
            dense_row = [0] * n
            for qubit in row:
                dense_row[qubit] = 1
            matrix.append(dense_row)
        return matrix

    claimed = min(sector["distance_lower_bound"] for sector in report["distance"].values())
    data = {"name": f"Cellular cover of the {{5,5}} hyperbolic surface, n={n}",
            "H_X": dense(x), "H_Z": dense(z), "max_weight_limit": report["max_check_weight"],
            "claimed_distance": claimed}
    path.write_text(json.dumps(data) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=4)
    parser.add_argument("--base-audit", action="store_true")
    parser.add_argument("--payload", type=Path)
    args = parser.parse_args()
    data = json.loads((ROOT / "base.json").read_text())
    if args.base_audit:
        report = audit_base(data["checks"], 330)
        assert all(counts == {"5_face": 132, "6_logical": 220, "7_logical": 1320}
                   for counts in report.values())
        print(json.dumps(report, indent=2))
        return
    all_params = json.loads((ROOT / "voltages.json").read_text())
    if str(args.degree) not in all_params:
        parser.error("no stored voltages for this cover degree")
    params = all_params[str(args.degree)]
    assert all(0 <= voltage < args.degree for voltage in params["edge_voltages"])
    x, z, report = certify(data["checks"], params, args.degree)
    report["base_blob_sha"] = data["sha"]
    if args.payload:
        emit_payload(args.payload, x, z, report)
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
