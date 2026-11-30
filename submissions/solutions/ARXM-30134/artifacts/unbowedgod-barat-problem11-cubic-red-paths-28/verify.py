#!/usr/bin/env python3
"""Exact checks for the block placement and a 192-vertex simultaneous-switch example."""

from itertools import combinations, product


BLOCK_SIZE = 8


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def check_block_arithmetic():
    """Enumerate all local choices, using that each run meets at most two blocks."""
    offsets = range(BLOCK_SIZE)
    remainders = range(BLOCK_SIZE)
    # A terminal piece consists of the endpoint, uncovered internal vertices,
    # then up to seven internal vertices in its first block.
    short = [n + 3 for n in offsets]
    medium = []
    for remainder, offset in product(remainders, offsets):
        left_gap = remainder // 2
        right_gap = remainder - left_gap
        medium.extend((left_gap + offset + 2, right_gap + 7 - offset + 2))
    long = [offset + 2 for offset in offsets]
    terminal = max(short + medium + long)

    # For two or more blocks, count uncut internal vertices between successive
    # centers. The chosen centers may border a single leftover run of size r.
    inner = [
        (7 - left) + r + right + 1
        for left, r, right in product(offsets, remainders, offsets)
    ]
    small_cycles = [m + 1 for m in range(3, 8)]
    one_block_cycles = [m for m in range(8, 16)]
    unjoined = max(inner + small_cycles + one_block_cycles + [terminal])
    joined = max(a + 2 + b for a, b in product(range(terminal + 1), repeat=2))
    require((terminal, unjoined, joined) == (13, 22, 28), "path arithmetic failed")
    print("Block arithmetic PASS: terminal 13, unjoined 22, through a switch 28 edges")


def cut_size(adj, red):
    return sum(v not in red for u in red for v in adj[u])


def feasible(adj, red):
    return all(
        bool(adj[v] & red) if v in red else len(adj[v] - red) <= 1
        for v in adj
    )


def longest_red_path(adj, red):
    """Visit every oriented simple red path, extending until no vertex can be added."""
    def length_from(v, visited):
        return max(
            (1 + length_from(w, visited | {w}) for w in adj[v] & red - visited),
            default=0,
        )

    return max((length_from(v, {v}) for v in red), default=0)


def check_cubic_example():
    """An explicit cubic graph with a 32-vertex red-core cycle and 32 terminal edges."""
    n = 32
    adj = {(kind, i): set() for kind in ("v", "x", "p", "q", "a", "b") for i in range(n)}

    def add(u, v):
        require(u != v and v not in adj[u], "invalid example edge")
        adj[u].add(v)
        adj[v].add(u)

    for i in range(n):
        add(("v", i), ("v", (i + 1) % n))
        add(("v", i), ("x", i))
        add(("a", i), ("b", i))
        for switch in ("p", "q"):
            for neighbor in ("x", "a", "b"):
                add((switch, i), (neighbor, i))
    require(all(len(neighbors) == 3 for neighbors in adj.values()), "graph is not cubic")
    red = {vertex for vertex in adj if vertex[0] in ("v", "x", "a", "b")}
    require(feasible(adj, red), "starting red-blue partition is infeasible")
    before = longest_red_path(adj, red)
    require(before == 33, "unexpected starting path length")

    # Independently exchanging p_i and q_i fixes the original coloring and
    # all other vertices. One representative covers every candidate choice
    # for a fixed tuple of centers.
    require(all(adj["p", i] == adj["q", i] for i in range(n)), "missing switch symmetry")
    classes = [range(start, start + BLOCK_SIZE) for start in range(0, n, BLOCK_SIZE)]
    worst = 0
    choices = 0
    for selection in product(*classes):
        new_red = red - {("v", i) for i in selection}
        new_red |= {("p", i) for i in selection}
        require(feasible(adj, new_red), f"infeasible switches {selection}")
        worst = max(worst, longest_red_path(adj, new_red))
        choices += 1
    require((choices, worst) == (4096, 15), "unexpected simultaneous-switch results")
    print("Cubic example PASS: 192 vertices, 4096 symmetry classes, maximum path 33 before / 15 after")


def check_extremal_structure(adj, red):
    core = {v for v in red if len(adj[v] & red) >= 2}
    require(all(len(adj[v] & core) <= 2 for v in core), "core degree exceeds two")
    candidates = set()
    for v in core:
        core_neighbors = adj[v] & core
        if len(core_neighbors) != 2:
            continue
        (leaf,) = adj[v] - core_neighbors
        require(leaf in red and adj[leaf] & red == {v}, "missing private red leaf")
        switches = adj[leaf] - {v}
        require(len(switches) == 2 and not (switches & candidates), "shared switch")
        require(all(y not in red and adj[y] <= red for y in switches), "switch sees blue")
        candidates.update(switches)


def check_small_graphs():
    """Enumerate all labeled simple cubic graphs of orders four and six and all colorings."""
    graphs = cuts = 0
    for n in (4, 6):
        vertices = tuple(range(n))
        for edges in combinations(tuple(combinations(vertices, 2)), 3 * n // 2):
            adj = {v: set() for v in vertices}
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            if any(len(neighbors) != 3 for neighbors in adj.values()):
                continue
            candidates = [
                (cut_size(adj, red), len(red), red)
                for flags in product((False, True), repeat=n)
                if feasible(adj, red := {v for v, flag in zip(vertices, flags) if flag})
            ]
            optimum = max((cut, size) for cut, size, _ in candidates)
            for cut, size, red in candidates:
                if (cut, size) == optimum:
                    check_extremal_structure(adj, red)
                    cuts += 1
            graphs += 1
    require(graphs == 71, "unexpected number of cubic graphs")
    print(f"Small graphs PASS: {graphs} labeled cubic graphs, {cuts} extremal colorings checked for core and switch properties")


if __name__ == "__main__":
    check_block_arithmetic()
    check_cubic_example()
    check_small_graphs()
