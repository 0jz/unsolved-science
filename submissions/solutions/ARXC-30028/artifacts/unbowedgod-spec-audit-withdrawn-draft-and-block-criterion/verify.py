#!/usr/bin/env python3
"""Exact, standard-library verification for ARXC-30028."""

from fractions import Fraction
from itertools import combinations
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def adjacency(order, blocks):
    matrix = [[0] * order for _ in range(order)]
    for block in blocks:
        require(len(set(block)) == len(block), "Repeated vertex in a block")
        require(all(0 <= v < order for v in block), "Vertex outside the graph")
        for u, v in combinations(block, 2):
            require(matrix[u][v] == 0, "Repeated edge")
            matrix[u][v] = matrix[v][u] = 1
    return matrix


def recover_blocks(matrix):
    """Recover vertex sets of biconnected components with an edge stack."""
    order = len(matrix)
    require(all(len(row) == order for row in matrix), "Nonsquare matrix")
    require(
        all(
            matrix[u][v] in (0, 1)
            and matrix[u][v] == matrix[v][u]
            and (u != v or matrix[u][v] == 0)
            for u in range(order)
            for v in range(order)
        ),
        "Expected a loop-free undirected graph",
    )
    neighbors = [[v for v, edge in enumerate(row) if edge] for row in matrix]
    entry = {}
    low = {}
    stack = []
    blocks = []
    components = 0

    def visit(u, parent):
        entry[u] = low[u] = len(entry)
        for v in neighbors[u]:
            if v == parent:
                continue
            if v not in entry:
                stack.append((u, v))
                visit(v, u)
                low[u] = min(low[u], low[v])
                if low[v] >= entry[u]:
                    block = set()
                    while True:
                        edge = stack.pop()
                        block.update(edge)
                        if edge == (u, v):
                            break
                    blocks.append(tuple(sorted(block)))
            elif entry[v] < entry[u]:
                stack.append((u, v))
                low[u] = min(low[u], entry[v])

    for u in range(order):
        if u not in entry:
            components += 1
            visit(u, None)
            require(not stack, "Unfinished biconnected component")
    return sorted(blocks), components


def determinant(matrix):
    """Bareiss determinant with exact integer division and row pivoting."""
    a = [row[:] for row in matrix]
    size = len(a)
    if size == 0:
        return 1
    divisor = sign = 1
    for col in range(size - 1):
        pivot_row = next((row for row in range(col, size) if a[row][col]), None)
        if pivot_row is None:
            return 0
        if pivot_row != col:
            a[col], a[pivot_row] = a[pivot_row], a[col]
            sign = -sign
        pivot = a[col][col]
        for row in range(col + 1, size):
            for j in range(col + 1, size):
                numerator = pivot * a[row][j] - a[row][col] * a[col][j]
                a[row][j], remainder = divmod(numerator, divisor)
                require(remainder == 0, "Non-exact Bareiss division")
            a[row][col] = 0
        divisor = pivot
    return sign * a[-1][-1]


def rank(matrix):
    """Independent rank calculation by Gaussian elimination over the rationals."""
    a = [list(map(Fraction, row)) for row in matrix]
    pivots = 0
    width = len(a[0]) if a else 0
    for col in range(width):
        pivot_row = next((row for row in range(pivots, len(a)) if a[row][col]), None)
        if pivot_row is None:
            continue
        a[pivots], a[pivot_row] = a[pivot_row], a[pivots]
        pivot = a[pivots][col]
        for row in range(pivots + 1, len(a)):
            if a[row][col]:
                scale = a[row][col] / pivot
                a[row] = [x - scale * y for x, y in zip(a[row], a[pivots])]
        pivots += 1
    return pivots


def incidence_forest(order, blocks):
    tree = [[] for _ in range(order + len(blocks))]
    for index, block in enumerate(blocks, start=order):
        for vertex in block:
            tree[vertex].append(index)
            tree[index].append(vertex)
    return tree


def incidence_determinant(order, blocks):
    """Compute the signed matching sum on the block–vertex incidence forest."""
    tree = incidence_forest(order, blocks)
    seen = set()

    def visit(u, parent):
        require(u not in seen, "Incidence graph contains a cycle")
        seen.add(u)
        weight = len(tree[u]) if u < order else 1
        free, total = 1, weight
        for v in tree[u]:
            if v != parent:
                child_total, child_free = visit(v, u)
                total = total * child_total - free * child_free
                free *= child_total
        return total, free

    return (-1) ** order * prod(
        visit(root, None)[0] for root in range(len(tree)) if root not in seen
    )


def check_graph(label, order, blocks, expected_determinant, expected_rank, components=1):
    matrix = adjacency(order, blocks)
    actual_blocks, actual_components = recover_blocks(matrix)
    require(actual_blocks == sorted(tuple(sorted(b)) for b in blocks), "Incorrect block list")
    require(actual_components == components, "Unexpected component count")
    require(
        all(matrix[u][v] for block in actual_blocks for u, v in combinations(block, 2)),
        "Nonclique block",
    )
    direct = determinant(matrix)
    exact_rank = rank(matrix)
    require(direct == expected_determinant == incidence_determinant(order, actual_blocks),
            f"Determinant mismatch in {label}")
    require(exact_rank == expected_rank, f"Rank mismatch in {label}")
    print(f"{label}: order={order}, blocks={len(blocks)}, det={direct}, "
          f"rank={exact_rank}, nullity={order - exact_rank}")
    return matrix


def mat_vec(matrix, vector):
    return [sum(a * x for a, x in zip(row, vector)) for row in matrix]


def join_with_bridge(left, right, left_root, right_root):
    offset = 1 + max(v for block in left for v in block)
    shifted = tuple(tuple(v + offset for v in block) for block in right)
    return (*left, *shifted, (left_root, offset + right_root))


def nullity_family(arms):
    blocks = []
    for i in range(arms):
        a = 1 + 9 * i
        blocks.append((0, a, a + 1, a + 2))
        for j in range(3):
            leaf = a + 3 + 2 * j
            blocks.append((a + j, leaf, leaf + 1))
    return tuple(blocks)


def main():
    left = ((0, 1, 2), (0, 3, 4), (1, 5, 6))
    right = ((0, 1), (0, 2, 3))
    check_graph("Bridge component H", 7, left, 6, 7)
    check_graph("Bridge component J", 4, right, 1, 4)
    bridged = join_with_bridge(left, right, 2, 1)
    matrix = check_graph("H and J joined at 2--8", 11, bridged, 0, 10)
    bridge_kernel = [1, 1, 1, -1, -1, -1, -1, -1, -2, 1, 1]
    require(not any(mat_vec(matrix, bridge_kernel)), "Incorrect bridge kernel vector")

    matrix = check_graph("Three-arm graph", 28, nullity_family(3), 0, 26)
    arm = [1, 1, 1, -1, -1, -1, -1, -1, -1]
    first = [0] + arm + [-x for x in arm] + [0] * 9
    second = [0] + arm + [0] * 9 + [-x for x in arm]
    require(not any(mat_vec(matrix, first)), "Incorrect first nullity witness")
    require(not any(mat_vec(matrix, second)), "Incorrect second nullity witness")
    require(rank([first, second]) == 2, "Nullity witnesses are dependent")

    check_graph("Single isolated vertex", 1, (), 0, 0)
    check_graph("Disjoint edge and triangle", 5, ((0, 1), (2, 3, 4)), -2, 5, components=2)
    check_graph("Empty graph", 0, (), 1, 0, components=0)
    print("PASS: exact determinant, rational rank, block structure, and kernel checks.")


if __name__ == "__main__":
    main()
