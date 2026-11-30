"""Exhaust minima of the Euler Sombor index at fixed tree independence number.

Requires Python 3.10+ and NetworkX. Run without arguments for orders 1 through
15, or supply orders, e.g. `python verify.py 17 18 --details`.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from math import isqrt

import networkx as nx


# Independent totals of unlabeled unrooted trees, OEIS A000055 (orders 1–19).
TREE_COUNTS = (0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159,
               7741, 19320, 48629, 123867, 317955)


def independence_number(tree):
    """Tree DP, with the root of each subtree either admitted or excluded."""
    def visit(vertex, parent):
        admitted, excluded = 1, 0
        for child in tree[vertex]:
            if child != parent:
                child_in, child_out = visit(child, vertex)
                admitted += child_out
                excluded += max(child_in, child_out)
        return admitted, excluded

    return max(visit(next(iter(tree)), None))


@cache
def edge_radical(a, b):
    """Return (squarefree radicand, multiplier) for this edge weight."""
    rad = a*a + a*b + b*b
    multiplier, divisor = 1, 2
    while divisor*divisor <= rad:
        while rad % (divisor*divisor) == 0:
            rad //= divisor*divisor
            multiplier *= divisor
        divisor += 1
    return rad, multiplier


def index(tree):
    degree = dict(tree.degree)
    coefficients = Counter()
    for u, v in tree.edges:
        rad, mul = edge_radical(degree[u], degree[v])
        coefficients[rad] += mul
    return tuple(sorted(coefficients.items()))


@cache
def root_bounds(rad, bits):
    scaled = rad << (2*bits)
    lo = isqrt(scaled)
    return lo, lo + int(lo*lo != scaled)


def compare(left, right):
    """Compare exactly. Distinct squarefree radicals are Q-linearly independent."""
    if left == right:
        return 0
    delta = dict(left)
    for rad, coeff in right:
        delta[rad] = delta.get(rad, 0) - coeff
    bits = 8
    while True:
        lower = upper = 0
        for rad, coeff in delta.items():
            lo, hi = root_bounds(rad, bits)
            if coeff < 0:
                lo, hi = hi, lo
            lower += coeff * lo
            upper += coeff * hi
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        bits *= 2


def tree_code(tree):
    """AHU parenthesis encoding rooted at the center, or split at the center edge."""
    def rooted(v, parent):
        children = sorted(rooted(w, v) for w in tree[v] if w != parent)
        return "(" + "".join(children) + ")"

    centers = nx.center(tree)
    if len(centers) == 1:
        return rooted(centers[0], None)
    u, v = centers
    return "[" + "".join(sorted([rooted(u, v), rooted(v, u)])) + "]"


def predicted_shapes(n, k):
    """Construct the predicted extremals, including the star and path cases."""
    if n == 1 or n == 2*k:
        return {tree_code(nx.path_graph(n))}
    if k == 1:
        return {tree_code(nx.star_graph(n - 1))}
    low, high_count = divmod(n - 1, k)
    high_extras = min(k - 2, high_count * low)
    shapes = set()
    for core in nx.nonisomorphic_trees(k):
        for high in combinations(core.nodes, high_count):
            degrees = {v: low + (v in high) for v in core}
            if any(core.degree[v] > degrees[v] for v in core):
                continue
            if sum(core.degree[v] - 1 for v in high) != high_extras:
                continue
            tree = nx.empty_graph(k)
            for u, v in core.edges:
                middle = len(tree)
                tree.add_edge(u, middle)
                tree.add_edge(v, middle)
            for v in core:
                for _ in range(degrees[v] - core.degree[v]):
                    tree.add_edge(v, len(tree))
            assert len(tree) == n
            shapes.add(tree_code(tree))
    return shapes


def predicted_index(n, k):
    """Count edges of each degree pair directly from the proposed formula."""
    if n == 1:
        return ()
    if k == 1:
        edge_types = [(n - 1, 1, n - 1)]
    elif n == 2*k:
        edge_types = [(2, 1, 2), (2, 2, n - 3)]
    else:
        low, high_count = divmod(n - 1, k)
        high_extras = min(k - 2, high_count * low)
        low_extras = k - 2 - high_extras
        edge_types = []
        for degree, count, extras in ((low, k - high_count, low_extras),
                                      (low + 1, high_count, high_extras)):
            connectors = count + extras
            edge_types.extend([(degree, 2, connectors), (degree, 1, degree*count - connectors)])
    coefficients = Counter()
    for a, b, count in edge_types:
        if count:
            assert count > 0
            rad, mul = edge_radical(a, b)
            coefficients[rad] += count * mul
    return tuple(sorted(coefficients.items()))


def minima(n):
    best, shapes, count = {}, {}, 0
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for tree in trees:
        count += 1
        k = n - independence_number(tree)
        value = index(tree)
        ordering = compare(value, best[k]) if k in best else -1
        if ordering < 0:
            best[k] = value
            shapes[k] = {tree_code(tree)}
        elif ordering == 0:
            shapes[k].add(tree_code(tree))
    if n < len(TREE_COUNTS) and count != TREE_COUNTS[n]:
        raise ValueError(f"Unexpected enumeration count for n={n}: {count}")
    return count, best, shapes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", nargs="*", type=int, help="tree orders (default 1 through 15)")
    parser.add_argument("--details", action="store_true", help="print exact indices and all minimizing codes")
    args = parser.parse_args()
    orders = sorted(set(args.orders or range(1, 16)))
    if min(orders) < 1:
        parser.error("supply positive orders")
    total = cells = 0
    for n in orders:
        count, best, shapes = minima(n)
        total += count
        verified = []
        cover_sizes = [0] if n == 1 else range(1, n//2 + 1)
        if set(shapes) != set(cover_sizes):
            raise AssertionError(f"n={n}: unexpected cover sizes {sorted(shapes)}")
        for k in cover_sizes:
            predicted = predicted_shapes(n, k)
            if predicted_index(n, k) != best[k]:
                raise AssertionError(f"n={n}, k={k}: incorrect minimum-value formula")
            if predicted != shapes[k]:
                raise AssertionError(
                    f"n={n}, k={k}: missing minimizers {shapes[k] - predicted}; "
                    f"unexpected predictions {predicted - shapes[k]}")
            verified.append(f"{k}:{len(predicted)}")
            cells += 1
            if (n, k) == (12, 5):
                spider = nx.path_graph(7)
                nx.add_path(spider, [3, 7, 8, 9, 10, 11])
                if shapes[k] != {tree_code(spider)} or best[k] != ((3, 10), (7, 3), (19, 3)):
                    raise AssertionError("Unexpected result for the (12,5) boundary example")
                print("The unique (12,5) minimizer is the spider with arm lengths 3, 3, 5.")
            if args.details:
                print(f"  n={n}, k={k}, coefficients={best[k]}, minimizing codes={sorted(shapes[k])}")
        print(f"n={n}: {count} trees; verified k:number-of-minimizers {', '.join(verified)}", flush=True)
    print(f"Verified all {cells} (n,k) classes among {total} nonisomorphic trees.")


if __name__ == "__main__":
    main()
