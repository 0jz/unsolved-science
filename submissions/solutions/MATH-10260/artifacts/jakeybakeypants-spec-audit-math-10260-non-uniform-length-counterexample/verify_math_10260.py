"""Verification script for MATH-10260 spec audit.

Demonstrates concrete specification loopholes in:
  "Is it true that out of all bipartite graphs, crown graphs require
   longest word-representants?"

1. Missing k-uniformity constraint: under minimum unrestricted word length
   L(G), the edgeless 4-vertex bipartite graph E_4 has L(E_4) = 7, whereas
   the 4-vertex crown graph H_{2,2} = 2K_2 has L(H_{2,2}) = 6 (strictly
   shorter). Meanwhile, under k-uniformity, all 41 labeled bipartite graphs
   on 4 vertices have representation number R(G) = 2 (uniform length 8), so
   H_{2,2} does not strictly exceed other 4-vertex bipartite graphs either.
2. Missing vertex-count quantifier (|V| = 2n): without fixing |V(G)|,
   larger bipartite graphs such as E_m (L(E_m) = 2m - 1, 2-uniform length 2m)
   trivially exceed any fixed crown graph H_{n,n}.
"""

import itertools
from collections import Counter


def graph_edges_from_word(word, n):
    seen = [False] * n
    for ch in word:
        seen[ch] = True
    if not all(seen):
        return None
    edges = []
    for u in range(n):
        for v in range(u + 1, n):
            prev = -1
            alt = True
            for ch in word:
                if ch == u or ch == v:
                    if ch == prev:
                        alt = False
                        break
                    prev = ch
            if alt:
                edges.append((u, v))
    return tuple(edges)


def is_bipartite(edges, n):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n
    for start in range(n):
        if color[start] == -1:
            color[start] = 0
            stack = [start]
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        stack.append(v)
                    elif color[v] == color[u]:
                        return False
    return True


def gen_k_uniform(n, k):
    counts = [k] * n
    word = []

    def backtrack():
        if len(word) == n * k:
            yield tuple(word)
            return
        for sym in range(n):
            if counts[sym] > 0:
                counts[sym] -= 1
                word.append(sym)
                yield from backtrack()
                word.pop()
                counts[sym] += 1

    yield from backtrack()


def main():
    n = 4
    all_pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    all_bipartite = set()
    for r in range(len(all_pairs) + 1):
        for edges in itertools.combinations(all_pairs, r):
            if is_bipartite(edges, n):
                all_bipartite.add(edges)
    assert len(all_bipartite) == 41, f"Expected 41 labeled bipartite graphs, got {len(all_bipartite)}"

    min_len = {}
    witness_unrestricted = {}
    for length in range(n, 8):
        for word in itertools.product(range(n), repeat=length):
            edges = graph_edges_from_word(word, n)
            if edges is not None and edges in all_bipartite and edges not in min_len:
                min_len[edges] = length
                witness_unrestricted[edges] = word

    assert len(min_len) == 41, f"Not all 41 graphs found by length 7: {len(min_len)}"

    uniform_r2 = set()
    for word in gen_k_uniform(n, 2):
        edges = graph_edges_from_word(word, n)
        if edges is not None and edges in all_bipartite:
            uniform_r2.add(edges)
    assert len(uniform_r2) == 41, "Expected all 41 bipartite graphs to be 2-uniform representable"

    h22 = ((0, 3), (1, 2))
    e4 = ()
    c4 = ((0, 1), (0, 3), (1, 2), (2, 3))
    p4 = ((0, 1), (1, 2), (2, 3))
    k13 = ((0, 1), (0, 2), (0, 3))

    assert min_len[h22] == 6
    assert min_len[e4] == 7

    dist = dict(sorted(Counter(min_len.values()).items()))
    max_len_bipartite = max(min_len.values())
    print("=== Exhaustive Verification on |V| = 4 Bipartite Graphs ===")
    print(f"Total labeled bipartite graphs on 4 vertices: {len(all_bipartite)}")
    print(f"Unrestricted min-length L(G) distribution: {dist}")
    print(f"All 41 have 2-uniform representation (R(G)=2, uniform length=8): {len(uniform_r2) == 41}")
    print(f"Unrestricted min length L(H_{{2,2}}) [2K_2]: {min_len[h22]} (witness: {witness_unrestricted[h22]})")
    print(f"Unrestricted min length L(C_4):            {min_len[c4]} (witness: {witness_unrestricted[c4]})")
    print(f"Unrestricted min length L(P_4):            {min_len[p4]} (witness: {witness_unrestricted[p4]})")
    print(f"Unrestricted min length L(K_{{1,3}}):        {min_len[k13]} (witness: {witness_unrestricted[k13]})")
    print(f"Unrestricted min length L(E_4) [4K_1]:     {min_len[e4]} (witness: {witness_unrestricted[e4]})")
    print(f"Max unrestricted L(G) over |V|=4 bipartite: {max_len_bipartite} (exceeds L(H_{{2,2}})={min_len[h22]})")
    print("COUNTEREXAMPLE CONFIRMED: L(E_4) = 7 > 6 = L(H_{2,2}) under unrestricted word length.")


if __name__ == "__main__":
    main()
