#!/usr/bin/env python3
"""Reproducible specification & parallel-DFS audit for CS-10018.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state & Robotics misfiling, verifies the ancestor-descendant
(zero-cross-edge) DFS tree invariant separating BFS (in NC^2) from LDFS (P-complete)
and non-lexicographic DFS (in RNC, open in uniform NC), and queries Crossref live.
"""

from __future__ import annotations

import json
import urllib.parse
import urllib.request
from collections import deque
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "CS-10018")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "subfield": entry.get("subfield"),
        "scinet_subfield_id": entry.get("scinet_subfield_id"),
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
        "source_count": len(entry.get("sources", [])),
    }


def is_valid_undirected_dfs_tree(
    n: int, graph_edges: list[tuple[int, int]], tree_edges: list[tuple[int, int]], root: int = 0
) -> tuple[bool, list[tuple[int, int]]]:
    """Undirected spanning tree T is a DFS tree iff every non-tree edge is an ancestor-descendant edge."""
    t_adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in tree_edges:
        t_adj[u].append(v)
        t_adj[v].append(u)
    tin = [-1] * n
    tout = [-1] * n
    timer = 0

    def euler(u: int, p: int) -> None:
        nonlocal timer
        timer += 1
        tin[u] = timer
        for w in t_adj[u]:
            if w != p:
                euler(w, u)
        tout[u] = timer

    euler(root, -1)
    if any(t == -1 for t in tin):
        return False, []

    def is_anc(a: int, b: int) -> bool:
        return tin[a] <= tin[b] and tout[b] <= tout[a]

    cross_edges = []
    for u, v in graph_edges:
        if not (is_anc(u, v) or is_anc(v, u)):
            cross_edges.append((u, v))
    return len(cross_edges) == 0, cross_edges


def bfs_vs_dfs_witness() -> dict:
    # 6-vertex connected graph: 0-1, 0-2, 1-2, 1-3, 2-3, 3-4, 4-5
    edges = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]
    n = 6
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for u in range(n):
        adj[u].sort()

    # BFS tree from 0 (in NC^2 via Boolean matrix squaring)
    seen = [False] * n
    seen[0] = True
    q = deque([0])
    bfs_tree: list[tuple[int, int]] = []
    while q:
        u = q.popleft()
        for w in adj[u]:
            if not seen[w]:
                seen[w] = True
                bfs_tree.append((u, w))
                q.append(w)

    # Lexicographically-first DFS tree from 0 (P-complete, Reif 1985)
    seen_d = [False] * n
    ldfs_tree: list[tuple[int, int]] = []

    def dfs(u: int, order_fn) -> None:
        seen_d[u] = True
        for w in order_fn(adj[u]):
            if not seen_d[w]:
                ldfs_tree.append((u, w))
                dfs(w, order_fn)

    dfs(0, lambda nbrs: nbrs)

    # Alternative (reverse-order) valid DFS tree from 0
    seen_d = [False] * n
    alt_tree: list[tuple[int, int]] = []

    def dfs_alt(u: int) -> None:
        seen_d[u] = True
        for w in reversed(adj[u]):
            if not seen_d[w]:
                alt_tree.append((u, w))
                dfs_alt(w)

    dfs_alt(0)

    bfs_ok, bfs_cross = is_valid_undirected_dfs_tree(n, edges, bfs_tree, 0)
    ldfs_ok, _ = is_valid_undirected_dfs_tree(n, edges, ldfs_tree, 0)
    alt_ok, _ = is_valid_undirected_dfs_tree(n, edges, alt_tree, 0)

    return {
        "graph_edges": edges,
        "bfs_tree_edges": bfs_tree,
        "bfs_is_valid_dfs": bfs_ok,
        "bfs_forbidden_cross_edges": bfs_cross,
        "ldfs_tree_edges": ldfs_tree,
        "ldfs_is_valid_dfs": ldfs_ok,
        "alt_dfs_tree_edges": alt_tree,
        "alt_dfs_is_valid_dfs": alt_ok,
    }


def fetch_crossref(dois: list[str]) -> list[dict]:
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                msg = json.loads(resp.read().decode("utf-8"))["message"]
            title = " ".join((msg.get("title") or [""])[0].split())
            year = (
                msg.get("published-print", {}).get("date-parts", [[None]])[0][0]
                or msg.get("published-online", {}).get("date-parts", [[None]])[0][0]
            )
            results.append(
                {
                    "doi": doi,
                    "status": "ok",
                    "title": title,
                    "year": year,
                    "is_referenced_by_count": msg.get("is-referenced-by-count"),
                }
            )
        except Exception as exc:
            results.append({"doi": doi, "status": f"error: {exc}"})
    return results


def main() -> None:
    report = {
        "repo_check": check_repo_state(),
        "bfs_vs_dfs_witness": bfs_vs_dfs_witness(),
        "crossref_literature": fetch_crossref(
            [
                "10.1016/0020-0190(85)90024-9",  # Reif 1985 (LDFS is P-complete)
                "10.1145/28395.28430",           # Aggarwal & Anderson 1987 (RNC DFS)
            ]
        ),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
