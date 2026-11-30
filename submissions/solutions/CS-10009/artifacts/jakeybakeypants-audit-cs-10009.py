#!/usr/bin/env python3
"""Reproducible specification & graph-theoretic baseline audit for CS-10009.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state & '-leaf powers' LaTeX-strip corruption,
verifies explicit k-leaf root trees (k=2,3,4,5) and chordality obstructions
via exact BFS distances, and queries Crossref/arXiv live.
"""

from __future__ import annotations

import json
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import deque
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "CS-10009")
    verifier_rel = entry["verification"]["verifier_repo"]
    title = entry["title"]
    stmt = entry["statement"]
    return {
        "problem_id": entry["id"],
        "title": title,
        "latex_strip_corruption_detected": ("-leaf powers" in title and "k-leaf" not in title.lower()),
        "corrupted_substring": "-leaf powers" if "-leaf powers" in stmt else None,
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
    }


def bfs_distances(num_nodes: int, tree_edges: list[tuple[int, int]], start: int) -> list[int]:
    adj: list[list[int]] = [[] for _ in range(num_nodes)]
    for u, v in tree_edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [-1] * num_nodes
    dist[start] = 0
    q = deque([start])
    while q:
        cur = q.popleft()
        for nxt in adj[cur]:
            if dist[nxt] == -1:
                dist[nxt] = dist[cur] + 1
                q.append(nxt)
    return dist


def leaf_power_from_tree(
    num_nodes: int, tree_edges: list[tuple[int, int]], leaves: list[int], k: int
) -> tuple[bool, list[tuple[int, int]]]:
    """Verify tree condition & leaf property, then return exact k-leaf power edge list."""
    assert len(tree_edges) == num_nodes - 1
    deg = [0] * num_nodes
    for u, v in tree_edges:
        deg[u] += 1
        deg[v] += 1
    is_valid_leaf_set = all(deg[v] == 1 for v in leaves) and len(bfs_distances(num_nodes, tree_edges, 0)) == num_nodes
    edges = []
    for i, u in enumerate(leaves):
        d = bfs_distances(num_nodes, tree_edges, u)
        for v in leaves[i + 1 :]:
            if d[v] <= k:
                edges.append((u, v))
    return is_valid_leaf_set, sorted(edges)


def has_induced_c4(num_verts: int, edges: list[tuple[int, int]]) -> bool:
    adj = [set() for _ in range(num_verts)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for a in range(num_verts):
        for b in adj[a]:
            if b <= a:
                continue
            for c in adj[b]:
                if c == a or c in adj[a]:
                    continue
                for d in adj[c]:
                    if d != b and d in adj[a] and d not in adj[b]:
                        return True
    return False


def leaf_power_witnesses() -> dict:
    # 1. P4 path (0-1, 1-2, 2-3): NOT a 2-leaf power (contains induced P3), YES a 3-leaf power
    # Tree T_p4: leaves 0,1,2,3; internal nodes 4,5: (0,4), (1,4), (4,5), (5,2), (5,3)
    # Wait: d(0,1)=2, d(1,2)=3, d(2,3)=2, d(0,2)=3 -> that makes 0-2 an edge!
    # To make exact P4 (0-1, 1-2, 2-3) as a 3-leaf power:
    # Tree: 4-5-6 (internal), leaves: (0,4), (1,4), (2,5), (3,6)?
    # Check distances: d(0,1)=2, d(1,2)=3, d(2,3)=3, d(0,2)=3 -> still 0-2!
    # Put 0 at dist 2 from internal node 4: 0-4-5-6-7, leaves 0,(1 at 5),(2 at 6),(3 at 7)?
    # Better: star-like spine 4-5-6-7 with leaves: (0,4), (1,5), (2,6), (3,7)!
    # Distances: d(0,1)=3, d(1,2)=3, d(2,3)=3, d(0,2)=4, d(1,3)=4, d(0,3)=5 -> exact P4 at k=3!
    p4_edges = [(0, 4), (4, 5), (1, 5), (5, 6), (2, 6), (6, 7), (3, 7)]
    ok_p4, g_p4_k2 = leaf_power_from_tree(8, p4_edges, [0, 1, 2, 3], k=2)
    _, g_p4_k3 = leaf_power_from_tree(8, p4_edges, [0, 1, 2, 3], k=3)

    # 2. C4 (0-1, 1-2, 2-3, 3-0) is non-chordal -> never a k-leaf power for ANY k
    c4_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]

    # 3. Concrete separation between k=4 and k=5 on a 5-leaf power (P6 path on leaves 0..5):
    # Spine 6-7-8-9-10-11 with leaves (i, 6+i) gives P6 at k=3, OR caterpillar with depth gives k=5!
    # Spine 6-7-8-9-10, leaves: (0,6), (1,6), (2,8), (3,10), (4,10) at k=4 vs k=5:
    # Let's check distances on spine 5-6-7-8-9 with leaves (0,5),(1,6),(2,7),(3,8),(4,9):
    # Wait: for path P_m on leaves, d(i,i+1) = 3 always, so P_m is 3-leaf power.
    # For a strict 5-leaf vs 4-leaf witness: tree with 4 leaves 0,1,2,3 and spine 4-5-6-7-8:
    # (0,4), (1,5), (2,7), (3,8) -> d(0,1)=3, d(1,2)=4, d(2,3)=3, d(0,2)=5, d(1,3)=5, d(0,3)=6
    # At k=4: edges {(0,1), (1,2), (2,3)} = P4; at k=5: edges {(0,1),(1,2),(2,3),(0,2),(1,3)} (2-path / chordal)!
    sep_tree = [(0, 4), (4, 5), (1, 5), (5, 6), (6, 7), (2, 7), (7, 8), (3, 8)]
    ok_sep, g_sep_k4 = leaf_power_from_tree(9, sep_tree, [0, 1, 2, 3], k=4)
    _, g_sep_k5 = leaf_power_from_tree(9, sep_tree, [0, 1, 2, 3], k=5)

    return {
        "p4_tree_valid": ok_p4,
        "p4_k2_edges": g_p4_k2,
        "p4_k3_edges": g_p4_k3,
        "c4_has_induced_c4": has_induced_c4(4, c4_edges),
        "sep_tree_valid": ok_sep,
        "sep_k4_edges": g_sep_k4,
        "sep_k5_edges": g_sep_k5,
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


def fetch_arxiv(query: str, max_results: int = 3) -> list[dict]:
    url = (
        "https://export.arxiv.org/api/query?"
        + urllib.parse.urlencode({"search_query": query, "start": 0, "max_results": max_results})
    )
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            xml_bytes = resp.read()
        root = ET.fromstring(xml_bytes)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        out = []
        for entry in root.findall("atom:entry", ns):
            arxiv_id = (entry.findtext("atom:id", "", ns) or "").strip()
            title = " ".join((entry.findtext("atom:title", "", ns) or "").split())
            published = (entry.findtext("atom:published", "", ns) or "")[:10]
            out.append({"id": arxiv_id, "published": published, "title": title})
        return out
    except Exception as exc:
        return [{"status": f"error: {exc}"}]


def main() -> None:
    report = {
        "repo_check": check_repo_state(),
        "leaf_power_witnesses": leaf_power_witnesses(),
        "crossref_literature": fetch_crossref(
            [
                "10.1145/1435375.1435386",  # Brandstadt, Le, Sritharan 2008 (4-leaf powers)
                "10.1137/1.9781611977073.58",  # Lafond SODA 2022 (k-leaf powers for constant k)
                "10.1145/3614094",          # Lafond TALG 2023 (k-leaf powers for constant k)
            ]
        ),
        "arxiv_recent": fetch_arxiv('all:"leaf powers" AND all:"polynomial"', max_results=3),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
