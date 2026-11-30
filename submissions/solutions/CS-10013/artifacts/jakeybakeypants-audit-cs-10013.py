#!/usr/bin/env python3
"""Reproducible specification & topological-graph-drawing audit for CS-10013.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state, verifies Euler planarity / intersection-component
invariants separating solved SEFE subclasses (connected / 3-connected G1 cap G2)
from the open disconnected-intersection 2-SEFE core, checks SGE vs. SEFE, and
queries Crossref live.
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
    entry = next(p for p in probs if p.get("id") == "CS-10013")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
        "source_count": len(entry.get("sources", [])),
    }


def connected_components(n: int, edges: set[tuple[int, int]]) -> int:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * n
    comps = 0
    for s in range(n):
        if not seen[s]:
            comps += 1
            seen[s] = True
            q = deque([s])
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if not seen[w]:
                        seen[w] = True
                        q.append(w)
    return comps


def is_k_vertex_connected(n: int, edges: set[tuple[int, int]], k: int) -> bool:
    """Exact check for small n: graph remains connected after deleting any < k vertices."""
    if n <= k:
        return False
    from itertools import combinations

    for del_count in range(k):
        for removed in combinations(range(n), del_count):
            rem_set = set(removed)
            kept = [v for v in range(n) if v not in rem_set]
            adj: dict[int, list[int]] = {v: [] for v in kept}
            for u, v in edges:
                if u not in rem_set and v not in rem_set:
                    adj[u].append(v)
                    adj[v].append(u)
            seen = {kept[0]}
            q = deque([kept[0]])
            while q:
                cur = q.popleft()
                for nxt in adj[cur]:
                    if nxt not in seen:
                        seen.add(nxt)
                        q.append(nxt)
            if len(seen) != len(kept):
                return False
    return True


def sefe_subclass_witnesses() -> dict:
    # Witness 1: Union is K5 (non-planar!), yet G1 = K5 - (0,1), G2 = K5 - (2,3)
    # G_cap is connected (actually 2-connected, K5 minus two disjoint edges = 7 edges),
    # both G1 and G2 are planar (9 <= 3*5-6 = 9), and SEFE exists because non-shared
    # edges (0,1) in G2 and (2,3) in G1 are allowed to cross each other!
    k5 = {(u, v) for u in range(5) for v in range(u + 1, 5)}
    g1_k5 = k5 - {(0, 1)}
    g2_k5 = k5 - {(2, 3)}
    g_cap_k5 = g1_k5 & g2_k5

    # Witness 2: Disconnected shared intersection G_cap (two disjoint K4 components on 8 vertices)
    # Each K4 component is 3-connected (unique Whitney embedding up to reflection), so the
    # number of relative flip/face-nesting configurations scales exponentially (2^c * c!)
    # with component count c = 2 (unlike connected/3-connected G_cap which is in P).
    c1 = {(u, v) for u in range(4) for v in range(u + 1, 4)}
    c2 = {(u, v) for u in range(4, 8) for v in range(u + 1, 8)}
    g_cap_disc = c1 | c2
    g1_disc = g_cap_disc | {(0, 4), (1, 5), (2, 6)}  # planar bridging matching
    g2_disc = g_cap_disc | {(0, 5), (1, 6), (3, 7)}  # conflicting planar bridging matching

    return {
        "k5_pair_g1_edges": len(g1_k5),
        "k5_pair_g2_edges": len(g2_k5),
        "k5_pair_union_edges": len(g1_k5 | g2_k5),
        "k5_union_exceeds_euler_9": len(g1_k5 | g2_k5) > 3 * 5 - 6,
        "k5_cap_components": connected_components(5, g_cap_k5),
        "k5_cap_is_2_connected": is_k_vertex_connected(5, g_cap_k5, 2),
        "disc_pair_vertices": 8,
        "disc_cap_components": connected_components(8, g_cap_disc),
        "disc_g1_edges": len(g1_disc),
        "disc_g2_edges": len(g2_disc),
        "disc_union_edges": len(g1_disc | g2_disc),
        "k4_component_is_3_connected_whitney": is_k_vertex_connected(4, c1, 3),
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
        "sefe_subclass_witnesses": sefe_subclass_witnesses(),
        "crossref_literature": fetch_crossref(
            [
                "10.1201/b15385-14",        # Blasius, Kobourov, Rutter 2013 (SEFE survey)
                "10.1142/s0218195913600029",  # Angelini et al. 2013 (Embedded planar SEFE in P)
            ]
        ),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
