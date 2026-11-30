#!/usr/bin/env python3
"""Deterministic anti-loophole audit & plane-spanner check for FORM-20048.

Audits Bose & Smid (2013), "On plane geometric spanners: A survey and open
problems" (Computational Geometry, doi:10.1016/j.comgeo.2013.04.002) against
its catalog spec (tier1_formal / exact_numeric_verifier, Algorithms & TOC).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Unbounded MST stretch on a 40-point regular circle (exact stretch = 39.0)
   and Chew's sqrt(2) = 1.414214 lower-bound witness on a 42-point Delaunay
   triangulation (vs low empirical random-set average stretch).
3) Non-planar vs plane spanner loophole on a 28-point Euclidean instance
   (seed 20048): an unguarded greedy t=1.2 spanner (without crossing rejection)
   achieves max_stretch <= 1.2 while introducing many non-planar crossings,
   whereas MST gives crossings=0 with huge worst-case stretch, and true plane
   greedy t=1.6 preserves crossings=0 with bounded stretch.
"""

from __future__ import annotations

import heapq
import json
import math
import random
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1016/j.comgeo.2013.04.002"
SEED = 20048


def fetch_json(url: str, timeout: float = 15.0) -> dict[str, Any]:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_live_metadata() -> dict[str, Any]:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    query = urllib.parse.urlencode(
        {
            "search_query": 'all:"plane geometric spanner" OR all:"Delaunay triangulation" AND all:"spanning ratio"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
    arxiv_hits: list[dict[str, str]] = []
    try:
        req = urllib.request.Request(
            f"https://export.arxiv.org/api/query?{query}",
            headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
        )
        with urllib.request.urlopen(req, timeout=15.0) as resp:
            xml_data = resp.read().decode("utf-8")
        root = ET.fromstring(xml_data)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        arxiv_hits = [
            {
                "id": (e.findtext("atom:id", "", ns) or "").strip(),
                "title": " ".join((e.findtext("atom:title", "", ns) or "").split()),
            }
            for e in root.findall("atom:entry", ns)
        ]
    except Exception as exc:
        arxiv_hits = [{"error": str(exc)}]

    return {
        "crossref": {
            "title": cr.get("title", [""])[0],
            "journal": cr.get("container-title", [""])[0],
            "published_parts": cr.get("published", {}).get("date-parts", [[]])[0],
            "type": cr.get("type"),
            "is_referenced_by_count": cr.get("is-referenced-by-count"),
        },
        "openalex": {
            "id": oa.get("id"),
            "type": oa.get("type"),
            "cited_by_count": oa.get("cited_by_count"),
            "topics": [
                {
                    "id": t.get("id", "").rsplit("/", 1)[-1],
                    "name": t.get("display_name"),
                    "subfield": t.get("subfield", {}).get("display_name"),
                }
                for t in oa.get("topics", [])[:3]
            ],
        },
        "arxiv_related": arxiv_hits,
    }


def dist(p: tuple[float, float], q: tuple[float, float]) -> float:
    return math.hypot(p[0] - q[0], p[1] - q[1])


def segments_properly_intersect(
    a: tuple[float, float],
    b: tuple[float, float],
    c: tuple[float, float],
    d: tuple[float, float],
) -> bool:
    """True iff open segments (a,b) and (c,d) cross strictly in their interiors."""
    if a == c or a == d or b == c or b == d:
        return False

    def cross(o: tuple[float, float], u: tuple[float, float], v: tuple[float, float]) -> float:
        return (u[0] - o[0]) * (v[1] - o[1]) - (u[1] - o[1]) * (v[0] - o[0])

    c1, c2 = cross(a, b, c), cross(a, b, d)
    c3, c4 = cross(c, d, a), cross(c, d, b)
    return (c1 * c2 < -1e-12) and (c3 * c4 < -1e-12)


def graph_stats(
    pts: list[tuple[float, float]], edges: list[tuple[int, int]]
) -> dict[str, Any]:
    n = len(pts)
    adj: list[list[tuple[int, float]]] = [[] for _ in range(n)]
    deg = [0] * n
    for u, v in edges:
        w = dist(pts[u], pts[v])
        adj[u].append((v, w))
        adj[v].append((u, w))
        deg[u] += 1
        deg[v] += 1

    crossings = 0
    for i in range(len(edges)):
        u1, v1 = edges[i]
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if len({u1, v1, u2, v2}) < 4:
                continue
            if segments_properly_intersect(pts[u1], pts[v1], pts[u2], pts[v2]):
                crossings += 1

    stretches = []
    for s in range(n):
        d_arr = [1e18] * n
        d_arr[s] = 0.0
        pq = [(0.0, s)]
        while pq:
            du, u = heapq.heappop(pq)
            if du > d_arr[u]:
                continue
            for v, w in adj[u]:
                if du + w < d_arr[v]:
                    d_arr[v] = du + w
                    heapq.heappush(pq, (d_arr[v], v))
        for t in range(s + 1, n):
            eu = dist(pts[s], pts[t])
            stretches.append(d_arr[t] / eu)

    return {
        "n_edges": len(edges),
        "max_degree": max(deg),
        "crossings": crossings,
        "mean_stretch": round(sum(stretches) / len(stretches), 4),
        "worst_case_stretch": round(max(stretches), 5),
    }


def spanner_audit() -> dict[str, Any]:
    # 1) Regular 40-gon MST exact stretch = 39.0
    n_c = 40
    circle_40 = [
        (math.cos(2.0 * math.pi * i / n_c), math.sin(2.0 * math.pi * i / n_c))
        for i in range(n_c)
    ]
    mst_circle = [(i, i + 1) for i in range(n_c - 1)]
    mst_circle_stats = graph_stats(circle_40, mst_circle)

    # 2) 42-point Delaunay sqrt(2) lower-bound witness
    pts_dt = [
        (
            math.cos(math.pi * k / 40) * (1.0 - 0.001 * math.sin(math.pi * k / 40)),
            math.sin(math.pi * k / 40) * (1.0 - 0.001 * math.sin(math.pi * k / 40)),
        )
        for k in range(41)
    ]
    pts_dt.append((0.0, -1.0))

    def circumcircle_contains(a, b, c, d) -> bool:
        ax, ay = a[0] - d[0], a[1] - d[1]
        bx, by = b[0] - d[0], b[1] - d[1]
        cx, cy = c[0] - d[0], c[1] - d[1]
        orient = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        det = (
            (ax * ax + ay * ay) * (bx * cy - cx * by)
            - (bx * bx + by * by) * (ax * cy - cx * ay)
            + (cx * cx + cy * cy) * (ax * by - bx * ay)
        )
        return det > 1e-12 if orient > 0 else det < -1e-12

    n_dt = len(pts_dt)
    dt_edges_set: set[tuple[int, int]] = set()
    for i in range(n_dt):
        for j in range(i + 1, n_dt):
            for k in range(j + 1, n_dt):
                a, b, c = pts_dt[i], pts_dt[j], pts_dt[k]
                if abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) < 1e-12:
                    continue
                if not any(
                    circumcircle_contains(a, b, c, pts_dt[m])
                    for m in range(n_dt)
                    if m not in (i, j, k)
                ):
                    for u, v in ((i, j), (j, k), (i, k)):
                        dt_edges_set.add((min(u, v), max(u, v)))
    dt_circle_stats = graph_stats(pts_dt, sorted(dt_edges_set))

    # 3) Random 28-point set comparing MST, non-planar greedy (t=1.2), and plane greedy (t=1.6)
    rng = random.Random(SEED)
    pts28 = [(rng.random(), rng.random()) for _ in range(28)]
    all_pairs = sorted(
        (dist(pts28[u], pts28[v]), u, v)
        for u in range(28)
        for v in range(u + 1, 28)
    )

    def build_greedy(t_bound: float, enforce_planar: bool) -> list[tuple[int, int]]:
        edges: list[tuple[int, int]] = []
        adj: list[list[tuple[int, float]]] = [[] for _ in range(28)]
        for w, u, v in all_pairs:
            if enforce_planar and any(
                segments_properly_intersect(pts28[u], pts28[v], pts28[a], pts28[b])
                for a, b in edges
            ):
                continue
            # Shortest path from u to v
            d_arr = [1e18] * 28
            d_arr[u] = 0.0
            pq = [(0.0, u)]
            while pq:
                du, x = heapq.heappop(pq)
                if du > d_arr[x] or x == v:
                    continue
                for y, wy in adj[x]:
                    if du + wy < d_arr[y]:
                        d_arr[y] = du + wy
                        heapq.heappush(pq, (d_arr[y], y))
            if d_arr[v] > t_bound * w:
                edges.append((u, v))
                adj[u].append((v, w))
                adj[v].append((u, w))
        return edges

    # Kruskal MST
    parent = list(range(28))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    mst28: list[tuple[int, int]] = []
    for _, u, v in all_pairs:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            mst28.append((u, v))

    return {
        "regular_40gon_mst": mst_circle_stats,
        "circle_42pt_delaunay_lower_bound": dt_circle_stats,
        "random_28pt_mst": graph_stats(pts28, mst28),
        "random_28pt_unguarded_nonplanar_greedy_t1_2": graph_stats(
            pts28, build_greedy(1.2, enforce_planar=False)
        ),
        "random_28pt_plane_greedy_t1_6": graph_stats(
            pts28, build_greedy(1.6, enforce_planar=True)
        ),
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20048",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "spanner_audit": spanner_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()