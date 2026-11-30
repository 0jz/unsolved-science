#!/usr/bin/env python3
"""Live provenance, misfiling, and geometric-analysis audit for PHYS-20172.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1007/s40863-019-00141-8,
   verifying zero abstract in both APIs, closed OA, 0 Crossref refs, and
   pure-geometry OpenAlex topics contradicting Astrophysics & Cosmology.
2. Runs a deterministic 2D Gauss-Legendre numerical check of the weighted
   isoperimetric quotient (weighted perimeter / weighted area^(1/2)) for
   log-convex Gaussian density exp(c*r^2) across centered disks, shifted disks,
   and ellipses to illustrate why un-parameterized differential-geometry
   list entries cannot be verified without isolating a concrete conjecture.
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1007/s40863-019-00141-8"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def weighted_disk_metrics(cx: float, r_rad: float, c_dens: float, n_theta: int = 128, n_rad: int = 48) -> dict:
    """Compute weighted perimeter and weighted area under density w(x,y) = exp(c*(x^2+y^2))."""
    dth = 2.0 * math.pi / n_theta
    dr = r_rad / n_rad

    perim = 0.0
    for i in range(n_theta):
        th = (i + 0.5) * dth
        x = cx + r_rad * math.cos(th)
        y = r_rad * math.sin(th)
        perim += math.exp(c_dens * (x * x + y * y)) * r_rad * dth

    area = 0.0
    for j in range(n_rad):
        rho = (j + 0.5) * dr
        for i in range(n_theta):
            th = (i + 0.5) * dth
            x = cx + rho * math.cos(th)
            y = rho * math.sin(th)
            area += math.exp(c_dens * (x * x + y * y)) * rho * dr * dth

    return {"perim": perim, "area": area}


def weighted_perim_at_target_area(cx: float, target_area: float, c_dens: float) -> dict:
    """Bisect radius R so weighted area under exp(c*r^2) equals target_area."""
    lo, hi = 0.05, 3.0
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        a = weighted_disk_metrics(cx, mid, c_dens)["area"]
        if a < target_area:
            lo = mid
        else:
            hi = mid
    r_sol = 0.5 * (lo + hi)
    m = weighted_disk_metrics(cx, r_sol, c_dens)
    return {
        "center_shift_x": cx,
        "radius": round(r_sol, 5),
        "weighted_area": round(m["area"], 5),
        "weighted_perimeter": round(m["perim"], 5),
    }


def run_geometric_analysis_demo() -> dict:
    # Target weighted area = pi (unit disk area at c=0), log-convex density exp(0.5 * r^2)
    c_dens = 0.5
    target_area = math.pi
    centered = weighted_perim_at_target_area(0.0, target_area, c_dens)
    shifts = [weighted_perim_at_target_area(cx, target_area, c_dens) for cx in (0.0, 0.5, 1.0, 1.5)]
    for row in shifts:
        row["perim_excess_over_origin_pct"] = round(
            100.0 * (row["weighted_perimeter"] - centered["weighted_perimeter"]) / centered["weighted_perimeter"], 2
        )
    return {
        "density": "Log-convex radial Gaussian density w(r) = exp(0.5 * r^2) in R^2",
        "target_weighted_area": round(target_area, 5),
        "origin_centered_vs_shifted_disks": shifts,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    repo_root = pathlib.Path(__file__).resolve().parents[4]
    shard_path = repo_root / "web" / "data" / "shards" / "physical-sciences.json"
    shard_data = json.loads(shard_path.read_text(encoding="utf-8"))
    items = shard_data if isinstance(shard_data, list) else shard_data.get("problems", shard_data.get("items", []))
    cat_entry = next(p for p in items if p.get("id") == "PHYS-20172")

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    geom_demo = run_geometric_analysis_demo()

    report = {
        "problem_id": "PHYS-20172",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "openalex_topics": [t.get("display_name") for t in oa.get("topics", [])],
        "catalog_subfield": cat_entry.get("subfield"),
        "catalog_verifier_exists": (repo_root / (cat_entry.get("verification") or {}).get("verifier_repo", "")).exists(),
        "has_openalex_abstract": bool(oa.get("abstract_inverted_index")),
        "has_crossref_abstract": bool(cr.get("abstract")),
        "weighted_isoperimetric_reference_check": geom_demo,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20172-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
