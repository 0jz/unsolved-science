#!/usr/bin/env python3
"""Deterministic spec audit and algorithmic loophole analysis for ARXC-30008.

Fetches live arXiv metadata and HTML structure for arXiv:2504.20539v1
("Randomstrasse101: Open Problems of 2024"), checks local catalog and verifier state,
and computes exact small-instance metrics for Entries 1, 2, and 3 (Matrix Spencer
brute-force discrepancy, Kuramoto n-cycle spurious local minima for n >= 5, and
ellipsoid-fitting linear vs. PSD threshold ratios) to formalize ARXC-30008-B1.
"""
from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request
import xml.etree.ElementTree as ET

ARXIV_API_URL = "https://export.arxiv.org/api/query?id_list=2504.20539"
ARXIV_HTML_URL = "https://arxiv.org/html/2504.20539v1"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]


def fetch_arxiv_metadata(url: str = ARXIV_API_URL) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    ns = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}
    entry = root.find("a:entry", ns)
    if entry is None:
        raise RuntimeError("No entry returned from arXiv API")
    title = " ".join(entry.findtext("a:title", default="", namespaces=ns).split())
    published = entry.findtext("a:published", default="", namespaces=ns)
    authors = [
        " ".join(a.findtext("a:name", default="", namespaces=ns).split())
        for a in entry.findall("a:author", ns)
    ]
    categories = [c.attrib["term"] for c in entry.findall("a:category", ns)]
    primary_el = entry.find("arxiv:primary_category", ns)
    primary_category = primary_el.attrib["term"] if primary_el is not None else (categories[0] if categories else "")
    summary = " ".join(entry.findtext("a:summary", default="", namespaces=ns).split())
    return {
        "arxiv_id": "2504.20539",
        "title": title,
        "published": published,
        "author_count": len(authors),
        "authors": authors,
        "primary_category": primary_category,
        "categories": categories,
        "abstract_char_count": len(summary),
    }


def fetch_anthology_entries(url: str = ARXIV_HTML_URL) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        html = resp.read().decode("utf-8", errors="ignore")
    headings = [
        " ".join(re.sub(r"<[^>]+>", "", h).split())
        for h in re.findall(r"<h[1-4][^>]*>(.*?)</h[1-4]>", html, re.S)
    ]
    entries = [h.replace("&amp;\\&amp;", "&").replace("&amp;", "&") for h in headings if h.startswith("Entry ")]
    has_updates = any(h == "Updates" for h in headings)
    return {
        "anthology_entry_count": len(entries),
        "anthology_entries": entries,
        "has_updates_section": has_updates,
    }


def check_catalog_and_verifier() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    records = json.loads(shard_path.read_text(encoding="utf-8"))
    rec = next((r for r in records if r.get("id") == "ARXC-30008"), None)
    if rec is None:
        raise RuntimeError("ARXC-30008 not found in formal-sciences.json")
    verifier_rel = rec.get("verification", {}).get("verifier_repo", "")
    verifier_path = REPO_ROOT / verifier_rel if verifier_rel else None
    stmt = rec.get("statement", "")
    return {
        "catalog_field": rec.get("field"),
        "catalog_subfield": rec.get("subfield"),
        "catalog_scinet_subfield_id": rec.get("scinet_subfield_id"),
        "catalog_tier": rec.get("verification", {}).get("tier"),
        "catalog_adapter": rec.get("verification", {}).get("adapter"),
        "catalog_verifier_repo": verifier_rel,
        "verifier_repo_exists": bool(verifier_path and verifier_path.exists()),
        "catalog_statement_char_count": len(stmt),
        "catalog_statement_truncated": stmt.endswith("..."),
    }


def matrix_2x2_op_norm(a: float, b: float, c: float) -> float:
    """Exact spectral radius of symmetric 2x2 matrix [[a, b], [b, c]]."""
    tr = a + c
    disc = math.sqrt((a - c) ** 2 + 4.0 * b * b)
    lam1 = 0.5 * (tr + disc)
    lam2 = 0.5 * (tr - disc)
    return max(abs(lam1), abs(lam2))


def compute_loophole_metrics() -> dict:
    # 1. Entry 1 (Matrix Spencer) small-n exact brute-force vs. asymptotic sqrt(n) bound:
    #    For n symmetric 2x2 unit-norm matrices (alternating Pauli Z and X copies),
    #    brute-forcing all 2^n sign assignments trivially achieves optimal discrepancy.
    ms_rows = []
    for n in (4, 6, 8, 10, 12):
        # Half Z = [[1,0],[0,-1]], half X = [[0,1],[1,0]] (each has ||A_i||_op = 1)
        nz = n // 2
        nx = n - nz
        best = float("inf")
        worst = 0.0
        for sz in range(nz + 1):
            # sum_z = 2*sz - nz
            az = 2 * sz - nz
            for sx in range(nx + 1):
                ax = 2 * sx - nx
                norm = matrix_2x2_op_norm(az, ax, -az)
                best = min(best, norm)
                worst = max(worst, norm)
        ms_rows.append({
            "n_matrices": n,
            "d_dim": 2,
            "exact_min_op_norm": round(best, 6),
            "worst_case_op_norm": round(worst, 6),
            "sqrt_n_scale": round(math.sqrt(n), 6),
        })

    # 2. Entry 2 (Global Synchronization): Kuramoto model on n-cycle C_n
    #    1-twist stationary point theta_j = 2*pi*j/n has per-edge alignment cos(2*pi/n)
    #    and smallest nonzero Hessian eigenvalue 4 * cos(2*pi/n) * sin^2(pi/n) > 0 for n >= 5!
    kuramoto_rows = []
    for n in (3, 4, 5, 6, 7, 8, 12):
        edge_cos = math.cos(2.0 * math.pi / n)
        # On C_n with edge weights 1, Hessian at 1-twist is cos(2*pi/n) * L_{C_n};
        # smallest nonzero Laplacian eigenvalue of C_n is 2 - 2*cos(2*pi/n) = 4*sin^2(pi/n).
        min_nonzero_hess_eig = edge_cos * (2.0 - 2.0 * math.cos(2.0 * math.pi / n))
        kuramoto_rows.append({
            "cycle_n": n,
            "twist_1_edge_cos": round(edge_cos, 6),
            "min_nonzero_hessian_eig": round(min_nonzero_hess_eig, 6),
            "spurious_local_min": min_nonzero_hess_eig > 1e-12,
        })

    # 3. Entry 3 (Ellipsoid Fitting): linear DoF d(d+1)/(2*d^2) vs conjectured PSD threshold 1/4
    ellipsoid_rows = []
    for d in (4, 8, 16, 32, 64):
        dof = d * (d + 1) // 2
        ellipsoid_rows.append({
            "d": d,
            "symmetric_matrix_dof": dof,
            "linear_threshold_n_over_d2": round(dof / (d * d), 6),
            "conjectured_psd_threshold_n_over_d2": 0.25,
        })

    return {
        "entry1_matrix_spencer_2x2_zx": ms_rows,
        "entry2_kuramoto_cycle_1twist": kuramoto_rows,
        "entry3_ellipsoid_fitting_ratios": ellipsoid_rows,
    }


def main() -> int:
    arxiv_meta = fetch_arxiv_metadata()
    html_info = fetch_anthology_entries()
    catalog = check_catalog_and_verifier()
    metrics = compute_loophole_metrics()
    report = {
        "problem_id": "ARXC-30008",
        "arxiv_metadata": arxiv_meta,
        "arxiv_html_audit": html_info,
        "catalog_audit": catalog,
        "loophole_metrics": metrics,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
