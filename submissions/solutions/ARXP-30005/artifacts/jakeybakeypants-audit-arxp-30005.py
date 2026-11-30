#!/usr/bin/env python3
"""Spec audit & GR curvature-invariant loophole check for ARXP-30005.

Queries live arXiv metadata (1710.02105v1) and Crossref REST API
(10.1088/1402-4896/aa83c1) for Alan A. Coley (2017), "Open problems in
mathematical physics", audits the catalog entry in
web/data/shards/physical-sciences.json, and evaluates exact Schwarzschild
coordinate vs. curvature-invariant singularity diagnostics.
"""

from __future__ import annotations

import html
import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1710.02105v1"
CROSSREF_DOI_URL = "https://api.crossref.org/works/10.1088/1402-4896/aa83c1"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"


def fetch_arxiv_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        ARXIV_ABS_URL,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        page = resp.read().decode("utf-8", errors="replace")

    titles = re.findall(r'name="citation_title"\s+content="([^"]+)"', page)
    authors = re.findall(r'name="citation_author"\s+content="([^"]+)"', page)
    dates = re.findall(r'name="citation_date"\s+content="([^"]+)"', page)
    dois = re.findall(r'name="citation_doi"\s+content="([^"]+)"', page)
    m_abs = re.search(r'<blockquote class="abstract[^"]*">(.*?)</blockquote>', page, re.S)
    abstract = ""
    if m_abs:
        abstract = html.unescape(re.sub(r"<[^>]+>", "", m_abs.group(1)))
        abstract = " ".join(abstract.replace("Abstract:", "", 1).split())

    m_subj = re.search(r'<td class="tablecell subjects">(.*?)</td>', page, re.S)
    subjects = ""
    if m_subj:
        subjects = " ".join(html.unescape(re.sub(r"<[^>]+>", "", m_subj.group(1))).split())

    return {
        "arxiv_id": "1710.02105v1",
        "title": titles[0] if titles else "",
        "authors": authors,
        "citation_date": dates[0] if dates else "",
        "doi": dois[0] if dois else "",
        "subjects": subjects,
        "full_abstract_chars": len(abstract),
        "full_abstract": abstract,
    }


def fetch_crossref_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        CROSSREF_DOI_URL,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": msg.get("DOI"),
        "container_title": (msg.get("container-title") or [None])[0],
        "published_date_parts": (msg.get("published") or {}).get("date-parts"),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def audit_catalog_entry(full_abstract_chars: int) -> dict[str, object]:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    prob = next(p for p in shard if p["id"] == "ARXP-30005")
    stmt = prob["statement"]
    verif = prob["verification"]
    verifier_dir = REPO_ROOT / verif["verifier_repo"]
    numeric_tokens = re.findall(r"(?<![A-Za-z0-9])\d+(?:\.\d+)?(?![A-Za-z0-9])", stmt)
    return {
        "problem_id": prob["id"],
        "catalog_subfield": prob["subfield"],
        "catalog_scinet_subfield_id": prob["scinet_subfield_id"],
        "statement_chars": len(stmt),
        "truncated_ellipsis": stmt.endswith("..."),
        "retained_abstract_pct": round(100.0 * len(stmt) / full_abstract_chars, 2),
        "numeric_tokens_in_statement": numeric_tokens,
        "tier": verif["tier"],
        "adapter": verif["adapter"],
        "verifier_repo": verif["verifier_repo"],
        "verifier_repo_exists": verifier_dir.exists(),
    }


def gr_singularity_loophole_checks() -> dict[str, object]:
    """Compare coordinate g_rr, Ricci scalar R, and Kretschmann K = 48*M^2/r^6 for M=1."""
    m = 1.0
    radii = [2.0001, 2.0, 1.0, 0.1, 0.01]
    samples = {}
    for r in radii:
        denom = 1.0 - 2.0 * m / r
        g_rr: float | str = (
            "diverges_coordinate_singularity"
            if abs(denom) < 1e-15
            else round(1.0 / denom, 4)
        )
        kretschmann = 48.0 * m**2 / (r**6)
        samples[f"r={r}M"] = {
            "g_rr_schwarzschild": g_rr,
            "ricci_scalar_R": 0.0,
            "kretschmann_K": float(f"{kretschmann:.6e}"),
        }
    return {
        "horizon_K_at_r_2M_exact": 3.0 / (4.0 * m**4),
        "radial_curvature_scan_M1": samples,
        "central_vs_horizon_K_ratio_at_r_0.01M": float(
            f"{(48.0 / 0.01**6) / (3.0 / 4.0):.6e}"
        ),
    }


def main() -> None:
    arxiv_meta = fetch_arxiv_metadata()
    report = {
        "arxiv": arxiv_meta,
        "crossref": fetch_crossref_metadata(),
        "catalog": audit_catalog_entry(int(arxiv_meta["full_abstract_chars"])),
        "physics_checks": gr_singularity_loophole_checks(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
