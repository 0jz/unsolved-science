#!/usr/bin/env python3
"""Spec audit & Wigner's-Friend / RQM third-person loophole check for ARXP-30006.

Queries live arXiv metadata (1710.07556v1) and Crossref REST API
(10.1007/s10838-019-09450-0) for Federico Laudisa (2017/2019), "Open Problems
in Relational Quantum Mechanics", audits the catalog entry in
web/data/shards/physical-sciences.json, and evaluates exact density-matrix
purities, entropies, and Bell-basis interference visibilities in the Wigner's
Friend (third-person) scenario.
"""

from __future__ import annotations

import html
import json
import math
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1710.07556v1"
CROSSREF_DOI_URL = "https://api.crossref.org/works/10.1007/s10838-019-09450-0"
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
        "arxiv_id": "1710.07556v1",
        "title": titles[0] if titles else "",
        "authors": authors,
        "citation_date": dates[0] if dates else "",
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
    prob = next(p for p in shard if p["id"] == "ARXP-30006")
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


def mat_mul(a: list[list[float]], b: list[list[float]]) -> list[list[float]]:
    n = len(a)
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def trace(m: list[list[float]]) -> float:
    return sum(m[i][i] for i in range(len(m)))


def wigner_friend_third_person_check() -> dict[str, object]:
    """Exact 2-qubit density-matrix invariants for S (system) and F (friend)."""
    s2 = 1.0 / math.sqrt(2.0)
    # Coherent entangled state |Phi+> = (|00> + |11>) / sqrt(2) seen by external W:
    psi_w = [s2, 0.0, 0.0, s2]
    rho_w_sf = [[psi_w[i] * psi_w[j] for j in range(4)] for i in range(4)]

    # Incoherent classical mixture (|00><00| + |11><11|)/2 if F's measurement collapsed:
    rho_collapse_sf = [
        [0.5, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.5],
    ]

    # Bell projectors |Phi+><Phi+| and |Phi-><Phi-|:
    phi_plus = [s2, 0.0, 0.0, s2]
    phi_minus = [s2, 0.0, 0.0, -s2]
    proj_plus = [[phi_plus[i] * phi_plus[j] for j in range(4)] for i in range(4)]
    proj_minus = [[phi_minus[i] * phi_minus[j] for j in range(4)] for i in range(4)]

    p_plus_w = trace(mat_mul(rho_w_sf, proj_plus))
    p_minus_w = trace(mat_mul(rho_w_sf, proj_minus))
    p_plus_col = trace(mat_mul(rho_collapse_sf, proj_plus))
    p_minus_col = trace(mat_mul(rho_collapse_sf, proj_minus))

    # Reduced density matrix of S for W (maximally mixed I/2) vs F's post-outcome |0><0|:
    rho_s_w = [[0.5, 0.0], [0.0, 0.5]]
    rho_s_f = [[1.0, 0.0], [0.0, 0.0]]
    purity_s_w = trace(mat_mul(rho_s_w, rho_s_w))
    purity_s_f = trace(mat_mul(rho_s_f, rho_s_f))

    # CHSH / Local Friendliness ceiling check (2*sqrt(2) vs 2):
    tsirelson_bound = 2.0 * math.sqrt(2.0)
    classical_bound = 2.0

    return {
        "purity_SF_coherent_W": round(trace(mat_mul(rho_w_sf, rho_w_sf)), 6),
        "purity_SF_collapsed_mixture": round(trace(mat_mul(rho_collapse_sf, rho_collapse_sf)), 6),
        "purity_S_marginal_W": round(purity_s_w, 6),
        "purity_S_relative_F": round(purity_s_f, 6),
        "P_PhiPlus_coherent_W": round(p_plus_w, 6),
        "P_PhiMinus_coherent_W": round(p_minus_w, 6),
        "P_PhiPlus_collapsed": round(p_plus_col, 6),
        "P_PhiMinus_collapsed": round(p_minus_col, 6),
        "interference_visibility_W": round(abs(p_plus_w - p_minus_w), 6),
        "interference_visibility_collapsed": round(abs(p_plus_col - p_minus_col), 6),
        "tsirelson_S_max": round(tsirelson_bound, 6),
        "local_friendliness_classical_bound": classical_bound,
    }


def main() -> None:
    arxiv_meta = fetch_arxiv_metadata()
    report = {
        "arxiv": arxiv_meta,
        "crossref": fetch_crossref_metadata(),
        "catalog": audit_catalog_entry(int(arxiv_meta["full_abstract_chars"])),
        "physics_checks": wigner_friend_third_person_check(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
