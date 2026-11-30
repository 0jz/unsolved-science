#!/usr/bin/env python3
"""Spec audit & Palatini vs. metric f(R) loophole check for ARXP-30003.

Queries live arXiv metadata (1409.3370v1) and Crossref REST API, audits the
catalog entry in web/data/shards/physical-sciences.json (truncation to 359/926
chars, missing verifier_repo), and evaluates the Palatini f(R) vacuum trace
degeneracy, metric-vs-Palatini PPN gamma discrepancy, and WEP Eotvos parameter.
"""

from __future__ import annotations

import html
import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1409.3370v1"
CROSSREF_SEARCH_URL = (
    "https://api.crossref.org/works?"
    "query.title=Open+problems+in+gravitational+physics&query.author=Capozziello&rows=2"
)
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
        "arxiv_id": "1409.3370v1",
        "title": titles[0] if titles else "",
        "authors": authors,
        "citation_date": dates[0] if dates else "",
        "subjects": subjects,
        "full_abstract_chars": len(abstract),
        "full_abstract": abstract,
    }


def fetch_crossref_related() -> list[dict[str, object]]:
    req = urllib.request.Request(
        CROSSREF_SEARCH_URL,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        items = json.loads(resp.read().decode("utf-8"))["message"]["items"]
    return [
        {
            "doi": item.get("DOI"),
            "title": (item.get("title") or [None])[0],
            "is_referenced_by_count": item.get("is-referenced-by-count"),
        }
        for item in items
    ]


def audit_catalog_entry(full_abstract_chars: int) -> dict[str, object]:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    prob = next(p for p in shard if p["id"] == "ARXP-30003")
    stmt = prob["statement"]
    verif = prob["verification"]
    verifier_dir = REPO_ROOT / verif["verifier_repo"]
    numeric_tokens = re.findall(r"(?<![A-Za-z0-9])\d+(?:\.\d+)?(?![A-Za-z0-9])", stmt)
    return {
        "problem_id": prob["id"],
        "statement_chars": len(stmt),
        "truncated_ellipsis": stmt.endswith("..."),
        "retained_abstract_pct": round(100.0 * len(stmt) / full_abstract_chars, 2),
        "numeric_tokens_in_statement": numeric_tokens,
        "tier": verif["tier"],
        "adapter": verif["adapter"],
        "verifier_repo": verif["verifier_repo"],
        "verifier_repo_exists": verifier_dir.exists(),
    }


def palatini_and_ppn_checks() -> dict[str, object]:
    # Palatini f(R) = R + alpha * R^2 - 2 * Lambda in vacuum (T = 0):
    # Trace equation: f'(R)*R - 2*f(R) = (1 + 2*alpha*R)*R - 2*(R + alpha*R^2 - 2*Lambda)
    #                                  = 4*Lambda - R = 0  ==>  R_0 = 4*Lambda for ALL alpha!
    lam = 1.0
    r0 = 4.0 * lam
    trace_residuals = {}
    for alpha in (0.0, 0.1, 1.0, 10.0, 100.0):
        f_val = r0 + alpha * r0**2 - 2.0 * lam
        fp_val = 1.0 + 2.0 * alpha * r0
        residual = fp_val * r0 - 2.0 * f_val
        trace_residuals[f"alpha={alpha}"] = residual

    # PPN gamma comparison without chameleon screening:
    # Metric f(R) (omega_BD = 0 scalar-tensor equivalent) => gamma_PPN = (1 + omega_BD)/(2 + omega_BD) = 0.5
    # GR / vacuum Palatini f(R) => gamma_PPN = 1.0
    # Cassini Shapiro time-delay bound: |gamma_PPN - 1| < 2.3e-5
    omega_bd_metric_fr = 0.0
    gamma_metric_fr_unscreened = (1.0 + omega_bd_metric_fr) / (2.0 + omega_bd_metric_fr)
    gamma_palatini_vacuum = 1.0
    cassini_bound = 2.3e-5

    # Eotvos WEP ratio eta(A,B) = 2 |r_A - r_B| / (r_A + r_B), r_i = m_g,i / m_i,i
    # Baseline test: MICROSCOPE bound ~ 1e-15 vs hypothetical delta_r = 1e-12 violation
    r_a = 1.0
    r_b = 1.0 + 1e-12
    eta_example = 2.0 * abs(r_a - r_b) / (r_a + r_b)

    return {
        "palatini_quadratic_vacuum_R0_for_Lambda1": r0,
        "palatini_vacuum_trace_residuals_across_alpha": trace_residuals,
        "gamma_ppn_unscreened_metric_fR": gamma_metric_fr_unscreened,
        "gamma_ppn_palatini_vacuum": gamma_palatini_vacuum,
        "cassini_gamma_minus_1_bound": cassini_bound,
        "metric_fR_violates_cassini_factor": round(abs(gamma_metric_fr_unscreened - 1.0) / cassini_bound, 1),
        "example_wep_eotvos_eta_at_1e-12_coupling": float(f"{eta_example:.6e}"),
    }


def main() -> None:
    arxiv_meta = fetch_arxiv_metadata()
    report = {
        "arxiv": arxiv_meta,
        "crossref_related": fetch_crossref_related(),
        "catalog": audit_catalog_entry(int(arxiv_meta["full_abstract_chars"])),
        "physics_checks": palatini_and_ppn_checks(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
