#!/usr/bin/env python3
"""Spec audit & finite-temperature sum-integral check for ARXP-30002.

Queries live arXiv Atom API and Crossref REST API for Jan Moeller & York
Schroeder (2010), "Open problems in hot QCD" (arXiv:1007.1223v1), audits the
catalog entry in web/data/shards/physical-sciences.json, and evaluates exact
finite-temperature 1-loop bosonic tadpole values I_s(T) and Matsubara integral
convergence illustrating the T=0 vs T>0 master-integral loophole and mixed
analytic/numeric evaluation gap.
"""

from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.request
import xml.etree.ElementTree as ET

ARXIV_API = "https://export.arxiv.org/api/query?id_list=1007.1223v1"
CROSSREF_API = "https://api.crossref.org/works/10.1016/j.nuclphysbps.2010.08.046"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"


def fetch_arxiv_metadata() -> dict[str, object]:
    req = urllib.request.Request(ARXIV_API, headers={"User-Agent": "unsolved-science-spec-audit/1.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    ns = {"atom": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}
    entry = root.find("atom:entry", ns)
    if entry is None:
        raise RuntimeError("No entry returned by arXiv API")
    title = " ".join(entry.findtext("atom:title", default="", namespaces=ns).split())
    summary = " ".join(entry.findtext("atom:summary", default="", namespaces=ns).split())
    published = entry.findtext("atom:published", default="", namespaces=ns)
    comment = entry.findtext("arxiv:comment", default="", namespaces=ns)
    journal_ref = entry.findtext("arxiv:journal_ref", default="", namespaces=ns)
    doi = entry.findtext("arxiv:doi", default="", namespaces=ns)
    authors = [a.findtext("atom:name", default="", namespaces=ns) for a in entry.findall("atom:author", ns)]
    categories = [c.attrib.get("term", "") for c in entry.findall("atom:category", ns)]
    primary_el = entry.find("arxiv:primary_category", ns)
    primary_cat = primary_el.attrib.get("term", "") if primary_el is not None else ""
    return {
        "arxiv_id": "1007.1223v1",
        "title": title,
        "authors": authors,
        "published": published,
        "primary_category": primary_cat,
        "categories": categories,
        "comment": comment,
        "journal_ref": journal_ref,
        "doi": doi,
        "abstract_chars": len(summary),
    }


def fetch_crossref_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        CROSSREF_API,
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


def audit_catalog_entry() -> dict[str, object]:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    prob = next(p for p in shard if p["id"] == "ARXP-30002")
    stmt = prob["statement"]
    verif = prob["verification"]
    verifier_dir = REPO_ROOT / verif["verifier_repo"]
    numeric_tokens = re.findall(r"(?<![A-Za-z0-9])\d+(?:\.\d+)?(?![A-Za-z0-9])", stmt)
    return {
        "problem_id": prob["id"],
        "catalog_subfield": prob["subfield"],
        "catalog_scinet_subfield_id": prob["scinet_subfield_id"],
        "statement_chars": len(stmt),
        "numeric_tokens_in_statement": numeric_tokens,
        "tier": verif["tier"],
        "adapter": verif["adapter"],
        "verifier_repo": verif["verifier_repo"],
        "verifier_repo_exists": verifier_dir.exists(),
    }


def zeta_gt1(x: float, terms: int = 20000) -> float:
    return sum(n ** (-x) for n in range(1, terms + 1))


def tadpole_coeff_d3(s: int) -> float | str:
    """Dimensionless coefficient c_s in I_s(T) = c_s * T^(4 - 2s) for d=3."""
    if s == 1:
        # zeta(-1) = -1/12, exact algebraic value quoted in Moeller & Schroeder (2010): T^2 / 12
        zeta_val = -1.0 / 12.0
    elif s == 2:
        return "UV_pole_1_over_epsilon"
    else:
        zeta_val = zeta_gt1(2.0 * s - 3.0)
    pref = 2.0 / ((4.0 * math.pi) ** 1.5)
    gamma_ratio = math.gamma(s - 1.5) / math.gamma(s)
    return pref * gamma_ratio * ((2.0 * math.pi) ** (3.0 - 2.0 * s)) * zeta_val


def simpson_thermal_integral(n_steps: int) -> float:
    """Evaluate int_0^inf r * e^(-2r) / (e^(2r) - 1) dr = (pi^2/6 - 1) / 4? Wait: exact series sum_{k=2}^inf 1/(4*k^2)."""
    # Substitute u = e^(-2r) in (0, 1]: r = -ln(u)/2, dr = -du/(2u)
    # Integrand becomes (-ln(u)/2) * u / (1/u - 1) * (du/(2u)) = (-ln(u)/4) * u / (1 - u) du
    # Since u / (1 - u) = sum_{k=1}^inf u^k and int_0^1 (-ln(u)) u^k du = 1/(k+1)^2,
    # the exact value is (1/4) * sum_{k=1}^inf 1/(k+1)^2 = (pi^2/6 - 1) / 4.
    if n_steps % 2 != 0:
        n_steps += 1
    a, b = 1e-12, 1.0 - 1e-12
    h = (b - a) / n_steps

    def fn(u: float) -> float:
        return -0.25 * math.log(u) * u / (1.0 - u)

    total = fn(a) + fn(b)
    for i in range(1, n_steps):
        total += (4.0 if i % 2 == 1 else 2.0) * fn(a + i * h)
    return total * h / 3.0


def physics_loophole_checks() -> dict[str, object]:
    tadpoles_t_gt_0 = {
        f"I_{s}_coeff_T^(4-2s)": (
            round(val, 10) if isinstance(val, float) else val
        )
        for s in (1, 2, 3, 4, 5)
        for val in [tadpole_coeff_d3(s)]
    }
    tadpoles_t0_dimreg = {f"I_{s}_T0": 0.0 for s in (1, 2, 3, 4, 5)}

    exact_bose_integral = (math.pi**2 / 6.0 - 1.0) / 4.0
    quad_n50 = simpson_thermal_integral(50)
    quad_n500 = simpson_thermal_integral(500)

    return {
        "T0_dimreg_massless_tadpoles": tadpoles_t0_dimreg,
        "T_gt_0_bosonic_tadpoles_d3": tadpoles_t_gt_0,
        "I_1_exact_vs_1_over_12_abs_err": abs(tadpole_coeff_d3(1) - 1.0 / 12.0),
        "bose_thermal_1d_integral_exact": round(exact_bose_integral, 12),
        "bose_thermal_1d_simpson_n50_err": float(f"{abs(quad_n50 - exact_bose_integral):.6e}"),
        "bose_thermal_1d_simpson_n500_err": float(f"{abs(quad_n500 - exact_bose_integral):.6e}"),
    }


def main() -> None:
    report = {
        "arxiv": fetch_arxiv_metadata(),
        "crossref": fetch_crossref_metadata(),
        "catalog": audit_catalog_entry(),
        "physics_checks": physics_loophole_checks(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
