#!/usr/bin/env python3
"""Spec audit & deterministic cosmology loophole check for ARXP-30001.

Queries live arXiv Atom API and Crossref REST API for P. J. E. Peebles (2003),
"Open Problems in Cosmology" (astro-ph/0311435v1), audits the catalog entry in
web/data/shards/physical-sciences.json, and evaluates exact FLRW integrals and
vacuum-energy scale ratios demonstrating why the umbrella essay cannot be
graded by an unparameterized exact_numeric_verifier without ARXP-30001-B1.
"""

from __future__ import annotations

import json
import math
import pathlib
import re
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET

ARXIV_API = "https://export.arxiv.org/api/query?id_list=astro-ph/0311435v1"
CROSSREF_API = "https://api.crossref.org/works/10.1016/j.nuclphysbps.2004.11.001"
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
    title = " ".join((entry.findtext("atom:title", default="", namespaces=ns)).split())
    summary = " ".join((entry.findtext("atom:summary", default="", namespaces=ns)).split())
    published = entry.findtext("atom:published", default="", namespaces=ns)
    comment = entry.findtext("arxiv:comment", default="", namespaces=ns)
    authors = [
        a.findtext("atom:name", default="", namespaces=ns)
        for a in entry.findall("atom:author", ns)
    ]
    primary_cat_el = entry.find("arxiv:primary_category", ns)
    primary_cat = primary_cat_el.attrib.get("term", "") if primary_cat_el is not None else ""
    return {
        "arxiv_id": "astro-ph/0311435v1",
        "title": title,
        "authors": authors,
        "published": published,
        "primary_category": primary_cat,
        "comment": comment,
        "abstract_chars": len(summary),
    }


def fetch_crossref_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        CROSSREF_API,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        payload = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": payload.get("DOI"),
        "container_title": (payload.get("container-title") or [None])[0],
        "published_date_parts": (payload.get("published") or {}).get("date-parts"),
        "is_referenced_by_count": payload.get("is-referenced-by-count"),
    }


def audit_catalog_entry() -> dict[str, object]:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    prob = next(p for p in shard if p["id"] == "ARXP-30001")
    stmt = prob["statement"]
    verif = prob["verification"]
    verifier_dir = REPO_ROOT / verif["verifier_repo"]
    numeric_tokens = re.findall(r"(?<![A-Za-z0-9])\d+(?:\.\d+)?(?![A-Za-z0-9])", stmt)
    return {
        "problem_id": prob["id"],
        "statement_chars": len(stmt),
        "numeric_tokens_in_statement": numeric_tokens,
        "tier": verif["tier"],
        "adapter": verif["adapter"],
        "verifier_repo": verif["verifier_repo"],
        "verifier_repo_exists": verifier_dir.exists(),
    }


def simpson(fn, a: float, b: float, n: int = 4000) -> float:
    if n % 2 != 0:
        n += 1
    h = (b - a) / n
    s = fn(a) + fn(b)
    for i in range(1, n):
        s += (4.0 if i % 2 == 1 else 2.0) * fn(a + i * h)
    return s * h / 3.0


def flrw_e(z: float, om: float, ol: float) -> float:
    ok = 1.0 - om - ol
    return math.sqrt(om * (1.0 + z) ** 3 + ok * (1.0 + z) ** 2 + ol)


def dimless_dl(z: float, om: float, ol: float) -> float:
    ok = 1.0 - om - ol
    chi = simpson(lambda zp: 1.0 / flrw_e(zp, om, ol), 0.0, z, n=2000)
    if abs(ok) < 1e-12:
        dm = chi
    elif ok > 0.0:
        rk = math.sqrt(ok)
        dm = math.sinh(rk * chi) / rk
    else:
        rk = math.sqrt(-ok)
        dm = math.sin(rk * chi) / rk
    return (1.0 + z) * dm


def dimless_age_h0t0(om: float, ol: float) -> float:
    # Substitute u = 1 / (1 + z) in [0, 1] so z in [0, inf) maps to u in (0, 1].
    def integrand(u: float) -> float:
        if u <= 1e-12:
            return 0.0
        z = 1.0 / u - 1.0
        return 1.0 / (u * flrw_e(z, om, ol))

    return simpson(integrand, 0.0, 1.0, n=4000)


def physics_loophole_checks() -> dict[str, object]:
    models = {
        "flat_lcdm_om025": (0.25, 0.75),
        "open_cdm_om025": (0.25, 0.0),
        "eds_om100": (1.0, 0.0),
    }
    dl_results: dict[str, dict[str, float]] = {}
    age_results: dict[str, float] = {}
    for name, (om, ol) in models.items():
        dl_results[name] = {
            f"z={z}": round(dimless_dl(z, om, ol), 6) for z in (0.1, 0.5, 1.0)
        }
        age_results[name] = round(dimless_age_h0t0(om, ol), 6)

    # Low-z degeneracy vs high-z separation and H0 rescaling loophole:
    dl_flat_01 = dimless_dl(0.1, 0.25, 0.75)
    dl_open_01 = dimless_dl(0.1, 0.25, 0.0)
    dl_flat_10 = dimless_dl(1.0, 0.25, 0.75)
    dl_open_10 = dimless_dl(1.0, 0.25, 0.0)
    h0_rescaled_ratio = dl_open_10 / dl_flat_10

    # Vacuum energy scale discrepancy (Peebles Sec. 2.3):
    c = 299_792_458.0
    hbar = 1.054_571_817e-34
    g_newton = 6.67430e-11
    mpc_in_m = 3.085677581491367e22
    h0_si = 70_000.0 / mpc_in_m
    omega_lambda = 0.75
    rho_lambda = (3.0 * h0_si**2 / (8.0 * math.pi * g_newton)) * omega_lambda
    rho_planck = c**5 / (hbar * g_newton**2)
    log10_discrepancy = math.log10(rho_planck / rho_lambda)

    return {
        "dimensionless_luminosity_distance_H0dL_over_c": dl_results,
        "dimensionless_age_H0t0": age_results,
        "flat_vs_open_dL_rel_diff_z0.1_pct": round(100.0 * (dl_flat_01 - dl_open_01) / dl_open_01, 3),
        "flat_vs_open_dL_rel_diff_z1.0_pct": round(100.0 * (dl_flat_10 - dl_open_10) / dl_open_10, 3),
        "h0_rescaling_factor_matching_dL_at_z1_open_to_flat": round(h0_rescaled_ratio, 6),
        "rho_lambda_kg_m3": float(f"{rho_lambda:.6e}"),
        "rho_planck_kg_m3": float(f"{rho_planck:.6e}"),
        "vacuum_energy_log10_discrepancy": round(log10_discrepancy, 2),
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
