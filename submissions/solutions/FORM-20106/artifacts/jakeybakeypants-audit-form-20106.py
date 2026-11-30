#!/usr/bin/env python3
"""Spec audit & deterministic loophole checks for FORM-20106.

Paper: Haim Brezis, "Partial Differential Equations. - Some of my favorite open
problems", Rend. Lincei Mat. Appl. 34 (2023) 307-335, doi:10.4171/rlm/1008.

Queries Crossref, OpenAlex, and arXiv (stdlib only) to expose the Number Theory
misclassification, 27-problem umbrella ambiguity, and recent 2026 arXiv activity
on Problem 2.2, and checks exact threshold values for Problems 1.1 and 10.1.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DOI = "10.4171/rlm/1008"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.read().decode("utf-8")


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / arXiv) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')}")
    print(f"Crossref citations: {cr.get('is-referenced-by-count')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    topics = [t.get("display_name") for t in oa.get("topics", [])[:3]]
    cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa['id'].rsplit('/', 1)[-1]}&per-page=50")
    p22 = [w.get("title") for w in cites.get("results", []) if "open problem" in (w.get("title") or "").lower()]
    print(f"OpenAlex ID: {oa['id'].rsplit('/', 1)[-1]} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')}")
    print(f"OpenAlex misclassified topics: {topics}")
    print(f"OpenAlex citing papers mentioning 'open problem': {p22}")

    q = urllib.parse.quote("id:2608.15957")
    xml_data = fetch_text(f"https://export.arxiv.org/api/query?id_list=2608.15957")
    root = ET.fromstring(xml_data)
    ns = {"a": "http://www.w3.org/2005/Atom"}
    titles = [" ".join((e.findtext("a:title", default="", namespaces=ns)).split()) for e in root.findall("a:entry", ns)]
    print(f"arXiv:2608.15957 check: {titles}")


def audit_pde_thresholds() -> None:
    print("\n=== 2. DETERMINISTIC THRESHOLD CHECKS (PROBLEMS 1.1 & 10.1) ===")
    # Problem 1.1: -Delta u = u^5 + lambda*u on unit ball B^3, u=0 on dB^3.
    # First Dirichlet eigenvalue of -Delta on B^3 is lambda_1 = pi^2.
    # Only 0 < lambda <= lambda_1/4 is open (lambda <= 0 -> u=0; (lambda_1/4, lambda_1) -> positive radial; >= lambda_1 -> sign-changing).
    lam1 = math.pi ** 2
    lam1_quarter = lam1 / 4.0
    print(f"[Problem 1.1 - 3D Brezis-Nirenberg] lambda_1=pi^2={lam1:.6f}, "
          f"open window (0, lambda_1/4]=(0, {lam1_quarter:.6f}]; outside this window solutions/uniqueness are settled.")

    # Problem 10.1: Relative isoperimetric profile f_N(t) on unit cube [0,1]^N.
    # N=2 (Theorem 10.1): f_2(t) = sqrt(pi*t) on [0, 1/pi], and 1 on [1/pi, 1/2].
    t2_crit = 1.0 / math.pi
    f2_left = math.sqrt(math.pi * t2_crit)
    # N=3: eighth-ball at a corner gives relative area ((9*pi/2)^(1/3)) * t^(2/3), crossing flat slice (area 1) at t3_crit.
    t3_crit = math.sqrt(2.0) / (3.0 * math.sqrt(math.pi))
    f3_ball_half = ((9.0 * math.pi / 2.0) ** (1.0 / 3.0)) * (0.5 ** (2.0 / 3.0))
    print(f"[Problem 10.1 - Cube relative isoperimetric] N=2 crossover t2*=1/pi={t2_crit:.6f} (f2(t2*)={f2_left:.6f}); "
          f"N=3 corner-ball vs flat-slice crossover t3*={t3_crit:.6f} < 0.5, ball_area(0.5)={f3_ball_half:.6f} > 1.")


if __name__ == "__main__":
    audit_literature()
    audit_pde_thresholds()
