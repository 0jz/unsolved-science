#!/usr/bin/env python3
"""Spec audit & deterministic dynamical loophole checks for FORM-20125.

Paper: John Erik Fornaess and Nessim Sibony, "Some open problems in higher
dimensional complex analysis and complex dynamics", Publicacions Matematiques
45(2):529-547 (2001), doi:10.5565/publmat_45201_11 (diamond OA).

Queries Crossref, OpenAlex, and Semantic Scholar (stdlib only) to document the
54-question multi-field survey (30 in Complex Dynamics + 24 in Several Complex
Variables, including the Jacobian Conjecture), and checks Question 2.12 Standard
Map integrability vs. unbounded accelerator modes and Question 2.3 Henon bounds.
"""

from __future__ import annotations

import json
import math
import urllib.error
import urllib.request

DOI = "10.5565/publmat_45201_11"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / S2) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')} pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")

    try:
        oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
        print(f"OpenAlex ID: {oa['id'].rsplit('/', 1)[-1]} | cited_by_count={oa.get('cited_by_count')} | "
              f"oa_status={oa.get('open_access', {}).get('oa_status')}")
    except urllib.error.HTTPError as exc:
        print(f"OpenAlex HTTP {exc.code} (rate-limited).")

    s2 = fetch_json(
        f"https://api.semanticscholar.org/graph/v1/paper/DOI:{DOI}?fields=title,citationCount,isOpenAccess"
    )
    print(f"Semantic Scholar citationCount={s2.get('citationCount')} | isOpenAccess={s2.get('isOpenAccess')}")


def standard_map_max_p(k: float, theta0: float, p0: float, steps: int = 50) -> float:
    theta, p = theta0, p0
    max_p = abs(p)
    for _ in range(steps):
        theta = (theta + p) % (2.0 * math.pi)
        p = p + k * math.sin(theta)
        max_p = max(max_p, abs(p))
    return max_p


def audit_dynamical_checks() -> None:
    print("\n=== 2. DETERMINISTIC DYNAMICAL CHECKS (QUESTIONS 2.12 & 2.3) ===")
    # Question 2.12: Standard map R(theta, p) = (theta + p, p + k*sin(theta + p)).
    # At k=0 (integrable), p is invariant (max|p|=0.5); at k=2*pi from (pi/2, 0),
    # exact accelerator mode escapes linearly p_n = 2*pi*n (50*2*pi = 314.159265).
    p_int = standard_map_max_p(0.0, 0.5, 0.5, steps=50)
    p_acc = standard_map_max_p(2.0 * math.pi, math.pi / 2.0, 0.0, steps=50)
    print(f"Standard map (50 steps): k=0 integrable max|p|={p_int:.4f} vs "
          f"k=2*pi accelerator mode max|p|={p_acc:.6f} (exact 100*pi={100.0 * math.pi:.6f})")

    # Question 2.3: Henon map f(z, w) = (z^2 + c + a*w, b*z) requires ab != 0 for
    # biholomorphism (constant Jacobian det Df = -a*b) and attracting fixed point.
    a, b = 0.3, 0.4
    det_jac = -a * b
    print(f"Henon map Jacobian det(Df) = -a*b = {det_jac:.2f} != 0 (biholomorphic on C^2); "
          f"if ab=0 map collapses to 1D.")


if __name__ == "__main__":
    audit_literature()
    audit_dynamical_checks()
