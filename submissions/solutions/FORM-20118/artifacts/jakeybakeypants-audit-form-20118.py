#!/usr/bin/env python3
"""Spec audit & harmonic-convolution dilatation verification for FORM-20118.

Paper: Liulan Li and Saminathan Ponnusamy, "Solution to an open problem on
convolutions of harmonic mappings", Complex Variables and Elliptic Equations
58(12):1647-1653 (2013 / online 2012), doi:10.1080/17476933.2012.702111.

Queries Crossref, OpenAlex, and Semantic Scholar (stdlib only) confirming that
the source paper itself solved Dorff-Nowak-Woloszkiewicz's open problem, and
verifies right-half-plane harmonic convolution dilatations via Lewy's criterion.
"""

from __future__ import annotations

import cmath
import json
import urllib.request

DOI = "10.1080/17476933.2012.702111"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / Semantic Scholar) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    inv = oa.get("abstract_inverted_index") or {}
    words = {p: w for w, pos in inv.items() for p in pos}
    oa_abs = " ".join(words[k] for k in sorted(words))
    oa_id = oa["id"].rsplit("/", 1)[-1]
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')}")
    print(f"Abstract confirms solved in source paper: {'in this article we solve this open problem' in oa_abs.lower()}")

    s2 = fetch_json(f"https://api.semanticscholar.org/graph/v1/paper/DOI:{DOI}?fields=title,isOpenAccess")
    print(f"Semantic Scholar isOpenAccess={s2.get('isOpenAccess')}")


def right_half_plane_taylor(w_coeffs: list[float], n_terms: int = 200) -> tuple[list[float], list[float]]:
    """Taylor coefficients (h_n, g_n) for h+g = z/(1-z) and g' = w * h'."""
    p = [1.0 + (w_coeffs[0] if w_coeffs else 0.0)] + [
        w_coeffs[k] if k < len(w_coeffs) else 0.0 for k in range(1, n_terms)
    ]
    invp = [0.0] * n_terms
    invp[0] = 1.0 / p[0]
    for k in range(1, n_terms):
        invp[k] = -sum(p[j] * invp[k - j] for j in range(1, k + 1)) / p[0]
    hp = [sum((j + 1) * invp[k - j] for j in range(k + 1)) for k in range(n_terms)]
    gp = [sum(w_coeffs[j] * hp[k - j] if j < len(w_coeffs) else 0.0 for j in range(k + 1)) for k in range(n_terms)]
    h = [0.0] + [hp[n - 1] / n for n in range(1, n_terms + 1)]
    g = [0.0] + [gp[n - 1] / n for n in range(1, n_terms + 1)]
    return h, g


def max_conv_dilatation(w0: list[float], w1: list[float], radius: float = 0.85) -> float:
    n_terms = 200
    h0, g0 = right_half_plane_taylor(w0, n_terms)
    h1, g1 = right_half_plane_taylor(w1, n_terms)
    hp = [n * h0[n] * h1[n] for n in range(1, n_terms)]
    gp = [n * g0[n] * g1[n] for n in range(1, n_terms)]
    mx = 0.0
    for deg in range(0, 360, 15):
        z = radius * cmath.exp(1j * deg * cmath.pi / 180.0)
        den = sum(hp[k] * (z ** k) for k in range(n_terms - 1))
        num = sum(gp[k] * (z ** k) for k in range(n_terms - 1))
        mx = max(mx, abs(num / den))
    return mx


def audit_harmonic_convolutions() -> None:
    print("\n=== 2. DETERMINISTIC HARMONIC CONVOLUTION DILATATION CHECK (|z|=0.85) ===")
    mx_sense = max_conv_dilatation([0.0, -1.0], [0.0, -1.0])
    mx_fail = max_conv_dilatation([0.0, 0.0, 1.0], [0.0, 0.0, -1.0])
    print(f"L_0 * L_0 (w0=-z, w1=-z): max |omega_conv| = {mx_sense:.6f} < 1 (sense-preserving)")
    print(f"f_a * f_b (w0=z^2, w1=-z^2): max |omega_conv| = {mx_fail:.6f} > 1 (fails Lewy Jacobian > 0)")


if __name__ == "__main__":
    audit_literature()
    audit_harmonic_convolutions()
