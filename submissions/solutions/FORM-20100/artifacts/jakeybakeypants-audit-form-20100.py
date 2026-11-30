#!/usr/bin/env python3
"""Spec audit & deterministic loophole verification for FORM-20100.

Paper: Giovanni Anello, "A uniqueness result for a nonlocal equation of Kirchhoff
type and some related open problem", J. Math. Anal. Appl. 373 (2011) 248-251,
doi:10.1016/j.jmaa.2010.07.019 (available online 15 July 2010).

Queries Crossref, OpenAlex, and arXiv (stdlib only) and runs deterministic
checks exposing specification loopholes in FORM-20100.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DOI = "10.1016/j.jmaa.2010.07.019"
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
    oa_cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa['id'].rsplit('/', 1)[-1]}&per-page=100")
    titles = [w.get("title", "") for w in oa_cites.get("results", [])]
    annulus_hits = [t for t in titles if any(k in t.lower() for k in ("annul", "ring", "anello", "uniqueness"))]
    print(f"OpenAlex ID: {oa['id'].rsplit('/', 1)[-1]} | cited_by_count={oa.get('cited_by_count')} | "
          f"Zenodo OA={any('zenodo.org' in (loc.get('landing_page_url') or '') for loc in oa.get('locations', []))}")
    print(f"OpenAlex citing works fetched: {len(titles)} | domain/uniqueness keyword matches: {len(annulus_hits)}")
    for t in annulus_hits:
        print(f"  - {t}")

    q = urllib.parse.quote("ti:Kirchhoff AND au:Anello")
    xml_data = fetch_text(f"https://export.arxiv.org/api/query?search_query={q}&max_results=5")
    root = ET.fromstring(xml_data)
    ns = {"a": "http://www.w3.org/2005/Atom", "os": "http://a9.com/-/spec/opensearch/1.1/"}
    total = root.findtext("os:totalResults", default="0", namespaces=ns)
    print(f"arXiv matches for 'ti:Kirchhoff AND au:Anello': {total}")
    for entry in root.findall("a:entry", ns):
        aid = (entry.findtext("a:id", default="", namespaces=ns)).rsplit("/", 1)[-1]
        atitle = " ".join((entry.findtext("a:title", default="", namespaces=ns)).split())
        print(f"  - arXiv:{aid}: {atitle}")


def g(t: float, a: float, b: float, q: float) -> float:
    return a * (t ** (1.0 - q)) + b * (t ** (3.0 - q))


def dg(t: float, a: float, b: float, q: float) -> float:
    return a * (1.0 - q) * (t ** (-q)) + b * (3.0 - q) * (t ** (2.0 - q))


def bisect_root(fn, lo: float, hi: float, tol: float = 1e-12) -> float:
    flo = fn(lo)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if abs(fmid) < tol or (hi - lo) < tol:
            return mid
        if (flo < 0) == (fmid < 0):
            lo, flo = mid, fmid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def audit_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC MATHEMATICAL LOOPHOLE CHECKS ===")
    # On Omega = B_R(0) subset R^3, Adimurthi-Yadava (1994) gives a unique positive solution v_1
    # to -Delta v = v_+^q. By Anello (2011) Eqs. (1)-(2), nonzero solutions u of
    # -(a + b ||u||^2) Delta u = lambda u_+^q have norms t = ||u||_{W_0^{1,2}} satisfying
    # g(t) := a*t^(1-q) + b*t^(3-q) = c, where c = lambda * ||v_1||^(1-q) > 0.
    a, b, c = 1.0, 1.0, 2.5

    # Loophole 1: Unconstrained q allows q in (1, 3), yielding 2 distinct positive solutions on a BALL.
    q_low = 2.0
    t_star = math.sqrt(a / b)
    g_min = g(t_star, a, b, q_low)
    roots_low = [0.5, 2.0]
    residuals_low = [abs(g(t, a, b, q_low) - c) for t in roots_low]
    print(f"[Loophole A - Unspecified q] At q={q_low} in (1,3), a={a}, b={b}, c={c}: "
          f"g(t) is non-monotone (min {g_min:.4f} at t*={t_star:.4f}), admitting TWO ball solutions "
          f"t1={roots_low[0]} (res={residuals_low[0]:.1e}), t2={roots_low[1]} (res={residuals_low[1]:.1e}).")

    # Contrast with Anello's actual regime q in (3, 5)
    q_anello = 4.0
    t_grid = [0.1 * i for i in range(1, 51)]
    all_neg_deriv = all(dg(t, a, b, q_anello) < 0.0 for t in t_grid)
    root_anello = bisect_root(lambda t: g(t, a, b, q_anello) - c, 0.2, 2.0)
    print(f"[Anello Theorem 1 regime] At q={q_anello} in (3,5), a={a}, b={b}, c={c}: "
          f"g'(t)<0 on grid={all_neg_deriv}, unique ball root t={root_anello:.10f} "
          f"(res={abs(g(root_anello, a, b, q_anello) - c):.1e}).")

    # Loophole 2: q = 3 causes nonexistence when c <= b (here c_bad = 0.5 <= b = 1.0)
    c_bad = 0.5
    g_inf_q3 = b
    print(f"[Loophole B - Boundary q=3] At q=3.0, inf_{{t>0}} g(t) = b = {g_inf_q3:.4f}; "
          f"if c={c_bad} <= b, 0 nonzero solutions exist even on a ball.")

    # Loophole 3: Zero-solution & disconnected-domain trivialities
    print("[Loophole C - Zero & Disconnected Domain] u=0 is always a solution (f(0)=0), "
          "and on disjoint B1 U B2 placing a ball solution on B1 alone, B2 alone, or both "
          "trivially yields >=3 nonzero solutions without addressing connected domains (e.g., annuli).")


if __name__ == "__main__":
    audit_literature()
    audit_loopholes()
