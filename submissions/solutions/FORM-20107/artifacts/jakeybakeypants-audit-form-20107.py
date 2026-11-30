#!/usr/bin/env python3
"""Spec audit & deterministic Cayley-tree Gibbs measure loophole check for FORM-20107.

Paper: Utkir A. Rozikov, "Gibbs Measures on Cayley Trees: Results and Open
Problems", Reviews in Mathematical Physics 25(01):1330001 (2013),
doi:10.1142/s0129055x1330001x (closed OA).

Queries Crossref and OpenAlex (and optionally arXiv with 429 fallback) to
document the closed-access 150-paper review stub, and computes exact Ising
fixed-point bifurcations on Cayley trees showing why omitting tree order k,
spin model, invariance class, and uniqueness vs. extremality thresholds makes
FORM-20107 non-verifiable.
"""

from __future__ import annotations

import json
import math
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DOI = "10.1142/s0129055x1330001x"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex / arXiv) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = " ".join((cr.get("abstract") or "").replace("<jats:p>", "").replace("</jats:p>", "").split())
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')}")
    print(f"Crossref citations: {cr.get('is-referenced-by-count')}")
    print(f"Abstract confirms ~150-paper review + 'several open problems': "
          f"{('150 papers' in abstract) and ('several open problems' in abstract)}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa_id}&per-page=10")
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')} | "
          f"citing_works_total={cites.get('meta', {}).get('count')}")

    q = urllib.parse.quote('ti:"Gibbs measures" AND au:Rozikov')
    try:
        req = urllib.request.Request(f"https://export.arxiv.org/api/query?search_query={q}&max_results=3", headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=15) as resp:
            root = ET.fromstring(resp.read().decode("utf-8"))
        ns = {"os": "http://a9.com/-/spec/opensearch/1.1/"}
        print(f"arXiv matches for 'ti:\"Gibbs measures\" AND au:Rozikov': "
              f"{root.findtext('os:totalResults', default='0', namespaces=ns)}")
    except urllib.error.HTTPError as exc:
        print(f"arXiv query HTTP {exc.code} (rate-limited); OpenAlex/Crossref primary metadata verified.")


def ising_tisgm_map(u: float, alpha: float, k: int) -> float:
    return ((alpha * u + 1.0) / (u + alpha)) ** k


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


def audit_cayley_tree_thresholds() -> None:
    print("\n=== 2. DETERMINISTIC CAYLEY TREE PHASE-TRANSITION CHECKS ===")
    # Ising TISGM boundary-law recurrence on Cayley tree of order k:
    # u = ((alpha*u + 1)/(u + alpha))^k, alpha = exp(2*beta*J) > 1.
    # Uniqueness threshold: alpha_c = (k+1)/(k-1), theta_c = tanh(beta*J) = 1/k.
    # Extremality (Kesten-Stigum) threshold: theta_KS = 1/sqrt(k).
    for k in (1, 2, 3):
        theta_c = 1.0 / k
        theta_ks = 1.0 / math.sqrt(k)
        alpha_c = math.inf if k == 1 else (k + 1) / (k - 1)
        print(f"  Order k={k}: uniqueness theta_c={theta_c:.6f} (alpha_c={alpha_c}), "
              f"Kesten-Stigum extremality theta_KS={theta_ks:.6f}")

    # Concrete k=2 bifurcation: alpha=2.5 < alpha_c=3 -> 1 TISGM (u=1);
    # alpha=4.0 > alpha_c=3 -> 3 TISGMs (u_-, 1.0, u_+ = 1/u_-).
    k = 2
    for alpha in (2.5, 4.0):
        fn = lambda u: ising_tisgm_map(u, alpha, k) - u
        # Sample on (1.01, 20.0) to check existence of nontrivial root u_+ > 1
        has_nontrivial = fn(1.01) > 0 and fn(20.0) < 0
        if has_nontrivial:
            u_plus = bisect_root(fn, 1.01, 20.0)
            u_minus = 1.0 / u_plus
            print(f"  k=2, alpha={alpha}: 3 TISGMs -> u_-={u_minus:.10f}, u_0=1.0, u_+={u_plus:.10f} "
                  f"(res={abs(fn(u_plus)):.1e})")
        else:
            print(f"  k=2, alpha={alpha}: 1 unique TISGM (u_0=1.0); no bifurcation above 1.")


if __name__ == "__main__":
    audit_literature()
    audit_cayley_tree_thresholds()
