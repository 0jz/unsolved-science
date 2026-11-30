#!/usr/bin/env python3
"""Spec audit & FaaS cold-start vs. keep-alive trade-off check for FORM-20121.

Paper: Manoj Kumar, "Serverless Architectures Review, Future Trend and the
Solutions to Open Problems", American Journal of Software Engineering 6(1):1-10
(2019), doi:10.12691/ajse-6-1-1 (diamond OA).

Queries Crossref and OpenAlex (stdlib only) to expose the cloud-vendor product
survey / tier1_formal mismatch, and computes an exact Poisson renewal check for
Section 4.2 cold-start vs. sticky-endpoint idle cost.
"""

from __future__ import annotations

import json
import math
import urllib.request

DOI = "10.12691/ajse-6-1-1"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex) ===")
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
    print(f"Abstract confirms vendor-comparison review (AWS/Azure/GCP): "
          f"{all(k in oa_abs for k in ('AWS', 'Azure', 'Google Cloud Platform', 'comparative analysis'))}")


def audit_serverless_tradeoff() -> None:
    print("\n=== 2. DETERMINISTIC SECTION 4.2 COLD-START VS. KEEP-ALIVE CHECK ===")
    # Poisson arrival rate lam (req/s), warm exec t_exec (ms), cold penalty l_cold (ms),
    # idle keep-alive cost c_idle ($/s). For keep-alive TTL tau:
    #   P(cold) = exp(-lam * tau), E[idle_time] = (1 - exp(-lam * tau)) / lam.
    lam = 0.01
    t_exec_ms = 100.0
    l_cold_ms = 500.0
    c_idle_per_s = 0.00001
    for label, tau in [("ephemeral (tau=0s)", 0.0), ("5-min TTL (tau=300s)", 300.0), ("sticky (tau=inf)", math.inf)]:
        p_cold = 0.0 if math.isinf(tau) else math.exp(-lam * tau)
        exp_lat_ms = t_exec_ms + p_cold * l_cold_ms
        exp_idle_s = (1.0 / lam) if math.isinf(tau) else (1.0 - p_cold) / lam
        exp_idle_cost = c_idle_per_s * exp_idle_s
        print(f"  {label:22s} -> P(cold)={p_cold:.4f}, E[latency]={exp_lat_ms:6.2f} ms, "
              f"E[idle_cost]=${exp_idle_cost:.6f}/req")
    print("Loophole summary: The paper poses qualitative cloud engineering issues (vendor lock-in, "
          "IDE tooling, sticky endpoints), not a Lean 4 / Coq theorem or exact_numeric_verifier task.")


if __name__ == "__main__":
    audit_literature()
    audit_serverless_tradeoff()
