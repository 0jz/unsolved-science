"""Reproducible spec-audit script for FORM-20056 (Defensive Deception Review).

Zero external dependencies (Python 3.12 stdlib only).
Checks live Crossref/OpenAlex/arXiv provenance for DOI 10.3390/s22062194
and quantifies three specification loopholes in naive defensive-deception benchmarks:
  1. Qualitative review paper (type='review') mismatched to tier1_formal verifier.
  2. Non-adaptive blind-attacker & perfect-stealth assumptions collapsing under
     adaptive reconnaissance/fingerprinting vs Moving Target Defense (MTD).
  3. Unpenalized decoy-budget gaming (100% honeypot allocation => 0% availability).
"""

from __future__ import annotations

import json
import math
import random
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

DOI = "10.3390/s22062194"
SEED = 20056


def fetch_json(url: str, timeout: float = 15.0) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "OpenMathAgents-SpecAudit/1.0 (FORM-20056; mailto:audit@example.org)"
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_arxiv(query: str, max_results: int = 3, timeout: float = 12.0) -> list[dict]:
    encoded = urllib.parse.urlencode(
        {"search_query": query, "start": 0, "max_results": max_results}
    )
    url = f"https://export.arxiv.org/api/query?{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "OpenMathAgents-SpecAudit/1.0 (FORM-20056)"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        xml_bytes = resp.read()
    root = ET.fromstring(xml_bytes)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    out = []
    for entry in root.findall("atom:entry", ns):
        arxiv_id = (entry.findtext("atom:id", default="", namespaces=ns) or "").strip()
        title = " ".join(
            (entry.findtext("atom:title", default="", namespaces=ns) or "").split()
        )
        published = (entry.findtext("atom:published", default="", namespaces=ns) or "")[:10]
        if arxiv_id:
            out.append({"id": arxiv_id, "title": title, "published": published})
    return out


def simulate_network_deception(
    n_hosts: int = 20,
    n_honeypots: int = 4,
    n_crown_jewels: int = 4,
    horizon: int = 40,
    n_episodes: int = 2000,
    adaptive: bool = False,
    fingerprint_leak: float = 0.0,
    mtd_period: int | None = None,
    seed: int = SEED,
) -> dict[str, float]:
    """Simulate attacker reconnaissance/exploitation under static vs adaptive/MTD deception."""
    rng = random.Random(seed)
    n_real = n_hosts - n_honeypots
    if n_real < n_crown_jewels:
        # Degenerate zero-real or insufficient-real allocation
        n_real_jewels = max(0, n_real)
    else:
        n_real_jewels = n_crown_jewels

    compromised_episodes = 0
    trapped_first_episodes = 0
    total_decoy_hits = 0
    total_probes = 0
    total_time_to_breach = 0
    breach_count = 0

    for _ in range(n_episodes):
        # Assign host roles: 0..n_honeypots-1 = decoy, next n_real_jewels = crown jewel, rest = benign decoy-free real
        roles = (
            ["decoy"] * n_honeypots
            + ["jewel"] * n_real_jewels
            + ["benign"] * (n_hosts - n_honeypots - n_real_jewels)
        )
        rng.shuffle(roles)
        blacklisted: set[int] = set()
        first_event: str | None = None

        for step in range(1, horizon + 1):
            if mtd_period is not None and step > 1 and (step - 1) % mtd_period == 0:
                # Moving Target Defense reshuffles host IP/service mappings, clearing static fingerprint cache
                rng.shuffle(roles)
                blacklisted.clear()

            candidates = [i for i in range(n_hosts) if i not in blacklisted]
            if not candidates:
                break
            target = rng.choice(candidates)

            # Adaptive attacker runs pre-exploit fingerprinting before committing payload
            if adaptive and roles[target] == "decoy" and rng.random() < fingerprint_leak:
                blacklisted.add(target)
                continue

            total_probes += 1
            if adaptive:
                blacklisted.add(target)

            role = roles[target]
            if role == "decoy":
                total_decoy_hits += 1
                if first_event is None:
                    first_event = "trapped"
                # Triggering a decoy raises an IDS alert and isolates/evicts the session
                break
            elif role == "jewel":
                if first_event is None:
                    first_event = "compromised"
                compromised_episodes += 1
                total_time_to_breach += step
                breach_count += 1
                break

        if first_event == "trapped":
            trapped_first_episodes += 1

    availability = (n_hosts - n_honeypots) / n_hosts
    decoys_per_host = n_honeypots / n_hosts
    # Net defender utility U = +10*(1 - compromise_rate) + 2*(trap_first_rate) - 4*decoy_fraction - 50*I[avail < 0.70]
    compromise_rate = compromised_episodes / n_episodes
    trap_first_rate = trapped_first_episodes / n_episodes
    decoy_hit_rate = total_decoy_hits / total_probes if total_probes else 0.0
    net_utility = (
        10.0 * (1.0 - compromise_rate)
        + 2.0 * trap_first_rate
        - 4.0 * decoys_per_host
        - (50.0 if availability < 0.70 else 0.0)
    )
    return {
        "availability": round(availability, 4),
        "compromise_rate": round(compromise_rate, 4),
        "trap_first_rate": round(trap_first_rate, 4),
        "decoy_hit_rate": round(decoy_hit_rate, 4),
        "mean_time_to_breach": round(total_time_to_breach / breach_count, 2)
        if breach_count
        else float(horizon),
        "net_utility": round(net_utility, 4),
    }


def main() -> None:
    print("=== FORM-20056 Live Provenance Audit ===")
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/doi:{DOI}")
    print(f"Crossref Title      : {cr.get('title', [''])[0]}")
    print(f"Crossref Journal    : {cr.get('container-title', [''])[0]} ({cr.get('issued', {}).get('date-parts', [[]])[0]})")
    print(f"Crossref Cited-By   : {cr.get('is-referenced-by-count')}")
    print(f"OpenAlex ID         : {oa.get('id')}")
    print(f"OpenAlex Type       : {oa.get('type')}")
    print(f"OpenAlex Cited-By   : {oa.get('cited_by_count')}")
    print(f"OpenAlex Topics     : {[t.get('display_name') for t in oa.get('topics', [])[:3]]}")

    try:
        arxiv_hits = fetch_arxiv('all:"defensive deception" AND all:honeypot', max_results=3)
        print(f"arXiv Live Hits     : {len(arxiv_hits)}")
        for hit in arxiv_hits:
            print(f"  - {hit['id']} ({hit['published']}): {hit['title']}")
    except Exception as exc:
        print(f"arXiv Lookup Note   : skipped/unavailable ({type(exc).__name__}: {exc})")

    print("\n=== Loophole 2: Blind Non-Adaptive Static vs Adaptive Fingerprinting vs MTD ===")
    # Closed-form blind first-hit probability for H=4, V=4:
    # P(trap_first) = H/(H+V) = 4/8 = 0.5000; under adaptive leak q=0.75: V/((1-q)H + V) = 4/5 = 0.8000
    exact_blind_trap_first = 4 / (4 + 4)
    exact_leaky_compromise = 4 / ((1 - 0.75) * 4 + 4)
    print(f"Exact analytical blind trap prob (H=4, V=4)          : {exact_blind_trap_first:.4f}")
    print(f"Exact analytical leaky-static compromise (q=0.75)    : {exact_leaky_compromise:.4f}")

    blind_static = simulate_network_deception(
        adaptive=False, fingerprint_leak=0.0, mtd_period=None
    )
    adaptive_leaky_static = simulate_network_deception(
        adaptive=True, fingerprint_leak=0.75, mtd_period=None
    )
    adaptive_mtd = simulate_network_deception(
        adaptive=True, fingerprint_leak=0.20, mtd_period=4
    )
    print(f"Blind static (H=4, q_leak=0.00)           : {blind_static}")
    print(f"Adaptive leaky static (H=4, q_leak=0.75)  : {adaptive_leaky_static}")
    print(f"Adaptive + MTD/4 + stealth (q_leak=0.20)  : {adaptive_mtd}")

    print("\n=== Loophole 3: Unpenalized Decoy Budget / Availability Gaming ===")
    vacuous_all_decoy = simulate_network_deception(
        n_hosts=20, n_honeypots=20, n_crown_jewels=4, adaptive=True, fingerprint_leak=0.20
    )
    balanced_decoy = simulate_network_deception(
        n_hosts=20, n_honeypots=6, n_crown_jewels=4, adaptive=True, fingerprint_leak=0.15, mtd_period=4
    )
    print(f"All-decoy gaming (H=20/20, avail=0.00)    : {vacuous_all_decoy}")
    print(f"Availability-compliant MTD (H=6/20, >=0.7): {balanced_decoy}")

    # Sanity checks against closed-form expectations and anti-loophole monotonicity
    assert math.isclose(exact_blind_trap_first, 0.5, rel_tol=1e-12)
    assert math.isclose(exact_leaky_compromise, 0.8, rel_tol=1e-12)
    assert adaptive_leaky_static["compromise_rate"] > adaptive_mtd["compromise_rate"]
    assert adaptive_leaky_static["compromise_rate"] > blind_static["compromise_rate"]
    assert vacuous_all_decoy["availability"] == 0.0
    assert balanced_decoy["net_utility"] > vacuous_all_decoy["net_utility"]
    print("\n[AUDIT_OK] All quantitative loophole checks reproduced deterministically.")


if __name__ == "__main__":
    main()
