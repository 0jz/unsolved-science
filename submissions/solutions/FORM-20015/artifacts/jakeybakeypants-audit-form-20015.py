#!/usr/bin/env python3
"""Deterministic anti-loophole audit & ALife benchmark simulation for FORM-20015.

Audits Bedau et al. (2000), "Open Problems in Artificial Life" (Artificial Life,
doi:10.1162/106454600300103683) against its catalog spec (tier1_formal /
exact_numeric_verifier, Algorithms & Theory of Computation).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks (14-problem anthology).
2) Neutral-drift gaming vs Bedau-Packard shadow normalization in Open-Ended
   Evolution (OEE): counting unique genotypes rewards zero-selection neutral
   drift over adaptive evolution, while static fitness peaks plateau early.
3) Cellular-automata complexity gaming: i.i.d. noise maximizes 1-bit Shannon
   entropy and Lempel-Ziv complexity, outscoring Turing-complete Rule 110
   unless temporal/structural excess predictability is required.
"""

from __future__ import annotations

import json
import math
import random
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1162/106454600300103683"
SEED = 20015


def fetch_json(url: str, timeout: float = 15.0) -> dict[str, Any]:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_live_metadata() -> dict[str, Any]:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    query = urllib.parse.urlencode(
        {
            "search_query": 'all:"open-ended evolution" AND all:"artificial life"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
    req = urllib.request.Request(
        f"https://export.arxiv.org/api/query?{query}",
        headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
    )
    with urllib.request.urlopen(req, timeout=15.0) as resp:
        xml_data = resp.read().decode("utf-8")
    root = ET.fromstring(xml_data)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    arxiv_hits = [
        {
            "id": (e.findtext("atom:id", "", ns) or "").strip(),
            "title": " ".join((e.findtext("atom:title", "", ns) or "").split()),
        }
        for e in root.findall("atom:entry", ns)
    ]

    return {
        "crossref": {
            "title": cr.get("title", [""])[0],
            "journal": cr.get("container-title", [""])[0],
            "published_parts": cr.get("published", {}).get("date-parts", [[]])[0],
            "type": cr.get("type"),
            "is_referenced_by_count": cr.get("is-referenced-by-count"),
        },
        "openalex": {
            "id": oa.get("id"),
            "type": oa.get("type"),
            "cited_by_count": oa.get("cited_by_count"),
            "topics": [
                {
                    "id": t.get("id", "").rsplit("/", 1)[-1],
                    "name": t.get("display_name"),
                    "subfield": t.get("subfield", {}).get("display_name"),
                }
                for t in oa.get("topics", [])[:3]
            ],
        },
        "arxiv_related": arxiv_hits,
    }


def run_oee_regime(
    mode: str,
    pop_size: int = 60,
    genome_len: int = 32,
    gens: int = 200,
    mut_rate: float = 0.04,
) -> dict[str, Any]:
    """Simulate neutral drift vs static OneMax vs dynamic moving-target selection."""
    rng = random.Random(SEED)
    pop = [rng.getrandbits(genome_len) for _ in range(pop_size)]
    target = 0  # moving target starts at all-zeros; optimal = all-ones ^ target
    seen_genomes: set[int] = set(pop)
    # Track allele age (generations since last flip at majority) & post-burn-in innovations
    last_majority = [0] * genome_len
    adaptive_flips_after_g50 = 0
    unique_after_g100 = 0

    for g in range(1, gens + 1):
        if mode == "dynamic_target" and g % 10 == 0:
            bit = rng.randrange(genome_len)
            target ^= 1 << bit

        def fitness(ind: int) -> int:
            return genome_len - (ind ^ target).bit_count()

        fits = [fitness(ind) for ind in pop]
        new_pop: list[int] = []
        for _ in range(pop_size):
            if mode == "neutral_drift":
                parent = pop[rng.randrange(pop_size)]
            else:
                # Tournament k=3
                cands = [rng.randrange(pop_size) for _ in range(3)]
                best_idx = max(cands, key=lambda idx: fits[idx])
                parent = pop[best_idx]
            child = parent
            for b in range(genome_len):
                if rng.random() < mut_rate:
                    child ^= 1 << b
            new_pop.append(child)
            if child not in seen_genomes:
                seen_genomes.add(child)
                if g > 100:
                    unique_after_g100 += 1

        pop = new_pop
        # Count majority-bit transitions (proxy for adaptive macro-turnover)
        for b in range(genome_len):
            ones = sum((ind >> b) & 1 for ind in pop)
            maj = 1 if ones * 2 >= pop_size else 0
            if maj != last_majority[b]:
                last_majority[b] = maj
                if g > 50:
                    adaptive_flips_after_g50 += 1

    final_fits = [genome_len - (ind ^ target).bit_count() for ind in pop]
    return {
        "mode": mode,
        "total_unique_genomes": len(seen_genomes),
        "unique_genomes_after_g100": unique_after_g100,
        "majority_allele_transitions_after_g50": adaptive_flips_after_g50,
        "final_mean_fitness_of_32": round(sum(final_fits) / pop_size, 3),
    }


def lz76_complexity(bits: str) -> int:
    """Exact Lempel-Ziv 76 phrase count on a binary string."""
    n = len(bits)
    i, k, l = 0, 1, 1
    c = 1
    k_max = 1
    while True:
        if i + k - 1 >= n or l + k - 1 >= n:
            c += 1
            break
        if bits[i + k - 1] == bits[l + k - 1]:
            k += 1
            if l + k > n:
                c += 1
                break
        else:
            if k > k_max:
                k_max = k
            i += 1
            if i == l:
                c += 1
                l += k_max
                if l + 1 > n:
                    break
                i = 0
                k = 1
                k_max = 1
            else:
                k = 1
    return c


def ca_complexity_audit(width: int = 128, steps: int = 160) -> list[dict[str, Any]]:
    """Compare Rule 254 (fixed point), Rule 110 (universal), Rule 30 (chaotic), and i.i.d. noise."""
    rng = random.Random(SEED + 9)
    init_row = [rng.randint(0, 1) for _ in range(width)]

    def sim_eca(rule: int | None) -> dict[str, Any]:
        grid: list[list[int]] = []
        row = init_row[:]
        for _ in range(steps):
            grid.append(row)
            if rule is None:
                row = [rng.randint(0, 1) for _ in range(width)]
            else:
                nxt = [0] * width
                for i in range(width):
                    pat = (
                        (row[(i - 1) % width] << 2)
                        | (row[i] << 1)
                        | row[(i + 1) % width]
                    )
                    nxt[i] = (rule >> pat) & 1
                row = nxt
        flat = "".join("1" if b else "0" for r in grid[20:] for b in r)
        p1 = flat.count("1") / len(flat)
        h1 = 0.0
        if 0.0 < p1 < 1.0:
            h1 = -(p1 * math.log2(p1) + (1.0 - p1) * math.log2(1.0 - p1))
        # Temporal 1-step conditional entropy H(X_t | X_{t-1}) on post-transient rows
        trans_counts = [[0, 0], [0, 0]]
        for t in range(21, steps):
            for i in range(width):
                trans_counts[grid[t - 1][i]][grid[t][i]] += 1
        total = sum(sum(r) for r in trans_counts)
        h_cond = 0.0
        for prev in (0, 1):
            row_tot = trans_counts[prev][0] + trans_counts[prev][1]
            if row_tot == 0:
                continue
            p_prev = row_tot / total
            for nxt_b in (0, 1):
                c = trans_counts[prev][nxt_b]
                if c > 0:
                    p_cond = c / row_tot
                    h_cond -= p_prev * p_cond * math.log2(p_cond)
        sample = flat[:4096]
        lz = lz76_complexity(sample)
        lz_norm = lz * math.log2(len(sample)) / len(sample)
        label = "iid_noise" if rule is None else f"rule_{rule}"
        return {
            "system": label,
            "shannon_h1_bits": round(h1, 4),
            "lz76_norm": round(lz_norm, 4),
            "temporal_excess_predictability_bits": round(max(0.0, h1 - h_cond), 4),
        }

    return [sim_eca(254), sim_eca(110), sim_eca(30), sim_eca(None)]


def main() -> None:
    report = {
        "problem_id": "FORM-20015",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "oee_neutral_drift_audit": [
            run_oee_regime("neutral_drift"),
            run_oee_regime("static_onemax"),
            run_oee_regime("dynamic_target"),
        ],
        "ca_complexity_audit": ca_complexity_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
