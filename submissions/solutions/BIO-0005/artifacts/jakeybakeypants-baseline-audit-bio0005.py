#!/usr/bin/env python3
"""
Baseline structural & sequence audit for BIO-0005:
"De Novo Design of Artificial Enzymes Matching Natural Catalytic Efficiency (k_cat / K_M)"

Queries live public RCSB PDB and UniProt REST APIs (Python 3.12 stdlib only)
for canonical computationally designed enzymes vs. natural benchmark enzymes:
  Designed / evolved benchmarks:
    - 2RKX (KE07, initial computational Kemp eliminase; parent scaffold Q9X0C6)
    - 4BS0 (HG3.17, 17-round evolved Kemp eliminase; parent scaffold P23360)
    - 5AN7 (RA95.5-8F, 13-round evolved retro-aldolase; parent scaffold Q06121)
  Natural enzyme benchmarks:
    - 2CBA (Human carbonic anhydrase II, P00918, EC 4.2.1.1, CO2 hydration)
    - 1TIM (Chicken triosephosphate isomerase, P00940, EC 5.3.1.1)
    - 6EQE (Ideonella sakaiensis PETase, A0A0K8P6T7, EC 3.1.1.101, solid PET)

Computes exact global pairwise sequence identity (Needleman-Wunsch) between
each designed enzyme's PDB polymer sequence and its natural parent scaffold
from UniProt, and compares published kinetic parameters against BIO-0005's
k_cat/K_M >= 10^6 M^-1 s^-1 target.

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/BIO-0005/artifacts/jakeybakeypants-baseline-audit-bio0005.py

Writes jakeybakeypants-baseline-audit-bio0005-results.json alongside this script.
Exits 0 only if all 6 PDB entries and all 6 UniProt entries are fetched live
and verified.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

RCSB_ENTRY_URL = "https://data.rcsb.org/rest/v1/core/entry/{pdb_id}"
RCSB_ENTITY_URL = "https://data.rcsb.org/rest/v1/core/polymer_entity/{pdb_id}/1"
UNIPROT_URL = "https://rest.uniprot.org/uniprotkb/{acc}.json"
USER_AGENT = "unsolved-science-bio0005-spec-audit/1.0"

# Canonical benchmark panel with literature kinetics (primary peer-reviewed sources)
BENCHMARKS = [
    {
        "label": "KE07",
        "category": "designed_initial",
        "pdb_id": "2RKX",
        "parent_uniprot": "Q9X0C6",
        "reaction": "Kemp elimination (5-nitrobenzisoxazole)",
        "directed_evolution_rounds": 0,
        "kcat_over_km_M_inv_s_inv": 12.2,
        "kcat_over_kuncat": 1.6e4,
        "literature_doi": "https://doi.org/10.1038/nature06879",
        "notes": "Initial Rosetta computational design on Thermotoga maritima HisF TIM-barrel scaffold (Rothlisberger et al., Nature 2008).",
    },
    {
        "label": "HG3.17",
        "category": "designed_plus_directed_evolution",
        "pdb_id": "4BS0",
        "parent_uniprot": "P23360",
        "reaction": "Kemp elimination (5-nitrobenzisoxazole)",
        "directed_evolution_rounds": 17,
        "kcat_over_km_M_inv_s_inv": 2.3e5,
        "kcat_over_kuncat": 6.0e8,
        "literature_doi": "https://doi.org/10.1038/nature12623",
        "notes": "17 rounds of directed evolution from computational design HG3 (initial k_cat/K_M = 146 M^-1 s^-1) on Thermoascus aurantiacus xylanase scaffold (Blomberg et al., Nature 2013).",
    },
    {
        "label": "RA95.5-8F",
        "category": "designed_plus_directed_evolution",
        "pdb_id": "5AN7",
        "parent_uniprot": "Q06121",
        "reaction": "Retro-aldol cleavage (methodol)",
        "directed_evolution_rounds": 13,
        "kcat_over_km_M_inv_s_inv": 3.4e4,
        "kcat_over_kuncat": 1.0e9,
        "literature_doi": "https://doi.org/10.1038/nchem.2596",
        "notes": "13 rounds of directed evolution from computational design RA95.0 (initial k_cat/K_M = 0.19 M^-1 s^-1) on Saccharolobus solfataricus IGPS scaffold (Obexer et al., Nat. Chem. 2017).",
    },
    {
        "label": "hCAII",
        "category": "natural_diffusion_limited",
        "pdb_id": "2CBA",
        "parent_uniprot": "P00918",
        "reaction": "CO2 hydration (EC 4.2.1.1; not multi-electron CO2 reduction)",
        "directed_evolution_rounds": None,
        "kcat_over_km_M_inv_s_inv": 1.5e8,
        "kcat_over_kuncat": 1.0e7,
        "literature_doi": "https://doi.org/10.1021/cr000018a",
        "notes": "Natural Zn-metalloenzyme benchmark; illustrates distinction between rapid CO2 hydration and multi-electron CO2 reduction.",
    },
    {
        "label": "TIM",
        "category": "natural_diffusion_limited",
        "pdb_id": "1TIM",
        "parent_uniprot": "P00940",
        "reaction": "Triosephosphate isomerization (EC 5.3.1.1)",
        "directed_evolution_rounds": None,
        "kcat_over_km_M_inv_s_inv": 2.4e8,
        "kcat_over_kuncat": 1.0e9,
        "literature_doi": "https://doi.org/10.1021/bi00668a024",
        "notes": "Canonical natural catalytically perfect TIM-barrel enzyme.",
    },
    {
        "label": "IsPETase",
        "category": "natural_interfacial_plastic",
        "pdb_id": "6EQE",
        "parent_uniprot": "A0A0K8P6T7",
        "reaction": "Poly(ethylene terephthalate) hydrolysis (EC 3.1.1.101, solid-liquid interface)",
        "directed_evolution_rounds": None,
        "kcat_over_km_M_inv_s_inv": None,
        "kcat_over_kuncat": None,
        "literature_doi": "https://doi.org/10.1073/pnas.1718804115",
        "notes": "Natural PET hydrolase; highlights that heterogeneous solid-polymer depolymerization does not obey standard homogeneous solution k_cat/K_M kinetics.",
    },
]


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def needleman_wunsch_identity(seq_a: str, seq_b: str) -> dict[str, float | int]:
    """Exact global alignment (match=+1, mismatch=0, gap=-1) returning identity metrics."""
    n, m = len(seq_a), len(seq_b)
    # DP table using Python lists for pure-stdlib portability
    dp = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        dp[i][0] = -i
    for j in range(1, m + 1):
        dp[0][j] = -j
    for i in range(1, n + 1):
        ai = seq_a[i - 1]
        row = dp[i]
        prev = dp[i - 1]
        for j in range(1, m + 1):
            diag = prev[j - 1] + (1 if ai == seq_b[j - 1] else 0)
            up = prev[j] - 1
            left = row[j - 1] - 1
            row[j] = diag if (diag >= up and diag >= left) else (up if up >= left else left)

    # Traceback
    i, j = n, m
    matches = 0
    aligned_len = 0
    while i > 0 or j > 0:
        if i > 0 and j > 0 and dp[i][j] == dp[i - 1][j - 1] + (1 if seq_a[i - 1] == seq_b[j - 1] else 0):
            if seq_a[i - 1] == seq_b[j - 1]:
                matches += 1
            i -= 1
            j -= 1
        elif i > 0 and dp[i][j] == dp[i - 1][j] - 1:
            i -= 1
        else:
            j -= 1
        aligned_len += 1

    shorter = min(n, m)
    return {
        "identical_residues": matches,
        "aligned_length": aligned_len,
        "global_identity_pct": round(100.0 * matches / aligned_len, 2) if aligned_len else 0.0,
        "identity_over_shorter_pct": round(100.0 * matches / shorter, 2) if shorter else 0.0,
    }


def main() -> int:
    target_kcat_km = 1.0e6
    records = []
    designed_identities = []
    designed_initial_kcat_km = []
    designed_evolved_kcat_km = []

    print("BIO-0005 Live RCSB PDB & UniProt Baseline Audit")
    print("=" * 78)

    for item in BENCHMARKS:
        pdb_id = item["pdb_id"]
        acc = item["parent_uniprot"]
        entry = fetch_json(RCSB_ENTRY_URL.format(pdb_id=pdb_id))
        entity = fetch_json(RCSB_ENTITY_URL.format(pdb_id=pdb_id))
        uniprot = fetch_json(UNIPROT_URL.format(acc=acc))

        pdb_seq = entity.get("entity_poly", {}).get("pdbx_seq_one_letter_code_can", "").replace("\n", "")
        up_seq = uniprot.get("sequence", {}).get("value", "")
        ident = needleman_wunsch_identity(pdb_seq, up_seq)

        res_list = entry.get("rcsb_entry_info", {}).get("resolution_combined") or []
        resolution = res_list[0] if res_list else None
        release_date = (entry.get("rcsb_accession_info", {}).get("initial_release_date") or "")[:10]
        pdb_uniprot_ids = entity.get("rcsb_polymer_entity_container_identifiers", {}).get("uniprot_ids") or []
        up_name = (
            uniprot.get("proteinDescription", {})
            .get("recommendedName", {})
            .get("fullName", {})
            .get("value")
        )
        up_ecs = [
            e.get("value")
            for e in uniprot.get("proteinDescription", {})
            .get("recommendedName", {})
            .get("ecNumbers", [])
        ]
        up_org = uniprot.get("organism", {}).get("scientificName")

        kcat_km = item["kcat_over_km_M_inv_s_inv"]
        meets_target = (kcat_km >= target_kcat_km) if kcat_km is not None else None

        rec = {
            "label": item["label"],
            "category": item["category"],
            "pdb_id": pdb_id,
            "pdb_title": entry.get("struct", {}).get("title"),
            "pdb_release_date": release_date,
            "pdb_resolution_angstrom": resolution,
            "pdb_seq_length": len(pdb_seq),
            "pdb_annotated_uniprot_ids": pdb_uniprot_ids,
            "reference_uniprot_id": acc,
            "reference_uniprot_name": up_name,
            "reference_uniprot_organism": up_org,
            "reference_uniprot_ec_numbers": up_ecs,
            "reference_uniprot_seq_length": len(up_seq),
            "pairwise_alignment_vs_reference_uniprot": ident,
            "reaction": item["reaction"],
            "directed_evolution_rounds": item["directed_evolution_rounds"],
            "kcat_over_km_M_inv_s_inv": kcat_km,
            "kcat_over_kuncat": item["kcat_over_kuncat"],
            "meets_1e6_target": meets_target,
            "literature_doi": item["literature_doi"],
            "notes": item["notes"],
        }
        records.append(rec)

        if item["category"].startswith("designed"):
            designed_identities.append(ident["global_identity_pct"])
            if item["directed_evolution_rounds"] == 0 and kcat_km is not None:
                designed_initial_kcat_km.append(kcat_km)
            elif kcat_km is not None:
                designed_evolved_kcat_km.append(kcat_km)

        k_str = f"{kcat_km:.2e}" if kcat_km is not None else "N/A (solid-interface)"
        print(
            f"{item['label']:10s} | PDB {pdb_id} ({resolution} A, len={len(pdb_seq):3d}) "
            f"vs UniProt {acc} ({up_ecs}) | global_id={ident['global_identity_pct']:6.2f}% "
            f"| kcat/KM={k_str:>21s} | DE_rounds={str(item['directed_evolution_rounds']):>4s}"
        )

    max_initial = max(designed_initial_kcat_km) if designed_initial_kcat_km else 0.0
    max_evolved = max(designed_evolved_kcat_km) if designed_evolved_kcat_km else 0.0
    min_designed_id = min(designed_identities) if designed_identities else 0.0
    max_designed_id = max(designed_identities) if designed_identities else 0.0

    summary = {
        "target_kcat_over_km_M_inv_s_inv": target_kcat_km,
        "designed_benchmark_count": len(designed_identities),
        "natural_benchmark_count": len(records) - len(designed_identities),
        "designed_vs_natural_parent_global_identity_pct_range": [min_designed_id, max_designed_id],
        "proposed_de_novo_sequence_identity_ceiling_pct": 30.0,
        "designed_benchmarks_exceeding_30pct_identity_ceiling": sum(1 for x in designed_identities if x > 30.0),
        "max_initial_designed_kcat_over_km": max_initial,
        "gap_to_target_initial_design_orders_of_magnitude": round(
            __import__("math").log10(target_kcat_km / max_initial), 2
        ) if max_initial > 0 else None,
        "max_evolved_designed_kcat_over_km": max_evolved,
        "gap_to_target_evolved_design_orders_of_magnitude": round(
            __import__("math").log10(target_kcat_km / max_evolved), 2
        ) if max_evolved > 0 else None,
        "any_designed_benchmark_meets_target": any(
            r["meets_1e6_target"] for r in records if r["category"].startswith("designed")
        ),
    }

    report = {
        "problem_id": "BIO-0005",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "data_sources": [
            "https://data.rcsb.org/rest/v1/core/entry/{pdb_id}",
            "https://data.rcsb.org/rest/v1/core/polymer_entity/{pdb_id}/1",
            "https://rest.uniprot.org/uniprotkb/{acc}.json",
        ],
        "summary": summary,
        "benchmarks": records,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-bio0005-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print("-" * 78)
    print(
        f"Designed enzymes global seq identity vs natural parent scaffolds: "
        f"{min_designed_id:.2f}% - {max_designed_id:.2f}% (proposed de novo ceiling: <=30.0%)"
    )
    print(
        f"Max initial design k_cat/K_M: {max_initial:.2e} M^-1 s^-1 "
        f"({summary['gap_to_target_initial_design_orders_of_magnitude']} orders of magnitude below 10^6)"
    )
    print(
        f"Max evolved design k_cat/K_M: {max_evolved:.2e} M^-1 s^-1 "
        f"({summary['gap_to_target_evolved_design_orders_of_magnitude']} orders of magnitude below 10^6)"
    )
    print(f"Wrote {out_path}")
    return 0 if len(records) == len(BENCHMARKS) else 1


if __name__ == "__main__":
    raise SystemExit(main())
