#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API baseline audit for PROT-40060:
"Fuzziness and Frustration in the Energy Landscape of Protein Folding, Function, and Assembly"

Queries:
1. Crossref REST API: verifies the source review (Freiberger et al. Acc. Chem. Res. 2021,
   doi:10.1021/acs.accounts.0c00813) and foundational frustration/fuzziness literature
   (Ferreiro et al. PNAS 2007; Tompa & Fuxreiter TiBS 2008).
2. AlphaFold DB REST API: inspects static pLDDT scores on 4 canonical fuzzy/frustrated
   human assembly & complex proteins (FUS P35637, TARDBP Q13148, CDKN1B/p27Kip1 P46527,
   EIF4EBP1/4E-BP1 Q13541), exposing static single-conformer collapse.
3. RCSB PDB Core API: compares full UniProt sequence lengths against crystallographically
   modeled residues in canonical fuzzy complexes (1JSU: CDK2/CyclinA/p27Kip1; 4UED: eIF4E/4E-BP1),
   demonstrating how static X-ray RMSD/lDDT omits unresolved fuzzy regions.
"""

from __future__ import annotations

import json
import os
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 25) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8")
        return json.loads(raw) if raw.strip() else {}


def query_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(doi)}").get("message", {})
    issued = msg.get("issued", {}).get("date-parts", [[None]])
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "container_title": (msg.get("container-title") or [""])[0],
        "year": issued[0][0] if issued and issued[0] else None,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def query_afdb(uniprot_acc: str) -> dict[str, Any]:
    entries = fetch_json(f"https://alphafold.ebi.ac.uk/api/prediction/{uniprot_acc}")
    first = entries[0] if isinstance(entries, list) and entries else {}
    return {
        "uniprot_accession": uniprot_acc,
        "entry_id": first.get("entryId"),
        "gene": first.get("gene"),
        "mean_plddt": first.get("globalMetricValue"),
        "full_seq_length": first.get("sequenceEnd"),
    }


def query_pdb_polymer_entity(pdb_id: str, entity_id: int) -> dict[str, Any]:
    d = fetch_json(f"https://data.rcsb.org/rest/v1/core/polymer_entity/{pdb_id}/{entity_id}")
    ent = d.get("entity_poly", {})
    seq = ent.get("pdbx_seq_one_letter_code_can", "")
    desc = d.get("rcsb_polymer_entity", {}).get("pdbx_description", "")
    return {
        "pdb_id": pdb_id,
        "entity_id": entity_id,
        "description": desc,
        "pdb_entity_seq_length": len(seq),
    }


def main() -> None:
    crossref = {
        "PROT_40060_Freiberger_2021_ACR": query_crossref("10.1021/acs.accounts.0c00813"),
        "Ferreiro_2007_PNAS_Frustration": query_crossref("10.1073/pnas.0709915104"),
        "Tompa_Fuxreiter_2008_TiBS_Fuzzy": query_crossref("10.1016/j.tibs.2007.10.003"),
    }

    afdb_targets = [
        ("FUS", "P35637", "Canonical fuzzy LLPS/condensate assembly protein"),
        ("TARDBP", "Q13148", "TDP-43 fuzzy C-terminal low-complexity assembly domain"),
        ("CDKN1B", "P46527", "p27Kip1 fuzzy cell-cycle inhibitor binding CDK2/Cyclin A"),
        ("EIF4EBP1", "Q13541", "4E-BP1 fuzzy regulatory complex partner of eIF4E"),
    ]
    afdb_rows = []
    for gene, acc, role in afdb_targets:
        row = query_afdb(acc)
        row["role"] = role
        afdb_rows.append(row)

    mean_plddt = round(sum(r["mean_plddt"] for r in afdb_rows if r["mean_plddt"] is not None) / len(afdb_rows), 2)

    # Compare full UniProt length vs crystallized fragment length in canonical fuzzy complexes
    # 1JSU entity 3 = p27Kip1 (CDKN1B, P46527); 4UED entity 2 = 4E-BP1 (EIF4EBP1, Q13541)
    p27_pdb = query_pdb_polymer_entity("1JSU", 3)
    ebp1_pdb = query_pdb_polymer_entity("4UED", 2)

    p27_full = next(r["full_seq_length"] for r in afdb_rows if r["uniprot_accession"] == "P46527")
    ebp1_full = next(r["full_seq_length"] for r in afdb_rows if r["uniprot_accession"] == "Q13541")

    fuzzy_crystal_truncation = [
        {
            "protein": "CDKN1B (p27Kip1)",
            "uniprot_accession": "P46527",
            "full_uniprot_length": p27_full,
            "complex_pdb": p27_pdb,
            "crystallized_fraction_pct": round(100.0 * p27_pdb["pdb_entity_seq_length"] / p27_full, 1),
        },
        {
            "protein": "EIF4EBP1 (4E-BP1)",
            "uniprot_accession": "Q13541",
            "full_uniprot_length": ebp1_full,
            "complex_pdb": ebp1_pdb,
            "crystallized_fraction_pct": round(100.0 * ebp1_pdb["pdb_entity_seq_length"] / ebp1_full, 1),
        },
    ]

    results = {
        "problem_id": "PROT-40060",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_is_conceptual_biophysics_review": True,
            "fuzzy_targets_audited": len(afdb_rows),
            "mean_afdb_static_plddt_of_fuzzy_proteins": mean_plddt,
            "p27_1JSU_crystallized_fraction_pct": fuzzy_crystal_truncation[0]["crystallized_fraction_pct"],
            "4ebp1_4UED_crystallized_fraction_pct": fuzzy_crystal_truncation[1]["crystallized_fraction_pct"],
            "static_casp_rmsd_captures_frustration_or_fuzziness": False,
        },
        "crossref_literature_baseline": crossref,
        "alphafold_db_fuzzy_proteins": afdb_rows,
        "fuzzy_complex_crystal_truncation": fuzzy_crystal_truncation,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-prot40060-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()
