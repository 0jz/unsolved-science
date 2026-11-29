#!/usr/bin/env python3
"""
Attribue un niveau d'impact objectif (impact_rank) à chacun des 6 603 problèmes
dans tous les shards de web/data/shards/ et met à jour catalog_manifest.json :
  - civilization : bouleversements civilisationnels (énergie, fusion, supraconducteurs,
                   santé mondiale, gravité quantique, P vs NP, conscience, origine de la vie)
  - paradigm     : réécriture de la discipline (calcul quantique, chimie DFT universelle,
                   protéines désordonnées, grands problèmes du millénaire, matière noire)
  - nobel        : percées majeures niveau prix Nobel / travaux très cités (>= 150 citations)
  - frontier     : frontières de recherche actives spécialisées
"""

from __future__ import annotations

import collections
import json
import pathlib
import re
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB_DIR = ROOT / "web"
SHARDS_DIR = WEB_DIR / "data" / "shards"
MANIFEST_PATH = WEB_DIR / "data" / "catalog_manifest.json"

FLAGSHIP_IMPACT = {
    "MAT-0001": "civilization",
    "PHARM-0001": "civilization",
    "BIO-0001": "civilization",
    "PHYS-0001": "paradigm",
    "CHEM-0001": "paradigm",
    "CS-0001": "paradigm",
    "HLTH-0001": "nobel",
    "ECON-0001": "nobel",
    "HUM-0001": "nobel",
}

CIV_PATTERNS = re.compile(
    r"\b("
    r"quantum gravity|theory of everything|dark energy|vacuum decay|big rip|cosmological constant|"
    r"room[- ]temperature superconductor|high[- ]temperature superconduct|nuclear fusion|fusion energy|"
    r"solid[- ]state electrolyte|origin of life|abiogenesis|consciousness|alzheimer|parkinson|"
    r"antibiotic resistance|antimicrobial resistance|cancer cure|aging|longevity|senescence|"
    r"p versus np|p\s*=\s*np|artificial general intelligence|agi|climate tipping|carbon capture|"
    r"warp drive|wormhole|alcubierre|time travel|problem of time|measurement problem|holographic principle"
    r")\b",
    re.I,
)

PARADIGM_PATTERNS = re.compile(
    r"\b("
    r"dark matter|black hole|information paradox|hawking radiation|arrow of time|baryon asymmetry|"
    r"matter[- ]antimatter|riemann hypothesis|navier[- ]stokes|yang[- ]mills|birch and swinnerton|"
    r"hodge conjecture|collatz|goldbach|twin prime|quantum computing|quantum error|qldpc|"
    r"protein folding|intrinsically disordered|matrix multiplication|density functional|dft|"
    r"turbulence|cosmic inflation|magnetic monopole|fine[- ]structure|hubble tension|proton decay|"
    r"quantum chromodynamics|confinement|supersymmetry|string theory|neutrino mass|"
    r"gene editing|crispr|neurodegenerat|brain[- ]computer|synaptic plasticity|memory consolidation"
    r")\b",
    re.I,
)

NOBEL_PATTERNS = re.compile(
    r"\b("
    r"grand challenge|millennium|erd[oő]s|conjecture|theorem|nowcasting|epidemic|pandemic|"
    r"vaccine|immunotherapy|catalysis|battery|photovoltaic|solar cell|semiconductor|photonics|"
    r"topological|metamaterial|graphene|exoplanet|gravitational wave|fast radio burst|"
    r"causal inference|mechanism design|decipherment|linear a|indus script|cryptography|post[- ]quantum"
    r")\b",
    re.I,
)

IMPACT_ORDER = {"civilization": 4, "paradigm": 3, "nobel": 2, "frontier": 1}


def classify_problem(p: dict[str, Any]) -> str:
    pid = p.get("id", "")
    if pid in FLAGSHIP_IMPACT:
        return FLAGSHIP_IMPACT[pid]
    if p.get("source_type") == "curated_flagship" and p.get("impact_rank") in IMPACT_ORDER:
        return p["impact_rank"]

    text = f"{p.get('title', '')} {p.get('statement', '')}"
    cites = int(p.get("cited_by_count") or 0)

    if CIV_PATTERNS.search(text):
        return "civilization"
    if PARADIGM_PATTERNS.search(text) or cites >= 600:
        return "paradigm"
    if NOBEL_PATTERNS.search(text) or cites >= 150 or p.get("source_type") == "wikipedia_unsolved":
        return "nobel"
    return "frontier"


def main() -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    by_impact: collections.Counter[str] = collections.Counter()

    # 1. Mettre à jour flagship.json
    flagship_path = SHARDS_DIR / "flagship.json"
    flagship = json.loads(flagship_path.read_text(encoding="utf-8"))
    for p in flagship:
        p["impact_rank"] = classify_problem(p)
    flagship.sort(key=lambda x: IMPACT_ORDER.get(x["impact_rank"], 0), reverse=True)
    flagship_path.write_text(json.dumps(flagship, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")

    # 2. Mettre à jour et trier par impact décroissant les 6 shards de domaines
    for shard in manifest["shards"]:
        spath = WEB_DIR / shard["path"].lstrip("./")
        items = json.loads(spath.read_text(encoding="utf-8"))
        for p in items:
            rank = classify_problem(p)
            p["impact_rank"] = rank
            by_impact[rank] += 1
        # Trier pour que les problèmes phares & plus fort impact apparaissent d'abord
        items.sort(
            key=lambda x: (
                1 if x.get("source_type") == "curated_flagship" else 0,
                IMPACT_ORDER.get(x["impact_rank"], 0),
                int(x.get("cited_by_count") or 0),
            ),
            reverse=True,
        )
        spath.write_text(json.dumps(items, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
        shard["bytes"] = spath.stat().st_size

    manifest["by_impact"] = {
        "civilization": by_impact["civilization"],
        "paradigm": by_impact["paradigm"],
        "nobel": by_impact["nobel"],
        "frontier": by_impact["frontier"],
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    print("=== IMPACT RANK CLASSIFICATION COMPLETE ===")
    print(json.dumps(manifest["by_impact"], indent=2))


if __name__ == "__main__":
    main()
