#!/usr/bin/env python3
"""
SciSolve — Importateur SciNet v1.11.0
Construit la taxonomie complète (6 domaines, 34 champs, 318 sous-champs, 7 262 tâches)
avec les scores de vérifiabilité, simulabilité, faisabilité RL, chercheurs mondiaux
et topics OpenAlex prêts pour un site statique à coût serveur quasi nul.
"""

from __future__ import annotations

import collections
import csv
import json
import pathlib
import re
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCINET_DATA = ROOT / "vendor" / "scinet" / "data"
OUT_DIR = ROOT / "web" / "data"


def slugify(text: str) -> str:
    s = text.lower().strip()
    s = re.sub(r"[^a-z0-9]+", "-", s)
    return s.strip("-")


def to_float(val: str | None) -> float | None:
    if val is None or val == "":
        return None
    try:
        return round(float(val), 4)
    except ValueError:
        return None


def classify_verification_tier(
    rl_verification: float | None,
    rl_simulability: float | None,
    rl_physical_gate_pass: float | None,
    mode_theoretical: float | None = None,
) -> str:
    """
    Classe un sous-champ ou une tâche selon son adaptateur de vérification naturel :
    - tier1_formal : vérification formelle / exacte (très haute vérifiabilité + 100% numérique)
    - tier2_simulation : simulation / benchmark reproductible (numérique + simulable)
    - tier3_hybrid_lab : hybride in-silico + protocole expérimental / revue structurée
    """
    verif = rl_verification or 0.0
    sim = rl_simulability or 0.0
    phys = rl_physical_gate_pass if rl_physical_gate_pass is not None else 0.0
    theo = mode_theoretical or 0.0

    if phys >= 0.85 and (verif >= 7.5 or (verif >= 6.8 and theo >= 35.0)):
        return "tier1_formal"
    if phys >= 0.65 and sim >= 6.5 and verif >= 5.5:
        return "tier2_simulation"
    return "tier3_hybrid_lab"


def classify_subfield_tier(
    rl_verification: float | None,
    rl_simulability: float | None,
    rl_physical_gate_pass: float | None,
    avg_mode_theoretical: float,
    tier1_task_share: float,
) -> str:
    """
    Classe un sous-champ selon son mode de vérification dominant (moyennes pondérées par heures papier) :
    - tier1_formal : sous-champs très théoriques/formels et quasi 100% numériques
    - tier2_simulation : sous-champs numériques et simulables / évaluables par benchmark
    - tier3_hybrid_lab : sous-champs impliquant du travail physique, clinique ou de terrain
    """
    verif = rl_verification or 0.0
    sim = rl_simulability or 0.0
    phys = rl_physical_gate_pass if rl_physical_gate_pass is not None else 0.0

    if phys >= 0.88 and ((verif >= 6.0 and avg_mode_theoretical >= 25.0) or tier1_task_share >= 0.30):
        return "tier1_formal"
    if phys >= 0.70 and sim >= 6.5 and verif >= 5.2:
        return "tier2_simulation"
    return "tier3_hybrid_lab"


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Charger les chercheurs mondiaux par domaine / champ / sous-champ
    world_researchers_domain: dict[str, int] = {}
    world_researchers_field: dict[tuple[str, str], int] = {}
    world_researchers_subfield: dict[tuple[str, str], int] = {}
    total_researchers = 0

    with open(SCINET_DATA / "researchers.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["country"] != "World":
                continue
            count = int(round(float(row["researchers"])))
            lvl = row["level"]
            if lvl == "all":
                total_researchers = count
            elif lvl == "domain":
                world_researchers_domain[row["domain"]] = count
            elif lvl == "field":
                world_researchers_field[(row["domain"], row["field"])] = count
            elif lvl == "subfield":
                world_researchers_subfield[(row["field"], row["subfield"])] = count

    # 2. Charger le mapping OpenAlex -> (field, subfield)
    openalex_by_subfield: dict[tuple[str, str], list[dict[str, str]]] = collections.defaultdict(list)
    total_openalex_topics = 0
    with open(SCINET_DATA / "openalex_topic_subfield_mapping.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            total_openalex_topics += 1
            openalex_by_subfield[(row["field"], row["subfield"])].append(
                {"id": f"T{row['topic_id']}", "name": row["topic_name"]}
            )

    # 3. Charger les tâches + leurs dimensions
    dims_by_id: dict[str, dict[str, str]] = {}
    with open(SCINET_DATA / "task_dimensions.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            dims_by_id[row["task_id"]] = row

    tasks_by_subfield: dict[tuple[str, str], list[dict[str, Any]]] = collections.defaultdict(list)
    tasks_summary: list[dict[str, Any]] = []
    tasks_by_level = collections.Counter()
    tasks_by_tier = collections.Counter()

    with open(SCINET_DATA / "tasks.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            tid = row["task_id"]
            dim = dims_by_id.get(tid, {})
            tasks_by_level[row["level"]] += 1

            rl_verif = to_float(dim.get("rl_verification"))
            rl_sim = to_float(dim.get("rl_simulability"))
            rl_fb = to_float(dim.get("rl_feedback_density"))
            rl_phys = to_float(dim.get("rl_physical_gate_pass"))
            rl_idx = to_float(dim.get("rl_index"))
            mode_theo = to_float(dim.get("mode_theoretical"))
            tier = classify_verification_tier(rl_verif, rl_sim, rl_phys, mode_theo)
            tasks_by_tier[tier] += 1

            task_obj = {
                "task_id": tid,
                "task": row["task"],
                "category": row["category"],
                "level": row["level"],
                "domain": row["domain"],
                "field": row["field"],
                "subfield": row["subfield"],
                "tier": tier,
                "rl_index": rl_idx,
                "rl_verification": rl_verif,
                "rl_simulability": rl_sim,
                "rl_feedback_density": rl_fb,
                "rl_physical_gate_pass": rl_phys,
                "cognitive_complexity": to_float(dim.get("cognitive_complexity")),
                "physical_deployment": to_float(dim.get("physical_deployment")),
                "elo_opus5": to_float(dim.get("elo_opus5")),
                "pasteur_quadrant": dim.get("pasteur_quadrant", ""),
            }
            tasks_summary.append(task_obj)
            if row["level"] == "subfield":
                tasks_by_subfield[(row["field"], row["subfield"])].append(task_obj)

    # 4. Charger les 318 sous-champs avec l'index RL et construire la hiérarchie complète
    subfields_list: list[dict[str, Any]] = []
    domains_map: dict[str, dict[str, Any]] = {}
    subfields_by_tier = collections.Counter()

    with open(SCINET_DATA / "rl_index_subfields.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            domain = row["domain"]
            field = row["field"]
            subfield = row["subfield"]
            sf_key = (field, subfield)
            sf_id = f"{slugify(field)}__{slugify(subfield)}"

            sf_tasks = tasks_by_subfield.get(sf_key, [])
            sf_tasks_sorted = sorted(
                sf_tasks, key=lambda t: (t["rl_index"] if t["rl_index"] is not None else -99.0), reverse=True
            )
            oa_topics = openalex_by_subfield.get(sf_key, [])

            rl_verif = to_float(row["rl_verification_paper"])
            rl_sim = to_float(row["rl_simulability_paper"])
            rl_fb = to_float(row["rl_feedback_density_paper"])
            rl_phys = to_float(row["rl_physical_gate_pass_paper"])
            rl_idx_paper = to_float(row["rl_index_paper"])

            # Mode théorique moyen sur les tâches du sous-champ
            theo_vals = [
                to_float(dims_by_id[t["task_id"]].get("mode_theoretical"))
                for t in sf_tasks
                if t["task_id"] in dims_by_id
            ]
            theo_clean = [v for v in theo_vals if v is not None]
            avg_theo = round(sum(theo_clean) / len(theo_clean), 2) if theo_clean else 0.0

            tier1_count = sum(1 for t in sf_tasks if t["tier"] == "tier1_formal")
            tier1_share = round(tier1_count / len(sf_tasks), 3) if sf_tasks else 0.0
            tier = classify_subfield_tier(rl_verif, rl_sim, rl_phys, avg_theo, tier1_share)
            subfields_by_tier[tier] += 1

            sf_entry = {
                "id": sf_id,
                "domain": domain,
                "field": field,
                "subfield": subfield,
                "tier": tier,
                "researchers_world": world_researchers_subfield.get(sf_key, 0),
                "n_tasks_subfield": len(sf_tasks),
                "n_openalex_topics": len(oa_topics),
                "openalex_topics": oa_topics[:10],
                "rl_index_paper": rl_idx_paper,
                "rl_verification": rl_verif,
                "rl_simulability": rl_sim,
                "rl_feedback_density": rl_fb,
                "rl_physical_gate_pass": rl_phys,
                "avg_mode_theoretical": avg_theo,
                "top_tasks": [
                    {
                        "task_id": t["task_id"],
                        "task": t["task"],
                        "category": t["category"],
                        "tier": t["tier"],
                        "rl_index": t["rl_index"],
                        "rl_verification": t["rl_verification"],
                        "rl_simulability": t["rl_simulability"],
                        "rl_physical_gate_pass": t["rl_physical_gate_pass"],
                        "elo_opus5": t["elo_opus5"],
                    }
                    for t in sf_tasks_sorted[:5]
                ],
            }
            subfields_list.append(sf_entry)

            # Construire l'arbre domaines -> champs -> sous-champs
            if domain not in domains_map:
                domains_map[domain] = {
                    "id": slugify(domain),
                    "name": domain,
                    "researchers_world": world_researchers_domain.get(domain, 0),
                    "fields": {},
                }
            if field not in domains_map[domain]["fields"]:
                domains_map[domain]["fields"][field] = {
                    "id": slugify(field),
                    "name": field,
                    "researchers_world": world_researchers_field.get((domain, field), 0),
                    "subfields": [],
                }
            domains_map[domain]["fields"][field]["subfields"].append(
                {
                    "id": sf_id,
                    "name": subfield,
                    "tier": tier,
                    "n_tasks": len(sf_tasks),
                    "n_openalex_topics": len(oa_topics),
                    "rl_index_paper": rl_idx_paper,
                    "rl_verification": rl_verif,
                    "rl_simulability": rl_sim,
                    "rl_physical_gate_pass": rl_phys,
                    "researchers_world": sf_entry["researchers_world"],
                }
            )

    # Finaliser l'arbre trié
    taxonomy = []
    for d_name in sorted(domains_map.keys()):
        d = domains_map[d_name]
        fields_list = []
        d_subfields = 0
        d_tasks = 0
        for f_name in sorted(d["fields"].keys()):
            fl = d["fields"][f_name]
            fl["subfields"].sort(key=lambda x: x["name"])
            fl["n_subfields"] = len(fl["subfields"])
            fl["n_tasks"] = sum(s["n_tasks"] for s in fl["subfields"])
            d_subfields += fl["n_subfields"]
            d_tasks += fl["n_tasks"]
            fields_list.append(fl)
        taxonomy.append(
            {
                "id": d["id"],
                "name": d["name"],
                "researchers_world": d["researchers_world"],
                "n_fields": len(fields_list),
                "n_subfields": d_subfields,
                "n_tasks_subfield": d_tasks,
                "fields": fields_list,
            }
        )

    subfields_list.sort(
        key=lambda s: (s["rl_index_paper"] if s["rl_index_paper"] is not None else -99.0),
        reverse=True,
    )

    stats = {
        "scinet_version": "v1.11.0",
        "license": "CC BY 4.0 (Cristian Alamos & Lukas Althoff, Stanford)",
        "total_domains": len(taxonomy),
        "total_fields": sum(d["n_fields"] for d in taxonomy),
        "total_subfields": len(subfields_list),
        "total_tasks": len(tasks_summary),
        "tasks_by_level": dict(tasks_by_level),
        "tasks_by_tier": dict(tasks_by_tier),
        "subfields_by_tier": dict(subfields_by_tier),
        "total_openalex_topics": total_openalex_topics,
        "total_researchers_world": total_researchers,
    }

    (OUT_DIR / "taxonomy.json").write_text(json.dumps(taxonomy, indent=2, ensure_ascii=False), encoding="utf-8")
    (OUT_DIR / "subfields.json").write_text(json.dumps(subfields_list, indent=2, ensure_ascii=False), encoding="utf-8")
    (OUT_DIR / "stats.json").write_text(json.dumps(stats, indent=2, ensure_ascii=False), encoding="utf-8")

    # Résumé console clair
    print("=== SciNet v1.11.0 -> SciSolve Import réussi ===")
    print(json.dumps(stats, indent=2, ensure_ascii=False))
    print("\n--- 6 DOMAINES ---")
    for d in taxonomy:
        print(
            f"  * {d['name']}: {d['n_fields']} champs, {d['n_subfields']} sous-champs, "
            f"{d['n_tasks_subfield']} tâches sous-champ, {d['researchers_world']:,} chercheurs"
        )
    print("\n--- TOP 10 SOUS-CHAMPS (indice RL papier) ---")
    for s in subfields_list[:10]:
        print(
            f"  [{s['tier']}] {s['domain']} > {s['field']} > {s['subfield']} "
            f"(rl={s['rl_index_paper']}, verif={s['rl_verification']}, sim={s['rl_simulability']}, phys={s['rl_physical_gate_pass']})"
        )


if __name__ == "__main__":
    main()
