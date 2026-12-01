#!/usr/bin/env python3
"""
Validateur léger (exécutable en CI GitHub Actions pour 0 €).
Supporte le catalogue sharded par domaine (web/data/catalog_manifest.json + shards/*.json)
et vérifie que chaque problème ouvert respecte :
- les champs obligatoires,
- l'existence exacte de scinet_subfield_id dans SciNet v1.11.0,
- la cohérence domaine / champ / sous-champ,
- la présence d'un adaptateur de vérification explicite.
"""

from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB_DIR = ROOT / "web"
SUBFIELDS_PATH = WEB_DIR / "data" / "subfields.json"
MANIFEST_PATH = WEB_DIR / "data" / "catalog_manifest.json"

VALID_TIERS = {"tier1_formal", "tier2_simulation", "tier3_hybrid_lab"}
VALID_STATEMENT_STATUSES = {"present", "missing"}
VALID_STATUSES = {"open", "solved", "resolved_elsewhere"}
VALID_ADAPTERS = {
    "lean4",
    "coq_isabelle",
    "exact_numeric_verifier",
    "docker_benchmark",
    "python_simulator",
    "protocol_peer_review",
}
REQUIRED_FIELDS = {
    "id", "title", "domain", "field", "subfield",
    "scinet_subfield_id", "status", "statement", "verification", "sources",
}


def is_template_statement(statement: str) -> bool:
    return (
        statement.startswith("Peer-reviewed open frontier")
        and "Ready for anti-loophole formalization" in statement
    )


def main() -> int:
    subfields = json.loads(SUBFIELDS_PATH.read_text(encoding="utf-8"))
    sf_by_id = {s["id"]: s for s in subfields}
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))

    errors: list[str] = []
    seen_ids: set[str] = set()
    domains_covered: set[str] = set()
    total_checked = 0
    missing_statements = 0

    for shard in manifest["shards"]:
        shard_file = WEB_DIR / shard["path"].lstrip("./")
        if not shard_file.exists():
            errors.append(f"Shard manquant : {shard_file}")
            continue
        problems = json.loads(shard_file.read_text(encoding="utf-8"))
        for idx, p in enumerate(problems):
            total_checked += 1
            pid = p.get("id", f"<{shard['slug']}:{idx}>")
            if pid in seen_ids:
                errors.append(f"[{pid}] ID dupliqué")
            seen_ids.add(pid)

            missing = REQUIRED_FIELDS - set(p.keys())
            if missing:
                errors.append(f"[{pid}] Champs manquants : {sorted(missing)}")
                continue

            sf = sf_by_id.get(p["scinet_subfield_id"])
            if not sf:
                errors.append(f"[{pid}] scinet_subfield_id introuvable : {p['scinet_subfield_id']}")
            elif sf["domain"] != p["domain"] or sf["field"] != p["field"] or sf["subfield"] != p["subfield"]:
                errors.append(f"[{pid}] Incohérence SciNet")

            verif = p["verification"]
            if verif.get("tier") not in VALID_TIERS:
                errors.append(f"[{pid}] Tier invalide : {verif.get('tier')}")
            if verif.get("adapter") not in VALID_ADAPTERS:
                errors.append(f"[{pid}] Adaptateur invalide : {verif.get('adapter')}")
            if not verif.get("criteria"):
                errors.append(f"[{pid}] Critère vide")

            stmt_status = p.get("statement_status")
            if stmt_status is not None and stmt_status not in VALID_STATEMENT_STATUSES:
                errors.append(f"[{pid}] statement_status invalide : {stmt_status}")
            if is_template_statement(str(p.get("statement") or "")) and stmt_status != "missing":
                errors.append(f"[{pid}] Énoncé gabarit sans statement_status='missing'")
            if stmt_status == "missing":
                missing_statements += 1

            status = p.get("status")
            if status not in VALID_STATUSES:
                errors.append(f"[{pid}] Statut invalide : {status}")
            elif status == "resolved_elsewhere":
                re_meta = p.get("resolved_elsewhere")
                if not isinstance(re_meta, dict) or not all(re_meta.get(k) for k in ("reason", "source", "marked_on")):
                    errors.append(f"[{pid}] status=resolved_elsewhere exige resolved_elsewhere.reason/source/marked_on")

            domains_covered.add(p["domain"])
            if len(errors) >= 20:
                break

    if errors:
        print("ECHEC DE VALIDATION :")
        for e in errors[:20]:
            print("  -", e)
        return 1

    print(
        f"OK : {total_checked:,} problèmes validés dans {len(manifest['shards'])} shards "
        f"sur {len(domains_covered)}/6 domaines SciNet "
        f"({total_checked - missing_statements:,} avec énoncé, {missing_statements:,} statement_status=missing, 0 erreur)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
