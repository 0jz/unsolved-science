#!/usr/bin/env python3
"""Persistent Zenodo DOI registry for machine-verified Unsolved Science results.

`web/data/dois.json` is keyed by problem_id. Every verified showcase entry for
that problem picks up `doi` and `doi_url` when a published DOI is on file.
`scripts/zenodo_publish.py --sync-missing` is the only writer of new entries.
"""
from __future__ import annotations

import json
import re
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

DOI_REL = Path("web/data/dois.json")
VERIFIED_REL = Path("web/data/verified.json")
DEFAULT_SYNC_LIMIT = 5
DOI_RE = re.compile(r"^10\.\d{4,}/zenodo\.\d+$", re.IGNORECASE)
ZENODO_RECORD_RE = re.compile(r"zenodo\.org/(?:records|record)/(\d+)", re.IGNORECASE)

REGISTRY_NOTE = (
    "Official Zenodo DOIs for machine-verified Unsolved Science results. "
    "Keyed by problem_id. One published deposit per problem. "
    "The /verified showcase and Cite (BibTeX) action read this file."
)

# Already-minted production DOI (published 2026-11-30).
PHYS_0005_DOI = "10.5281/zenodo.24686487"
PHYS_0005_URL = "https://zenodo.org/record/24686487"
PHYS_0005_PUBLISHED = "2026-11-30"


class DoiRegistryError(Exception):
    """Invalid registry contents or an unsafe write."""


def utc_today() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


def empty_registry() -> dict[str, Any]:
    return {"updated_at": "", "note": REGISTRY_NOTE, "entries": {}}


def default_registry() -> dict[str, Any]:
    registry = empty_registry()
    record_doi(
        registry,
        "PHYS-0005",
        doi=PHYS_0005_DOI,
        doi_url=PHYS_0005_URL,
        published=PHYS_0005_PUBLISHED,
    )
    return registry


def doi_registry_path(root: Path) -> Path:
    return Path(root) / DOI_REL


def load_doi_registry(root: Path) -> dict[str, Any]:
    path = doi_registry_path(root)
    if not path.is_file():
        return empty_registry()
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise DoiRegistryError(f"Invalid DOI registry JSON: {path}") from exc
    return normalize_registry(payload, source=str(path))


def normalize_registry(payload: Any, *, source: str = "registry") -> dict[str, Any]:
    if not isinstance(payload, dict):
        raise DoiRegistryError(f"Invalid DOI registry (expected an object): {source}")
    raw_entries = payload.get("entries", {})
    if raw_entries is None:
        raw_entries = {}
    if not isinstance(raw_entries, dict):
        raise DoiRegistryError(f"Invalid DOI registry (entries must be an object keyed by problem_id): {source}")
    entries: dict[str, Any] = {}
    for key, rec in raw_entries.items():
        pid = str(key).strip()
        if not pid:
            continue
        if not isinstance(rec, dict):
            raise DoiRegistryError(f"Invalid DOI registry entry for {pid}: expected an object")
        doi = str(rec.get("doi") or "").strip()
        if not doi:
            continue
        entries[pid] = normalize_record(pid, rec)
    return {
        "updated_at": str(payload.get("updated_at") or ""),
        "note": str(payload.get("note") or REGISTRY_NOTE),
        "entries": entries,
    }


def normalize_record(problem_id: str, rec: dict[str, Any]) -> dict[str, Any]:
    doi = str(rec.get("doi") or "").strip()
    if not doi:
        raise DoiRegistryError(f"DOI registry entry for {problem_id} is missing doi")
    url = str(rec.get("doi_url") or rec.get("url") or "").strip()
    published = str(rec.get("published") or rec.get("published_at") or "").strip()
    out: dict[str, Any] = {
        "doi": doi,
        "doi_url": doi_url_for(doi, url),
        "published": published or utc_today(),
    }
    record_id = rec.get("record_id") or record_id_from_doi(doi) or record_id_from_url(out["doi_url"])
    if record_id is not None:
        out["record_id"] = int(record_id) if str(record_id).isdigit() else record_id
    if rec.get("concept_doi"):
        out["concept_doi"] = str(rec["concept_doi"]).strip()
    if rec.get("environment"):
        out["environment"] = str(rec["environment"])
    return out


def record_id_from_doi(doi: str) -> int | None:
    m = re.search(r"zenodo\.(\d+)\s*$", doi.strip(), re.IGNORECASE)
    return int(m.group(1)) if m else None


def record_id_from_url(url: str) -> int | None:
    m = ZENODO_RECORD_RE.search(url or "")
    return int(m.group(1)) if m else None


def doi_url_for(doi: str, url: str | None = None, *, sandbox: bool = False) -> str:
    raw = (url or "").strip()
    if raw.startswith("http://") or raw.startswith("https://"):
        return raw
    rec = record_id_from_doi(doi)
    if rec is not None:
        host = "https://sandbox.zenodo.org" if sandbox or doi.lower().startswith("10.5072/") else "https://zenodo.org"
        return f"{host}/record/{rec}"
    return f"https://doi.org/{doi}"


def lookup_doi(registry: dict[str, Any], problem_id: str) -> dict[str, Any] | None:
    entries = registry.get("entries") if isinstance(registry, dict) else None
    if not isinstance(entries, dict):
        return None
    rec = entries.get(str(problem_id).strip())
    if isinstance(rec, dict) and rec.get("doi"):
        return rec
    return None


def has_doi(registry: dict[str, Any], problem_id: str) -> bool:
    return lookup_doi(registry, problem_id) is not None


def record_doi(
    registry: dict[str, Any],
    problem_id: str,
    *,
    doi: str,
    doi_url: str | None = None,
    published: str | None = None,
    record_id: Any = None,
    concept_doi: str | None = None,
    environment: str | None = None,
) -> dict[str, Any]:
    pid = str(problem_id).strip()
    if not pid:
        raise DoiRegistryError("Cannot record a DOI without a problem_id")
    doi = str(doi).strip()
    if not doi:
        raise DoiRegistryError(f"Cannot record an empty DOI for {pid}")
    rec: dict[str, Any] = {
        "doi": doi,
        "doi_url": doi_url_for(doi, doi_url, sandbox=(environment == "sandbox")),
        "published": (published or utc_today()),
    }
    rid = record_id or record_id_from_doi(doi) or record_id_from_url(rec["doi_url"])
    if rid is not None:
        rec["record_id"] = int(rid) if str(rid).isdigit() else rid
    if concept_doi:
        rec["concept_doi"] = concept_doi
    if environment:
        rec["environment"] = environment
    registry.setdefault("entries", {})
    registry["entries"][pid] = rec
    registry["note"] = registry.get("note") or REGISTRY_NOTE
    dates = [str(v.get("published") or "") for v in registry["entries"].values() if isinstance(v, dict)]
    registry["updated_at"] = max(dates) if dates else utc_today()
    return rec


def dump_registry(registry: dict[str, Any]) -> str:
    normalized = normalize_registry(registry)
    # Stable key order: metadata first, then problem IDs sorted.
    entries = {pid: normalized["entries"][pid] for pid in sorted(normalized["entries"])}
    payload = {
        "updated_at": normalized["updated_at"] or utc_today(),
        "note": normalized["note"] or REGISTRY_NOTE,
        "entries": entries,
    }
    return json.dumps(payload, indent=2, ensure_ascii=False) + "\n"


def save_doi_registry(root: Path, registry: dict[str, Any]) -> Path:
    path = doi_registry_path(root)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(dump_registry(registry), encoding="utf-8")
    return path


def attach_dois_to_entries(entries: list[dict[str, Any]], registry: dict[str, Any]) -> list[dict[str, Any]]:
    """Add doi / doi_url on entries whose problem_id is in the registry. Missing keys stay omitted."""
    for entry in entries:
        rec = lookup_doi(registry, str(entry.get("problem_id") or ""))
        if not rec:
            entry.pop("doi", None)
            entry.pop("doi_url", None)
            continue
        entry["doi"] = rec["doi"]
        entry["doi_url"] = rec["doi_url"]
    return entries


def missing_problem_ids(entries: list[dict[str, Any]], registry: dict[str, Any]) -> list[str]:
    """Unique verified problem IDs that do not yet have a published DOI, in stable order."""
    seen: set[str] = set()
    missing: list[str] = []
    for entry in entries:
        pid = str(entry.get("problem_id") or "").strip()
        if not pid or pid in seen:
            continue
        seen.add(pid)
        if not has_doi(registry, pid):
            missing.append(pid)
    return missing


def patch_verified_feed_dois(root: Path, registry: dict[str, Any]) -> bool:
    """Attach registry DOIs onto the committed verified.json feed. Returns True if the file changed."""
    path = Path(root) / VERIFIED_REL
    if not path.is_file():
        return False
    payload = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(payload, dict) or not isinstance(payload.get("entries"), list):
        return False
    before = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    attach_dois_to_entries(payload["entries"], registry)
    after = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if before == after:
        return False
    path.write_text(after, encoding="utf-8")
    return True
