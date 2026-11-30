#!/usr/bin/env python3
"""Live provenance, peer-review contradiction, and anthology audit for PHYS-20166.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries OpenAlex, Crossref, and DataCite live for DOI 10.48550/arxiv.math/0609238.
2. Cross-checks the local catalog entry PHYS-20166 in web/data/shards/physical-sciences.json
   against live OpenAlex metadata, proving:
   - Catalog claims 'Peer-reviewed open frontier', while OpenAlex records type='preprint'
     (arXiv:math/0609238) and Crossref returns HTTP 404.
   - The work is an edited multi-discipline book/anthology ('Throughout this book...')
     spanning mathematics, theoretical physics, astrophysics, and geophysics with no
     single falsifiable problem or docker_benchmark observable.
"""
from __future__ import annotations

import json
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.48550/arxiv.math/0609238"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
DATACITE_URL = f"https://api.datacite.org/dois/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json_status(url: str) -> tuple[int, dict | None]:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code in (400, 404):
                return exc.code, None
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def main() -> int:
    oa_status, oa = fetch_json_status(OPENALEX_URL)
    cr_status, _ = fetch_json_status(CROSSREF_URL)
    dc_status, dc = fetch_json_status(DATACITE_URL)
    if oa is None:
        raise RuntimeError("OpenAlex lookup failed")

    # Cross-check local catalog shard
    repo_root = pathlib.Path(__file__).resolve().parents[4]
    shard_path = repo_root / "web" / "data" / "shards" / "physical-sciences.json"
    shard_data = json.loads(shard_path.read_text(encoding="utf-8"))
    items = shard_data if isinstance(shard_data, list) else shard_data.get("problems", shard_data.get("items", []))
    cat_entry = next(p for p in items if p.get("id") == "PHYS-20166")

    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    dc_attrs = (dc or {}).get("data", {}).get("attributes", {})
    dc_subjects = [s.get("subject") for s in dc_attrs.get("subjects", []) if s.get("subject")]

    disciplines_in_abstract = [
        kw for kw in ("mathematics", "theoretical physics", "astro-physics", "geophysics")
        if kw in abstract.lower()
    ]

    report = {
        "problem_id": "PHYS-20166",
        "doi": DOI,
        "openalex_http_status": oa_status,
        "crossref_http_status": cr_status,
        "datacite_http_status": dc_status,
        "openalex_id": oa.get("id"),
        "openalex_work_type": oa.get("type"),
        "catalog_claims_peer_reviewed": "peer-reviewed" in (cat_entry.get("statement") or "").lower(),
        "peer_review_metadata_contradiction": (
            "peer-reviewed" in (cat_entry.get("statement") or "").lower()
            and oa.get("type") == "preprint"
        ),
        "catalog_subfield": cat_entry.get("subfield"),
        "catalog_adapter": (cat_entry.get("verification") or {}).get("adapter"),
        "catalog_verifier_exists": (repo_root / (cat_entry.get("verification") or {}).get("verifier_repo", "")).exists(),
        "authors": [a["author"]["display_name"] for a in oa.get("authorships", [])],
        "publication_year": oa.get("publication_year"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "datacite_subjects": dc_subjects,
        "abstract_is_multi_discipline_book": "this book" in abstract.lower(),
        "abstract_disciplines_listed": disciplines_in_abstract,
        "abstract_word_count": len(abstract.split()),
        "abstract_text": abstract,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20166-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
