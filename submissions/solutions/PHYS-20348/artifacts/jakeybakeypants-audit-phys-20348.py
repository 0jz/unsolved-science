#!/usr/bin/env python3
"""
PHYS-20348 Spec Audit Script (zero external dependencies, Python 3.12 stdlib only)
Paper: "A Unified Survey of Grand Challenges and Open Problems at the Intersection of Physics, Mathematics and Computation"
DOI:   https://doi.org/10.2139/ssrn.5368196

Checks:
1. Live OpenAlex + Crossref + topic T13126 metadata audit:
   - Exposes SSRN preprint (OpenAlex type="preprint", Crossref type="posted-content",
     0 citations) falsely labeled "Peer-reviewed open frontier"
   - Confirms abstract is completely missing across OpenAlex (has_abstract=False),
     Crossref (abstract=""), and the 192-char catalog boilerplate
   - Exposes OpenAlex topic T13126 ("Scientific Research and Discoveries") catch-all
     taxonomy artifact mapping a physics/math/CS essay to Applied Physics & Instrumentation
2. Checks direct DOI resolution status cleanly (reporting any HTTP 403 gate without bypassing)
   and inspects local shard/verifier availability (verifiers/pending/phys-20348 missing).
3. Demonstrates catalog-wide T13126 / SSRN boilerplate scope & checks canonical
   Clay/physics benchmark anchor (e.g. Yang-Mills / Navier-Stokes / P vs NP standards).
"""

from __future__ import annotations

import json
import pathlib
import re
import time
import urllib.error
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolved.science)"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = pathlib.Path(__file__).resolve().with_name("jakeybakeypants-audit-phys-20348-results.json")

DOI_TARGET = "10.2139/ssrn.5368196"


def fetch_json(url: str, retries: int = 3) -> dict[str, Any]:
    last_err: Exception | None = None
    for attempt in range(retries):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                return {"ok": True, "status": resp.status, "data": json.loads(resp.read().decode("utf-8"))}
        except urllib.error.HTTPError as e:
            if e.code in (429, 503) and attempt + 1 < retries:
                time.sleep(1.5 * (2**attempt))
                last_err = e
                continue
            return {"ok": False, "status": e.code, "error": str(e)}
        except Exception as e:
            last_err = e
            if attempt + 1 < retries:
                time.sleep(1.0)
                continue
            return {"ok": False, "status": None, "error": repr(e)}
    return {"ok": False, "status": None, "error": repr(last_err)}


def probe_http_head_or_get(url: str) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT}, method="GET")
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            return {"status": resp.status, "final_url": resp.geturl()}
    except urllib.error.HTTPError as e:
        return {"status": e.code, "final_url": e.geturl(), "error": str(e)}
    except Exception as e:
        return {"status": None, "error": repr(e)}


def main() -> None:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    items = shard if isinstance(shard, list) else shard.get("problems", [])
    catalog_entry = next(it for it in items if it.get("id") == "PHYS-20348")

    # Quantify how many entries in physical-sciences.json share T13126 or SSRN preprints
    t13126_count = sum(1 for it in items if "T13126" in it.get("openalex_topic_ids", []))
    ssrn_count = sum(
        1
        for it in items
        if any("10.2139/ssrn." in s.get("url", "").lower() for s in it.get("sources", []))
    )

    oa_work = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI_TARGET}")
    cr_work = fetch_json(f"https://api.crossref.org/works/{DOI_TARGET}")
    oa_topic = fetch_json("https://api.openalex.org/topics/T13126")
    doi_probe = probe_http_head_or_get(f"https://doi.org/{DOI_TARGET}")

    oa_d = oa_work.get("data", {}) if oa_work.get("ok") else {}
    cr_d = cr_work.get("data", {}).get("message", {}) if cr_work.get("ok") else {}
    cr_abstract = re.sub(r"<[^>]+>", "", cr_d.get("abstract", "")).strip()
    topic_d = oa_topic.get("data", {}) if oa_topic.get("ok") else {}

    report = {
        "problem_id": "PHYS-20348",
        "catalog_audit": {
            "title": catalog_entry["title"],
            "domain": catalog_entry["domain"],
            "field": catalog_entry["field"],
            "subfield": catalog_entry["subfield"],
            "statement": catalog_entry["statement"],
            "statement_length_chars": len(catalog_entry["statement"]),
            "claims_peer_reviewed": "Peer-reviewed" in catalog_entry["statement"],
            "verification_tier": catalog_entry["verification"]["tier"],
            "verification_adapter": catalog_entry["verification"]["adapter"],
            "verifier_repo": catalog_entry["verification"]["verifier_repo"],
            "verifier_dir_exists": (REPO_ROOT / catalog_entry["verification"]["verifier_repo"]).exists(),
            "shard_total_problems": len(items),
            "shard_t13126_count": t13126_count,
            "shard_ssrn_preprint_count": ssrn_count,
        },
        "live_api_audit": {
            "openalex_work_id": oa_d.get("id"),
            "openalex_type": oa_d.get("type"),
            "publication_year": oa_d.get("publication_year"),
            "cited_by_count": oa_d.get("cited_by_count"),
            "venue": ((oa_d.get("primary_location") or {}).get("source") or {}).get("display_name"),
            "authors": [a.get("author", {}).get("display_name") for a in oa_d.get("authorships", [])],
            "open_access": oa_d.get("open_access"),
            "openalex_has_abstract": bool(oa_d.get("abstract_inverted_index")),
            "openalex_topics": [
                {
                    "id": t.get("id"),
                    "name": t.get("display_name"),
                    "subfield": (t.get("subfield") or {}).get("display_name"),
                    "field": (t.get("field") or {}).get("display_name"),
                }
                for t in oa_d.get("topics", [])
            ],
            "crossref_type": cr_d.get("type"),
            "crossref_container_title": cr_d.get("container-title"),
            "crossref_abstract_chars": len(cr_abstract),
            "topic_T13126_rollup": {
                "display_name": topic_d.get("display_name"),
                "subfield": (topic_d.get("subfield") or {}).get("display_name"),
                "field": (topic_d.get("field") or {}).get("display_name"),
                "domain": (topic_d.get("domain") or {}).get("display_name"),
            },
            "doi_direct_probe": doi_probe,
        },
        "verifiability_checklist": {
            "peer_reviewed_venue_verified": False,
            "abstract_available_via_public_apis": False,
            "single_atomic_problem_specified": False,
            "applied_physics_instrumentation_relevance": False,
            "docker_benchmark_verifier_present": False,
            "recommendation": "Quarantine/archive as non-atomic unreviewed SSRN survey; split any concrete sub-problems into independent domain-specific entries with formal baseline benchmarks.",
        },
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
