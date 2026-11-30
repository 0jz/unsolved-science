#!/usr/bin/env python3
"""
PHYS-20349 Spec Audit Script (zero external dependencies, Python 3.12 stdlib only)
Paper: "Entropy Modelling in Hydrology: Open Problems, Challenges, and Next-Generation Entropic Hydrology"
DOI:   https://doi.org/10.20944/preprints202506.0689.v1

Checks:
1. Live OpenAlex + Crossref metadata audit exposing:
   - Unreviewed Preprints.org preprint (OpenAlex type="preprint", Crossref "posted-content",
     0 citations) falsely labeled "Peer-reviewed open frontier"
   - 188-char generic boilerplate replacing an actual hydrological problem statement
   - Canonical peer-reviewed hydraulic entropy anchor: Chiu (1987, J. Hydraul. Eng., 313 citations)
2. Local catalog inspection of PHYS-20349 (tier1_formal / exact_numeric_verifier mismatch
   and non-existent verifiers/pending/phys-20349).
3. Deterministic Chiu (1987) POME open-channel velocity entropy verification:
   - Exact mean-to-max velocity ratio phi(M) = e^M / (e^M - 1) - 1/M for M=3.0
   - Discrete Shannon entropy H_B vs bin count B in {4, 16, 64, 256}: proves unnormalized
     discrete entropy inflates as +ln(B) on the exact same physical flow field unless
     scale-corrected (differential entropy) and validated via out-of-sample NSE/KGE.
"""

from __future__ import annotations

import json
import math
import pathlib
import re
import time
import urllib.error
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolved.science)"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = pathlib.Path(__file__).resolve().with_name("jakeybakeypants-audit-phys-20349-results.json")

DOI_TARGET = "10.20944/preprints202506.0689.v1"
CHIU_DOI = "10.1061/(asce)0733-9429(1987)113:5(583)"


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


def reconstruct_abstract(inv_idx: dict[str, list[int]] | None) -> str:
    if not inv_idx:
        return ""
    words = sorted((pos, w) for w, positions in inv_idx.items() for pos in positions)
    return " ".join(w for _, w in words)


def chiu_entropy_bin_audit(m_param: float = 3.0, n_samples: int = 10000) -> dict[str, Any]:
    """
    Chiu (1987) POME dimensionless velocity profile u/u_max in [0, 1]:
      u_norm(xi) = (1 / M) * ln(1 + (e^M - 1) * xi),  xi in [0, 1]
    Exact mean/max velocity ratio:
      phi(M) = e^M / (e^M - 1) - 1 / M
    Exact analytical differential entropy of u_norm in [0, 1]:
      pdf p(u) = M * e^{M u} / (e^M - 1)
      h(u) = -integral_0^1 p(u) ln p(u) du = ln((e^M - 1)/M) - M * phi(M)
    """
    em = math.exp(m_param)
    phi_exact = em / (em - 1.0) - 1.0 / m_param
    diff_entropy_exact = math.log((em - 1.0) / m_param) - m_param * phi_exact

    # Uniform quantile samples xi_k = (k + 0.5) / n_samples
    u_samples = [math.log(1.0 + (em - 1.0) * ((k + 0.5) / n_samples)) / m_param for k in range(n_samples)]

    bin_scaling: list[dict[str, float | int]] = []
    for n_bins in (4, 16, 64, 256):
        counts = [0] * n_bins
        for u in u_samples:
            b = min(n_bins - 1, int(u * n_bins))
            counts[b] += 1
        h_discrete = 0.0
        for c in counts:
            if c > 0:
                p = c / n_samples
                h_discrete -= p * math.log(p)
        delta_u = 1.0 / n_bins
        h_scale_corrected = h_discrete + math.log(delta_u)
        bin_scaling.append(
            {
                "n_bins": n_bins,
                "bin_width_delta_u": delta_u,
                "discrete_shannon_entropy_nats": round(h_discrete, 6),
                "scale_corrected_diff_entropy_nats": round(h_scale_corrected, 6),
            }
        )

    return {
        "chiu_entropy_parameter_M": m_param,
        "exact_phi_mean_over_max": round(phi_exact, 6),
        "exact_differential_entropy_nats": round(diff_entropy_exact, 6),
        "bin_width_gaming_sweep": bin_scaling,
        "discrete_entropy_inflation_4_to_256_bins_nats": round(
            bin_scaling[-1]["discrete_shannon_entropy_nats"] - bin_scaling[0]["discrete_shannon_entropy_nats"], 6
        ),
    }


def main() -> None:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    items = shard if isinstance(shard, list) else shard.get("problems", [])
    catalog_entry = next(it for it in items if it.get("id") == "PHYS-20349")

    oa_work = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI_TARGET}")
    cr_work = fetch_json(f"https://api.crossref.org/works/{DOI_TARGET}")
    oa_topic = fetch_json("https://api.openalex.org/topics/T10330")
    chiu_work = fetch_json(f"https://api.openalex.org/works/https://doi.org/{CHIU_DOI}")

    oa_d = oa_work.get("data", {}) if oa_work.get("ok") else {}
    cr_d = cr_work.get("data", {}).get("message", {}) if cr_work.get("ok") else {}
    cr_abstract = re.sub(r"<[^>]+>", "", cr_d.get("abstract", "")).strip()
    chiu_d = chiu_work.get("data", {}) if chiu_work.get("ok") else {}

    pome_audit = chiu_entropy_bin_audit()

    report = {
        "problem_id": "PHYS-20349",
        "catalog_audit": {
            "title": catalog_entry["title"],
            "domain": catalog_entry["domain"],
            "field": catalog_entry["field"],
            "subfield": catalog_entry["subfield"],
            "statement_length_chars": len(catalog_entry["statement"]),
            "claims_peer_reviewed": "Peer-reviewed" in catalog_entry["statement"],
            "verification_tier": catalog_entry["verification"]["tier"],
            "verification_adapter": catalog_entry["verification"]["adapter"],
            "verifier_repo": catalog_entry["verification"]["verifier_repo"],
            "verifier_dir_exists": (REPO_ROOT / catalog_entry["verification"]["verifier_repo"]).exists(),
        },
        "live_api_audit": {
            "openalex_work_id": oa_d.get("id"),
            "openalex_type": oa_d.get("type"),
            "publication_year": oa_d.get("publication_year"),
            "cited_by_count": oa_d.get("cited_by_count"),
            "venue": ((oa_d.get("primary_location") or {}).get("source") or {}).get("display_name"),
            "authors": [a.get("author", {}).get("display_name") for a in oa_d.get("authorships", [])],
            "open_access": oa_d.get("open_access"),
            "openalex_abstract_chars": len(reconstruct_abstract(oa_d.get("abstract_inverted_index"))),
            "crossref_type": cr_d.get("type"),
            "crossref_publisher": cr_d.get("publisher"),
            "crossref_container_title": cr_d.get("container-title"),
            "crossref_abstract_chars": len(cr_abstract),
            "topic_T10330": {
                "display_name": oa_topic.get("data", {}).get("display_name"),
                "subfield": (oa_topic.get("data", {}).get("subfield") or {}).get("display_name"),
                "field": (oa_topic.get("data", {}).get("field") or {}).get("display_name"),
            },
            "canonical_hydraulic_entropy_anchor": {
                "openalex_id": chiu_d.get("id"),
                "title": chiu_d.get("title"),
                "doi": f"https://doi.org/{CHIU_DOI}",
                "cited_by_count": chiu_d.get("cited_by_count"),
            },
        },
        "deterministic_chiu_pome_audit": pome_audit,
    }

    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
