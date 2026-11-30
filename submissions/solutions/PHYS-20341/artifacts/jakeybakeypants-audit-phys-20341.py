#!/usr/bin/env python3
"""Live specification audit script for PHYS-20341 (Dance-to-Music Generation survey).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. OpenAlex REST API (W7162569322) & Crossref status for provenance/domain-misfiling audit.
  2. arXiv Atom API (2101.08779, AIST++) for canonical multimodal dance-music benchmark reference.
  3. Deterministic Beat-Hit-Score (BHS) reward-hacking audit on unconditioned click/metronome baselines.
"""

from __future__ import annotations

import json
import random
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_text_or_status(url: str, timeout: int = 20) -> tuple[int, str | None]:
    for attempt in range(3):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.status, resp.read().decode("utf-8")
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503) and attempt < 2:
                time.sleep(1.5 * (attempt + 1))
                continue
            return exc.code, None
    raise RuntimeError(f"Failed to fetch {url}")


def audit_openalex_and_aist() -> dict:
    _, oa_raw = fetch_text_or_status("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.27570.77768")
    oa = json.loads(oa_raw)
    cr_status, _ = fetch_text_or_status("https://api.crossref.org/works/10.13140/rg.2.2.27570.77768")

    _, aist_raw = fetch_text_or_status("https://api.openalex.org/works/https://doi.org/10.1109/iccv48922.2021.01315")
    aist_res = json.loads(aist_raw) if aist_raw else {}

    return {
        "openalex_id": oa.get("id"),
        "openalex_title": oa.get("title"),
        "authors": [a.get("author", {}).get("display_name") for a in oa.get("authorships", [])],
        "publication_year": oa.get("publication_year"),
        "cited_by_count": oa.get("cited_by_count"),
        "is_oa": (oa.get("open_access") or {}).get("is_oa"),
        "oa_url": (oa.get("open_access") or {}).get("oa_url"),
        "has_abstract": bool(oa.get("abstract_inverted_index")),
        "openalex_topics": [
            {
                "topic": t.get("display_name"),
                "subfield": (t.get("subfield") or {}).get("display_name"),
                "field": (t.get("field") or {}).get("display_name"),
            }
            for t in oa.get("topics", [])[:3]
        ],
        "crossref_http_status": cr_status,
        "aist_plus_plus_ref": {
            "openalex_id": aist_res.get("id"),
            "title": aist_res.get("title"),
            "doi": aist_res.get("doi"),
            "cited_by_count": aist_res.get("cited_by_count"),
        },
    }


def compute_bhs_reward_hacking_audit() -> dict:
    """Measure Beat-Hit-Score (BHS, tol=50ms) vs bidirectional F1 on unconditioned click baselines."""
    rng = random.Random(20341)
    tol_s = 0.050
    duration_s = 30.0

    # Generate 20 synthetic variable-tempo dance sequences (90..135 BPM with expressive +/-20ms rubato)
    dance_seqs = []
    for _ in range(20):
        bpm = rng.uniform(90.0, 135.0)
        period = 60.0 / bpm
        beats = []
        t = rng.uniform(0.1, 0.5)
        while t < duration_s:
            beats.append(t + rng.uniform(-0.02, 0.02))
            t += period
        dance_seqs.append(beats)

    def eval_generator(onset_fn) -> dict:
        bhs_list = []
        prec_list = []
        f1_list = []
        for d_beats in dance_seqs:
            a_onsets = onset_fn()
            # Recall (BHS): fraction of dance beats within tol_s of >= 1 audio onset
            hits_d = sum(1 for db in d_beats if any(abs(db - ao) <= tol_s for ao in a_onsets))
            bhs = hits_d / len(d_beats)
            # Precision: fraction of audio onsets matched by >= 1 dance beat
            hits_a = sum(1 for ao in a_onsets if any(abs(db - ao) <= tol_s for db in d_beats))
            prec = hits_a / len(a_onsets) if a_onsets else 0.0
            f1 = (2.0 * bhs * prec / (bhs + prec)) if (bhs + prec) > 0 else 0.0
            bhs_list.append(bhs)
            prec_list.append(prec)
            f1_list.append(f1)
        return {
            "mean_unidirectional_BHS_pct": round(100.0 * sum(bhs_list) / len(bhs_list), 2),
            "mean_onset_precision_pct": round(100.0 * sum(prec_list) / len(prec_list), 2),
            "mean_bidirectional_F1_pct": round(100.0 * sum(f1_list) / len(f1_list), 2),
        }

    # Unconditioned dense click trains & blind 120 BPM metronome
    return {
        "tolerance_ms": 50,
        "blind_120BPM_2Hz_metronome": eval_generator(lambda: [0.5 * k for k in range(int(duration_s / 0.5))]),
        "unconditioned_8Hz_click_train": eval_generator(lambda: [0.125 * k for k in range(int(duration_s / 0.125))]),
        "unconditioned_12Hz_click_train": eval_generator(lambda: [k / 12.0 for k in range(int(duration_s * 12))]),
    }


def main() -> int:
    provenance = audit_openalex_and_aist()
    bhs_audit = compute_bhs_reward_hacking_audit()

    summary = {
        "problem_id": "PHYS-20341",
        "provenance_audit": provenance,
        "beat_hit_score_reward_hacking_audit": bhs_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-phys-20341-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
