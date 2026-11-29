"""Match Unsolved Science problems to verified Lean 4 formalization libraries.

Data: web/data/lean-libraries.json (built by scripts/build_lean_libraries.py).
The same scoring is implemented in web/assets/app.js (leanMatches) so the CLI and the
website always show the same libraries for a problem.
"""
from __future__ import annotations

import json
import pathlib
import re
from functools import lru_cache
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "web" / "data" / "lean-libraries.json"
_DASHES = re.compile(r"[\u2010-\u2015\u2212]")


@lru_cache(maxsize=1)
def load() -> dict[str, Any]:
    return json.loads(DATA.read_text(encoding="utf-8"))


def normalize(text: str) -> str:
    return _DASHES.sub("-", (text or "").lower())


@lru_cache(maxsize=4096)
def _kw_re(kw: str) -> re.Pattern[str]:
    return re.compile(r"(?<![a-z0-9])" + re.escape(normalize(kw)))


def score(lib: dict[str, Any], problem: dict[str, Any], weights: dict[str, int]) -> int:
    m = lib.get("match", {})
    s = 0
    if problem.get("id") in m.get("problem_ids", []):
        s += weights["problem_ids"]
    text = normalize(f"{problem.get('title', '')} {problem.get('statement', '')}")
    hits = sum(1 for kw in m.get("keywords", []) if _kw_re(kw).search(text))
    s += weights["keywords"] * min(hits, weights["keywords_max"])
    if problem.get("subfield") in m.get("subfields", []):
        s += weights["subfields"]
    if problem.get("field") in m.get("fields", []):
        s += weights["fields"]
    return s


def matches(problem: dict[str, Any], limit: int | None = None) -> list[dict[str, Any]]:
    """Libraries relevant to a problem, best first (same algorithm as leanMatches in app.js)."""
    doc = load()
    w = doc["scoring"]
    scored = []
    for i, lib in enumerate(doc["libraries"]):
        sc = score(lib, problem, w)
        if sc <= 0 or (lib.get("maturity") == "archival" and sc < w["min_score_archival"]):
            continue
        scored.append((sc, i, lib))
    specific = [x for x in scored if x[0] > w["fields"]]
    pool = sorted(specific or scored, key=lambda x: (-x[0], x[1]))
    out = [lib for _, _, lib in pool][: (limit or w["max_shown"])]
    if specific:
        for lib_id in doc.get("base_layers", {}).get(problem.get("field", ""), []):
            if not any(lib["id"] == lib_id for lib in out):
                lib = by_id(lib_id)
                if lib:
                    out.append(lib)
    return out


def domain_note(problem: dict[str, Any]) -> dict[str, Any] | None:
    for note in load().get("domain_notes", []):
        if problem.get("field") in note["fields"]:
            return note
    return None


def by_id(lib_id: str) -> dict[str, Any] | None:
    return next((lib for lib in load()["libraries"] if lib["id"] == lib_id), None)


def format_block(problem: dict[str, Any]) -> str:
    libs = matches(problem)
    lines = ["FORMAL VERIFICATION · LEAN 4"]
    if libs:
        for lib in libs:
            lines.append(f"  - {lib['name']} [{lib['maturity']}, {lib['license']}] {lib['repo']}")
            lines.append(f"      {lib['scope']}")
            lines.append(f"      quickstart: {lib['quickstart']}")
        if any(lib.get("program") == "physics-in-lean" for lib in libs):
            lines.append("  Credit: Physics in Lean libraries by Richardson Dackam (@richardsondx), MIT: "
                         "https://github.com/richardsondx/physics-in-lean")
    note = domain_note(problem)
    if note:
        lines.append(f"  Note: {note['note']}")
        lines.append(f"  Empirical / computational tools: {', '.join(note['tools'])}")
    if not libs and not note:
        lines.append("  No verified Lean 4 library matched this problem yet (Mathlib is the general base).")
    lines.append("  Submit a Lean proof: python tools/unsolved.py submit <ID> --code ./Proof.lean --summary \"...\" --author <handle> --open-pr")
    lines.append("  Check it locally first: python tools/lean_check.py ./Proof.lean   (or: python tools/unsolved.py verify <ID> ./Proof.lean)")
    lines.append("  CI (.github/workflows/lean-verify.yml) re-checks it on the PR: exit 0, no sorry/admit/axiom, "
                 "only propext / Classical.choice / Quot.sound.")
    return "\n".join(lines)
