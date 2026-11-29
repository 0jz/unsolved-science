"""Which in-silico verification pipelines (RDKit chemistry, BioPython biology, reproducibility
manifest) apply to an Unsolved Science problem.

Data: web/data/insilico-verification.json. The same rule is implemented in web/assets/app.js
(insilicoMatches) so the CLI and the website show the same pipelines for a problem.

Rule for each pipeline: the problem's field is eligible AND (its subfield is listed OR at least one
keyword appears as a whole word, optional plural "s", in the title or statement). The
reproducibility manifest is offered whenever chemistry or biology applies.
"""
from __future__ import annotations

import json
import pathlib
import re
from functools import lru_cache
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "web" / "data" / "insilico-verification.json"
_DASHES = re.compile(r"[\u2010-\u2015\u2212]")


@lru_cache(maxsize=1)
def load() -> dict[str, Any]:
    return json.loads(DATA.read_text(encoding="utf-8"))


def normalize(text: str) -> str:
    return _DASHES.sub("-", (text or "").lower())


@lru_cache(maxsize=4096)
def _kw_re(kw: str) -> re.Pattern[str]:
    return re.compile(r"(?<![a-z0-9])" + re.escape(normalize(kw)) + r"s?(?![a-z0-9])")


def applies(pipeline: dict[str, Any], problem: dict[str, Any]) -> bool:
    m = pipeline.get("match", {})
    if problem.get("field") not in m.get("fields", []):
        return False
    if problem.get("subfield") in m.get("subfields", []):
        return True
    text = normalize(f"{problem.get('title', '')} {problem.get('statement', '')}")
    return any(_kw_re(k).search(text) for k in m.get("keywords", []))


def matches(problem: dict[str, Any]) -> list[str]:
    """Pipeline ids for a problem, e.g. ['chem', 'bio', 'repro'] (same as insilicoMatches in app.js)."""
    doc = load()
    ids = [p["id"] for p in doc["pipelines"] if p["id"] != "repro" and applies(p, problem)]
    return ids + ["repro"] if ids else []


def by_id(pid: str) -> dict[str, Any] | None:
    return next((p for p in load()["pipelines"] if p["id"] == pid), None)


def format_block(problem: dict[str, Any]) -> str:
    ids = matches(problem)
    if not ids:
        return ""
    pid = problem["id"]
    lines = ["In-silico verification (RDKit / BioPython, tools/sci_check.py, CI: chem-bio-verify.yml):"]
    for i in ids:
        p = by_id(i)
        lines.append(f"  - {p['name']} [{p['engine']}]: {', '.join(p['formats'])}")
    ex = by_id(ids[0])["example"]
    lines += [f"  Check:  python tools/unsolved.py verify {pid} ./{ex}",
              f"  Submit: python tools/unsolved.py submit {pid} --code ./{ex} --summary \"...\" --author <github-handle> --open-pr",
              "  " + load()["honesty"]]
    return "\n".join(lines)
