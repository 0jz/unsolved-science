#!/usr/bin/env python3
"""
Shared real-world impact classifier.

Rules and plain-language templates live in web/data/impact_context.json.
This module loads that file, classifies a problem deterministically, and can
refresh catalog_manifest.json["by_real_world_impact"] counts.

No invented citations or statistics: classification is based only on the
problem's domain, field, subfield, title, and statement.
"""
from __future__ import annotations

import json
import re
from functools import lru_cache
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
CONTEXT_PATH = ROOT / "web" / "data" / "impact_context.json"
MANIFEST_PATH = ROOT / "web" / "data" / "catalog_manifest.json"


@lru_cache(maxsize=1)
def load_context() -> dict[str, Any]:
    return json.loads(CONTEXT_PATH.read_text(encoding="utf-8"))


def _compiled_keywords(ctx: dict[str, Any]) -> list[tuple[re.Pattern[str], str]]:
    out: list[tuple[re.Pattern[str], str]] = []
    for kw in ctx.get("keywords") or []:
        pat = kw.get("pattern") or ""
        if not pat:
            continue
        out.append((re.compile(rf"\b(?:{pat})\b", re.I), kw.get("area") or "applied"))
    return out


def classify(p: dict[str, Any], ctx: dict[str, Any] | None = None) -> dict[str, Any]:
    ctx = ctx or load_context()
    domain = p.get("domain") or ""
    field = p.get("field") or ""
    subfield = p.get("subfield") or ""
    high = (
        domain in set(ctx.get("high_domains") or [])
        or field in set(ctx.get("high_fields") or [])
        or subfield in set(ctx.get("high_subfields") or [])
    )
    area = ""
    if high:
        area = (
            (ctx.get("subfield_areas") or {}).get(subfield)
            or (ctx.get("field_areas") or {}).get(field)
            or (ctx.get("domain_areas") or {}).get(domain)
            or "applied"
        )
        return {"high": True, "area": area}

    text = f"{p.get('title', '')} {p.get('statement', '')}"
    for rx, kw_area in _compiled_keywords(ctx):
        if rx.search(text):
            return {"high": True, "area": kw_area}
    return {"high": False, "area": ""}


def template_for(p: dict[str, Any], ctx: dict[str, Any] | None = None) -> dict[str, Any] | None:
    ctx = ctx or load_context()
    info = classify(p, ctx)
    sub = (ctx.get("subfields") or {}).get(p.get("subfield") or "")
    field = (ctx.get("fields") or {}).get(p.get("field") or "")
    area = (ctx.get("areas") or {}).get(info["area"]) if info.get("area") else None
    return sub or field or area


def fill(text: str, p: dict[str, Any]) -> str:
    return (
        (text or "")
        .replace("{subfield}", p.get("subfield") or "")
        .replace("{field}", p.get("field") or "")
        .replace("{title}", p.get("title") or "")
    )


def why_it_matters(p: dict[str, Any], lang: str = "en", ctx: dict[str, Any] | None = None) -> str:
    ctx = ctx or load_context()
    hook = p.get("plain_hook") or {}
    if isinstance(hook, dict) and (hook.get(lang) or hook.get("en")):
        return hook.get(lang) or hook.get("en") or ""
    tpl = template_for(p, ctx)
    if not tpl:
        return ""
    pack = tpl.get("why") or {}
    return fill(pack.get(lang) or pack.get("en") or "", p)


def count_catalog(ctx: dict[str, Any] | None = None) -> dict[str, Any]:
    ctx = ctx or load_context()
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    by_area: dict[str, int] = {}
    high = 0
    total = 0
    for shard in manifest["shards"]:
        path = ROOT / "web" / shard["path"].lstrip("./")
        items = json.loads(path.read_text(encoding="utf-8"))
        for p in items:
            total += 1
            info = classify(p, ctx)
            if info["high"]:
                high += 1
                by_area[info["area"]] = by_area.get(info["area"], 0) + 1
    return {"high": high, "other": total - high, "total": total, "by_area": dict(sorted(by_area.items()))}


def update_manifest() -> dict[str, Any]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    counts = count_catalog()
    manifest["by_real_world_impact"] = {
        "high": counts["high"],
        "other": counts["other"],
        "by_area": counts["by_area"],
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return counts


def main() -> None:
    counts = update_manifest()
    print("=== REAL-WORLD IMPACT COUNTS ===")
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
