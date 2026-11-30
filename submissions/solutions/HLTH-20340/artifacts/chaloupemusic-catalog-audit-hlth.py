"""Catalog audit of the Health Sciences shard (HLTH): boilerplate statements, missing verifiers, duplicate
sources, off-domain sources. Standard library only.

  step 1 (network): python3 -I chaloupemusic-catalog-audit-hlth.py fetch <workdir> <repo-root>
                    one OpenAlex JSON per openalex_literature entry, into <workdir>/oa/
  step 2 (offline): python3 -I chaloupemusic-catalog-audit-hlth.py audit <workdir> <repo-root>
                    prints a summary and writes <workdir>/catalogue.json

Duplicate candidates come from normalised-title containment; each one must then be confirmed by hand
(authors, venue, year): containment alone also pairs distinct abstracts of one conference session.
"""
import collections
import json
import pathlib
import re
import sys
import time
import unicodedata
import urllib.parse
import urllib.request

BOILER = (r"^Peer-reviewed open frontier \(\d{4}, \d+ citations\) in .+\. Ready for anti-loophole "
                    r"formalization, benchmarking, or verifiable breakthroughs\.$")  # a pattern string
STOP = {"a", "an", "the", "of", "and", "in", "on", "for", "with", "to"}


def entries(root):
    h = json.loads((root / "web/data/shards/health-sciences.json").read_text(encoding="utf-8"))
    return h if isinstance(h, list) else h["problems"]


def fetch(work, root):
    out = work / "oa"
    out.mkdir(parents=True, exist_ok=True)
    for p in entries(root):
        f = out / f"{p['id']}.json"
        if f.exists() or p["source_type"] != "openalex_literature":
            continue
        u = p["sources"][0]["url"]
        m = re.search(r"openalex\.org/(W\d+)", u)
        api = (f"https://api.openalex.org/works/{m.group(1)}" if m
               else "https://api.openalex.org/works/" + urllib.parse.quote(u, safe=":/"))
        try:
            req = urllib.request.Request(api, headers={"User-Agent": "catalog-audit/1.0"})
            with urllib.request.urlopen(req, timeout=30) as r:
                f.write_text(json.dumps(json.load(r)))
        except Exception as e:  # recorded, counted by the audit step
            f.write_text(json.dumps({"error": repr(e), "url": api}))
        time.sleep(0.12)


def norm(t):
    t = unicodedata.normalize("NFKD", t).encode("ascii", "ignore").decode().lower()
    return " ".join(w for w in re.sub(r"[^a-z0-9 ]", " ", t).split() if w not in STOP)


def audit(work, root):
    h = entries(root)
    lit = [p for p in h if p["source_type"] == "openalex_literature"]
    out = {"hlth_total": len(h), "openalex_literature": len(lit),
           "boilerplate_statement": sum(bool(re.match(BOILER, p["statement"])) for p in lit),
           "criteria": collections.Counter(p["verification"]["criteria"][:70] for p in lit).most_common(),
           "verifier_dir_exists": sum((root / p["verification"].get("verifier_repo", "-")).exists() for p in lit)}
    titles = sorted(((norm(p["title"]), p["id"]) for p in h), key=lambda x: len(x[0]))
    out["title_contained_in_other"] = [[ia, ib] for i, (a, ia) in enumerate(titles) if len(a.split()) >= 5
                                       for b, ib in titles[i + 1:] if a != b and a in b]
    domains, off, types, errors = collections.Counter(), [], collections.Counter(), 0
    for p in lit:
        f = work / "oa" / f"{p['id']}.json"
        if not f.exists():
            types["not_fetched"] += 1
            continue
        o = json.loads(f.read_text())
        errors += "error" in o
        types[o.get("type")] += 1
        pt = o.get("primary_topic") or {}
        dom = (pt.get("domain") or {}).get("display_name")
        domains[dom] += 1
        if dom and dom not in ("Health Sciences", "Life Sciences"):
            off.append({"id": p["id"], "title": p["title"][:90], "openalex_domain": dom,
                        "field": (pt.get("field") or {}).get("display_name")})
    out.update({"fetch_errors": errors, "openalex_domain": domains.most_common(),
                "off_domain_entries": off, "source_types": types.most_common()})
    (work / "catalogue.json").write_text(json.dumps(out, indent=1, ensure_ascii=False))
    print({k: (v if not isinstance(v, list) or len(v) < 12 else f"{len(v)} items") for k, v in out.items()})


if __name__ == "__main__":
    step, work, root = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
    {"fetch": fetch, "audit": audit}[step](work, root)
