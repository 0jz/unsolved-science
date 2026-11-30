#!/usr/bin/env python3
"""Batch 7 numbers: the PROT placeholder cluster, markup leakage, CS-10038 parameters."""
import json, re, pathlib

ROOT = pathlib.Path("/Users/djh/Desktop/home/physics/repo-ihatesas")
doms = ("physical-sciences", "life-sciences", "health-sciences", "social-sciences",
        "formal-sciences", "arts-humanities")
entries = []
for dom in doms:
    d = json.load(open(ROOT / f"web/data/shards/{dom}.json"))
    for p in (d["problems"] if isinstance(d, dict) else d):
        p["_dom"] = dom
        entries.append(p)

prot = [p for p in entries if p["id"].startswith("PROT-")]
print(f"PROT entries                 = {len(prot)}")
cites, years = [], []
for p in prot:
    m = re.search(r"\((\d{4}), ([\d,]+) citations\)", p.get("statement") or "")
    if m:
        years.append(int(m.group(1)))
        cites.append(int(m.group(2).replace(",", "")))
print(f"  with (year, citations)     = {len(cites)}")
print(f"  citation total             = {sum(cites):,}")
print(f"  top                        = {max(cites):,}")
print(f"  year range                 = {min(years)}-{max(years)}")
print(f"  statement starts identical = {sum(1 for p in prot if (p.get('statement') or '').startswith('Protein folding'))}")
print()

mk = [p for p in entries if "{{" in (p.get("statement") or "")]
print(f"entries with raw {{{{template}}}} markup = {len(mk)} of {len(entries)}")
print("  domains:", {d: sum(1 for p in mk if p['_dom'] == d) for d in doms})
print()

print("CS-10038: free parameters b >= 2 and k >= 1 -> countably infinite family;")
print("for a fixed base the digit alphabet has b symbols, so 1 <= k <= b.")
print(f"parameter pairs with 2 <= b <= 16, 1 <= k <= b: {sum(range(1,17))}")
