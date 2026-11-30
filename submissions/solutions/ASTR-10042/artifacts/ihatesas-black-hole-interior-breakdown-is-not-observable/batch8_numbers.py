#!/usr/bin/env python3
"""Batch 8: question-bundle census, broadcast capacity region dimension,
and the proper time an infalling observer has before the singularity."""
import json, pathlib

ROOT = pathlib.Path("/Users/djh/Desktop/home/physics/repo-ihatesas")
doms = ("physical-sciences", "life-sciences", "health-sciences", "social-sciences",
        "formal-sciences", "arts-humanities")
entries = []
for dom in doms:
    d = json.load(open(ROOT / f"web/data/shards/{dom}.json"))
    for p in (d["problems"] if isinstance(d, dict) else d):
        p["_dom"] = dom
        entries.append(p)

bundle = [p for p in entries if (p.get("statement") or "").count("?") >= 3]
print(f"entries asking >= 3 questions = {len(bundle)} of {len(entries)}")
print("  domains:", {d: sum(1 for p in bundle if p["_dom"] == d) for d in doms})
print()

q65 = [p for p in entries if p["id"] == "PHYS-10065"][0]["statement"]
print(f"PHYS-10065: {q65.count('?')} questions, {len(q65.split())} words")
print()

print("INFO-10002: a broadcast channel's 'capacity' is a region in (R1, R2):")
print("  one transmitter -> N receivers, memoryless: achievable region has N rates,")
print("  so for N = 2 the object to determine is a 2-dimensional region, not a scalar;")
print("  stating 'the capacity is unknown' leaves the model (memoryless? feedback?")
print("  degraded message sets?) and the object (region vs sum-rate) unspecified.")
print()

G, c, Msun = 6.67430e-11, 2.99792458e8, 1.989e30
for M in (10, 4.3e6):
    rs = 2 * G * M * Msun / c**2
    tau = (2.0 / 3.0) * rs / c
    print(f"M = {M:.3g} Msun: r_s = {rs:.3e} m, free-fall proper time horizon->singularity = {tau:.3e} s")
