#!/usr/bin/env python3
"""Summarise the PHYS-0001 [[72,12,6]] circuit-level sweep: break-even pseudo-threshold."""
import json
import math
import sys

K = 12  # logical qubits of the [[72,12,6]] code


def main(path="sweep72.jsonl"):
    pts = []
    for line in open(path):
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            d = json.loads(line)
        except json.JSONDecodeError:
            continue
        if "p" in d:
            pts.append(d)
    pts.sort(key=lambda d: d["p"])
    print(f"{'p':>8} {'shots':>7} {'fails':>6} {'block LER':>10} {'per-cycle':>10} "
          f"{'k*p':>8} {'posts per LER':>13}")
    for d in pts:
        pk = d["per_cycle"]
        print(f"{d['p']:>8.4f} {d['shots']:>7} {d['fail']:>6} {d['ler']:>10.2e} "
              f"{pk:>10.2e} {K * d['p']:>8.2e} {1 / pk if pk else float('inf'):>13.0f}")

    # break-even: per-cycle logical error rate equals k*p (Bravyi et al. pseudo-threshold)
    cross = None
    for a, b in zip(pts, pts[1:]):
        fa = a["per_cycle"] - K * a["p"]
        fb = b["per_cycle"] - K * b["p"]
        if fa < 0 <= fb:
            # linear interpolation in log p
            t = -fa / (fb - fa)
            cross = math.exp(math.log(a["p"]) + t * (math.log(b["p"]) - math.log(a["p"])))
    print("\nbreak-even pseudo-threshold (per-cycle LER = k*p):",
          f"{cross * 100:.3f}%" if cross else "not bracketed by the sweep")
    if pts:
        lowest = pts[0]
        print(f"lowest measured: p={lowest['p']:.4f} -> block LER {lowest['ler']:.2e} "
              f"({lowest['fail']}/{lowest['shots']}), per-cycle {lowest['per_cycle']:.2e}")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "sweep72.jsonl")
