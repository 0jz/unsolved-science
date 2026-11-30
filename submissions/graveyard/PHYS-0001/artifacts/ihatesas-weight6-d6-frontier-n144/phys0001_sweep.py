#!/usr/bin/env python3
"""Exhaustive weight-6 BB sweep at one n, exact distance up to 6."""
from __future__ import annotations

import argparse
import json
import time

import bb_frontier as bf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--w", type=int, default=6)
    ap.add_argument("--frac", type=float, default=0.15)
    args = ap.parse_args()
    n, W = args.n, args.w
    min_k = -(-args.frac * n // 1)
    out = {"n": n, "min_k": min_k, "shapes": {}}
    for l in range(2, n // 2 + 1):
        if n % (2 * l) or n // (2 * l) < 2:
            continue
        m = n // (2 * l)
        if l > m:
            continue
        t0 = time.time()
        rows = bf.sweep(l, m, W, min_k)
        front = {}
        for r in rows:
            key = r["d"] if r["d"] is not None else W + 1
            front[str(key)] = max(front.get(str(key), 0), r["k"])
        best = max(rows, key=lambda r: (r["d"] or 0, r["k"])) if rows else None
        out["shapes"][f"{l}x{m}"] = {
            "rate_qualified": len(rows), "max_k_per_d": front,
            "best": {"k": best["k"], "d": best["d"],
                     "A": [list(t) for t in best["A"]],
                     "B": [list(t) for t in best["B"]]} if best else None,
            "seconds": round(time.time() - t0, 1),
        }
        print(f"n={n} {l}x{m}: rate_ok={len(rows)} front={front} "
              f"best={(best['k'], best['d']) if best else None} ({time.time() - t0:.0f}s)",
              flush=True)
        with open(f"bb{n}.json", "w", encoding="utf-8") as fh:
            json.dump(out, fh, indent=1)


if __name__ == "__main__":
    main()
