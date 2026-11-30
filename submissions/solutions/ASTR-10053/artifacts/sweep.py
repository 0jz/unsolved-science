#!/usr/bin/env python3
"""
ASTR-10053 -- parallel driver for the binary-single scattering sweep.

final_parsec.hardness runs its (impact parameter, phase) grid serially.  This
driver runs the same grid through a fork-based process pool, which is the only
context that works reliably on macOS here: the default spawn context re-imports
this module in every worker and deadlocked in testing.

Task lists are built for every separation up front, so a separation that starts
late still finishes as soon as a worker frees up, and C is computed from the
full phase-averaged grid exactly as final_parsec.hardness does.
"""

import json
import os
import sys
import time
from multiprocessing import get_context

import numpy as np

import final_parsec as F

HERE = os.path.dirname(os.path.abspath(__file__))


def grid(a, sigma, nb, nphase):
    b_max = 1.2 * np.sqrt(a ** 2 + 2.0 * F.G * F.M_TOT * a / sigma ** 2)
    d_start = 3.5 * b_max
    r_stop = 2.2 * d_start
    bs = np.linspace(0.05 * a, b_max, nb)
    phases = np.linspace(0, 2 * np.pi, nphase, endpoint=False)
    tasks = [(a, sigma, float(b), F.M3, float(ph), d_start, r_stop)
             for ph in phases for b in bs]
    return dict(a=a, b_max=b_max, d_start=d_start, bs=bs, phases=phases, tasks=tasks)


def summarise(g, vals):
    """Reduce a (phase, b) grid to C and eta.

    A small impact parameter can end with the star captured instead of escaping
    (the encounter becomes an exchange or a disruption), and such a run has no
    asymptotic Delta(1/a).  Those bins are returned as NaN.  At a = 1 the
    smallest impact parameters fail often enough to leave whole leading columns
    empty, which would poison the whole trapezoid, so the integral starts at the
    first impact parameter with a usable mean and any remaining gaps are filled
    by linear interpolation.  Dropping leading bins is harmless here because the
    integrand carries a factor b: the first bin contributes ~b0^2.
    """
    a, sigma, bs, b_max = g["a"], SIGMA, g["bs"], g["b_max"]
    nphase = len(g["phases"])
    vals = np.asarray(vals, dtype=float).reshape(nphase, len(bs))
    n_valid = np.sum(np.isfinite(vals), axis=0)
    mean = np.nanmean(vals, axis=0)
    sem = (np.nanstd(vals, axis=0, ddof=1) / np.sqrt(np.maximum(n_valid, 1))
           if nphase > 1 else np.zeros_like(mean))

    idx = np.flatnonzero(np.isfinite(mean))
    if idx.size < 2:
        return dict(a=float(a), C=float("nan"), eta=float("nan"), fails=int((~np.isfinite(vals)).sum()))
    i0 = int(idx[0])
    bs_used = bs[i0:]
    keep = idx[idx >= i0]
    m2 = np.interp(np.arange(len(bs) - i0), keep - i0, mean[keep])
    e2 = np.interp(np.arange(len(bs) - i0), keep - i0, sem[keep])

    integ = 2.0 * np.pi * np.trapezoid(bs_used * m2, bs_used)
    integ_err = 2.0 * np.pi * np.trapezoid(bs_used * e2, bs_used)
    m3 = F.M3
    return dict(a=float(a), sigma=float(sigma), b_max=float(b_max),
                nphase=int(nphase), nb=int(len(bs)),
                b0_used=float(bs_used[0]),
                fails=int(np.sum(~np.isfinite(vals))),
                sigma_cross=float(integ / m3),
                C=float(sigma ** 2 * integ / m3),
                C_err=float(sigma ** 2 * integ_err / m3),
                eta=float(a * integ / (np.pi * b_max ** 2)),
                b=bs.tolist(), d_inv_a=mean.tolist(),
                d_inv_a_sem=sem.tolist(),
                n_valid=n_valid.tolist())


SIGMA = 0.1


def main():
    nproc = int(os.environ.get("NPROC", "8"))
    nb = int(sys.argv[sys.argv.index("--nb") + 1]) if "--nb" in sys.argv else 24
    nphase = int(sys.argv[sys.argv.index("--nphase") + 1]) if "--nphase" in sys.argv else 8
    aset = ([float(x) for x in sys.argv[sys.argv.index("--a") + 1].split(",")]
            if "--a" in sys.argv else [1.0, 2.0, 4.0, 8.0])

    grids = [grid(a, SIGMA, nb, nphase) for a in aset]
    owners, tasks = [], []
    for gi, g in enumerate(grids):
        owners.extend([gi] * len(g["tasks"]))
        tasks.extend(g["tasks"])
    print("total tasks %d over %d separations, %d workers"
          % (len(tasks), len(grids), nproc), flush=True)

    t0 = time.time()
    ctx = get_context("fork")
    out = [[] for _ in grids]
    with ctx.Pool(nproc) as pool:
        for k, (gi, v) in enumerate(zip(owners, pool.imap(F._scatter_task, tasks,
                                                          chunksize=1)), 1):
            out[gi].append(v)
            if k % 40 == 0 or k == len(tasks):
                el = time.time() - t0
                print("  %d/%d  %.0fs elapsed, %.1fs left"
                      % (k, len(tasks), el, el / k * (len(tasks) - k)), flush=True)

    os.makedirs(os.path.join(HERE, "artifacts"), exist_ok=True)
    summary = {}
    for g, vals in zip(grids, out):
        r = summarise(g, vals)
        p = os.path.join(HERE, "artifacts", "hard_a%.4g.json" % g["a"])
        with open(p, "w") as fh:
            json.dump(r, fh, indent=2)
        summary["a=%.4g" % g["a"]] = r
        print("a=%-4.1f b_max=%-6.2f C=%6.2f +- %5.2f  eta=%.4f  fails=%d/%d"
              "  b0_used=%.3f"
              % (r["a"], r["b_max"], r["C"], r["C_err"], r["eta"], r["fails"],
                 r["nphase"] * r["nb"], r["b0_used"]), flush=True)

    Cs = np.array([r["C"] for r in summary.values()])
    print("\nC = %.2f +- %.2f (max-min %.2f, %.1f%% of mean) over a = %s"
          % (Cs.mean(), Cs.std(ddof=1), Cs.max() - Cs.min(),
             100 * (Cs.max() - Cs.min()) / Cs.mean(),
             ", ".join("%.0f" % r["a"] for r in summary.values())))


if __name__ == "__main__":
    main()
