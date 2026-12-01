#!/usr/bin/env python3
"""LIFE-20128 spec-audit evidence: is "objectively beating the public baseline" well defined
for a contributor-authored, fixed-seed simulation benchmark?

Task simulated: two-group differential-abundance (DA) testing on sparse, compositional
16S-like count tables -- the methodological issue the source editorial itself raises
(sampling fraction / normalisation changes the set of DA taxa; doi:10.3389/frchs.2023.1215831).

IMPORTANT SCOPE NOTE
  * The generator is SYNTHETIC. Its parameters are explicit design choices (one dominant
    endosymbiont-like taxon, small n, sparse counts); they are NOT fitted to any real
    arachnid dataset and no biological conclusion is drawn from them.
  * The three methods are deliberately simple stand-ins (not ALDEx2 / ANCOM-BC / DESeq2).
  * This is NOT a solution claim for LIFE-20128. It only measures how much the outcome of
    "method X beats baseline B" depends on choices the current criterion leaves free:
    (1) generator parameters, (2) the seed, (3) the scalar used to define "beats".

Requires: Python >= 3.10, numpy, scipy.   Run:  python da_audit.py
Writes:  da_audit_results.json  (deterministic for fixed numpy/scipy versions)
"""
from __future__ import annotations

import hashlib
import itertools
import json
import platform
import sys

import numpy as np
import scipy
from scipy.stats import mannwhitneyu

MASTER_SEED = 20128
N_REPS = 400            # independent datasets (seeds) per grid cell
P_TAXA = 200            # taxa per table
N_PER_GROUP = 20        # samples per group
DOMINANT_SHARE = 0.90   # share of absolute load held by taxon 0 in group 1 (design choice)
N_DA = 20               # truly DA taxa among the 199 non-dominant taxa
LOG2FC = 2.0            # |log2 fold change| of truly DA taxa (absolute abundance)
SIGMA_BASE = 1.5        # log-sd of baseline abundances of non-dominant taxa
SIGMA_BIO = 0.5         # log-sd of per-sample biological noise
DEPTH_G1 = 20000        # median sequencing depth, group 1
SIGMA_DEPTH = 0.3       # log-sd of sequencing depth
PREV_FILTER = 0.10      # taxa present in < 10% of samples are not tested
ALPHA = 0.05            # nominal BH level
METHODS = ("TSS-W", "RAR-W", "CLR-W")
BASELINE = "TSS-W"      # relative abundance + Wilcoxon + BH: the natural "public baseline" candidate

# Generator settings the catalog criterion does not constrain:
GRID = {
    "dominant_load_fold_g2": (1.0, 10.0),   # endosymbiont absolute load in group 2 / group 1
    "depth_ratio_g1_over_g2": (1.0, 10.0),  # sequencing depth confounded with group or not
    "effect_direction": ("balanced", "all_up"),
}


def bh(p: np.ndarray) -> np.ndarray:
    """Benjamini-Hochberg adjusted p-values (1-D, NaN = not tested)."""
    q = np.full_like(p, np.nan, dtype=float)
    ok = ~np.isnan(p)
    m = int(ok.sum())
    if m == 0:
        return q
    pv = p[ok]
    order = np.argsort(pv)
    ranked = pv[order] * m / np.arange(1, m + 1)
    ranked = np.minimum.accumulate(ranked[::-1])[::-1]
    out = np.empty(m)
    out[order] = np.minimum(ranked, 1.0)
    q[ok] = out
    return q


def simulate(rng: np.random.Generator, load_fold: float, depth_ratio: float, direction: str, n_da: int = N_DA):
    """One two-group count table. Returns counts (2n x p), group labels, boolean truth (p,)."""
    n, p = N_PER_GROUP, P_TAXA
    base = np.exp(rng.normal(0.0, SIGMA_BASE, p - 1))
    base = base / base.sum() * (1.0 - DOMINANT_SHARE)
    mu1 = np.concatenate(([DOMINANT_SHARE], base))          # absolute abundance, group 1
    mu2 = mu1.copy()
    mu2[0] *= load_fold
    da = rng.choice(np.arange(1, p), size=n_da, replace=False)
    if direction == "balanced":
        signs = np.where(np.arange(n_da) % 2 == 0, 1.0, -1.0)
        rng.shuffle(signs)
    else:
        signs = np.ones(n_da)
    mu2[da] *= 2.0 ** (LOG2FC * signs)
    truth = np.zeros(p, dtype=bool)
    truth[da] = True
    if load_fold != 1.0:
        truth[0] = True                                      # the dominant taxon truly changes
    group = np.repeat([0, 1], n)
    mu = np.where(group[:, None] == 0, mu1[None, :], mu2[None, :])
    absolute = mu * np.exp(rng.normal(0.0, SIGMA_BIO, (2 * n, p)))
    prop = absolute / absolute.sum(axis=1, keepdims=True)
    med_depth = np.where(group == 0, DEPTH_G1, DEPTH_G1 / depth_ratio)
    depth = np.maximum(np.round(med_depth * np.exp(rng.normal(0.0, SIGMA_DEPTH, 2 * n))), 100).astype(np.int64)
    counts = np.vstack([rng.multinomial(int(d), pr) for d, pr in zip(depth, prop)])
    return counts, group, truth


def transform(method: str, counts: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    if method == "TSS-W":
        return counts / counts.sum(axis=1, keepdims=True)
    if method == "RAR-W":
        dmin = int(counts.sum(axis=1).min())
        return np.vstack([rng.multivariate_hypergeometric(row, dmin, method="marginals") for row in counts]).astype(float)
    if method == "CLR-W":
        lx = np.log(counts + 0.5)
        return lx - lx.mean(axis=1, keepdims=True)
    raise ValueError(method)


def discoveries(method: str, counts: np.ndarray, group: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    tested = (counts > 0).mean(axis=0) >= PREV_FILTER
    x = transform(method, counts, rng)
    pvals = np.full(counts.shape[1], np.nan)
    a, b = x[group == 0][:, tested], x[group == 1][:, tested]
    # asymptotic two-sided Mann-Whitney U with tie correction; constant columns give NaN -> p = 1
    res = mannwhitneyu(a, b, axis=0, alternative="two-sided", method="asymptotic")
    pv = np.where(np.isnan(res.pvalue), 1.0, res.pvalue)
    pvals[tested] = pv
    q = bh(pvals)
    return np.nan_to_num(q, nan=1.0) <= ALPHA


def score(disc: np.ndarray, truth: np.ndarray) -> tuple[float, float, float]:
    tp = int((disc & truth).sum())
    fp = int((disc & ~truth).sum())
    fdp = fp / max(tp + fp, 1)
    tpr = tp / int(truth.sum())
    f1 = 2 * tp / max(2 * tp + fp + int(truth.sum()) - tp, 1)
    return fdp, tpr, f1


def run_cell(cell_index: int, load_fold: float, depth_ratio: float, direction: str) -> dict:
    per = {m: np.zeros((N_REPS, 3)) for m in METHODS}
    for rep in range(N_REPS):
        rng = np.random.default_rng(np.random.SeedSequence([MASTER_SEED, cell_index, rep]))
        counts, group, truth = simulate(rng, load_fold, depth_ratio, direction)
        for mi, m in enumerate(METHODS):
            mrng = np.random.default_rng(np.random.SeedSequence([MASTER_SEED, cell_index, rep, 1000 + mi]))
            per[m][rep] = score(discoveries(m, counts, group, mrng), truth)
    out = {"cell": cell_index, "dominant_load_fold_g2": load_fold, "depth_ratio_g1_over_g2": depth_ratio,
           "effect_direction": direction, "methods": {}}
    for m in METHODS:
        fdp, tpr, f1 = per[m].T
        se = fdp.std(ddof=1) / np.sqrt(N_REPS)
        out["methods"][m] = {
            "FDR_mean_FDP": round(float(fdp.mean()), 4),
            "FDR_se": round(float(se), 4),
            "FDR_lower95_one_sided": round(float(fdp.mean() - 1.645 * se), 4),
            "FDR_upper95_one_sided": round(float(fdp.mean() + 1.645 * se), 4),
            "power_mean_TPR": round(float(tpr.mean()), 4),
            "F1_mean": round(float(f1.mean()), 4),
            # violation is declared only when the one-sided 95% LOWER bound of mean FDP exceeds alpha,
            # so a calibrated method is not failed by Monte-Carlo noise
            "FDR_violation_detected": bool(fdp.mean() - 1.645 * se > ALPHA),
        }
    # single-seed outcomes: what a contributor who reports ONE fixed seed would see
    seedwise = {}
    for m in METHODS:
        if m == BASELINE:
            continue
        d = per[m][:, 2] - per[BASELINE][:, 2]             # paired F1 difference per seed
        se_d = d.std(ddof=1) / np.sqrt(N_REPS)
        frac_win = float((d > 0).mean())
        seedwise[m] = {
            "mean_F1_diff_vs_baseline": round(float(d.mean()), 4),
            "mean_F1_diff_ci95": [round(float(d.mean() - 1.96 * se_d), 4), round(float(d.mean() + 1.96 * se_d), 4)],
            "frac_single_seeds_strictly_beating_baseline_F1": round(frac_win, 4),
            "frac_single_seeds_strictly_losing_F1": round(float((d < 0).mean()), 4),
            "prob_at_least_one_winning_seed_in_10": round(1.0 - (1.0 - frac_win) ** 10, 4),
        }
    out["single_seed_vs_baseline"] = seedwise
    # winners under three definitions of "beats"
    ms = out["methods"]
    out["winner_by_raw_power"] = max(METHODS, key=lambda k: ms[k]["power_mean_TPR"])
    out["winner_by_F1"] = max(METHODS, key=lambda k: ms[k]["F1_mean"])
    ctrl = [k for k in METHODS if not ms[k]["FDR_violation_detected"]]
    out["winner_by_power_among_FDR_controlling"] = max(ctrl, key=lambda k: ms[k]["power_mean_TPR"]) if ctrl else None
    return out


def negative_control(depth_ratio: float, reps: int = 200) -> dict:
    """No truly differential taxon at all: every discovery is false. Checks the generator/test pipeline
    (equal depth: BH must keep P(any discovery) near alpha) and isolates the depth-confounding mechanism."""
    n_false = {m: [] for m in METHODS}
    zero_frac = []
    for rep in range(reps):
        rng = np.random.default_rng(np.random.SeedSequence([MASTER_SEED, 9000 + int(depth_ratio), rep]))
        counts, group, truth = simulate(rng, 1.0, depth_ratio, "balanced", n_da=0)
        assert not truth.any()
        zero_frac.append([(counts[group == 0] == 0).mean(), (counts[group == 1] == 0).mean()])
        for mi, m in enumerate(METHODS):
            mrng = np.random.default_rng(np.random.SeedSequence([MASTER_SEED, 9000 + int(depth_ratio), rep, 1000 + mi]))
            n_false[m].append(int(discoveries(m, counts, group, mrng).sum()))
    z = np.asarray(zero_frac).mean(axis=0)
    return {"depth_ratio_g1_over_g2": depth_ratio, "n_reps": reps,
            "mean_zero_fraction_g1": round(float(z[0]), 4), "mean_zero_fraction_g2": round(float(z[1]), 4),
            "methods": {m: {"mean_false_discoveries_per_table": round(float(np.mean(v)), 3),
                            "frac_tables_with_any_false_discovery": round(float(np.mean(np.asarray(v) > 0)), 4)}
                        for m, v in n_false.items()}}


def main() -> int:
    cells = []
    keys = list(GRID)
    for ci, combo in enumerate(itertools.product(*(GRID[k] for k in keys))):
        cells.append(run_cell(ci, *combo))
        c = cells[-1]
        print(f"cell {ci} load x{combo[0]:g} depth-ratio {combo[1]:g} {combo[2]:8s} | " + " | ".join(
            f"{m}: FDR {c['methods'][m]['FDR_mean_FDP']:.3f} pow {c['methods'][m]['power_mean_TPR']:.3f} F1 {c['methods'][m]['F1_mean']:.3f}"
            for m in METHODS), flush=True)
    summary = {
        "n_cells": len(cells),
        "distinct_winners_by_F1": sorted({c["winner_by_F1"] for c in cells}),
        "distinct_winners_by_raw_power": sorted({c["winner_by_raw_power"] for c in cells}),
        "distinct_winners_by_power_among_FDR_controlling": sorted({str(c["winner_by_power_among_FDR_controlling"]) for c in cells}),
        "cells_where_baseline_controls_FDR": [c["cell"] for c in cells if not c["methods"][BASELINE]["FDR_violation_detected"]],
        "cells_where_no_method_controls_FDR": [c["cell"] for c in cells if c["winner_by_power_among_FDR_controlling"] is None],
        "cells_where_raw_power_winner_fails_FDR_control": [c["cell"] for c in cells if c["methods"][c["winner_by_raw_power"]]["FDR_violation_detected"]],
    }
    for m in METHODS:
        if m == BASELINE:
            continue
        better = [c["cell"] for c in cells if c["single_seed_vs_baseline"][m]["mean_F1_diff_ci95"][0] > 0]
        worse = [c["cell"] for c in cells if c["single_seed_vs_baseline"][m]["mean_F1_diff_ci95"][1] < 0]
        summary[f"{m}_vs_{BASELINE}_F1"] = {
            "cells_significantly_better": better, "cells_significantly_worse": worse,
            "ranking_reverses_across_grid": bool(better and worse),
            "min_prob_winning_seed_in_10_over_cells_where_worse_on_average": (
                min(c["single_seed_vs_baseline"][m]["prob_at_least_one_winning_seed_in_10"] for c in cells if c["cell"] in worse)
                if worse else None),
        }
    result = {
        "problem_id": "LIFE-20128",
        "purpose": "spec-audit evidence; synthetic generator, not fitted to real data; not a solution claim",
        "config": {"master_seed": MASTER_SEED, "n_reps": N_REPS, "p_taxa": P_TAXA, "n_per_group": N_PER_GROUP,
                   "dominant_share": DOMINANT_SHARE, "n_da": N_DA, "log2fc": LOG2FC, "sigma_base": SIGMA_BASE,
                   "sigma_bio": SIGMA_BIO, "depth_g1": DEPTH_G1, "sigma_depth": SIGMA_DEPTH,
                   "prevalence_filter": PREV_FILTER, "alpha": ALPHA, "methods": list(METHODS), "baseline": BASELINE,
                   "grid": {k: list(v) for k, v in GRID.items()}},
        "environment": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__},
        "cells": cells,
        "negative_controls_no_true_signal": [negative_control(1.0), negative_control(10.0)],
        "summary": summary,
    }
    body = json.dumps({k: v for k, v in result.items() if k != "environment"}, sort_keys=True).encode()
    result["results_sha256_excluding_environment"] = hashlib.sha256(body).hexdigest()
    with open("da_audit_results.json", "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1)
        fh.write("\n")
    print(json.dumps(summary, indent=1))
    print("results sha256 (excluding environment):", result["results_sha256_excluding_environment"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
