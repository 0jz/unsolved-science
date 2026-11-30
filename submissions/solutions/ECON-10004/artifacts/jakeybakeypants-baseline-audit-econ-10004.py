#!/usr/bin/env python3
"""Audit clearing and history attribution in a seeded Scarf market benchmark."""

import json
import math
import random
import statistics
from pathlib import Path


RESULTS = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10004.json")
SEED = 10004
BASE_STARTS = 32
STEPS = 1200
DT = 0.05
TAIL_POINTS = 201
MAX_CLEARING_RESIDUAL = 0.01
MAX_TERMINAL_PRICE_STEP = 1e-7
NUM_GOODS = 3


def normalize_sum(prices):
    scale = sum(prices)
    return tuple(price / scale for price in prices)


def norm_inf(vector):
    return max(abs(value) for value in vector)


def difference(left, right):
    return tuple(a - b for a, b in zip(left, right, strict=True))


def scarf_excess(prices):
    """Agent i spends its one-unit endowment on equal amounts of i and i+1."""
    demand_by_agent = [prices[i] / (prices[i] + prices[(i + 1) % NUM_GOODS]) for i in range(NUM_GOODS)]
    return tuple(demand_by_agent[i] + demand_by_agent[i - 1] - 1 for i in range(NUM_GOODS))


def cobb_douglas_excess(prices):
    """All agents have equal expenditure weights and the same original endowments."""
    spending_per_good = sum(prices) / NUM_GOODS
    return tuple(spending_per_good / price - 1 for price in prices)


def shifted(prices, direction, scale):
    return tuple(price + scale * delta for price, delta in zip(prices, direction, strict=True))


def rk4_step(prices, excess, step):
    k1 = excess(prices)
    k2 = excess(shifted(prices, k1, step / 2))
    k3 = excess(shifted(prices, k2, step / 2))
    k4 = excess(shifted(prices, k3, step))
    increments = tuple(
        (d1 + 2 * d2 + 2 * d3 + d4) / 6
        for d1, d2, d3, d4 in zip(k1, k2, k3, k4, strict=True)
    )
    return shifted(prices, increments, step)


def trace(start, excess, *, refinement=1, shrinking_gain=False):
    prices = start
    trajectory = [start]
    for step in range(1, STEPS + 1):
        if shrinking_gain:
            prices = shifted(prices, excess(prices), DT / step**2)
        else:
            for _ in range(refinement):
                prices = rk4_step(prices, excess, DT / refinement)
        if min(prices) <= 0 or not all(map(math.isfinite, prices)):
            raise ValueError("Price integration exited the positive interior.")
        trajectory.append(prices)
    return trajectory


def make_starts():
    rng = random.Random(SEED)
    starts = []
    for _ in range(BASE_STARTS):
        while True:
            raw = tuple(math.exp(0.5 * (2 * rng.random() - 1)) for _ in range(NUM_GOODS))
            norm = math.sqrt(sum(value * value for value in raw) / NUM_GOODS)
            prices = tuple(value / norm for value in raw)
            if norm_inf(scarf_excess(prices)) >= 0.05:
                starts.append(prices)
                break
    return starts


def tail_score(trajectory, excess):
    return max(norm_inf(excess(prices)) for prices in trajectory[-TAIL_POINTS:])


def score_paths(paths, excess):
    tail_residuals = [tail_score(path, excess) for path in paths]
    terminal_price_steps = [
        norm_inf(difference(normalize_sum(path[-1]), normalize_sum(path[-2]))) for path in paths
    ]
    return {
        "paths": len(paths),
        "terminal_small_price_step_passes": sum(step <= MAX_TERMINAL_PRICE_STEP for step in terminal_price_steps),
        "sustained_clearing_passes": sum(error <= MAX_CLEARING_RESIDUAL for error in tail_residuals),
        "median_terminal_normalized_price_step": round(statistics.median(terminal_price_steps), 12),
        "median_tail_max_clearing_residual": round(statistics.median(tail_residuals), 8),
        "minimum_tail_max_clearing_residual": round(min(tail_residuals), 8),
    }


def rotating_label_pool(path):
    """Pool identically constructed markets after cyclic relabeling their goods."""
    rotations = [path, [p[1:] + p[:1] for p in path], [p[2:] + p[:2] for p in path]]
    means = [
        tuple(statistics.fmean(group) for group in zip(
            *(normalize_sum(prices) for prices in same_round), strict=True
        ))
        for same_round in zip(*rotations, strict=True)
    ]
    return rotations, means


def next_normalized_quote(prices, signal):
    return normalize_sum(tuple(p * math.exp(DT * z) for p, z in zip(prices, signal, strict=True)))


def history_control(start_prices):
    current = normalize_sum((1.2, 0.9, 0.9))
    current_excess = scarf_excess(current)
    memoryless_quote = next_normalized_quote(current, current_excess)
    differences = []
    for prior in start_prices:
        prior_vectors = (prior, prior[1:] + prior[:1])
        history_quotes = [
            next_normalized_quote(
                current,
                tuple(0.5 * (now + old) for now, old in zip(current_excess, scarf_excess(old_prices), strict=True)),
            )
            for old_prices in prior_vectors
        ]
        differences.append(norm_inf(difference(*history_quotes)))
    return {
        "matched_history_pairs": len(differences),
        "memoryless_price_step_difference": norm_inf(difference(memoryless_quote, memoryless_quote)),
        "memoryful_price_step_differences_above_1e_6": sum(value > 1e-6 for value in differences),
        "median_memoryful_normalized_quote_difference": round(statistics.median(differences), 8),
    }


def main():
    starts = make_starts()
    original_paths = [trace(start, scarf_excess) for start in starts]
    half_step_paths = [trace(start, scarf_excess, refinement=2) for start in starts]
    pooled_controls = [rotating_label_pool(path) for path in original_paths]
    pooled_paths = [pooled for _, pooled in pooled_controls]
    unpooled_paths = [rotation for rotations, _ in pooled_controls for rotation in rotations]
    shrinking_paths = [trace(start, scarf_excess, shrinking_gain=True) for start in starts]
    stable_paths = [trace(start, cobb_douglas_excess) for start in starts]

    max_refinement_delta = max(
        norm_inf(difference(normalize_sum(p1), normalize_sum(p2)))
        for original, refined in zip(original_paths, half_step_paths, strict=True)
        for p1, p2 in zip(original, refined, strict=True)
    )
    max_walras_value_error = max(
        abs(sum(p * z for p, z in zip(prices, scarf_excess(prices), strict=True)))
        for path in original_paths
        for prices in path
    )
    report = {
        "problem_id": "ECON-10004",
        "method": {
            "scope": "Deterministic simulation of a price-only pure exchange setting, with no off-equilibrium trades, executed contracts, or human participants.",
            "economy": "Three goods and three traders. Trader i is endowed with one unit of good i and nothing else, and has utility min(x_i,x_(i+1 mod 3)). Its derived demand for each of the two goods is p_i/(p_i+p_(i+1)). Aggregate supply is (1,1,1).",
            "dynamics": "Integrate all three coordinates of dp/dt = Z(p) using fixed-step RK4. Keep the original integration units and normalize prices to sum one only for displayed price metrics. Initial price vectors have Euclidean norm sqrt(3).",
            "start_generator": "Independent log prices uniformly on [-0.5,0.5), conditioned on initial max absolute excess demand at least 0.05 and scaled to Euclidean norm sqrt(3).",
            "pooling_control": "Give the three cyclic relabelings of each three-good market equal weight. At each recorded round, average their normalized quotes and evaluate the Scarf excess demand at that average.",
            "shrinking_gain_control": "Update p by adding (0.05/t^2)Z(p), with one update each recorded round t. Small final quote movement can arise from the finite total step size.",
            "stable_control": "Replace utilities by equal-weight Cobb–Douglas, keeping unit endowments and starts fixed. With sum(p)/3 dollars spent on each good in aggregate, the clearing price ray has equal coordinates.",
            "history_control": "Force a common current normalized quote (0.4,0.3,0.3). Compare two archived excess-demand histories formed by rotating each seed's start prices. Compare p_i*exp(0.05*S_i), normalized to sum one, with current signal S=Z(p) or the retained state S=(Z(p)+Z(previous))/2. This is a constructed state test.",
        },
        "key_numbers": {
            "seed": SEED,
            "base_starts": len(starts),
            "recorded_transitions": STEPS,
            "rk4_time_step": DT,
            "tail_points": TAIL_POINTS,
            "clearing_residual_threshold": MAX_CLEARING_RESIDUAL,
            "terminal_normalized_price_step_threshold": MAX_TERMINAL_PRICE_STEP,
            "scarf_individual_paths": score_paths(unpooled_paths, scarf_excess),
            "scarf_pooled_rotations": score_paths(pooled_paths, scarf_excess),
            "scarf_shrinking_gain": score_paths(shrinking_paths, scarf_excess),
            "cobb_douglas_stable_control": score_paths(stable_paths, cobb_douglas_excess),
            "scarf_half_step_individual_clearing_passes": sum(
                tail_score(path, scarf_excess) <= MAX_CLEARING_RESIDUAL for path in half_step_paths
            ),
            "max_normalized_price_difference_rk4_half_step": round(max_refinement_delta, 12),
            "max_absolute_walras_value_identity_error": round(max_walras_value_error, 15),
            "history_control": history_control(starts),
        },
    }
    text = json.dumps(report, indent=2, allow_nan=False) + "\n"
    RESULTS.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
