"""Replay the HUM-20055 intake and identifiability audit with Python 3.10+."""

import argparse
import json
import random
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb, factorial, lcm, sqrt
from statistics import NormalDist

ALPHA = F(1, 20)
P_NULL = F(2, 5)
ICCS = tuple(F(i, 20) for i in range(7))
SEED = 20055
CATALOG_COMMIT = "b85742e2961a36d117d7f582c92b353e4e8127ad"
SOURCE_TITLE = (
    "Teachers’ use of open questions: investigating the various functions "
    "of open questions as a mediating tool in early literacy education"
)
TABLE_1 = (
    (3, 1, 4),     # Schools
    (5, 2, 7),     # Teachers
    (20, 12, 32),  # Lessons
    (222, 158, 380),
)
TABLE_3_OPEN = (161, 201)
TABLE_3_CLOSED = (181, 199)
TABLE_3_TOTAL = (342, 400)
TABLE_4_FUNCTIONS = (
    ("Class management", 68, 77),
    ("Factual elicitation", 2, 13),
    ("Cued elicitation", 3, 15),
    ("Building on content", 5, 11),
    ("Building on thinking", 39, 50),
    ("Recapping", 22, 11),
    ("Practicing skills", 0, 0),
    ("Checking prior knowledge", 2, 3),
    ("Developing vocabulary", 9, 5),
    ("Checking understanding", 4, 6),
    ("Developing reflection", 4, 10),
)
TABLE_4_TOTAL = (161, 201)
PROSE_OPEN_PER_MINUTE = (F(13, 10), F(17, 10))
FRAMES = (("open", TABLE_3_OPEN), ("all", TABLE_3_TOTAL))
CLUSTER_UNITS = (("teacher", TABLE_1[1][:2]), ("lesson", TABLE_1[2][:2]))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def require_rejected(operation, reason):
    try:
        operation()
    except RuntimeError as error:
        require(reason in str(error), f"Wrong rejection reason: {error}")
    else:
        raise RuntimeError(f"Expected rejection: {reason}")


def check_published_design():
    has_phrase = "open questions" in SOURCE_TITLE.casefold()
    require(has_phrase, "The title fixture lost the intake phrase")
    require(all(a + b == total for a, b, total in TABLE_1), "Table 1 totals changed")
    all_questions = tuple(a + b for a, b in zip(TABLE_3_OPEN, TABLE_3_CLOSED, strict=True))
    require(all_questions == TABLE_3_TOTAL, "Table 3 does not reconcile")

    row_sums = tuple(sum(row[column] for row in TABLE_4_FUNCTIONS) for column in (1, 2))
    require(len(TABLE_4_FUNCTIONS) == 11, "Wrong number of Table 4 function rows")
    require(TABLE_4_TOTAL == TABLE_3_OPEN, "Printed Table 4 and open counts disagree")
    require(row_sums == (158, 201), "Table 4 row sums changed")
    gap = tuple(total - counted for total, counted in zip(TABLE_4_TOTAL, row_sums, strict=True))
    require(gap == (3, 0), "Expected Table 4 discrepancy disappeared")

    minutes = TABLE_1[3][:2]
    pooled_open = tuple(F(total, time) for total, time in zip(TABLE_3_OPEN, minutes, strict=True))
    pooled_all = tuple(F(total, time) for total, time in zip(TABLE_3_TOTAL, minutes, strict=True))
    require(pooled_open == (F(161, 222), F(201, 158)), "Open exposure ratios changed")
    require(pooled_all == (F(57, 37), F(200, 79)), "All-question exposure ratios changed")
    for rates in (pooled_open, pooled_all):
        require(
            all(abs(rate - prose) > F(1, 20)
                for rate, prose in zip(rates, PROSE_OPEN_PER_MINUTE, strict=True)),
            "A pooled rate now matches the prose at reporting precision",
        )

    schools_a, schools_b, _ = TABLE_1[0]
    require((schools_a, schools_b) == (3, 1), "Unexpected school support")
    rows = ((1, 0, 0),) * schools_a + ((1, 1, 1),) * schools_b
    require(all(cohort == school for _, cohort, school in rows), "Columns differ")
    a_row, b_row = rows[0], rows[-1]
    minor = a_row[0] * b_row[1] - a_row[1] * b_row[0]
    require(minor == 1, "The two-column independence certificate failed")

    return {
        "catalog_intake": {
            "title_contains_discovery_phrase": has_phrase,
            "catalog_commit": CATALOG_COMMIT,
            "work": "W3215792879",
            "topic": "T12184",
            "scinet_recorded_subfield": "literature__literary-theory-criticism",
            "openalex_current_subfield": 3304,
        },
        "table4_coverage": {"rows": row_sums, "printed": TABLE_4_TOTAL, "gap": gap},
        "pooled_exposure": {
            "whole_class_minutes": minutes,
            "open_per_minute": pooled_open,
            "all_per_minute": pooled_all,
            "prose_open_per_minute": PROSE_OPEN_PER_MINUTE,
        },
        "cohort_school_rank": {"rows": rows, "nonzero_minor": minor, "rank": 2},
    }


def permutation_example(values, b_size):
    """Enumerate index allocations so identical outcomes retain multiplicity."""
    require(0 < b_size < len(values), "Allocation arms must be nonempty")
    total = sum(values)
    a_size = len(values) - b_size
    contrasts = {}
    for arm in combinations(range(len(values)), b_size):
        b_sum = sum(values[index] for index in arm)
        contrasts[arm] = F(b_sum, b_size) - F(total - b_sum, a_size)

    count = len(contrasts)
    low, high = min(contrasts.values()), max(contrasts.values())
    max_absolute = max(abs(low), abs(high))
    lower_tail = sum(value == low for value in contrasts.values())
    upper_tail = sum(value == high for value in contrasts.values())
    absolute_maximizers = tuple(arm for arm, value in contrasts.items() if abs(value) == max_absolute)
    return {
        "assignments": count,
        "doubled_tail": min(F(1), F(2 * min(lower_tail, upper_tail), count)),
        "absolute_statistic": F(len(absolute_maximizers), count),
        "minimum_contrast": low,
        "maximum_contrast": high,
        "absolute_maximizers_b_indices": absolute_maximizers,
    }


def check_assignment_resolution():
    teacher_values = tuple(F(i, 100) for i in range(6)) + (F(1),)
    designs = (
        ("teachers_5v2", teacher_values, 2, (21, F(2, 21), F(1, 21))),
        ("schools_3v1", (F(0), F(1, 100), F(2, 100), F(1)), 1, (4, F(1, 2), F(1, 4))),
        ("schools_2v2", (0, 1, 4, 10), 2, (6, F(1, 3), F(1, 3))),
        ("balanced_3v3", tuple(range(6)), 3, (20, F(1, 10), F(1, 10))),
        ("balanced_4v4", tuple(range(8)), 4, (70, F(1, 35), F(1, 35))),
    )
    results = {}
    for name, values, b_size, expected in designs:
        row = permutation_example(values, b_size)
        floors = row["assignments"], row["doubled_tail"], row["absolute_statistic"]
        require(floors == expected, f"Wrong assignment floors for {name}")
        if b_size * 2 == len(values):
            maximizers = row["absolute_maximizers_b_indices"]
            require(
                len(maximizers) == 2 and set(maximizers[0]).isdisjoint(maximizers[1]),
                f"Balanced design lost its complementary absolute maximum for {name}",
            )
        results[name] = row

    teacher = results["teachers_5v2"]
    require(teacher["maximum_contrast"] == F(101, 200), "Wrong teacher maximum")
    require(teacher["minimum_contrast"] == F(-223, 1000), "Wrong teacher minimum")
    require(teacher["absolute_maximizers_b_indices"] == ((5, 6),), "Wrong unique teacher maximizer")
    b_values = tuple(teacher_values[index] for index in teacher["absolute_maximizers_b_indices"][0])
    require(b_values == (F(1, 20), F(1)), "Wrong B outcomes at the teacher maximum")
    teacher["absolute_maximizer_b_values"] = b_values

    tied = permutation_example((0, 0, 1, 1), 2)
    require(tied["assignments"] == 6 and tied["absolute_statistic"] == F(1, 3),
            "Tied outcomes lost allocation multiplicity")

    seven_max = comb(7, 3)
    eight_splits = {"6v2": comb(8, 2), "5v3": comb(8, 3), "4v4": comb(8, 4)}
    minimum_assignments = ceil(2 / ALPHA)
    require(seven_max == 35 and minimum_assignments == 40, "Wrong seven-unit resolution")
    require(eight_splits == {"6v2": 28, "5v3": 56, "4v4": 70}, "Wrong eight-unit resolutions")
    require(seven_max < minimum_assignments <= eight_splits["5v3"], "Wrong resolution threshold")
    return {
        "assumption": "hypothetical complete uniform allocation with fixed outcomes under a sharp null",
        "designs": results,
        "minimum_assignments_for_doubled_tail": minimum_assignments,
        "seven_unit_maximum": seven_max,
        "eight_unit_allocations": eight_splits,
    }


def balanced_sizes(total, groups):
    require(0 < groups <= total, "Clusters must be nonempty")
    size, remainder = divmod(total, groups)
    return (size + 1,) * remainder + (size,) * (groups - remainder)


def alternating_bounds(positive_terms):
    """Bracket a decreasing alternating series starting with a positive term."""
    previous = total = F(0)
    for index, term in enumerate(positive_terms):
        previous, total = total, total + (-1) ** index * term
    return min(previous, total), max(previous, total)


@cache
def critical_squared_bounds():
    # Machin's identity and alternating-series bounds certify both normal CDF inequalities.
    atan5 = alternating_bounds(F(1, (2 * j + 1) * 5 ** (2 * j + 1)) for j in range(25))
    atan239 = alternating_bounds(F(1, (2 * j + 1) * 239 ** (2 * j + 1)) for j in range(25))
    pi_low = 16 * atan5[0] - 4 * atan239[1]
    pi_high = 16 * atan5[1] - 4 * atan239[0]
    z_low, z_high = F("1.95996398"), F("1.95996399")

    def integral_bounds(z):
        return alternating_bounds(
            z ** (2 * j + 1) / (2 ** j * factorial(j) * (2 * j + 1)) for j in range(25)
        )

    require(
        integral_bounds(z_low)[1] ** 2 < 2 * pi_low * F(19, 40) ** 2
        and integral_bounds(z_high)[0] ** 2 > 2 * pi_high * F(19, 40) ** 2,
        "Nominal normal cutoff was not enclosed",
    )
    return z_low ** 2, z_high ** 2


@cache
def rejection_table(n_a, n_b):
    """Exact rejection indicator for the uncorrected Pearson statistic / pooled z²."""
    require(n_a > 0 and n_b > 0, "Pearson comparison arms must be nonempty")
    cut_low, cut_high = critical_squared_bounds()
    total = n_a + n_b

    def rejects(a, b):
        pooled_count = a + b
        if pooled_count in (0, total):
            return False
        numerator = total * (a * n_b - b * n_a) ** 2
        denominator = n_a * n_b * pooled_count * (total - pooled_count)
        above_low = numerator * cut_low.denominator > denominator * cut_low.numerator
        above_high = numerator * cut_high.denominator > denominator * cut_high.numerator
        require(above_low == above_high, "A test statistic lies in the critical-value bracket")
        return above_high

    return tuple(bytes(rejects(a, b) for b in range(n_b + 1)) for a in range(n_a + 1))


def rising_table(start, step, size):
    products = [1]
    for i in range(size):
        products.append(products[-1] * (start + i * step))
    return products


@cache
def cluster_mass(size, p, rho):
    """Integer point masses over one common denominator."""
    require(size > 0 and 0 < p < 1 and 0 <= rho < 1, "Invalid cluster mass inputs")
    if rho == 0:
        weights = tuple(
            comb(size, x) * p.numerator ** x * (p.denominator - p.numerator) ** (size - x)
            for x in range(size + 1)
        )
        return weights, p.denominator ** size
    concentration = 1 / rho - 1
    a, b = p * concentration, (1 - p) * concentration
    step = lcm(a.denominator, b.denominator)
    a_int, b_int = int(a * step), int(b * step)
    a_rising, b_rising = rising_table(a_int, step, size), rising_table(b_int, step, size)
    weights = tuple(comb(size, x) * a_rising[x] * b_rising[size - x] for x in range(size + 1))
    return weights, rising_table(a_int + b_int, step, size)[size]


def design_effect(sizes, rho):
    return 1 + (F(sum(size * size for size in sizes), sum(sizes)) - 1) * rho


def arm_mass(sizes, rho):
    total = sum(sizes)
    require(sizes and all(size > 0 for size in sizes), "Cluster sizes must be positive")
    if rho == 0:
        weights, denominator = cluster_mass(total, P_NULL, rho)
    else:
        weights, denominator = [1], 1
        for size in sizes:
            cluster_weights, cluster_denominator = cluster_mass(size, P_NULL, rho)
            convolved = [0] * (len(weights) + size)
            for i, weight in enumerate(weights):
                for j, cluster_weight in enumerate(cluster_weights):
                    convolved[i + j] += weight * cluster_weight
            weights = convolved
            denominator *= cluster_denominator

    require(len(weights) == total + 1 and sum(weights) == denominator,
            "Wrong size or normalization for arm probability mass")
    mean = F(sum(i * weight for i, weight in enumerate(weights)), denominator)
    variance = F(sum(i * i * weight for i, weight in enumerate(weights)), denominator) - mean ** 2
    effect = design_effect(sizes, rho)
    m = F(total, len(sizes))
    cv_squared = sum((size - m) ** 2 for size in sizes) / (len(sizes) * m ** 2)
    require(effect == 1 + ((1 + cv_squared) * m - 1) * rho, "Design effect identity failed")
    require(mean == total * P_NULL, "Convolved arm mean changed")
    require(variance == P_NULL * (1 - P_NULL) * total * effect, "Convolved arm variance changed")
    return weights, denominator


@cache
def rejection_intervals(n_a, n_b):
    """Compress each certified mask row into half-open runs of rejecting counts."""
    intervals = []
    for row in rejection_table(n_a, n_b):
        runs = []
        start = row.find(b"\x01")
        while start != -1:
            stop = row.find(b"\x00", start)
            if stop == -1:
                stop = len(row)
            runs.append((start, stop))
            start = row.find(b"\x01", stop)
        intervals.append(tuple(runs))
    return tuple(intervals)


def exact_type_i(sizes_a, sizes_b, rho):
    weights_a, denominator_a = arm_mass(sizes_a, rho)
    weights_b, denominator_b = arm_mass(sizes_b, rho)
    prefix_b = [0]
    for weight in weights_b:
        prefix_b.append(prefix_b[-1] + weight)
    intervals = rejection_intervals(sum(sizes_a), sum(sizes_b))
    tail = sum(
        weight_a * sum(prefix_b[hi] - prefix_b[lo] for lo, hi in runs)
        for weight_a, runs in zip(weights_a, intervals, strict=True)
    )
    return F(tail, denominator_a * denominator_b)


def type_i_row(frame_index, unit_index, icc_index):
    measure, (n_a, n_b) = FRAMES[frame_index]
    unit, (groups_a, groups_b) = CLUSTER_UNITS[unit_index]
    rho = ICCS[icc_index]
    sizes_a, sizes_b = balanced_sizes(n_a, groups_a), balanced_sizes(n_b, groups_b)
    deff_a, deff_b = design_effect(sizes_a, rho), design_effect(sizes_b, rho)
    exact = exact_type_i(sizes_a, sizes_b, rho)
    require(0 <= exact <= 1, "Rejection probability outside [0,1]")
    if rho > 0:
        require(exact > ALPHA, f"Expected inflation for {measure}, {unit}, ICC {rho}")
    return {
        "frame": measure,
        "unit": unit,
        "rho": rho,
        "sizes_a": sizes_a,
        "sizes_b": sizes_b,
        "deff_a": deff_a,
        "deff_b": deff_b,
        "contrast_deff": (deff_a / n_a + deff_b / n_b) / (F(1, n_a) + F(1, n_b)),
        "effective_n_a": n_a / deff_a,
        "effective_n_b": n_b / deff_b,
        "exact_size": float(exact),
        "exact_size_fraction": exact,
    }


def check_clustered_null():
    cut_low, cut_high = critical_squared_bounds()
    core_rows = {
        (frame, 0, icc): type_i_row(frame, 0, icc)
        for frame in range(len(FRAMES))
        for icc in (0, 1)
    }
    rounded = tuple(round(row["exact_size_fraction"] * 100_000) for row in core_rows.values())
    require(rounded == (4982, 33720, 5016, 47661), "Exact teacher rejection fixtures changed")
    return {
        "assumptions": (
            "synthetic independent clusters and arms, equal-as-possible positive cluster sizes, "
            "a common Bernoulli marginal, and a beta-binomial mixing law at positive ICC"
        ),
        "marginal_p": P_NULL,
        "nominal_alpha": ALPHA,
        "pearson_cutoff_squared_bracket": (cut_low, cut_high),
        "zero_margin_rule": "retain the null when all labels are positive or all are negative",
        "teacher_cells": list(core_rows.values()),
    }, core_rows


def simulate_row(row, seed, reps):
    rng = random.Random(seed)
    binomial = getattr(rng, "binomialvariate", None)
    if binomial is None:
        # CPython 3.10 and 3.11 can draw the same law with individual Bernoulli trials.
        def binomial(size, probability):
            return sum(rng.random() < probability for _ in range(size))

    sizes_a, sizes_b, rho = row["sizes_a"], row["sizes_b"], row["rho"]
    n_a, n_b = sum(sizes_a), sum(sizes_b)
    total = n_a + n_b
    cutoff = NormalDist().inv_cdf(0.975) ** 2
    if rho == 0:
        p = float(P_NULL)

        def arm_draw(sizes):
            return binomial(sum(sizes), p)
    else:
        concentration = 1 / rho - 1
        a, b = float(P_NULL * concentration), float((1 - P_NULL) * concentration)

        def arm_draw(sizes):
            return sum(binomial(size, rng.betavariate(a, b)) for size in sizes)

    hits = 0
    for _ in range(reps):
        count_a, count_b = arm_draw(sizes_a), arm_draw(sizes_b)
        pooled = (count_a + count_b) / total
        if 0 < pooled < 1:
            difference = count_a / n_a - count_b / n_b
            variance = pooled * (1 - pooled) * (1 / n_a + 1 / n_b)
            hits += difference ** 2 > cutoff * variance
    exact = row["exact_size"]
    estimate = hits / reps
    se = sqrt(exact * (1 - exact) / reps)
    error = abs(estimate - exact)
    require(error <= 6 * se + 2 / reps,
            f"Monte Carlo mismatch for {row['frame']}, {row['unit']}, ICC {rho}")
    return {
        "seed": seed, "reps": reps, "mc_hits": hits, "mc_size": estimate,
        "mc_standard_error_under_exact_null": se, "mc_absolute_error": error,
    }


def extended_rows(core_rows, reps):
    rows = []
    for frame in range(len(FRAMES)):
        for unit in range(len(CLUSTER_UNITS)):
            for icc in range(len(ICCS)):
                index = frame, unit, icc
                row = core_rows[index].copy() if index in core_rows else type_i_row(*index)
                if reps is not None:
                    seed = SEED + 14 * frame + 7 * unit + icc
                    row.update(simulate_row(row, seed, reps))
                rows.append(row)
    require(len(rows) == 28, "Wrong exact grid size")
    return rows


def power_rows():
    normal = NormalDist()
    z_alpha, z_power = normal.inv_cdf(0.975), normal.inv_cdf(0.80)
    m = 32
    p_a = float(P_NULL)
    rows = []
    for p_b in (0.50, 0.45):
        p_bar = (p_a + p_b) / 2
        difference = p_b - p_a
        for cv in (0.0, 0.5):
            for rho in (F(1, 20), F(3, 20), F(3, 10)):
                deff = 1 + ((1 + cv ** 2) * m - 1) * float(rho)
                v0 = 2 * p_bar * (1 - p_bar) * deff / m
                v1 = (p_a * (1 - p_a) + p_b * (1 - p_b)) * deff / m
                k = max(4, ceil(((z_alpha * sqrt(v0) + z_power * sqrt(v1)) / difference) ** 2))
                critical, sd = z_alpha * sqrt(v0 / k), sqrt(v1 / k)
                power = normal.cdf((difference - critical) / sd) + normal.cdf((-difference - critical) / sd)
                require(power >= 0.80, "Approximate planning power below target")
                rows.append({
                    "p_a": p_a, "p_b": p_b, "mean_cluster_size": m, "size_cv": cv,
                    "rho": rho, "clusters_per_arm": k, "approx_power": power,
                })
    require(tuple(row["clusters_per_arm"] for row in rows) ==
            (31, 69, 125, 36, 83, 154, 123, 271, 494, 142, 329, 609),
            "Approximate planning fixtures changed")
    return rows


def paired_law(p, sensitivity, false_positive):
    """Complete (00, 01, 10, 11) law for equal-rate conditionally independent coders."""
    return tuple(
        p * sensitivity ** k * (1 - sensitivity) ** (2 - k)
        + (1 - p) * false_positive ** k * (1 - false_positive) ** (2 - k)
        for k in (0, 1, 1, 2)
    )


def agreement(counts):
    n00, n01, n10, n11 = counts
    n = sum(counts)
    require(n > 0 and all(count >= 0 for count in counts), "Invalid paired counts")
    r1, r2 = F(n10 + n11, n), F(n01 + n11, n)
    observed = F(n00 + n11, n)
    expected = r1 * r2 + (1 - r1) * (1 - r2)
    pooled_positive = (r1 + r2) / 2
    ac1_chance = 2 * pooled_positive * (1 - pooled_positive)
    alpha_disagreement = ac1_chance * F(2 * n, 2 * n - 1)
    require(expected < 1 and alpha_disagreement > 0, "Agreement is undefined at degenerate marginals")
    return {
        "observed": observed,
        "kappa": (observed - expected) / (1 - expected),
        "alpha": 1 - (1 - observed) / alpha_disagreement,
        "ac1": (observed - ac1_chance) / (1 - ac1_chance),
    }


def reversal_arm(p, sensitivity, false_positive, alternative_f, counts, expected_agreement):
    q = false_positive + (sensitivity - false_positive) * p
    joint = paired_law(p, sensitivity, false_positive)
    require(joint == tuple(F(count, sum(counts)) for count in counts), "Original paired law changed")
    require(q == joint[2] + joint[3] == joint[1] + joint[3], "Wrong paired coder marginals")
    metrics = agreement(counts)
    require((metrics["observed"], metrics["kappa"]) == expected_agreement,
            "Original raw agreement or kappa changed")

    # Match the common marginal and paired covariance, then verify every cell.
    covariance = joint[3] - q * q
    d = q - alternative_f
    require(d > 0, "Alternative false-positive rate must be below the production rate")
    alternative_s = q + covariance / d
    alternative_p = d / (alternative_s - alternative_f)
    require(0 < alternative_f < alternative_s < 1 and 0 < alternative_p < 1,
            "Alternative model must have interior probabilities and positive Youden index")
    alternative_joint = paired_law(alternative_p, alternative_s, alternative_f)
    require(alternative_joint == joint, "Alternative model changes the complete paired law")
    return {
        "reference_p": p, "sensitivity": sensitivity, "specificity": 1 - false_positive,
        "observed_p": q, "joint_counts": counts, "joint_probabilities": joint,
        "agreement": metrics, "alternative_reference_p": alternative_p,
        "alternative_sensitivity": alternative_s, "alternative_false_positive_rate": alternative_f,
        "alternative_joint_probabilities": alternative_joint,
    }


def check_coding_nonidentifiability():
    a = reversal_arm(F(21, 50), F(97, 100), F(1, 100), F(1, 40), (142209, 4491, 4491, 98809),
                     (F(120509, 125000), F(155904, 168379)))
    b = reversal_arm(F(2, 5), F(97, 100), F(2, 25), F(3, 50), (2541, 279, 279, 1901),
                     (F(2221, 2500), F(7921, 10246)))
    require((a["observed_p"], b["observed_p"]) == (F(1033, 2500), F(109, 250)),
            "Production positive rates changed")
    require(a["specificity"] - b["specificity"] == F(7, 100), "Specificity drift changed")
    require(
        (a["alternative_false_positive_rate"], a["alternative_sensitivity"], a["alternative_reference_p"],
         b["alternative_false_positive_rate"], b["alternative_sensitivity"], b["alternative_reference_p"])
        == (F(1, 40), F(64151, 64700), F(418609, 1042225),
            F(3, 50), F(8851, 9400), F(17672, 41435)),
        "Alternative model fixtures changed",
    )
    delta = b["reference_p"] - a["reference_p"]
    observed_delta = b["observed_p"] - a["observed_p"]
    alternative_delta = b["alternative_reference_p"] - a["alternative_reference_p"]
    require((delta, observed_delta, alternative_delta) == (F(-1, 50), F(57, 2500), F(214627257, 8636918575)),
            "Exact coding contrasts changed")
    balanced = agreement((45, 5, 5, 45))
    rare = agreement((90, 5, 5, 0))
    require(balanced == {"observed": F(9, 10), "kappa": F(4, 5), "alpha": F(801, 1000), "ac1": F(4, 5)},
            "Balanced agreement paradox fixture changed")
    require(rare == {"observed": F(9, 10), "kappa": F(-1, 19), "alpha": F(-9, 190), "ac1": F(161, 181)},
            "Rare-positive agreement paradox fixture changed")
    require_rejected(lambda: agreement((100, 0, 0, 0)), "degenerate marginals")
    return {
        "assumptions": "synthetic equal-rate coders independent given the reference label and cohort",
        "arm_a": a, "arm_b": b, "reference_delta": delta, "observed_delta": observed_delta,
        "alternative_reference_delta": alternative_delta,
        "prevalence_paradox": {"balanced": balanced, "rare": rare},
    }


def difference_bounds(a, b):
    return b[0] - a[1], b[1] - a[0]


def hypergeometric_weights(population, positives, draws):
    require(0 <= positives <= population and 0 <= draws <= population, "Invalid hypergeometric counts")
    start = max(0, draws - (population - positives))
    stop = min(positives, draws)
    return {
        hits: comb(positives, hits) * comb(population - positives, draws - hits)
        for hits in range(start, stop + 1)
    }


def first_true(low, high, predicate):
    """First true point of a monotone predicate, with high as an inclusive sentinel."""
    while low < high:
        middle = (low + high) // 2
        if predicate(middle):
            high = middle
        else:
            low = middle + 1
    return low


def gold_count_interval(population, draws, hits, tail):
    """Invert inclusive hypergeometric tails under simple random sampling."""
    require(0 <= hits <= draws <= population, "Invalid finite reference sample counts")
    require(0 < tail < F(1, 2), "Per-tail level must lie strictly between zero and one half")
    denominator = comb(population, draws)
    minimum, maximum = hits, population - draws + hits

    def tail_accepted(positives, upper):
        weights = hypergeometric_weights(population, positives, draws)
        count = sum(weight for h, weight in weights.items() if (h >= hits if upper else h <= hits))
        return F(count, denominator) > tail

    lower = first_true(minimum, maximum + 1, lambda k: tail_accepted(k, upper=True))
    upper = first_true(minimum, maximum + 1, lambda k: not tail_accepted(k, upper=False)) - 1
    require(lower <= upper, "No reference-positive counts survive both tails")
    return lower, upper


def validation_arm(strata, tail):
    intervals = tuple(gold_count_interval(*sample, tail) for sample in strata)
    x_lo, x_hi = intervals[0]  # Reference positives among production negatives.
    y_lo, y_hi = intervals[1]  # Reference positives among production positives.
    n0, n1 = (sample[0] for sample in strata)
    total = n0 + n1
    require(0 < x_lo + y_lo and x_hi + y_hi < total,
            "Reference-class rates are undefined when the feasible region includes an empty class")
    return {
        "samples_by_production_label": strata,
        "reference_count_intervals": intervals,
        "prevalence": (F(x_lo + y_lo, total), F(x_hi + y_hi, total)),
        "sensitivity": (F(y_lo, x_hi + y_lo), F(y_hi, x_lo + y_hi)),
        "specificity": (
            F(n0 - x_hi, n0 - x_hi + n1 - y_lo), F(n0 - x_lo, n0 - x_lo + n1 - y_hi)
        ),
        "arbitrary_selection_prevalence": (
            F(sum(hits for _, _, hits in strata), total),
            F(total - sum(draws - hits for _, draws, hits in strata), total),
        ),
    }


def check_finite_gold_calibration():
    tail = ALPHA / 8
    a = validation_arm(((2934, 50, 1), (2066, 50, 49)), tail)
    b = validation_arm(((2820, 50, 1), (2180, 50, 44)), tail)
    require(a["reference_count_intervals"] == ((1, 393), (1790, 2065)), "Wrong arm A count endpoints")
    require(b["reference_count_intervals"] == ((1, 377), (1577, 2105)), "Wrong arm B count endpoints")
    require(a["prevalence"] == (F(1791, 5000), F(1229, 2500)), "Wrong arm A prevalence interval")
    require(b["prevalence"] == (F(789, 2500), F(1241, 2500)), "Wrong arm B prevalence interval")
    delta = difference_bounds(a["prevalence"], b["prevalence"])
    require(delta == (F(-22, 125), F(691, 5000)), "Wrong simultaneous contrast interval")
    arbitrary_delta = difference_bounds(a["arbitrary_selection_prevalence"], b["arbitrary_selection_prevalence"])
    require(arbitrary_delta == (F(-981, 1000), F(979, 1000)), "Wrong arbitrary-selection contrast interval")

    edge_fixtures = (
        (10, 10, 4, (4, 4)),
        (10, 0, 0, (0, 10)),
        (10, 5, 0, (0, 3)),
        (10, 5, 5, (7, 10)),
    )
    for population, draws, hits, expected in edge_fixtures:
        interval = gold_count_interval(population, draws, hits, ALPHA)
        require(interval == expected, f"Wrong finite-sample edge interval for {(population, draws, hits)}")
    require_rejected(lambda: gold_count_interval(10, 5, 6, ALPHA), "sample counts")
    require_rejected(lambda: validation_arm(((5, 5, 0), (5, 5, 0)), tail), "empty class")

    # Exhaust the sampling support at every possible composition of a small frame.
    small_intervals = [gold_count_interval(10, 5, hits, ALPHA) for hits in range(6)]
    coverage = []
    for positives in range(11):
        weights = hypergeometric_weights(10, positives, 5)
        accepted = sum(
            weight for hits, weight in weights.items()
            if small_intervals[hits][0] <= positives <= small_intervals[hits][1]
        )
        coverage.append(F(accepted, comb(10, 5)))
    require(min(coverage) >= 1 - 2 * ALPHA, "Hypergeometric inversion lost coverage")
    return {
        "assumptions": (
            "synthetic fixed frame, adjudicated reference labels, simple random item samples "
            "without replacement within four production-label strata"
        ),
        "simultaneous_coverage_at_least": 1 - ALPHA, "per_tail_alpha": tail,
        "arm_a": a, "arm_b": b, "reference_delta_interval": delta,
        "arbitrary_selection_delta_interval": arbitrary_delta,
        "sensitivity_drift_interval": difference_bounds(a["sensitivity"], b["sensitivity"]),
        "specificity_drift_interval": difference_bounds(a["specificity"], b["specificity"]),
        "small_frame_minimum_coverage": min(coverage),
    }


def rogan_gladen_bounds(q, sensitivity, false_positive):
    """Sharp prevalence projection for an informative rectangular calibration region."""
    for lo, hi in (q, sensitivity, false_positive):
        require(0 <= lo <= hi <= 1, "Calibration rates must be ordered within [0,1]")
    s_lo, s_hi = sensitivity
    f_lo, f_hi = false_positive
    require(s_lo > f_hi, "The calibration box must guarantee a positive Youden index")
    lower = max(F(0), (q[0] - f_hi) / (s_hi - f_hi))
    upper = min(F(1), (q[1] - f_lo) / (s_lo - f_lo))
    require(lower <= upper, "Calibration box is inconsistent with the observed share")
    return lower, upper


def check_rogan_gladen_projection(coding):
    sensitivity = (F(9, 10), F(1))
    f_ranges = ((F(0), F(1, 20)), (F(1, 25), F(3, 25)))
    observed = tuple(coding[arm]["observed_p"] for arm in ("arm_a", "arm_b"))
    a, b = (
        rogan_gladen_bounds((q, q), sensitivity, f_range)
        for q, f_range in zip(observed, f_ranges, strict=True)
    )
    require(a == (F(908, 2375), F(1033, 2250)), "Wrong projected prevalence for A")
    require(b == (F(79, 220), F(99, 215)), "Wrong projected prevalence for B")
    delta = difference_bounds(a, b)
    require(delta == (F(-4951, 49500), F(7981, 102125)), "Wrong projected contrast interval")
    require_rejected(
        lambda: rogan_gladen_bounds((F(1, 2), F(1, 2)), (F(4, 5), F(9, 10)), (F(3, 5), F(7, 10))),
        "inconsistent",
    )
    require_rejected(
        lambda: rogan_gladen_bounds((F(1, 2), F(1, 2)), (F(1, 2), F(9, 10)), (F(1, 5), F(1, 2))),
        "positive Youden index",
    )
    require_rejected(
        lambda: rogan_gladen_bounds((F(3, 5), F(1, 2)), sensitivity, f_ranges[0]),
        "ordered within",
    )
    return {
        "assumptions": "synthetic rectangular rate boxes with positive Youden index and feasible arm product",
        "observed_rates": observed, "sensitivity_range": sensitivity, "false_positive_ranges": f_ranges,
        "arm_a_prevalence": a, "arm_b_prevalence": b, "reference_delta_interval": delta,
    }


def run_checks():
    results = check_published_design()
    results["assignment_resolution"] = check_assignment_resolution()
    results["clustered_null_rejection"], core_rows = check_clustered_null()
    results["coding_nonidentifiability"] = check_coding_nonidentifiability()
    results["finite_gold_calibration"] = check_finite_gold_calibration()
    results["rogan_gladen_projection"] = check_rogan_gladen_projection(results["coding_nonidentifiability"])
    return results, core_rows


def print_checks(results):
    intake = results["catalog_intake"]
    print(f"catalog_intake | pinned {intake['catalog_commit']} | {intake['work']} / {intake['topic']}")
    print("  Source title contains the discovery phrase 'open questions'.")
    coverage = results["table4_coverage"]
    print(f"table4_coverage | displayed {coverage['rows']} | printed {coverage['printed']} | gap {coverage['gap']}")
    exposure = results["pooled_exposure"]
    print("pooled_exposure | questions per whole-class minute (A, B)")
    for label, field in (("open", "open_per_minute"), ("all", "all_per_minute"),
                         ("prose open", "prose_open_per_minute")):
        rates = ", ".join(f"{value} ({float(value):.4f})" for value in exposure[field])
        print(f"  {label}: {rates}")
    rank = results["cohort_school_rank"]
    print(f"cohort_school_rank | rows {rank['rows']} | minor {rank['nonzero_minor']} | rank {rank['rank']}")
    print("assignment_resolution | hypothetical assignments, doubled tail, absolute tail")
    for name, row in results["assignment_resolution"]["designs"].items():
        print(f"  {name:14} {row['assignments']:2}  {row['doubled_tail']}  {row['absolute_statistic']}")
    print("clustered_null_rejection | synthetic teacher clusters")
    for row in results["clustered_null_rejection"]["teacher_cells"]:
        print(f"  {row['frame']:4} ICC {str(row['rho']):>4}  {row['exact_size']:.3%}")
    coding = results["coding_nonidentifiability"]
    print("coding_nonidentifiability | B minus A, in percentage points")
    for label, field in (("reference", "reference_delta"), ("observed", "observed_delta"),
                         ("alternative reference", "alternative_reference_delta")):
        value = coding[field]
        print(f"  {label}: {value} ({float(value) * 100:+.3f} pp)")
    for name in ("finite_gold_calibration", "rogan_gladen_projection"):
        lo, hi = results[name]["reference_delta_interval"]
        print(f"{name} | [{lo}, {hi}] = [{float(lo) * 100:+.2f}, {float(hi) * 100:+.2f}] pp")


def print_extended(rows, planning):
    print("\nSynthetic null rejection. Exact fractions and cluster sizes are available with --json.")
    for row in rows:
        line = (f"  {row['frame']:4} {row['unit']:7} ICC {float(row['rho']):.2f}  "
                f"exact {row['exact_size']:.8%}  contrast design effect {float(row['contrast_deff']):.4f}")
        if "seed" in row:
            line += (f"  MC {row['mc_hits']}/{row['reps']} ({row['mc_size']:.3%})  "
                     f"seed {row['seed']}  SE {row['mc_standard_error_under_exact_null']:.3%}  "
                     f"absolute error {row['mc_absolute_error']:.3%}")
        print(line)
    print("\nNormal-approximation power planning, p_A = 0.40, mean cluster size = 32")
    for row in planning:
        print(f"  p_B {row['p_b']:.2f}  size CV {row['size_cv']:.1f}  ICC {float(row['rho']):.2f}  "
              f"clusters/arm {row['clusters_per_arm']:3}  approximate power {row['approx_power']:.3%}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true", help="run the nine exact checks (default)")
    modes.add_argument("--grid", action="store_true", help="also run the 28-cell grid and power planning")
    modes.add_argument("--mc", action="store_true", help="also validate the grid by seeded simulation")
    parser.add_argument("--reps", type=int, help="replicates per simulation cell (default 50000)")
    parser.add_argument("--json", action="store_true", help="emit a single JSON object with fraction strings")
    args = parser.parse_args()
    if args.reps is not None:
        if not args.mc:
            parser.error("--reps requires --mc")
        if args.reps < 1_000:
            parser.error("--reps must be at least 1000")
    results, core_rows = run_checks()
    if args.grid or args.mc:
        reps = (args.reps or 50_000) if args.mc else None
        results["exact_grid"] = extended_rows(core_rows, reps)
        results["normal_approximation_power_planning"] = power_rows()
    if args.json:
        print(json.dumps(results, default=str, indent=2))
    else:
        print_checks(results)
        if args.grid or args.mc:
            print_extended(results["exact_grid"], results["normal_approximation_power_planning"])
        print("Checks passed.")


if __name__ == "__main__":
    main()
