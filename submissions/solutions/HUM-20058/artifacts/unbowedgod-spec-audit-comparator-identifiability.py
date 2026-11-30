#!/usr/bin/env python3
"""HUM-20058-B1 finite synthetic specification audit. Python 3.10+, stdlib only."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, replace
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, product
from math import isfinite
import json
from pathlib import Path
import sys


SOURCE_TRACE = {
    "doi": "10.1007/s11097-013-9303-5",
    "online_year": 2013,
    "print_year": 2014,
    "archived_manuscript": "https://philpapers.org/archive/VICTCA",
    "Q1": "What gets compared in TI? W2 distinguishes the inputs, forecast, outcome, and self-comparison.",
    "Q2": "What gives AVH its content, pragmatics and phenomenology? W1/W3 separate voice character "
          "from residual size and physical grounding. W2 tests whether acoustic data identify content or speech-act changes.",
    "Q3": "What gives TI its content and pragmatics? W2 crosses semantic and speech-act changes. "
          "W3 treats only the stipulated balanced forms as nuisances.",
    "Q4": "Why are private signals faint? W1 crosses private preparation and comparator match.",
    "Q5": "Why do audible AVHs sound like voices? W1 shows that equal residuals need not imply equal vocality.",
    "Q6": "Why can inserted inner speech stay silent? W1 holds the operands equal for silent TI and audible AVH.",
    "attenuation_fork": {
        "match_linked": "If mismatch lets an AVH sound like a voice, specify why silent TI stays faint.",
        "quasi_production_linked": "If private signals start faint before comparison, specify what generates an audible AVH.",
    },
    "source_judgment_note": "Note 17 distinguishes repudiating self-authorship, affirming another source, and identifying it.",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def require_raises(expected, operation, *args):
    try:
        operation(*args)
    except ValueError as error:
        require(str(error) == expected, f"unexpected validation failure: {error}")
        return str(error)
    raise ValueError(f"validation failed to reject: {expected}")


def histogram(rows, feature):
    return Counter(feature(row) for row in rows)


def tv(left, right):
    require(left.total() > 0 and right.total() > 0, "TV requires two nonempty supports")
    return sum(
        (abs(Q(left[x], left.total()) - Q(right[x], right.total()))
         for x in left.keys() | right.keys()),
        Q(0),
    ) / 2


def bayes_correct(rows, features, labels, weight=lambda row: 1):
    require(len(rows) > 0, "Bayes bound requires nonempty support")
    fibers = defaultdict(Counter)
    total = 0
    for row in rows:
        w = weight(row)
        require(type(w) is int and w > 0, "invalid Bayes weight")
        fibers[features(row)][labels(row)] += w
        total += w
    return Q(sum(max(counts.values()) for counts in fibers.values()), total)


def scalar_witness():
    # label, actual consequence, predicted consequence
    rows = (("D", 1, 1), ("U", 1, 0), ("TI", 1, 0),
            ("AVH", 2, 0), ("X", 2, 0))
    classes = tuple(row[0] for row in rows)
    groups = tuple(abs(y - p) for _, y, p in rows)
    grid = sorted(set(groups))
    grid_index = {error: i for i, error in enumerate(grid)}
    assignments = list(product(classes, repeat=len(grid)))
    ranked = {label: rank for rank, label in enumerate(classes)}
    fixed_order = []
    interval = []
    certificates = []
    for choice in assignments:
        rank = [ranked[label] for label in choice]
        if rank == sorted(rank) or rank == sorted(rank, reverse=True):
            fixed_order.append(choice)
        runs = [label for i, label in enumerate(choice) if i == 0 or label != choice[i - 1]]
        if len(runs) != len(set(runs)):
            continue
        interval.append(choice)
        # Realize this labeling by a multiclass affine upper envelope.
        lines = {}
        for i, (x, name) in enumerate(zip(grid, choice)):
            if name in lines:
                continue
            if i == 0:
                lines[name] = (0, Q(0))
            else:
                slope, intercept = lines[choice[i - 1]]
                boundary = Q(grid[i - 1] + x, 2)
                lines[name] = (slope + 1, intercept - boundary)
        # A fixed global tie order makes each winning region an intersection
        # of strict/weak half-lines. These certificates prove the converse.
        inactive = min(slope * x + intercept for slope, intercept in lines.values()
                       for x in grid) - 1
        scores = {label: lines.get(label, (0, inactive)) for label in classes}
        decoded = tuple(max(classes, key=lambda label: scores[label][0] * x + scores[label][1])
                        for x in grid)
        require(decoded == choice, "affine envelope realization")
        certificates.append({"choice": choice, "active_lines": lines, "inactive_score": inactive})
    regimes = {"unrestricted": assignments, "fixed_order_either_direction": fixed_order,
               "free_order_intervals": interval, "affine_argmax": interval}
    outcomes = {}
    for key, choices in regimes.items():
        matches = Counter(sum(choice[grid_index[error]] == label for (label, _, _), error in zip(rows, groups))
                          for choice in choices)
        outcomes[key] = {"assignments": len(choices), "max_accuracy": Q(max(matches), len(rows)),
                         "n_at_maximum": matches[max(matches)], "correct_count_histogram": matches}
    correct = bayes_correct(rows, lambda r: abs(r[1] - r[2]), lambda r: r[0])
    require(correct == Q(3, 5) == bayes_correct(rows, lambda r: r[1:], lambda r: r[0]),
            "scalar and operand Bayes bounds")
    require([tuple(d["correct_count_histogram"].get(i, 0) for i in range(4))
             for d in outcomes.values()] == [(36, 57, 28, 4), (13, 34, 14, 4),
                                            (30, 49, 22, 4), (30, 49, 22, 4)],
            "exhaustive readout histograms")
    require([len(regimes[k]) for k in regimes] == [125, 65, 105, 105], "readout counts")
    require(all(d["max_accuracy"] == correct and d["n_at_maximum"] == 4
                for d in outcomes.values()), "readout optima")

    pair_metrics = {}
    for first, second in (("U", "TI"), ("AVH", "X"), ("TI", "AVH")):
        left = Counter([groups[classes.index(first)]])
        right = Counter([groups[classes.index(second)]])
        distance = tv(left, right)
        # Exact pairwise win/tie credit on this point-mass fixture.
        auc = Q(sum(n * m * (2 * (x > y) + (x == y))
                    for x, n in left.items() for y, m in right.items()),
                2 * left.total() * right.total())
        pair_metrics[f"{first}/{second}"] = {
            "tv": distance, "bayes_balanced_accuracy": (1 + distance) / 2,
            "pairwise_auc_first_is_positive": auc, "orientation_free_point_mass_auc": max(auc, 1 - auc),
        }
    require([m["tv"] for m in pair_metrics.values()] == [0, 0, 1]
            and [m["orientation_free_point_mass_auc"] for m in pair_metrics.values()]
            == [Q(1, 2), Q(1, 2), Q(1)], "point-mass TV and AUC")
    voiced = (
        {"episode": "D", "actual": 1, "predicted": 1, "A_O_B_V": (1, 1, 1, 0)},
        {"episode": "TI", "actual": 1, "predicted": 0, "A_O_B_V": (0, 0, -1, 0)},
        {"episode": "AVH", "actual": 1, "predicted": 0, "A_O_B_V": (0, 0, -1, 1)},
    )
    voice_accuracy = bayes_correct(voiced, lambda r: abs(r["actual"] - r["predicted"]),
                                   lambda r: r["A_O_B_V"][3])
    require(voice_accuracy == Q(2, 3), "vividness residual collision")
    low_initiation = (("U", 0), ("TI", 0), ("AVH", 0))
    require(bayes_correct(low_initiation, lambda r: r[1], lambda r: r[0]) == Q(1, 3),
            "low initiation alone distinguishes none of three labels")
    # One-dimensionality alone permits perfect classification when the
    # comparator observations distinguish all five rows.
    distinct = tuple(range(len(classes)))
    require(tuple(max(distinct, key=lambda k: 2 * k * x - k * k)
                  for x in distinct) == distinct, "injective scalar counterexample")
    # Four independent binary combinations, all permutations of scalar order,
    # and all pairs of monotone binary readouts (allowing opposite directions).
    joints = tuple(product((0, 1), repeat=2))
    binary = tuple(bits for bits in product((0, 1), repeat=4)
                   if list(bits) in (sorted(bits), sorted(bits, reverse=True)))
    best = max(sum(pred == target for pred, target in zip(zip(a, v), order))
               for order in permutations(joints) for a, v in product(binary, repeat=2))
    joint_cases = 24 * len(binary) ** 2
    require(best == 3 and joint_cases == 1536, "joint monotone readout capacity")
    attenuation = []
    for private, mismatch in product((0, 1), repeat=2):
        attenuation.append({"private": private, "mismatch": mismatch,
                            "match_linked_gain": Q(1) if mismatch else Q(1, 2),
                            "privacy_linked_gain": Q(1, 2) if private else Q(1)})
    distinguishing_cells = sum(r["match_linked_gain"] != r["privacy_linked_gain"]
                               for r in attenuation)
    require(distinguishing_cells == 2, "crossed attenuation fork")
    return {"rows_label_actual_predicted": rows, "errors": groups, "grid": grid,
            "readouts": outcomes, "min_error": 1 - correct, "affine_certificates": certificates,
            "pairs": pair_metrics, "shared_error_vocality_rows": voiced,
            "vocality_fixture_premise": "Nominal endogenous production for all three under a shared inner-speech hypothesis.",
            "max_shared_error_vocality_accuracy": voice_accuracy,
            "low_initiation_only": {"rows_label_A": low_initiation, "max_accuracy": Q(1, 3)},
            "injective_scalar_counterexample_accuracy": Q(1),
            "independent_binary_axes_monotone_assignments": joint_cases,
            "independent_binary_axes_best_joint_accuracy": Q(best, 4),
            "illustrative_attenuation_cells": attenuation,
            "attenuation_model_disagreement_cells": distinguishing_cells}


def exact_power_of_two_log2(q):
    """Log2 on positive Fraction inputs of the form 2**k for integer k."""
    require(type(q) is Q, "log2 requires an exact Fraction")
    n, d = q.numerator, q.denominator
    require(n > 0 and n.bit_count() == d.bit_count() == 1, "log2 input is not a power of two")
    return n.bit_length() - d.bit_length()


def conditional_entropy(rows, target, feature):
    require(len(rows) > 0, "entropy requires nonempty support")
    joint = histogram(rows, lambda row: (target(row), feature(row)))
    counts = histogram(rows, feature)
    return -sum((Q(n, len(rows)) * exact_power_of_two_log2(Q(n, counts[x]))
                 for (_, x), n in joint.items()), Q(0))


def contains_cycle(parent, root):
    for node in range(len(parent)):
        seen = set()
        while node != root:
            if node in seen:
                return True
            seen.add(node)
            node = parent[node]
    return False


def content_witness():
    information = {}
    # Independent fair intended content, phonological feature and context flag.
    rows = list(product((0, 1), repeat=3))
    content = lambda row: row[0]
    for mode in ("semantic", "phonological", "partially_semantic"):
        def command(row):
            c, p, context = row
            if mode == "semantic":
                return p, c
            if mode == "phonological":
                return (p,)
            return p, context, c if context else "missing"

        def prediction(row):
            u = command(row)
            return u[-1] if mode != "phonological" else 0

        def forced_prediction(row):
            forecast = prediction(row)
            return 0 if forecast == "missing" else forecast

        marginal = conditional_entropy(rows, content, lambda row: ())
        given_command = conditional_entropy(rows, content, command)
        given_both = conditional_entropy(rows, content, lambda row: (command(row), prediction(row)))
        information[mode] = {
            "H_C": marginal,
            "H_C_given_U": given_command,
            "I_C_U": marginal - given_command,
            "I_C_U_and_prediction": marginal - given_both,
            "I_C_prediction_given_U": given_command - given_both,
            "I_C_prediction": marginal - conditional_entropy(rows, content, prediction),
            "optimal_exact_prediction_accuracy": bayes_correct(rows, command, content),
            "chosen_prediction_accuracy": Q(sum(forced_prediction(r) == content(r) for r in rows),
                                            len(rows)),
        }
    require([i["H_C_given_U"] for i in information.values()] == [0, 1, Q(1, 2)],
            "content entropy witnesses")
    require([i["I_C_prediction"] for i in information.values()] == [1, 0, Q(1, 2)]
            and all(i["I_C_prediction_given_U"] == 0 for i in information.values()),
            "conditional mutual-information identity")
    require([i["optimal_exact_prediction_accuracy"] for i in information.values()]
            == [1, Q(1, 2), Q(3, 4)]
            and all(i["optimal_exact_prediction_accuracy"] == i["chosen_prediction_accuracy"]
                    for i in information.values()), "chosen predictors attain Bayes accuracy")

    require_raises("log2 input is not a power of two", exact_power_of_two_log2, Q(3, 4))
    require_raises("log2 input is not a power of two", exact_power_of_two_log2, Q(0))
    require_raises("log2 requires an exact Fraction", exact_power_of_two_log2, "1")
    require_raises("entropy requires nonempty support", conditional_entropy, (), content, content)

    # C, P, semantic change, acoustic change, pragmatic change, carrier present.
    cells = []
    for c, p, s, a, g, present in product((0, 1), repeat=6):
        act = "statement" if c == p else "question"
        realized_act = "directive" if g else act
        cells.append({"C": c, "P": p, "S": s, "D_a": a, "G": g, "R": present,
                      "acoustic": (p, p ^ a, a) if present else (None, None, None),
                      "semantic": (c, c ^ s), "speech_act": (act, realized_act)})
    require(len(cells) == 64 and all((r["speech_act"][0] != r["speech_act"][1]) == r["G"]
                                     for r in cells), "realized pragmatic perturbation")

    def separation(rows, observation, target):
        left = histogram([r for r in rows if r[target] == 0], lambda r: r[observation])
        right = histogram([r for r in rows if r[target] == 1], lambda r: r[observation])
        require(left.total() == right.total() > 0, "balanced perturbation support")
        distance = tv(left, right)
        correct = bayes_correct(rows, lambda r: r[observation], lambda r: r[target])
        require(correct == (1 + distance) / 2, "equal-prior TV identity")
        return {"tv": distance, "max_balanced_accuracy": correct,
                "counts_by_target": [left.total(), right.total()]}

    metrics = {}
    for present in (0, 1):
        subset = [r for r in cells if r["R"] == present]
        comparisons = {
            "acoustic_to_semantic": ("acoustic", "S", 0),
            "acoustic_to_acoustic_switch": ("acoustic", "D_a", present),
            "acoustic_to_pragmatic": ("acoustic", "G", 0),
            "semantic_pair_to_semantic": ("semantic", "S", 1),
            "speech_act_pair_to_pragmatic": ("speech_act", "G", 1),
        }
        metrics[present] = {}
        for name, (observation, target, expected) in comparisons.items():
            metric = separation(subset, observation, target)
            require(metric["tv"] == expected, f"perturbation TV for {present}/{name}")
            metrics[present][name] = metric

    same_token = tuple((p ^ context, p ^ context) for p, context in product((0, 1), repeat=2))
    separate_outcome = tuple((forecast, realized ^ 1) for forecast, realized in same_token)
    simulation_residuals = tuple(abs(y - forecast) for forecast, y in same_token)
    separate_residuals = tuple(abs(y - forecast) for forecast, y in separate_outcome)
    require(simulation_residuals == (0, 0, 0, 0) and separate_residuals == (1, 1, 1, 1),
            "same-token identity and separate-outcome comparison")

    regress = []
    for n in range(1, 6):
        # The extra node n is an explicit terminal root, outside the n acts.
        with_termination = list(product(range(n + 1), repeat=n))
        acyclic = sum(not contains_cycle(parent, n) for parent in with_termination)
        closed = [parent for parent in with_termination if n not in parent]
        closed_cycles = sum(contains_cycle(parent, n) for parent in closed)
        require(acyclic == (n + 1) ** (n - 1) and closed_cycles == len(closed) == n ** n,
                "regress enumeration")
        regress.append({"nodes": n, "closed_assignments": len(closed), "terminal_root": n,
                        "closed_with_cycle": closed_cycles,
                        "assignments_with_boundary_allowed": len(with_termination),
                        "acyclic_with_boundary_allowed": acyclic})
    return {
        "information_bits": information, "intervention_cell_count": len(cells),
        "intervention_cells": cells, "conditional_perturbation_metrics_by_carrier": metrics,
        "shared_simulation_token_residuals": simulation_residuals,
        "separate_forecast_outcome_pairs": separate_outcome,
        "separate_forecast_outcome_residuals": separate_residuals, "regress": regress,
        "regress_premise": "Each act requires a strictly earlier act of the same kind. A well-founded precedence relation rules out an infinite chain of strictly earlier acts.",
    }




@dataclass(frozen=True)
class Observation:
    predicted: Q | None
    actual: Q | None
    continuity: int
    context: int
    vocality: int
    external_signal: bool
    movement: bool
    recurrence: bool
    semantic_form: int
    pragmatic_form: int

    def residual(self):
        return None if self.actual is None else abs(self.actual - self.predicted)


@dataclass(frozen=True)
class Response:
    episode: str
    agency: int | None
    ownership: int | None
    attribution: int | None
    voice: int | None


@dataclass(frozen=True)
class Row:
    observation: Observation
    target: Response
    weight: int = 1


# A = felt initiation, O = belonging of the token, B = source judgment about
# its production, V = voice character. Carrier availability is separate.
PROFILES = {
    "D": (Response("D", 1, 1, 1, 0), (1, 2, -1, False, False, False)),
    "U": (Response("U", 0, 1, 1, 0), (1, 2, -1, False, False, False)),
    "I": (Response("I", 0, 1, 1, 0), (1, 2, -1, False, False, True)),
    "M": (Response("M", 0, 1, 0, 0), (1, 0, -1, False, True, False)),
    "AVH": (Response("AVH", 0, 0, -1, 1), (-1, -2, 1, False, False, False)),
    "TI": (Response("TI", 0, 0, -1, 0), (-1, -2, -1, False, False, False)),
    "X": (Response("X", 0, 0, -1, 1), (-1, -2, 1, True, False, False)),
}
MINIMAL_OWNERSHIP = (Response("TI", 0, 1, -1, 0), (1, -2, -1, False, False, False))
ABSTAIN = Response("abstain", None, None, None, None)
CONTROL_LABELS = ("alienated_undecided", "alienated_self_judged", "source_undecided")
RESPONSE_LABELS = (*PROFILES, *CONTROL_LABELS)
ENDPOINTS = ("agency", "ownership", "attribution", "voice")
CRITICAL_PAIRS = (("U", "TI"), ("I", "TI"), ("AVH", "TI"), ("AVH", "X"), ("D", "U"))
THRESHOLD = Q(3, 4)
MATCH_THRESHOLD = Q(1, 4)
CORE = ("U", "I", "TI")
INPUT_FIELDS = tuple(Observation.__dataclass_fields__)
OUTPUT_FIELDS = tuple(Response.__dataclass_fields__)
INPUT_RANGES = {
    "continuity": (-1, 0, 1), "context": (-2, -1, 0, 1, 2), "vocality": (-1, 0, 1),
    "semantic_form": range(4), "pragmatic_form": range(4),
}
OUTPUT_RANGES = {
    "agency": (0, 1), "ownership": (0, 1), "attribution": (-1, 0, 1), "voice": (0, 1),
}


def validate_input(data):
    require(type(data) is dict and set(data) == set(INPUT_FIELDS), "wire/input_fields")
    for field in ("predicted", "actual"):
        require(data[field] is None or type(data[field]) is Q, f"wire/input_type/{field}")
    require((data["actual"] is None) == (data["predicted"] is None), "wire/paired_operands")
    for field, allowed in INPUT_RANGES.items():
        require(type(data[field]) is int and data[field] in allowed, f"wire/input_value/{field}")
    for field in ("external_signal", "movement", "recurrence"):
        require(type(data[field]) is bool, f"wire/input_type/{field}")


def validate_output(data):
    require(type(data) is dict and set(data) == set(OUTPUT_FIELDS), "wire/output_fields")
    episode = data["episode"]
    require(type(episode) is str, "wire/output_type/episode")
    if episode == "abstain":
        require(all(data[field] is None for field in ENDPOINTS), "wire/partial_abstention")
    else:
        require(episode in RESPONSE_LABELS, "wire/output_value/episode")
        for field, allowed in OUTPUT_RANGES.items():
            require(type(data[field]) is int and data[field] in allowed, f"wire/output_value/{field}")


def wire_record(record, record_type, fields):
    require(type(record) is record_type, f"wire/record_type/{record_type.__name__}")
    return {field: getattr(record, field) for field in fields}


def validate_episode_support(rows, manifest):
    require(len(rows) == manifest["rows"] > 0, "support/row_count")
    labels = Counter()
    endpoints = {field: Counter() for field in ENDPOINTS}
    for row in rows:
        require(type(row) is Row and type(row.weight) is int and row.weight > 0, "support/weight")
        validate_input(wire_record(row.observation, Observation, INPUT_FIELDS))
        validate_output(wire_record(row.target, Response, OUTPUT_FIELDS))
        require(row.target.episode != "abstain", "support/abstention_target")
        expected_weight = manifest.get("row_weight_overrides", {}).get(row.target.episode, 1)
        require(row.weight == expected_weight, "support/row_weight")
        labels[row.target.episode] += row.weight
        for field in ENDPOINTS:
            endpoints[field][getattr(row.target, field)] += row.weight
    require(labels == manifest["labels"] and endpoints == manifest["endpoints"], "support/target_cells")
    require(labels.total() == manifest["total_weight"], "support/total_weight")
    pairs = tuple(pair for pair in CRITICAL_PAIRS if set(pair) <= labels.keys())
    require(pairs == manifest["pairs"], "support/critical_pairs")


def manifest(rows, labels, a, o, b, v, pairs):
    return {
        "rows": rows, "total_weight": sum(labels.values()), "labels": labels,
        "endpoints": dict(zip(ENDPOINTS, (a, o, b, v))), "pairs": pairs,
    }


MANIFESTS = {
    "development": manifest(28, dict.fromkeys(PROFILES, 4) | {"D": 376},
                            {0: 24, 1: 376}, {0: 12, 1: 388}, {-1: 12, 0: 4, 1: 384},
                            {0: 392, 1: 8}, CRITICAL_PAIRS),
    "shifted": manifest(28, dict.fromkeys(PROFILES, 4),
                        {0: 24, 1: 4}, {0: 12, 1: 16}, {-1: 12, 0: 4, 1: 12},
                        {0: 20, 1: 8}, CRITICAL_PAIRS),
    "unworded": manifest(12, dict.fromkeys(CORE, 4),
                         {0: 12}, {0: 4, 1: 8}, {-1: 4, 1: 8}, {0: 12}, CRITICAL_PAIRS[:2]),
    "minimal_ownership": manifest(12, dict.fromkeys(CORE, 4),
                                  {0: 12}, {1: 12}, {-1: 4, 1: 8}, {0: 12}, CRITICAL_PAIRS[:2]),
    "unworded_minimal_ownership": manifest(12, dict.fromkeys(CORE, 4),
                                           {0: 12}, {1: 12}, {-1: 4, 1: 8}, {0: 12}, CRITICAL_PAIRS[:2]),
    "ambiguous_null": manifest(8, {"U": 4, "TI": 4}, {0: 8}, {0: 4, 1: 4}, {-1: 4, 1: 4},
                               {0: 8}, CRITICAL_PAIRS[:1]),
}


def panel(shifted, absent=False, minimal=False, weighted=False):
    labels = CORE if absent or minimal else tuple(PROFILES)
    rows = []
    for name, (semantic, pragmatic) in product(labels, product((0, 1), repeat=2)):
        target, cues = MINIMAL_OWNERSHIP if minimal and name == "TI" else PROFILES[name]
        offset = Q(9 + semantic * 2 + pragmatic, 2) if shifted else Q(semantic * 2 + pragmatic, 4)
        mismatch = 0 if name == "D" else Q(3, 2) if shifted else Q(1)
        observation = Observation(
            None if absent else offset, None if absent else offset + mismatch,
            *cues, semantic, pragmatic,
        )
        rows.append(Row(observation, target, 94 if weighted and name == "D" else 1))
    return tuple(rows)


def reference(observation):
    """Frozen near-oracle fixture control based on independent stipulated cues."""
    e = observation.residual()
    agency = int(e is not None and e <= MATCH_THRESHOLD)
    voice = int(observation.vocality > 0)
    if observation.continuity == 0:
        return ABSTAIN
    ownership = int(observation.continuity > 0)
    j = observation.context
    source = int(j >= 1) - int(j <= -1)
    if observation.movement:
        episode = "M"
    elif observation.external_signal:
        episode = "X"
    elif voice:
        episode = "AVH"
    elif source == -1:
        episode = "TI"
    elif ownership == 0:
        episode = "alienated_self_judged" if source == 1 else "alienated_undecided"
    elif source == 0:
        episode = "source_undecided"
    elif agency:
        episode = "D"
    else:
        episode = "I" if observation.recurrence else "U"
    return Response(episode, agency, ownership, source, voice)


def predict(model, rows):
    outputs = []
    for row in rows:
        validate_input(wire_record(row.observation, Observation, INPUT_FIELDS))
        response = model(row.observation)
        validate_output(wire_record(response, Response, OUTPUT_FIELDS))
        outputs.append(response)
    return tuple(outputs)


def score(rows, predictions, support):
    validate_episode_support(rows, support)
    require(len(rows) == len(predictions), "support/prediction_count")
    for response in predictions:
        validate_output(wire_record(response, Response, OUTPUT_FIELDS))
    data = tuple(zip(rows, predictions))
    labels = support["labels"]
    total = support["total_weight"]
    confusion = {name: Counter() for name in labels}
    for row, predicted in data:
        confusion[row.target.episode][predicted.episode] += row.weight
    recall = {name: Q(confusion[name][name], labels[name]) for name in labels}
    f1 = {name: Q(2 * confusion[name][name], labels[name] + sum(c[name] for c in confusion.values()))
          for name in labels}
    pair_results = {}
    for pair in support["pairs"]:
        pair_results["/".join(pair)] = {
            "balanced_exact_accuracy": sum(recall[name] for name in pair) / 2,
            "minimum_label_recall": min(recall[name] for name in pair),
            "pair_restricted_f1": {
                name: Q(2 * confusion[name][name], labels[name] + sum(confusion[k][name] for k in pair))
                for name in pair
            },
        }
    endpoint_results = {}
    for field in ENDPOINTS:
        counts = support["endpoints"][field]
        cells = {value: Counter() for value in counts}
        for row, predicted in data:
            actual_value, predicted_value = getattr(row.target, field), getattr(predicted, field)
            cells[actual_value]["abstain" if predicted_value is None else str(predicted_value)] += row.weight
        hits = {value: cells[value][str(value)] for value in counts}
        endpoint_results[field] = {
            "confusion": cells, "accuracy": Q(sum(hits.values()), total),
            "min_value_recall": min(Q(hits[k], n) for k, n in counts.items()),
        }
    return {
        "confusion": confusion, "accuracy": Q(sum(confusion[name][name] for name in labels), total),
        "balanced_accuracy": sum(recall.values()) / len(labels),
        "coverage": Q(sum(row.weight for row, pred in data if pred != ABSTAIN), total),
        "joint_accuracy": Q(sum(row.weight for row, pred in data if row.target == pred), total),
        "macro_f1": sum(f1.values()) / len(labels), "per_class_f1": f1, "per_class_recall": recall,
        "pairs": pair_results, "endpoints": endpoint_results,
    }


def baseline(observation):
    # The tie order and the unseen-residual default are frozen on development.
    return PROFILES["D" if observation.residual() == 0 else "U"][0]


def ignore_unworded(observation):
    return ABSTAIN if observation.residual() is None else reference(observation)


def tied_ownership(observation):
    prediction = reference(observation)
    return replace(prediction, ownership=prediction.agency)


def collapse_voice(observation):
    response = reference(observation)
    return replace(response, voice=0) if response != ABSTAIN else response


def force_claim_on_null(observation):
    prediction = reference(observation)
    return PROFILES["TI"][0] if prediction == ABSTAIN else prediction


def nuisance_sensitive(observation):
    prediction = reference(observation)
    if prediction.episode == "U" and observation.semantic_form == 1:
        return replace(prediction, episode="TI")
    return prediction


def signed_mismatch_shortcut(observation):
    if observation.predicted is not None:
        difference = int(observation.actual > observation.predicted)
        observation = replace(observation, actual=observation.predicted + difference)
    return reference(observation)


def no_comparator(observation):
    if observation.predicted is not None:
        observation = replace(observation, actual=observation.predicted + 1)
    return reference(observation)


def no_ownership(observation):
    if observation.continuity != 0:
        observation = replace(observation, continuity=1)
    return reference(observation)


def no_context(observation):
    return reference(replace(observation, context=0))


def null_pairs():
    rows = []
    for row in panel(True, absent=True):
        if row.target.episode == "U":
            ambiguous = replace(row.observation, continuity=0, context=0)
            rows.extend((Row(ambiguous, PROFILES["U"][0]), Row(ambiguous, PROFILES["TI"][0])))
    for left, right in zip(rows[::2], rows[1::2]):
        require(left.observation == right.observation and left.target != right.target,
                "non-identifiable matched null")
    return tuple(rows)


def nuisance_agreement(rows, predictions):
    fibers = defaultdict(set)
    for row, response in zip(rows, predictions):
        observation = row.observation
        delta = None if observation.actual is None else observation.actual - observation.predicted
        canonical = replace(observation, predicted=None if delta is None else Q(0), actual=delta,
                            semantic_form=0, pragmatic_form=0)
        fibers[canonical].add(response)
    return Q(sum(len(unique) == 1 for unique in fibers.values()), len(fibers))


def check_call_order(model, rows, predictions, name):
    permutation = (*range(1, len(rows), 2), *range(0, len(rows), 2))
    for indices in (tuple(reversed(range(len(rows)))), permutation, (0,), (0, len(rows) - 1, 0)):
        require(predict(model, tuple(rows[i] for i in indices)) == tuple(predictions[i] for i in indices),
                f"{name}/order_invariance")


def paired_controls():
    u = PROFILES["U"][0]
    offset = Q(11, 3)
    base = Observation(offset, offset + Q(1, 2), 1, 2, -1, False, False, False, 2, 3)
    controls = {"base": Row(base, u)}
    links = {}

    def add(name, parent, field, value, target, changed_endpoint):
        prior = controls[parent]
        updated = replace(prior.observation, **{field: value})
        changed = [f for f in INPUT_FIELDS if getattr(updated, f) != getattr(prior.observation, f)]
        changes_to_target = [f for f in ENDPOINTS if getattr(target, f) != getattr(prior.target, f)]
        require(changed == [field] and changes_to_target == [changed_endpoint],
                f"paired control isolation: {name}")
        controls[name] = Row(updated, target)
        links[name] = {"parent": parent, "changed_input": field, "changed_endpoint": changed_endpoint,
                       "conserved_endpoints": tuple(f for f in ENDPOINTS if f != changed_endpoint)}

    add("match", "base", "actual", offset, PROFILES["D"][0], "agency")
    add("negative_j_positive_k", "base", "context", -2, MINIMAL_OWNERSHIP[0], "attribution")
    add("positive_j_negative_k", "base", "continuity", -1,
        Response("alienated_self_judged", 0, 0, 1, 0), "ownership")
    add("zero_j_negative_k", "positive_j_negative_k", "context", 0,
        Response("alienated_undecided", 0, 0, 0, 0), "attribution")
    add("negative_j_negative_k", "zero_j_negative_k", "context", -2,
        PROFILES["TI"][0], "attribution")
    add("matched_negative_j_positive_k", "negative_j_positive_k", "actual", offset,
        Response("TI", 1, 1, -1, 0), "agency")
    add("audible_negative_j_negative_k", "negative_j_negative_k", "vocality", 1,
        PROFILES["AVH"][0], "voice")
    add("audible_negative_j_positive_k", "audible_negative_j_negative_k", "continuity", 1,
        Response("AVH", 0, 1, -1, 1), "ownership")
    return controls, links


def signed_controls():
    rows = {}
    signatures = ((-3, 0), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 0))
    for family, offset, k, form in (("owned", Q(19, 3), 1, 2), ("alienated", Q(29, 3), -1, 3)):
        for steps, agency in signatures:
            delta = Q(steps, 8)
            observation = Observation(offset, offset + delta, k, 2, -1, False, False, False, form, 5 - form)
            episode = ("D" if agency else "U") if k == 1 else "alienated_self_judged"
            rows[f"{family}/{steps:+d}_eighths"] = Row(observation, Response(episode, agency, int(k > 0), 1, 0))
    require(len(rows) == 14 and all(r.observation.residual() ==
            abs(Q(int(name.split("/")[1].split("_")[0]), 8)) for name, r in rows.items()),
            "signed residual magnitude fixture")
    return rows


def offset_form_controls():
    # Change common offset and form independently. The within-pair delta and
    # its intended endpoint response are fixed at each signed setting.
    rows = {}
    for offset_index, form_index, match in product((0, 1), repeat=3):
        offset = (Q(7, 3), Q(23, 5))[offset_index]
        semantic, pragmatic = ((0, 1), (2, 3))[form_index]
        delta = Q(-1, 8) if match else Q(3, 8)
        observation = Observation(offset, offset + delta, 1, 2, -1, False, False, False,
                                  semantic, pragmatic)
        target = PROFILES["D" if match else "U"][0]
        rows[f"offset_{offset_index}/form_{form_index}/match_{match}"] = Row(observation, target)
    return rows


def latent_ambiguity():
    # Mechanisms set a binary judgment from K or from J. Their joint laws
    # coincide under covariation and separate under crossed interventions.
    regimes = {"observational": ((0, 0), (1, 1)), "crossed": ((0, 1), (1, 0))}
    result = {}
    for name, settings in regimes.items():
        from_k = Counter((k, j, k) for k, j in settings)
        from_j = Counter((k, j, j) for k, j in settings)
        result[name] = {"tv": tv(from_k, from_j), "settings": settings}
    require([v["tv"] for v in result.values()] == [Q(0), Q(1)], "cue mechanism equivalence")
    return result


def gate(model, heldouts, nulls, controls):
    failures = []
    scores = {}
    for name, rows in heldouts.items():
        support = MANIFESTS[name]
        validate_episode_support(rows, support)
        predictions = predict(model, rows)
        check_call_order(model, rows, predictions, name)
        metrics = score(rows, predictions, support)
        metrics["nuisance_fiber_agreement"] = nuisance_agreement(rows, predictions)
        scores[name] = metrics
        if metrics["macro_f1"] < THRESHOLD:
            failures.append(f"{name}/macro_f1")
        for pair, metric in metrics["pairs"].items():
            if metric["minimum_label_recall"] < THRESHOLD:
                failures.append(f"{name}/pair/{pair}")
        for endpoint, metric in metrics["endpoints"].items():
            if metric["min_value_recall"] < THRESHOLD:
                failures.append(f"{name}/endpoint/{endpoint}")
        if metrics["nuisance_fiber_agreement"] != 1:
            failures.append(f"{name}/nuisance_invariance")

    validate_episode_support(nulls, MANIFESTS["ambiguous_null"])
    null_predictions = predict(model, nulls)
    check_call_order(model, nulls, null_predictions, "ambiguous_null")
    false_claim = Q(sum(pred != ABSTAIN for pred in null_predictions), len(nulls))
    if false_claim != 0:
        failures.append("ambiguous_null/false_claim")
    paired = {}
    for name, cases in controls.items():
        rows = tuple(cases.values())
        validate_episode_support(rows, MANIFESTS[name])
        predictions = predict(model, rows)
        check_call_order(model, rows, predictions, name)
        misses = [key for (key, row), pred in zip(cases.items(), predictions) if pred != row.target]
        paired[name] = {"joint_accuracy": 1 - Q(len(misses), len(rows)), "failed_cases": misses}
        if misses:
            failures.append(f"{name}/joint_response")
    return {"pass": not failures, "failures": failures, "panels": scores,
            "ambiguous_null_false_claim": false_claim, "paired_controls": paired}


MANIFESTS.update({
    "paired_cues": manifest(9, {"U": 1, "D": 1, "TI": 3, "alienated_self_judged": 1,
                                "alienated_undecided": 1, "AVH": 2},
                            {0: 7, 1: 2}, {0: 4, 1: 5}, {-1: 5, 0: 1, 1: 3},
                            {0: 7, 1: 2}, (("U", "TI"), ("AVH", "TI"), ("D", "U"))),
    "signed_residuals": manifest(14, {"D": 5, "U": 2, "alienated_self_judged": 7},
                                {0: 4, 1: 10}, {0: 7, 1: 7}, {1: 14}, {0: 14}, (("D", "U"),)),
    "offset_and_form": manifest(8, {"D": 4, "U": 4}, {0: 4, 1: 4}, {1: 8}, {1: 8},
                                {0: 8}, (("D", "U"),)),
})
MANIFESTS["development"]["row_weight_overrides"] = {"D": 94}


def diagnostic_witness():
    development = panel(False, weighted=True)
    heldouts = {"shifted": panel(True), "unworded": panel(True, absent=True),
                "minimal_ownership": panel(True, minimal=True),
                "unworded_minimal_ownership": panel(True, absent=True, minimal=True)}
    nulls = null_pairs()
    paired, paired_links = paired_controls()
    controls = {"paired_cues": paired, "signed_residuals": signed_controls(),
                "offset_and_form": offset_form_controls()}
    fixtures = {"development": development, **heldouts, "ambiguous_null": nulls,
                **{name: tuple(cases.values()) for name, cases in controls.items()}}
    for name, rows in fixtures.items():
        validate_episode_support(rows, MANIFESTS[name])
        distinct = len({row.observation for row in rows})
        require(distinct == (len(rows) // 2 if name == "ambiguous_null" else len(rows)),
                f"unexpected within-panel input repetition: {name}")
    obs_sets = {name: {r.observation for r in rows} for name, rows in fixtures.items()}
    overlap = {f"{a}/{b}": len(obs_sets[a] & obs_sets[b])
               for i, a in enumerate(fixtures) for b in tuple(fixtures)[i + 1:] if obs_sets[a] & obs_sets[b]}
    require(overlap == {"shifted/minimal_ownership": 8, "unworded/unworded_minimal_ownership": 8},
            "unexpected between-panel input overlap")
    require(bayes_correct(nulls, lambda r: r.observation, lambda r: r.target.episode) == Q(1, 2),
            "null balanced Bayes bound")

    for e, expected in ((0, "D"), (1, "U")):
        counts = Counter()
        for row in development:
            if row.observation.residual() == e:
                counts[row.target.episode] += row.weight
        tie_order = ("U", "I", "M", "AVH", "TI", "X", "D")
        require(max(tie_order, key=counts.__getitem__) == expected, "frozen scalar baseline fit")

    models = {
        "factorized_reference": reference, "scalar_baseline": baseline,
        "tied_agency_ownership": tied_ownership, "drop_unworded": ignore_unworded,
        "collapse_vocality": collapse_voice, "forced_null_ti": force_claim_on_null,
        "semantic_leakage": nuisance_sensitive, "signed_mismatch_shortcut": signed_mismatch_shortcut,
        "ablate_comparator": no_comparator, "ablate_ownership": no_ownership,
        "ablate_source_context": no_context,
    }
    reports = {}
    for name, model in models.items():
        reports[name] = {
            "development": score(development, predict(model, development), MANIFESTS["development"]),
            "gate": gate(model, heldouts, nulls, controls),
        }
    require([name for name, result in reports.items() if result["gate"]["pass"]] == ["factorized_reference"],
            "reference/shortcut gate separation")
    decisive_failures = {
        "scalar_baseline": ("shifted/macro_f1", "shifted/pair/AVH/TI"),
        "tied_agency_ownership": ("shifted/endpoint/ownership",),
        "drop_unworded": ("unworded/macro_f1", "unworded_minimal_ownership/macro_f1"),
        "collapse_vocality": ("shifted/endpoint/voice",),
        "forced_null_ti": ("ambiguous_null/false_claim",),
        "semantic_leakage": ("shifted/pair/U/TI", "shifted/nuisance_invariance"),
        "signed_mismatch_shortcut": ("signed_residuals/joint_response",),
        "ablate_comparator": ("shifted/pair/D/U", "shifted/endpoint/agency", "signed_residuals/joint_response"),
        "ablate_ownership": ("shifted/endpoint/ownership", "unworded/endpoint/ownership"),
        "ablate_source_context": ("shifted/endpoint/attribution", "minimal_ownership/macro_f1",
                                 "unworded_minimal_ownership/macro_f1"),
    }
    for name, expected in decisive_failures.items():
        require(set(expected) <= set(reports[name]["gate"]["failures"]), f"missing named failure: {name}")

    def metrics_for(model, name):
        return reports[model]["gate"]["panels"][name]

    shifted = heldouts["shifted"]
    ceilings = {
        name: bayes_correct(rows, lambda r: r.observation.residual(), lambda r: r.target.episode,
                            lambda r: r.weight)
        for name, rows in {"development": development, **heldouts}.items()
    }
    require(tuple(ceilings.values()) == (Q(19, 20), Q(2, 7), Q(1, 3), Q(1, 3), Q(1, 3)),
            "diagnostic baseline exact ceilings")
    endpoint_counts = Counter((r.target.agency, r.target.ownership) for r in shifted)
    require(dict(endpoint_counts) == {(1, 1): 4, (0, 1): 12, (0, 0): 12},
            "shifted agency/ownership support")
    both, discordant, neither = (endpoint_counts[1, 1], endpoint_counts[0, 1], endpoint_counts[0, 0])
    joint = Q(both + neither, len(shifted))

    def worst_value_recall(m):
        return min((neither + discordant - m) / Q(neither + discordant),
                   (both + m) / Q(both + discordant))

    integer_best = max(worst_value_recall(m) for m in range(discordant + 1))
    intersection = Q(discordant * (neither + discordant), both + neither + 2 * discordant)
    randomized_best = worst_value_recall(intersection)
    require((joint, integer_best, randomized_best) == (Q(4, 7), Q(11, 16), Q(7, 10))
            and randomized_best < THRESHOLD, "tied A/O bounds")

    scalar = metrics_for("scalar_baseline", "shifted")
    require(reports["scalar_baseline"]["development"]["accuracy"] == Q(19, 20)
            and scalar["balanced_accuracy"] == Q(2, 7) and scalar["macro_f1"] == Q(9, 49)
            and scalar["per_class_f1"]["TI"] == scalar["per_class_f1"]["AVH"] == 0,
            "pooled score hides critical errors")
    require(all((metrics_for("scalar_baseline", name)["accuracy"], metrics_for("scalar_baseline", name)["macro_f1"])
                == (Q(1, 3), Q(1, 6)) for name in heldouts if name != "shifted"),
            "three-class scalar holdout metrics")
    require(all(metrics_for("factorized_reference", name)["macro_f1"] == 1 for name in heldouts),
            "reference holdout metrics")
    require(metrics_for("tied_agency_ownership", "shifted")["endpoints"]["ownership"]["min_value_recall"] == Q(1, 4)
            and reports["tied_agency_ownership"]["development"]["joint_accuracy"] == Q(97, 100),
            "tied ownership probe metrics")
    require(all(metrics_for("drop_unworded", name)["macro_f1"] == 0
                for name in ("unworded", "unworded_minimal_ownership"))
            and metrics_for("collapse_vocality", "shifted")["endpoints"]["voice"]["min_value_recall"] == 0
            and reports["forced_null_ti"]["gate"]["ambiguous_null_false_claim"] == 1,
            "carrier, vocality, and forced determinate probes")
    leak = metrics_for("semantic_leakage", "shifted")
    require(reports["semantic_leakage"]["development"]["accuracy"] == Q(199, 200)
            and leak["macro_f1"] == Q(97, 105) and leak["nuisance_fiber_agreement"] == Q(6, 7)
            and leak["pairs"]["U/TI"]["minimum_label_recall"] == Q(1, 2), "semantic nuisance probe")

    signed = reports["signed_mismatch_shortcut"]["gate"]
    signed_misses = [f"{family}/{step}_eighths" for family in ("owned", "alienated")
                     for step in ("-3", "+1", "+2")]
    require(signed["failures"] == ["signed_residuals/joint_response"]
            and signed["paired_controls"]["signed_residuals"] ==
            {"joint_accuracy": Q(4, 7), "failed_cases": signed_misses}, "signed shortcut failure set")
    comparator = metrics_for("ablate_comparator", "shifted")
    ownership = metrics_for("ablate_ownership", "unworded")
    context = metrics_for("ablate_source_context", "shifted")
    require(comparator["macro_f1"] == Q(17, 21) and comparator["pairs"]["D/U"]["minimum_label_recall"] == 0
            and ownership["macro_f1"] == 1 and ownership["endpoints"]["ownership"]["min_value_recall"] == 0
            and context["macro_f1"] == Q(3, 7) and context["endpoints"]["attribution"]["min_value_recall"] == 0
            and all(metrics_for("ablate_source_context", name)["macro_f1"] == 0
                    for name in ("minimal_ownership", "unworded_minimal_ownership")),
            "fixed input-replacement ablation metrics")

    sample = development[0]
    features = wire_record(sample.observation, Observation, INPUT_FIELDS)
    output = wire_record(sample.target, Response, OUTPUT_FIELDS)
    validate_input(features)
    validate_output(output)
    ordering = tuple(PROFILES)
    assigned_errors = tuple(ordering.index(row.target.episode) for row in development)
    leak_predictions = tuple(PROFILES[ordering[e]][0] for e in assigned_errors)

    def threshold_oracle(row):
        e = row.observation.residual()
        selected = max(PROFILES, key=lambda label: int(label == row.target.episode) - e)
        return PROFILES[selected][0]

    wire_probes = {
        "fabricated_residual": {
            "permissive_development_accuracy": score(development, leak_predictions, MANIFESTS["development"])["accuracy"],
            "weighted_mismatch_rate": Q(sum(row.weight for row, e in zip(development, assigned_errors)
                                            if row.observation.residual() != e),
                                        MANIFESTS["development"]["total_weight"]),
            "rejection": require_raises("wire/output_fields", validate_output, {**output, "residual": Q(0)}),
        },
        "per_condition_threshold": {
            "permissive_development_accuracy": score(development, tuple(map(threshold_oracle, development)),
                                                      MANIFESTS["development"])["accuracy"],
            "rejection": require_raises("wire/input_fields", validate_input, {**features, "condition": "D"}),
        },
    }
    require(all(probe["permissive_development_accuracy"] == 1 for probe in wire_probes.values())
            and wire_probes["fabricated_residual"]["weighted_mismatch_rate"] == Q(1, 20),
            "leaky benchmark oracle metrics")
    validation_probes = [
        require_raises("wire/input_value/context", predict, reference,
                       (replace(sample, observation=replace(sample.observation, context=3)),)),
        require_raises("wire/paired_operands", predict, reference,
                       (replace(sample, observation=replace(sample.observation, actual=None)),)),
        require_raises("wire/input_type/actual", predict, reference,
                       (replace(sample, observation=replace(sample.observation, actual=0)),)),
        require_raises("wire/output_type/episode", predict, lambda obs: replace(sample.target, episode=[]), (sample,)),
        require_raises("wire/output_value/agency", predict, lambda obs: replace(sample.target, agency=True), (sample,)),
        require_raises("wire/partial_abstention", predict, lambda obs: replace(ABSTAIN, voice=0), (sample,)),
        require_raises("support/weight", validate_episode_support,
                       (replace(sample, weight=True), *development[1:]), MANIFESTS["development"]),
        require_raises("support/row_weight", validate_episode_support,
                       (replace(sample, weight=1), *development[1:]), MANIFESTS["development"]),
        require_raises("support/target_cells", validate_episode_support,
                       (replace(sample, target=replace(sample.target, agency=0)), *development[1:]),
                       MANIFESTS["development"]),
    ]

    # These are public fixtures. A lookup can duplicate the complete target
    # map and learn to abstain on contradictory labels after fixture exposure.
    labels_by_input = defaultdict(set)
    for name, rows in fixtures.items():
        if name != "development":
            for row in rows:
                labels_by_input[row.observation].add(row.target)
    lookup_table = {obs: next(iter(targets)) if len(targets) == 1 else ABSTAIN
                    for obs, targets in labels_by_input.items()}

    def public_lookup(observation):
        return lookup_table.get(observation, ABSTAIN)

    lookup = gate(public_lookup, heldouts, nulls, controls)
    unseen = predict(public_lookup, (sample,))[0]
    require(lookup["pass"] and unseen == ABSTAIN and sample.target != unseen, "public lookup limitation")

    fixture_records = {name: [asdict(r) for r in rows] for name, rows in fixtures.items()}
    return {
        "scope": "Fixed public fixture and near-oracle control. The input replacements do not refit rivals.",
        "model_results": reports, "scalar_ceilings": ceilings, "decisive_named_failures": decisive_failures,
        "wire_shortcuts": wire_probes, "wire_and_support_validation_probes": validation_probes,
        "support_manifests": MANIFESTS, "overlap_by_exact_observation": overlap,
        "overlap_note": "The two overlaps reuse U/I observations. Reused rows are not independent evidence.",
        "shifted_A_O_counts": {f"{a},{o}": endpoint_counts[a, o] for a, o in product((0, 1), repeat=2)},
        "tied_A_O_ceilings": {"joint_accuracy": joint, "integer_worst_value_recall": integer_best,
                            "randomized_expected_worst_value_recall": randomized_best,
                            "optimal_fractional_discordant_positive_count": intersection},
        "ambiguity_bayes_accuracy_forced_choice": Q(1, 2),
        "cue_mechanism_joint_tv": latent_ambiguity(),
        "paired_control_links": paired_links,
        "paired_control_rows": {panel_name: {name: asdict(row) for name, row in cases.items()}
                                for panel_name, cases in controls.items()},
        "public_fixture_lookup": {
            "passes_locked_gate": lookup["pass"], "failures": lookup["failures"],
            "unique_public_inputs": len(lookup_table), "unseen_development_row_abstains": unseen == ABSTAIN,
            "scope": "A finite public test is a necessary regression screen and counterexample suite. A mechanistic pass needs frozen candidates and independently withheld generators and data.",
        },
        "fixture_sha256": sha256(canonical_bytes(fixture_records)).hexdigest(),
        "panel_sha256": {name: sha256(canonical_bytes(rows)).hexdigest() for name, rows in fixture_records.items()},
    }


def brier(rows, predictions, support):
    """Mean binary Brier loss over a frozen weighted support of (cell, outcome, weight)."""
    require(type(support) is dict and bool(support), "probability/invalid_support")
    for cell, counts in support.items():
        require(type(cell) is str and type(counts) is dict and bool(counts), "probability/invalid_support")
        require(all(type(y) is int and y in (0, 1) and type(n) is int and n > 0
                    for y, n in counts.items()), "probability/invalid_support")
    require(len(rows) == len(predictions), "probability/prediction_count")
    observed = defaultdict(Counter)
    by_input = {}
    weighted_losses = Counter()
    for row, p in zip(rows, predictions):
        require(type(row) is tuple and len(row) == 3, "probability/invalid_trial")
        cell, target, weight = row
        require(type(cell) is str and type(target) is int and target in (0, 1)
                and type(weight) is int and weight > 0, "probability/invalid_trial")
        require(p is not None, "probability/missing_prediction")
        if type(p) is float:
            require(isfinite(p), "probability/nonfinite")
        require(type(p) in (Q, int), "probability/not_exact")
        require(0 <= p <= 1, "probability/out_of_range")
        require(p == by_input.setdefault(cell, p), "probability/inconsistent_identical_input")
        observed[cell][target] += weight
        weighted_losses[cell] += weight * (Q(p) - target) ** 2
    require(observed == support, "probability/support_mismatch")
    total = sum(sum(counts.values()) for counts in support.values())
    cell_losses = {cell: weighted_losses[cell] / sum(counts.values()) for cell, counts in support.items()}
    return {"brier": sum(weighted_losses.values()) / total, "brier_by_cell": cell_losses,
            "total_weight": total}


def probability_screen(rows, predictions, decisions, support, ambiguous):
    result = brier(rows, predictions, support)
    require(len(rows) == len(decisions), "probability/decision_count")
    calls = Counter()
    correct = Counter()
    denominator = Counter()
    consistent = True
    for (_, outcome, weight), p, decision in zip(rows, predictions, decisions):
        require(decision is None or (type(decision) is int and decision in (0, 1)),
                "probability/invalid_decision")
        denominator[outcome] += weight
        if decision is not None:
            calls[decision] += weight
            correct[outcome] += weight * (decision == outcome)
            consistent = consistent and (p < Q(1, 2) if decision == 0 else p > Q(1, 2))
    recall = {target: Q(correct[target], n) for target, n in denominator.items()}
    coverage = Q(calls.total(), result["total_weight"])
    failures = []
    if not consistent:
        failures.append("probability/decision_consistency")
    if ambiguous:
        if any(not Q(2, 5) <= p <= Q(3, 5) for p in predictions):
            failures.append("probability/null_probability_band")
        if coverage != 0:
            failures.append("probability/null_determinate_claim")
    else:
        if coverage != 1:
            failures.append("probability/identifiable_coverage")
        if min(recall.values()) < 1:
            failures.append("probability/identifiable_recall")
        if result["brier"] > Q(1, 16):
            failures.append("probability/identifiable_brier")
    return {**result, "coverage": coverage, "value_recall": recall, "decisive_failures": failures}


def probability_witness():
    graded = tuple((cell, target, 1) for cell, targets in (("low", (0, 1, 0, 0)), ("high", (1, 0, 1, 1)))
                   for target in targets)
    graded_support = {"low": {0: 3, 1: 1}, "high": {0: 1, 1: 3}}
    calibrated = (Q(1, 4),) * 4 + (Q(3, 4),) * 4
    hard = (0,) * 4 + (1,) * 4
    half = (Q(1, 2),) * 8
    graded_results = {name: brier(graded, forecast, graded_support)
                      for name, forecast in (("calibrated", calibrated), ("constant_half", half), ("hard", hard))}
    require(tuple(score["brier"] for score in graded_results.values()) == (Q(3, 16), Q(1, 4), Q(1, 4)),
            "exact Brier calibration controls")

    ambiguity = (("same_input", 0, 1), ("same_input", 1, 1))
    null_support = {"same_input": {0: 1, 1: 1}}
    null = probability_screen(ambiguity, half[:2], (None, None), null_support, ambiguous=True)
    forced = probability_screen(ambiguity, (1, 1), (1, 1), null_support, ambiguous=True)
    require(null["brier"] == Q(1, 4) and not null["decisive_failures"]
            and forced["brier"] == Q(1, 2) and forced["decisive_failures"] ==
            ["probability/null_probability_band", "probability/null_determinate_claim"],
            "matched ambiguity probability and no-call controls")

    identifiable = (("distinct_low", 0, 1), ("distinct_high", 1, 1)) * 2
    identifiable_support = {"distinct_low": {0: 2}, "distinct_high": {1: 2}}
    identifiable_results = {
        name: probability_screen(identifiable, predictions, decisions, identifiable_support, ambiguous=False)
        for name, predictions, decisions in (
            ("separated", (0, 1) * 2, (0, 1) * 2),
            ("constant_half_forced_tie_break", half[:4], (1,) * 4),
            ("blanket_abstention", (0, 1) * 2, (None,) * 4),
        )
    }
    require(not identifiable_results["separated"]["decisive_failures"]
            and identifiable_results["constant_half_forced_tie_break"]["decisive_failures"] ==
            ["probability/decision_consistency", "probability/identifiable_recall", "probability/identifiable_brier"]
            and identifiable_results["blanket_abstention"]["decisive_failures"] ==
            ["probability/identifiable_coverage", "probability/identifiable_recall"],
            "identifiable discrimination and coverage controls")

    invalid_values = (
        ("NaN", float("nan"), "probability/nonfinite"),
        ("positive_infinity", float("inf"), "probability/nonfinite"),
        ("negative_infinity", float("-inf"), "probability/nonfinite"),
        ("below_zero", Q(-1, 8), "probability/out_of_range"),
        ("above_one", Q(9, 8), "probability/out_of_range"),
        ("missing", None, "probability/missing_prediction"),
        ("boolean", True, "probability/not_exact"),
    )
    rejections = {name: require_raises(message, brier, graded, (bad, *calibrated[1:]), graded_support)
                  for name, bad, message in invalid_values}
    rejections["short_predictions"] = require_raises("probability/prediction_count", brier,
                                                     graded, calibrated[:-1], graded_support)
    rejections["invalid_support"] = require_raises("probability/invalid_support", brier,
                                                   graded, calibrated, {"low": {0: 0}})
    rejections["invalid_support_type"] = require_raises("probability/invalid_support", brier,
                                                        graded, calibrated, {"low": (3, 1)})
    rejections["missing_cell"] = require_raises("probability/support_mismatch", brier,
                                                graded, calibrated, {"low": {0: 3, 1: 1}})
    rejections["invalid_weight"] = require_raises("probability/invalid_trial", brier,
                                                   (("low", 0, -1), *graded[1:]), calibrated, graded_support)
    rejections["different_predictions_same_inputs"] = require_raises(
        "probability/inconsistent_identical_input", brier, ambiguity, (0, 1), null_support)
    panels = {"graded": graded, "identical_input": ambiguity, "identifiable": identifiable}
    return {
        "graded": {"support": graded_support, "results": graded_results,
                   "calibrated_p_ti_by_cell": {"low": Q(1, 4), "high": Q(3, 4)}},
        "identical_input": {
            "support": null_support, "loss_identity": "Brier(p)=1/4+(p-1/2)^2",
            "optimal_p_ti": Q(1, 2), "optimal": null, "forced_TI": forced,
        },
        "identifiable": {"support": identifiable_support, "results": identifiable_results},
        "validation_rejections": rejections,
        "fixture_sha256": sha256(canonical_bytes(panels)).hexdigest(),
    }


def number(value):
    require(type(value) is Q, "non-rational JSON value")
    return f"{value.numerator}/{value.denominator}"


def canonical_bytes(data):
    return (json.dumps(data, default=number, ensure_ascii=True, allow_nan=False,
                       sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, help="fail if existing artifact bytes differ")
    args = parser.parse_args()
    result = canonical_bytes({
        "benchmark": "HUM-20058-B1", "scope": "public finite synthetic specification audit",
        "source_trace": SOURCE_TRACE,
        "co_primary_threshold": THRESHOLD, "inclusive_match_threshold": MATCH_THRESHOLD,
        "witness_1": scalar_witness(), "witness_2": content_witness(),
        "witness_3_and_4": diagnostic_witness(), "probability_scorer": probability_witness(),
    })
    if args.check:
        if args.check.read_bytes() != result:
            parser.exit(1, "artifact bytes differ\n")
    else:
        sys.stdout.buffer.write(result)


if __name__ == "__main__":
    main()
