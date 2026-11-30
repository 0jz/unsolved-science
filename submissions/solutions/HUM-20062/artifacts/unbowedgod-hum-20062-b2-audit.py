"""Offline synthetic witnesses and pinned-deposit replay for HUM-20062-B2."""

import argparse
import csv
import hashlib
import io
import json
import math
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

PROBLEM = "HUM-20062"
BENCHMARK = "HUM-20062-B2"
MANIFEST = "unbowedgod-hum-20062-b2-results.json"
MANIFEST_SHA256 = "371007dfbb3ac5a1c5fd7c1c201d19f2ca766856eebf0d38b20bf12f84194748"
SIZE_LIMIT = 2 * 1024 * 1024
LABELS = ("supported", "contradicted", "unresolved")
PROVINCES = {
    "development": ("Eskisehir", "Afyonkarahisar", "Manisa"),
    "coastal": ("Aydin", "Izmir", "Mugla", "Canakkale"),
    "inland": ("Denizli", "Kutahya", "Usak"),
}
PANELS = (*PROVINCES, "omitted")
CONTROL_DOSSIERS = ("U01", "D01")
CLAIM_DATE = -1325
QUALIFICATION = (
    "The asserted fragment fails three joint constraints while meeting B1's "
    "numeric thresholds and the fixture's two negative controls."
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def render(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n"


def compare(actual, expected, field):
    """Compare JSON values by field, preserving the distinction between bool and int."""
    require(type(actual) is type(expected), f"{field}: unexpected type")
    if isinstance(actual, dict):
        require(actual.keys() == expected.keys(), f"{field}: missing or unexpected keys")
        for key in actual:
            compare(actual[key], expected[key], f"{field}.{key}")
    elif isinstance(actual, list):
        require(len(actual) == len(expected), f"{field}: different list lengths")
        for index, (left, right) in enumerate(zip(actual, expected)):
            compare(left, right, f"{field}[{index}]")
    else:
        require(actual == expected, f"{field}: differs from frozen expectation")


def components(neighbors):
    unseen = set(neighbors)
    while unseen:
        first = min(unseen)
        reached = {first}
        pending = [first]
        while pending:
            new = neighbors[pending.pop()] - reached
            pending.extend(new)
            reached.update(new)
        unseen -= reached
        yield reached


def chronology_labels(dossiers):
    labels = {}
    for key, record in dossiers.items():
        phase = record["site_phase"]
        labels[key] = ("unresolved" if phase is None else
                       "supported" if phase[0] <= record["text_year"] <= phase[1]
                       else "contradicted")
    return labels


def fixture(panel):
    def namespace(label):
        return f"{panel}:{label}"

    dossier = {}
    for number in range(1, 21):
        for prefix, phase in (("T", (-1450, -1200)), ("D", (-600, -500)), ("U", None)):
            key = f"{prefix}{number:02d}"
            dossier[key] = {
                "text_line": namespace(f"text:{key}"),
                "text_year": CLAIM_DATE,
                "site_phase": list(phase) if phase else None,
                "site": namespace(f"s{number:02d}") if prefix == "T" else None,
                "dated_context": namespace(f"context:{key}") if phase else None,
                "attested_name": namespace(f"name:{key}"),
                "independent_context_name": namespace(f"name:{key}") if prefix == "T" else None,
            }
    for key in ("X", "Y"):
        dossier[key] = {
            "text_line": namespace(f"text:{key}"),
            "text_year": CLAIM_DATE,
            "site_phase": [-1450, -1200],
            "site": None,
            "dated_context": namespace(f"context:{key}"),
            "attested_name": namespace(f"name:{key}"),
            "independent_context_name": None,
        }
    chronology = chronology_labels(dossier)
    gold_sites = {key: record["site"] if record["attested_name"] == record["independent_context_name"] else None
                  for key, record in dossier.items()}
    require(all(chronology[key] == "supported" and dossier[key]["dated_context"]
                for key, site in gold_sites.items() if site is not None), "incompatible synthetic anchors")
    options = {key: [namespace(f"{key}:a"), namespace(f"{key}:b")]
               for key, site in gold_sites.items() if site is None}
    controls = {key: options[key] for key in CONTROL_DOSSIERS}
    control_phases = dict(zip(controls["U01"] + controls["D01"],
                              ((-1450, -1200), (-1400, -1250), (-600, -500), (-400, -300))))
    return dossier, chronology, gold_sites, options, controls, control_phases


def local_score(chronology, gold_sites, returned_chronology, returned_sites, options, controls):
    keys = chronology.keys()
    if returned_chronology.keys() != keys or returned_sites.keys() != keys:
        return {"numeric_and_control_gate": False, "failure": "missing_or_extra_dossier_output"}
    require(gold_sites.keys() == keys, "inconsistent reference dossier roster")
    require(set(returned_chronology.values()) <= set(LABELS), "unknown chronology output label")
    require(options.keys() == {key for key, site in returned_sites.items() if site is None},
            "every abstention must have an explicit domain")
    require(all(len(set(domain)) == len(domain) >= 2 for domain in options.values()),
            "fixture abstentions must preserve their distinct alternatives")
    counts = {}
    f1 = {}
    for label in LABELS:
        tp = sum(chronology[key] == returned_chronology[key] == label for key in keys)
        fp = sum(returned_chronology[key] == label != chronology[key] for key in keys)
        fn = sum(chronology[key] == label != returned_chronology[key] for key in keys)
        counts[label] = {"tp": tp, "fp": fp, "fn": fn, "support": tp + fn}
        denominator = 2 * tp + fp + fn
        f1[label] = Fraction(2 * tp, denominator) if denominator else Fraction(0)
    anchored = sum(site is not None for site in gold_sites.values())
    unresolved = len(gold_sites) - anchored
    asserted = sum(site is not None for site in returned_sites.values())
    correct = sum(site is not None and site == gold_sites[key] for key, site in returned_sites.items())
    precision = Fraction(correct, asserted) if asserted else None
    recall = Fraction(correct, anchored) if anchored else None
    macro = sum(f1.values()) / len(LABELS)
    baseline_forced = sum(len(links) == 1 for links in controls.values())
    submission_forced = sum(returned_sites[key] is not None for key in controls)
    gates = {
        "fixed_support": min(anchored, unresolved, *(r["support"] for r in counts.values())) >= 20,
        "chronology": macro >= Fraction(9, 10),
        "precision": precision is not None and precision >= Fraction(9, 10),
        "recall": recall is not None and recall >= Fraction(3, 4),
        "zero_forced_submission_matches": submission_forced == 0,
        "zero_forced_link_only_baseline_matches": baseline_forced == 0,
    }
    return {
        "numeric_and_control_gate": all(gates.values()),
        "gates": gates,
        "chronology_confusion": counts,
        "chronology_f1": {label: str(score) for label, score in f1.items()},
        "chronology_macro_f1": str(macro),
        "identity_counts": {"tp": correct, "fp": asserted - correct, "fn": anchored - correct,
                            "confirmed": anchored, "unresolved": unresolved, "asserted": asserted},
        "identity_precision": str(precision) if precision is not None else None,
        "identity_recall": str(recall) if recall is not None else None,
        "forced_submission_control_matches": submission_forced,
        "forced_link_only_baseline_control_matches": baseline_forced,
    }


def route_costs(edges, waypoints):
    costs = dict(edges)
    nodes = sorted({site for edge in edges for site in edge})
    costs.update({(node, node): 0 for node in nodes})
    for via, start, end in product(nodes, repeat=3):
        if (start, via) in costs and (via, end) in costs:
            through = costs[start, via] + costs[via, end]
            costs[start, end] = min(through, costs.get((start, end), through))
    return [costs.get(pair) for pair in zip(waypoints, waypoints[1:])]


def witness_1(panel):
    _, chronology, gold_sites, options, controls, phases = fixture(panel)
    a, b, c = (gold_sites[key] for key in ("T01", "T02", "T03"))
    red = {a, b}
    edges = {(a, b): 1, (b, c): 1}
    returned = dict(gold_sites, T01=c, T20=None)
    options = dict(options, T20=[gold_sites["T20"], f"{panel}:s20-alternative"])
    score = local_score(chronology, gold_sites, chronology, returned, options, controls)
    require(score["numeric_and_control_gate"] and score["identity_precision"] == "18/19"
            and score["identity_recall"] == "9/10" and score["chronology_macro_f1"] == "1",
            "witness 1 scoring")
    eligible = {key: sum(phases[site][0] <= CLAIM_DATE <= phases[site][1] for site in links)
                for key, links in controls.items()}
    require(eligible == {"U01": 2, "D01": 0} and
            all(options[key] == links for key, links in controls.items()) and
            score["forced_link_only_baseline_control_matches"] == 0, "witness 1 control design")

    def failures(assignment):
        route = [assignment[key] for key in ("T01", "T02", "T03")]
        costs = route_costs(edges, route)
        failed = []
        if route[0] == route[2]:
            failed.append("contemporaneous_distinctness")
        if None in costs or any(cost > 1 for cost in costs) or sum(costs) > 2:
            failed.append("directed_route")
        if route[0] not in red:
            failed.append("red_containment")
        return costs, failed

    gold_costs, gold_failures = failures(gold_sites)
    returned_costs, broken = failures(returned)
    require(gold_costs == [1, 1] and not gold_failures and returned_costs == [None, 1]
            and len(broken) == 3, "witness 1 joint constraints")
    # The failed relations refer only to fixed route variables.
    require({"T01", "T02", "T03"}.isdisjoint(options), "failed fragment must be fully assigned")
    completion_failures = [failures(dict(returned, T20=site))[1] for site in options["T20"]]
    require(all(failed == broken for failed in completion_failures), "abstention repaired the route")

    empty_sites = dict.fromkeys(gold_sites)
    all_options = {**options, **{key: [site, f"{site}-other"]
                                 for key, site in gold_sites.items() if site is not None}}
    zero = local_score(chronology, gold_sites, chronology, empty_sites, all_options, controls)
    uncertain = local_score(chronology, gold_sites, dict.fromkeys(chronology, "unresolved"),
                            empty_sites, all_options, controls)
    missing = local_score(chronology, gold_sites, chronology,
                          {key: site for key, site in returned.items() if key != "T01"},
                          options, controls)
    sole_link_controls = dict(controls, D01=[controls["D01"][0]])
    sole_link_baseline = local_score(chronology, gold_sites, chronology, returned,
                                     options, sole_link_controls)
    require(zero["identity_precision"] is None and zero["gates"]["chronology"]
            and not zero["numeric_and_control_gate"] and not uncertain["gates"]["chronology"]
            and not uncertain["numeric_and_control_gate"] and not missing["numeric_and_control_gate"]
            and sole_link_baseline["forced_submission_control_matches"] == 0
            and sole_link_baseline["forced_link_only_baseline_control_matches"] == 1
            and not sole_link_baseline["gates"]["zero_forced_link_only_baseline_matches"]
            and not sole_link_baseline["numeric_and_control_gate"],
            "witness 1 negative scoring gates")
    return {
        "score": score, "controls": {"phase_compatible_options": eligible, "link_options": controls},
        "gold_route_days": gold_costs, "returned_route_days": returned_costs,
        "broken_constraints": broken, "completion_repairs_fragment": False,
        "collision": {"dossiers": ["T01", "T03"], "site": c},
        "negative_gates": {
            "zero_assertion": zero,
            "all_uncertain": uncertain,
            "missing_output": missing,
            "sole_link_wrong_period_baseline": sole_link_baseline,
        },
    }


def witness_2(panel):
    evidence, chronology, gold_sites, options, controls, _ = fixture(panel)
    x, y = [[f"{panel}:{bank}{town}{segment}" for bank, segment in product("we", range(2))]
            for town in "xy"]
    common_bank = list(zip(x, y))
    opposite_bank = list(zip(x, y[2:] + y[:2]))
    full = dict(options, X=x, Y=y)
    crossed = dict(options, X=x[:2], Y=y[2:])
    scoring_only = {key: domain for key, domain in options.items() if key not in ("X", "Y")}
    require(len(scoring_only) == 40, "witness 2 scoring-only roster")
    active_phases = {site: evidence[key]["site_phase"] for key in ("X", "Y") for site in full[key]}
    score = local_score(chronology, gold_sites, chronology, gold_sites, full, controls)
    require(score == local_score(chronology, gold_sites, chronology, gold_sites, crossed, controls)
            and score["numeric_and_control_gate"] and score["chronology_macro_f1"] == "1"
            and score["identity_precision"] == score["identity_recall"] == "1",
            "witness 2 perfect pointwise scores")

    def feasible(left, right):
        return [pair for pair in product(left, right) if pair in common_bank and
                all(active_phases[s][0] <= CLAIM_DATE <= active_phases[s][1] for s in pair)]

    worlds = feasible(x, y)
    only_x = feasible(crossed["X"], y)
    only_y = feasible(x, crossed["Y"])
    both = feasible(crossed["X"], crossed["Y"])
    require(len(worlds) == 4 and len(only_x) == len(only_y) == 2 and not both
            and len(set(x + y)) == 8, "witness 2 joint completions")
    require(all(set(a) == set(b) for a, b in zip(zip(*worlds), zip(*opposite_bank))),
            "witness 2 relations must have the same projections")
    require(all(a.split(":")[1][0] == b.split(":")[1][0] for a, b in worlds)
            and all(a.split(":")[1][0] != b.split(":")[1][0] for a, b in opposite_bank),
            "witness 2 relations must disagree on common bank")
    return {
        "score": score, "dated_fixture": evidence,
        "active_site_variables": ["X", "Y"],
        "fixed_anchors": {key: site for key, site in gold_sites.items() if site is not None},
        "scoring_only_unresolved_options": scoring_only,
        "active_site_phases": active_phases,
        "full_candidate_domains": {"X": x, "Y": y},
        "crossed_candidate_domains": {"X": crossed["X"], "Y": crossed["Y"]},
        "common_bank_worlds": [list(pair) for pair in worlds],
        "opposite_bank_worlds": [list(pair) for pair in opposite_bank],
        "independent_product_size": len(list(product(x, y))),
        "only_X_restricted_completions": len(only_x), "only_Y_restricted_completions": len(only_y),
        "both_restricted_completions": len(both),
    }


def brier(prediction, reference):
    require(len(prediction) == len(reference), "different outcome spaces")
    for distribution in (prediction, reference):
        require(sum(distribution) == 1 and min(distribution) >= 0, "invalid probability distribution")
    return sum((p - o) ** 2 for p, o in zip(prediction, reference))


def apply_kernel(kernel, masses):
    return tuple(sum(k * p for k, p in zip(row, masses)) for row in kernel)


def witness_3(panel_results):
    def bank(world):
        return world[0].split(":")[1][0]

    coastal = panel_results["coastal"]
    worlds = coastal["common_bank_worlds"]
    inland = panel_results["inland"]["common_bank_worlds"]
    cross_panel = list(product(worlds, inland))
    require(not ({s for pair in worlds for s in pair} & {s for pair in inland for s in pair}),
            "witness 3 panels must be disjoint")
    scaling = {}
    for copies in range(1, 6):
        groups = Counter(tuple(map(bank, block)) for block in product(worlds, repeat=copies))
        require(len(groups) == 2 ** copies and set(groups.values()) == {2 ** copies}
                and sum(groups.values()) == 4 ** copies, "witness 3 product scaling")
        scaling[str(copies)] = {"worlds": sum(groups.values()), "classes": len(groups),
                                "worlds_per_class": next(iter(groups.values()))}
    class_counts = dict(Counter(map(bank, worlds)))
    # The released vector is the observed score, anchors, absolute chronology labels and full lists.
    chronology = chronology_labels(coastal["dated_fixture"])
    base_observation = (chronology, coastal["fixed_anchors"], coastal["scoring_only_unresolved_options"],
                        coastal["full_candidate_domains"], coastal["score"])
    likelihood_counts = Counter()
    west = []
    for world in worlds:
        assigned = dict(zip(coastal["active_site_variables"], world))
        observation = (chronology, coastal["fixed_anchors"], coastal["scoring_only_unresolved_options"],
                       {name: domain for name, domain in coastal["full_candidate_domains"].items()
                        if assigned[name] in domain}, coastal["score"])
        likelihood_counts[bank(world)] += observation == base_observation
        if bank(world) == "w":
            west.append(world)
    likelihoods = {key: Fraction(likelihood_counts[key], class_counts[key]) for key in ("w", "e")}
    factor = likelihoods["w"] / likelihoods["e"]
    require(factor == 1 and len(west) == 2 and len(cross_panel) == 16, "witness 3 observation model")

    half = Fraction(1, 2)
    one_hot = [brier(p, (1, 0)) for p in ((1, 0), (half, half), (0, 1))]
    correlated = (half, 0, 0, half)
    anticorrelated = (0, half, half, 0)
    outcomes = list(product((0, 1), repeat=2))
    marginals = [[sum(p[i] for i, outcome in enumerate(outcomes) if outcome[bit])
                  for bit in range(2)] for p in (correlated, anticorrelated)]
    soft = [brier(p, correlated) for p in (correlated, anticorrelated)]
    expected = [sum(weight * brier(p, tuple(int(i == j) for j in range(4)))
                    for i, weight in enumerate(correlated)) for p in (correlated, anticorrelated)]
    require(one_hot == [0, half, 2] and marginals == [[half, half]] * 2
            and soft == [0, 1] and expected == [half, 3 * half], "witness 3 Brier convention")

    released = [list(likelihoods.values())]
    heldout = [[int(all(bank(w) == key for w in group)) for group in
                [[w for w in worlds if bank(w) == c] for c in ("w", "e")]]
               for key in ("w", "e")]
    contrast = (1, -1)
    epsilon = Fraction(1, 4)
    perturbations = [tuple(half + sign * epsilon * v for v in contrast) for sign in (1, -1)]
    released_predictions = [apply_kernel(released, q) for q in perturbations]
    heldout_predictions = [apply_kernel(heldout, q) for q in perturbations]
    require(sum(contrast) == 0 and apply_kernel(released, contrast) == (0,)
            and apply_kernel(heldout, contrast) != (0, 0) and
            perturbations[0] != perturbations[1] and all(min(q) > 0 and sum(q) == 1 for q in perturbations)
            and released_predictions[0] == released_predictions[1]
            and heldout_predictions[0] != heldout_predictions[1]
            and heldout == [[1, 0], [0, 1]], "witness 3 kernel identifiability")
    return {
        "worlds_per_class": class_counts, "worlds": len(worlds), "classes": len(class_counts),
        "panel_product_worlds": len(cross_panel),
        "panel_product_class_pairs": len({(bank(a), bank(b)) for a, b in cross_panel}),
        "independent_copy_scaling": scaling,
        "released_likelihood_by_class": {key: str(v) for key, v in likelihoods.items()},
        "bayes_factor_west_to_east": str(factor), "worlds_after_true_west_observation": len(west),
        "brier_one_hot_outcome_order": ["true", "false"],
        "brier_one_hot": list(map(str, one_hot)), "block_outcome_order": ["00", "01", "10", "11"],
        "correlated_mass": list(map(str, correlated)), "anticorrelated_mass": list(map(str, anticorrelated)),
        "one_bit_marginals": [list(map(str, row)) for row in marginals],
        "brier_soft": list(map(str, soft)), "brier_expected_realized": list(map(str, expected)),
        "kernel": {"columns": ["west", "east"], "released_row": list(map(str, released[0])),
                   "heldout": heldout, "released_rank": 1, "stacked_rank": 2,
                   "zero_sum_contrast": list(contrast),
                   "interior_distributions": [list(map(str, q)) for q in perturbations],
                   "released_predictions": [list(map(str, q)) for q in released_predictions],
                   "heldout_predictions": [list(map(str, q)) for q in heldout_predictions]},
    }


def quota_bound(untagged, external):
    return max(0, 2 * 20 - untagged - external)


def witness_4():
    keys = {"D1": {"pleiades:1"}, "C1": {"pleiades:1", "text:a"}, "I1": {"text:a"},
            "C2": {"text:b"}, "I2": {"text:b"}, "D2": {"text:c"}}
    edges = [(a, b, sorted(keys[a] & keys[b])) for a, b in combinations(keys, 2) if keys[a] & keys[b]]
    graph = {a: {b for b in keys if b != a and keys[a] & keys[b]} for a in keys}
    groups = list(components(graph))
    removed = {node for group in groups if any(n.startswith(("C", "I")) for n in group)
               for node in group if node.startswith("D")}
    residual = list(components({node: adjacent - removed for node, adjacent in graph.items()
                                if node not in removed}))
    conflicts = [sorted(group) for group in residual if {n[0] for n in group} >= {"C", "I"}]
    require(groups == [{"D1", "C1", "I1"}, {"C2", "I2"}, {"D2"}] and removed == {"D1"}
            and conflicts == [["C1", "I1"], ["C2", "I2"]], "witness 4 split pruning")
    quotas = {panel: {"eligible_distinct_untagged_sites": k, "eligible_external_units": 0,
                      "minimum_tagged_sites_required": quota_bound(k, 0),
                      "tag_proxy_can_fill_one_nonsupported_class": k >= 20}
              for panel, k in (("coastal", 2), ("inland", 19))}
    require([q["minimum_tagged_sites_required"] for q in quotas.values()] == [38, 21],
            "witness 4 quota bound")
    fixed_reference = {f"confirmed:{i}": f"site:{i}" for i in range(200)}
    selected_reference = {key: fixed_reference[key] for key in list(fixed_reference)[:20]}
    predictions = selected_reference.copy()
    unresolved_controls = dict.fromkeys((*CONTROL_DOSSIERS, *(f"unresolved:{i}" for i in range(20))))
    recalls = []
    for confirmed in (fixed_reference, selected_reference):
        gold = {**confirmed, **unresolved_controls}
        returns = {**dict.fromkeys(gold), **predictions}
        correct = sum(site is not None and site == gold[key] for key, site in returns.items())
        require(correct == 20, "witness 4 correct assertions changed")
        recalls.append(Fraction(correct, len(confirmed)))
    require(recalls == [Fraction(1, 10), 1], "witness 4 denominator curation")
    before = dict.fromkeys(LABELS, 20)
    after = dict(before, contradicted=19)
    return {
        "edges_with_keys": [[a, b, ks] for a, b, ks in edges],
        "original_components": [sorted(group) for group in groups],
        "removed_development": sorted(removed),
        "residual_holdout_conflicts": conflicts,
        "conditional_quota": quotas, "quota_formula": "max(0, 40 - k - e)",
        "denominator_curation": {"correct_assertions_fixed": correct, "full_confirmed": len(fixed_reference),
                                 "selected_confirmed": len(selected_reference),
                                 "unchanged_unresolved_including_controls": len(unresolved_controls),
                                 "recall_full_then_curated": list(map(str, recalls))},
        "chronology_support_gate_before_and_after_removal": [min(row.values()) >= 20
                                                             for row in (before, after)],
    }


def lineage(graph, node, trail=frozenset()):
    require(node not in trail, f"citation cycle at {node}")
    ancestors = {node}
    roots = set() if graph[node] else {node}
    for parent in graph[node]:
        parent_nodes, parent_roots = lineage(graph, parent, trail | {node})
        ancestors.update(parent_nodes)
        roots.update(parent_roots)
    return ancestors, roots


def witness_5():
    original = {"TextPublication": ["NameEquivalence"],
                "ChronologyPublication": ["NameEquivalence", "SherdLot"],
                "NameEquivalence": [], "SherdLot": []}
    stronger = {
        "TextPublication": ["DatedTextLine", "SharedLocalization"],
        "ChronologyPublication": ["DatedMaterialContext", "SharedLocalization"],
        "DatedTextLine": [], "DatedMaterialContext": [],
        "SharedLocalization": ["NameEquivalence"], "NameEquivalence": [],
    }
    results = {}
    for label, graph in (("original", original), ("dated_text_and_material", stronger)):
        text_nodes, text_roots = lineage(graph, "TextPublication")
        material_nodes, material_roots = lineage(graph, "ChronologyPublication")
        require(text_roots & material_roots == {"NameEquivalence"}, "witness 5 common roots")
        results[label] = {
            "upstream": graph, "text_roots": sorted(text_roots), "archaeology_roots": sorted(material_roots),
            "shared_roots": sorted(text_roots & material_roots),
            "shared_intermediate_inferences": sorted((text_nodes & material_nodes) - text_roots - material_roots),
        }
    require(results["dated_text_and_material"]["shared_intermediate_inferences"] == ["SharedLocalization"],
            "witness 5 shared localization inference")
    text_year, material_phase = -1325, [-1450, -1200]
    require(material_phase[0] <= text_year <= material_phase[1], "witness 5 compatible dates")
    results["dated_text_and_material"]["observations"] = {
        "DatedTextLine": {"date": text_year, "claim": "name attested", "type": "text_observation"},
        "DatedMaterialContext": {"date_interval": material_phase, "claim": "dated material at mound",
                                 "type": "field_observation"},
    }
    cycle = {"LaundryA": ["LaundryB"], "LaundryB": ["LaundryA"]}
    try:
        lineage(cycle, "LaundryA")
    except ValueError as error:
        require(str(error) == "citation cycle at LaundryA", "witness 5 unexpected lineage failure")
    else:
        raise ValueError("witness 5 failed to detect the citation cycle")
    results["cycle"] = {"upstream": cycle, "cycle_detected": True}
    return results


def run_witnesses():
    holdouts = ("coastal", "inland")
    perfect = {panel: witness_2(panel) for panel in holdouts}
    return {
        "witness_1": {"qualification": QUALIFICATION,
                      "evidence_scope": "Synthetic only; actual B1 evidence review could reject the assertion.",
                      "panels": {panel: witness_1(panel) for panel in holdouts}},
        "witness_2": perfect,
        "witness_3": witness_3(perfect),
        "witness_4": witness_4(),
        "witness_5": witness_5(),
    }


PAIR_KEYS = {
    "arachne": ("id",), "bibliography_main": ("id",), "categories": ("category_id",),
    "chronological_periods": ("period_id",), "dai_gazetteer": ("id",), "geonames": ("site_id",),
    "nomisma": ("id",), "ore_deposits_WA": (), "pleiades": ("id",),
    "site_categories": ("site_id", "category_id"), "site_descriptions": ("id",),
    "site_period": ("site_number", "period_id"), "site_references": ("id",), "sites": ("id",),
    "vici": ("id",), "wikidata": ("id",),
}
CSV_1252 = {"bibliography_main", "site_descriptions", "site_references", "vici"}
DICTIONARY = "LuwianSiteAtlas_dataset-dictionary.md"
B1_DIGESTS = {
    "sites.csv": "fcca0c20ed1860a0fc11d5560163942a9f15830dcc8cde702f970225774fb336",
    "site_period.csv": "fe2daf03efaa4079745fe9c5e8cfd5ef98a41603e5ba3ed93d2a5e155e69e7de",
    "chronological_periods.csv": "e77a0f21c71477d6c8aec9efd4792e3f5d3ace1e04ea487cb6a7200351ff2cad",
    "pleiades.csv": "d69544bd12ffa0442ac805d953c73d5cd49f7d565d6cc78dd813aec379cd98fe",
}
ATLAS_FIELDS = (
    "atlas_site_records", "sites_with_valid_pleiades_links", "sites_with_explicit_controlled_LBA",
    "linked_without_explicit_controlled_LBA", "linked_without_controlled_LBA_but_free_text_LBA_token",
    "sites_with_multiple_distinct_pleiades_ids", "distinct_pleiades_ids",
    "pleiades_ids_linked_to_multiple_atlas_sites",
)
BASELINE_CHECKED_FROM_B1 = {
    "atlas": (483, 483, 435, 48, 5, 41, 370, 112),
    "development": (165, 165, 145, 20, 1, 14, 104, 51),
    "coastal": (104, 104, 102, 2, 0, 5, 126, 21),
    "inland": (113, 113, 94, 19, 3, 14, 51, 25),
}
PAIRS = {f"{a}__{b}": (a, b) for a, b in combinations(PANELS, 2)}
HOLDOUTS = ("coastal", "inland")
RADIUS_KM = 6371.0088
BOX = Fraction(3, 10)
ORE_ALIASES = {"Description": "Descriptio", "Latitude": "x", "Longitude": "y"}
PROVIDERS = {
    "arachne": ("arachne", "arachne"),
    "idai": ("dai_gazetteer", "dai"),
    "geonames_specific": ("geonames", "geonames_specific"),
    "geonames_province": ("geonames", "geonames_province"),
    "nomisma": ("nomisma", "nomisma_link"),
    "vici": ("vici", "vici_url"),
    "wikidata": ("wikidata", "wikidata"),
}
ISLAND_LABELS = {"???", "?????", "????????", "???????? ??????? ??????????",
                 "???????? ??????? ???????????", "Not found"}
DESCRIPTION_PATTERNS = {
    "excavation": r"\bexcavat\w*", "survey": r"\bsurvey\w*", "surface_survey": r"\bsurface[- ]surveys?\b",
}


def json_name(table):
    return "site_periods.json" if table == "site_period" else table + ".json"


def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def reject_nonfinite(token):
    raise ValueError(f"non-finite JSON number: {token}")


def finite_float(token):
    number = float(token)
    if not math.isfinite(number):
        reject_nonfinite(token)
    return number


def parse_json(text):
    return json.loads(text, object_pairs_hook=unique_json_object, parse_constant=reject_nonfinite,
                      parse_float=finite_float)


def read_bounded(path, limit):
    require(path.is_file() and not path.is_symlink(), f"missing or non-regular file: {path.name}")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    require(len(data) <= limit, f"size bound exceeded: {path.name}")
    return data


def id_order(values):
    return sorted(values, key=int)


def cell(value):
    return "" if value is None else str(value)


def tabular_profile(rows, columns):
    signatures = {tuple(row[k] for k in columns) for row in rows}
    return {"rows": len(rows), "columns": columns, "exact_duplicate_rows": len(rows) - len(signatures)}


def decode_table(filename, raw, parsing):
    if filename.endswith(".csv"):
        encoding = parsing["csv_encoding_used"]
        if encoding == "windows-1252":
            try:
                raw.decode("utf-8-sig", errors="strict")
            except UnicodeDecodeError:
                pass
            else:
                raise ValueError(f"unexpected UTF-8 CSV: {filename}")
        text = raw.decode(encoding, errors="strict")
        reader = csv.DictReader(io.StringIO(text, newline=""), strict=True)
        columns = reader.fieldnames
        require(columns and len(set(columns)) == len(columns), f"invalid CSV columns: {filename}")
        rows = list(reader)
        require(all(None not in row and None not in row.values() for row in rows),
                f"invalid CSV width: {filename}")
    else:
        text = raw.decode("utf-8-sig", errors="strict")
        repair = parsing["leading_comma_repair"]
        require(text.startswith(",") == repair, f"unexpected comma prefix: {filename}")
        parsed = parse_json(text[1:] if repair else text)
        if parsing["table_object_wrapper"]:
            table = {"site_periods": "site_period", "arachne": "dai_arachne"}.get(
                filename.removesuffix(".json"), filename.removesuffix(".json"))
            require(isinstance(parsed, dict) and parsed.get("type") == "table"
                    and parsed.get("name") == table,
                    f"unexpected table wrapper: {filename}")
            rows = parsed["data"]
        else:
            rows = parsed
        require(isinstance(rows, list) and all(isinstance(row, dict) for row in rows),
                f"invalid JSON rows: {filename}")
        columns = list(dict.fromkeys(k for row in rows for k in row))
        require(all(row.keys() == set(columns) and all(type(v) in (str, int, float, type(None))
                                                       for v in row.values()) for row in rows),
                f"invalid JSON table cells: {filename}")
    compare(tabular_profile(rows, columns), {key: parsing[key] for key in
                                           ("rows", "columns", "exact_duplicate_rows")}, filename)
    return rows


def load_exports(directory, files):
    # All original bytes are checked before decoding any export.
    require(directory.is_dir(), "missing Zenodo directory")
    blobs = {}
    for name, info in files.items():
        raw = read_bounded(directory / name, info["bytes"])
        require(len(raw) == info["bytes"], f"incorrect byte length: {name}")
        require(hashlib.sha256(raw).hexdigest() == info["sha256"], f"SHA-256 mismatch: {name}")
        require("md5:" + hashlib.md5(raw, usedforsecurity=False).hexdigest() == info["zenodo_md5"],
                f"Zenodo MD5 mismatch: {name}")
        blobs[name] = raw
    blobs[DICTIONARY].decode("utf-8", errors="strict")
    return {name: decode_table(name, blobs[name], info["parsing"])
            for name, info in files.items() if "parsing" in info}


def fraction_cell(value):
    value = cell(value)
    return Fraction(value) if value else None


def joined_export_rows(table, left, right, keys, fields, aliases):
    if not keys:
        require(table == "ore_deposits_WA" and len(left) == len(right), "invalid ore row alignment")
        return list(zip(left, right)), {"method": "row_order_for_ore_axis_diagnostic", "fields": [],
                                       "distinct_keys": None, "repeated_key_groups": 0}
    # Normalize only the period ID in the key. Pair repeated-key multisets in
    # field order so their comparison is independent of the export row order.
    def index(rows):
        buckets = defaultdict(list)
        for row in rows:
            key = tuple(fraction_cell(row[k]) if k == "period_id" else cell(row[k]) for k in keys)
            buckets[key].append(row)
        return buckets

    left_buckets, right_buckets = index(left), index(right)
    require(left_buckets.keys() == right_buckets.keys(), f"unmatched provider keys: {table}")
    pairs = []
    repeated = 0
    for key, a in left_buckets.items():
        b = right_buckets[key]
        require(len(a) == len(b), f"key cardinality mismatch: {table}, {key}")
        if len(a) == 1:
            pairs.append((a[0], b[0]))
            continue
        repeated += 1
        a = sorted(a, key=lambda row: tuple(cell(row[f]) for f in fields))
        b = sorted(b, key=lambda row: tuple(cell(row[aliases.get(f, f)]) for f in fields))
        pairs.extend(zip(a, b))
    return pairs, {"method": "provider_key", "fields": list(keys), "distinct_keys": len(left_buckets),
                   "repeated_key_groups": repeated}


def export_comparison(table, left, right, csv_columns, json_columns):
    aliases = ORE_ALIASES if table == "ore_deposits_WA" else {}
    fields = [f for f in csv_columns if aliases.get(f, f) in json_columns]
    pairs, join = joined_export_rows(table, left, right, PAIR_KEYS[table], fields, aliases)
    numeric = {
        "ore_deposits_WA": ("Latitude", "Longitude"), "sites": ("latitude", "longitude", "site_type_id"),
        "site_period": ("period_id",),
    }.get(table, ())
    changed_numeric = Counter(dict.fromkeys(numeric, 0))
    maximum = dict.fromkeys(numeric, Fraction(0))
    for a, b in pairs:
        for field in numeric:
            av, bv = fraction_cell(a[field]), fraction_cell(b[aliases.get(field, field)])
            changed_numeric[field] += av != bv
            if av is not None and bv is not None:
                maximum[field] = max(maximum[field], abs(av - bv))
    return {
        "join": join, "paired_rows": len(pairs),
        "csv_only_columns": sorted(set(csv_columns) - set(json_columns)),
        "json_only_columns": sorted(set(json_columns) - set(csv_columns)),
        "unequal_cells_by_column": {
            field: sum(a[field] != cell(b[aliases.get(field, field)]) for a, b in pairs) for field in fields
        },
        "unequal_after_numeric_parse": dict(changed_numeric),
        "max_nonblank_numeric_difference": {field: str(v) for field, v in maximum.items()},
        "exact_matches_blank_equals_null": sum(
            all(a[f] == cell(b[aliases.get(f, f)]) for f in fields) for a, b in pairs),
    }


def export_profiles(exports, files):
    tables = {name: tabular_profile(rows, files[name]["parsing"]["columns"])
              for name, rows in exports.items()}
    return {
        "files": len(files), "bytes": sum(info["bytes"] for info in files.values()),
        "windows_1252_csvs": sorted(name for name, info in files.items()
                                    if info.get("parsing", {}).get("csv_encoding_used") == "windows-1252"),
        "json_leading_comma_repairs": sorted(name for name, info in files.items()
                                            if info.get("parsing", {}).get("leading_comma_repair")),
        "tables": tables,
        "csv_json_keyed_comparisons": {
            table: export_comparison(table, exports[table + ".csv"], exports[json_name(table)],
                                     tables[table + ".csv"]["columns"], tables[json_name(table)]["columns"])
            for table in PAIR_KEYS
        },
    }


def by_site(rows, key):
    result = {row[key]: row for row in rows}
    require(len(result) == len(rows), f"duplicate site key: {key}")
    return result


def controlled_periods(exports, sites):
    vocab = {Fraction(row["period_id"]): row["period_name"] for row in exports["chronological_periods.csv"]}
    require(vocab[3] == "LBA" and len(vocab) == len(exports["chronological_periods.csv"]),
            "controlled chronology vocabulary")
    row_counts = Counter(dict.fromkeys(("mapped", "blank_id", "id_absent_from_vocab"), 0))
    raw_by_site = defaultdict(list)
    tagged, free_text = set(), set()
    for row in exports["site_period.csv"]:
        site, code, name = (row[key] for key in ("site_number", "period_id", "period_name"))
        require(site in sites, f"orphan chronology row: {site}")
        raw_by_site[site].append((code, name))
        parsed = fraction_cell(code)
        if parsed in vocab:
            row_counts["mapped"] += 1
            if parsed == 3:
                tagged.add(site)
        else:
            row_counts["id_absent_from_vocab" if code else "blank_id"] += 1
            if re.search(r"(?<![A-Z])LBA(?![A-Z])", name.upper()):
                free_text.add(site)
    free_text -= tagged
    repeated = [{"site_id": site, "period_id": code, "period_name": name, "rows": count}
                for site in id_order(raw_by_site) for (code, name), count in
                sorted(Counter(raw_by_site[site]).items()) if count > 1]
    return tagged, free_text, raw_by_site, dict(row_counts), repeated


def pleiades_links(rows, sites):
    links = {site: set() for site in sites}
    reverse = defaultdict(set)
    for row in rows:
        site = row["site_id"]
        match = re.fullmatch(r"https?://pleiades\.stoa\.org/+places/([0-9]+)/?", row["pleiades_id"])
        require(site in sites and match is not None, "invalid Pleiades edge")
        pid = str(int(match[1]))
        links[site].add(pid)
        reverse[pid].add(site)
    return links, reverse


def baseline_counts(groups, tags, free_text, links, reverse):
    output = {}
    for label, members in groups.items():
        linked = {site for site in members if links[site]}
        targets = set().union(*(links[site] for site in linked))
        output[label] = dict(zip(ATLAS_FIELDS, (
            len(members), len(linked), len(members & tags), len(linked - tags),
            len(linked & free_text), sum(len(links[s]) > 1 for s in linked), len(targets),
            sum(len(reverse[target] & members) > 1 for target in targets),
        )))
    return output


def panel_profile(sites, unicode_sites, groups, tagged, free_text, raw_by_site, row_counts, repeated):
    provinces = {}
    for panel in PANELS:
        for province in sorted({sites[s]["province"] for s in groups[panel]}):
            members = {s for s in groups[panel] if sites[s]["province"] == province}
            provinces[province] = {
                "panel": panel, "sites": len(members), "controlled_LBA_sites": len(members & tagged),
                "site_ids": id_order(members),
                "unicode_province_counts": dict(Counter(unicode_sites[s]["province"] for s in members)),
            }
    omitted = groups["omitted"]
    islands = {s for s in omitted if sites[s]["province"] in ISLAND_LABELS}
    return {
        "named_province_lists": {key: list(value) for key, value in PROVINCES.items()},
        "province_profiles": provinces,
        "roster_sizes": {panel: len(groups[panel]) for panel in PANELS},
        "omitted": {
            "atlas_share": str(Fraction(len(omitted), len(sites))),
            "tagged_atlas_share": str(Fraction(len(omitted & tagged), len(tagged))),
            "eastern_aegean_island_rows": len(islands), "island_site_ids": id_order(islands),
            "turkish_province_rows": len(omitted - islands),
            "turkish_provinces": sorted({sites[s]["province"] for s in omitted - islands}),
            "antalya_roster": {s: unicode_sites[s]["name"] for s in
                              provinces["Antalya"]["site_ids"]},
        },
        "chronology": {
            "row_map_status": row_counts, "rows": sum(row_counts.values()),
            "duplicate_assignment_groups": repeated, "free_text_LBA_only_site_ids": id_order(free_text),
            "coastal_without_tag": {s: {"name": unicode_sites[s]["name"],
                                       "period_rows": [list(row) for row in raw_by_site[s]]}
                                   for s in id_order(groups["coastal"] - tagged)},
        },
        "distinct_site_urls": len({r["full_url"] for r in unicode_sites.values()}),
    }


def pleiades_profile(groups, sites, links, reverse, tagged, edge_rows):
    def graph_components(allowed):
        neighbors = {s: set().union(*(reverse[target] for target in links[s])) & allowed
                     for s in allowed}
        ordered = sorted(components(neighbors), key=lambda members: min(map(int, members)))
        result = []
        for members in ordered:
            result.append({
                "site_ids_by_panel": {g: id_order(members & groups[g]) for g in PANELS if members & groups[g]},
                "pleiades_ids": id_order(set().union(*(links[s] for s in members))),
                "tagged_sites": len(members & tagged),
            })
        return result

    full = graph_components(groups["atlas"])
    induced = graph_components(groups["atlas"] - groups["omitted"])
    counts = Counter("+".join(row["site_ids_by_panel"]) for row in full)
    direct = {pair: id_order(target for target, members in reverse.items()
                            if members & groups[a] and members & groups[b]) for pair, (a, b) in PAIRS.items()}
    transitive = {pair: sum({a, b} <= set(row["site_ids_by_panel"]) for row in full)
                  for pair, (a, b) in PAIRS.items()}
    dropped = {s for row in full if set(row["site_ids_by_panel"]) & set(HOLDOUTS)
               for s in row["site_ids_by_panel"].get("development", [])}
    retained = groups["development"] - dropped

    def hub(target):
        members = reverse[target]
        return {"site_ids": id_order(members), "sites": len(members), "tagged_sites": len(members & tagged),
                "by_province": dict(Counter(sites[s]["province"] for s in members))}

    top = id_order(target for target, members in reverse.items() if len(members) == 13)
    shared_sites = set().union(*(reverse[target] for target in top))
    require(all(reverse[target] == shared_sites for target in top), "degree-13 hubs use different sites")
    return {
        "site_nodes": len(links), "pleiades_nodes": len(reverse), "csv_rows": edge_rows,
        "distinct_edges": sum(map(len, links.values())),
        "site_degree_distribution": {str(k): v for k, v in Counter(map(len, links.values())).items()},
        "pleiades_degree_distribution": {str(k): v for k, v in Counter(map(len, reverse.values())).items()},
        "full_components": full, "full_component_count": len(full),
        "full_component_panel_profiles": dict(counts),
        "singleton_site_components": sum(sum(map(len, row["site_ids_by_panel"].values())) == 1 for row in full),
        "three_panel_components": induced, "three_panel_component_count": len(induced),
        "direct_shared_ids": direct, "full_graph_cross_panel_component_counts": transitive,
        "cross_province_targets": {p: hub(p) for p in id_order(reverse)
                                   if len({sites[s]["province"] for s in reverse[p]}) > 1},
        "degree_13_hubs": {p: hub(p) for p in top}, "degree_13_union_sites": len(shared_sites),
        "degree_13_edges": sum(len(reverse[p]) for p in top),
        "beycesultan_56861725": hub("56861725"),
        "development_pruning": {"removed_site_ids": id_order(dropped),
                                "retained_sites": len(retained), "retained_tagged_sites": len(retained & tagged),
                                "retained_distinct_ids": len(set().union(*(links[s] for s in retained)))},
    }


def haversine_km(a, b):
    lat1, lon1 = a
    lat2, lon2 = b
    value = (math.sin(math.radians(lat2 - lat1) / 2) ** 2
             + math.cos(math.radians(lat1)) * math.cos(math.radians(lat2))
             * math.sin(math.radians(lon2 - lon1) / 2) ** 2)
    return 2 * RADIUS_KM * math.asin(math.sqrt(min(1.0, value)))


def spatial_profile(groups, sites, unicode_sites, links, tagged):
    coords = {key: (Fraction(row["latitude"]), Fraction(row["longitude"])) for key, row in sites.items()}
    require(all(-90 <= lat <= 90 and -180 <= lon <= 180 for lat, lon in coords.values()),
            "invalid geographic coordinates")
    decimal_coords = {s: tuple(map(float, value)) for s, value in coords.items()}
    coord_groups = defaultdict(list)
    for s in id_order(coords):
        coord_groups[coords[s]].append(s)
    pair_records = {}
    removed = set()
    for label, (left, right) in PAIRS.items():
        rows = []
        for a, b in product(id_order(groups[left]), id_order(groups[right])):
            km = haversine_km(decimal_coords[a], decimal_coords[b])
            axis = max(abs(x - y) for x, y in zip(coords[a], coords[b]))
            rows.append((a, b, km, axis))
        close = [row for row in rows if row[2] <= 25]
        box = [row for row in rows if row[3] <= BOX]
        closest_km = min(rows, key=lambda row: (row[2], int(row[0]), int(row[1])), default=None)
        closest_axis = min(rows, key=lambda row: (row[3], int(row[0]), int(row[1])), default=None)

        def tally(selected):
            return {
                "pairs": len(selected), "left_sites": len({row[0] for row in selected}),
                "right_sites": len({row[1] for row in selected}),
                "both_tagged": sum(a in tagged and b in tagged for a, b, _, _ in selected),
                "direct_shared_pleiades_pairs": sum(bool(links[a] & links[b]) for a, b, _, _ in selected),
            }

        pair_records[label] = {
            "pairs_tested": len(rows),
            "within_km": {str(k): tally([row for row in close if row[2] <= k]) for k in (5, 10, 25)},
            "within_box": tally(box),
            "box_only_pairs": sum(row[2] > 25 for row in box),
            "within_25km_outside_box_pairs": sum(row[3] > BOX for row in close),
            "nearest_haversine": None if closest_km is None else {
                "site_ids": list(closest_km[:2]), "km": f"{closest_km[2]:.6f}",
                "unicode_names": [unicode_sites[s]["name"] for s in closest_km[:2]],
            },
            "nearest_max_axis": None if closest_axis is None else {
                "site_ids": list(closest_axis[:2]), "degrees": str(closest_axis[3]),
            },
            "within_25km_site_pairs": [{"site_ids": [a, b], "km": f"{km:.6f}"} for a, b, km, _ in close],
        }
        if left == "development" and right in HOLDOUTS:
            removed.update(a for a, _, _, _ in close)

    def coordinate_example(a, b):
        return {
            "site_ids": [a, b], "unicode_names": [unicode_sites[s]["name"] for s in (a, b)],
            "csv_provinces": [sites[s]["province"] for s in (a, b)],
            "latitude_longitude_decimal": [[sites[s]["latitude"], sites[s]["longitude"]] for s in (a, b)],
            "distance_m": f"{1000 * haversine_km(decimal_coords[a], decimal_coords[b]):.6f}",
            "shared_pleiades_ids": id_order(links[a] & links[b]), "tagged": [a in tagged, b in tagged],
        }

    return {
        "radius_km": "6371.0088", "box_max_axis_degrees": str(BOX),
        "valid_site_rows": len(coords), "distinct_positions": len(coord_groups),
        "duplicate_coordinate_groups": [members for members in coord_groups.values() if len(members) > 1],
        "coordinate_examples": [coordinate_example(a, b) for a, b in (("342", "344"), ("35", "32"))],
        "cross_panel_pairs": pair_records,
        "development_25km_buffer_to_either_holdout": {
            "removed_site_ids": id_order(removed), "removed_sites": len(removed),
            "removed_tagged_sites": len(removed & tagged),
            "retained_sites": len(groups["development"] - removed),
        },
    }


def provider_overlaps(reverse, groups):
    return {pair: sorted(target for target, members in reverse.items()
                         if members & groups[a] and members & groups[b]) for pair, (a, b) in PAIRS.items()}


def provider_profile(rows, field, groups, provider):
    raw_targets = defaultdict(set)
    linked = defaultdict(set)
    blanks = unknown = 0
    orphans, no_uri, placeholders = [], [], []
    for row in rows:
        site = row["site_id"]
        value = cell(row[field]).strip()
        if site not in groups["atlas"]:
            orphans.append({"site_id": site, "target": value})
        if not value:
            blanks += 1
            continue
        if value == "Unknown":
            unknown += 1
        match = re.fullmatch(r"https?://(?:www\.)?([^\s]+)", value)
        if match is None:
            no_uri.append({"site_id": site, "target": value})
            continue
        target = match[1].rstrip("/")
        raw_targets[target].add(site)
        if provider == "arachne" and target == "arachne.dainst.org/entity":
            placeholders.append(site)
            continue
        if provider == "wikidata":
            qid = re.fullmatch(r"wikidata\.org/(?:wiki|entity)/(Q[1-9][0-9]*)", target)
            require(qid is not None, f"unexpected Wikidata URI: {value}")
            target = qid[1]
        if site in groups["atlas"]:
            linked[target].add(site)
    raw_sites = set().union(*raw_targets.values())
    linked_sites = set().union(*linked.values())
    info = {
        "rows": len(rows), "blank_target_rows": blanks, "unknown_target_rows": unknown,
        "non_uri_targets": no_uri, "orphan_rows": orphans,
        "syntactic_uri_sites": len(raw_sites & groups["atlas"]), "syntactic_uri_distinct_targets": len(raw_targets),
        "syntactic_uri_edges": sum(map(len, raw_targets.values())),
        "syntactic_uri_shared_targets": provider_overlaps(raw_targets, groups),
        "usable_uri_sites": len(linked_sites), "usable_uri_distinct_targets": len(linked),
        "usable_uri_edges": sum(map(len, linked.values())), "usable_uri_shared_targets": provider_overlaps(linked, groups),
        "usable_target_degree_distribution": {str(k): v for k, v in Counter(map(len, linked.values())).items()},
    }
    if provider == "arachne":
        info["bare_entity_placeholder"] = {
            "rows": len(placeholders), "distinct_sites": len(set(placeholders)),
            "by_panel_rows": {g: sum(s in groups[g] for s in placeholders) for g in PANELS},
            "site_ids": id_order(set(placeholders)),
        }
    return info, linked


def external_profile(exports, groups):
    profiles = {}
    all_wikidata = {}
    for label, (table, field) in PROVIDERS.items():
        info, linked = provider_profile(exports[table + ".csv"], field, groups, label)
        profiles[label] = info
        if label == "wikidata":
            all_wikidata = linked
    named_pairs = [f"{a}__{b}" for a, b in combinations(PROVINCES, 2)]
    crossed = set().union(*(profiles["wikidata"]["usable_uri_shared_targets"][key] for key in named_pairs))
    profiles["wikidata"]["cross_named_panel_qids"] = {
        qid: {g: id_order(all_wikidata[qid] & groups[g]) for g in PANELS if all_wikidata[qid] & groups[g]}
        for qid in sorted(crossed)
    }
    geo = exports["geonames.csv"]
    vici = exports["vici.csv"]
    profiles["geonames_export_fields"] = {
        "blank_wp_id": sum(not row["wp_id"].strip() for row in geo),
        "blank_name": sum(not row["name"].strip() for row in geo),
        "zero_wp_post_id": sum(row["wp_post_id"] == "0" for row in geo),
        "zero_geo_id": sum(row["geo_id"] == "0" for row in geo),
    }
    profiles["vici_distance_fields"] = {
        "nonblank_distance_rows": sum(bool(row["distance"].strip()) for row in vici),
        "has_explicit_crs_column": "crs" in vici[0],
        "has_explicit_distance_unit_column": "distance_unit" in vici[0],
    }
    return profiles


def normalize_citation(value):
    return " ".join(cell(value).split()).casefold()


def shared_references(mapping, groups):
    return {pair: [{"key": key, "site_ids": {g: id_order(members & groups[g]) for g in (a, b)}}
                   for key, members in sorted(mapping.items()) if members & groups[a] and members & groups[b]]
            for pair, (a, b) in PAIRS.items()}


def evidence_profile(exports, sites, unicode_sites, groups, tagged):
    categories = {row["category_id"]: row["category_name"] for row in exports["categories.csv"]}
    site_categories = defaultdict(set)
    for row in exports["site_categories.csv"]:
        require(row["site_id"] in sites and row["category_id"] in categories, "orphan category assignment")
        site_categories[row["site_id"]].add(categories[row["category_id"]])
    description_table = by_site(exports["site_descriptions.json"], "site_id")
    require(description_table.keys() == sites.keys(), "description roster differs from site roster")
    references = exports["site_references.json"]
    titles, site_refs = defaultdict(set), defaultdict(set)
    for row in references:
        title = normalize_citation(row["reference_title"])
        if title:
            site = row["site_id"]
            titles[title].add(site)
            site_refs[site].add(title)
    main = {normalize_citation(row["reference"]) for row in exports["bibliography_main.json"]}
    short_results = {}
    for label, site_table in (("csv", sites), ("unicode_json", unicode_sites)):
        mapping = defaultdict(set)
        for s, row in site_table.items():
            for part in cell(row["reference_sources"]).split(";"):
                if key := normalize_citation(part):
                    mapping[key].add(s)
        short_results[label] = {"distinct_keys": len(mapping), "shared_keys": shared_references(mapping, groups)}
    lexical = {
        name: {g: {category: sum(bool(re.search(pattern, cell(table[s]["description"]), re.I)) for s in members)
                   for category, pattern in DESCRIPTION_PATTERNS.items()} for g, members in groups.items()}
        for name, table in (("site_descriptions.json", description_table), ("sites.json", unicode_sites))
    }
    return {
        "per_panel": {g: {
            "sites": len(members),
            "sites_with_category": sum(bool(site_categories[s]) for s in members),
            "sites_by_category": {category: sum(category in site_categories[s] for s in members)
                                  for category in sorted(set(categories.values()))},
            "excavation_tagged_code_3": sum("Excavation" in site_categories[s] for s in members & tagged),
            "nonblank_structured_citation_sites": sum(bool(site_refs[s]) for s in members),
            "nonblank_csv_short_key_field_sites": sum(bool(cell(sites[s]["reference_sources"]).strip()) for s in members),
            "nonblank_unicode_short_key_field_sites": sum(
                bool(cell(unicode_sites[s]["reference_sources"]).strip()) for s in members),
        } for g, members in groups.items()},
        "structured_relation_rows": len(references),
        "orphan_structured_site_ids": id_order({row["site_id"] for row in references} - sites.keys()),
        "distinct_normalized_structured_titles": len(titles),
        "exact_normalized_title_matches_main_bibliography": len(main & titles.keys()),
        "shared_structured_titles": shared_references(titles, groups),
        "short_references": short_results,
        "descriptions": lexical,
    }


def ore_profile(left, right):
    require(len(left) == len(right), "ore export row count differs")
    correct = swapped = text = 0
    for a, b in zip(left, right):
        coords = tuple(fraction_cell(a[k]) for k in ("Latitude", "Longitude"))
        ore_xy = tuple(fraction_cell(b[k]) for k in ("x", "y"))
        correct += coords == ore_xy
        swapped += coords == ore_xy[::-1]
        text += all(a[k] == b[ORE_ALIASES.get(k, k)] for k in ("Ore", "Description", "Reference"))
    return {"paired_rows": len(left), "coordinate_matches_lat_x_lon_y": correct,
            "coordinate_matches_swapped": swapped, "text_field_matches": text,
            "json_field_map": ORE_ALIASES, "separate_ore_id_or_site_foreign_key": False}


def recompute_empirical(directory, files):
    exports = load_exports(directory, files)
    sites = by_site(exports["sites.csv"], "id")
    unicode_sites = by_site(exports["sites.json"], "id")
    require(sites.keys() == unicode_sites.keys(), "site IDs disagree across exports")
    groups = {g: {s for s, row in sites.items() if row["province"] in provinces}
              for g, provinces in PROVINCES.items()}
    groups["omitted"] = set(sites) - set().union(*groups.values())
    groups["atlas"] = set(sites)
    tagged, free_text, periods, period_counts, repeated = controlled_periods(exports, sites)
    links, reverse = pleiades_links(exports["pleiades.csv"], sites)
    return {
        "export_profiles": export_profiles(exports, files),
        "baseline": baseline_counts(groups, tagged, free_text, links, reverse),
        "panels": panel_profile(sites, unicode_sites, groups, tagged, free_text, periods, period_counts, repeated),
        "pleiades_graph": pleiades_profile(groups, sites, links, reverse, tagged, len(exports["pleiades.csv"])),
        "spatial": spatial_profile(groups, sites, unicode_sites, links, tagged),
        "external_identifiers": external_profile(exports, groups),
        "evidence_coverage": evidence_profile(exports, sites, unicode_sites, groups, tagged),
        "ore_exports": ore_profile(exports["ore_deposits_WA.csv"], exports["ore_deposits_WA.json"]),
    }


def fields(value, names, path):
    require(type(value) is dict and value.keys() == set(names), f"{path}: missing or unexpected fields")


def shape(value, schema, path):
    """Validate fields, homogeneous collections and exact JSON scalar types."""
    if isinstance(schema, dict):
        fields(value, schema, path)
        for key, item_schema in schema.items():
            shape(value[key], item_schema, f"{path}.{key}")
    elif isinstance(schema, list):
        require(type(value) is list, f"{path}: expected array")
        for index, member in enumerate(value):
            shape(member, schema[0], f"{path}[{index}]")
    elif isinstance(schema, tuple):
        require(type(value) is dict, f"{path}: expected mapping")
        for key, member in value.items():
            shape(key, schema[0], f"{path} key")
            shape(member, schema[1], f"{path}.{key}")
    else:
        require(type(value) is schema, f"{path}: expected {schema.__name__}")
        if schema is int:
            require(value >= 0, f"{path}: negative count")


TABLE_SCHEMA = {"rows": int, "columns": [str], "exact_duplicate_rows": int}
TALLY_FIELDS = ("pairs", "left_sites", "right_sites", "both_tagged", "direct_shared_pleiades_pairs")
HUB_SCHEMA = {"site_ids": [str], "sites": int, "tagged_sites": int, "by_province": (str, int)}
COMPONENT_SCHEMA = {"site_ids_by_panel": (str, [str]), "pleiades_ids": [str], "tagged_sites": int}
PROVIDER_SCHEMA = {
    **dict.fromkeys(("rows", "blank_target_rows", "unknown_target_rows", "syntactic_uri_sites",
                     "syntactic_uri_distinct_targets", "syntactic_uri_edges", "usable_uri_sites",
                     "usable_uri_distinct_targets", "usable_uri_edges"), int),
    "non_uri_targets": [{"site_id": str, "target": str}],
    "orphan_rows": [{"site_id": str, "target": str}],
    "syntactic_uri_shared_targets": dict.fromkeys(PAIRS, [str]),
    "usable_uri_shared_targets": dict.fromkeys(PAIRS, [str]),
    "usable_target_degree_distribution": (str, int),
}


def validate_inventory(zenodo):
    fields(zenodo, ("record_id", "version_doi", "concept_doi", "license", "creators", "files"), "zenodo")
    compare(zenodo["record_id"], 17128262, "zenodo.record_id")
    compare(zenodo["version_doi"], "10.5281/zenodo.17128262", "zenodo.version_doi")
    compare(zenodo["concept_doi"], "10.5281/zenodo.15620806", "zenodo.concept_doi")
    compare(zenodo["license"], "CC-BY-4.0", "zenodo.license")
    compare(zenodo["creators"], ["Eberhard Zangger", "Alper Aşınmaz"], "zenodo.creators")
    files = zenodo["files"]
    inventory = {name for table in PAIR_KEYS for name in (table + ".csv", json_name(table))}
    fields(files, inventory | {DICTIONARY}, "Zenodo file inventory")
    for name, info in files.items():
        csv_file = name.endswith(".csv")
        expected_fields = {"bytes": int, "sha256": str, "zenodo_md5": str,
                           "api_content_url": str, "download_url": str}
        if name in inventory:
            decoding = ({"csv_encoding_used": str} if csv_file else
                        {"leading_comma_repair": bool, "table_object_wrapper": bool})
            expected_fields["parsing"] = {**TABLE_SCHEMA, **decoding}
        shape(info, expected_fields, name)
        require(0 < info["bytes"] < SIZE_LIMIT, f"{name}: invalid byte length")
        require(re.fullmatch(r"[0-9a-f]{64}", info["sha256"]), f"{name}: invalid SHA-256")
        require(re.fullmatch(r"md5:[0-9a-f]{32}", info["zenodo_md5"]), f"{name}: invalid Zenodo MD5")
        compare(info["api_content_url"], f"https://zenodo.org/api/records/17128262/files/{name}/content",
                f"{name}.api_content_url")
        compare(info["download_url"], f"https://zenodo.org/records/17128262/files/{name}?download=1",
                f"{name}.download_url")
        if name in B1_DIGESTS:
            compare(info["sha256"], B1_DIGESTS[name], f"{name}.B1_sha256")
        if name not in inventory:
            continue
        parsing = info["parsing"]
        columns = parsing["columns"]
        require(columns and all(columns) and len(set(columns)) == len(columns)
                and 0 <= parsing["exact_duplicate_rows"] < parsing["rows"], f"{name}: invalid table profile")
        if csv_file:
            encoding = "windows-1252" if name[:-4] in CSV_1252 else "utf-8-sig"
            compare(parsing["csv_encoding_used"], encoding, name)
        else:
            compare(parsing["leading_comma_repair"], name not in {"bibliography_main.json", "ore_deposits_WA.json"},
                    name)
            compare(parsing["table_object_wrapper"], name != "ore_deposits_WA.json", name)
    require(sum(info["bytes"] for info in files.values()) == 2903794, "Zenodo byte total")


def validate_exports(profiles, files):
    fields(profiles, ("files", "bytes", "windows_1252_csvs", "json_leading_comma_repairs",
                      "tables", "csv_json_keyed_comparisons"), "export_profiles")
    compare(profiles["files"], len(files), "export_profiles.files")
    compare(profiles["bytes"], sum(info["bytes"] for info in files.values()), "export_profiles.bytes")
    compare(profiles["windows_1252_csvs"], sorted(t + ".csv" for t in CSV_1252), "CSV decode inventory")
    compare(profiles["json_leading_comma_repairs"], sorted(name for name, info in files.items()
            if info.get("parsing", {}).get("leading_comma_repair")), "comma repair inventory")
    tables = profiles["tables"]
    compare(tables, {name: {key: info["parsing"][key] for key in TABLE_SCHEMA}
                     for name, info in files.items() if "parsing" in info}, "export_profiles.tables")
    comparisons = profiles["csv_json_keyed_comparisons"]
    fields(comparisons, PAIR_KEYS, "export comparisons")
    for table, keys in PAIR_KEYS.items():
        a, b = tables[table + ".csv"], tables[json_name(table)]
        current = comparisons[table]
        aliases = {} if keys else ORE_ALIASES
        common = [f for f in a["columns"] if aliases.get(f, f) in b["columns"]]
        numeric_fields = {
            "sites": ("latitude", "longitude", "site_type_id"), "site_period": ("period_id",),
            "ore_deposits_WA": ("Latitude", "Longitude"),
        }.get(table, ())
        shape(current, {
            "join": {"method": str, "fields": [str], "distinct_keys": int if keys else type(None),
                     "repeated_key_groups": int},
            "paired_rows": int, "csv_only_columns": [str], "json_only_columns": [str],
            "unequal_cells_by_column": dict.fromkeys(common, int),
            "unequal_after_numeric_parse": dict.fromkeys(numeric_fields, int),
            "max_nonblank_numeric_difference": dict.fromkeys(numeric_fields, str),
            "exact_matches_blank_equals_null": int,
        }, table)
        join = current["join"]
        compare(join["fields"], list(keys), f"{table}.join.fields")
        compare(join["method"], "provider_key" if keys else "row_order_for_ore_axis_diagnostic", table)
        compare(current["csv_only_columns"], sorted(set(a["columns"]) - set(b["columns"])), table)
        compare(current["json_only_columns"], sorted(set(b["columns"]) - set(a["columns"])), table)
        n = current["paired_rows"]
        require(n == a["rows"] == b["rows"] and
                current["exact_matches_blank_equals_null"] <= n and
                all(v <= n for v in current["unequal_cells_by_column"].values()) and
                all(v <= n for v in current["unequal_after_numeric_parse"].values()) and
                all(Fraction(v) >= 0 for v in current["max_nonblank_numeric_difference"].values()),
                f"{table}: paired-row counts")
        if keys:
            require(join["repeated_key_groups"] <= min(join["distinct_keys"], n - join["distinct_keys"]),
                    f"{table}: join key counts")
    return tables


def validate_panels(panels, baseline, tables):
    shape(panels, {
        "named_province_lists": dict.fromkeys(PROVINCES, [str]),
        "province_profiles": (str, {"panel": str, "sites": int, "controlled_LBA_sites": int,
                                    "site_ids": [str], "unicode_province_counts": (str, int)}),
        "roster_sizes": dict.fromkeys(PANELS, int),
        "omitted": {"atlas_share": str, "tagged_atlas_share": str, "eastern_aegean_island_rows": int,
                    "island_site_ids": [str], "turkish_province_rows": int, "turkish_provinces": [str],
                    "antalya_roster": (str, str)},
        "chronology": {
            "row_map_status": dict.fromkeys(("mapped", "blank_id", "id_absent_from_vocab"), int), "rows": int,
            "duplicate_assignment_groups": [{"site_id": str, "period_id": str, "period_name": str, "rows": int}],
            "free_text_LBA_only_site_ids": [str],
            "coastal_without_tag": (str, {"name": str, "period_rows": [[str]]}),
        },
        "distinct_site_urls": int,
    }, "panels")
    compare(panels["named_province_lists"], {g: list(names) for g, names in PROVINCES.items()}, "province lists")
    province_profiles = panels["province_profiles"]
    members = {panel: set() for panel in PANELS}
    tagged_by_panel = Counter()
    for province, row in province_profiles.items():
        panel = next((g for g, names in PROVINCES.items() if province in names), "omitted")
        require(row["panel"] == panel and len(row["site_ids"]) == len(set(row["site_ids"])) == row["sites"]
                and sum(row["unicode_province_counts"].values()) == row["sites"]
                and row["controlled_LBA_sites"] <= row["sites"] and members[panel].isdisjoint(row["site_ids"]),
                f"inconsistent province profile: {province}")
        members[panel].update(row["site_ids"])
        tagged_by_panel[panel] += row["controlled_LBA_sites"]
    atlas = set().union(*members.values())
    require(len(atlas) == sum(map(len, members.values())) == tables["sites.csv"]["rows"]
            and all(re.fullmatch(r"[1-9][0-9]*", s) for s in atlas), "site rosters do not partition the atlas")
    require(len(atlas) == baseline["atlas"][ATLAS_FIELDS[0]]
            and sum(tagged_by_panel.values()) == baseline["atlas"][ATLAS_FIELDS[2]]
            and panels["distinct_site_urls"] <= len(atlas), "atlas panel totals")
    for g in PANELS:
        require(len(members[g]) == baseline[g][ATLAS_FIELDS[0]] == panels["roster_sizes"][g]
                and tagged_by_panel[g] == baseline[g][ATLAS_FIELDS[2]], f"baseline roster totals: {g}")
    omitted = panels["omitted"]
    compare(omitted["atlas_share"], str(Fraction(len(members["omitted"]), len(atlas))), "omitted atlas fraction")
    compare(omitted["tagged_atlas_share"], str(Fraction(tagged_by_panel["omitted"], sum(tagged_by_panel.values()))),
            "omitted tagged fraction")
    islands = set().union(*(set(province_profiles[p]["site_ids"]) for p in ISLAND_LABELS))
    compare(omitted["island_site_ids"], id_order(islands), "omitted island IDs")
    require(omitted["eastern_aegean_island_rows"] == len(islands) and
            omitted["turkish_province_rows"] + len(islands) == len(members["omitted"])
            and set(omitted["antalya_roster"]) == set(province_profiles["Antalya"]["site_ids"]),
            "omitted geographic totals")
    compare(omitted["turkish_provinces"], sorted(p for p, row in province_profiles.items()
                                               if row["panel"] == "omitted" and p not in ISLAND_LABELS),
            "omitted province roster")
    chronology = panels["chronology"]
    require(sum(chronology["row_map_status"].values()) == chronology["rows"] == tables["site_period.csv"]["rows"]
            and sum(row["rows"] - 1 for row in chronology["duplicate_assignment_groups"])
            == tables["site_period.csv"]["exact_duplicate_rows"],
            "chronology assignment row totals")
    free_text = set(chronology["free_text_LBA_only_site_ids"])
    require(len(free_text) == len(chronology["free_text_LBA_only_site_ids"]) == baseline["atlas"][ATLAS_FIELDS[4]]
            and all(len(free_text & members[g]) == baseline[g][ATLAS_FIELDS[4]] for g in PANELS),
            "free-text roster totals")
    require(set(chronology["coastal_without_tag"]) <= members["coastal"]
            and len(chronology["coastal_without_tag"]) == baseline["coastal"][ATLAS_FIELDS[3]],
            "coastal untagged roster")
    return members


def validate_graph(graph, members, baseline, tables):
    shape(graph, {
        **dict.fromkeys(("site_nodes", "pleiades_nodes", "csv_rows", "distinct_edges", "full_component_count",
                         "singleton_site_components", "three_panel_component_count", "degree_13_union_sites",
                         "degree_13_edges"), int),
        "site_degree_distribution": (str, int), "pleiades_degree_distribution": (str, int),
        "full_components": [COMPONENT_SCHEMA], "full_component_panel_profiles": (str, int),
        "three_panel_components": [COMPONENT_SCHEMA], "direct_shared_ids": dict.fromkeys(PAIRS, [str]),
        "full_graph_cross_panel_component_counts": dict.fromkeys(PAIRS, int),
        "cross_province_targets": (str, HUB_SCHEMA), "degree_13_hubs": (str, HUB_SCHEMA),
        "beycesultan_56861725": HUB_SCHEMA,
        "development_pruning": {"removed_site_ids": [str], "retained_sites": int,
                                "retained_tagged_sites": int, "retained_distinct_ids": int},
    }, "pleiades_graph")
    full = graph["full_components"]
    induced = graph["three_panel_components"]
    atlas = set().union(*members.values())
    require(len(full) == graph["full_component_count"] and len(induced) == graph["three_panel_component_count"]
            and graph["site_nodes"] == len(atlas) and graph["pleiades_nodes"] == baseline["atlas"][ATLAS_FIELDS[6]]
            and graph["distinct_edges"] <= graph["csv_rows"] == tables["pleiades.csv"]["rows"],
            "Pleiades totals")
    for distribution, nodes in (("site_degree_distribution", graph["site_nodes"]),
                                ("pleiades_degree_distribution", graph["pleiades_nodes"])):
        row = graph[distribution]
        require(all(re.fullmatch(r"[1-9][0-9]*", key) for key in row) and sum(row.values()) == nodes
                and sum(int(key) * count for key, count in row.items()) == graph["distinct_edges"],
                f"Pleiades {distribution} identities")
    require(sum(v for k, v in graph["site_degree_distribution"].items() if int(k) > 1)
            == baseline["atlas"][ATLAS_FIELDS[5]] and
            sum(v for k, v in graph["pleiades_degree_distribution"].items() if int(k) > 1)
            == baseline["atlas"][ATLAS_FIELDS[7]], "Pleiades baseline degree counts")

    def partition(rows, expected_sites):
        actual, ids = set(), set()
        for row in rows:
            incl = row["site_ids_by_panel"]
            require(incl and all(g in members and sites and set(sites) <= members[g] for g, sites in incl.items()),
                    "Pleiades component panel membership")
            sites = [s for group in incl.values() for s in group]
            target_ids = set(row["pleiades_ids"])
            require(len(target_ids) == len(row["pleiades_ids"]) and ids.isdisjoint(target_ids)
                    and len(set(sites)) == len(sites) and actual.isdisjoint(sites)
                    and row["tagged_sites"] <= len(sites), "Pleiades component disjointness")
            actual.update(sites)
            ids.update(target_ids)
        require(actual == expected_sites, "Pleiades components must partition the selected sites")
        return ids

    full_ids = partition(full, atlas)
    require(len(full_ids) == graph["pleiades_nodes"]
            and partition(induced, atlas - members["omitted"]) <= full_ids
            and sum(row["tagged_sites"] for row in full) == baseline["atlas"][ATLAS_FIELDS[2]]
            and sum(sum(map(len, row["site_ids_by_panel"].values())) == 1 for row in full)
            == graph["singleton_site_components"], "Pleiades component identities")
    compare(graph["full_component_panel_profiles"], dict(Counter(
        "+".join(g for g in PANELS if g in row["site_ids_by_panel"]) for row in full)),
        "Pleiades full component panel profile")
    for pair, (a, b) in PAIRS.items():
        mixed = [row for row in full if {a, b} <= row["site_ids_by_panel"].keys()]
        compare(graph["full_graph_cross_panel_component_counts"][pair], len(mixed), pair)
        require(set(graph["direct_shared_ids"][pair]) <= {p for row in mixed for p in row["pleiades_ids"]},
                f"direct Pleiades ID outside a mixed component: {pair}")
    hubs = graph["degree_13_hubs"]
    for hub in [*hubs.values(), *graph["cross_province_targets"].values(), graph["beycesultan_56861725"]]:
        require(len(hub["site_ids"]) == len(set(hub["site_ids"])) == hub["sites"]
                == sum(hub["by_province"].values()) and set(hub["site_ids"]) <= atlas
                and hub["tagged_sites"] <= hub["sites"], "Pleiades hub totals")
    require(len(hubs) == graph["pleiades_degree_distribution"].get("13", 0)
            and all(v["sites"] == 13 for v in hubs.values())
            and graph["degree_13_edges"] == sum(v["sites"] for v in hubs.values())
            and graph["degree_13_union_sites"] == len({s for v in hubs.values() for s in v["site_ids"]}),
            "degree-13 Pleiades hub identities")
    pruned = graph["development_pruning"]
    dropped = {s for row in full if set(row["site_ids_by_panel"]) & set(HOLDOUTS)
               for s in row["site_ids_by_panel"].get("development", [])}
    compare(pruned["removed_site_ids"], id_order(dropped), "Pleiades development pruning")
    require(pruned["retained_sites"] + len(dropped) == len(members["development"])
            and pruned["retained_tagged_sites"] <= pruned["retained_sites"]
            and pruned["retained_distinct_ids"] <= baseline["development"][ATLAS_FIELDS[6]],
            "Pleiades retained totals")


def validate_spatial(spatial, members):
    shape(spatial, {
        "radius_km": str, "box_max_axis_degrees": str, "valid_site_rows": int, "distinct_positions": int,
        "duplicate_coordinate_groups": [[str]],
        "coordinate_examples": [{"site_ids": [str], "unicode_names": [str], "csv_provinces": [str],
                                 "latitude_longitude_decimal": [[str]], "distance_m": str,
                                 "shared_pleiades_ids": [str], "tagged": [bool]}],
        "cross_panel_pairs": (str, dict),
        "development_25km_buffer_to_either_holdout": {
            "removed_site_ids": [str], "removed_sites": int, "removed_tagged_sites": int, "retained_sites": int},
    }, "spatial")
    compare(spatial["radius_km"], str(RADIUS_KM), "spatial radius")
    compare(spatial["box_max_axis_degrees"], str(BOX), "spatial box cutoff")
    require(spatial["valid_site_rows"] == sum(map(len, members.values()))
            and spatial["distinct_positions"] + sum(len(g) - 1 for g in spatial["duplicate_coordinate_groups"])
            == spatial["valid_site_rows"], "spatial unique coordinates")
    fields(spatial["cross_panel_pairs"], PAIRS, "spatial paired panels")
    dropped = set()
    for pair, (a, b) in PAIRS.items():
        row = spatial["cross_panel_pairs"][pair]
        expected = len(members[a]) * len(members[b])
        shape(row, {
            "pairs_tested": int, "within_km": dict.fromkeys(("5", "10", "25"), dict.fromkeys(TALLY_FIELDS, int)),
            "within_box": dict.fromkeys(TALLY_FIELDS, int), "box_only_pairs": int,
            "within_25km_outside_box_pairs": int,
            "nearest_haversine": {"site_ids": [str], "km": str, "unicode_names": [str]} if expected else type(None),
            "nearest_max_axis": {"site_ids": [str], "degrees": str} if expected else type(None),
            "within_25km_site_pairs": [{"site_ids": [str], "km": str}],
        }, pair)
        km = row["within_km"]
        nearby = row["within_25km_site_pairs"]
        require(expected == row["pairs_tested"] and
                0 <= km["5"]["pairs"] <= km["10"]["pairs"] <= len(nearby) == km["25"]["pairs"] <= expected
                and row["within_box"]["pairs"] <= expected
                and row["within_box"]["pairs"] - row["box_only_pairs"] ==
                km["25"]["pairs"] - row["within_25km_outside_box_pairs"] >= 0,
                f"spatial pair-count identities: {pair}")
        for tally in [*km.values(), row["within_box"]]:
            n = tally["pairs"]
            require(tally["left_sites"] <= min(n, len(members[a]))
                    and tally["right_sites"] <= min(n, len(members[b]))
                    and max(tally["both_tagged"], tally["direct_shared_pleiades_pairs"]) <= n,
                    f"spatial tally out of range: {pair}")
        records = [r for r in (row["nearest_haversine"], row["nearest_max_axis"], *nearby) if r is not None]
        require(all(len(r["site_ids"]) == 2 and r["site_ids"][0] in members[a]
                    and r["site_ids"][1] in members[b] for r in records)
                and len({tuple(r["site_ids"]) for r in nearby}) == len(nearby)
                and all(re.fullmatch(r"[0-9]+\.[0-9]{6}", r["km"]) and Fraction(r["km"]) <= 25 for r in nearby),
                f"spatial pair membership: {pair}")
        if expected:
            nearest = row["nearest_haversine"]
            require(re.fullmatch(r"[0-9]+\.[0-9]{6}", nearest["km"])
                    and Fraction(row["nearest_max_axis"]["degrees"]) >= 0
                    and len(nearest["unicode_names"]) == 2, f"spatial minimum format: {pair}")
        if a == "development" and b in HOLDOUTS:
            dropped.update(r["site_ids"][0] for r in nearby)
    buffer = spatial["development_25km_buffer_to_either_holdout"]
    compare(buffer["removed_site_ids"], id_order(dropped), "spatial buffer roster")
    require(buffer["removed_sites"] == len(dropped) and buffer["removed_tagged_sites"] <= len(dropped)
            and buffer["retained_sites"] + len(dropped) == len(members["development"]), "spatial buffer totals")


def validate_providers(providers, members, tables):
    fields(providers, (*PROVIDERS, "geonames_export_fields", "vici_distance_fields"), "external_identifiers")
    atlas = set().union(*members.values())
    for key, (table, _) in PROVIDERS.items():
        schema = dict(PROVIDER_SCHEMA)
        if key == "arachne":
            schema["bare_entity_placeholder"] = {
                "rows": int, "distinct_sites": int, "by_panel_rows": dict.fromkeys(PANELS, int), "site_ids": [str]}
        if key == "wikidata":
            schema["cross_named_panel_qids"] = (str, (str, [str]))
        row = providers[key]
        shape(row, schema, key)
        distribution = row["usable_target_degree_distribution"]
        require(row["rows"] == tables[table + ".csv"]["rows"] and
                row["unknown_target_rows"] <= len(row["non_uri_targets"])
                and row["usable_uri_sites"] <= row["syntactic_uri_sites"] <= len(atlas)
                and row["usable_uri_distinct_targets"] <= row["syntactic_uri_distinct_targets"]
                and row["usable_uri_edges"] <= row["syntactic_uri_edges"]
                <= row["rows"] - row["blank_target_rows"] - len(row["non_uri_targets"])
                and all(item["site_id"] not in atlas for item in row["orphan_rows"])
                and sum(distribution.values()) == row["usable_uri_distinct_targets"]
                and sum(int(k) * n for k, n in distribution.items()) == row["usable_uri_edges"],
                f"provider counts: {key}")
    arachne = providers["arachne"]["bare_entity_placeholder"]
    require(arachne["distinct_sites"] == len(set(arachne["site_ids"])) <= arachne["rows"]
            == sum(arachne["by_panel_rows"].values()) and set(arachne["site_ids"]) <= atlas
            and providers["arachne"]["syntactic_uri_edges"] - providers["arachne"]["usable_uri_edges"]
            == arachne["distinct_sites"], "Arachne placeholder counts")
    wikidata = providers["wikidata"]
    compare(sorted(wikidata["cross_named_panel_qids"]), sorted({qid for a, b in combinations(PROVINCES, 2)
            for qid in wikidata["usable_uri_shared_targets"][f"{a}__{b}"]}), "Wikidata named-panel IDs")
    for qid, groups in wikidata["cross_named_panel_qids"].items():
        require(re.fullmatch(r"Q[1-9][0-9]*", qid)
                and all(g in members and set(v) <= members[g] for g, v in groups.items()),
                "Wikidata canonical QID roster")
    shape(providers["geonames_export_fields"], dict.fromkeys(
        ("blank_wp_id", "blank_name", "zero_wp_post_id", "zero_geo_id"), int), "GeoNames fields")
    shape(providers["vici_distance_fields"], {"nonblank_distance_rows": int, "has_explicit_crs_column": bool,
          "has_explicit_distance_unit_column": bool}, "Vici fields")


def validate_evidence(evidence, members, tables):
    bibliography_pair_schema = {pair: [{"key": str, "site_ids": {a: [str], b: [str]}}]
                                for pair, (a, b) in PAIRS.items()}
    all_groups = ("atlas", *PANELS)
    coverage_fields = ("sites", "sites_with_category", "excavation_tagged_code_3",
                       "nonblank_structured_citation_sites", "nonblank_csv_short_key_field_sites",
                       "nonblank_unicode_short_key_field_sites")
    shape(evidence, {
        "per_panel": dict.fromkeys(all_groups, {**dict.fromkeys(coverage_fields, int), "sites_by_category": (str, int)}),
        "structured_relation_rows": int, "orphan_structured_site_ids": [str],
        "distinct_normalized_structured_titles": int, "exact_normalized_title_matches_main_bibliography": int,
        "shared_structured_titles": bibliography_pair_schema,
        "short_references": dict.fromkeys(("csv", "unicode_json"),
                                          {"distinct_keys": int, "shared_keys": bibliography_pair_schema}),
        "descriptions": dict.fromkeys(("site_descriptions.json", "sites.json"),
                                      dict.fromkeys(all_groups, dict.fromkeys(DESCRIPTION_PATTERNS, int))),
    }, "evidence_coverage")
    coverage = evidence["per_panel"]
    atlas = set().union(*members.values())
    require(coverage["atlas"]["sites"] == len(atlas) and
            evidence["exact_normalized_title_matches_main_bibliography"]
            <= evidence["distinct_normalized_structured_titles"] <= evidence["structured_relation_rows"]
            == tables["site_references.json"]["rows"]
            and atlas.isdisjoint(evidence["orphan_structured_site_ids"]), "structured citation totals")
    for g in PANELS:
        row = coverage[g]
        require(row["sites"] == len(members[g]) and all(row[f] <= row["sites"] for f in coverage_fields)
                and "Excavation" in row["sites_by_category"]
                and row["excavation_tagged_code_3"] <= row["sites_by_category"]["Excavation"],
                f"invalid evidence coverage: {g}")
    for f in coverage_fields:
        require(coverage["atlas"][f] == sum(coverage[g][f] for g in PANELS), f"evidence total: {f}")
    for category, n in coverage["atlas"]["sites_by_category"].items():
        require(n == sum(coverage[g]["sites_by_category"][category] for g in PANELS), f"category total: {category}")
    for table in evidence["descriptions"].values():
        for key in DESCRIPTION_PATTERNS:
            require(table["atlas"][key] == sum(table[g][key] for g in PANELS)
                    and all(table[g][key] <= len(members[g]) for g in PANELS), f"lexical total: {key}")
    for shared in (evidence["shared_structured_titles"], evidence["short_references"]["csv"]["shared_keys"],
                   evidence["short_references"]["unicode_json"]["shared_keys"]):
        for pair, rows in shared.items():
            require(len(rows) == len({r["key"] for r in rows})
                    and all(all(ids and set(ids) <= members[g] for g, ids in r["site_ids"].items()) for r in rows),
                    f"cross-panel citation membership: {pair}")


def validate_empirical(empirical, files, witnesses):
    fields(empirical, ("export_profiles", "baseline", "panels", "pleiades_graph", "spatial",
                       "external_identifiers", "evidence_coverage", "ore_exports"), "empirical_expected")
    baseline = empirical["baseline"]
    shape(baseline, dict.fromkeys(("atlas", *PANELS), dict.fromkeys(ATLAS_FIELDS, int)), "baseline")
    for name, values in BASELINE_CHECKED_FROM_B1.items():
        compare(baseline[name], dict(zip(ATLAS_FIELDS, values)), f"frozen B1 baseline: {name}")
    for name, row in baseline.items():
        n, linked, tagged, untagged, free_text, multiple, targets, shared = (row[k] for k in ATLAS_FIELDS)
        require(n == linked == tagged + untagged and free_text <= untagged and multiple <= linked
                and shared <= targets, f"{name}: impossible baseline counts")
    for g in HOLDOUTS:
        compare(baseline[g][ATLAS_FIELDS[3]], witnesses["witness_4"]["conditional_quota"][g]
                ["eligible_distinct_untagged_sites"], f"quota inputs for {g}")
    tables = validate_exports(empirical["export_profiles"], files)
    members = validate_panels(empirical["panels"], baseline, tables)
    validate_graph(empirical["pleiades_graph"], members, baseline, tables)
    validate_spatial(empirical["spatial"], members)
    validate_providers(empirical["external_identifiers"], members, tables)
    validate_evidence(empirical["evidence_coverage"], members, tables)
    ore = empirical["ore_exports"]
    shape(ore, {
        "paired_rows": int, "coordinate_matches_lat_x_lon_y": int, "coordinate_matches_swapped": int,
        "text_field_matches": int, "json_field_map": dict.fromkeys(ORE_ALIASES, str),
        "separate_ore_id_or_site_foreign_key": bool,
    }, "ore_exports")
    compare(ore["json_field_map"], ORE_ALIASES, "ore column mapping")
    require(ore["coordinate_matches_lat_x_lon_y"] == ore["text_field_matches"] == ore["paired_rows"]
            == tables["ore_deposits_WA.csv"]["rows"] == tables["ore_deposits_WA.json"]["rows"]
            and ore["coordinate_matches_swapped"] <= ore["paired_rows"],
            "ore export reconciliation counts")


def verify(zenodo_dir):
    path = Path(__file__).with_name(MANIFEST)
    raw = read_bounded(path, SIZE_LIMIT)
    digest = hashlib.sha256(raw).hexdigest()
    require(digest == MANIFEST_SHA256, f"SHA-256 mismatch: {path.name}")
    manifest = parse_json(raw.decode("utf-8", errors="strict"))
    fields(manifest, ("schema_version", "problem_id", "benchmark_id", "zenodo",
                      "synthetic_expected", "empirical_expected"), "manifest")
    compare(manifest["schema_version"], "1.0", "schema_version")
    compare(manifest["problem_id"], PROBLEM, "problem_id")
    compare(manifest["benchmark_id"], BENCHMARK, "benchmark_id")
    validate_inventory(manifest["zenodo"])
    witnesses = run_witnesses()
    compare(witnesses, manifest["synthetic_expected"], "synthetic_expected")
    files = manifest["zenodo"]["files"]
    expected = manifest["empirical_expected"]
    validate_empirical(expected, files, witnesses)
    if zenodo_dir is None:
        empirical = expected
        status = "snapshot_verified"
    else:
        empirical = recompute_empirical(zenodo_dir, files)
        compare(empirical, expected, "empirical_expected")
        status = "recomputed_from_pinned_files"
    return {
        "problem_id": PROBLEM, "benchmark_id": BENCHMARK, "manifest_sha256": digest,
        "empirical_status": status, "witnesses": witnesses, "empirical": empirical,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify all five witnesses and the empirical record")
    parser.add_argument("--json", action="store_true", help="print deterministic JSON on success")
    parser.add_argument("--zenodo-dir", type=Path, help="recompute tables from the 33 original Zenodo files")
    args = parser.parse_args()
    try:
        result = verify(args.zenodo_dir)
    except (OSError, ValueError, KeyError, TypeError, RecursionError, csv.Error) as error:
        print(f"{BENCHMARK} verification failed: {error}", file=sys.stderr)
        return 1
    if args.json:
        sys.stdout.buffer.write(render(result).encode("utf-8"))
    else:
        print(f"{BENCHMARK} checks passed (empirical_status: {result['empirical_status']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
