"""Count distinct directed donor graphs. Run with Python 3.10+; no dependencies."""

import argparse
import json
from functools import cache
from graphlib import CycleError, TopologicalSorter
from itertools import combinations, permutations
from math import comb
from pathlib import Path


HERE = Path(__file__).resolve().parent


def bit_indices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask ^= lowest


@cache
def binomial_row(n):
    return tuple(comb(n, k) for k in range(n + 1))


def counts(nodes, precedence, optional):
    """Coefficient k counts edge sets of size k whose union with precedence is acyclic."""
    index = {v: i for i, v in enumerate(nodes)}
    successors = [0] * len(nodes)
    donors = [0] * len(nodes)
    for u, v in precedence:
        successors[index[u]] |= 1 << index[v]
    for u, v in optional:
        donors[index[v]] |= 1 << index[u]

    @cache
    def visit(subset):
        if not subset:
            return (1,)
        sinks = sum(1 << i for i in bit_indices(subset) if not successors[i] & subset)
        if not sinks:
            raise ValueError("required precedences contain a directed cycle")
        result = []
        removed = sinks
        while removed:
            rest = subset ^ removed
            slots = sum((donors[i] & rest).bit_count() for i in bit_indices(removed))
            smaller = visit(rest)
            length = len(smaller) + slots
            result.extend([0] * max(0, length - len(result)))
            sign = 1 if removed.bit_count() % 2 else -1
            for j, choose in enumerate(binomial_row(slots)):
                factor = sign * choose
                for i, value in enumerate(smaller):
                    result[i + j] += factor * value
            removed = (removed - 1) & sinks
        return tuple(result)

    return visit((1 << len(nodes)) - 1)


def topological_order(nodes, edges):
    graph = TopologicalSorter()
    for v in nodes:
        graph.add(v)
    for u, v in edges:
        graph.add(v, u)
    try:
        return tuple(graph.static_order())
    except CycleError:
        return ()


def number_of_orders(nodes, edges):
    """Count linear extensions by choosing the first vertex."""
    parents = {v: {u for u, w in edges if w == v} for v in nodes}

    @cache
    def extend(remaining):
        if not remaining:
            return 1
        return sum(extend(remaining - {v}) for v in remaining if parents[v].isdisjoint(remaining))

    return extend(frozenset(nodes))


def check_small_models():
    """Enumerate all 64 subsets of allowed forward arcs on four vertices as precedences."""
    nodes = "ABCD"
    forward = tuple(combinations(nodes, 2))
    for mask in range(1 << len(forward)):
        required = {forward[i] for i in bit_indices(mask)}
        # In this test a required precedence can also be an eligible donor edge.
        optional = set(permutations(nodes, 2)) - {("A", "B"), ("B", "A")}
        polynomial = counts(nodes, required, optional)
        # Enumerate linear extensions, collect each admissible donor set only once.
        graphs = set()
        for order in permutations(nodes):
            compatible = set(combinations(order, 2))
            if required <= compatible:
                eligible = sorted(optional & compatible)
                for size in range(len(eligible) + 1):
                    graphs.update(combinations(eligible, size))
        assert polynomial == tuple(sum(len(g) == i for g in graphs) for i in range(len(polynomial)))
        assert sum(polynomial) == len(graphs)
    assert counts("AB", set(), set(permutations("AB", 2))) == (1, 2)


def scenario(nodes, primary, seed, dates, eligible_nodes):
    fixed = primary | seed
    chronology = fixed | dates
    optional = set(permutations(eligible_nodes, 2)) - fixed
    order = topological_order(nodes, chronology)
    assert order
    polynomial = counts(nodes, chronology, optional)
    # Independent direct tests on each manuscript case, using a standard topological sort.
    singles = {e for e in optional if topological_order(nodes, chronology | {e})}
    doubles = sum(bool(topological_order(nodes, chronology | {a, b}))
                  for a, b in combinations(singles, 2))
    assert polynomial[:3] == (1, len(singles), doubles)
    assert all(c >= 0 for c in polynomial)
    # For one complete chronology each compatible edge can be chosen independently.
    total_order = set(zip(order, order[1:]))
    slots = len(optional & set(combinations(order, 2)))
    assert counts(nodes, chronology | total_order, optional) == binomial_row(slots)
    assert set(nodes) == set(eligible_nodes)
    assert len(polynomial) == slots + 1
    assert polynomial[-1] == number_of_orders(nodes, chronology)
    return {
        "fixed_secondary_count": len(seed),
        "counts_by_total_secondary_edges": [0] * len(seed) + list(polynomial),
    }, singles


def x_family(nodes, chronology):
    """Test the named representatives of the x branch as donors, singly and jointly."""
    candidates = ("x", "A", "B")
    by_recipient = {}
    for recipient in ("E", "F"):
        possible = []
        necessarily_older = []
        for donor in candidates:
            if topological_order(nodes, chronology | {(donor, recipient)}):
                possible.append(donor)
            if not topological_order(nodes, chronology | {(recipient, donor)}):
                necessarily_older.append(donor)
        by_recipient[recipient] = {"possible_donors": possible, "necessarily_older": necessarily_older}
    joint = [[a, b] for a in candidates for b in candidates
             if topological_order(nodes, chronology | {(a, "E"), (b, "F")})]
    return {"recipients": by_recipient, "possible_joint_donors_for_E_then_F": joint}


def compute():
    data = json.loads((HERE / "inputs.json").read_text())
    windows = {k: v["years"] for k, v in data["witnesses"].items()}
    dates = {(a, b) for a, b in permutations(windows, 2) if windows[a][1] < windows[b][0]}
    # Trovato describes C as early fourteenth century (pp. 342–343).
    # A sensitivity case narrows its catalog interval by intersecting it with 1301 onward.
    narrowed = dict(windows, C=(1301, windows["C"][1]))
    revised = {(a, b) for a, b in permutations(narrowed, 2) if narrowed[a][1] < narrowed[b][0]}
    constraints_by_case = [("undated", set()), ("dated", dates), ("C_after_1300", revised)]
    outputs = {"strict_date_precedences": sorted(dates),
               "extra_precedences_if_C_after_1300": sorted(revised - dates), "cases": {}}
    options = {}
    for edition, diagram in data["diagrams"].items():
        primary = set(map(tuple, diagram["primary"]))
        proposed = set(map(tuple, diagram["proposed"]))
        nodes = sorted({v for e in primary | proposed for v in e})
        seeds = [("solid", set())]
        if proposed:
            seeds.append(("with_r_to_z", proposed))
        for role, seed in seeds:
            for date_name, constraints in constraints_by_case:
                key = f"{edition}_{role}_{date_name}"
                outputs["cases"][key], options[key] = scenario(nodes, primary, seed, constraints, nodes)
                # No primary or seeded path leaves an extant witness. Its induced
                # comparison graph on extant witnesses therefore consists only of dates.
                assert all(u not in windows for u, v in primary | seed)
        if edition == "trovato_2013":
            outputs["x_family_with_r_to_z_dated"] = x_family(nodes, primary | proposed | dates)
    for date_name, constraints in constraints_by_case:
        outputs["cases"][f"extant_only_{date_name}"], _ = scenario(sorted(windows), set(), set(), constraints, windows)
        base = options[f"trovato_2013_solid_{date_name}"]
        with_seed = options[f"trovato_2013_with_r_to_z_{date_name}"]
        outputs[f"incompatible_with_r_to_z_{date_name}"] = sorted(base - with_seed - {("r", "z")})
    return outputs


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that the verification checks are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate results.json")
    args = parser.parse_args()
    check_small_models()
    results = compute()
    path = HERE / "results.json"
    if args.write:
        path.write_text(json.dumps(results, indent=2) + "\n")
    elif json.loads(path.read_text()) != json.loads(json.dumps(results)):
        raise SystemExit("computed counts differ from results.json")
    print("Verified all coefficients against 64 exhaustive four-vertex models.")
    print("Verified the zero-, one- and two-edge coefficients and a fixed-order identity for every case.")
    print("Verified the maximum-edge coefficient by a separate linear-extension count.")
    for key, result in results["cases"].items():
        print(key, result["counts_by_total_secondary_edges"][:4])


if __name__ == "__main__":
    main()
