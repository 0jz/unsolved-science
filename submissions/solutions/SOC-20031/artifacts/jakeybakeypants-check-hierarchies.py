"""Check the Holler and Deegan–Packel hierarchy classification with exact integers."""
import json
from functools import lru_cache
from itertools import accumulate, combinations, groupby, islice
from math import comb, lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compositions(n):
    """Place a break or a tie at each of the n-1 adjacent positions."""
    for boundaries in range(1 << (n - 1)):
        sizes = [1]
        for position in range(n - 1):
            if boundaries & (1 << position):
                sizes.append(1)
            else:
                sizes[-1] += 1
        yield tuple(sizes)


def labeled_ranks(shape):
    return tuple(rank for rank, size in zip(reversed(range(len(shape))), shape)
                 for _ in range(size))


def ordered_classes(scores):
    voters = sorted(range(len(scores)), key=scores.__getitem__, reverse=True)
    return tuple(tuple(group) for _, group in groupby(voters, key=scores.__getitem__))


def score_classes(n, family):
    holler = [0] * n
    deegan_packel = [0] * n
    scale = lcm(*range(1, n + 1))
    for edge in family:
        increment = scale // bin(edge).count("1")
        for voter in range(n):
            if edge & (1 << voter):
                holler[voter] += 1
                deegan_packel[voter] += increment
    return ordered_classes(holler), ordered_classes(deegan_packel)


def antichains(n):
    """Increasing edge masks give exactly one branch per nonempty antichain."""
    def extend(edges, candidates):
        for index, edge in enumerate(candidates):
            family = edges + (edge,)
            yield family
            # A larger mask cannot be a subset of the current edge.
            remaining = [other for other in candidates[index + 1:]
                         if other & edge != edge]
            yield from extend(family, remaining)
    return extend((), list(range(1, 1 << n)))


HOLLER_EXCEPTIONS = {
    3: {(1, 1, 1)},
    4: {(1, 1, 1, 1), (1, 1, 2), (2, 1, 1)},
    5: {(1, 1, 1, 1, 1), (1, 1, 1, 2), (2, 1, 1, 1)},
}
DEEGAN_PACKEL_EXCEPTIONS = {
    3: {(1, 1, 1)},
    4: {(1, 1, 1, 1), (2, 1, 1)},
    5: {(2, 1, 1, 1)},
}


def check_small(n):
    all_shapes = set(compositions(n))
    holler, deegan_packel, joint = set(), set(), set()
    count = 0
    for family in antichains(n):
        count += 1
        h, d = score_classes(n, family)
        h_shape, d_shape = tuple(map(len, h)), tuple(map(len, d))
        holler.add(h_shape)
        deegan_packel.add(d_shape)
        if h == d:
            joint.add(h_shape)
    h_missing = HOLLER_EXCEPTIONS.get(n, set())
    d_missing = DEEGAN_PACKEL_EXCEPTIONS.get(n, set())
    require(all_shapes - holler == h_missing, ("Holler", n))
    require(all_shapes - deegan_packel == d_missing, ("Deegan–Packel", n))
    require(all_shapes - joint == h_missing, ("joint", n))
    require(count == (1, 4, 18, 166, 7579)[n - 1], ("antichain count", n))
    return {"families": count, "Holler": len(holler),
            "Deegan-Packel": len(deegan_packel), "joint": len(joint)}


# Each integer is a six-voter coalition bitmask: voter zero is its low bit.
SIX_VOTER_FAMILIES = {
    (1, 1, 1, 1, 1, 1): (7, 11, 13, 14, 19, 21, 22, 25, 26, 35, 37, 38, 41),
    (1, 1, 1, 1, 2): (7, 11, 13, 14, 19, 21, 22, 25, 35, 37, 38, 41, 58),
    (1, 1, 1, 2, 1): (7, 11, 13, 19, 21, 35, 62),
    (1, 1, 1, 3): (3, 5, 6, 9, 10, 17, 18, 33, 36),
    (1, 1, 2, 1, 1): (3, 5, 6, 9, 10, 12, 17, 18, 33),
    (1, 1, 2, 2): (7, 11, 19, 29, 35, 45, 62),
    (1, 1, 3, 1): (7, 11, 19, 29, 33, 62),
    (1, 1, 4): (13, 23, 27, 39, 43, 49, 62),
    (1, 2, 1, 1, 1): (7, 11, 13, 14, 17, 22, 24, 35, 37),
    (1, 2, 1, 2): (3, 5, 6, 9),
    (1, 2, 2, 1): (11, 13, 19, 21, 39, 62),
    (1, 2, 3): (3, 5),
    (1, 3, 1, 1): (7, 11, 13, 17, 62),
    (1, 3, 2): (3, 5, 9, 62),
    (1, 4, 1): (3, 5, 9, 17, 62),
    (1, 5): (1,),
    (2, 1, 1, 1, 1): (7, 11, 13, 14, 19, 21, 22, 25, 35, 38, 40),
    (2, 1, 1, 2): (7, 11, 13, 14, 19, 21, 22, 25, 28, 35, 37, 38, 41, 42, 50),
    (2, 1, 2, 1): (3, 5, 6, 10, 12, 17, 18, 33),
    (2, 1, 3): (5, 6, 11, 19, 35),
    (2, 2, 1, 1): (3, 5, 6, 9, 10, 12, 17, 18),
    (2, 2, 2): (3, 5, 6, 9, 10),
    (2, 3, 1): (7, 11, 19, 61, 62),
    (2, 4): (1, 2),
    (3, 1, 1, 1): (3, 5, 6, 9, 10, 12, 17, 18, 36),
    (3, 1, 2): (7, 11, 13, 14, 19, 21, 22, 24, 35, 37, 38, 40),
    (3, 2, 1): (7, 11, 14, 19, 29, 37, 52, 58),
    (3, 3): (1, 2, 4),
    (4, 1, 1): (3, 5, 6, 9, 10, 12, 16),
    (4, 2): (1, 2, 4, 8),
    (5, 1): (1, 2, 4, 8, 16),
    (6,): (63,),
}


def check_six():
    require(set(SIX_VOTER_FAMILIES) == set(compositions(6)), "missing hierarchy")
    for shape, edges in SIX_VOTER_FAMILIES.items():
        require(all(0 < e < 64 for e in edges), "invalid coalition")
        for first, second in combinations(edges, 2):
            require(first & second not in (first, second), "not an antichain")
        expected = ordered_classes(labeled_ranks(shape))
        require(score_classes(6, edges) == (expected, expected), shape)
    return len(SIX_VOTER_FAMILIES)


def colex_edges(n, k):
    return sorted(combinations(range(n), k), key=lambda edge: edge[::-1])


@lru_cache(maxsize=None)
def initial_prefixes(n, k):
    degrees = [0] * n
    table = [tuple(degrees)]
    for edge in colex_edges(n, k):
        for voter in edge:
            degrees[voter] += 1
        table.append(tuple(accumulate(sorted(degrees, reverse=True))))
    return table


def finite_certificate(shape):
    n = sum(shape)
    ranks = labeled_ranks(shape)
    for k in range(1, n):
        cap = comb(n - 1, k - 1)
        initial = initial_prefixes(n, k)
        for step in range(1, k + 1):
            increments = tuple(step * r for r in ranks)
            prefixes = tuple(accumulate(increments))
            for base in range(cap - increments[0] + 1):
                total = prefixes[-1] + n * base
                if total == 0 or total % k:
                    continue
                bounds = initial[total // k]
                if all(base * j + p <= u
                       for j, (p, u) in enumerate(zip(prefixes, bounds), 1)):
                    return k, tuple(base + v for v in increments)
    raise ValueError(("no majorization certificate", shape))


def realize(n, k, target, initial_edges):
    """Execute the edge-transfer proof and verify the resulting labeled scores."""
    family = {sum(1 << v for v in edge) for edge in initial_edges}
    degrees = [sum(bool(edge & (1 << v)) for edge in family) for v in range(n)]
    prefix = accumulate(sorted(degrees, reverse=True))
    require(all(x >= d for x, d in zip(prefix, accumulate(target))), "initial prefix")
    require(sum(degrees) == sum(target), "initial total")
    while True:
        order = sorted(range(n), key=degrees.__getitem__, reverse=True)
        x = [degrees[v] for v in order]
        if tuple(x) == target:
            break
        deficit = next(j for j in range(n) if x[j] < target[j])
        donor = next(i for i in range(deficit) if x[i] > target[i])
        u, v = order[donor], order[deficit]
        u_bit, v_bit = 1 << u, 1 << v
        edge = next(edge for edge in sorted(family)
                    if edge & u_bit and not edge & v_bit
                    and (edge ^ u_bit ^ v_bit) not in family)
        family.remove(edge)
        family.add(edge ^ u_bit ^ v_bit)
        degrees[u] -= 1
        degrees[v] += 1

    rebuilt = [sum(bool(edge & (1 << v)) for edge in family) for v in order]
    require(tuple(rebuilt) == target, "degree reconstruction")
    require(all(bin(edge).count("1") == k for edge in family), "uniformity")
    require(len(family) * k == sum(target), "edge count")


def main():
    small = {n: check_small(n) for n in range(1, 6)}
    six = check_six()
    counts = {}
    for n in range(7, 15):
        count = 0
        for shape in compositions(n):
            k, target = finite_certificate(shape)
            require(ordered_classes(target) == ordered_classes(labeled_ranks(shape)),
                    ("incorrect target shape", shape))
            count += 1
        require(count == 2 ** (n - 1), ("composition count", n))
        counts[n] = count
        # Materialize the strict hierarchy as an additional implementation check.
        k, target = finite_certificate((1,) * n)
        realize(n, k, target, colex_edges(n, k)[:sum(target) // k])

    # Exercise the symbolic construction at its boundary for a strict and a tied case.
    for shape in [(1,) * 15, (3, 2, 5, 1, 4)]:
        n = sum(shape)
        base = (n - 2) * (n - 1) // 2
        target = tuple(6 * (base + r) for r in labeled_ranks(shape))
        edge_count = sum(target) // 6
        require(edge_count <= comb(n - 2, 6), "large construction capacity")
        realize(n, 6, target, islice(combinations(range(n - 2), 6), edge_count))
    print(json.dumps({"small": small, "six_voter_joint_witnesses": six,
                      "finite_joint_certificates": counts,
                      "materialized_uniform_examples": 10}, indent=2))


if __name__ == "__main__":
    main()
