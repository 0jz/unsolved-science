from itertools import combinations
from math import inf


def audit_graph(vertex_count, arcs):
    full = (1 << vertex_count) - 1
    dicuts = set()
    for source in range(1, full):
        if any(not (source & (1 << u)) and source & (1 << v)
               for u, v in arcs):
            continue
        outgoing = frozenset(i for i, (u, v) in enumerate(arcs)
                             if source & (1 << u) and not (source & (1 << v)))
        if outgoing:
            dicuts.add(outgoing)

    dijoins = []
    for size in range(1, len(arcs) + 1):
        for edge_ids in combinations(range(len(arcs)), size):
            candidate = frozenset(edge_ids)
            if all(candidate & cut for cut in dicuts):
                dijoins.append(candidate)

    def disjoint(family):
        return len(set().union(*family)) == sum(map(len, family))

    packing = max(size for size in range(len(arcs) + 1)
                  if any(disjoint(family) for family in combinations(dijoins, size)))
    minimum = min(map(len, dicuts), default=inf)
    return len(dicuts), minimum, len(dijoins), packing


if __name__ == '__main__':
    cycle = [(0, 1), (1, 2), (2, 0)]
    count, minimum, dijoins, packing = audit_graph(3, cycle)
    assert (count, minimum, dijoins, packing) == (0, inf, 7, 3)
    print(f'Directed 3-cycle: {count} dicuts, {dijoins} nonempty dijoins, maximum packing = {packing}.')
    print(f'The minimum dicut size is undefined. With the extended infimum convention it is {minimum}, which differs from {packing}.')
    count, minimum, dijoins, packing = audit_graph(4, cycle + [(2, 3)])
    assert (count, minimum, dijoins, packing) == (1, 1, 8, 1)
    print(f'Control with one outgoing arc: {count} dicut, minimum size = {minimum}, maximum packing = {packing}.')
