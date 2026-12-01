from fractions import Fraction
from itertools import combinations, product

LINKS = (0, 1, 2)
DESIRED = 12
NOISE = 1
THRESHOLD = 2


def sinr(receiver, active, cross_power):
    interference = sum(cross_power for link in active if link != receiver)
    return Fraction(DESIRED, NOISE + interference)


def physical_ok(active, cross_power):
    return all(sinr(link, active, cross_power) >= THRESHOLD for link in active)


def conflict_edges(cross_power):
    return tuple(pair for pair in combinations(LINKS, 2)
                 if not physical_ok(pair, cross_power))


def minimum_slots(slot_ok):
    for count in range(1, len(LINKS) + 1):
        for assignment in product(range(count), repeat=len(LINKS)):
            groups = [tuple(link for link in LINKS if assignment[link] == slot)
                      for slot in range(count)]
            if all(slot_ok(group) for group in groups):
                return count
    raise AssertionError('No feasible schedule')


results = []
for cross_power in (2, 3):
    edges = conflict_edges(cross_power)
    graph_min = minimum_slots(lambda group: all(
        pair not in edges for pair in combinations(group, 2)))
    physical_min = minimum_slots(lambda group: physical_ok(group, cross_power))
    pair_ratio = sinr(0, (0, 1), cross_power)
    triple_ratio = sinr(0, LINKS, cross_power)
    print(f'Cross-power={cross_power}: pair SINR={pair_ratio}, '
          f'three-link SINR={triple_ratio}, threshold={THRESHOLD}, '
          f'conflict edges={edges}, graph optimum={graph_min}, '
          f'cumulative SINR optimum={physical_min}')
    results.append((edges, graph_min, physical_min))

assert results == [((), 1, 1), ((), 1, 2)]
failed_links = sum(sinr(link, LINKS, 3) < THRESHOLD for link in LINKS)
assert failed_links == 3
print(f'Identical conflict graphs give identical exact scores, but the '
      f'one-slot schedule violates the cumulative threshold at {failed_links}/3 receivers in the second instance.')
