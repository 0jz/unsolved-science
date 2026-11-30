from fractions import Fraction
from itertools import product


def count(active):
    states = set(range(4))
    edges = {}
    for s in states:
        target = 3 if active and s in (0, 3) else 0
        edges[s] = {(s & ~b) | (target & b) for b in (1, 2)} - {s}
    reach = {}
    for s in states:
        seen, todo = {s}, [s]
        while todo:
            for t in edges[todo.pop()] - seen:
                seen.add(t)
                todo.append(t)
        reach[s] = seen
    sccs = {frozenset(t for t in reach[s] if s in reach[t]) for s in states}
    terminal = {c for c in sccs if all(edges[s] <= c for s in c)}
    traps = set()
    for pattern in product((-1, 0, 1), repeat=2):
        cube = frozenset(s for s in states if all(v == -1 or ((s >> i) & 1) == v for i, v in enumerate(pattern)))
        if all(edges[s] <= cube for s in cube):
            traps.add(cube)
    minimal = {c for c in traps if not any(d < c for d in traps)}
    return len(terminal), sum(not any(a <= c for c in minimal) for a in terminal)


def main():
    active, inactive = count(True), count(False)
    assert (active, inactive) == ((2, 1), (1, 0))
    # Each of k independent copy pairs has two closed matched states.
    # Mismatched pairs have exits and no return, hence are transient.
    # Only the all-zero matched fiber uses the active core. Minimal
    # trap subcubes inside each closed fiber are exactly its core minima.
    for k in (2, 6, 12):
        total = active[0] + (2**k - 1) * inactive[0]
        avoidant = active[1] + (2**k - 1) * inactive[1]
        by_attractor = Fraction(avoidant, total)
        by_network = Fraction(int(avoidant > 0), 1)
        print(f'{2 + 2*k} bits: {by_attractor} of attractors ({float(100 * by_attractor):.6f}%); {by_network}/1 of networks (100%)')
    assert by_attractor == Fraction(1, 4097)
    assert by_attractor < Fraction(1, 1000) < by_network
    print('An illustrative 0.1% cutoff gives opposite verdicts for the same network.')


if __name__ == '__main__':
    main()
