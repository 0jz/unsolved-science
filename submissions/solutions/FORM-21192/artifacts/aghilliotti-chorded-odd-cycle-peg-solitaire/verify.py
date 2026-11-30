"""Exact search certificates for Beeler's freely solvable odd-cycle question."""
from itertools import permutations

ORDER = 19
CHORD = 8
EXPECTED_FORWARD = (
    1, 3, 10, 35, 115, 310, 792, 1734, 3304,
    5439, 7610, 8440, 7230, 4310, 1741, 468, 74, 0,
)
EXPECTED_REVERSE = (
    19, 20, 54, 145, 471, 1301, 3245, 7038, 13242,
    21208, 27312, 26507, 18512, 9219, 3292, 838, 145, 17,
)


def graph_jumps(order, chord):
    edges = {frozenset((vertex, (vertex + 1) % order)) for vertex in range(order)}
    edges.add(frozenset((0, chord)))
    return [(start, over, target)
            for start, over, target in permutations(range(order), 3)
            if frozenset((start, over)) in edges and frozenset((over, target)) in edges]


def reverse_layers(order, jumps):
    # States are occupancy masks. Reverse each move explicitly on single states.
    bit_moves = [((1 << start) | (1 << over), 1 << target)
                 for start, over, target in jumps]
    reachable = {1 << vertex for vertex in range(order)}
    counts = [len(reachable)]
    for _ in range(order - 2):
        reachable = {(state ^ place) | remove
                     for state in reachable for remove, place in bit_moves
                     if state & remove == 0 and state & place == place}
        counts.append(len(reachable))
    return reachable, tuple(counts)


def forward_bitset(order, chord, hole):
    # Independent transition generation and representation. Bit number s records
    # the presence of the entire board configuration whose occupancy mask is s.
    state_count = 1 << order
    domain = (1 << state_count) - 1
    occupied = [((domain // ((1 << (1 << v)) + 1)) << (1 << v))
                for v in range(order)]
    jump_masks = []
    for over in range(order):
        neighbors = ((over - 1) % order, (over + 1) % order)
        if over == 0:
            neighbors += (chord,)
        if over == chord:
            neighbors += (0,)
        for start, target in permutations(neighbors, 2):
            compatible = occupied[start] & occupied[over] & (domain ^ occupied[target])
            offset = (1 << target) - (1 << start) - (1 << over)
            jump_masks.append((compatible, offset))
    states = 1 << (((1 << order) - 1) ^ (1 << hole))
    counts = [1]
    for _ in range(order - 2):
        next_states = 0
        for compatible, offset in jump_masks:
            sources = states & compatible
            next_states |= sources << offset if offset >= 0 else sources >> -offset
        states = next_states
        counts.append(states.bit_count())
    return states, tuple(counts)


def main():
    jumps = graph_jumps(ORDER, CHORD)
    assert len(jumps) == 46
    for hole in (9, 18):
        states, counts = forward_bitset(ORDER, CHORD, hole)
        assert states == 0 and counts == EXPECTED_FORWARD
    assert forward_bitset(ORDER, CHORD, 8)[0] == (1 << (1 << 12)) | (1 << (1 << 15))

    checked_graphs = 0
    checked_holes = 0
    failures = {}
    for order in range(5, ORDER + 1, 2):
        for chord in range(2, order // 2 + 1):
            states, counts = reverse_layers(order, graph_jumps(order, chord))
            full = (1 << order) - 1
            impossible = [v for v in range(order) if (full ^ (1 << v)) not in states]
            if impossible:
                failures[order, chord] = impossible
            if (order, chord) == (ORDER, CHORD):
                assert counts == EXPECTED_REVERSE
            checked_graphs += 1
            checked_holes += order

    assert (checked_graphs, checked_holes) == (36, 516)
    assert failures == {(19, 8): [9, 18]}
    print(f"Exact census: {checked_graphs} graphs and {checked_holes} initial holes.")
    print(f"Only failures through order 19: {failures}")
    print(f"Forward layer sizes for either failing hole: {EXPECTED_FORWARD}")
    print(f"Reverse layer sizes for C(19,8): {EXPECTED_REVERSE}")


if __name__ == "__main__":
    main()
