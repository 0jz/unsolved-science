#!/usr/bin/env python3
"""Independent exact checks for ARXC-30036. Uses only the standard library."""

from collections import defaultdict, deque
from functools import lru_cache
from itertools import product


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def verify_morphism():
    blocks = ("0121021201210", "1202102012021", "2010210120102")
    alphabet = "012"
    q = 13
    for letter, image in zip(alphabet, blocks):
        require(len(image) == q and set(image) == set(alphabet), (letter, image))
        require(image[0] == image[-1] == letter, (letter, image))
        for left, right in zip(image, image[1:]):
            require(left != right, (letter, image))

    windows = defaultdict(set)
    short_checks = 0
    window_checks = 0
    for a, b in product(range(3), repeat=2):
        if a == b:
            continue
        pair = blocks[a] + blocks[b]
        require(pair[q - 1] != pair[q], (a, b))
        for offset in range(q):
            for period in range(1, 8):
                first = pair[offset : offset + period]
                second = pair[offset + period : offset + 2 * period]
                require(len(first) == len(second) == period and first != second,
                        (a, b, offset, period))
                short_checks += 1
            window = pair[offset : offset + 8]
            require(len(window) == 8, (a, b, offset))
            windows[window].add(offset)
            window_checks += 1
    for window, offsets in windows.items():
        require(len(offsets) == 1, (window, offsets))
    require("aabaacbaab".startswith("aa"), "the pattern must start with a square")
    print("PASS 1.1.03.4: 3 morphism images, 36 internal adjacencies, 6 boundaries")
    print(f"PASS 1.1.03.4: {short_checks} short-square tests, "
          f"{window_checks} eight-letter windows ({len(windows)} distinct)")


def accepts(machine, symbols):
    transitions, initial, final = machine
    state = initial
    for symbol in symbols:
        state = transitions[state][symbol]
    return state in final


def extrema(word, controller, components, allow_empty):
    """Return (minimum, maximum) witnesses. A missing maximum means unbounded."""
    transitions, initial, final = controller
    n = len(word)
    start = (0, initial)
    targets = {(n, q) for q in final}
    adjacency = defaultdict(list)
    reverse = defaultdict(list)
    for left in range(n + 1):
        for label, machine in enumerate(components):
            delta, state, accepting = machine
            for right in range(left, n + 1):
                if right > left:
                    state = delta[state][word[right - 1]]
                if state in accepting and (allow_empty or right > left):
                    for q, row in enumerate(transitions):
                        u, v = (left, q), (right, row[label])
                        adjacency[u].append((v, label))
                        reverse[v].append(u)

    def trace(end, parent):
        steps = []
        while end != start:
            previous, label = parent[end]
            steps.append((label, previous[0], end[0]))
            end = previous
        return tuple(reversed(steps))

    minimum_parent = {start: None}
    queue = deque([start])
    first_target = None
    while queue:
        u = queue.popleft()
        if u in targets and first_target is None:
            first_target = u
        for v, label in adjacency[u]:
            if v not in minimum_parent:
                minimum_parent[v] = (u, label)
                queue.append(v)
    if first_target is None:
        return None

    minimum = trace(first_target, minimum_parent)
    productive = targets.intersection(minimum_parent)
    queue = deque(productive)
    while queue:
        for u in reverse[queue.popleft()]:
            if u in minimum_parent and u not in productive:
                productive.add(u)
                queue.append(u)

    indegree = dict.fromkeys(productive, 0)
    for u in productive:
        for v, _ in adjacency[u]:
            if v in productive:
                indegree[v] += 1
    queue = deque(v for v, degree in indegree.items() if degree == 0)
    length = {start: 0}
    maximum_parent = {}
    visited = 0
    while queue:
        u = queue.popleft()
        visited += 1
        for v, label in adjacency[u]:
            if v in productive:
                candidate = length[u] + 1
                if candidate > length.get(v, -1):
                    length[v] = candidate
                    maximum_parent[v] = (u, label)
                indegree[v] -= 1
                if indegree[v] == 0:
                    queue.append(v)
    if visited < len(productive):
        return minimum, None
    last_target = max(targets.intersection(productive), key=length.__getitem__)
    return minimum, trace(last_target, maximum_parent)


def oracle(word, controller, components, allow_empty):
    """Try every first piece recursively, with a fixed piece budget."""
    transitions, initial, final = controller
    n = len(word)
    count = (n + 1) * len(transitions)

    @lru_cache(None)
    def possible(suffix, state, remaining):
        if remaining == 0:
            return not suffix and state in final
        for length in range(0 if allow_empty else 1, len(suffix) + 1):
            for label, machine in enumerate(components):
                if accepts(machine, suffix[:length]) and possible(
                    suffix[length:], transitions[state][label], remaining - 1
                ):
                    return True
        return False

    # If any accepting walk has at least count edges, one has between count
    # and 2*count-1 edges. The proof appears in SOLUTION.md.
    lengths = [k for k in range(2 * count) if possible(word, initial, k)]
    if not lengths:
        return None
    return lengths[0], None if lengths[-1] >= count else lengths[-1]


def verify_witness(witness, word, controller, components, allow_empty):
    position = 0
    labels = []
    for label, left, right in witness:
        require(left == position and left <= right <= len(word), witness)
        require(allow_empty or right > left, witness)
        require(accepts(components[label], word[left:right]), witness)
        position = right
        labels.append(label)
    require(position == len(word) and accepts(controller, labels), witness)


def check_instance(word, controller, components, allow_empty):
    answer = extrema(word, controller, components, allow_empty)
    expected = oracle(word, controller, components, allow_empty)
    if answer is None:
        actual = None
    else:
        minimum, maximum = answer
        verify_witness(minimum, word, controller, components, allow_empty)
        if maximum is not None:
            verify_witness(maximum, word, controller, components, allow_empty)
        actual = (len(minimum), None if maximum is None else len(maximum))
    require(actual == expected, (word, controller, components, allow_empty, actual, expected))


def verify_factorizations():
    # All languages contained in {epsilon, 0, 1}, represented by complete DFAs.
    trie = ((1, 2), (3, 3), (3, 3), (3, 3))
    languages = [(trie, 0, frozenset(q for q in range(3) if mask & (1 << q)))
                 for mask in range(8)]
    count = 0
    for size in (1, 2):
        for rows in product(range(size), repeat=2 * size):
            delta = tuple(tuple(rows[i : i + 2]) for i in range(0, len(rows), 2))
            for mask in range(1 << size):
                final = frozenset(q for q in range(size) if mask & (1 << q))
                controller = (delta, 0, final)
                for components in product(languages, repeat=2):
                    for n in range(3):
                        for word in product(range(2), repeat=n):
                            for allow_empty in (False, True):
                                check_instance(word, controller, components, allow_empty)
                                count += 1
    empty_or_length_two = (((1, 1), (2, 2), (3, 3), (3, 3)), 0, {0, 2})
    singleton_or_length_two = (empty_or_length_two[0], 0, {1, 2})
    all_indices = (((0, 0),), 0, {0})
    for n in range(5):
        for word in product(range(2), repeat=n):
            for allow_empty in (False, True):
                check_instance(word, all_indices, (empty_or_length_two, singleton_or_length_two),
                               allow_empty)
                count += 1
    print(f"PASS 3.1.97.2: {count} instances against independent enumeration")


if __name__ == "__main__":
    verify_morphism()
    verify_factorizations()
