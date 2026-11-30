#!/usr/bin/env python3
"""Exhaustive finite-instance checks for the argument in SOLUTION.md.

Independently simulates telephone calls with sets and bit masks, computes
private views, and verifies each edge in the representative construction.
No third-party dependencies.
"""

from collections import defaultdict
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def union_step(state, call):
    a, b = call
    merged = state[a] | state[b]
    return tuple(merged if i in call else state[i] for i in range(len(state)))


def carrier_step(masks, call):
    """Compute the next state independently by propagating each secret."""
    a, b = call
    n = len(masks)
    result = [0] * n
    for secret in range(n):
        bit = 1 << secret
        carriers = {i for i in range(n) if masks[i] & bit}
        if a in carriers or b in carriers:
            carriers.update(call)
        for holder in carriers:
            result[holder] |= bit
    return tuple(result)


def encode(state):
    return tuple(sum(1 << j for j in row) for row in state)


def trace(n, history):
    """Return (call, pre-state, post-state) for each call."""
    state = tuple(frozenset({i}) for i in range(n))
    masks = tuple(1 << i for i in range(n))
    events = []
    for call in history:
        a, b = call
        require(0 <= a < n and 0 <= b < n and a != b, "invalid call")
        after = union_step(state, call)
        masks = carrier_step(masks, call)
        require(encode(after) == masks, "transition engines disagree")
        require(all(old <= new for old, new in zip(state, after)), "lost secret")
        events.append((call, state, after))
        state = after
    bound = n * (n - 1)
    require(sum(s != t for _, s, t in events) <= bound, "too many productive calls")
    return tuple(events)


def transition_suite(n):
    calls = tuple(permutations(range(n), 2))
    rows = tuple(frozenset(j for j in range(n) if mask & (1 << j))
                 for mask in range(2 ** n))
    allowed = (tuple(row for row in rows if a in row) for a in range(n))
    states = 0
    for state in product(*allowed):
        states += 1
        masks = encode(state)
        for call in calls:
            next_state = union_step(state, call)
            require(encode(next_state) == carrier_step(masks, call),
                    "transition engines disagree on a valid situation")
            require(all(s <= t for s, t in zip(state, next_state)), "lost secret")
            require(union_step(next_state, call) == next_state, "call is not idempotent")
    print(f"PASS complete transition table: n={n}, situations={states}, "
          f"transitions={states * len(calls)}")


def view(events, agent):
    return tuple((call, after[agent]) for call, _, after in events if agent in call)


def transcript(events, pair):
    a, b = pair
    return tuple((call, after[a]) for call, _, after in events if a in call and b in call)


def invisible_edge(n, before, after, agent):
    require(view(trace(n, before), agent) == view(trace(n, after), agent),
            ("invalid indistinguishability edge", before, after, agent))


def delete_stationary(n, history, observers, keep):
    """Delete stationary calls selected by keep, assigning each to an observer."""
    original = trace(n, history)
    batches = {a: set() for a in observers}
    for index, (call, before, after) in enumerate(original):
        if before != after or keep(call):
            continue
        observer = next(a for a in observers if a not in call)
        batches[observer].add(index)
    remaining = set(range(len(history)))
    steps = 0
    for agent, batch in batches.items():
        if not batch:
            continue
        before = tuple(history[i] for i in sorted(remaining))
        remaining -= batch
        after = tuple(history[i] for i in sorted(remaining))
        invisible_edge(n, before, after, agent)
        require(trace(n, after) == tuple(original[i] for i in sorted(remaining)),
                "deleting stationary calls changed a retained transition")
        steps += 1
    return tuple(history[i] for i in sorted(remaining)), steps


def representative(n, history, pair):
    a, b = pair

    def mutual(call):
        return a in call and b in call

    original = transcript(trace(n, history), pair)
    current, steps = delete_stationary(n, history, pair, mutual)
    reduced_events = trace(n, current)
    runs = []
    spine = []
    for index, (call, before, after) in enumerate(reduced_events):
        if not mutual(call):
            spine.append(call)
        elif not runs or runs[-1][0] != after[a]:
            require(not runs or runs[-1][0] < after[a], "annotation did not increase")
            runs.append((after[a], [index], []))
            spine.append(call)
        else:
            require(before == after, "repeated mutual observation changed the state")
            runs[-1][1].append(index)
            runs[-1][2].append(call)

    # Construct inflation independently of the swaps. Align the kept mutual
    # calls with the runs by mutual ordinal, preserving directed call labels.
    inflated = []
    next_run = iter(runs)
    for call in spine:
        inflated.append(call)
        if mutual(call):
            _, _, repeats = next(next_run)
            inflated.extend(repeats)

    moved = list(current)
    for observation, locations, _ in runs:
        first, last = locations[0], locations[-1]
        for index in range(last - 1, first, -1):
            call = moved[index]
            if mutual(call):
                continue
            stop = index + 1
            while stop <= last and mutual(moved[stop]):
                stop += 1
            if stop == index + 1:
                continue
            before = tuple(moved)
            moved[index:stop] = moved[index + 1:stop] + [call]
            after = tuple(moved)
            invisible_edge(n, before, after, next(i for i in pair if i not in call))
            local = trace(n, after)[index:stop]
            require(all(s[a] == t[a] == s[b] == t[b] == observation
                        for _, s, t in local), "moved call crossed a change in holdings")
            steps += 1

    bound = n * (n - 1)
    require(tuple(moved) == tuple(inflated), "swap result differs from inflation")
    require(transcript(trace(n, tuple(moved)), pair) == original, "transcript changed")
    require(len(spine) <= 2 * bound and steps <= bound + 2, "bound violated")
    return tuple(moved), tuple(spine), steps, original


class Components:
    def __init__(self, vertices):
        self.parent = {v: v for v in vertices}

    def root(self, v):
        while v != self.parent[v]:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def join(self, v, w):
        self.parent[self.root(v)] = self.root(w)


def pair_suite(n, histories):
    events = {h: trace(n, h) for h in histories}
    bound = n * (n - 1)
    radius = bound + 2
    count_bound = sum(bound ** k for k in range(2 * bound + 1))
    distance_bound = (2 * radius + 1) * (count_bound - 1) + 2 * radius
    pairs = tuple(combinations(range(n), 2))
    maximum_moves = 0
    for pair in pairs:
        reps = {}
        invert = {}
        counts = defaultdict(set)
        full = Components(events)
        view_edges = []
        for h, e in events.items():
            r, spine, moves, record = representative(n, h, pair)
            require(r in events, "suite excludes a representative")
            require(invert.setdefault((record, spine), r) == r, "inflation is ambiguous")
            counts[record].add(r)
            reps[h] = r
            maximum_moves = max(maximum_moves, moves)
        for agent in pair:
            anchor = {}
            for h, e in events.items():
                label = view(e, agent)
                v = anchor.setdefault(label, h)
                if h != v:
                    require(transcript(e, pair) == transcript(events[v], pair),
                            "view did not determine mutual transcript")
                    full.join(h, v)
                    view_edges.append((h, v))
        quotient = Components(set(reps.values()))
        for u, v in view_edges:
            quotient.join(reps[u], reps[v])
        q_to_h = {}
        h_to_q = {}
        for h, r in reps.items():
            hc, qc = full.root(h), quotient.root(r)
            require(full.root(r) == hc, "representative is outside the component")
            require(q_to_h.setdefault(qc, hc) == hc and h_to_q.setdefault(hc, qc) == qc,
                    "quotient changed connectivity")
        for vertices in counts.values():
            require(len(vertices) <= count_bound, "representative count exceeded")
            require((2 * radius + 1) * (len(vertices) - 1) + 2 * radius <= distance_bound,
                    "lifted path exceeded the uniform bound")
    print(f"PASS pair quotient, transitions and compression: n={n}, "
          f"histories={len(events)}, pairs={len(pairs)}, max compression edges={maximum_moves}")


def triple_suite(n, histories):
    triples = tuple(combinations(range(n), 3))
    for history in histories:
        for agents in triples:
            short, steps = delete_stationary(n, history, agents, lambda _: False)
            for k in range(len(short), 0, -1):
                hidden = next(a for a in agents if a not in short[k - 1])
                invisible_edge(n, short[:k], short[:k - 1], hidden)
            require(len(short) + steps <= n * (n - 1) + 3, "triple bound exceeded")
    print(f"PASS paths to the empty history: n={n}, histories={len(histories)}, "
          f"triples={len(triples)}")


def all_histories(n, depth):
    calls = tuple(permutations(range(n), 2))
    return tuple(h for k in range(depth + 1) for h in product(calls, repeat=k))


def padded_suite():
    pair = (0, 1)
    ab, ba = (0, 1), (1, 0)
    # All binary orientation patterns up to length seven, with each possible
    # placement of one nonmutual call among the repetitions. Include cases in
    # which that call raises one mutual participant's holdings.
    for k in range(1, 8):
        for common_word in product((ab, ba), repeat=k):
            for position in range(k + 1):
                for other in ((0, 2), (2, 0), (1, 2), (2, 1)):
                    h = common_word[:position] + (other,) + common_word[position:]
                    representative(3, h, pair)
    print("PASS mixed-direction repeated mutual calls: 7,168 histories, n=3")


if __name__ == "__main__":
    for size, depth in ((3, 5), (4, 4)):
        transition_suite(size)
        suite = all_histories(size, depth)
        pair_suite(size, suite)
        triple_suite(size, suite)
    padded_suite()
