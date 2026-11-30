from itertools import product

agents = 'ABC'
segments = range(6)
masses = {'A': [2] * 6, 'B': [1, 3] * 3, 'C': [3, 1] * 3}

def value(agent, bundle):
    return sum(masses[agent][k] for k in bundle)

def assess(bundles):
    allocated = set().union(*bundles.values())
    own = {i: value(i, bundles[i]) for i in agents}
    envy_free = all(own[i] >= value(i, bundles[j]) for i in agents for j in agents)
    allocated_prop = all(3 * own[i] >= value(i, allocated) for i in agents)
    whole_prop = all(3 * own[i] >= value(i, segments) for i in agents)
    return envy_free, allocated_prop, whole_prop

partial = {'A': {0}, 'B': {1}, 'C': {2}}
complete = {'A': {0, 3}, 'B': {1, 5}, 'C': {2, 4}}
assert assess(partial) == (True, True, False)
assert assess({i: set() for i in agents}) == (True, True, False)
assert assess(complete) == (True, True, True)
assert [3 * value(i, partial[i]) - value(i, segments) for i in agents] == [-6, -3, -3]

single_segment_cases = 0
false_positives = 0
for owners in product('ABCD', repeat=6):
    # D denotes disposal.
    bundles = {i: {k for k in segments if owners[k] == i} for i in agents}
    envy_free, allocated_prop, whole_prop = assess(bundles)
    if envy_free:
        assert allocated_prop
    if all(len(bundles[i]) == 1 for i in agents):
        single_segment_cases += 1
        assert not whole_prop
        if envy_free and allocated_prop:
            false_positives += 1
assert (single_segment_cases, false_positives) == (120, 48)
