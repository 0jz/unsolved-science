from collections import deque
from itertools import product

# a.(b.0 + c.0) and a.b.0 + a.c.0, both rooted at state 0.
p = ({'a': (1,)}, {'b': (2,), 'c': (2,)}, {})
q = ({'a': (1, 2)}, {'b': (3,)}, {'c': (3,)}, {})
alphabet = sorted({label for graph in (p, q) for row in graph for label in row})


def step(graph, states, label):
    return frozenset(t for s in states for t in graph[s].get(label, ()))


# Exhaust the reachable product of determinized state sets. A nonempty
# set accepts a prefix trace; a set containing a deadlock accepts a
# completed trace. The empty set is the rejecting sink.
root = (frozenset({0}), frozenset({0}))
seen = {root}
queue = deque([root])
prefix_mismatches = 0
completed_mismatches = 0
while queue:
    left, right = queue.popleft()
    prefix_mismatches += bool(left) != bool(right)
    completed_mismatches += any(not p[s] for s in left) != any(not q[t] for t in right)
    for label in alphabet:
        pair = (step(p, left, label), step(q, right, label))
        if pair not in seen:
            seen.add(pair)
            queue.append(pair)


# Compute the greatest strong bisimulation by exact fixed-point deletion.
def matches(i, j, relation):
    for label in alphabet:
        left = p[i].get(label, ())
        right = q[j].get(label, ())
        if any(not any((s, t) in relation for t in right) for s in left):
            return False
        if any(not any((s, t) in relation for s in left) for t in right):
            return False
    return True


relation = set(product(range(len(p)), range(len(q))))
while True:
    refined = {(i, j) for i, j in relation if matches(i, j, relation)}
    if refined == relation:
        break
    relation = refined


def modal_witness(graph):
    # After some a transition, both b and c are enabled at the same state.
    return any('b' in graph[s] and 'c' in graph[s] for s in graph[0]['a'])


bisimilar = (0, 0) in relation
assert len(seen) == 4
assert prefix_mismatches == completed_mismatches == 0
assert not bisimilar and modal_witness(p) and not modal_witness(q)
print(f'Reachable determinized product states: {len(seen)}')
print(f'Acceptance mismatches over all finite words: prefix={prefix_mismatches}, completed={completed_mismatches}')
print(f'Initial states strongly bisimilar: {bisimilar}')
print(f'Modal witness <a>(<b>true and <c>true): P={modal_witness(p)}, Q={modal_witness(q)}')
