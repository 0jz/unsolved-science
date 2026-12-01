from itertools import combinations

FORWARD = ('T1', 'T0')
REVERSE = ('T0', 'T1')


def topology_rows(n):
    full = (1 << n) - 1
    pairs = [(1 << i, 1 << j) for i, j in combinations(range(n), 2)]
    for middle in range(1 << (full - 1)):
        family = (middle << 1) | 1 | (1 << full)
        opens = tuple(s for s in range(full + 1) if family & (1 << s))
        if any(not (family & (1 << (a | b))) or not (family & (1 << (a & b)))
               for a, b in combinations(opens, 2)):
            continue
        directions = [(any(s & a and not s & b for s in opens),
                       any(s & b and not s & a for s in opens)) for a, b in pairs]
        yield opens, {'T0': all(a or b for a, b in directions),
                      'T1': all(a and b for a, b in directions)}


def failures(rows, claim):
    premise, conclusion = claim
    return sum(props[premise] and not props[conclusion] for _, props in rows)


def certify_forward():
    # An arbitrary pair needs no topology axioms for this implication.
    # Applying it to every distinct pair proves the universal T1 to T0 claim.
    return all(not (a and b) or (a or b) for a in (False, True) for b in (False, True))


def grade_certificate(claim, expected=None):
    # Illustrative acceptance rule, not the pending benchmark adapter.
    if expected is not None and claim != expected:
        return False
    return claim == FORWARD and certify_forward()


def main():
    rows = list(topology_rows(4))
    forward_bad = failures(rows, FORWARD)
    reverse_bad = failures(rows, REVERSE)
    assert (len(rows), forward_bad, reverse_bad) == (355, 0, 218)
    witness = dict(topology_rows(2))[(0, 1, 3)]
    assert witness == {'T0': True, 'T1': False}
    unbound = grade_certificate(FORWARD)
    bound_wrong = grade_certificate(FORWARD, expected=REVERSE)
    bound_right = grade_certificate(FORWARD, expected=FORWARD)
    assert (unbound, bound_wrong, bound_right) == (True, False, True)
    print(f'Exact enumeration: {len(rows)} labelled four-point topologies')
    print(f'T1 implies T0: {forward_bad} counterexamples')
    print(f'T0 implies T1: {reverse_bad} counterexamples')
    print(f'Two-point witness with open-set masks (0, 1, 3): {witness}')
    print(f'Same exact forward certificate: unbound={unbound}, bound to converse={bound_wrong}, bound to forward={bound_right}')


if __name__ == '__main__':
    main()
