def incidence(net):
    return tuple(tuple(produced - consumed for consumed, produced in zip(pre, post, strict=True)) for pre, post in net)


def state_equation_holds(net, initial, target, counts):
    if len(counts) != len(net) or any(count < 0 for count in counts):
        return False
    columns = incidence(net)
    return all(initial[i] + sum(count * column[i] for count, column in zip(counts, columns, strict=True)) == target[i] for i in range(len(initial)))


def reachable_markings(net, initial):
    seen = {initial}
    pending = [initial]
    while pending:
        marking = pending.pop()
        for pre, post in net:
            if all(tokens >= required for tokens, required in zip(marking, pre, strict=True)):
                successor = tuple(tokens - required + produced for tokens, required, produced in zip(marking, pre, post, strict=True))
                if successor not in seen:
                    seen.add(successor)
                    pending.append(successor)
    return seen


def main():
    # Places are A, I, B, C. The second net requires C for I to become B.
    first = ((1, 0, 0, 0), (0, 1, 0, 0))
    plain = (first, ((0, 1, 0, 0), (0, 0, 1, 0)))
    gated = (first, ((0, 1, 0, 1), (0, 0, 1, 1)))
    initial = (1, 0, 0, 0)
    intermediate = (0, 1, 0, 0)
    target = (0, 0, 1, 0)
    counts = (1, 1)

    # Each transition preserves total tokens, so both searches are finite.
    assert all(sum(pre) == sum(post) for net in (plain, gated) for pre, post in net)
    assert incidence(plain) == incidence(gated)
    assert state_equation_holds(plain, initial, target, counts)
    assert state_equation_holds(gated, initial, target, counts)
    plain_seen = reachable_markings(plain, initial)
    gated_seen = reachable_markings(gated, initial)
    assert plain_seen == {initial, intermediate, target}
    assert gated_seen == {initial, intermediate}

    print(f'Identical incidence columns: {incidence(plain)}')
    print(f'Exact state equation accepts firing counts {counts} for both nets')
    for label, seen in (('plain', plain_seen), ('gated', gated_seen)):
        print(f'{label}: {len(seen)} reachable markings, target reachable = {target in seen}')


if __name__ == '__main__':
    main()
