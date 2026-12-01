from itertools import combinations


def claimed_bound(clique_number):
    return max(5, clique_number)


def check_finite_certificate():
    checked = 0
    for order in range(7):
        pairs = list(combinations(range(order), 2))
        full_mask = (1 << len(pairs)) - 1
        for mask in range(full_mask + 1):
            colors = list(range(order))
            missing = full_mask ^ mask
            if missing:
                first_missing = (missing & -missing).bit_length() - 1
                u, v = pairs[first_missing]
                colors[v] = colors[u]
                bound_floor = claimed_bound(0)
            else:
                bound_floor = claimed_bound(order)
            assert len(set(colors)) <= bound_floor
            assert all(
                colors[u] != colors[v]
                for bit, (u, v) in enumerate(pairs)
                if mask & (1 << bit)
            )
            checked += 1
    return checked


def adjacent(u, v):
    return u != v and (u // 3 - v // 3) % 5 in (0, 1, 4)


def is_clique(vertices):
    return all(adjacent(u, v) for u, v in combinations(vertices, 2))


def is_independent(vertices):
    return all(not adjacent(u, v) for u, v in combinations(vertices, 2))


def check_counterexample():
    vertices = range(15)
    for center in vertices:
        neighbors = [v for v in vertices if adjacent(center, v)]
        assert not any(is_independent(triple) for triple in combinations(neighbors, 3))

    assert is_clique(range(6))
    assert not any(is_clique(group) for group in combinations(vertices, 7))
    clique_number = 6

    assert is_independent((0, 6))
    assert not any(is_independent(group) for group in combinations(vertices, 3))
    independence_number = 2
    chromatic_lower_bound = (len(vertices) + independence_number - 1) // independence_number

    color_classes = [(3 * part, 3 * ((part + 2) % 5) + 1) for part in range(5)]
    color_classes.extend([(2, 8), (5, 11), (14,)])
    assert sorted(v for group in color_classes for v in group) == list(vertices)
    assert all(is_independent(group) for group in color_classes)
    assert len(color_classes) == chromatic_lower_bound == 8

    bound = claimed_bound(clique_number)
    assert bound == 6 < chromatic_lower_bound
    print(f'Counterexample: order={len(vertices)}, induced claws=0, clique number={clique_number}, chromatic number={chromatic_lower_bound}, claimed bound={bound}')


if __name__ == '__main__':
    checked = check_finite_certificate()
    assert checked == 33868
    print(f'Exact cutoff check: all {checked} labeled simple graphs through order 6 satisfy the claimed bound')
    check_counterexample()
