def compact_trace(mask, m):
    # Bit m denotes infinity. Bits below it denote the first m integers.
    # An open set containing infinity is extended by the entire tail.
    def is_open_member(point):
        if point is None:
            return bool(mask & (1 << m))
        if point >= m:
            return bool(mask & (1 << m))
        return bool(mask & (1 << point))

    result = sum((1 << k) for k in range(m) if is_open_member(k))
    if is_open_member(None):
        assert is_open_member(m) and is_open_member(10 * m + 1)
        result |= 1 << m
    return result


def discrete_cover_member(index, point):
    # Increasing finite open sets in the infinite discrete topology.
    return point is None or point < index


def compact_subcover_member(tail_start, point):
    # One open tail containing infinity, plus one singleton per earlier integer.
    in_tail = point is None or point >= tail_start
    in_prefix_singletons = point is not None and 0 <= point < tail_start
    return in_tail or in_prefix_singletons


def main():
    total = 0
    for m in (1, 2, 4, 8, 12):
        discrete = set(range(1 << (m + 1)))
        compact = {compact_trace(mask, m) for mask in discrete}
        assert compact == discrete
        total += len(discrete)
        print(f'{m + 1} points: {len(discrete)} exact open-set masks in each trace; symmetric difference = {len(discrete ^ compact)}')

    for largest_index in (1, 10, 1000, 1000000):
        # The sets are nested, so this also witnesses failure for any finite
        # subfamily whose largest index is largest_index.
        assert not discrete_cover_member(largest_index, largest_index)
        assert discrete_cover_member(largest_index + 1, largest_index)
        assert all(compact_subcover_member(largest_index, p) for p in (None, 0, largest_index - 1, largest_index, largest_index + 1))
        print(f'Discrete cover through index {largest_index} misses integer {largest_index}; compact tail plus prefix needs at most {largest_index + 1} sets in this example')

    print(f'Checked {total} exact trace masks with zero differences')
    print('All finite traces coincide: extend any subset containing infinity by adding the integers outside the finite sample')
    print('Global compactness differs: the discrete prefix cover has no finite subcover; any cover of the compact space has a set containing infinity and missing only finitely many points')
    print('This tests certificate sufficiency under the published criteria, not acceptance by an implemented verifier')


if __name__ == '__main__':
    main()
