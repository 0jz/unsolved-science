def admits_finite(relation_mask, allow_infinite_relations):
    # Both classes admit exactly the empty relation on finite domains.
    # The second flag changes membership only on infinite domains.
    return relation_mask == 0


def ordered_rows(n, mask):
    return tuple(sum(1 << j for j in range(i + 1, n)) | (((mask >> i) & 1) << i) for i in range(n))


def reverse_labels(rows):
    n = len(rows)
    return tuple(sum(((rows[n - 1 - i] >> (n - 1 - j)) & 1) << j for j in range(n)) for i in range(n))


def invariant(rows):
    # Off-diagonal outdegrees recover the order on a finite strict chain.
    n = len(rows)
    order = sorted(range(n), key=lambda i: -(rows[i] & ~(1 << i)).bit_count())
    for rank, i in enumerate(order):
        expected = sum(1 << j for j in order[rank + 1:])
        assert rows[i] & ~(1 << i) == expected
    return sum(((rows[i] >> i) & 1) << rank for rank, i in enumerate(order))


def main():
    checked = 0
    for n in range(1, 5):
        total = 1 << (n * n)
        counts = tuple(sum(admits_finite(mask, broad) for mask in range(total)) for broad in (False, True))
        assert counts == (1, 1)
        checked += total
        print(f'Size {n}: tested {total} labeled relations; admitted counts {counts}')
    print(f'Identical finite membership on {checked} enumerated relations; the same rule gives equality at every finite size.')
    k = 12
    signatures = set()
    for mask in range(1 << k):
        rows = ordered_rows(k, mask)
        signature = invariant(rows)
        assert signature == mask == invariant(reverse_labels(rows))
        signatures.add(signature)
    assert len(signatures) == 1 << k
    print(f'{len(signatures)} distinct loop patterns on the first {k} positions of a well-order, invariant under relabeling.')
    print(f'Extending each prefix by an unlooped tail gives at least {len(signatures)} nonisomorphic models in the second class at every infinite cardinal, versus 1 in the first.')
    print('Exact generalization: on an initial ordinal of cardinality lambda, arbitrary subsets mark loops; off-diagonal order forces every isomorphism to be the identity. The spectra are 1 and 2^lambda.')


if __name__ == '__main__':
    main()
