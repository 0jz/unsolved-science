"""Exact certificates and direct square checks for Taneja's nested bimagic problem."""
from argparse import ArgumentParser
from itertools import combinations, product

MATRICES = {
    4: ((1, 0, 2, 0), (1, 1, 2, 2), (1, 2, 3, 1), (1, 3, 3, 2)),
    5: ((1, 0, 2, 0), (1, 1, 2, 2), (1, 2, 3, 1), (1, 3, 3, 4)),
    7: ((1, 0, 2, 0), (1, 1, 2, 2), (1, 2, 2, 6), (1, 3, 3, 6)),
    8: ((1, 0, 2, 0), (1, 1, 2, 2), (1, 2, 2, 3), (1, 3, 3, 2)),
    9: ((1, 0, 3, 0), (1, 1, 3, 3), (1, 2, 3, 7), (1, 3, 4, 1)),
    11: ((1, 0, 2, 0), (1, 1, 2, 2), (1, 2, 2, 5), (1, 3, 3, 4)),
}


def field_tables(q):
    def add(a, b):
        if q in (4, 8):
            return a ^ b
        if q == 9:
            return (a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)
        return (a + b) % q

    def multiply(a, b):
        if q == 9:
            a1, a0 = divmod(a, 3)
            b1, b0 = divmod(b, 3)
            return (a0 * b0 + 2 * a1 * b1) % 3 + 3 * ((a0 * b1 + a1 * b0) % 3)
        if q not in (4, 8):
            return a * b % q
        result = 0
        modulus = 0b111 if q == 4 else 0b1011
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return result

    values = range(q)
    return ([[add(a, b) for b in values] for a in values],
            [[multiply(a, b) for b in values] for a in values])


def check_matrix(q):
    add, mul = field_tables(q)
    neg = [row.index(0) for row in add]
    matrix = MATRICES[q]

    def transform(vector):
        result = []
        for form in matrix:
            value = 0
            for a, x in zip(form, vector):
                value = add[value][mul[a][x]]
            result.append(value)
        return tuple(result)

    assert len({transform(v) for v in product(range(q), repeat=4)}) == q**4
    for family in ([(a, b) for a, b, _, _ in matrix],
                   [(c, d) for _, _, c, d in matrix],
                   [(add[a][c], add[b][d]) for a, b, c, d in matrix],
                   [(add[a][neg[c]], add[b][neg[d]]) for a, b, c, d in matrix]):
        assert all(a for a, _ in family)
        for (a, b), (c, d) in combinations(family, 2):
            assert mul[a][d] != mul[b][c]
    assert all(add[q - 1][neg[x]] == q - 1 - x for x in range(q))
    return transform, add


def check_square(q, transform, addition):
    # The original bases are small enough that every entry and line sum
    # fits signed int64 exactly, even after squaring.
    import numpy as np

    order = q**4
    numbers = order**2
    assert order * numbers**2 < 2**63
    side = q**2
    digits = np.asarray([[transform((i % q, i // q, j % q, j // q))
                          for j in range(side)] for i in range(side)], dtype=np.uint8)
    add = np.asarray(addition)
    index = np.arange(order)
    low = index % side
    high = index // side
    square = np.ones((order, order), dtype=np.int64)
    for i in range(4):
        u = digits[low[:, None], low[None, :], i]
        v = digits[high[:, None], high[None, :], i]
        square += u.astype(np.int64) * q**i + add[u, v] * q**(i + 4)
    frequencies = np.bincount(square.ravel())
    assert frequencies.size == numbers + 1 and frequencies[0] == 0
    assert np.all(frequencies[1:] == 1)
    squared = square**2

    def sums(data, size):
        across = order // size
        blocks = data.reshape(across, size, across, size).transpose(0, 2, 1, 3)
        diagonal = np.arange(size)
        return (blocks.sum(axis=-1), blocks.sum(axis=-2),
                blocks[..., diagonal, diagonal].sum(axis=-1),
                blocks[..., diagonal, size - 1 - diagonal].sum(axis=-1))

    for level in range(1, 5):
        size = q**level
        expected_first = size * (numbers + 1) // 2
        for lines in sums(square, size):
            assert np.all(lines == expected_first)
        if level == 1:
            print(q, level, size, expected_first, '', '', '', sep=',')
            continue
        rows, columns, main, anti = sums(squared, size)
        assert np.all(rows == main[..., None]) and np.all(columns == main[..., None])
        assert np.array_equal(main, anti)
        distinct = np.unique(main)
        if level == 2:
            assert len(distinct) > 1 and np.count_nonzero(main == distinct[-1]) == 1
            assert main[0, 0] == distinct[-1]
        else:
            expected_second = size * (numbers + 1) * (2 * numbers + 1) // 6
            assert len(distinct) == 1 and distinct[0] == expected_second
        print(q, level, size, expected_first, len(distinct), distinct[0], distinct[-1], sep=',')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--direct', action='store_true', help='scan each original square using NumPy int64')
    args = parser.parse_args()
    if args.direct:
        print('base,level,block_order,first_sum,distinct_second_sums,min_second_sum,max_second_sum')
    for q in MATRICES:
        transform, addition = check_matrix(q)
        if args.direct and q in (4, 5, 7):
            check_square(q, transform, addition)
        elif not args.direct:
            print(f'Checked the F_{q} certificate.')


if __name__ == '__main__':
    main()
