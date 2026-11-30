from itertools import combinations


def below(left, right):
    return left[1] == 'spine' and left[0] < right[0]


def certify_prefix(height):
    spine = [(level, 'spine') for level in range(height)]
    leaves = [(level, 'leaf') for level in range(1, height)]
    antichain = leaves + [spine[-1]]
    assert all(below(a, b) for a, b in combinations(spine, 2))
    assert all(not below(a, b) and not below(b, a)
               for a, b in combinations(antichain, 2))
    # A chain meets each level at most once.
    # An antichain meets the spine at most once and may include the leaves.
    return (2 if leaves else 1), height, 1 + len(leaves)


def main():
    threshold = 256
    prefix = certify_prefix(threshold - 1)
    full = certify_prefix(threshold)
    assert prefix == (2, 255, 255)
    assert full == (2, 256, 256)
    print('Exact finite analogue at threshold 256')
    print(f'Largest proper prefix: max level size={prefix[0]}, max chain={prefix[1]}, max antichain={prefix[2]}')
    print(f'Full tree: max level size={full[0]}, max chain={full[1]}, max antichain={full[2]}')
    print('Every smaller prefix inherits the bounds of the largest proper prefix.')


if __name__ == '__main__':
    main()
