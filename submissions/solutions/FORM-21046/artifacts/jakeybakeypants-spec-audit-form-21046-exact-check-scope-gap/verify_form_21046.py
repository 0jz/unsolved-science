from itertools import combinations
from math import comb


def candidate(x, cutoff):
    return x - comb(x, cutoff)


def check(cutoff):
    inputs = range(cutoff)
    identity_values = tuple(inputs)
    candidate_values = tuple(candidate(x, cutoff) for x in inputs)
    assert candidate_values == identity_values
    pairs = 0
    for i, j in combinations(inputs, 2):
        assert candidate_values[j] - candidate_values[i] == j - i
        pairs += 1
    left = cutoff - 1
    right = cutoff
    image = candidate(left, cutoff)
    assert left != right and image == candidate(right, cutoff)
    print(f'Cutoff {cutoff}: {cutoff} exact image matches and {pairs} exact pairwise distance matches')
    print(f'Global injectivity fails: f({left}) = f({right}) = {image}')


if __name__ == '__main__':
    for cutoff in (8, 32, 128):
        check(cutoff)
