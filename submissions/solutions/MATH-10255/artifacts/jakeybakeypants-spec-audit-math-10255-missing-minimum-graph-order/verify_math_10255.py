from itertools import combinations, permutations


VERTICES = (1, 2, 3)
TARGET_EDGES = {(1, 2), (1, 3)}


def represented_edges(word):
    edges = set()
    for left, right in combinations(VERTICES, 2):
        projection = tuple(letter for letter in word if letter in (left, right))
        if all(a != b for a, b in zip(projection, projection[1:])):
            edges.add((left, right))
    return edges


def main():
    bound = len(VERTICES) // 2
    one_copy_words = list(permutations(VERTICES))
    matches = sum(represented_edges(word) == TARGET_EDGES for word in one_copy_words)
    witness = (1, 2, 3, 1, 3, 2)
    assert bound == 1
    assert len(one_copy_words) == 6 and matches == 0
    assert all(witness.count(vertex) == 2 for vertex in VERTICES)
    assert represented_edges(witness) == TARGET_EDGES
    print(f'n={len(VERTICES)}, floor(n/2)={bound}')
    print(f'1-uniform words representing the three-vertex path: {matches}/{len(one_copy_words)}')
    print('2-uniform witness:', ''.join(map(str, witness)))
    print('Witness edges:', sorted(represented_edges(witness)))
    print(f'Exact representation number: 2 > {bound}')


if __name__ == '__main__':
    main()
