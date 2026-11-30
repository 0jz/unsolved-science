from itertools import combinations


def closed_neighborhoods(vertices, adjacent):
    return [
        sum(1 << j for j, other in enumerate(vertices) if i == j or adjacent(vertex, other))
        for i, vertex in enumerate(vertices)
    ]


def dominates(neighborhoods, chosen):
    covered = 0
    for vertex in chosen:
        covered |= neighborhoods[vertex]
    return covered == (1 << len(neighborhoods)) - 1


def domination_number(neighborhoods):
    vertices = range(len(neighborhoods))
    for size in range(len(neighborhoods) + 1):
        if any(dominates(neighborhoods, chosen) for chosen in combinations(vertices, size)):
            return size
    raise AssertionError('The full vertex set must dominate')


def rook_adjacent(left, right):
    return left[0] == right[0] or left[1] == right[1]


def main():
    print('n | factor gamma product | exact product gamma | upper bound via full vertex set | gap')
    for n in range(2, 6):
        factor = closed_neighborhoods(list(range(n)), lambda u, v: u != v)
        vertices = [(row, col) for row in range(n) for col in range(n)]
        rook = closed_neighborhoods(vertices, rook_adjacent)
        threshold = domination_number(factor) ** 2
        exact = domination_number(rook)
        assert threshold == 1 and exact == n
        assert dominates(rook, range(len(vertices)))
        assert not dominates(rook, (0,))
        assert exact > threshold
        print(f'{n} | {threshold} | {exact} | {len(vertices)} | {exact - threshold}')
    print('The strict gaps refute the reversed inequality on every tested pair.')


if __name__ == '__main__':
    main()
