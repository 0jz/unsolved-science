"""Exact certificate for a finite 2-Ramsey set for the unit square in R4."""
from collections import defaultdict
from itertools import combinations, permutations, product


def signed_orbit(coords, even_only=False):
    """Return orbits of doubled coordinates, with entries in Z[phi]."""
    for order in permutations(range(4)):
        inversions = sum(i > j for i, j in combinations(order, 2))
        if even_only and inversions % 2:
            continue
        for signs in product((-1, 1), repeat=4):
            yield tuple(
                tuple(sign * x for x in coords[i])
                for i, sign in zip(order, signs)
            )


def points():
    zero, one, two, phi, inverse_phi = (0, 0), (1, 0), (2, 0), (0, 1), (-1, 1)
    return sorted({
        p for orbit in (
            signed_orbit((two, zero, zero, zero)),
            signed_orbit((one, one, one, one)),
            signed_orbit((zero, one, phi, inverse_phi), even_only=True),
        )
        for p in orbit if p[0][1] == 0
    })


def square_distance(p, q):
    """Return the coefficients of the squared distance of doubled points."""
    constant = coefficient = 0
    for (a, b), (c, d) in zip(p, q):
        x, y = a - c, b - d
        constant += x*x + y*y
        coefficient += 2*x*y + y*y
    return constant, coefficient


def squares(vertices):
    diagonals = defaultdict(list)
    squared = {}
    for i, j in combinations(range(len(vertices)), 2):
        p, q = vertices[i], vertices[j]
        squared[i, j] = square_distance(p, q)
        if squared[i, j] == (8, 0):
            twice_center = tuple((a+c, b+d) for (a,b), (c,d) in zip(p,q))
            diagonals[twice_center].append((i, j))
    # Diagonals of a unit square have a common midpoint and length sqrt(2).
    # The distance test checks all four sides, including the right angles
    # implicit in the equal diagonals of this parallelogram.
    return sorted({
        tuple(sorted((i, j, k, l)))
        for pairs in diagonals.values()
        for (i, j), (k, l) in combinations(pairs, 2)
        if all(
            squared[tuple(sorted((a, b)))] == (4, 0)
            for a, b in product((i,j), (k,l))
        )
    })


def search(num_vertices, edges):
    """Return whether a valid coloring exists and the number of visited nodes."""
    masks = tuple(sum(1 << i for i in e) for e in edges)
    visits = 0

    def visit(colors, pending):
        nonlocal visits
        visits += 1
        while True:
            previous = colors[:]
            for color in (0, 1):
                remaining = []
                for clause in pending[color]:
                    if clause & colors[color]:
                        continue
                    options = clause & ~colors[1 - color]
                    if not options:
                        return False
                    if options.bit_count() == 1:
                        colors[color] |= options
                    else:
                        remaining.append(options)
                pending[color] = remaining
            if colors == previous:
                break
        if not pending[0] and not pending[1]:
            return True

        scores = [[0]*num_vertices for _ in range(2)]
        for color, clauses in enumerate(pending):
            for clause in clauses:
                weight = 1 << (6 - clause.bit_count())
                while clause:
                    bit = clause & -clause
                    scores[color][bit.bit_length() - 1] += weight
                    clause ^= bit
        chosen = max(
            range(num_vertices),
            key=lambda i: scores[0][i]*scores[1][i] + max(scores[0][i], scores[1][i]),
        )
        bit = 1 << chosen
        assert not (bit & (colors[0] | colors[1]))
        return any(
            visit(
                [colors[0] | bit, colors[1]] if color == 0 else [colors[0], colors[1] | bit],
                pending[:],
            )
            for color in (0, 1)
        )

    feasible = visit([1, 0], [masks, masks])
    return feasible, visits


def main():
    vertices = points()
    assert len(vertices) == 72
    assert all(square_distance(p, ((0, 0),)*4) == (4, 0) for p in vertices)
    edges = squares(vertices)
    assert len(edges) == 480
    feasible, visits = search(len(vertices), edges)
    assert not feasible
    print(f"{len(vertices)} vertices, {len(edges)} unit squares")
    print(f"No nonmonochromatic 2-coloring ({visits} branches including the root).")


if __name__ == "__main__":
    main()
