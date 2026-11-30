"""Check the recorded face cycles and the odd sign-cycle certificate."""

from collections import Counter
from itertools import combinations, product

FACES = (
    "ABCD", "BAF", "DCH", "ADHE", "CBFG", "EHO", "GFO", "FAEO", "HCGO"
)
POLAR_QUADS = {
    "A": (0, 1, 7, 3),
    "F": (1, 7, 6, 4),
    "O": (7, 6, 8, 5),
    "H": (2, 8, 5, 3),
    "C": (0, 2, 8, 4),
}
SELECTED_COLS = (0, 1, 6, 5, 2)


def main():
    vertices = set("ABCDEFGHO")
    assert set().union(*map(set, FACES)) == vertices
    directed_edges = Counter(
        (u, v)
        for face in FACES
        for u, v in zip(face, face[1:] + face[:1])
    )
    assert len(directed_edges) == 32
    assert all(n == directed_edges[v, u] == 1 for (u, v), n in directed_edges.items())
    assert Counter(map(len, FACES)) == {3: 4, 4: 5}
    incidence = {v: {i for i, face in enumerate(FACES) if v in face} for v in vertices}
    assert set(POLAR_QUADS) == {v for v in vertices if len(incidence[v]) == 4}
    for vertex, polar_face in POLAR_QUADS.items():
        assert set(polar_face) == incidence[vertex]
        for i, j in combinations(range(4), 2):
            common = set(FACES[polar_face[i]]) & set(FACES[polar_face[j]])
            edge = len(common) == 2 and tuple(common) in directed_edges
            assert edge == ((j - i) % 2 == 1)

    signs = [
        [(-1) ** row.index(col) if col in row else 0 for col in SELECTED_COLS]
        for row in POLAR_QUADS.values()
    ]
    assert all(sum(value != 0 for value in column) == 2 for column in zip(*signs))
    for multipliers in product((-1, 0, 1), repeat=5):
        if not any(multipliers):
            continue
        columns = [
            {sign * mult for sign, mult in zip(column, multipliers)} - {0}
            for column in zip(*signs)
        ]
        # A zero column sum can only use terms of both signs or all zero terms.
        assert any(len(column) == 1 for column in columns)
    print("9 primal vertices, 16 primal edges, 9 primal faces")
    print("5 quadrilateral polar facets with verified cyclic incidences")
    print("All nonzero row multiplier sign patterns are excluded")


if __name__ == "__main__":
    main()
