from fractions import Fraction
from itertools import combinations


def boundary(lower, upper):
    index = {face: i for i, face in enumerate(lower)}
    matrix = [[0 for face in upper] for face in lower]
    for j, face in enumerate(upper):
        for k in range(len(face)):
            row = index[face[:k] + face[k + 1:]]
            matrix[row][j] = (-1) ** k
    return matrix


def exact_rank(matrix, mod_two):
    def scalar(x):
        return x % 2 if mod_two else Fraction(x)

    rows = [[scalar(x) for x in row] for row in matrix]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        scale = rows[r][j]
        if not mod_two:
            rows[r] = [x / scale for x in rows[r]]
        for i in range(r + 1, len(rows)):
            factor = rows[i][j]
            if factor:
                rows[i] = [scalar(x - factor * y) for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def main():
    triangles = [(1, 2, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 6),
                 (2, 3, 6), (2, 4, 5), (2, 5, 6), (3, 4, 5), (3, 4, 6)]
    edges = sorted({edge for face in triangles for edge in combinations(face, 2)})
    vertices = [(v,) for v in sorted({v for face in triangles for v in face})]
    d1 = boundary(vertices, edges)
    d2 = boundary(edges, triangles)
    assert all(sum(row[k] * d2[k][j] for k in range(len(edges))) == 0
               for row in d1 for j in range(len(triangles)))
    print(f'Identical topology input: {len(vertices)} vertices, {len(edges)} edges, {len(triangles)} faces')
    print('Integer chain condition verified: d1*d2 = 0')
    results = []
    for label, mod_two in [('Q', False), ('F2', True)]:
        r1 = exact_rank(d1, mod_two)
        r2 = exact_rank(d2, mod_two)
        dim_h1 = len(edges) - r1 - r2
        results.append((r1, r2, dim_h1))
        print(f'{label}: rank(d1)={r1}, rank(d2)={r2}, dim H1={dim_h1}; H1 vanishes: {dim_h1 == 0}')
    assert results == [(5, 10, 0), (5, 9, 1)]
    print('Both checks are exact; the omitted coefficient field changes the verdict.')
    print('This demonstrates a specification ambiguity, not acceptance by a deployed verifier.')


if __name__ == '__main__':
    main()
