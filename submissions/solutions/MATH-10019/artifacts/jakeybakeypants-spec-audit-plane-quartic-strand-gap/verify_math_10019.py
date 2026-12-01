from fractions import Fraction
from itertools import combinations


def basis(p, q):
    if p < 0 or p > 3 or q < 0:
        return []
    return [(w, (a, b, q - a - b))
            for w in combinations(range(3), p)
            for a in range(min(3, q) + 1)
            for b in range(q - a + 1)]


def multiply(monomial, variable):
    exp = list(monomial)
    exp[variable] += 1
    if exp[0] < 4:
        return [(1, tuple(exp))]
    # Reduce x^4 using x^4 + y^4 + z^4 = 0.
    _, b, c = exp
    return [(-1, (0, b + 4, c)), (-1, (0, b, c + 4))]


def rank(matrix, width):
    rows = [[Fraction(x) for x in row] for row in matrix]
    r = 0
    for col in range(width):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][col]:
                factor = rows[i][col] / rows[r][col]
                for j in range(col, width):
                    rows[i][j] -= factor * rows[r][j]
        r += 1
        if r == len(rows):
            break
    return r


def differential_rank(p, q):
    source = basis(p, q)
    target = {key: i for i, key in enumerate(basis(p - 1, q + 1))}
    matrix = [[0] * len(source) for _ in target]
    for j, (wedge, monomial) in enumerate(source):
        for k, variable in enumerate(wedge):
            larger_degree = wedge[:k] + wedge[k + 1:]
            for coefficient, product in multiply(monomial, variable):
                i = target[larger_degree, product]
                matrix[i][j] += (-1)**k * coefficient
    return rank(matrix, len(source))


def koszul_dimension(p, q):
    return len(basis(p, q)) - differential_rank(p, q) - differential_rank(p + 1, q - 1)


def main():
    # The partials 4x^3, 4y^3, 4z^3 have no common projective zero in char 0.
    # Adjunction gives K_C = O_C(1), so this is a non-hyperelliptic canonical curve.
    genus = len(basis(0, 1))
    # No eligible Clifford divisor: replace it by its residual if necessary
    # to get degree <= g - 1 = 2, impossible for a pencil on this curve.
    clifford_index = 1  # Standard convention for a smooth plane quartic.
    quadratic = [koszul_dimension(p, 2) for p in range(genus + 1)]
    cubic_relation = koszul_dimension(1, 3)
    assert genus == 3 and quadratic == [0, 0, 0, 0] and cubic_relation == 1
    print('Smooth canonical Fermat quartic over characteristic zero: genus', genus)
    print('Conventional Clifford index:', clifford_index)
    print('Exact dimensions of K_{p,2}, p=0..3:', quadratic)
    print('Exact dimension of K_{1,3}:', cubic_relation)
    print('The first nonzero quadratic-strand index does not exist; the nonlinear relation occurs at homological index 1 in the cubic strand.')


if __name__ == '__main__':
    main()
