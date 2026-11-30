#!/usr/bin/env python3
"""Exact checks for arXiv:2406.00790v3, Problem 1. Standard library only."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd


def orders(gens, bound):
    """ord(s), with -1 encoding gaps."""
    result = [-1] * (bound + 1)
    result[0] = 0
    for s in range(1, bound + 1):
        result[s] = max(
            (result[s - g] + 1 for g in gens if s >= g and result[s - g] >= 0),
            default=-1,
        )
    return result


def lengths(gens, bound):
    """Enumerate attainable lengths by successively allowing each generator."""
    result = [set() for _ in range(bound + 1)]
    result[0].add(0)
    for g in gens:
        for s in range(g, bound + 1):
            result[s].update(j + 1 for j in result[s - g])
    return result


def factorizations(gens, s):
    if not gens:
        if s == 0:
            yield ()
        return
    g, *tail = gens
    for a in range(s // g + 1):
        for rest in factorizations(tail, s - a * g):
            yield (a, *rest)


def faces(n):
    return [face for i in range(n + 1) for face in combinations(range(n), i)]


def weight(gens, face):
    return sum(gens[i] for i in face)


def signed_facets(face):
    for position, vertex in enumerate(face):
        yield vertex, face[:position] + face[position + 1:], (-1)**position


def cone_faces(gens, all_faces, fiber_lengths, s, j):
    """Squarefree divisor complex in the affine semigroup, apex last."""
    result = []
    apex = len(gens)
    for face in all_faces:
        residual = s - weight((*gens, 0), face)
        lower = j - sum(vertex != apex for vertex in face) + (apex in face)
        if residual >= 0 and any(d >= lower for d in fiber_lengths[residual]):
            result.append(face)
    return result


def koszul_strands(gens, bound):
    """Build Koszul matrices from the t-exponent action on gr(k[[S]])."""
    ordinary_faces = faces(len(gens))
    order = orders(gens, bound)
    strands = defaultdict(list)
    for face in ordinary_faces:
        shift = weight(gens, face)
        for exponent in range(bound + 1 - shift):
            if order[exponent] >= 0:
                strands[exponent + shift, order[exponent] + len(face)].append(face)

    def differential(s, source):
        exponent = s - weight(gens, source)
        for vertex, target, sign in signed_facets(source):
            if order[exponent + gens[vertex]] == order[exponent] + 1:
                yield target, sign

    return strands, differential


def rank(matrix, characteristic):
    if characteristic:
        rows = [[entry % characteristic for entry in row] for row in matrix]
    else:
        rows = [[Fraction(entry) for entry in row] for row in matrix]
    pivot = 0
    for col in range(len(rows[0]) if rows else 0):
        first = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if first is None:
            continue
        rows[pivot], rows[first] = rows[first], rows[pivot]
        unit = (pow(rows[pivot][col], -1, characteristic) if characteristic
                else 1 / rows[pivot][col])
        for i in range(pivot + 1, len(rows)):
            factor = rows[i][col] * unit
            if factor:
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[pivot])]
                if characteristic:
                    rows[i] = [entry % characteristic for entry in rows[i]]
        pivot += 1
        if pivot == len(rows):
            break
    return pivot


def homology(basis, differential, characteristics):
    """Dimension by face cardinality, with the empty face in degree zero."""
    by_size = defaultdict(list)
    for face in basis:
        by_size[len(face)].append(face)
    matrices = {}
    columns = {}
    max_size = max(by_size, default=0)
    for size in range(1, max_size + 1):
        previous = {face: i for i, face in enumerate(by_size[size - 1])}
        columns.update({face: dict(differential(face)) for face in by_size[size]})
        matrix = [[0] * len(by_size[size]) for _ in previous]
        for col, face in enumerate(by_size[size]):
            composite = Counter()
            for target, coefficient in columns[face].items():
                matrix[previous[target]][col] = coefficient
                for earlier, earlier_coefficient in columns.get(target, {}).items():
                    composite[earlier] += coefficient * earlier_coefficient
            assert all(value == 0 for value in composite.values()), (face, composite)
        matrices[size] = matrix
    result = []
    for char in characteristics:
        ranks = {size: rank(matrix, char) for size, matrix in matrices.items()}
        result.append({
            size: dim
            for size in range(max_size + 1)
            if (dim := len(by_size[size]) - ranks.get(size, 0) - ranks.get(size + 1, 0))
        })
    return result


def check_complexes(gens, characteristics):
    m, biggest = gens[0], gens[-1]
    cutoff = (m - 1) * biggest + sum(gens)
    bound = cutoff + m
    full_faces = faces(len(gens) + 1)
    fiber_lengths = lengths(gens, bound)
    strands, koszul_differential = koszul_strands(gens, bound)
    checked = 0
    betti = {p: Counter() for p in characteristics}
    for s in range(bound + 1):
        for j in range(s // m + 1):
            absolute = cone_faces(gens, full_faces, fiber_lengths, s, j)
            face_set = set(absolute)
            for face in absolute:
                assert all(facet in face_set for _, facet, _ in signed_facets(face))
            simplicial = homology(
                absolute, lambda face: ((target, sign) for _, target, sign in signed_facets(face)),
                characteristics,
            )
            koszul = homology(strands[s, j], lambda face: koszul_differential(s, face),
                              characteristics)
            assert simplicial == koszul, (gens, s, j, simplicial, koszul)
            for char, data in zip(characteristics, simplicial):
                if s >= cutoff:
                    assert not data, (gens, s, j, data)
                for i, dim in data.items():
                    betti[char][i, j] += dim
            checked += 1
    return betti, checked


def fact_graph(solutions):
    """Return representatives of the components of the factorization graph."""
    unseen = set(solutions)
    representatives = []
    while unseen:
        representative = min(unseen)
        representatives.append(representative)
        stack = [representative]
        unseen.remove(representative)
        while stack:
            a = stack.pop()
            neighbors = {b for b in unseen if any(x and y for x, y in zip(a, b))}
            unseen.difference_update(neighbors)
            stack.extend(neighbors)
    return representatives


def check_example_resolution(generators):
    """Verify the monomial syzygy certificates and return their graded ranks."""
    pairs = [(0, 1), (0, 2), (1, 2), (1, 3)]

    def pair_degree(i, j):
        return tuple(map(max, generators[i], generators[j]))

    def divides(a, b):
        return all(x <= y for x, y in zip(a, b))

    shifts = [pair_degree(i, j) for i, j in pairs]
    for i, j in combinations(range(len(generators)), 2):
        lcm = pair_degree(i, j)
        usable = [pair for pair, shift in zip(pairs, shifts) if divides(shift, lcm)]
        reached = {i}
        for _ in generators:
            for u, v in usable:
                if u in reached or v in reached:
                    reached.update((u, v))
        assert j in reached, (i, j, lcm)

    relation_degree = (1, 2, 2)
    composite = Counter()
    for (i, j), shift, coefficient in zip(pairs, shifts, [1, -1, 1, 0]):
        assert shift != generators[i] and shift != generators[j]
        if coefficient:
            assert divides(shift, relation_degree) and shift != relation_degree
            for row, sign in [(i, 1), (j, -1)]:
                exponent = tuple(x - y for x, y in zip(relation_degree, generators[row]))
                composite[row, exponent] += sign * coefficient
    assert all(coefficient == 0 for coefficient in composite.values())
    return Counter(
        (i, sum(shift))
        for i, group in enumerate([[(0, 0, 0)], generators, shifts, [relation_degree]])
        for shift in group
    )


def check_example():
    gens = (5, 6, 13)
    cutoff = (gens[0] - 1) * gens[-1] + sum(gens)
    expected_relations = {
        18: {(1, 0, 1), (0, 3, 0)},
        25: {(0, 2, 1), (5, 0, 0)},
        26: {(0, 0, 2), (4, 1, 0)},
    }
    expected_leading = [(1, 0, 1), (0, 2, 1), (0, 0, 2), (0, 5, 0)]
    moves = [sorted(pair, key=sum) for pair in expected_relations.values()]
    moves.append([(0, 5, 0), (6, 0, 0)])

    table = orders(gens, cutoff + 5)
    assert table[14] < 0
    assert all(table[s] >= 0 for s in range(15, 20))
    assert all(list(factorizations(gens, g)) == [unit]
               for g, unit in zip(gens, [(1, 0, 0), (0, 1, 0), (0, 0, 1)]))
    for (source, target), leading in zip(moves, expected_leading):
        assert source == leading
        assert sum(a * g for a, g in zip(source, gens)) == sum(
            b * g for b, g in zip(target, gens)
        )
        assert sum(source) < sum(target)

    # The irreducible monomials are x^a y^b with 0<=b<5, and z, yz.
    # The five infinite families have distinct residues; z and yz lie strictly
    # below the minimum weight of the family in their respective residues.
    weights = [6 * b for b in range(5)]
    assert len({w % 5 for w in weights}) == 5
    for w in (13, 19):
        assert w < next(base for base in weights if base % 5 == w % 5)

    actual_betti_elements = {}
    for s in range(cutoff + 1):
        solutions = list(factorizations(gens, s))
        reps = fact_graph(solutions)
        if len(reps) > 1:
            actual_betti_elements[s] = set(reps)
        standard = [a for a in solutions if not any(
            all(x >= y for x, y in zip(a, leading)) for leading in expected_leading
        )]
        if solutions:
            assert len(standard) == 1
            assert sum(standard[0]) == max(map(sum, solutions)) == table[s]
    assert actual_betti_elements == expected_relations
    assert all(not all(x >= y for x, y in zip(a, b)) for a, b in
               combinations(expected_leading, 2))
    assert all(not all(y >= x for x, y in zip(a, b)) for a, b in
               combinations(expected_leading, 2))
    betti, checked = check_complexes(gens, (0, 2, 3))
    expected_betti = check_example_resolution(expected_leading)
    fiber_lengths = lengths(gens, 18)
    complex_18 = cone_faces(gens, faces(4), fiber_lengths, 18, 2)
    assert complex_18 == [(), (0,), (1,), (2,), (3,), (0, 2), (1, 3)]
    print(f"Example <5,6,13>: minimal presentation degrees {sorted(expected_relations)}")
    print("Example <5,6,13>: tangent ideal (xz, y^2z, z^2, y^5)")
    for char, values in betti.items():
        assert values == expected_betti, (char, values)
    print(f"Example <5,6,13>: graded Betti numbers {dict(sorted(betti[0].items()))}")
    return checked


def main():
    total = check_example()
    tested = 1
    for e in range(1, 5):
        for gens in combinations(range(1, 11), e):
            if gcd(*gens) != 1 or any(
                orders(gens[:i], g)[g] >= 0 for i, g in enumerate(gens) if i
            ):
                continue
            _, count = check_complexes(gens, (0, 2, 3))
            total += count
            tested += 1
    print(f"PASS: {total} bigraded strands across {tested} numerical semigroups")
    print("PASS: simplicial and tangent-cone Koszul homology agree over Q, F2, and F3")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that verification assertions are enabled.")
    main()
