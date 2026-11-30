#!/usr/bin/env python3
"""Check the binomial-block bound and the existing BB144 fixture using exact GF(2)."""

import argparse
import itertools
import json
from pathlib import Path


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return pivots


def in_span(vector, pivots):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in pivots:
            return False
        vector ^= pivots[pivot]
    return True


def transpose(rows, width):
    return [sum(((row >> c) & 1) << r for r, row in enumerate(rows))
            for c in range(width)]


def permutation_sum(permutations):
    rows = [0] * len(permutations[0])
    for permutation in permutations:
        for col, row in enumerate(permutation):
            rows[row] ^= 1 << col
    return rows


def css(left, right):
    size = len(left)
    hx = [a | (b << size) for a, b in zip(left, right)]
    hz = [b | (a << size) for b, a in zip(transpose(right, size), transpose(left, size))]
    return hx, hz


def cycles_of(permutation):
    cycles = []
    seen = set()
    for first in range(len(permutation)):
        cycle = []
        point = first
        while point not in seen:
            seen.add(point)
            cycle.append(point)
            point = permutation[point]
        if cycle:
            cycles.append(cycle)
    return cycles


def commute(vector, checks):
    return all((vector & row).bit_count() % 2 == 0 for row in checks)


def check_matrix_commutation_case(p, q, right):
    size = len(p)
    left = permutation_sum([p, q])
    hx, hz = css(left, right)
    assert all(commute(row, hz) for row in hx)
    bx, bz = basis(hx), basis(hz)
    k = 2 * size - len(bx) - len(bz)

    inverse_q = tuple(q.index(i) for i in range(size))
    t = tuple(p[inverse_q[i]] for i in range(size))
    cycles = cycles_of(t)
    z_basis = [sum(1 << inverse_q[point] for point in cycle) for cycle in cycles]
    x_basis = [sum(1 << point for point in cycle) for cycle in cycles]
    right_transpose = transpose(right, size)
    assert all(commute(v, left) for v in z_basis)
    assert all(commute(v, transpose(left, size)) for v in x_basis)

    def image_rank(matrix, vectors):
        return len(basis([sum(((row & v).bit_count() % 2) << i
                              for i, row in enumerate(matrix)) for v in vectors]))

    assert k == 2 * len(cycles) - image_rank(right, z_basis) - image_rank(right_transpose, x_basis)
    z_weights = [v.bit_count() for v in z_basis if not in_span(v, bz)]
    x_weights = [v.bit_count() for v in x_basis if not in_span(v << size, bx)]
    assert k > 0 and (z_weights or x_weights)
    bound = min(z_weights + x_weights)
    assert k <= 2 * sum(len(cycle) >= bound for cycle in cycles)
    assert k * bound <= 2 * size
    return {"n": 2 * size, "k": k, "cycle_lengths": [len(c) for c in cycles],
            "d_upper_bound": bound}


def check_binomial(cycle_permutation, other_permutations):
    size = len(cycle_permutation)
    left = permutation_sum([tuple(range(size)), cycle_permutation])
    right = permutation_sum(other_permutations)
    assert all(p[cycle_permutation[i]] == cycle_permutation[p[i]]
               for p in other_permutations for i in range(size))
    hx, hz = css(left, right)
    assert all(commute(row, hz) for row in hx)
    bx, bz = basis(hx), basis(hz)
    actual_k = 2 * size - len(bx) - len(bz)

    cycles = cycles_of(cycle_permutation)
    cycle_for = {point: label for label, cycle in enumerate(cycles) for point in cycle}
    induced = [tuple(cycle_for[p[c[0]]] for c in cycles) for p in other_permutations]
    reduced_b = permutation_sum(induced)
    predicted_k = 0
    upper_bound = None
    for s in sorted({len(cycle) for cycle in cycles}):
        labels = [j for j, cycle in enumerate(cycles) if len(cycle) == s]
        block_rank = len(basis([reduced_b[j] for j in labels]))
        block_k = 2 * (len(labels) - block_rank)
        predicted_k += block_k
        if block_k:
            masks = [sum(1 << p for p in cycles[j]) for j in labels]
            z_witness = next(v for v in masks if not in_span(v, bz))
            x_witness = next(v << size for v in masks if not in_span(v << size, bx))
            assert z_witness.bit_count() == x_witness.bit_count() == s
            assert commute(z_witness, hx) and commute(x_witness, hz)
            if upper_bound is None:
                upper_bound = s
    assert predicted_k == actual_k
    assert upper_bound is None or actual_k * upper_bound <= 2 * size
    return actual_k, upper_bound


def dihedral_scan(rotation_order):
    # (r, f) represents r^r f^f, with f r f = r^(-1).
    elements = list(itertools.product(range(rotation_order), range(2)))
    position = {g: i for i, g in enumerate(elements)}

    def multiply(a, b):
        return ((a[0] + (-1) ** a[1] * b[0]) % rotation_order, a[1] ^ b[1])

    left = [tuple(position[multiply(a, g)] for g in elements) for a in elements]
    right = [tuple(position[multiply(g, b)] for g in elements) for b in elements]
    # Normalize two nonidentity, noncommuting left summands by relabeling the
    # first qubit block and relabeling the Z-checks. This also tests the side
    # on which the inverse of Q belongs.
    p, q = left[1], left[2]
    assert any(p[q[i]] != q[p[i]] for i in range(len(elements)))
    inverse_q = tuple(q.index(i) for i in range(len(elements)))
    t = tuple(p[inverse_q[i]] for i in range(len(elements)))
    column_order = [*inverse_q, *range(len(elements), 2 * len(elements))]
    b = permutation_sum(right[1:5])
    hx, hz = css(permutation_sum([p, q]), b)
    normalized = css(permutation_sum([left[0], t]), b)
    assert normalized == ([restrict_columns(row, column_order) for row in hx],
                          [restrict_columns(hz[i], column_order) for i in inverse_q])
    count = nontrivial = rate_qualified = 0
    for t in left[1:]:
        for weight in (2, 3, 4):
            for remainder in itertools.combinations(right[1:], weight - 1):
                k, witness_weight = check_binomial(t, [right[0], *remainder])
                count += 1
                nontrivial += k > 0
                if 20 * k >= 3 * 2 * len(elements):
                    assert witness_weight <= 6
                    rate_qualified += 1
    return {"group_size": len(elements), "codes": count, "nontrivial": nontrivial,
            "rate_qualified": rate_qualified}


def load_checks(path):
    payload = json.loads(path.read_text())
    return tuple([sum(bit << i for i, bit in enumerate(row)) for row in payload[key]]
                 for key in ("H_X", "H_Z"))


def restrict_columns(vector, columns):
    return sum(((vector >> c) & 1) << j for j, c in enumerate(columns))


def bb_double_check(repo):
    path72 = (repo / "submissions/solutions/PHYS-0001/artifacts"
              / "rynkatze-bb72-12-6.json")
    path144 = (repo / "submissions/graveyard/PHYS-0001/artifacts"
               / "ihatesas-weight6-d6-frontier-n144/phys0001_code_144_24_6.json")
    checks72 = load_checks(path72)
    checks144 = load_checks(path144)
    for parity in (0, 1):
        cells = [12 * i + 2 * j + parity for i in range(6) for j in range(6)]
        columns = cells + [72 + c for c in cells]
        row_indices = set(cells)
        support = sum(1 << c for c in columns)
        for rows in checks144:
            assert {j for j, row in enumerate(rows) if row & support} == row_indices
            assert all(rows[j] & ~support == 0 for j in cells)
        # Stored witnesses use different left/right block orders.
        permutations = (columns, columns[36:] + columns[:36])
        for column_order in permutations:
            restrictions = [[restrict_columns(rows[j], column_order) for j in cells]
                            for rows in checks144]
            if all(sorted(a) == sorted(b) for a, b in zip(restrictions, checks72)):
                break
        else:
            raise AssertionError("BB144 parity component differs from BB72")
    k72 = 72 - sum(len(basis(rows)) for rows in checks72)
    k144 = 144 - sum(len(basis(rows)) for rows in checks144)
    assert (k72, k144) == (12, 24)
    return {"component_lengths": [72, 72], "k": k144,
            "k_from_incorrect_gcd_formula": 12}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, help="also check BB72/BB144 in this checkout")
    args = parser.parse_args()
    # The orbits have lengths 3 and 4. The other block is supported on two
    # commuting permutations and induces the zero matrix on the cycle labels.
    t = (1, 2, 0, 4, 5, 6, 3)
    unequal_cycles = check_binomial(t, [tuple(range(7)), t])
    assert unequal_cycles == (4, 3)
    # This matrix intertwines the 3- and 4-cycles and so is not a sum of
    # permutations that each commute with T.
    cross_cycle_block = [0, 0, 0, 7, 7, 7, 7]
    mixed_sizes = check_matrix_commutation_case(t, tuple(range(7)), cross_cycle_block)
    # Here B=A commutes with A, but cannot commute with the individual P,Q.
    p, q = (1, 0, 2, 3), (0, 2, 1, 3)
    assert any(p[q[i]] != q[p[i]] for i in range(4))
    noncommuting_summands = check_matrix_commutation_case(p, q, permutation_sum([p, q]))
    result = {
        "dihedral_scans": [dihedral_scan(r) for r in (3, 4, 6)],
        "unequal_cycle_action": {"k": unequal_cycles[0], "d_upper_bound": unequal_cycles[1]},
        "matrix_commutation_only": {"unequal_cycles_mixed": mixed_sizes,
                                     "noncommuting_summands": noncommuting_summands},
    }
    if args.repo:
        result["existing_BB144"] = bb_double_check(args.repo)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
