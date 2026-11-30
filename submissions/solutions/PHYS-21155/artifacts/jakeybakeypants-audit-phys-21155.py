#!/usr/bin/env python3
"""Verify integer spectra and fractional-charge controls in a Hubbard dimer."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


REFERENCES = {
    "10.1007/s41061-021-00359-1": "ensemble density functional theory of neutral",
    "10.1088/0953-8984/27/39/393001": "the hubbard dimer",
}
SPECTRA = ({0: 1}, {-1: 2, 1: 2}, {-1: 1, 0: 3, 3: 1, 4: 1}, {2: 2, 4: 2}, {6: 1})
HOP_PAIRS = ((0, 2), (2, 0), (1, 3), (3, 1))


def check_references():
    for doi, expected in REFERENCES.items():
        doi_url = f"https://doi.org/{doi}"
        request = Request(
            f"https://api.openalex.org/works/{doi_url}",
            headers={"User-Agent": "UnsolvedScience-PHYS-21155/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)
        title = record["title"]
        if record["doi"].casefold() != doi_url or not title.casefold().startswith(expected):
            raise ValueError(f"Unexpected OpenAlex record for {doi}: {title}")
        print(f"OpenAlex {doi}: {title}")


def hamiltonian(particle_number):
    """Build the sector matrix with hopping t=1, U=3, and equal site potentials 0."""
    basis = tuple(state for state in range(16) if state.bit_count() == particle_number)
    index = {state: i for i, state in enumerate(basis)}
    matrix = [[0] * len(basis) for _ in basis]
    for column, state in enumerate(basis):
        double_occupancies = sum(state & mask == mask for mask in (0b0011, 0b1100))
        matrix[column][column] = 3 * double_occupancies
        for source, target in HOP_PAIRS:
            source_bit, target_bit = 1 << source, 1 << target
            if not state & source_bit or state & target_bit:
                continue
            after_annihilation = state ^ source_bit
            final_state = after_annihilation | target_bit
            parity = (state & (source_bit - 1)).bit_count()
            parity += (after_annihilation & (target_bit - 1)).bit_count()
            matrix[index[final_state]][column] -= (-1) ** parity
    return matrix


def eigenvalue_nullity(matrix, value):
    """Return the exact nullity of H-value*I by rational elimination."""
    size = len(matrix)
    rows = [
        [Fraction(entry - value * (i == j)) for j, entry in enumerate(row)]
        for i, row in enumerate(matrix)
    ]
    rank = 0
    for column in range(size):
        pivot = next((i for i in range(rank, size) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(rank + 1, size):
            scale = rows[i][column] / rows[rank][column]
            rows[i] = [a - scale * b for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return size - rank


def check_energies():
    for particle_number, spectrum in enumerate(SPECTRA):
        matrix = hamiltonian(particle_number)
        assert matrix == [list(column) for column in zip(*matrix)]
        assert sum(spectrum.values()) == len(matrix)
        for value, multiplicity in spectrum.items():
            assert eigenvalue_nullity(matrix, value) == multiplicity
    energies = tuple(Fraction(min(spectrum)) for spectrum in SPECTRA)
    differences = tuple(right - left for left, right in zip(energies, energies[1:]))
    assert tuple(sorted(differences)) == differences
    assert energies == (0, -1, -1, 2, 6)
    return energies


def check_fractional_charge(energies):
    minus, center, plus = energies[1:4]
    left_slope, right_slope = center - minus, plus - center
    assert (left_slope, right_slope) == (0, 3)
    assert right_slope - left_slope == 3
    ks_gap = max(SPECTRA[1]) - min(SPECTRA[1])
    assert ks_gap == 2
    # The quadratic matches all three integer energies. Both one-sided
    # derivatives at charge 2 equal its linear coefficient, hence no jump.
    linear = (plus - minus) / 2
    quadratic = (plus + minus - 2 * center) / 2

    def smooth(offset):
        return center + linear * offset + quadratic * offset**2

    assert tuple(smooth(i) for i in (-1, 0, 1)) == (minus, center, plus)
    exact_midpoints = ((minus + center) / 2, (center + plus) / 2)
    smooth_midpoints = tuple(smooth(offset) for offset in (-Fraction(1, 2), Fraction(1, 2)))
    assert tuple(a - b for a, b in zip(exact_midpoints, smooth_midpoints)) == (
        Fraction(3, 8), Fraction(3, 8)
    )
    print(f"Many-body sector minima: {', '.join(map(str, energies))}.")
    print(f"Charged slope jump: {right_slope-left_slope}. Symmetric KS orbital gap: {ks_gap}.")
    print("Integer-exact smooth fit has zero slope jump and misses each midpoint by 3/8.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_fractional_charge(check_energies())


if __name__ == "__main__":
    main()
