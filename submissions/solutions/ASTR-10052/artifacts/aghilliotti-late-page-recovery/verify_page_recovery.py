#!/usr/bin/env python3
"""Exact arithmetic for Page benchmarks and the finite recovery certificate."""

import json
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod


@lru_cache(maxsize=None)
def harmonic(index):
    return sum((Fraction(1, k) for k in range(1, index + 1)), Fraction())


def page_exact(small, large):
    return harmonic(small * large) - harmonic(large) - Fraction(small - 1, 2 * large)


def simplex_monomial(powers):
    return Fraction(
        prod(factorial(power) for power in powers),
        factorial(sum(powers) + len(powers) - 1),
    )


def shifted(powers, index, amount):
    return tuple(power + (amount if j == index else 0) for j, power in enumerate(powers))


def permutation_sign(order):
    inversions = sum(a > b for i, a in enumerate(order) for b in order[i + 1 :])
    return (-1) ** inversions


@lru_cache(maxsize=None)
def induced_eigenvalue_moments(small, large):
    """Integrate the induced density by expanding both Vandermonde determinants."""
    signed_orders = [
        (order, permutation_sign(order)) for order in permutations(range(small))
    ]
    normalization = entropy = purity = Fraction()
    for (left_order, left_sign), (right_order, right_sign) in product(
        signed_orders, repeat=2
    ):
        sign = left_sign * right_sign
        powers = tuple(large - small + i + j for i, j in zip(left_order, right_order))
        normalization += sign * simplex_monomial(powers)
        for i, power in enumerate(powers):
            entropy += (
                sign
                * simplex_monomial(shifted(powers, i, 1))
                * (harmonic(sum(powers) + small) - harmonic(power + 1))
            )
            purity += sign * simplex_monomial(shifted(powers, i, 2))
    require(normalization > 0, "positive induced-density normalization")
    return entropy / normalization, purity / normalization


def haar_purity(dim, complement):
    return Fraction(dim + complement, dim * complement + 1)


def check_induced_benchmarks():
    benchmarks = []
    for small, large in [(1, 5), (2, 2), (2, 3), (3, 3), (3, 4), (3, 7), (4, 4), (4, 8)]:
        entropy, purity = induced_eigenvalue_moments(small, large)
        require(entropy == page_exact(small, large), "Page entropy benchmark")
        require(purity == haar_purity(small, large), "Haar purity benchmark")
        benchmarks.append(
            {"dimensions": [small, large], "mean_entropy_nats": entropy, "mean_purity": purity}
        )
    moment_benchmarks = []
    for radiation in (4, 5, 8):
        interior = late = 2
        _, joint_purity = induced_eigenvalue_moments(interior * late, radiation)
        _, interior_purity = induced_eigenvalue_moments(interior, late * radiation)
        result = joint_purity - interior_purity / late
        require(
            result == squared_hilbert_schmidt_mean(interior, late, radiation),
            "decoupling moment from the two integrated purities",
        )
        moment_benchmarks.append({"dimensions_ABR": [interior, late, radiation], "moment": result})
    return benchmarks, moment_benchmarks


def ln2_bounds(terms=16):
    lower = 2 * sum(
        (Fraction(1, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(terms)),
        Fraction(),
    )
    tail = Fraction(2, (2 * terms + 1) * 3 ** (2 * terms + 1)) / (1 - Fraction(1, 9))
    return lower, lower + tail


def page_bounds(qubits, emitted):
    small_qubits = min(emitted, qubits - emitted)
    if small_qubits == 0:
        return Fraction(), Fraction()
    total = 2**qubits
    small = 2**small_qubits
    large = total // small
    ln2_lower, ln2_upper = ln2_bounds()
    correction = Fraction(small - 1, 2 * large)
    lower = small_qubits * ln2_lower - Fraction(1, large) + Fraction(1, total + 1)
    upper = small_qubits * ln2_upper
    return lower - correction, upper - correction


def check_page_curve(qubits):
    for small_qubits in range(2, 7, 2):
        for k in range(small_qubits + 1):
            m = 2 ** min(k, small_qubits - k)
            n = 2**small_qubits // m
            small_lower, small_upper = page_bounds(small_qubits, k)
            require(small_lower <= page_exact(m, n) <= small_upper, "Page interval enclosure")

    curve = [page_bounds(qubits, k) for k in range(qubits + 1)]
    midpoint = qubits // 2
    require(curve == curve[::-1], "Page reflection symmetry")
    for k in range(midpoint):
        require(curve[k][1] < curve[k + 1][0], "strict mean Page-curve rise")
    for k in range(midpoint, qubits):
        require(curve[k + 1][1] < curve[k][0], "strict mean Page-curve fall")
    return curve


def squared_hilbert_schmidt_mean(interior, late, radiation):
    return interior * (late - Fraction(1, late)) / (interior * late * radiation + 1)


def certify_recovery(qubits, early_sizes, distance_limit, curve):
    cuts = []
    failure_bound = Fraction()
    for k in early_sizes:
        interior, late, radiation = 2 ** (qubits - k - 1), 2, 2**k
        require(radiation >= late * interior, "radiation can embed the comparison purification")
        squared_distance_mean_bound = (
            late * interior * squared_hilbert_schmidt_mean(interior, late, radiation) / 4
        )
        tail_bound = squared_distance_mean_bound / distance_limit**2
        conditional_entropy_lower = curve[k + 1][0] - curve[k][1]
        conditional_entropy_upper = curve[k + 1][1] - curve[k][0]
        require(conditional_entropy_upper < 0, "late mean conditional entropy is negative")
        failure_bound += tail_bound
        cuts.append(
            {
                "early_radiation_qubits": k,
                "dimensions_ABR": [interior, late, radiation],
                "mean_conditional_entropy_nats_bounds": [
                    conditional_entropy_lower,
                    conditional_entropy_upper,
                ],
                "failure_probability_upper": tail_bound,
            }
        )
    joint_success = 1 - failure_bound
    interior_overlap = Fraction(1, 4) + distance_limit
    radiation_overlap = (1 - distance_limit) ** 2
    require(joint_success == Fraction(15729665, 16777217) > Fraction(15, 16), "joint probability")
    require(interior_overlap == Fraction(17, 64), "interior overlap")
    require(radiation_overlap == Fraction(3969, 4096), "radiation overlap")
    return {
        "trace_distance_threshold": distance_limit,
        "joint_haar_success_probability_lower": joint_success,
        "best_interior_bell_overlap_upper": interior_overlap,
        "best_radiation_bell_overlap_lower": radiation_overlap,
        "cuts": cuts,
    }


def pair_density(support, i, j):
    """Trace out the other two bits of an equal positive amplitude pure state."""
    density = [[Fraction() for _ in range(4)] for _ in range(4)]
    spectators = [bit for bit in range(4) if bit not in (i, j)]
    for left, right in product(support, repeat=2):
        if all(left[index] == right[index] for index in spectators):
            density[2 * left[i] + left[j]][2 * right[i] + right[j]] += Fraction(
                1, len(support)
            )
    return density


def bell_overlap(density):
    return sum(density[i][j] for i, j in product((0, 3), repeat=2)) / 2


def check_controls():
    # Bit order B, A, R_a, R_b. The CNOT is its own inverse.
    encoded = [(b, a, a, b ^ a) for a, b in product(range(2), repeat=2)]
    decoded = [(b, a, r_a, r_b ^ r_a) for b, a, r_a, r_b in encoded]
    independent = [(b, b, 0, 0) for b in range(2)]
    radiating_density = pair_density(encoded, 0, 1)
    require(
        radiating_density == [[Fraction(i == j, 4) for j in range(4)] for i in range(4)],
        "encoded control has maximally mixed BA",
    )
    controls = {
        "encoded_BA": bell_overlap(radiating_density),
        "encoded_B_Rb_before_decoding": bell_overlap(pair_density(encoded, 0, 3)),
        "encoded_B_Rb_after_decoding": bell_overlap(pair_density(decoded, 0, 3)),
        "independent_BA": bell_overlap(pair_density(independent, 0, 1)),
        "independent_B_Rb": bell_overlap(pair_density(independent, 0, 3)),
    }
    expected = [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(1), Fraction(1, 4)]
    require(list(controls.values()) == expected, "explicit four-qubit Bell-overlap controls")
    return controls


def require(predicate, description):
    if not predicate:
        raise RuntimeError(f"Verification failed: {description}")


def main():
    entropy_benchmarks, moment_benchmarks = check_induced_benchmarks()
    qubits = 24
    curve = check_page_curve(qubits)
    result = {
        "ensemble": "Haar-random pure state on an ordered register of 24 qubits",
        "page_entropy_unit": "nat",
        "induced_eigenvalue_benchmarks": entropy_benchmarks,
        "induced_decoupling_moment_benchmarks": moment_benchmarks,
        "explicit_four_qubit_controls": check_controls(),
        "page_curve_mean_entropy_intervals": curve,
        "finite_recovery_certificate": certify_recovery(qubits, range(19, 24), Fraction(1, 64), curve),
    }
    print(json.dumps(result, default=str, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
