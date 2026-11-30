#!/usr/bin/env python3
"""Exact finite-fermion closure certificate; Python 3.10+, standard library only.

All matrix entries belong to Q(i), implemented as pairs of fractions.Fraction.
No approximate arithmetic, eigensolver, external package, or tolerance is used.

This checks a finite four-mode model and an obstruction to unrestricted exact
closure in the normal and anomalous one-body densities. It is not a solution of
general nuclear collective motion and does not refute a restricted quasifree
ansatz, an approximation, or a limiting theorem.

Run: python3 exact_closure.py
Optional: python3 exact_closure.py --output certificate.json
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Callable, Sequence


@dataclass(frozen=True, slots=True)
class QComplex:
    """A Gaussian rational. Construction explicitly rejects inexact inputs."""

    real: Fraction = Fraction(0)
    imag: Fraction = Fraction(0)

    def __post_init__(self) -> None:
        for component in (self.real, self.imag):
            if not isinstance(component, (int, Fraction)):
                raise TypeError("QComplex components must be integers or Fractions")
        object.__setattr__(self, "real", Fraction(self.real))
        object.__setattr__(self, "imag", Fraction(self.imag))

    def __add__(self, other: QComplex) -> QComplex:
        return QComplex(self.real + other.real, self.imag + other.imag)

    def __neg__(self) -> QComplex:
        return QComplex(-self.real, -self.imag)

    def __sub__(self, other: QComplex) -> QComplex:
        return self + (-other)

    def __mul__(self, other: QComplex) -> QComplex:
        return QComplex(
            self.real * other.real - self.imag * other.imag,
            self.real * other.imag + self.imag * other.real,
        )

    def conjugate(self) -> QComplex:
        return QComplex(self.real, -self.imag)

    def __bool__(self) -> bool:
        return bool(self.real or self.imag)


ZERO = QComplex()
ONE = QComplex(Fraction(1))
I = QComplex(Fraction(0), Fraction(1))
HALF = QComplex(Fraction(1, 2))
Matrix = tuple[tuple[QComplex, ...], ...]
MODES = 4
DIMENSION = 1 << MODES


def freeze(rows: Sequence[Sequence[QComplex]]) -> Matrix:
    return tuple(tuple(row) for row in rows)


def zeros(rows: int, columns: int | None = None) -> Matrix:
    width = rows if columns is None else columns
    return tuple(tuple(ZERO for _ in range(width)) for _ in range(rows))


def diagonal(entries: Sequence[QComplex]) -> Matrix:
    return tuple(
        tuple(value if row == column else ZERO for column in range(len(entries)))
        for row, value in enumerate(entries)
    )


def identity(size: int) -> Matrix:
    return diagonal([ONE] * size)


def add(left: Matrix, right: Matrix) -> Matrix:
    if len(left) != len(right) or len(left[0]) != len(right[0]):
        raise ValueError("Matrix addition dimension mismatch")
    return freeze(
        [[x + y for x, y in zip(lrow, rrow)] for lrow, rrow in zip(left, right)]
    )


def scale(scalar: QComplex, matrix: Matrix) -> Matrix:
    return freeze([[scalar * value for value in row] for row in matrix])


def subtract(left: Matrix, right: Matrix) -> Matrix:
    return add(left, scale(-ONE, right))


def multiply(left: Matrix, right: Matrix) -> Matrix:
    if len(left[0]) != len(right):
        raise ValueError("Matrix multiplication dimension mismatch")
    result = [[ZERO for _ in right[0]] for _ in left]
    for row, values in enumerate(left):
        for inner, x in enumerate(values):
            if not x:
                continue
            for column, y in enumerate(right[inner]):
                if y:
                    result[row][column] = result[row][column] + x * y
    return freeze(result)


def dagger(matrix: Matrix) -> Matrix:
    return freeze(
        [
            [matrix[row][column].conjugate() for row in range(len(matrix))]
            for column in range(len(matrix[0]))
        ]
    )


def trace(matrix: Matrix) -> QComplex:
    if len(matrix) != len(matrix[0]):
        raise ValueError("Trace requires a square matrix")
    result = ZERO
    for index in range(len(matrix)):
        result = result + matrix[index][index]
    return result


def commutator(left: Matrix, right: Matrix) -> Matrix:
    return subtract(multiply(left, right), multiply(right, left))


def restrict(matrix: Matrix, basis: Sequence[int]) -> Matrix:
    return freeze([[matrix[row][column] for column in basis] for row in basis])


def sum_matrices(matrices: Sequence[Matrix]) -> Matrix:
    if not matrices:
        raise ValueError("An explicit dimension is needed for an empty matrix sum")
    result = zeros(len(matrices[0]), len(matrices[0][0]))
    for matrix in matrices:
        result = add(result, matrix)
    return result


def annihilation(mode: int) -> Matrix:
    """Ordered Fock basis: bit j records occupation of mode j+1."""
    result = [[ZERO for _ in range(DIMENSION)] for _ in range(DIMENSION)]
    for occupation in range(DIMENSION):
        if occupation & (1 << mode):
            lower_occupations = (occupation & ((1 << mode) - 1)).bit_count()
            sign = -1 if lower_occupations % 2 else 1
            result[occupation ^ (1 << mode)][occupation] = QComplex(Fraction(sign))
    return freeze(result)


def density(sign: int, *, erase_phase: bool = False) -> Matrix:
    """Density of (|12> + sign*i|34>)/sqrt(2), without storing sqrt(2)."""
    if sign not in (-1, 1):
        raise ValueError("The witness sign must be +1 or -1")
    result = [[ZERO for _ in range(DIMENSION)] for _ in range(DIMENSION)]
    a, b = 0b0011, 0b1100
    result[a][a] = result[b][b] = HALF
    if not erase_phase:
        result[a][b] = QComplex(Fraction(0), Fraction(-sign, 2))
        result[b][a] = QComplex(Fraction(0), Fraction(sign, 2))
    return freeze(result)


def normal_density(state: Matrix, ann: Sequence[Matrix]) -> Matrix:
    # gamma_ij = Tr(state a_j^dagger a_i).
    return freeze(
        [
            [trace(multiply(state, multiply(dagger(ann[j]), ann[i]))) for j in range(MODES)]
            for i in range(MODES)
        ]
    )


def anomalous_density(state: Matrix, ann: Sequence[Matrix]) -> Matrix:
    # kappa_ij = Tr(state a_j a_i).
    return freeze(
        [
            [trace(multiply(state, multiply(ann[j], ann[i]))) for j in range(MODES)]
            for i in range(MODES)
        ]
    )


def real_span_rank(matrices: Sequence[Matrix]) -> int:
    """Exact rank over Q (and hence R) of Gaussian-rational matrix vectors."""
    basis: dict[int, list[Fraction]] = {}
    for matrix in matrices:
        vector = [part for row in matrix for entry in row for part in (entry.real, entry.imag)]
        for pivot in sorted(basis):
            coefficient = vector[pivot]
            if coefficient:
                vector = [
                    value - coefficient * old
                    for value, old in zip(vector, basis[pivot])
                ]
        nonzero = next((index for index, value in enumerate(vector) if value), None)
        if nonzero is not None:
            pivot_value = vector[nonzero]
            basis[nonzero] = [value / pivot_value for value in vector]
    return len(basis)


class VerificationError(Exception):
    pass


@dataclass
class Checks:
    count: int = 0

    def require(self, label: str, condition: bool) -> None:
        self.count += 1
        if not condition:
            raise VerificationError(label)


def verify_reduced_dynamics(
    checks: Checks,
    states: tuple[Matrix, Matrix],
    hamiltonian: Matrix,
    ann: Sequence[Matrix],
    reported_derivatives: tuple[Matrix, Matrix],
) -> tuple[Matrix, Matrix]:
    computed: list[Matrix] = []
    for name, state, reported in zip(("plus", "minus"), states, reported_derivatives):
        checks.require(f"{name}: full normal density", normal_density(state, ann) == scale(HALF, identity(MODES)))
        checks.require(f"{name}: full anomalous density", anomalous_density(state, ann) == zeros(MODES))
        checks.require(f"{name}: energy zero", trace(multiply(state, hamiltonian)) == ZERO)
        state_derivative = scale(-I, commutator(hamiltonian, state))
        derivative = normal_density(state_derivative, ann)
        checks.require(f"{name}: reported derivative matches exact commutator", derivative == reported)
        checks.require(f"{name}: anomalous derivative zero", anomalous_density(state_derivative, ann) == zeros(MODES))
        computed.append(derivative)
    checks.require("normal derivatives differ", computed[0] != computed[1])
    return computed[0], computed[1]


def expect_rejection(
    checks: Checks, name: str, operation: Callable[[Checks], object]
) -> dict[str, object]:
    local_checks = Checks()
    try:
        operation(local_checks)
    except VerificationError as error:
        checks.require(f"negative control rejected: {name}", True)
        return {
            "name": name,
            "rejected": True,
            "failed_check": str(error),
            "checks_through_rejection": local_checks.count,
        }
    checks.require(f"negative control was incorrectly accepted: {name}", False)
    raise RuntimeError("Unreachable")


def real_diagonal(matrix: Matrix) -> list[str]:
    result: list[str] = []
    for index in range(len(matrix)):
        entry = matrix[index][index]
        if entry.imag:
            raise VerificationError("Expected a real diagonal")
        result.append(str(entry.real))
    return result


def verify() -> dict[str, object]:
    checks = Checks()
    ann = [annihilation(mode) for mode in range(MODES)]
    cre = [dagger(operator) for operator in ann]
    full_identity, full_zero = identity(DIMENSION), zeros(DIMENSION)

    for j in range(MODES):
        for k in range(MODES):
            checks.require(
                f"CAR: a{j}a{k}+a{k}a{j}=0",
                add(multiply(ann[j], ann[k]), multiply(ann[k], ann[j])) == full_zero,
            )
            checks.require(
                f"CAR: a{j}a{k}dagger+a{k}dagger a{j}=delta",
                add(multiply(ann[j], cre[k]), multiply(cre[k], ann[j]))
                == (full_identity if j == k else full_zero),
            )

    occupations = [multiply(cre[j], ann[j]) for j in range(MODES)]
    number = sum_matrices(occupations)
    two_particle_basis = [occupation for occupation in range(DIMENSION) if occupation.bit_count() == 2]
    projector = diagonal([ONE if index in two_particle_basis else ZERO for index in range(DIMENSION)])
    checks.require("N=2 sector dimension", len(two_particle_basis) == 6)
    checks.require("N=2 sector projection", multiply(projector, projector) == projector)
    checks.require("N=2 sector eigenvalue", multiply(number, projector) == scale(QComplex(Fraction(2)), projector))

    transfer = multiply(multiply(multiply(cre[0], cre[1]), ann[3]), ann[2])
    expected_transfer = [[ZERO for _ in range(DIMENSION)] for _ in range(DIMENSION)]
    expected_transfer[0b0011][0b1100] = ONE
    checks.require("pair transfer sign and support", transfer == freeze(expected_transfer))

    x = add(transfer, dagger(transfer))
    y = scale(-I, subtract(transfer, dagger(transfer)))
    z = scale(HALF, subtract(add(occupations[0], occupations[1]), add(occupations[2], occupations[3])))
    hamiltonian = x
    for name, observable in (("X", x), ("Y", y), ("Z", z)):
        checks.require(f"{name} Hermitian", dagger(observable) == observable)
        checks.require(f"{name} conserves particle number", commutator(observable, number) == full_zero)
        checks.require(f"{name} preserves N=2", commutator(observable, projector) == full_zero)
    checks.require("Hamiltonian number conservation", commutator(hamiltonian, number) == full_zero)

    states = (density(1), density(-1))
    for name, state in zip(("plus", "minus"), states):
        checks.require(f"{name}: Hermitian density", dagger(state) == state)
        checks.require(f"{name}: idempotent density", multiply(state, state) == state)
        checks.require(f"{name}: trace one", trace(state) == ONE)
        # rho = rho^dagger rho proves positivity without numerical eigenvalues.
        checks.require(f"{name}: positive Gram factorization", multiply(dagger(state), state) == state)
        checks.require(f"{name}: two particles", multiply(number, state) == scale(QComplex(Fraction(2)), state))
        checks.require(f"{name}: N=2 support", multiply(projector, state) == state)
    expected_plus = diagonal([ONE, ONE, -ONE, -ONE])
    expected_minus = scale(-ONE, expected_plus)
    derivatives = verify_reduced_dynamics(checks, states, hamiltonian, ann, (expected_plus, expected_minus))
    checks.require("density matrices have the same occupation probabilities", real_diagonal(states[0]) == real_diagonal(states[1]))
    checks.require("plus pair current", trace(multiply(states[0], y)) == ONE)
    checks.require("minus pair current", trace(multiply(states[1], y)) == -ONE)
    checks.require("plus collective coordinate zero", trace(multiply(states[0], z)) == ZERO)
    checks.require("minus collective coordinate zero", trace(multiply(states[1], z)) == ZERO)

    # Coefficients of g and delta in H=gX+delta Z are checked independently.
    # Therefore these identities hold for arbitrary real g and delta.
    two = QComplex(Fraction(2))
    closure_identities = (
        ("dx/dt: g coefficient", x, x, full_zero),
        ("dx/dt: delta coefficient", z, x, scale(-two, y)),
        ("dy/dt: g coefficient", x, y, scale(-two, z)),
        ("dy/dt: delta coefficient", z, y, scale(two, x)),
        ("dz/dt: g coefficient", x, z, scale(two, y)),
        ("dz/dt: delta coefficient", z, z, full_zero),
    )
    for name, generator, observable, target in closure_identities:
        checks.require(
            name,
            restrict(scale(I, commutator(generator, observable)), two_particle_basis)
            == restrict(target, two_particle_basis),
        )

    # Hermitian normal one-body observables span all complex one-body entries.
    normal_observables = [full_identity, *occupations]
    for j in range(MODES):
        for k in range(j + 1, MODES):
            hopping = multiply(cre[j], ann[k])
            normal_observables.extend(
                (add(hopping, dagger(hopping)), scale(I, subtract(hopping, dagger(hopping))))
            )
    for index, observable in enumerate(normal_observables):
        checks.require(f"normal observable {index} Hermitian", dagger(observable) == observable)
    missing_derivative = scale(I, commutator(hamiltonian, z))
    normal_sector = [restrict(observable, two_particle_basis) for observable in normal_observables]
    ranks = {
        "normal_one_body_plus_identity_full_fock": real_span_rank(normal_observables),
        "with_i_H_Z_commutator_full_fock": real_span_rank([*normal_observables, missing_derivative]),
        "normal_one_body_plus_identity_N2": real_span_rank(normal_sector),
        "with_i_H_Z_commutator_N2": real_span_rank([*normal_sector, restrict(missing_derivative, two_particle_basis)]),
    }
    for name, expected in (
        ("normal_one_body_plus_identity_full_fock", 17),
        ("with_i_H_Z_commutator_full_fock", 18),
        ("normal_one_body_plus_identity_N2", 16),
        ("with_i_H_Z_commutator_N2", 17),
    ):
        checks.require(f"exact real-span rank: {name}", ranks[name] == expected)

    # Both controls reuse the same reduced-dynamics checks as the real witness.
    # Phase erasure preserves positive trace-one states but removes the current.
    negative_controls = [
        expect_rejection(
            checks,
            "phase_erased",
            lambda local: verify_reduced_dynamics(
                local,
                (density(1, erase_phase=True), density(-1, erase_phase=True)),
                hamiltonian,
                ann,
                (expected_plus, expected_minus),
            ),
        ),
        expect_rejection(
            checks,
            "reported_derivative_sign_flipped",
            lambda local: verify_reduced_dynamics(
                local, states, hamiltonian, ann, (expected_minus, expected_plus)
            ),
        ),
    ]

    return {
        "status": "passed",
        "arithmetic": "exact Q(i), with Fraction real and imaginary components",
        "scope": "Finite four-mode model; not a solution of general nuclear collective motion.",
        "dimensions": {
            "fermion_modes": MODES,
            "full_fock_space": DIMENSION,
            "N2_sector": len(two_particle_basis),
            "N2_basis_bitmasks": two_particle_basis,
            "active_pair_subspace": 2,
        },
        "witness": {
            "hamiltonian": "H=T+T_dagger, T=a1_dagger a2_dagger a4 a3; hbar=1",
            "states": "rho_plus/minus project onto (|12> +/- i|34>)/sqrt(2)",
            "density_positivity_certificate": "rho=rho_dagger*rho; also rho^2=rho and Tr(rho)=1",
            "normal_density_diagonal_both": ["1/2"] * MODES,
            "normal_density_off_diagonal_both": "0",
            "anomalous_density_both": "zero 4x4 matrix",
            "energy_both": "0",
            "dot_gamma_plus_diagonal": real_diagonal(derivatives[0]),
            "dot_gamma_minus_diagonal": real_diagonal(derivatives[1]),
            "dot_gamma_difference_diagonal": real_diagonal(subtract(derivatives[0], derivatives[1])),
            "dot_gamma_off_diagonal_both": "0",
            "pair_current_plus_minus": ["1", "-1"],
            "collective_coordinate_both": "0",
        },
        "constructive_closure": {
            "domain": "Every density matrix supported in the full six-dimensional N=2 sector of this model",
            "parameters": "Arbitrary real g and delta; each coefficient checked separately",
            "hamiltonian": "H=g*X+delta*Z",
            "observables": {
                "X": "T+T_dagger",
                "Y": "-i*(T-T_dagger)",
                "Z": "(n1+n2-n3-n4)/2",
            },
            "expectation_equations": [
                "dx/dt = -2*delta*y",
                "dy/dt = 2*delta*x - 2*g*z",
                "dz/dt = 2*g*y",
            ],
            "exact_coefficient_identities_checked": len(closure_identities),
        },
        "exact_real_span_ranks": ranks,
        "verification": {
            "passed_checks": checks.count,
            "negative_controls": negative_controls,
            "reproduce": "python3 exact_closure.py",
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Also write the deterministic JSON certificate to this path")
    args = parser.parse_args()
    result = verify()
    serialized = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.write_text(serialized, encoding="utf-8")
    print(serialized, end="")


if __name__ == "__main__":
    main()
