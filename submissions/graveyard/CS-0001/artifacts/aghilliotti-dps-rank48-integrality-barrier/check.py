#!/usr/bin/env python3
"""Recheck the rank-48 input and its 16 disjoint trace witnesses, offline."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json
from math import prod
from pathlib import Path


ROOT = Path(__file__).resolve().parent
N = 4
RANK = 48
DIGESTS = {
    "L": "8eba3256d1012fe794b90c2a1fcead5ccc0db966cc388c2a51609845406b8617",
    "R": "4bc68b6dd3c8125aa59ebb7de706a54520876cfabcc83a4f5dc84ebfd60c1fe5",
    "P": "f67faa68030d6ac4e625e800800f60fe74722188b7189b86b34b34d8a4833f1d",
}
CANONICAL_DIGESTS = {
    "L": "acd034de1ccd02570d41b098827666f062346eccc8eceea9b352e292391d05fa",
    "R": "bde98dc3051e8109bf1c2de5c30dbd671345d39acd6c5c2d1cc3c7c1256777b8",
    "P": "fcd97838986bf12d7704723335a1cc72effe337dfede46ed9558ed094d772a0d",
}
CANONICAL_INTEGRAL_TERMS = (
    1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14, 16, 18, 20, 21, 23,
    24, 26, 27, 29, 30, 31, 33, 36, 37, 39, 41, 42, 43, 45, 46, 47,
)
# Apply these after the cyclic shift (U, V, Z) -> (V, Z, U).
BASES = (
    ((0, 0, 0, 2), (0, -2, 0, 0), (1, 1, 1, -1), (1, 1, -1, 1)),
    ((0, 1, 1, 0), (0, -1, -1, -1), (-1, 0, 1, 1), (-1, 0, 0, 1)),
    ((1, 1, 0, 0), (0, -1, 0, 1), (0, 0, -1, -1), (1, 0, 1, 0)),
)
# Indices are one-based and follow the row (L, R) / column (P) order in PLinOpt.
PAIRS = (
    (1, 12), (2, 15), (3, 4), (5, 19), (6, 9), (7, 17), (8, 25), (10, 34),
    (11, 28), (13, 40), (14, 38), (16, 35), (21, 44), (22, 24), (26, 32),
    (27, 48),
)


def read_sms(source_dir, variant, mode, rows, columns, digests):
    path = source_dir / f"4x4x4_48_{variant}_{mode}.sms"
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != digests[mode]:
        raise ValueError(f"Unexpected source bytes for {path.name}")
    lines = [
        line.split() for line in raw.decode().splitlines()
        if line.strip() and not line.startswith("#")
    ]
    if lines[0] != [str(rows), str(columns), "R"] or lines[-1] != ["0", "0", "0"]:
        raise ValueError(f"Unexpected sparse matrix layout for {path.name}")
    matrix = [[Fraction(0) for _ in range(columns)] for _ in range(rows)]
    for row, column, value in lines[1:-1]:
        matrix[int(row) - 1][int(column) - 1] = Fraction(value)
    return matrix


def transpose(matrix):
    return [list(column) for column in zip(*matrix)]


def reshape(row):
    return [row[start:start + N] for start in range(0, len(row), N)]


def multiply(left, right):
    return [[sum(x * y for x, y in zip(row, column))
             for column in zip(*right)] for row in left]


def trace_product(left, right):
    return sum(left[i][j] * right[j][i] for i, j in product(range(N), repeat=2))


def verify_identity(left, right, output):
    """Check every coefficient of the bilinear identity by dense contraction."""
    for a, b, c, d, e, f in product(range(N), repeat=6):
        actual = sum(u[a*N+b] * v[c*N+d] * w[e*N+f]
                     for u, v, w in zip(left, right, output))
        expected = int(a == e and b == c and d == f)
        if actual != expected:
            raise ValueError(f"Tensor mismatch at {(a, b, c, d, e, f)}")


def source_matrices(source_dir, variant, digests):
    left = read_sms(source_dir, variant, "L", RANK, N * N, digests)
    right = read_sms(source_dir, variant, "R", RANK, N * N, digests)
    output = transpose(read_sms(source_dir, variant, "P", N * N, RANK, digests))
    return left, right, output


def cyclic_factors(sources):
    left, right, output = sources
    return [[reshape(row) for row in left], [reshape(row) for row in right],
            [transpose(reshape(row)) for row in output]]


def determinant(matrix):
    return sum(
        (-1) ** sum(p[i] > p[j] for i in range(N) for j in range(i + 1, N))
        * prod(matrix[i][j] for i, j in enumerate(p))
        for p in permutations(range(N))
    )


def proportionality(left, right):
    pairs = [(l, r) for lrow, rrow in zip(left, right) for l, r in zip(lrow, rrow)]
    scale = next(l / r for l, r in pairs if r)
    if not scale or any(l != scale * r for l, r in pairs):
        raise ValueError("The two nonzero factor matrices are not proportional")
    return scale


def check_sharpness(source_dir, original):
    matrices = source_matrices(source_dir, "canonical", CANONICAL_DIGESTS)
    verify_identity(*matrices)
    if any(determinant(basis) == 0 for basis in BASES):
        raise ValueError("A proposed change of basis is singular")
    old = cyclic_factors(original)
    shifted = old[1:] + old[:1]
    new = cyclic_factors(matrices)
    for i in range(RANK):
        scales = []
        for mode, basis in enumerate(BASES):
            left = multiply(basis, shifted[mode][i])
            right = multiply(new[mode][i], BASES[(mode + 1) % 3])
            scales.append(proportionality(left, right))
        if prod(scales) != 1:
            raise ValueError(f"Factor rescalings for term {i + 1} change its tensor")
    integral = tuple(
        i for i, factors in enumerate(zip(*matrices), 1)
        if all((u * v * w).denominator == 1 for u, v, w in product(*factors))
    )
    if integral != CANONICAL_INTEGRAL_TERMS:
        raise ValueError(f"Unexpected integral terms in canonical representative: {integral}")
    print("Verified the canonical isotropy, its 4,096 coefficients, and exactly 32 integral summands.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="also check the pinned PLinOpt source matrices")
    parser.add_argument("--canonical-dir", type=Path, help="also confirm 32 integral terms in the canonical variant")
    parser.add_argument("--payload", type=Path, help="write U, V, W for the Unsolved verifier")
    args = parser.parse_args()
    if (args.canonical_dir or args.payload) and args.source_dir is None:
        parser.error("--canonical-dir and --payload require --source-dir")

    labels = [label for pair in PAIRS for label in pair]
    if len(set(labels)) != 32 or len(labels) != 32 or any(not 1 <= i <= RANK for i in labels):
        raise ValueError("Expected 16 disjoint pairs of published term labels")
    data = json.loads((ROOT / "trace-witnesses.json").read_text(encoding="utf-8"))
    loops = {int(label): reshape([Fraction(entry, 4) for entry in row])
             for label, row in data.items()}
    if set(loops) != set(labels) or any(len(row) != N * N for row in data.values()):
        raise ValueError("Expected one 4x4 matrix per term in the certificate")

    if args.source_dir is not None:
        left, right, output = source_matrices(args.source_dir, "rational", DIGESTS)
        verify_identity(left, right, output)
        u, v, w = ([reshape(row) for row in matrix] for matrix in (left, right, output))
        for label, loop in loops.items():
            i = label - 1
            if multiply(multiply(u[i], v[i]), transpose(w[i])) != loop:
                raise ValueError(f"Certificate matrix for term {label} differs from source")
        print("Verified 4,096 tensor coefficients and source correspondence.")
        if args.payload:
            payload = dict(m=N, k=N, n=N, U=u, V=v, W=w)
            args.payload.write_text(json.dumps(payload, default=str) + "\n", encoding="utf-8")

    for i, j in PAIRS:
        value = trace_product(loops[i], loops[j])
        if value != Fraction(1, 2):
            raise ValueError(f"Pair {(i, j)}: expected 1/2, got {value}")
        print(f"({i:2d}, {j:2d}): {value}")
    print("Verified all 16 disjoint trace witnesses.")
    if args.canonical_dir is not None:
        check_sharpness(args.canonical_dir, (left, right, output))


if __name__ == "__main__":
    main()
