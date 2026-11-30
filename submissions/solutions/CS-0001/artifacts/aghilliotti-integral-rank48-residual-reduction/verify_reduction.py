#!/usr/bin/env python3
"""Verify the 8×8×8 residual of the 32 integral canonical summands."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


PINS = {
    "L": "acd034de1ccd02570d41b098827666f062346eccc8eceea9b352e292391d05fa",
    "R": "bde98dc3051e8109bf1c2de5c30dbd671345d39acd6c5c2d1cc3c7c1256777b8",
    "P": "fcd97838986bf12d7704723335a1cc72effe337dfede46ed9558ed094d772a0d",
}


def read_canonical(source_dir):
    matrices = []
    for mode in "LRP":
        raw = (source_dir / f"4x4x4_48_canonical_{mode}.sms").read_bytes()
        if sha256(raw).hexdigest() != PINS[mode]:
            raise ValueError(f"Unexpected canonical {mode} matrix bytes")
        data = [row.split() for row in raw.decode().splitlines()
                if row.strip() and not row.startswith("#")]
        matrix = [[Fraction(0) for _ in range(16)] for _ in range(48)]
        for a, b, value in data[1:-1]:
            i, j = int(a) - 1, int(b) - 1
            if mode == "P":
                i, j = j, i
            matrix[i][j] = Fraction(value)
        matrices.append(matrix)
    return matrices


def check_reduction(source_dir):
    path = Path(__file__).with_name("residual_8x8x8.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    embeds = data["embeddings"]
    projections = data["projections"]
    core = data["core_entries"]
    if len(core) != 56 or len({(a, b, c) for a, b, c, _ in core}) != 56:
        raise ValueError("Expected 56 distinct nonzero core entries")
    if any(len(row) != 4 for row in core) or any(
        any(type(k) is not int or not 0 <= k < 8 for k in row[:3])
        or type(row[3]) is not int or abs(row[3]) != 1 for row in core
    ):
        raise ValueError("Expected a ternary 8×8×8 core")
    for embedding, projection in zip(embeds, projections, strict=True):
        for i, j in product(range(8), repeat=2):
            entry = sum(projection[i][k] * embedding[k][j] for k in range(16))
            if entry != (i == j):
                raise ValueError("Projection is not an integer left inverse")

    matrices = read_canonical(source_dir)
    retained = [
        tuple([int(x) for x in row] for row in term)
        for term in zip(*matrices)
        if all(x.denominator == 1 for row in term for x in row)
    ]
    if len(retained) != 32:
        raise ValueError("Expected 32 summands with integer factors")
    for i, j, k in product(range(16), repeat=3):
        a, b = divmod(i, 4)
        c, d = divmod(j, 4)
        e, f = divmod(k, 4)
        target = int(a == e and b == c and d == f)
        reconstructed = sum(u[i] * v[j] * w[k] for u, v, w in retained)
        reconstructed += sum(embeds[0][i][p] * embeds[1][j][q] * embeds[2][k][r] * v
                             for p, q, r, v in core)
        if reconstructed != target:
            raise ValueError(f"Residual embedding mismatch at {(i, j, k)}")
    print("Verified 32 integral summands, three integer split embeddings, and all 4,096 coefficients.")
    return retained, embeds, core


def lift(retained, embeds, core, terms, output):
    if not isinstance(terms, list) or len(terms) > 17 or any(
        len(term) != 3 or any(len(row) != 8 or any(type(x) is not int for x in row) for row in term)
        for term in terms
    ):
        raise ValueError("Expected at most 17 triples of length-8 integer vectors")

    entries = {(a, b, c): v for a, b, c, v in core}
    for a, b, c in product(range(8), repeat=3):
        if sum(u[a] * v[b] * w[c] for u, v, w in terms) != entries.get((a, b, c), 0):
            raise ValueError(f"Candidate 8×8×8 tensor mismatch at {(a, b, c)}")
    all_terms = retained + [
        tuple([sum(a * b for a, b in zip(row, factor)) for row in embedding]
              for embedding, factor in zip(embeds, term))
        for term in terms
    ]
    payload = {"m": 4, "k": 4, "n": 4}
    for mode, factors in zip("UVW", zip(*all_terms)):
        payload[mode] = [[vec[k:k + 4] for k in range(0, 16, 4)] for vec in factors]
    output.write_text(json.dumps(payload) + "\n", encoding="utf-8")
    print(f"Lifted a valid {len(all_terms)}-term integral decomposition.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source_dir", type=Path, help="pinned canonical PLinOpt SMS files")
    parser.add_argument("--candidate", type=Path, help="optional JSON list of residual summand triples")
    parser.add_argument("--payload", type=Path, help="unified Unsolved tensor JSON output")
    args = parser.parse_args()
    if bool(args.candidate) != bool(args.payload):
        parser.error("--candidate and --payload must be supplied together")

    retained, embeds, core = check_reduction(args.source_dir)
    if args.candidate:
        lift(retained, embeds, core, json.loads(args.candidate.read_text()), args.payload)


if __name__ == "__main__":
    main()
