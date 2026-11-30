"""Exact qubit witnesses for the AMPS conditional-entropy assumption map."""
from fractions import Fraction
from itertools import product


def bit_tuple(i, n):
    return tuple((i >> (n - j - 1)) & 1 for j in range(n))


def partial_trace(rho, keep, n):
    """Keep the named tensor factors of a 2**n square density matrix."""
    out = [[Fraction(0) for _ in range(2**len(keep))] for _ in range(2**len(keep))]
    for i, j in product(range(2**n), repeat=2):
        a, b = bit_tuple(i, n), bit_tuple(j, n)
        if all(a[k] == b[k] for k in range(n) if k not in keep):
            def index(bits):
                result = 0
                for k in keep:
                    result = 2*result + bits[k]
                return result
            out[index(a)][index(b)] += rho[i][j]
    return out


def flat_entropy(rho):
    """For the states in this test prove rho² = rho/r, then return log2(r)."""
    n = len(rho)
    assert all(rho[i][j] == rho[j][i] for i, j in product(range(n), repeat=2))
    assert sum(rho[i][i] for i in range(n)) == 1
    square = [[sum(rho[i][k] * rho[k][j] for k in range(n))
               for j in range(n)] for i in range(n)]
    rank = 1 / sum(square[i][i] for i in range(n))
    assert all(square[i][j] * rank == rho[i][j] for i, j in product(range(n), repeat=2))
    assert rank.denominator == 1
    r = int(rank)
    assert r > 0 and r & (r-1) == 0
    return r.bit_length() - 1


def bell(branches):
    """The equal superposition over two distinct computational-basis states."""
    return [[Fraction(int(i in branches and j in branches), 2) for j in range(8)]
            for i in range(8)]


def conditional_pair(branches):
    rho = bell(branches)
    def entropy(*keep):
        return flat_entropy(partial_trace(rho, keep, 3))
    # Factors are R, B, C in that order.
    return entropy(0, 1) - entropy(0), entropy(1, 2) - entropy(2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    radiation = conditional_pair([0b000, 0b110])
    interior = conditional_pair([0b000, 0b011])
    assert radiation == (-1, 1) and interior == (1, -1)
    print("Bell pair RB with independent C:", radiation)
    print("Bell pair BC with independent R:", interior)
    # Encode logical C in the repetition subspace of the two radiation qubits.
    # Here the three physical factors are B, R1, R2.
    encoded = bell([0b000, 0b111])
    physical = flat_entropy(encoded) - flat_entropy(partial_trace(encoded, (1, 2), 3))
    assert physical == -1
    print("Bell pair with C encoded in R1,R2: H(B | R1,R2) =", physical)
