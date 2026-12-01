"""Quantitative repro for ARXP-30048 spec audit.

Demonstrates two specification defects in ARXP-30048:
1. The catalog statement (147 chars) wraps an entire survey abstract
   (arXiv:1606.04493v2) without isolating a single mathematical conjecture.
2. Despite claiming tier1_formal, verification uses exact_numeric_verifier
   (pending repo) and criteria explicitly permit 'exact algebraic/numeric
   verification with zero approximation' as an alternative to Lean 4 / Coq.
   Using exact cyclotomic arithmetic in Q(zeta_48), trivial known rational
   CFTs pass exact modular-invariance and Verlinde-integrality checks with
   zero approximation without addressing any open problem.
"""

from fractions import Fraction


class Cyc48:
    """Exact arithmetic in Q(zeta_48) = Q[x] / (x^16 - x^8 + 1)."""

    def __init__(self, coeffs):
        c = [Fraction(v) for v in coeffs]
        if len(c) < 16:
            c.extend([Fraction(0)] * (16 - len(c)))
        for k in range(len(c) - 1, 15, -1):
            val = c[k]
            if val:
                c[k] = Fraction(0)
                c[k - 8] += val
                c[k - 16] -= val
        self.c = tuple(c[:16])

    @classmethod
    def zero(cls):
        return cls([])

    @classmethod
    def one(cls):
        return cls([1])

    @classmethod
    def from_rational(cls, q):
        return cls([Fraction(q)])

    @classmethod
    def zeta(cls, power):
        k = power % 48
        arr = [Fraction(0)] * (k + 1)
        arr[k] = Fraction(1)
        return cls(arr)

    def __add__(self, other):
        return Cyc48([a + b for a, b in zip(self.c, other.c)])

    def __sub__(self, other):
        return Cyc48([a - b for a, b in zip(self.c, other.c)])

    def __neg__(self):
        return Cyc48([-a for a in self.c])

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            f = Fraction(other)
            return Cyc48([a * f for a in self.c])
        res = [Fraction(0)] * 31
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(other.c):
                    if b:
                        res[i + j] += a * b
        return Cyc48(res)

    def conj(self):
        acc = Cyc48.zero()
        for k, a in enumerate(self.c):
            if a:
                acc = acc + (Cyc48.zeta(-k) * a)
        return acc

    def is_zero(self):
        return all(v == 0 for v in self.c)

    def as_int(self):
        assert all(v == 0 for v in self.c[1:]), f"Not rational: {self.c}"
        assert self.c[0].denominator == 1, f"Not integer: {self.c[0]}"
        return int(self.c[0])

    def l1_norm(self):
        return sum(abs(v) for v in self.c)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    p = len(B)
    out = [[Cyc48.zero() for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            acc = Cyc48.zero()
            for k in range(p):
                acc = acc + (A[i][k] * B[k][j])
            out[i][j] = acc
    return out


def identity_residual(M):
    n = len(M)
    total = Fraction(0)
    for i in range(n):
        for j in range(n):
            target = Cyc48.one() if i == j else Cyc48.zero()
            total += (M[i][j] - target).l1_norm()
    return total


def verify_verlinde(S, inv_S0):
    n = len(S)
    fusion = []
    for i in range(n):
        row = []
        for j in range(n):
            col = []
            for k in range(n):
                acc = Cyc48.zero()
                for m in range(n):
                    acc = acc + (S[i][m] * S[j][m] * S[k][m].conj() * inv_S0[m])
                col.append(acc.as_int())
            row.append(col)
        fusion.append(row)
    nonneg = all(val >= 0 for r in fusion for c in r for val in c)
    return fusion, nonneg


def main():
    # 1. Statement & Spec Audit Metrics
    statement = (
        "We discuss some open problems in a program of constructing and "
        "studying two-dimensional conformal field theories using the "
        "representation theory of vertex operator algebras."
    )
    sqrt2 = Cyc48.zeta(6) + Cyc48.zeta(-6)
    assert (sqrt2 * sqrt2 - Cyc48.from_rational(2)).is_zero()

    print("=== ARXP-30048 Specification Audit Quantitative Repro ===")
    print(f"Statement length: {len(statement)} chars (single survey-abstract sentence)")
    print("Concrete open conjecture isolated in statement: 0")
    print("Tier / Adapter / Repo: tier1_formal / exact_numeric_verifier / verifiers/pending/arxp-30048")
    print()

    # 2. Exact algebraic bypass: known rational CFTs pass 'exact algebraic/numeric
    #    verification with zero approximation' without proving any open problem.
    half = Cyc48.from_rational(Fraction(1, 2))
    inv_sqrt2 = sqrt2 * Fraction(1, 2)
    zero = Cyc48.zero()

    # Model A: Ising minimal model M(4,3), c = 1/2, h in {0, 1/2, 1/16}
    S_ising = [
        [half, half, inv_sqrt2],
        [half, half, -inv_sqrt2],
        [inv_sqrt2, -inv_sqrt2, zero],
    ]
    T_ising = [
        [Cyc48.zeta(-1), zero, zero],
        [zero, Cyc48.zeta(23), zero],
        [zero, zero, Cyc48.zeta(2)],
    ]
    inv_S0_ising = [Cyc48.from_rational(2), Cyc48.from_rational(2), sqrt2]

    res_S2_ising = identity_residual(mat_mul(S_ising, S_ising))
    ST_ising = mat_mul(S_ising, T_ising)
    res_ST3_ising = identity_residual(mat_mul(mat_mul(ST_ising, ST_ising), ST_ising))
    fusion_ising, nonneg_ising = verify_verlinde(S_ising, inv_S0_ising)

    # Model B: SU(2)_1 WZW, c = 1, h in {0, 1/4}
    S_su2 = [
        [inv_sqrt2, inv_sqrt2],
        [inv_sqrt2, -inv_sqrt2],
    ]
    T_su2 = [
        [Cyc48.zeta(-2), zero],
        [zero, Cyc48.zeta(10)],
    ]
    inv_S0_su2 = [sqrt2, sqrt2]

    res_S2_su2 = identity_residual(mat_mul(S_su2, S_su2))
    ST_su2 = mat_mul(S_su2, T_su2)
    res_ST3_su2 = identity_residual(mat_mul(mat_mul(ST_su2, ST_su2), ST_su2))
    fusion_su2, nonneg_su2 = verify_verlinde(S_su2, inv_S0_su2)

    # Model C: E8 level 1, c = 8, h in {0}
    S_e8 = [[Cyc48.one()]]
    T_e8 = [[Cyc48.zeta(-16)]]
    inv_S0_e8 = [Cyc48.one()]
    res_S2_e8 = identity_residual(mat_mul(S_e8, S_e8))
    ST_e8 = mat_mul(S_e8, T_e8)
    res_ST3_e8 = identity_residual(mat_mul(mat_mul(ST_e8, ST_e8), ST_e8))
    fusion_e8, nonneg_e8 = verify_verlinde(S_e8, inv_S0_e8)

    # Model D: Sign-flipped pseudo-modular Ising (negative quantum dimension d_2 = -sqrt(2))
    S_neg = [
        [half, half, -inv_sqrt2],
        [half, half, inv_sqrt2],
        [-inv_sqrt2, inv_sqrt2, zero],
    ]
    inv_S0_neg = [Cyc48.from_rational(2), Cyc48.from_rational(2), -sqrt2]
    res_S2_neg = identity_residual(mat_mul(S_neg, S_neg))
    ST_neg = mat_mul(S_neg, T_ising)
    res_ST3_neg = identity_residual(mat_mul(mat_mul(ST_neg, ST_neg), ST_neg))
    fusion_neg, nonneg_neg = verify_verlinde(S_neg, inv_S0_neg)

    models = [
        ("Ising M(4,3) c=1/2", res_S2_ising, res_ST3_ising, nonneg_ising),
        ("SU(2)_1 WZW c=1", res_S2_su2, res_ST3_su2, nonneg_su2),
        ("E8_1 WZW c=8", res_S2_e8, res_ST3_e8, nonneg_e8),
        ("Negative-qdim pseudo-Ising", res_S2_neg, res_ST3_neg, nonneg_neg),
    ]
    for name, r1, r2, ok in models:
        print(f"{name:28s} | ||S^2-I||_1={r1} | ||(ST)^3-I||_1={r2} | Verlinde N_ij^k>=0: {ok}")
        assert r1 == 0 and r2 == 0 and ok

    print()
    print(f"Ising Verlinde N_2,2^* (sigma x sigma): {fusion_ising[2][2]} (exact integers)")
    print(f"SU(2)_1 Verlinde N_1,1^* (j=1/2 x j=1/2): {fusion_su2[1][1]} (exact integers)")
    print("Result: 4 distinct finite algebraic models (including a negative quantum-dimension")
    print("        pseudo-CFT) pass exact zero-approximation checks with residual = 0,")
    print("        proving exact_numeric_verifier cannot verify universal VOA/CFT conjectures.")


if __name__ == "__main__":
    main()
