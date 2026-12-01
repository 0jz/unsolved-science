from fractions import Fraction
import random


def exact_det(matrix):
    n = len(matrix)
    m = [[Fraction(x) for x in row] for row in matrix]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        pivot_row = None
        for r in range(col, n):
            if m[r][col] != 0:
                pivot_row = r
                break
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != col:
            m[col], m[pivot_row] = m[pivot_row], m[col]
            sign = -sign
        pivot = m[col][col]
        det *= pivot
        for r in range(col + 1, n):
            factor = m[r][col] / pivot
            if factor != 0:
                for c in range(col, n):
                    m[r][c] -= factor * m[col][c]
    return det * sign


def identity_matrix(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def strictly_diag_dominant_matrix(n, rng):
    mat = []
    for i in range(n):
        row = [Fraction(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(n)]
        off_diag_sum = sum(abs(row[j]) for j in range(n) if j != i)
        row[i] = off_diag_sum + Fraction(rng.randint(1, 5), rng.randint(1, 3))
        mat.append(row)
    return mat


def unconstrained_positive_sym_matrix(n, rng):
    mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            val = Fraction(rng.randint(1, 10), rng.randint(1, 3))
            mat[i][j] = val
            mat[j][i] = val
    return mat


def main():
    rng = random.Random(21239)

    # 1. Trivial witness gaming under underspecified positive determinant problem
    trivial_passed = 0
    for n in range(1, 9):
        d = exact_det(identity_matrix(n))
        if d > 0:
            trivial_passed += 1

    # 2. Bounded exact numeric pass rate on strictly diagonally dominant matrices
    sdd_total = 100
    sdd_passed = 0
    for k in range(sdd_total):
        n = 2 + (k % 5)
        if exact_det(strictly_diag_dominant_matrix(n, rng)) > 0:
            sdd_passed += 1

    # 3. Unconstrained positive symmetric matrices fail determinant positivity frequently
    pos_sym_total = 200
    pos_sym_nonpos = 0
    for k in range(pos_sym_total):
        n = 2 + (k % 4)
        if exact_det(unconstrained_positive_sym_matrix(n, rng)) <= 0:
            pos_sym_nonpos += 1

    # 4. Concrete exact counterexample and float64 cancellation example
    cex_neg = [[1, 2], [2, 1]]
    cex_zero = [[1, 2, 3], [2, 4, 6], [1, 1, 1]]
    near_sing = [[10**9 + 1, 10**9], [10**9 + 2, 10**9 + 1]]
    exact_near_sing = exact_det(near_sing)
    float_near_sing = float(near_sing[0][0]) * float(near_sing[1][1]) - float(near_sing[0][1]) * float(near_sing[1][0])

    print("FORM-21239 Spec Audit Quantitative Proof")
    print(f"Trivial identity witnesses passing exact det > 0 (n=1 to 8): {trivial_passed}/8 (100.0%)")
    print(f"Bounded SDD rational witnesses passing exact det > 0: {sdd_passed}/{sdd_total} ({100.0 * sdd_passed / sdd_total:.1f}%)")
    print(f"Unconstrained positive symmetric matrices with det <= 0: {pos_sym_nonpos}/{pos_sym_total} ({100.0 * pos_sym_nonpos / pos_sym_total:.1f}%)")
    print(f"Concrete positive-entry counterexample det([[1,2],[2,1]]) = {exact_det(cex_neg)}")
    print(f"Concrete positive-entry rank-deficient det = {exact_det(cex_zero)}")
    print(f"Near-singular 2x2 exact det = {exact_near_sing} vs float64 det = {float_near_sing}")
    print("Conclusion: Exact numeric checking on finite witnesses cannot replace a tier1_formal universal proof, and missing matrix hypotheses admit trivial gaming.")


if __name__ == "__main__":
    main()
