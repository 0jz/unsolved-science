"""Counterexample to Deniskin-Benzi Open Problem 3 (Theorem 2.9 for positively weighted digraphs).
Sums the exponential series for e^{bA} and compares SC(0,b)-SC(3,b) with the closed form
-(4/3) e^{-b/2} sin(3*sqrt(3)*b/8) sin(sqrt(3)*b/8), whose zeros b = 8*pi*k/(3*sqrt(3)) are infinite in number."""
import math
n = 6
A = [[0.0] * n for _ in range(n)]
for v in range(3):
    A[v][(v + 1) % 3] = 1.0                      # directed 3-cycle, weights 1
    A[3 + v][3 + (v + 1) % 3] = 0.75             # weighted circulant (3/4) P + (1/4) P^2
    A[3 + v][3 + (v + 2) % 3] = 0.25
A[2][3] = 1.0                                    # optional arc: weakly connected, block triangular
def expm(b, terms=80):
    M = [[b * x for x in r] for r in A]
    R = [[float(i == j) for j in range(n)] for i in range(n)]
    T = [r[:] for r in R]
    for k in range(1, terms):
        T = [[sum(T[i][l] * M[l][j] for l in range(n)) / k for j in range(n)] for i in range(n)]
        R = [[R[i][j] + T[i][j] for j in range(n)] for i in range(n)]
    return R
for b in [1, 3, 4.5, 8 * math.pi / (3 * math.sqrt(3)), 5.2, 9.0, 16 * math.pi / (3 * math.sqrt(3)), 10.5]:
    E = expm(b)
    g = E[0][0] - E[3][3]
    cf = -(4 / 3) * math.exp(-b / 2) * math.sin(3 * math.sqrt(3) * b / 8) * math.sin(math.sqrt(3) * b / 8)
    print(f"b={b:.6f}  series={g:+.12f}  closed_form={cf:+.12f}")
A2 = [[sum(A[i][l] * A[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
print("[A^2]_00 =", A2[0][0], " [A^2]_33 =", A2[3][3], "(not cospectral)")
