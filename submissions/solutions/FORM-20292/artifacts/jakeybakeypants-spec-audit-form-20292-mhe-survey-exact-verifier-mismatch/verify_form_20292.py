from fractions import Fraction as F

# FORM-20292 audit: the catalog entry wraps a survey on Moving Horizon Estimation
# (doi 10.1002/acs.3127) but states no concrete problem. It is paired with
# tier1_formal / exact_numeric_verifier / 'zero approximation'.
# Demonstration 1: a trivially TRUE exact-rational 'MHE' claim (MHE with Kalman
#   arrival cost == Kalman filter) passes a zero-approximation check, yet resolves
#   none of the survey's open problems (nonlinear, constrained, stability, ...).
# Demonstration 2: the spec leaves horizon / arrival cost / prior weight
#   unspecified, so 'the MHE estimate' is not identifiable; different admissible
#   choices give different exact numbers for the same data.
# Demonstration 3: float evaluation of the same quantity is not exactly equal,
#   so 'zero approximation' cannot apply to realistic MHE problems.

def solve(H, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(H)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n + 1):
                M[r][c] -= f * M[i][c]
    x = [0] * n
    for i in reversed(range(n)):
        s = M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / M[i][i]
    return x

def kalman(a, c, Q, R, x0, P0, ys):
    xp, Pp, xf, Pf = [x0], [P0], [], []
    for k, y in enumerate(ys):
        K = Pp[k] * c / (c * c * Pp[k] + R)
        xf.append(xp[k] + K * (y - c * xp[k]))
        Pf.append((1 - K * c) * Pp[k])
        xp.append(a * xf[k])
        Pp.append(a * a * Pf[k] + Q)
    return xp, Pp, xf, Pf

def mhe_last(a, c, Q, R, xbar, P, yw):
    n = len(yw)
    H = [[0 * a for _ in range(n)] for _ in range(n)]
    b = [0 * a for _ in range(n)]
    H[0][0] += 1 / P
    b[0] += xbar / P
    for j in range(n - 1):
        H[j][j] += a * a / Q
        H[j + 1][j + 1] += 1 / Q
        H[j][j + 1] -= a / Q
        H[j + 1][j] -= a / Q
    for j in range(n):
        H[j][j] += c * c / R
        b[j] += c * yw[j] / R
    return solve(H, b)[-1]

def make_data(T, seed):
    s = seed
    ys = []
    x = F(1)
    for _ in range(T):
        s = (1103515245 * s + 12345) % (2 ** 31)
        w = F((s >> 8) % 21 - 10, 50)
        s = (1103515245 * s + 12345) % (2 ** 31)
        v = F((s >> 8) % 21 - 10, 20)
        x = F(9, 10) * x + w
        ys.append(F(3, 2) * x + v)
    return ys

a, c, Q, R = F(9, 10), F(3, 2), F(1, 25), F(1, 10)
x0, P0 = F(0), F(2)
T = 14
N = 3
ys = make_data(T, 7)
xp, Pp, xf, Pf = kalman(a, c, Q, R, x0, P0, ys)

print('=== Demo 1: exact-rational check with zero approximation passes trivially ===')
exact_ok = 0
for k in range(N, T):
    s = k - N
    est = mhe_last(a, c, Q, R, xp[s], Pp[s], ys[s:k + 1])
    if est == xf[k]:
        exact_ok += 1
print('steps where MHE(Kalman arrival cost, N=%d) == Kalman EXACTLY (Fraction): %d/%d' % (N, exact_ok, T - N))
assert exact_ok == T - N
print('=> a zero-approximation exact verifier accepts this; no open MHE problem is addressed.')

print()
print('=== Demo 2: unspecified horizon/arrival cost => estimate not identifiable ===')
k = T - 1
vals = {}
for Nn in (1, 3, 5):
    s = k - Nn
    vals[('kalman-arrival', Nn)] = mhe_last(a, c, Q, R, xp[s], Pp[s], ys[s:k + 1])
    vals[('fixed-P0-prior', Nn)] = mhe_last(a, c, Q, R, xp[s], P0, ys[s:k + 1])
for key, v in vals.items():
    print('%-28s -> %s  (~%.12f)' % (str(key), v, float(v)))
distinct = len(set(vals.values()))
print('distinct exact values for same data, same model, all called MHE: %d' % distinct)
assert distinct >= 4

print()
print('=== Demo 3: float evaluation vs exact (zero approximation unattainable in practice) ===')
af, cf, Qf, Rf = float(a), float(c), float(Q), float(R)
xpf, Ppf, xff, Pff = kalman(af, cf, Qf, Rf, float(x0), float(P0), [float(y) for y in ys])
maxdiff = 0.0
nonzero = 0
for k in range(N, T):
    s = k - N
    est = mhe_last(af, cf, Qf, Rf, xpf[s], Ppf[s], [float(y) for y in ys[s:k + 1]])
    d = abs(est - float(xf[k]))
    maxdiff = max(maxdiff, d)
    if est != float(xf[k]):
        nonzero += 1
print('float MHE vs exact Kalman: steps with nonzero difference = %d/%d, max |diff| = %.3e' % (nonzero, T - N, maxdiff))
print('Nonlinear/constrained MHE (the survey topic) has no rational closed form, so exact_numeric_verifier cannot certify it.')

print()
print('RESULT: tier1_formal/exact_numeric_verifier is mismatched with a survey topic that has no concrete formal target; trivial exact claims pass and the target quantity is unidentifiable.')
