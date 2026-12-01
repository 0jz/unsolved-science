from fractions import Fraction as F
from itertools import product

# ---------- Part 1: literal reading (power basis of K over Q) is trivial ----------
# K = Q(sqrt2, sqrt3), alpha = sqrt2 + sqrt3. Coordinates in basis {1, s2, s3, s6}.
def det(M):
    n = len(M)
    M = [[F(x) for x in r] for r in M]
    d = F(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None:
            return F(0)
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n):
                M[r][c] -= f * M[i][c]
    return d

powers = [(1, 0, 0, 0), (0, 1, 1, 0), (5, 0, 0, 2), (0, 11, 9, 0)]  # 1, a, a^2, a^3
d1 = det(powers)
print("Part 1: det[1,a,a^2,a^3] in Q-basis of Q(sqrt2,sqrt3) =", d1, "(nonzero => Q-power basis exists)")
assert d1 != 0
print("  By the primitive element theorem EVERY number field has a Q-power basis,")
print("  so the literal statement 'has SOME power basis' is answered by 'all of them'.")

# ---------- Part 2: integral reading (O_K = Z[theta]) is a different, non-trivial problem ----------
# Dedekind's cubic field: f = x^3 - x^2 - 2x - 8, disc(f) = -2012 = 2^2 * (-503), disc(K) = -503.
a, b, c = -1, -2, -8
disc_f = a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c
print("Part 2: disc(f) =", disc_f, "= 4 *", disc_f // 4)

def mul(p, q):
    r = [F(0)] * 5
    for i in range(3):
        for j in range(3):
            r[i + j] += p[i] * q[j]
    # x^4 = 3x^2+10x+8 ; x^3 = x^2+2x+8
    r[2] += 3 * r[4]; r[1] += 10 * r[4]; r[0] += 8 * r[4]; r[4] = F(0)
    r[2] += r[3]; r[1] += 2 * r[3]; r[0] += 8 * r[3]; r[3] = F(0)
    return r[:3]

def coords(p):
    # integral basis w0=1, w1=alpha, w2=(alpha^2+alpha)/2 ; alpha^2 = 2*w2 - alpha
    return (p[0], p[1] - p[2], 2 * p[2])

vals = set()
R = 25
for bb, cc in product(range(-R, R + 1), repeat=2):
    if (bb, cc) == (0, 0):
        continue
    # theta = bb*alpha + cc*w2 = (bb + cc/2)*alpha + (cc/2)*alpha^2 (constant term irrelevant)
    th = [F(0), F(bb) + F(cc, 2), F(cc, 2)]
    th2 = mul(th, th)
    M = [coords([F(1), F(0), F(0)]), coords(th), coords(th2)]
    idx = abs(det(M))
    assert idx.denominator == 1
    vals.add(int(idx))
nz = sorted(v for v in vals if v > 0)
print("  searched (b,c) in [-%d,%d]^2; smallest nonzero index [O_K:Z[theta]] =" % (R, R), nz[0])
print("  all indices even:", all(v % 2 == 0 for v in vals), "; index 1 attained:", 1 in vals)
assert nz[0] == 2 and all(v % 2 == 0 for v in vals)
print("Conclusion: the spec never says whether 'power basis' is over Q (trivially all fields)")
print("or integral (O_K = Z[theta], monogenic fields, genuinely open; Dedekind's field is NOT monogenic).")
print("A verifier-accepted 'characterization' is ambiguous: 'all fields' is a valid proof of the literal statement.")
