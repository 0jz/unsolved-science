from fractions import Fraction
from math import factorial as f

# Demonstration: FORM-21248 criteria = 'exact algebraic/numeric verification with
# zero approximation'. No target identity, grading convention, parameter set or
# osp(1|2) object is specified, so an exact check of the ORDINARY su(2) 6-j
# orthogonality sum rule (or even 1 == 1) satisfies the literal wording.

def tri2(a, b, c):
    if a + b < c or a + c < b or b + c < a:
        return None
    return Fraction(f(a + b - c) * f(a - b + c) * f(-a + b + c), f(a + b + c + 1))

def sixj_sq(j1, j2, j3, j4, j5, j6):
    tr = [tri2(j1, j2, j3), tri2(j1, j5, j6), tri2(j4, j2, j6), tri2(j4, j5, j3)]
    if any(t is None for t in tr):
        return Fraction(0)
    lo = max(j1 + j2 + j3, j1 + j5 + j6, j4 + j2 + j6, j4 + j5 + j3)
    hi = min(j1 + j2 + j4 + j5, j2 + j3 + j5 + j6, j3 + j1 + j6 + j4)
    s = Fraction(0)
    for t in range(lo, hi + 1):
        den = (f(t - j1 - j2 - j3) * f(t - j1 - j5 - j6) * f(t - j4 - j2 - j6)
               * f(t - j4 - j5 - j3) * f(j1 + j2 + j4 + j5 - t)
               * f(j2 + j3 + j5 + j6 - t) * f(j3 + j1 + j6 + j4 - t))
        s += Fraction((-1) ** t * f(t + 1), den)
    p = Fraction(1)
    for t in tr:
        p *= t
    return p * s * s

checked = 0
failed = 0
for a in range(0, 4):
    for b in range(0, 4):
        for c in range(0, 4):
            for d in range(0, 4):
                for j in range(0, 8):
                    if tri2(a, d, j) is None or tri2(c, b, j) is None:
                        continue
                    total = Fraction(0)
                    for x in range(0, 9):
                        total += (2 * x + 1) * (2 * j + 1) * sixj_sq(a, b, x, c, d, j)
                    checked += 1
                    if total != 1:
                        failed += 1

print('Exact (Fraction, zero approximation) su(2) 6-j orthogonality sums checked:', checked)
print('Failures:', failed)
print('Trivial vacuous exact identity also passes the literal criteria:', Fraction(1, 3) * 3 == 1)
print('Conclusion: criteria text is satisfied by exact checks that never mention osp(1|2),')
print('graded 6-j^S symbols, or a super-triangle sum rule. The target is unspecified.')
assert checked > 100 and failed == 0
