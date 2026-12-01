import math

# MATH-10038 states: 'do algebraic curves of genus g>=2 over number fields K have at most
# some bounded number N(K,g) of K-rational points?'
# The statement never requires the curve to be smooth, projective and geometrically
# integral, and never says whether 'genus' is arithmetic or geometric.
# Literal reading: false, with trivial counterexamples.
#
# Counterexample over K=Q: the irreducible plane quartic C: y^4 = x^3 z.
#   - plane quartic => arithmetic genus (4-1)(4-2)/2 = 3 >= 2
#   - singular only at [0:0:1] (a unibranch singularity), so it is not smooth
#   - birational to P^1 via [s:t] -> [s^4 : s^3 t : t^4], inverse (x:y:z) -> y/x
#   - therefore it has infinitely many Q-points, with no bound N(Q,3)

def F(x, y, z):
    return y**4 - x**3 * z

def norm(v):
    g = math.gcd(math.gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    v = tuple(c // g for c in v)
    for c in v:
        if c != 0:
            if c < 0:
                v = tuple(-a for a in v)
            break
    return v

def points(B):
    pts = set()
    for s in range(-B, B + 1):
        for t in range(-B, B + 1):
            if math.gcd(abs(s), abs(t)) != 1:
                continue
            v = (s**4, s**3 * t, t**4)
            assert F(*v) == 0
            pts.add(norm(v))
    return pts

d = 4
print('Plane curve y^4 = x^3 z: degree', d, ' arithmetic genus =', (d - 1) * (d - 2) // 2)

# singular point check: grad F = (-3x^2 z, 4y^3, -x^3) vanishes at [0:0:1]
x, y, z = 0, 0, 1
print('F=0 at [0:0:1]:', F(x, y, z) == 0, ' gradient =', (-3 * x * x * z, 4 * y**3, -x**3), '(singular)')

# birationality: y/x recovers t/s on the affine chart s != 0
for s, t in [(1, 5), (2, 3), (7, -4)]:
    X, Y, Z = s**4, s**3 * t, t**4
    assert Y * s == X * t
print('Inverse map y/x = t/s verified, so the geometric genus is 0 and the map is birational to P^1')

prev = 0
for B in (5, 10, 20, 40, 80):
    n = len(points(B))
    print(f'|s|,|t| <= {B:3d}: {n:6d} distinct Q-points on y^4=x^3 z (all verified F=0)')
    assert n > prev
    prev = n

# second example: a reducible curve x*y*z*(x+y+z)=0 (4 lines)
# has arithmetic genus 3 and infinitely many Q-points
def count_lines(H):
    S = set()
    for a in range(-H, H + 1):
        for b in range(-H, H + 1):
            if (a, b) == (0, 0):
                continue
            for v in ((0, a, b), (a, 0, b), (a, b, 0), (a, b, -a - b)):
                if v != (0, 0, 0):
                    S.add(norm(v))
    return len(S)

for H in (10, 20, 40):
    print(f'4 lines, H={H}: {count_lines(H)} distinct Q-points on xyz(x+y+z)=0')

print('CONCLUSION: the literal statement has no uniform N(Q,g) for g>=2 once smoothness/integrality is dropped.')
print('The spec needs: smooth projective geometrically integral curves, with genus defined as geometric genus.')
