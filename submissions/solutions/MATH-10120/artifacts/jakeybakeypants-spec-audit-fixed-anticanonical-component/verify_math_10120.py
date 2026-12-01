from collections import Counter

# Cox variables: u0, u1, y, z, t0, t1 on F_4 x P^1.
# The first four variables have degrees (1,0,0), (1,0,0),
# (0,1,0), (4,1,0); the last two have degree (0,0,1).
def degree(m):
    a, b, c, d, e, f = m
    return (a + b + 4*d, c + d, e + f)

# The anticanonical class is the sum of the six variable degrees.
target = (6, 2, 2)
monomials = []
for d in range(3):
    c = 2 - d
    for a in range(6 - 4*d + 1):
        b = 6 - 4*d - a
        for e in range(3):
            monomials.append((a, b, c, d, e, 2-e))
assert all(degree(m) == target for m in monomials)
counts = Counter(m[2] for m in monomials)
assert counts == {1: 9, 2: 21}

# Remove the forced factor y and restrict the residual section to y=0.
# After removing the common z factor on that surface, this is precisely
# the full space of bidegree (2,2) forms in the two pairs of base variables.
restriction = {(a, b, e, f) for a, b, c, d, e, f in monomials if c == 1}
assert restriction == {(a, 2-a, e, 2-e) for a in range(3) for e in range(3)}

# Exact sample: y^2*u0^6*t0^2 + y*z*u0*u1*t0^2.
# On u0=z=t0=1, use (u,y,t)=(u1,y,t1).
sample = [(6, 0, 2, 0, 2, 0), (1, 1, 1, 1, 2, 0)]
assert all(m in monomials for m in sample)
chart = Counter((m[1], m[2], m[5]) for m in sample)
assert chart == {(0, 2, 0): 1, (1, 1, 0): 1}
assert len(chart) == 2 and all(sum(m) == 2 for m in chart)
# y and (u+y) both vanish at the origin and neither lies in the
# local principal ideal of their product (each has order 1, not 2).
print(f'Anticanonical basis: {len(monomials)} monomials; {counts[0]} avoid y; {counts[1]} are divisible by y exactly once.')
print(f'Residual restriction to y=0: {len(restriction)} basis monomials of bidegree (2,2).')
print('Any nonzero residual restriction vanishes on some fiber of a ruling: choose a fiber where it is a nonzero homogeneous quadratic, which has a root over C.')
print('Thus the residual meets y=0, or the section has a repeated y factor if the restriction is identically zero.')
print('Explicit local equation: y*(u+y)=0. Two nonzero order-one classes have product zero, so the local ring is not a domain and is not Du Val.')
