from itertools import product

# Coordinates (u,x,v,y). Metric: 2 du dv + 2 dx dy + u^3 dx^2.
# In the paired bases (u,v) and (x,y), the two metric blocks
# have determinant -1 for every u, hence each has one eigenvalue
# of each sign. The signature is (2,2) everywhere.

def metric(u):
    return ((0, 0, 1, 0), (0, u**3, 0, 1),
            (1, 0, 0, 0), (0, 1, 0, 0))

def inverse(u):
    return ((0, 0, 1, 0), (0, 0, 0, 1),
            (1, 0, 0, 0), (0, 1, 0, -u**3))

I = range(4)
N = {2, 3}
for u in (-1, 0, 1):
    g, gi = metric(u), inverse(u)
    for i, j in product(I, repeat=2):
        assert sum(g[i][k]*gi[k][j] for k in I) == int(i == j)

# Only d_u g_xx is nonzero. Its contributions to Gamma use
# inverse columns 0 and 1, which are constant for all u.
# D is the metric derivative with the factor 3*u**2 stripped off.
def D(i, j, k):
    return int((i, j, k) == (0, 1, 1))

gi = inverse(0)
G = {(a,b,c): sum(gi[a][d]*(D(b,c,d)+D(c,b,d)-D(d,b,c))
                  for d in I) for a,b,c in product(I, repeat=3)}
G = {idx: v for idx, v in G.items() if v}
assert G == {(2,1,1): -1, (3,0,1): 1, (3,1,0): 1}
assert all(a in N and b not in N and c not in N for a,b,c in G)
# Gamma=(3*u**2/2)*G. All Gamma*Gamma terms vanish by support.
# R(A,B)C uses output a and input slots c,d,b respectively.
T = {(a,b,c,d): int(c == 0)*G.get((a,d,b),0)
                - int(d == 0)*G.get((a,c,b),0)
     for a,b,c,d in product(I, repeat=4)}
T = {idx: v for idx, v in T.items() if v}
assert all(a in N and not ({b,c,d} & N) for a,b,c,d in T)
# R=3*u*T. For every X, J_X(Y)=R(Y,X)X maps into N and
# annihilates N. Thus J_X**2=0 identically, not just on a sample.
# For g(X,X)=+/-1, X-perp is invariant and 3-dimensional;
# its Jacobi characteristic polynomial is therefore t^3.
# All connection corrections to nabla R vanish by the same support.
entry = T[2,1,0,1]
assert entry == -1
print('Metric block determinants: -1, -1; signature: (2,2)')
print('For every point and every unit spacelike or timelike X: charpoly(J_X on X-perp) = t^3')
print('At u=1, v-component of R(du,dx)dx =', 3*entry, '(du,dx denote coordinate vectors here)')
print('At u=1, v-component of (nabla_u R)(du,dx)dx =', 3*entry)
print('Nonzero curvature excludes flatness; nonzero covariant derivative excludes local symmetry.')
