"""Exact Gaussian noise-kernel modes and single-photon recovery checks."""
from fractions import Fraction as F
import json
import sys


def nullspace(matrix):
    a = [[F(x) for x in row] for row in matrix]
    n = len(a)
    if not n or n%2 or any(len(row)!=n for row in a):
        raise ValueError("Use a square noise matrix on an even-dimensional phase space")
    if any(a[i][j]!=a[j][i] for i in range(n) for j in range(i)):
        raise ValueError("Noise matrix must be symmetric")
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((r for r in range(k,n) if a[r][j]),None)
        if i is None:
            continue
        a[k],a[i] = a[i],a[k]
        a[k] = [v/a[k][j] for v in a[k]]
        for r in range(n):
            if r!=k:
                a[r] = [v-a[r][j]*w for v,w in zip(a[r],a[k])]
        pivots.append(j)
    basis = []
    for j in range(n):
        if j not in pivots:
            v = [F(0)]*n
            v[j] = F(1)
            for r,k in enumerate(pivots):
                v[k] = -a[r][j]
            basis.append(v)
    return basis


def omega(x,y):
    return sum(x[i]*y[i+1]-x[i+1]*y[i] for i in range(0,len(x),2))


def noiseless_pairs(matrix):
    """Input a physical channel's Y in (q1,p1,q2,p2,...) order; CP is a prerequisite."""
    basis = nullspace(matrix)
    result = []
    while basis:
        v = basis.pop()
        pos = next((i for i,w in enumerate(basis) if omega(v,w)),None)
        if pos is None:
            continue
        w = basis.pop(pos)
        w = [x/omega(v,w) for x in w]
        result.append((v,w))
        basis = [[x-omega(z,w)*y+omega(z,v)*t for x,y,t in zip(z,v,w)] for z in basis]
    for i,(v,w) in enumerate(result):
        for vec in (v,w):
            assert all(sum(F(k)*u for k,u in zip(row,vec))==0 for row in matrix)
            assert all(omega(vec,old)==0 for pair in result[:i] for old in pair)
        assert omega(v,w) == 1
    return result


def fidelity(eta,n,k):
    return n/(1+n)**2+eta*k*(1-n)/(1+n)**3


def sharp(eta):
    if eta >= F(1,3):
        return eta,F(0)
    return (1-eta)**2/(4*(1-2*eta)),(1-3*eta)/(1-eta)


def checks():
    def diagonal(xs):
        return [[x if i==j else 0 for j in range(len(xs))] for i,x in enumerate(xs)]
    examples = [(diagonal([0,0,0,0]),2),(diagonal([1,1,2,2]),0),(diagonal([0,0,1,1]),1),
                (diagonal([0,1,0,1]),0),(diagonal([0,1]),0),
                ([[1,0,1,0],[0,1,0,1],[1,0,1,0],[0,1,0,1]],1)]
    for matrix,expected in examples:
        assert len(noiseless_pairs(matrix))==expected
    count = 0
    for i in range(21):
        eta = F(i,20)
        best,noise = sharp(eta)
        assert fidelity(eta,noise,1+noise)==best
        for j in range(25):
            n = F(j,12)
            gain = 1+n
            for s in range(9):
                trans = F(s,8)
                k = trans*gain
                independent = ((1-eta*trans)*(gain-1)+eta*trans)/gain**2
                assert fidelity(eta,n,k)==independent<=best
                count += 1
    print(f"Six exact symplectic-kernel tests, 21 attaining decoders and {count} independent photon probabilities passed.")


if __name__ == "__main__":
    if len(sys.argv)==1:
        checks()
    else:
        with open(sys.argv[1]) as source:
            pairs = noiseless_pairs(json.load(source))
        print(json.dumps({"modes":len(pairs),"canonical_pairs":[[[str(x) for x in v] for v in pair] for pair in pairs]}))
