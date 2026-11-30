"""Exact SLD leaf test on Gaussian-rational faithful density matrices."""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json


def parse(mat):
    n=len(mat)
    if not n or any(len(r)!=n for r in mat):
        raise ValueError("Expected a nonempty square matrix.")
    def parts(x):
        return tuple(map(Q,x)) if isinstance(x,list) else (Q(x),Q(0))
    m=[[parts(x) for x in row] for row in mat]
    real=[[x for x,y in row] for row in m]
    imag=[[y for x,y in row] for row in m]
    return [a+[-y for y in b] for a,b in zip(real,imag)]+[b+a for a,b in zip(real,imag)]


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def plus(a,b,sign=1):
    return [[x+sign*y for x,y in zip(r,s)] for r,s in zip(a,b)]


def transpose(a):
    return list(map(list,zip(*a)))


def flat(a):
    return [v for row in a for v in row]


def trace(a):
    return sum(row[j] for j,row in enumerate(a))


class Basis:
    """Column elimination over the rationals, optionally carrying extra entries."""
    def __init__(self,dimension):
        self.dimension=dimension
        self.rows={}

    def reduce(self,v):
        v=list(v)
        for i,row in sorted(self.rows.items()):
            t=v[i]
            if t:
                v=[x-t*y for x,y in zip(v,row)]
        return v

    def add(self,v):
        v=self.reduce(v)
        i=next((j for j in range(self.dimension) if v[j]),None)
        if i is None:
            return False
        self.rows[i]=[x/v[i] for x in v]
        return True


def inverse_tangent(rho,ts):
    n=len(rho)//2
    # Build the real space of Hermitian matrices and invert H*rho+rho*H.
    w=len(rho)**2
    solver=Basis(w)
    for i in range(n):
        for j in range(i,n):
            for imag in range(1+int(i!=j)):
                h=[[0]*n for _ in range(n)]
                h[i][j]=[0,1] if imag else 1
                h[j][i]=[0,-1] if imag else 1
                a=parse(h)
                solver.add(flat(plus(mul(a,rho),mul(rho,a)))+flat(a))
    out=[]
    for t in ts:
        if trace(t) or t!=transpose(t):
            raise ValueError("Tangent matrices must be traceless Hermitian.")
        residual=solver.reduce(flat(t)+[Q(0)]*w)
        if any(residual[:w]):
            raise ValueError("Tangent system is inconsistent.")
        h=[-x for x in residual[w:]]
        out.append([h[i:i+len(rho)] for i in range(0,w,len(rho))])
    return out


def classify(data):
    rho=parse(data["rho"])
    n=len(rho)
    if rho!=transpose(rho) or trace(rho)!=2:
        raise ValueError("rho must be Hermitian and have complex trace one.")
    # Exact symmetric elimination, with strictly positive successive pivots.
    s=[row[:] for row in rho]
    for k in range(n):
        if s[k][k]<=0:
            raise ValueError("rho must be positive definite.")
        for i in range(k+1,n):
            for j in range(k+1,n):
                s[i][j]-=s[i][k]*s[k][j]/s[k][k]
    keys=[k for k in ("generators","tangents") if k in data]
    if len(keys)!=1:
        raise ValueError("Supply either generators or tangents.")
    given=[parse(a) for a in data[keys[0]]]
    if any(len(a)!=n or a!=transpose(a) for a in given):
        raise ValueError("Input directions must be Hermitian with rho's dimensions.")
    gens=inverse_tangent(rho,given) if keys[0]=="tangents" else given

    def field(a):
        g=plus(mul(a,rho),mul(rho,transpose(a)))
        return [x-trace(g)*y/2 for x,y in zip(flat(g),flat(rho))]

    lie,images=Basis(n*n),Basis(n*n)
    queue=[]
    for a in gens:
        images.add(field(a))
        if lie.add(flat(a)):
            queue.append(a)
    rank=len(images.rows)
    for a in queue:  # Appending independent commutators extends this worklist.
        for b in gens:
            c=plus(mul(a,b),mul(b,a),-1)
            if lie.add(flat(c)):
                queue.append(c)
                images.add(field(c))
    orbit=len(images.rows)
    return {"input_rank":rank,"lie_dimension":len(queue),"orbit_dimension":orbit,
            "autoparallel_leaf_exists":rank==orbit}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data",nargs="?",type=Path)
    args=ap.parse_args()
    if args.data:
        print(json.dumps(classify(json.loads(args.data.read_text())),indent=2))
    else:
        base=[["1/3",0,0],[0,"1/3",0],[0,0,"1/3"]]
        off=[["1/3",0,"1/12"],[0,"1/3",0],["1/12",0,"1/3"]]
        a=[[1,0,0],[0,-1,0],[0,0,0]]
        b=[[0,1,0],[1,0,0],[0,0,0]]
        d=[[1,0,0],[0,0,0],[0,0,-1]]
        imaginary=[[0,[0,1],0],[[0,-1],0,0],[0,0,0]]
        for rho,gens,key,expected in [(base,[a,b],"generators",2),(off,[a,b],"generators",3),
                                      (base,[d,b],"generators",3),(base,[b,imaginary],"tangents",2),
                                      (base,[],"tangents",0),(base,[a,a],"tangents",1)]:
            ans=classify({"rho":rho,key:gens})
            assert ans["orbit_dimension"]==expected and ans["autoparallel_leaf_exists"]==(ans["input_rank"]==expected)
            print(ans)
