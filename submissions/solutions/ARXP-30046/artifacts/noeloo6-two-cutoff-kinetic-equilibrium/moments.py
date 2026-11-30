"""Rational stationary moments for the antithetic two-cutoff exchange model."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, prod


@cache
def integrate(a,b,powers):
    """Uniform average of products of powers of affine forms A+B*u on [a,b]."""
    poly=[F(1)]
    for intercept,slope,degree in powers:
        for _ in range(degree):
            out=[F(0)]*(len(poly)+1)
            for j,c in enumerate(poly):
                out[j]+=intercept*c
                out[j+1]+=slope*c
            poly=out
    return sum(c*(b**(j+1)-a**(j+1))/((j+1)*(b-a)) for j,c in enumerate(poly))


def mean_field(a,b,order):
    values=[F(1),F(1)]
    for p in range(2,order+1):
        weights=[integrate(a,b,((1,-1,i),(a+b,-1,p-i))) for i in range(p+1)]
        values.append(sum(comb(p,i)*weights[i]*values[i]*values[p-i] for i in range(1,p)) /
                      (1-weights[0]-weights[p]))
    return values


def partitions(total,n,cap=None):
    if n==0:
        if total==0:
            yield ()
        return
    for v in range(min(total,total if cap is None else cap),-1,-1):
        for tail in partitions(total-v,n-1,v):
            yield (v,)+tail


def solve(rows):
    """The first row is normalization; retain any independent stationarity rows."""
    n=len(rows[0])-1
    pivot=0
    for j in range(n):
        k=next(i for i in range(pivot,len(rows)) if rows[i][j])
        rows[k],rows[pivot]=rows[pivot],rows[k]
        d=rows[pivot][j]
        rows[pivot]=[F(x,d) for x in rows[pivot]]
        for i,row in enumerate(rows):
            if i!=pivot and row[j]:
                rows[i]=[x-row[j]*y for x,y in zip(row,rows[pivot])]
        pivot+=1
    assert all(not any(row) for row in rows[pivot:])
    return [row[-1] for row in rows[:n]]


def finite(a,b,n,p):
    """All exchangeable homogeneous moments of degree p, total wealth n."""
    types=list(partitions(p,n)); index={v:i for i,v in enumerate(types)}
    pairs=list(combinations(range(n),2))
    normalization=[]
    for v in types:
        arrangements=factorial(n)//prod(factorial(c) for c in Counter(v).values())
        normalization.append(arrangements*factorial(p)//prod(factorial(i) for i in v))
    rows=[normalization+[n**p]]
    for v in types:
        row=[F(0)]*(len(types)+1)
        row[index[v]]-=len(pairs)
        for j,k in pairs:
            x,y=v[j],v[k]
            for i in range(x+1):
                for h in range(y+1):
                    exp=list(v); exp[j]=i+h; exp[k]=x+y-i-h
                    terms=((1,-1,i),(a+b,-1,x-i),(0,1,h),(1-a-b,1,y-h))
                    row[index[tuple(sorted(exp,reverse=True))]] += comb(x,i)*comb(y,h)*integrate(a,b,terms)
        rows.append(row)
    return dict(zip(types,solve(rows)))


def shape(a,b):
    s=(a+b)/2
    return 6*s*(1-s)/(b-a)**2-F(1,2)


if __name__=='__main__':
    cases=0
    for a,b in [(F(0),F(1)),(F(0),F(2,3)),(F(1,4),F(3,4)),(F(1,2),F(5,6)),(F(1,4),F(1))]:
        v=shape(a,b); m=mean_field(a,b,8)
        assert m[2]==1+1/v
        for n in (2,3,5):
            outcomes=finite(a,b,n,2)
            assert outcomes[(2,)+(0,)*(n-1)]-1==F(n-1)/(n*v+1)
            fourth=finite(a,b,n,4)[(4,)+(0,)*(n-1)]
            D=n**4*prod((v+i)/(n*v+i) for i in range(4))
            if (a,b)==(0,1):
                assert fourth==D and m==[factorial(i) for i in range(9)]
            else:
                assert fourth!=D or m[4]!=prod(1+F(i)/v for i in range(4))
            cases+=1
        if (a,b)==(F(1,4),F(3,4)):
            assert v==F(11,2) and m[4]==F(429,173)
    print(f'{cases} population/cutoff combinations verified through degree four, with five independent mean-field recursions through degree eight.')
