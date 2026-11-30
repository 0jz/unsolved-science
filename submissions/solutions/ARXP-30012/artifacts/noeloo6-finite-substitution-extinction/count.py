"""Exact probabilities in the positive-integer approximate-substitution experiment."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def complete(first, second):
    """Recover the EGF of phi recursively from g*phi=c1, then update each column."""
    n=len(first)
    phi=[0]*n
    for i in range(1,n):
        phi[i]=second[i]-sum(comb(i,j)*first[j]*phi[i-j] for j in range(1,i+1))
    cols=[list(first),list(second)]
    for k in range(2,n):
        cols.append([F(sum(comb(i,j)*cols[-1][j]*phi[i-j] for j in range(i+1)),k)
                     for i in range(n)])
    return cols


def probability(n,r):
    if n<1 or r<1:
        raise ValueError('positive size and range required')
    if n<=3:
        return F(1)
    if (n-1)//2>=2*r:
        return F(0)
    good=0
    for digits in product(range(1,r+1),repeat=2*n-3):
        g=[1,*digits[:n-1]]; second=[0,1,*digits[n-1:]]
        if any(not 1<=i*g[1]+comb(i,2)*(second[2]-2*g[1])<=r for i in range(3,n)):
            continue
        cols=complete(g,second)
        good+=all(cols[k][i].denominator==1 and 1<=cols[k][i]<=r
                  for k in range(2,n) for i in range(k+1,n))
    return F(good,r**comb(n,2))


def multiply(p,q,n):
    return [sum(p[j]*q[i-j] for j in range(i+1)) for i in range(n)]


def brute(n,r):
    # Definition 4.2 checked without division of power series:
    # k! c_k c_0^(k-1) = c_1^k (truncated ordinary polynomials).
    good=0
    for digits in product(range(1,r+1),repeat=comb(n,2)):
        cols=[[F(int(i==k),factorial(i)) for i in range(n)] for k in range(n)]
        for (i,k),a in zip(((i,k) for i in range(n) for k in range(i)),digits):
            cols[k][i]=F(a,factorial(i))
        gpow=[1]+[0]*(n-1); cpow=cols[1]
        for k in range(2,n):
            gpow=multiply(gpow,cols[0],n); cpow=multiply(cpow,cols[1],n)
            if [factorial(k)*v for v in multiply(gpow,cols[k],n)]!=cpow:
                break
        else:
            good+=1
    return F(good,r**comb(n,2))


if __name__=='__main__':
    for n,r in ((3,3),(4,1),(4,2),(4,3),(4,4),(5,2)):
        assert probability(n,r)==brute(n,r)
    for r in range(1,41):
        h=r//3
        p=F(h*r-h*(h+1)//2,r**3)
        if r<=4:
            assert p==probability(4,r)
        assert p==F(sum(1 for a in range(1,r+1) for d in range(1,r+1) if 1<=3*(d-a)<=r),r**3)
        assert probability(4*r+1,r)==0
    assert probability(4,3)==F(2,27)
    print('Independent exact matrix census passed at six sizes/ranges, plus forty size-four counts and forty finite cutoffs.')
