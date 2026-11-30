"""Exact hemisphere histograms, signed factorial moments, and inverse checks."""
from fractions import Fraction as F
from math import comb, prod


def rising(a,k):
    return prod(a+i for i in range(k))


def component_histogram(n,k,p):
    """Independently expand the two hemisphere-of-origin particle populations."""
    hist = [F(0)]*(n+1)
    for u in range(n+1):
        w = comb(n,u)*rising(k/2,u)*rising(k/2,n-u)/rising(k,n)
        for i in range(u+1):
            left = comb(u,i)*p**i*(1-p)**(u-i)
            for j in range(n-u+1):
                right = comb(n-u,j)*(1-p)**j*p**(n-u-j)
                hist[i+j] += w*left*right
    assert sum(hist)==1
    return hist


def signed_moment(hist,s):
    n = len(hist)-1
    def contribution(f):
        return sum((-1)**(s-i)*comb(f,i)*comb(n-f,s-i)
                   for i in range(max(0,s-(n-f)),min(f,s)+1))
    return sum(w*contribution(f) for f,w in enumerate(hist))/comb(n,s)


def beta_factor(k,j):
    return prod(F(2*i+1)/(k+2*i+1) for i in range(j))


def fit_two(hist,k):
    if len(hist)<7:
        raise ValueError("Need a bin containing at least six particles per event")
    m1,m2,m3 = (signed_moment(hist,2*j)/beta_factor(k,j) for j in (1,2,3))
    var = m2-m1*m1
    if var == 0:
        return (m1,)
    s = (m3-m1*m2)/var
    return (s,s*m1-m2)  # roots of x^2-s*x+product are the squared leakage contrasts


def test():
    cases = 0
    for n in (2,4,6,8):
        for k in (F(1),F(3,2),F(4)):
            for p in (F(1,2),F(3,4),F(1)):
                hist = component_histogram(n,k,p)
                for s in range(n+1):
                    expected = 0 if s%2 else (2*p-1)**s*beta_factor(k,s//2)
                    assert signed_moment(hist,s)==expected
                    cases+=1
    n,k,w = 8,F(2),F(3,7)
    p,q=F(2,3),F(7,8)
    a,b=(2*p-1)**2,(2*q-1)**2
    hist=[w*x+(1-w)*y for x,y in zip(component_histogram(n,k,p),component_histogram(n,k,q))]
    assert fit_two(hist,k)==(a+b,a*b)
    for h in range(2,6):
        m = 2*h-1
        even=[(F(comb(m,i),2**(m-1)), F(i,m)) for i in range(0,m+1,2)]
        odd=[(F(comb(m,i),2**(m-1)), F(i,m)) for i in range(1,m+1,2)]
        for j in range(m+1):
            equal=sum(w*x**j for w,x in even)==sum(w*x**j for w,x in odd)
            assert equal==(j<m)
    r=F(11,10)
    odds=F(14,11)/r**40
    alpha=1/(1+odds/F(3,5))
    def imbalance(n):
        p1=(1-F(4,5))*F(4,5)**n
        p2=(1-F(22,25))*F(22,25)**n
        post=alpha*p1/(alpha*p1+(1-alpha)*p2)
        return n+F(n*(n-1),2)*post
    assert imbalance(39)<imbalance(40)>imbalance(41)
    assert imbalance(40)==F(1916,5)
    print(f"{cases} exact histogram moments, a blind two-class inversion, four sharp-threshold pairs and the multiplicity-40 hump passed.")


if __name__=="__main__":
    test()
