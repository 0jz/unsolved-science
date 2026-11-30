from math import gcd
from itertools import product
def equal(n,a,b,A,B):
    s=a*A+b*B
    if s%n:return False
    q=s//n;g=gcd(a,b)
    if q%g:return False
    a,b,q=a//g,b//g,q//g
    x0=0 if b==1 else (q*pow(a,-1,b))%b
    u=(q//a-x0)//b
    return u>=0 and (A-n*x0)%b==0 and 0<=A-n*x0<=n*b*u
def brute(n,a,b,A,B):
    bags=[(x,y) for x in range(A+1) for y in range(B+1) if n*(a*x+b*y)==a*A+b*B]
    sums={(0,0)}
    for _ in range(n):
        sums={(u+x,v+y) for u,v in sums for x,y in bags if u+x<=A and v+y<=B}
    return (A,B) in sums
checked=0
for n,a,b,A,B in product(range(2,6),range(1,7),range(1,7),range(9),range(9)):
    assert equal(n,a,b,A,B)==brute(n,a,b,A,B);checked+=1
print('DP comparisons:',checked,'; large packed instance:',equal(10**9,7,11,3*10**9,4*10**9))
