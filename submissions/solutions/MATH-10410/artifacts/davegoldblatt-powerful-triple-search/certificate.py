"""Enumerate powerful triples without factorizing every integer and construct infinitely many genuine neighboring pairs

Every powerful integer has a unique expression a²b³ with b squarefree: put in b precisely the primes with odd exponents, whose exponents are then at least three. This gives a complete enumeration through any bound, including a=1 or b=1 and allowing common primes between a and b. Adjacent pairs alone cannot exclude triples. Indeed, iterate x+y√8=(3+√8)^j; since x²−8y²=1, every 8y²,x² is a consecutive powerful pair. The artifact finds all triples whose largest member is ≤10^9 and uses the Pell family as independent positive controls. Infinitude of pairs does not supply a consecutive triple.

Run with Python 3.10 or later.
"""

from math import isqrt
N=10**9
squarefree=[True]*1001
for i in range(2,32):
    for j in range(i*i,1001,i*i):squarefree[j]=False
vals=set()
for b in range(1,1001):
    if squarefree[b]:
        for a in range(1,isqrt(N//b**3)+1):vals.add(a*a*b**3)
for n in range(1,5001):
    t=n;p=2;good=True
    while p*p<=t:
        v=0
        while t%p==0:t//=p;v+=1
        good &= v!=1
        p+=1
    good &= t==1
    assert (n in vals)==good
x,y=3,1
while x*x<=N:
    assert 8*y*y in vals and x*x in vals and x*x-8*y*y==1
    x,y=3*x+8*y,x+3*y
assert not any(n+1 in vals and n+2 in vals for n in vals)
print(len(vals),"powerful numbers;",sum(n+1 in vals for n in vals),"consecutive pairs; no triples.")
