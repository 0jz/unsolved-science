"""Determine the larger base exactly when its Goormaghtigh repunit has three digits

Write R_n(y)=1+y+⋯+y^(n−1). The branch R₃(x)=R_n(y) with x>y>1 and n>3 is equivalent to 4R_n(y)−3 being an odd square h² with (h−1)/2>y. The larger base is then unique, because (2x+1)²=4(x²+x+1)−3. This removes any bound on the recovered base x in a finite search over y and n. Generate R_n by R_(n+1)=y R_n+1 and use integer square roots. The search below tests every 2≤y≤300 and 4≤n≤100, recovering precisely the two classical witnesses in that box. The paper on Goormaghtigh's equation discusses the same two integer values. No conclusion about unrestricted exponents or bases follows.

Proof.lean verifies the discriminant equivalence over the integers and uniqueness of the recovered natural-number base.

Run with Python 3.10 or later.
"""

from math import isqrt
hits=[]
for y in range(2,301):
    R=1
    for n in range(2,101):
        R=y*R+1
        if n<=3:continue
        h=isqrt(4*R-3)
        if h*h!=4*R-3:continue
        x=(h-1)//2
        if x>y:
            assert 1+x+x*x==R==(y**n-1)//(y-1)
            hits.append((x,y,n,R))
assert hits==[(5,2,5,31),(90,2,13,8191)]
print(hits)
