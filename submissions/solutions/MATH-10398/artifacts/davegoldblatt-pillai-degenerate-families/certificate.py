"""Two independent infinite families falsify the unrestricted exponent and coefficient domains

The record quantifies over any A,B,C and excludes only the exponent pair (2,2). With A=B=C=1, m=1, n=3, every integer y≥2 gives x=y³+1. Even after imposing m,n≥2, choosing A=B=1, C=0, m=2, n=4 gives x=y² for every y≥2. Both families have distinct unbounded bases. If bases of one are allowed while exponents vary, 1^m is constant and produces further repetitions. The distinction matters when a verifier counts exponent tuples rather than distinct perfect-power values. Waldschmidt discusses Pillai's perfect-power differences and which quantities are held fixed.

Proof.lean proves both counterfamilies have solutions above every natural-number bound.

Run with Python 3.10 or later.
"""

def positive_gap(t):
    return (1,1,1,t**3+1,t,1,3)
def zero_gap(t):
    return (1,1,0,t*t,t,2,4)
for build in (positive_gap,zero_gap):
    seen=set()
    for t in range(2,10002):
        A,B,C,x,y,m,n=build(t)
        assert A*x**m-B*y**n==C and (m,n)!=(2,2)
        seen.add((x,y))
    assert len(seen)==10000
print("10,000 distinct solutions in each symbolic counterfamily.")
