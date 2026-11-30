"""Lift a star addition chain for n into a certified chain for 2ⁿ−1

A star chain b₀=1,…,b_r=n increases by b_i=b_(i−1)+b_j with j<i. Given 2^b_(i−1)−1, double it b_j times and then add the stored 2^b_j−1. The result is 2^b_i−1 and all intermediate terms strictly increase. The total cost is Σb_j+r=n−1+r. Thus any n admitting a shortest unrestricted chain that is also a star chain satisfies the Scholz bound. This is Brauer's established restriction. The checker searches for shortest chains by iterative deepening; the doubling bound prunes only impossible nodes. It verifies shortest unrestricted and star lengths and every addition in the lifted witnesses through n=40.

Run with Python 3.10 or later.
"""

def shortest(n,star):
    def search(chain,left):
        top=chain[-1]
        if top==n:return chain
        if left==0 or top<<left<n:return
        candidates={a+b for a in ([top] if star else chain) for b in chain if top<a+b<=n}
        for z in sorted(candidates,reverse=True):
            s=search(chain+[z],left-1)
            if s:return s
    for d in range(n):
        ans=search([1],d)
        if ans:return ans
for n in range(1,41):
    star=shortest(n,True);assert len(star)==len(shortest(n,False))
    out=[1];available={1}
    for a,b in zip(star,star[1:]):
        inc=b-a
        for _ in range(inc):
            z=out[-1]*2;out.append(z);available.add(z)
        other=2**inc-1
        assert other in available
        z=out[-1]+other;out.append(z);available.add(z)
    assert out[-1]==2**n-1 and len(out)-1==n-1+len(star)-1
print("Shortest unrestricted/star lengths agree and all lifts certify through n=40.")
