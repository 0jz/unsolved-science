"""Recover both directed cross-difference multiplicities from Hamming distances and prefix imbalances

Encode a balanced partition of [1,2n] by a binary word u. At shift k>0 let h count unequal entries in the two length-(2n−k) overlapping segments. Let d count ones in the first k entries minus ones in the last k. The 10 and 01 counts sum to h, and their difference is d by telescoping Σ(u_i−u_(i+k)). Thus the worse directed multiplicity is (h+|d|)/2. Reversal and bit-complement both preserve this objective. The checker quotients by these symmetries, evaluates all balanced partitions through n=8, and independently compares the optimum with explicit ordered cross-differences. The result gives finite optima and an exact objective for larger searches, not a general asymptotic optimum.

Run with Python 3.10 or later.
"""

from itertools import combinations
from collections import Counter
for n in range(1,9):
    L=2*n
    best=L
    for ix in combinations(range(L),n):
        A=set(ix);u=tuple(int(i in A) for i in range(L));v=tuple(1-x for x in u)
        if u!=min(u,u[::-1],v,v[::-1]):continue
        cs=Counter(a-b for a in A for b in range(L) if b not in A)
        val=0
        for k in range(1,L):
            h=sum(x!=y for x,y in zip(u,u[k:]))
            d=sum(u[:k])-sum(u[-k:])
            assert (h+d)//2==cs[-k] and (h-d)//2==cs[k]
            val=max(val,(h+abs(d))//2)
        assert val==max(cs.values())
        best=min(best,val)
    print(n,best)
