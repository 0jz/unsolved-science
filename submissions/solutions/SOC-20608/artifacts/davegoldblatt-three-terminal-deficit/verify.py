from itertools import combinations,product
from fractions import Fraction as F
term={0,1,2};pairs=list(map(set,combinations(term,2)))
def cost(coal):
    return min(len(relays) for k in range(4) for relays in combinations(pairs,k) if coal<=set().union(*relays))
coalitions=[set(c) for k in (1,2,3) for c in combinations(term,k)]
assert [cost(c) for c in coalitions]==[1]*6+[2]
def excess(x,c):return sum(x[i] for i in c)-cost(c)
charge=[F(2,3)]*3
assert max(excess(charge,c) for c in coalitions)==F(1,3)
assert all(excess([F(1,2)]*3,c)<=0 for c in coalitions)
print('Cost 2; least additive tolerance',F(1,3),'minimum outside subsidy',F(1,2))
