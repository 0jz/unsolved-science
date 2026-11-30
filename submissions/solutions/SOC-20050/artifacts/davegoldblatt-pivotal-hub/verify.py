from fractions import Fraction as F
from itertools import combinations,permutations
for m in range(2,8):
    votes=[m-1]+[1]*m;agents=range(m+1);swings=[];pivot=[0]*(m+1)
    for i in agents:
        others=[j for j in agents if i!=j]
        swings.append(sum(sum(votes[j] for j in s)<m<=sum(votes[j] for j in s)+votes[i]
            for k in range(m+1) for s in combinations(others,k)))
    for order in permutations(agents):
        total=0
        for i in order:
            total+=votes[i]
            if total>=m:pivot[i]+=1;break
    assert F(swings[0],sum(swings))==F(2**m-2,2**m-2+2*m)
    assert F(pivot[0],sum(pivot))==F(m-1,m+1)
print('m=7 hub power, Shapley–Shubik / normalized Banzhaf:',F(6,8),F(126,140))
