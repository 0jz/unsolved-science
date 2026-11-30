from fractions import Fraction as F
from itertools import product
checked=0
for n in range(2,8):
    reachable={}
    for row in product(range(3),repeat=n):
        reachable.setdefault(sum(row),set()).add(row.count(2))
    for d in range(1,18):
        for b in range(d+1):
            for c in range(d-b+1):
                s=F(n*(b+2*c),d); target=F(n*c,d)
                rule=s.denominator==1 and (s%2==0 or n*b>=d)
                possible=s.denominator==1 and min(reachable[s])<=target<=max(reachable[s])
                assert rule==possible;checked+=1
print('Exact ternary marginal checks:',checked)
