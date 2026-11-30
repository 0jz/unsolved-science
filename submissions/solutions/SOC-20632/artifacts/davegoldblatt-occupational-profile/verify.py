from itertools import combinations
from fractions import Fraction as F
rows={l.split()[0]:tuple(map(F,l.split()[1:])) for l in '''Fathers 5.38 3.94 3.79
Mothers 5.69 5.07 4.46
Siblings 2.10 1.60 1.25
Relatives 2.61 1.79 1.58
Friends 3.36 2.97 2.63
Women 2.48 2.65 1.76
Men 3.41 3.34 2.53
Spouses 2.99 2.87 2.66
Children 2.28 1.61 1.57
Senior-officials 5.17 4.83 4.12
Working-groups 4.41 4.34 3.99
Science 3.42 3.98 2.29
Arts 3.23 3.14 3.12
Religions 2.11 2.24 1.68
Circumstances 1.22 1.57 0.94'''.splitlines()}
flips=[]
for a,b in combinations(rows,2):
    diffs=[x-y for x,y in zip(rows[a],rows[b])]
    if min(diffs)<0<max(diffs):flips.append((a,b))
assert ('Fathers','Senior-officials') in flips
def shift(v):return sum(a*b for a,b in zip(v,[132,221,129]))/482-sum(v)/3
print('Reversing pairs out of 105:',len(flips))
print('Two largest ranges:',sorted(rows,key=lambda k:max(rows[k])-min(rows[k]),reverse=True)[:2])
k=max(rows,key=lambda k:abs(shift(rows[k])))
print('Largest sample-weight minus equal-weight shift:',k,round(float(shift(rows[k])),4))
