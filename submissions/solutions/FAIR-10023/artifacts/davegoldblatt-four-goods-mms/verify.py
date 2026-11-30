from itertools import combinations,product
for n in range(2,6):
    for values in product(range(4),repeat=n+1):
        x=sorted(values);m=min(x[0]+x[1],x[2])
        actual=max(min([values[i]+values[j]]+[values[k] for k in range(n+1) if k not in (i,j)]) for i,j in combinations(range(n+1),2))
        assert actual==m and all(sum(values[i] for i in s)>=m for s in combinations(range(n+1),2))
        assert all(max(values[i] for i in s)>=m for s in combinations(range(n+1),3))
print('All MMS values and all possible last-pair and three-remaining choices checked at n=2,3,4,5 with values 0–3.')
