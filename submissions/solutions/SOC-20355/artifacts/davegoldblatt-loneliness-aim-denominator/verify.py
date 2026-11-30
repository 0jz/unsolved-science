from fractions import Fraction as F
counts=[235,179,60,56,32,27];items=366;codes=sum(counts)
h=next(k for k in range(items+1) if items-k+sum(min(k,c) for c in counts)>=codes)
assert h==55
rows=[{0,1,2,3} for _ in range(h)];rows[0].remove(3)
for j in (4,5):
    for i in range(counts[j]):rows[i].add(j)
for j,c in enumerate(counts):
    deficit=c-sum(j in row for row in rows);rows.extend([{j} for _ in range(deficit)])
assert len(rows)==items and sum(len(row)>1 for row in rows)==55
assert [sum(j in row for row in rows) for j in range(6)]==counts
print('Code share, conditional item share (%):',round(100*235/codes,3),round(100*235/items,3))
print('Sharp minimum multi-aim items:',h)
