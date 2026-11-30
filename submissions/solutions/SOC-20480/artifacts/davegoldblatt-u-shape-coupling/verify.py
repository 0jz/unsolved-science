from itertools import product,combinations_with_replacement
paths=list(product((0,1),repeat=3))
for n in range(1,5):
    out={}
    for rows in combinations_with_replacement(paths,n):
        counts=tuple(map(sum,zip(*rows)));k=rows.count((1,0,1))
        out.setdefault(counts,set()).add(k)
    for (a,b,c),vals in out.items():
        assert min(vals)==max(0,a-b+c-n) and max(vals)==min(a,n-b,c)
assert out[3,2,3]=={0,1,2}
print('For four children with counts 3,2,3, attainable U-path counts:',sorted(out[3,2,3]))
