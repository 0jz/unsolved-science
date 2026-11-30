from itertools import combinations_with_replacement,product
def check(v):
    total=sum(v);s=v[-1]
    if 3*s<total:return False
    if len(v)>1 and 3*v[-2]>total:return False
    bins=[]
    for a in v[:-1]:
        i=next((i for i,b in enumerate(bins) if 3*(b+a)<=total),len(bins))
        if i==len(bins):bins.append(0)
        bins[i]+=a
    assert len(bins)<=3
    bins += [0]*(3-len(bins));assert sum(total-3*b for b in bins)==3*s
    return True
def brute(v):
    for j in range(len(v)):
        other=v[:j]+v[j+1:]
        for owners in product(range(3),repeat=len(other)):
            if all(3*sum(w for w,p in zip(other,owners) if p==i)<=sum(v) for i in range(3)):return True
    return False
num=0
for m in range(1,6):
    for v in combinations_with_replacement(range(1,8),m):
        if 3*v[-1]>=sum(v):assert check(v)==brute(v);num+=1
print('Independent exhaustive allocations matched on',num,'multisets')
