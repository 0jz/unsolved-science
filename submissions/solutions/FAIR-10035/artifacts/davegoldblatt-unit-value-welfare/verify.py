from itertools import product
n,m=3,4;owners=list(product(range(n),repeat=m));tested=0
for likes in product(range(1<<m),repeat=n):
    total=(likes[0]|likes[1]|likes[2]).bit_count()
    winner=None
    for allocation in owners:
        u=[0]*n
        for g,i in enumerate(allocation):u[i]+=(likes[i]>>g)&1
        if sum(u)!=total:continue
        score=sum(t*t for t in u)
        if winner is None or score<winner[0]:winner=score,allocation,u
    _,a,u=winner
    assert all(sum((likes[i]>>g)&1 for g,own in enumerate(a) if own==j)<=u[i]+1 for i in range(n) for j in range(n))
    tested+=1
print('Min-square welfare-optimal allocations checked:',tested)
