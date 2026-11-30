from itertools import product
def feasible(n,h):
    weights=[h]+[1]*(n-1); t=sum(weights)
    for owners in product(range(n),repeat=n):
        if all(all(n*(sum(w for w,p in zip(weights,owners) if p==i)+x)>=t
                       for x,p in zip(weights,owners) if p!=i) for i in range(n)):return True
    return False
for n in range(3,6):
    for h in range(1,n+5):assert feasible(n,h)==(h<=n+1)
print('For n=3, H=4 / H=5:',feasible(3,4),feasible(3,5))
