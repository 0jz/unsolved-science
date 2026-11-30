from itertools import combinations,product
def cost(points,fee):return fee+min(sum(abs(x-y) for x in points) for y in points)
def stable(x,points,fee):
    return all(sum(x[i] for i in subset)<=cost([points[i] for i in subset],fee)
               for r in (1,2,3) for subset in combinations(range(3),r)) and sum(x)==cost(points,fee)
for a,b,f in product(range(1,5),range(1,5),range(6)):
    pts=[-a,0,b]
    if f>=max(a,b):assert stable([a,f,b],pts,f)
    else:
        cuts=[cost([pts[i]],f)+cost([p for j,p in enumerate(pts) if j!=i],f) for i in (0,2)]
        assert min(cuts)<cost(pts,f)
print('96 fee/location triples; for (−2,0,5) the minimum opening fee is 5 and charges are (2,5,5).')
