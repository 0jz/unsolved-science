from itertools import permutations,product
def reserve(order):
    free=0;need=0
    for held,extra in order:
        need=max(need,extra-free);free+=held
    return need
types=[(0,2),(1,0),(1,4),(3,2),(4,1)]
for batch in product(types,repeat=4):
    assert reserve(sorted(batch,key=lambda r:r[1]))==min(map(reserve,permutations(batch)))
batch=[(3,6),(4,1),(2,3)]
print('Permutations verified for 625 four-request batches; example capacity:',sum(a for a,b in batch)+reserve(sorted(batch,key=lambda r:r[1])))
