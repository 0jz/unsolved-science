from itertools import combinations_with_replacement
def allocate(n, costs):
    bundles=[[] for _ in range(n)];loads=[0]*n
    for c in sorted(costs,reverse=True):
        i=min(range(n),key=loads.__getitem__);bundles[i].append(c);loads[i]+=c
    return bundles
checked=0
for n in range(2,6):
    for m in range(1,9):
        for costs in combinations_with_replacement(range(5),m):
            for bag in allocate(n,costs):
                if bag:assert n*(sum(bag)-min(bag))<=sum(costs)-min(bag)
            checked+=1
    bag=max(allocate(n,[1]*(n+1)),key=len);assert n*(sum(bag)-1)==n
print('Cost multisets × agent counts:',checked,'; equality examples verified for n=2 through 5')
