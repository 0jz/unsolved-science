from itertools import product
for n in range(2,16):
    for d in range(40):
        bound=[(d+n-k)//n for k in range(1,n+1)]
        ideal=[0]*n
        for j in range(d):ideal[j%n]+=1
        assert bound==ideal and sum(bound)==d
# All fixed binary preferences on four goods for three agents; deterministic tie break.
tested=0
for profiles in product(range(16), repeat=3):
    available=set(range(4));value=[0]*3
    for turn in range(4):
        a=turn%3;item=max(sorted(available),key=lambda g:(profiles[a]>>g)&1)
        value[a]+=(profiles[a]>>item)&1;available.remove(item)
    assert all(value[k]>=(v.bit_count()+2-k)//3 for k,v in enumerate(profiles));tested+=1
print('Heterogeneous profiles checked:',tested,'; n=5, d=7 guarantees:',[(7+5-k)//5 for k in range(1,6)])
