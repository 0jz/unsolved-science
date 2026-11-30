from itertools import combinations_with_replacement, product
def optimum(values):
    sums=1
    for item in values:sums|=sums<<item
    s=sum(values); h=s//2; best=(sums&((1<<(h+1))-1)).bit_length()-1
    return best,s-2*best
n=0
for size in range(1,7):
    for v in combinations_with_replacement(range(1,6),size):
        m,d=optimum(v); brute=min(abs(sum(t*x for t,x in zip(sign,v))) for sign in product((-1,1),repeat=size))
        assert brute==d and d==sum(v)-2*m;n+=1
print('Multisets checked:',n,'; for [8,7,6,4] MMS and discrepancy:',optimum([8,7,6,4]))
