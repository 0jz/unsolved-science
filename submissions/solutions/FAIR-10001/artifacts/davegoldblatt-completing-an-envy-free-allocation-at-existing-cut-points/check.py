from itertools import product
V={'A':[6,0,5,1,1,0],'B':[5,6,0,0,1,1],'C':[0,5,6,1,0,1]}
ag='ABC'; X={'A':{0},'B':{1},'C':{2}}; R=[3,4,5]
val=lambda i,S: sum(V[i][k] for k in S)
ef=lambda b: all(val(i,b[i])>=val(i,b[j]) for i in ag for j in ag)
assert ef(X)
dom={(i,j) for i in ag for j in ag if i!=j and val(i,X[i])>=val(i,X[j])+val(i,R)}
assert dom=={('A','B'),('B','C'),('C','A')}
for j in ag:
    b={i:X[i]|(set(R) if i==j else set()) for i in ag}
    assert ef(b)==all((i,j) in dom for i in ag if i!=j) and not ef(b)
good=[a for a in product(ag,repeat=3) if ef({i:X[i]|{k for k,w in zip(R,a) if w==i} for i in ag})]
assert len(good)==18 and min(len(set(a)) for a in good)==2 and ('A','B','C') in good
print(sorted(dom),len(good))
