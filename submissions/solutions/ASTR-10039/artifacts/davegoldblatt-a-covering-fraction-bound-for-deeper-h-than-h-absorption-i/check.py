import math
fa,fb,la,lb=0.6407,0.1193,6562.8,4861.3  # NIST Balmer f-values, air wavelengths (A)
k=fb*lb/(fa*la)  # tau(Hb)/tau(Ha) for one n=2 column, equal b
d=lambda C,t:C*(1-math.exp(-t))
assert all(d(1,k*t)<d(1,t) for t in [10**(i/10) for i in range(-30,21)])
tA=math.log(2); C=0.6; tB=-math.log(1-0.5/C)
assert abs(d(1,tA)-0.5)<1e-12 and abs(d(C,tB)-0.5)<1e-12
hA,hB=d(1,k*tA),d(C,k*tB)
assert hB-hA>0.03 and max(hA,hB)<0.5
da,db=0.30,0.40  # hypothetical depths, Hb deeper
tmin=-math.log(1-db)/k
r=lambda t:(db/(1-math.exp(-k*t)))/(da/(1-math.exp(-t)))
assert r(tmin)>r(10*tmin)>db/da
pre=0.026540e-8/(math.sqrt(math.pi)*1e5)
N=tmin*100/(pre*fa*la)
assert 5e13<N<7e13
print(round(k,4),round(hA,4),round(hB,4),round(tmin,3),round(r(tmin),3),'%.3g'%N)
