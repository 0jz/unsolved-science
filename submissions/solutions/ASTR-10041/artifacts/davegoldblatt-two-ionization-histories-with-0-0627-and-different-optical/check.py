import math
c,sT,mp=2.99792458e8,6.6524587e-29,1.67262192e-27
obh2,Om,h,Y=0.02237,0.315,0.674,0.245  # assumed flat LCDM, radiation neglected
pre=c*sT*(1-Y)*obh2*1.87847e-26/mp/(h*1e5/3.0856776e22)
fHe=Y/(4*(1-Y))
I=lambda z:2*(math.sqrt(Om*(1+z)**3+1-Om)-1)/(3*Om)
w=lambda z:(1+z)**2/math.sqrt(Om*(1+z)**3+1-Om)
n=400; s=w(0)+w(30)+sum((4 if i%2 else 2)*w(30*i/n) for i in range(1,n))
assert abs(s*30/n/3-I(30))<1e-5*I(30)
tau=lambda z:pre*((1+fHe)*I(z)+fHe*I(3))  # H+HeI below z, HeII below z=3
T,lo,hi=0.0627,5.0,15.0
for _ in range(80):
    m=(lo+hi)/2; lo,hi=(m,hi) if tau(m)<T else (lo,m)
zA=lo; t6=tau(6); D=pre*(1+fHe)*(I(30)-I(6))
f=(T-t6)/D; tB=t6+f*D; hi15=pre*(1+fHe)*f*(I(30)-I(15))
assert abs(tau(zA)-T)<1e-9 and abs(tB-T)<1e-12 and 0<f<0.1 and hi15>0.25*T
fmax=(0.0677-t6)/D; dz=pre*(1+fHe)*w(zA)
print(round(zA,2),round(t6,4),round(f,4),round(fmax,4),round(hi15,4),round(dz,4))
