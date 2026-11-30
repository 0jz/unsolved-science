import math
G=4.30091e-3  # pc (km/s)^2 / Msun
g=lambda x:math.log(1+x*x)+2*math.log(1+x)-2*math.atan(x)
V=lambda S,r0,r:math.sqrt(G*math.pi*S*r0*g(r/r0)/(r/r0))  # S=rho0*r0 [Msun/pc^2]
xm=max((i/1000 for i in range(1000,8000)),key=lambda x:g(x)/x)
A,B=(100,2000),(200,1000)  # B hypothetical
vmA,vmB=V(*A,xm*A[1]),V(*B,xm*B[1])
v2A,v2B=V(*A,2000),V(*B,2000)
assert abs(vmA-vmB)<1e-9 and v2B/v2A>1.2
def v2(S):
    r0=vmA**2/(G*math.pi*S*g(xm)/xm)
    return V(S,r0,2000)
h=1e-4
sens=(math.log(v2(100*math.exp(h)))-math.log(v2(100*math.exp(-h))))/(2*h)
assert abs(sens-0.5*(1/g(1)-1))<1e-6  # g'(1)=1
print(xm,round(vmA,2),round(v2A,2),round(v2B,2),round(sens,4))
