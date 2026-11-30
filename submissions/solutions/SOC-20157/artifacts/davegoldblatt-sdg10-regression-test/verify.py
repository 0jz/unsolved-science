from math import sqrt
r=[.8018,.8618,.7934,.7076,.7097,.5378,.8473]; fs=[3.5995,5.7746,3.3973,2.0059,2.0298,.8139,5.0883]; ps=[.0852,.0334,.0945,.2147,.2113,.2113,.0436]
def survival(f):
 u=sqrt(3*f/(3*f+6));return 1-(u**3/3-2*u**5/5+u**7/7)/(1/3-2/5+1/7)
assert all(abs(2*x*x/(1-x*x)-f)<.005 for x,f in zip(r,fs))
bad=[i for i,(x,p) in enumerate(zip(fs,ps)) if abs(survival(x)-p)>.00011]
assert bad==[5]
print('SDG9, SDG10 reconstructed p:',round(survival(fs[4]),5),round(survival(fs[5]),5),'printed:',ps[4:6])
