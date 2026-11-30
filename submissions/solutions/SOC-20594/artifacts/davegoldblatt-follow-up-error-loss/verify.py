from fractions import Fraction as F
for name,p,q in [('experiment 1',F('.60'),F('.83')),('experiment 2',F('.75'),F('.875'))]:
    print(name,'break-even follow-up / initial:',p/(1-p),q/(1-q),'follow-up net at c=2:',p-2*(1-p))
assert F('.60')-2*F('.40')<0<F('.75')-2*F('.25')
