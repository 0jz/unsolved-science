from fractions import Fraction as F
e,x,b=map(F,('1.48','43.54','42.33'))
for name,mid in [('mean minimum',(e+x-b)/2),('mean positive part E-X',(e-x+b)/2)]:
 margin=F(3,400)
 assert mid>margin
 print(name,'point and closed rounding envelope:',*[float(t) for t in (mid,mid-margin,mid+margin)])
