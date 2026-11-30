from fractions import Fraction as F
Y=(124,26,162,90);Z=(132,53,150,101)
assert (sum(Y),sum(Z))==(402,436)
a,b=F(sum(Y[2:]),402),F(sum(Z[2:]),436)
bad=F(152,402)
assert a>b>bad
for lab,q in [('Y reconstructed',a),('Y numerator as printed',bad),('Z reconstructed',b),('Y minus Z corrected',a-b),('Y minus Z printed counts',bad-b)]:
 print(lab,round(100*float(q),3))
