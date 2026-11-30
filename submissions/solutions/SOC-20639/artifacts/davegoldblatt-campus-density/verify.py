from fractions import Fraction as F
u=F(37,1)/F('7.89');q=F(10,1)/F('1.87');su,sq=F('.156'),F('.19')
assert u<q and u/su>q/sq and su/sq<u/q
print('Campuses per million residents UAE/Qatar:',round(float(u),3),round(float(q),3))
print('Per million nationals UAE/Qatar:',round(float(u/su),3),round(float(q/sq),3))
print('Share ratio UAE/Qatar and equality threshold:',round(float(su/sq),4),round(float(u/q),4))
