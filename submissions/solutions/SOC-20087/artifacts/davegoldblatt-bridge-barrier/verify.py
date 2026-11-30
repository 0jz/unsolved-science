from math import erfc,exp,sqrt
for b in (0.5,1,1.5):
    true=exp(-2*b*b);mid=erfc(2*b/sqrt(2))/2
    assert 0<mid<true<1
    print('Barrier',b,'continuous, midpoint, missed mass:',*[round(x,7) for x in (true,mid,true-mid)])
