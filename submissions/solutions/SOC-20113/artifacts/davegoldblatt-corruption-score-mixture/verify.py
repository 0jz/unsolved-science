from fractions import Fraction as F
for clean in (F('1.6'),F('13.0')):
    low,high=(clean+F(d)-F('6.3') for d in (18,20))
    p=F(1,4)
    print('Clean baseline gap',float(clean),'corrupted endpoints',float(low),float(high),'25%-weighted endpoints',float((1-p)*clean+p*low),float((1-p)*clean+p*high))
    assert high-low==2 and low>clean
